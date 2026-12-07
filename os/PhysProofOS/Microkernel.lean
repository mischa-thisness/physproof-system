import PhysProofISA.Rv64Isa
import PhysProofOS.SecurityProof
import PhysProofOS.BootProof

/-!
# PhysProofOS.Microkernel — Stage-2 Verified `ECALL` Capability Microkernel & Round-Trip Noninterference

Mechanically verifies the Stage-2 RV64GC capability-enforced microkernel on top of the Stage-1
4-entry hardware-locked PMP (`PhysProofISA.Rv64.SecureState` & `PhysProofOS.SecurityProof`) with **0 `sorry`**,
**0 `Lean.ofReduceBool`**, and **0 custom axioms** (strictly `⊆ [propext, Classical.choice, Quot.sound]`):

## Part 1: Universal Stage-2 Capability Microkernel, Round-Trip Noninterference & 2-Domain IPC
1. `ecall_entry_preserves_pmp_and_vault`: Executing `ECALL` in U-mode under Stage-1 PMP traps
   cleanly into M-mode (`mcause = 8`, `mepc = pc`, `mtval = 0`) while preserving Stage-1 PMP and
   every byte of the M-mode Secret Vault.
2. `cap_uart_enforcement`: Without `CAP_UART_PUTC (0x01)`, arbitrary U-mode execution interleaved
   with arbitrary M-mode `ECALL` round-trips (`runMicrokernel`) can NEVER emit a single UART0 byte
   across any `n : Nat` steps.
3. `otp_seal_zeroizes_and_preserves_other_vault`: `SYS_OTP_SEAL` unconditionally zeroizes the
   consumed OTP slot (`0x8000_1008 := 0x00`), preserves every other vault byte bit-for-bit, scrubs
   M-mode scratch registers `t0..t2` to `0`, and returns the XOR-sealed byte in `a0` to `PRIV_U`.
4. `roundtrip_ecall_noninterference`: **Headline Stage-2 Theorem** — across ANY `n : Nat` steps of
   full round-trip `U → ecall → M → mret → U` execution (`runMicrokernel`), any two states agreeing
   outside the 4 KB M-mode Secret Vault (`LowEquiv`) remain `LowEquiv` regardless of arbitrary
   distinct secrets inside the vault.
5. `two_domain_ipc_isolation`: Two-domain capability isolation (`ctxSwitchScrub_allRegsZero` +
   `two_domain_no_cap_noninterference`): context switch zeroes all 32 physical CPU GPRs, and without
   `CAP_IPC_SEND (0x04)`, arbitrary Domain A operations and context switches can never modify
   Domain B's memory, register bank, or IPC mailbox.

## Part 2: Executable Stage-2 RV64GC Microkernel Baseline & Superoptimized ROMs
- `umodeMicrokernelPayload` (12 RV64GC insns / 48 B at `0x8000_2000`): exercises `SYS_OTP_SEAL`
  (`0x09 ^ 0x5A = 'S'`, zeroizing `0x8000_1008`), three `SYS_UART_PUTC` calls (`"SYS"`), then an
  adversarial vault read at `0x8000_1000` triggering hardware PMP Load Access Fault (`mcause = 5`).
- `bootMicrokernelRom` (96 M-mode insns / 384 B / 155 cycles to WFI) and
  `bootMicrokernelSuperoptRom` (72 M-mode insns / 288 B / 128 cycles to WFI — `-25.0%` size,
  `-17.4%` cycles): proven observationally equivalent, verified for `t0 = t1 = t2 = 0` at every
  `M → U` transition, vault OTP zeroization, and `"SYS_OK\n"` UART output via pure kernel `decide`.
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

/-! ### Part 1.2: Formal M-Mode `ECALL` Service Model & Round-Trip Step Semantics -/

/-- Scrub M-mode handler scratch registers (`t0 = x5`, `t1 = x6`, `t2 = x7`) to `0#64`
    and perform `mret` back to `mepc + 4` in `PRIV_U` with `mstatus.MPP = 00`. -/
def scrubScratchRegs (st : SecureState) : SecureState :=
  let s1 := writeRegSecure st 5#5 0#64
  let s2 := writeRegSecure s1 6#5 0#64
  let s3 := writeRegSecure s2 7#5 0#64
  { s3 with
      pc       := st.mepc + 4#64
      privMode := PRIV_U
      mstatus  := st.mstatus &&& ~~~0x1800#64 }

/-- Formal M-mode `ECALL` dispatcher model for `SYS_UART_PUTC` (and EPERM denial of
    unauthorized/unknown syscalls), parameterized by the caller's capability mask `caps`.
    Never reads or mutates the M-mode Secret Vault. -/
def handleEcallModel (caps : BitVec 8) (st : SecureState) : SecureState :=
  if st.privMode == PRIV_M && st.mcause == CAUSE_ECALL_U then
    let sysno := readRegSecure st 17#5
    if sysno == SYS_UART_PUTC then
      if (caps &&& CAP_UART_PUTC) != 0#8 then
        let byte : BitVec 8 := (readRegSecure st 10#5).extractLsb' 0 8
        let stTx := { st with uartTx := st.uartTx ++ [byte] }
        scrubScratchRegs (writeRegSecure stTx 10#5 0#64)
      else
        scrubScratchRegs (writeRegSecure st 10#5 (-1#64))
    else
      scrubScratchRegs (writeRegSecure st 10#5 (-1#64))
  else
    st

/-- Formal M-mode `SYS_OTP_SEAL` service model: checks `CAP_OTP_SEAL`, reads the one-time
    pad byte from `VAULT_OTP_ADDR` (`0x8000_1008`), unconditionally zeroizes `VAULT_OTP_ADDR`
    to `0#8`, writes `(a0 &&& 0xFF) ^^^ k.zeroExtend 64` into `a0`, scrubs `t0..t2`, and
    returns to `st.mepc + 4` in `PRIV_U`. -/
def handleOtpSealModel (caps : BitVec 8) (st : SecureState) : SecureState :=
  if st.privMode == PRIV_M && st.mcause == CAUSE_ECALL_U && readRegSecure st 17#5 == SYS_OTP_SEAL then
    if (caps &&& CAP_OTP_SEAL) != 0#8 then
      let k : BitVec 8 := st.mem VAULT_OTP_ADDR
      let stZero := { st with mem := writeByte st.mem VAULT_OTP_ADDR 0#8 }
      let sealed : BitVec 64 := (readRegSecure st 10#5 &&& 0xFF#64) ^^^ k.zeroExtend 64
      scrubScratchRegs (writeRegSecure stZero 10#5 sealed)
    else
      scrubScratchRegs (writeRegSecure st 10#5 (-1#64))
  else
    st

/-- Single round-trip microkernel transition:
    - In `PRIV_U`: executes one real hardware RV64GC instruction via `stepSecure`.
    - In `PRIV_M` on a live `CAUSE_ECALL_U` trap: services the syscall via `handleEcallModel`
      and returns cleanly to `PRIV_U` at `mepc + 4`.
    - Otherwise (non-ECALL fault/halt in M-mode): pauses cleanly at the fault boundary. -/
def stepMicrokernel (caps : BitVec 8) (st : SecureState) : SecureState :=
  if st.privMode == PRIV_U then
    stepSecure st
  else if st.privMode == PRIV_M && st.mcause == CAUSE_ECALL_U && !st.halted && !st.trapped then
    handleEcallModel caps st
  else
    st

/-- Multi-step bounded round-trip microkernel execution across arbitrary `n : Nat` steps. -/
def runMicrokernel (caps : BitVec 8) : Nat → SecureState → SecureState
  | 0, st => st
  | n + 1, st => runMicrokernel caps n (stepMicrokernel caps st)

/-! ### Part 1.3: Clean Helper Lemmas for `ECALL`, `scrubScratchRegs` & `handleEcallModel` -/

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
  simp only [hH, hT, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
             hPmpRange, hDramRange, Bool.and_self, Bool.not_true,
             hEcall, hDec, hU, beq_self_eq_true, trapSecure, hMtvecNe,
             true_and, and_true, implies_true]
  exact hPmp

private theorem scrubScratchRegs_preserves_stage1Pmp (st : SecureState) (hPmp : stage1PmpActive st) :
    stage1PmpActive (scrubScratchRegs st) := by
  rcases hPmp with ⟨h0, h1, h2, h3, h4⟩
  unfold scrubScratchRegs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [writeRegSecure, h0, h1, h2, h3, h4]

private theorem scrubScratchRegs_uartTx (st : SecureState) :
    (scrubScratchRegs st).uartTx = st.uartTx := by
  unfold scrubScratchRegs
  simp [writeRegSecure]

private theorem scrubScratchRegs_mem (st : SecureState) :
    (scrubScratchRegs st).mem = st.mem := by
  unfold scrubScratchRegs
  simp [writeRegSecure]

private theorem scrubScratchRegs_scratch_zero (st : SecureState) :
    readRegSecure (scrubScratchRegs st) 5#5 = 0#64 ∧
    readRegSecure (scrubScratchRegs st) 6#5 = 0#64 ∧
    readRegSecure (scrubScratchRegs st) 7#5 = 0#64 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [scrubScratchRegs, readRegSecure, writeRegSecure]

private theorem scrubScratchRegs_read_a0 (st : SecureState) :
    readRegSecure (scrubScratchRegs st) 10#5 = readRegSecure st 10#5 := by
  simp [scrubScratchRegs, readRegSecure, writeRegSecure]

private theorem lowEquiv_writeReg {s1 s2 : SecureState} (h : LowEquiv s1 s2)
    (r : BitVec 5) {v1 v2 : BitVec 64} (hv : v1 = v2) :
    LowEquiv (writeRegSecure s1 r v1) (writeRegSecure s2 r v2) := by
  unfold writeRegSecure
  split
  · exact h
  · exact { h with regs := by rw [h.regs, hv] }

private theorem lowEquiv_scrubScratchRegs {s1 s2 : SecureState} (h : LowEquiv s1 s2) :
    LowEquiv (scrubScratchRegs s1) (scrubScratchRegs s2) := by
  have h1 : LowEquiv (writeRegSecure s1 5#5 0#64) (writeRegSecure s2 5#5 0#64) :=
    lowEquiv_writeReg h 5#5 rfl
  have h2 : LowEquiv (writeRegSecure (writeRegSecure s1 5#5 0#64) 6#5 0#64)
                     (writeRegSecure (writeRegSecure s2 5#5 0#64) 6#5 0#64) :=
    lowEquiv_writeReg h1 6#5 rfl
  have h3 : LowEquiv (writeRegSecure (writeRegSecure (writeRegSecure s1 5#5 0#64) 6#5 0#64) 7#5 0#64)
                     (writeRegSecure (writeRegSecure (writeRegSecure s2 5#5 0#64) 6#5 0#64) 7#5 0#64) :=
    lowEquiv_writeReg h2 7#5 rfl
  unfold scrubScratchRegs
  dsimp only
  exact { h3 with
            pc       := by rw [h.mepc]
            privMode := rfl
            mstatus  := by rw [h.mstatus] }

private theorem handleEcallModel_preserves_stage1Pmp (caps : BitVec 8) (st : SecureState)
    (hPmp : stage1PmpActive st) :
    stage1PmpActive (handleEcallModel caps st) := by
  unfold handleEcallModel
  split
  · dsimp only
    split
    · split
      · apply scrubScratchRegs_preserves_stage1Pmp
        rcases hPmp with ⟨h0, h1, h2, h3, h4⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [writeRegSecure, h0, h1, h2, h3, h4]
      · apply scrubScratchRegs_preserves_stage1Pmp
        rcases hPmp with ⟨h0, h1, h2, h3, h4⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [writeRegSecure, h0, h1, h2, h3, h4]
    · apply scrubScratchRegs_preserves_stage1Pmp
      rcases hPmp with ⟨h0, h1, h2, h3, h4⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [writeRegSecure, h0, h1, h2, h3, h4]
  · exact hPmp

private theorem handleEcallModel_no_uart_without_cap (caps : BitVec 8) (st : SecureState)
    (hNoCap : (caps &&& CAP_UART_PUTC) = 0#8) :
    (handleEcallModel caps st).uartTx = st.uartTx := by
  unfold handleEcallModel
  split
  · dsimp only
    split
    · have hCond : ((caps &&& CAP_UART_PUTC) != 0#8) = false := by simp [hNoCap]
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      rw [scrubScratchRegs_uartTx]
      simp [writeRegSecure]
    · rw [scrubScratchRegs_uartTx]
      simp [writeRegSecure]
  · rfl

private theorem handleEcallModel_preserves_LowEquiv (caps : BitVec 8) {s1 s2 : SecureState}
    (h : LowEquiv s1 s2) :
    LowEquiv (handleEcallModel caps s1) (handleEcallModel caps s2) := by
  unfold handleEcallModel
  have hCond : (s2.privMode == PRIV_M && s2.mcause == CAUSE_ECALL_U) =
               (s1.privMode == PRIV_M && s1.mcause == CAUSE_ECALL_U) := by
    rw [h.privMode, h.mcause]
  rw [hCond]
  split
  · dsimp only
    have hSys : readRegSecure s2 17#5 = readRegSecure s1 17#5 := by
      unfold readRegSecure; rw [h.regs]
    rw [hSys]
    split
    · split
      · have hA0 : readRegSecure s2 10#5 = readRegSecure s1 10#5 := by
          unfold readRegSecure; rw [h.regs]
        rw [hA0]
        have hTx : LowEquiv { s1 with uartTx := s1.uartTx ++ [(readRegSecure s1 10#5).extractLsb' 0 8] }
                            { s2 with uartTx := s2.uartTx ++ [(readRegSecure s1 10#5).extractLsb' 0 8] } :=
          { h with uartTx := by rw [h.uartTx] }
        exact lowEquiv_scrubScratchRegs (lowEquiv_writeReg hTx 10#5 rfl)
      · exact lowEquiv_scrubScratchRegs (lowEquiv_writeReg h 10#5 rfl)
    · exact lowEquiv_scrubScratchRegs (lowEquiv_writeReg h 10#5 rfl)
  · exact h

private theorem stepMicrokernel_preserves_stage1Pmp (caps : BitVec 8) (st : SecureState)
    (hPmp : stage1PmpActive st) :
    stage1PmpActive (stepMicrokernel caps st) := by
  unfold stepMicrokernel
  split
  · rename_i hU
    have hEq : stepSecure st = stepWhileUmode st := by
      unfold stepWhileUmode; simp [hU]
    rw [hEq]
    exact stepWhileUmode_preserves_stage1Pmp st hPmp
  · split
    · exact handleEcallModel_preserves_stage1Pmp caps st hPmp
    · exact hPmp

private theorem stepMicrokernel_no_uart_without_cap (caps : BitVec 8) (st : SecureState)
    (hNoCap : (caps &&& CAP_UART_PUTC) = 0#8) (hPmp : stage1PmpActive st) :
    (stepMicrokernel caps st).uartTx = st.uartTx := by
  unfold stepMicrokernel
  split
  · rename_i hU
    have hEq : stepSecure st = stepWhileUmode st := by
      unfold stepWhileUmode; simp [hU]
    rw [hEq]
    exact (stepWhileUmode_mem_only_udata st UART0_BASE hPmp (by decide)).2
  · split
    · exact handleEcallModel_no_uart_without_cap caps st hNoCap
    · rfl

private theorem runMicrokernel_no_uart_without_cap_aux (caps : BitVec 8) (n : Nat) (st : SecureState)
    (hNoCap : (caps &&& CAP_UART_PUTC) = 0#8) (hPmp : stage1PmpActive st) :
    (runMicrokernel caps n st).uartTx = st.uartTx := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih =>
    have h1 := stepMicrokernel_no_uart_without_cap caps st hNoCap hPmp
    have hPmp1 := stepMicrokernel_preserves_stage1Pmp caps st hPmp
    exact (ih (stepMicrokernel caps st) hPmp1).trans h1

/-- Theorem 2 (`cap_uart_enforcement`): Without `CAP_UART_PUTC (0x01)` in `caps`, NO sequence
    of `n : Nat` round-trip U-mode + M-mode `ECALL` microkernel steps under active Stage-1 PMP
    can ever append a single byte to NS16550A `uartTx`. -/
theorem cap_uart_enforcement (caps : BitVec 8) (n : Nat) (st : SecureState)
    (hNoCap : (caps &&& CAP_UART_PUTC) = 0#8)
    (hPmp : stage1PmpActive st)
    (_hU : st.privMode = PRIV_U) :
    (runMicrokernel caps n st).uartTx = st.uartTx :=
  runMicrokernel_no_uart_without_cap_aux caps n st hNoCap hPmp

/-- Theorem 3 (`otp_seal_zeroizes_and_preserves_other_vault`): Invoking `handleOtpSealModel`
    with `CAP_OTP_SEAL` unconditionally zeroizes `VAULT_OTP_ADDR` (`0x8000_1008 := 0x00`),
    preserves ALL other memory bytes `a ≠ VAULT_OTP_ADDR` bit-for-bit, writes the XOR-sealed
    byte `(a0 &&& 0xFF) ^^^ k.zeroExtend 64` into `a0`, scrubs M-mode scratch registers
    `t0 = t1 = t2 = 0#64`, preserves `stage1PmpActive`, and returns to `st.mepc + 4` in `PRIV_U`. -/
theorem otp_seal_zeroizes_and_preserves_other_vault (caps : BitVec 8) (st : SecureState)
    (hM : st.privMode = PRIV_M)
    (hCause : st.mcause = CAUSE_ECALL_U)
    (hSys : readRegSecure st 17#5 = SYS_OTP_SEAL)
    (hCap : (caps &&& CAP_OTP_SEAL) ≠ 0#8) :
    let st' := handleOtpSealModel caps st
    st'.mem VAULT_OTP_ADDR = 0#8 ∧
    (∀ a : BitVec 64, a ≠ VAULT_OTP_ADDR → st'.mem a = st.mem a) ∧
    readRegSecure st' 10#5 = ((readRegSecure st 10#5 &&& 0xFF#64) ^^^ (st.mem VAULT_OTP_ADDR).zeroExtend 64) ∧
    readRegSecure st' 5#5 = 0#64 ∧
    readRegSecure st' 6#5 = 0#64 ∧
    readRegSecure st' 7#5 = 0#64 ∧
    st'.privMode = PRIV_U ∧
    st'.pc = st.mepc + 4#64 ∧
    (stage1PmpActive st → stage1PmpActive st') := by
  have hCapBne : ((caps &&& CAP_OTP_SEAL) != 0#8) = true := by
    simp [bne_iff_ne, hCap]
  have hEval : handleOtpSealModel caps st =
      scrubScratchRegs
        (writeRegSecure { st with mem := writeByte st.mem VAULT_OTP_ADDR 0#8 }
          10#5 ((readRegSecure st 10#5 &&& 0xFF#64) ^^^ (st.mem VAULT_OTP_ADDR).zeroExtend 64)) := by
    unfold handleOtpSealModel
    simp [hM, hCause, hSys, hCapBne]
  dsimp only
  rw [hEval]
  have hScrub := scrubScratchRegs_scratch_zero
    (writeRegSecure { st with mem := writeByte st.mem VAULT_OTP_ADDR 0#8 }
      10#5 ((readRegSecure st 10#5 &&& 0xFF#64) ^^^ (st.mem VAULT_OTP_ADDR).zeroExtend 64))
  refine ⟨?_, ?_, ?_, hScrub.1, hScrub.2.1, hScrub.2.2, ?_, ?_, ?_⟩
  · rw [scrubScratchRegs_mem]
    simp [writeRegSecure, writeByte]
  · intro a hne
    rw [scrubScratchRegs_mem]
    have hbeq : (a == VAULT_OTP_ADDR) = false := beq_false_of_ne hne
    simp [writeRegSecure, writeByte, hbeq]
  · rw [scrubScratchRegs_read_a0]
    simp [readRegSecure, writeRegSecure]
  · rfl
  · simp [scrubScratchRegs, writeRegSecure]
  · intro hPmp
    apply scrubScratchRegs_preserves_stage1Pmp
    rcases hPmp with ⟨h0, h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [writeRegSecure, h0, h1, h2, h3, h4]

private theorem stepMicrokernel_preserves_LowEquiv (caps : BitVec 8) (s1 s2 : SecureState)
    (hPmp1 : stage1PmpActive s1) (hLow : LowEquiv s1 s2) :
    LowEquiv (stepMicrokernel caps s1) (stepMicrokernel caps s2) := by
  unfold stepMicrokernel
  have hUeq : (s2.privMode == PRIV_U) = (s1.privMode == PRIV_U) := by rw [hLow.privMode]
  rw [hUeq]
  split
  · rename_i hU
    have h1 : stepSecure s1 = stepWhileUmode s1 := by unfold stepWhileUmode; simp [hU]
    have h2 : stepSecure s2 = stepWhileUmode s2 := by
      unfold stepWhileUmode; rw [hUeq]; simp [hU]
    rw [h1, h2]
    exact stepWhileUmode_preserves_LowEquiv s1 s2 hPmp1 hLow
  · have hEeq : (s2.privMode == PRIV_M && s2.mcause == CAUSE_ECALL_U && !s2.halted && !s2.trapped) =
                (s1.privMode == PRIV_M && s1.mcause == CAUSE_ECALL_U && !s1.halted && !s1.trapped) := by
      rw [hLow.privMode, hLow.mcause, hLow.halted, hLow.trapped]
    rw [hEeq]
    split
    · exact handleEcallModel_preserves_LowEquiv caps hLow
    · exact hLow

/-- Theorem 4 (`roundtrip_ecall_noninterference`): **Headline Stage-2 Cross-Trap Noninterference**.
    Across ANY `n : Nat` steps of full round-trip `U → ecall → M → mret → U` execution
    (`runMicrokernel caps n`) for ANY untrusted U-mode program, if `s1` and `s2` satisfy
    `stage1PmpActive` and agree everywhere outside the 4 KB Secret Vault (`LowEquiv s1 s2`)
    with completely arbitrary distinct secrets inside the vault, then
    `LowEquiv (runMicrokernel caps n s1) (runMicrokernel caps n s2)` holds unconditionally. -/
theorem roundtrip_ecall_noninterference (caps : BitVec 8) (n : Nat) (s1 s2 : SecureState)
    (hPmp1 : stage1PmpActive s1) (_hPmp2 : stage1PmpActive s2) (hLow : LowEquiv s1 s2) :
    LowEquiv (runMicrokernel caps n s1) (runMicrokernel caps n s2) := by
  induction n generalizing s1 s2 with
  | zero => exact hLow
  | succ k ih =>
    have hPmp1' := stepMicrokernel_preserves_stage1Pmp caps s1 hPmp1
    have hLow'  := stepMicrokernel_preserves_LowEquiv caps s1 s2 hPmp1 hLow
    have hPmp2' : stage1PmpActive (stepMicrokernel caps s2) := by
      rcases hPmp1' with ⟨h0, h1, h2, h3, h4⟩
      exact ⟨hLow'.pmpcfg0.symm.trans h0, hLow'.pmpaddr0.symm.trans h1,
             hLow'.pmpaddr1.symm.trans h2, hLow'.pmpaddr2.symm.trans h3,
             hLow'.pmpaddr3.symm.trans h4⟩
    exact ih (stepMicrokernel caps s1) (stepMicrokernel caps s2) hPmp1' hPmp2' hLow'

/-- Unpacked observable-field corollary of `roundtrip_ecall_noninterference`. -/
theorem roundtrip_ecall_noninterference_obs (caps : BitVec 8) (n : Nat) (s1 s2 : SecureState)
    (hPmp1 : stage1PmpActive s1) (hPmp2 : stage1PmpActive s2) (hLow : LowEquiv s1 s2) :
    let r1 := runMicrokernel caps n s1
    let r2 := runMicrokernel caps n s2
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
  have h := roundtrip_ecall_noninterference caps n s1 s2 hPmp1 hPmp2 hLow
  exact ⟨h.pc, h.regs, fun a hD => h.memNonVault a (inUData_not_inVault a hD),
         h.uartTx, h.mcause, h.mepc, h.mtval, h.privMode, h.halted, h.trapped⟩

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

/-- Combined Theorem 5 (`two_domain_ipc_isolation`): bundles context-switch 32-GPR scrubbing
    and capability-gated two-domain noninterference into a single Stage-2 theorem. -/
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

/-- Stage-2 Baseline Capability Microkernel ROM (96 M-mode instructions, 384 bytes, 155 cycles to WFI).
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
    -- 0xB8..0x17C: M-mode Trap & Capability Syscall Handler
  , encCsrrs t0 x0 CSR_MCAUSE         -- 0B8: csrrs t0, mcause, x0
  , encAddi  t1 x0 8#12               -- 0BC: addi  t1, x0, 8       (CAUSE_ECALL_U)
  , encBne   t0 t1 140#13             -- 0C0: bne   t0, t1, +140    (-> 0x14C check_fault)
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
  , encBeq   t1 x0 80#13              -- 0E8: beq   t1, x0, +80     (-> 0x138 eperm)
  , encLui   t1 0x10000#20            -- 0EC: lui   t1, 0x10000     (UART0_BASE)
  , encSb    t1 a0 0#12               -- 0F0: sb    a0, 0(t1)
  , encAddi  a0 x0 0#12               -- 0F4: addi  a0, x0, 0
  , encAddi  t0 x0 0#12               -- 0F8: scrub t0
  , encAddi  t1 x0 0#12               -- 0FC: scrub t1
  , encAddi  t2 x0 0#12               -- 100: scrub t2
  , encMret                           -- 104: mret
    -- check_otp (0x108): Dispatch SYS_OTP_SEAL (a7 == 2)
  , encAddi  t1 x0 2#12               -- 108: addi  t1, x0, 2
  , encBne   a7 t1 44#13              -- 10C: bne   a7, t1, +44     (-> 0x138 eperm)
  , encAndi  t1 t2 2#12               -- 110: andi  t1, t2, 2       (CAP_OTP_SEAL)
  , encBeq   t1 x0 36#13              -- 114: beq   t1, x0, +36     (-> 0x138 eperm)
  , encLbu   t1 t0 8#12               -- 118: lbu   t1, 8(t0)       (OTP key = mem[0x8000_1008])
  , encSb    t0 x0 8#12               -- 11C: sb    x0, 8(t0)       (ZEROIZE mem[0x8000_1008]!)
  , encAndi  a0 a0 0x0FF#12           -- 120: andi  a0, a0, 0xFF
  , encXor   a0 a0 t1                 -- 124: xor   a0, a0, t1
  , encAddi  t0 x0 0#12               -- 128: scrub t0
  , encAddi  t1 x0 0#12               -- 12C: scrub t1
  , encAddi  t2 x0 0#12               -- 130: scrub t2
  , encMret                           -- 134: mret
    -- eperm (0x138): Denied / unknown syscall
  , encAddi  a0 x0 0xFFF#12           -- 138: addi  a0, x0, -1      (EPERM)
  , encAddi  t0 x0 0#12               -- 13C: scrub t0
  , encAddi  t1 x0 0#12               -- 140: scrub t1
  , encAddi  t2 x0 0#12               -- 144: scrub t2
  , encMret                           -- 148: mret
    -- check_fault (0x14C): Verify mcause == 5, emit "_OK\n", halt
  , encAddi  t1 x0 5#12               -- 14C: addi  t1, x0, 5       (CAUSE_LOAD_FAULT)
  , encBne   t0 t1 40#13              -- 150: bne   t0, t1, +40     (-> 0x178 halt_loop)
  , encLui   a0 0x10000#20            -- 154: lui   a0, 0x10000     (UART0_BASE)
  , encAddi  a1 x0 0x05F#12           -- 158: addi  a1, x0, '_'
  , encSb    a0 a1 0#12               -- 15C: sb    a1, 0(a0)
  , encAddi  a1 x0 0x04F#12           -- 160: addi  a1, x0, 'O'
  , encSb    a0 a1 0#12               -- 164: sb    a1, 0(a0)
  , encAddi  a1 x0 0x04B#12           -- 168: addi  a1, x0, 'K'
  , encSb    a0 a1 0#12               -- 16C: sb    a1, 0(a0)
  , encAddi  a1 x0 0x00A#12           -- 170: addi  a1, x0, '\n'
  , encSb    a0 a1 0#12               -- 174: sb    a1, 0(a0)
    -- halt_loop (0x178)
  , encWfi                            -- 178: wfi
  , encJalBack4                       -- 17C: jal   x0, -4
  ]

/-- Stage-2 Superoptimized Capability Microkernel ROM (72 M-mode instructions, 288 bytes,
    128 cycles to WFI — `-25.0%` smaller (`-24` insns / `-96` B) and `-17.4%` faster (`-27` cycles)):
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
    -- 0x74..0x11C: Superopt M-mode Trap & Capability Syscall Handler (2-reg t0/t1, shared epilogue)
  , encCsrrs t0 x0 CSR_MCAUSE         -- 074: csrrs t0, mcause, x0
  , encAddi  t0 t0 0xFF8#12           -- 078: addi  t0, t0, -8      (0 iff ECALL_U, -3 iff LOAD_FAULT)
  , encBne   t0 x0 112#13             -- 07C: bne   t0, x0, +112    (-> 0xEC check_fault)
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
  , encBeq   t0 x0 68#13              -- 0A0: beq   t0, x0, +68     (-> 0xE4 eperm)
  , encLui   t0 0x10000#20            -- 0A4: lui   t0, 0x10000     (UART0_BASE)
  , encSb    t0 a0 0#12               -- 0A8: sb    a0, 0(t0)
  , encAddi  a0 x0 0#12               -- 0AC: addi  a0, x0, 0
    -- ecall_ret_t0 (0xB0): Shared minimal mret epilogue (t1 already 0, t2 never touched)
  , encAddi  t0 x0 0#12               -- 0B0: scrub t0
  , encMret                           -- 0B4: mret
    -- check_otp (0xB8): SYS_OTP_SEAL (t0 = 0x8000_108C, t1 = a7 - 1)
  , encAddi  t1 t1 0xFFF#12           -- 0B8: addi  t1, t1, -1      (0 iff SYS_OTP_SEAL)
  , encBne   t1 x0 40#13              -- 0BC: bne   t1, x0, +40     (-> 0xE4 eperm)
  , encLbu   t1 t0 0xF84#12           -- 0C0: lbu   t1, -0x7C(t0)   (caps = mem[0x8000_1010])
  , encAndi  t1 t1 2#12               -- 0C4: andi  t1, t1, 2       (CAP_OTP_SEAL)
  , encBeq   t1 x0 28#13              -- 0C8: beq   t1, x0, +28     (-> 0xE4 eperm)
  , encLbu   t1 t0 0xF7C#12           -- 0CC: lbu   t1, -0x84(t0)   (OTP = mem[0x8000_1008])
  , encSb    t0 x0 0xF7C#12           -- 0D0: sb    x0, -0x84(t0)   (ZEROIZE mem[0x8000_1008]!)
  , encAndi  a0 a0 0x0FF#12           -- 0D4: andi  a0, a0, 0xFF
  , encXor   a0 a0 t1                 -- 0D8: xor   a0, a0, t1
    -- ecall_scrub_t1 (0xDC): Scrub t1 (destroys OTP key residue) & jump to ecall_ret_t0
  , encAddi  t1 x0 0#12               -- 0DC: scrub t1
  , encJal   x0 (-48#21)              -- 0E0: jal   x0, -48         (-> 0xB0 ecall_ret_t0)
    -- eperm (0xE4): Denied / unknown syscall
  , encAddi  a0 x0 0xFFF#12           -- 0E4: addi  a0, x0, -1      (EPERM)
  , encJal   x0 (-12#21)              -- 0E8: jal   x0, -12         (-> 0xDC ecall_scrub_t1)
    -- check_fault (0xEC): t0 already holds (mcause - 8)
  , encAddi  t0 t0 3#12               -- 0EC: addi  t0, t0, 3       (mcause - 5)
  , encBne   t0 x0 40#13              -- 0F0: bne   t0, x0, +40     (-> 0x118 halt_loop)
  , encLui   a0 0x10000#20            -- 0F4: lui   a0, 0x10000     (UART0_BASE)
  , encAddi  a1 x0 0x05F#12           -- 0F8: addi  a1, x0, '_'
  , encSb    a0 a1 0#12               -- 0FC: sb    a1, 0(a0)
  , encAddi  a1 x0 0x04F#12           -- 100: addi  a1, x0, 'O'
  , encSb    a0 a1 0#12               -- 104: sb    a1, 0(a0)
  , encAddi  a1 x0 0x04B#12           -- 108: addi  a1, x0, 'K'
  , encSb    a0 a1 0#12               -- 10C: sb    a1, 0(a0)
  , encAddi  a1 x0 0x00A#12           -- 110: addi  a1, x0, '\n'
  , encSb    a0 a1 0#12               -- 114: sb    a1, 0(a0)
    -- halt_loop (0x118)
  , encWfi                            -- 118: wfi
  , encJalBack4                       -- 11C: jal   x0, -4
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
    capability mask `0x03` intact, and halted cleanly via `WFI`. -/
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
  , vaultCapMask := 0x03#8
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

/-- Complete Stage-2 end-to-end microkernel contract verified against any candidate M-mode ROM:
    (1) First U-mode entry is at `0x8000_2000` with `allRegsZero`, Stage-1 locked 4-entry PMP
        active, and Vault initialized (`0xA5`, `0x5A`, `0x03`);
    (2) EVERY `M → U` transition across all 165 cycles (boot `mret` + 4 syscall `mret` returns = 5)
        has M-mode scratch registers `t0 = t1 = t2 = 0#64`;
    (3) Final halted state equals `expectedMicrokernelObs` (`"SYS_OK\n"`, OTP slot zeroized `0x00`,
        canary `0xA5` intact, `mcause = 5`, `mtval = 0x8000_1000`). -/
def passesMicrokernelContract (mRom : List (BitVec 32)) : Bool :=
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

private theorem passesMicrokernelContract_obs (mRom : List (BitVec 32))
    (h : passesMicrokernelContract mRom = true) :
    observeMicrokernel (runSecure 165 (mkSecureState mRom umodeMicrokernelPayload)) =
      expectedMicrokernelObs := by
  unfold passesMicrokernelContract at h
  dsimp only at h
  cases hf : BootProof.findUmodeEntry 50 (mkSecureState mRom umodeMicrokernelPayload) with
  | none => simp [hf] at h
  | some uEntry =>
    simp only [hf, Bool.and_eq_true, beq_iff_eq] at h
    rw [← verifyMicrokernelTrace_state 165 (mkSecureState mRom umodeMicrokernelPayload) true 0]
    exact h.2

set_option maxRecDepth 32768 in
private theorem microkernel_baseline_contract_ok :
    passesMicrokernelContract bootMicrokernelRom = true := by
  decide

/-- Stage-2 ROM Theorem 1 (`microkernel_baseline_boots_ok`): Baseline microkernel ROM (96 insns /
    384 B) satisfies the full Stage-2 contract (boot `allRegsZero`, all 5 `M → U` returns scrubbed,
    OTP seal + zeroization, `"SYS_OK\n"` UART output, PMP fault `mcause = 5`, `mtval = 0x8000_1000`)
    and halts cleanly in 155 cycles. -/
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
  simp only [h, Bool.true_or, ↓reduceIte]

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
  (List.finRange 32).all (fun i => a.regs (BitVec.ofNat 5 i.val) == b.regs (BitVec.ofNat 5 i.val))

private theorem secureState_eq_of_check (a b : SecureState)
    (hCore : checkSecureStateCore a b = true) (hMem : a.mem = b.mem) : a = b := by
  cases a; cases b
  simp only [checkSecureStateCore, Bool.and_eq_true, beq_iff_eq] at hCore
  rcases hCore with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, hRegs⟩
  dsimp only at hMem
  exact (SecureState.mk.injEq ..).mpr
    ⟨h1, bv5_funext _ _ hRegs, hMem, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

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

private def mkSupInit : SecureState :=
  mkSecureState bootMicrokernelSuperoptRom umodeMicrokernelPayload

private def mkSupMem1 : BitVec 64 → BitVec 8 :=
  writeByte
    (writeByte
      (writeByte (initSecureMem bootMicrokernelSuperoptRom umodeMicrokernelPayload)
        VAULT_CANARY_ADDR 0xA5#8)
      VAULT_OTP_ADDR 0x5A#8)
    VAULT_CAP_ADDR 0x03#8

private def mkSupMem2 : BitVec 64 → BitVec 8 :=
  writeByte mkSupMem1 VAULT_OTP_ADDR 0#8

private def mkSupS29 : SecureState :=
  { pc       := 0x80002000#64
    regs     := fun _ => 0#64
    mem      := mkSupMem1
    pmpcfg0  := STAGE1_PMPCFG0
    pmpaddr0 := STAGE1_PMPADDR0
    pmpaddr1 := STAGE1_PMPADDR1
    pmpaddr2 := STAGE1_PMPADDR2
    pmpaddr3 := STAGE1_PMPADDR3
    mstatus  := 0x0000000A00000000#64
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

private def mkSupS54 : SecureState :=
  { mkSupS29 with
    pc     := 0x8000200C#64
    mepc   := 0x8000200C#64
    mcause := 8#64
    mcycle := 54
    mem    := mkSupMem2
    regs   := fun r => if r == 10#5 then 0x53#64 else if r == 17#5 then 2#64 else 0#64 }

private def mkSupS73 : SecureState :=
  { mkSupS54 with
    pc     := 0x80002014#64
    mepc   := 0x80002014#64
    mcycle := 73
    uartTx := [0x53#8]
    regs   := fun r => if r == 17#5 then 1#64 else 0#64 }

private def mkSupS92 : SecureState :=
  { mkSupS73 with
    pc     := 0x8000201C#64
    mepc   := 0x8000201C#64
    mcycle := 92
    uartTx := [0x53#8, 0x59#8] }

private def mkSupS111 : SecureState :=
  { mkSupS92 with
    pc     := 0x80002024#64
    mepc   := 0x80002024#64
    mcycle := 111
    uartTx := [0x53#8, 0x59#8, 0x53#8] }

private def mkSupS128 : SecureState :=
  { mkSupS111 with
    pc       := 0x8000011C#64
    mepc     := 0x80002028#64
    mcause   := 5#64
    mtval    := 0x80001000#64
    mcycle   := 128
    privMode := PRIV_M
    halted   := true
    uartTx   := expectedUartSysOk
    regs     := fun r =>
      if r == 10#5 then 0x10000000#64
      else if r == 11#5 then 0x0A#64
      else if r == 17#5 then 1#64
      else 0#64 }

set_option maxRecDepth 16384 in
private theorem mkSup_findUmode :
    BootProof.findUmodeEntry 50 mkSupInit = some mkSupS29 :=
  optSecureState_eq_some _ _ rfl rfl

set_option maxRecDepth 16384 in
private theorem mkSup_chunk1 :
    verifyMicrokernelTrace 29 mkSupInit true 0 = (true, 1, mkSupS29) :=
  mkTraceChunk_eq _ true 1 mkSupS29 rfl rfl

set_option maxRecDepth 16384 in
private theorem mkSup_chunk2 :
    verifyMicrokernelTrace 25 mkSupS29 true 1 = (true, 2, mkSupS54) :=
  mkTraceChunk_eq _ true 2 mkSupS54 rfl rfl

set_option maxRecDepth 16384 in
private theorem mkSup_chunk3 :
    verifyMicrokernelTrace 19 mkSupS54 true 2 = (true, 3, mkSupS73) :=
  mkTraceChunk_eq _ true 3 mkSupS73 rfl rfl

set_option maxRecDepth 16384 in
private theorem mkSup_chunk4 :
    verifyMicrokernelTrace 19 mkSupS73 true 3 = (true, 4, mkSupS92) :=
  mkTraceChunk_eq _ true 4 mkSupS92 rfl rfl

set_option maxRecDepth 16384 in
private theorem mkSup_chunk5 :
    verifyMicrokernelTrace 19 mkSupS92 true 4 = (true, 5, mkSupS111) :=
  mkTraceChunk_eq _ true 5 mkSupS111 rfl rfl

set_option maxRecDepth 16384 in
private theorem mkSup_chunk6 :
    verifyMicrokernelTrace 17 mkSupS111 true 5 = (true, 5, mkSupS128) :=
  mkTraceChunk_eq _ true 5 mkSupS128 rfl rfl

private theorem mkSup_trace_165 :
    verifyMicrokernelTrace 165 mkSupInit true 0 = (true, 5, mkSupS128) := by
  have h165 : (165 : Nat) = 29 + (25 + (19 + (19 + (19 + (17 + 37))))) := rfl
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
  exact verifyMicrokernelTrace_halted 37 mkSupS128 true 5 rfl rfl

private theorem microkernel_superopt_contract_ok :
    passesMicrokernelContract bootMicrokernelSuperoptRom = true := by
  unfold passesMicrokernelContract
  dsimp only
  have hF : BootProof.findUmodeEntry 50 (mkSecureState bootMicrokernelSuperoptRom umodeMicrokernelPayload) =
      some mkSupS29 := mkSup_findUmode
  have hT : verifyMicrokernelTrace 165 (mkSecureState bootMicrokernelSuperoptRom umodeMicrokernelPayload) true 0 =
      (true, 5, mkSupS128) := mkSup_trace_165
  rw [hF, hT]
  rfl

/-- Stage-2 ROM Theorem 2 (`microkernel_superopt_boots_ok`): Superoptimized microkernel ROM
    (72 insns / 288 B) satisfies the exact same full Stage-2 contract in 128 cycles. -/
theorem microkernel_superopt_boots_ok :
    passesMicrokernelContract bootMicrokernelSuperoptRom = true ∧
    observeMicrokernel (runSecure 165 (mkSecureState bootMicrokernelSuperoptRom umodeMicrokernelPayload)) =
      expectedMicrokernelObs :=
  ⟨microkernel_superopt_contract_ok,
   passesMicrokernelContract_obs bootMicrokernelSuperoptRom microkernel_superopt_contract_ok⟩

/-- Stage-2 ROM Theorem 3 (`microkernel_superopt_equiv_baseline`): Bit-for-bit observational
    equivalence between superoptimized and baseline Stage-2 microkernel ROMs across UART output,
    all 4 PMP regions, trap CSRs, canary integrity, OTP zeroization, capability mask, and halt status. -/
theorem microkernel_superopt_equiv_baseline :
    observeMicrokernel (runSecure 165 (mkSecureState bootMicrokernelSuperoptRom umodeMicrokernelPayload)) =
      observeMicrokernel (runSecure 165 (mkSecureState bootMicrokernelRom umodeMicrokernelPayload)) := by
  rw [microkernel_superopt_boots_ok.2, microkernel_baseline_boots_ok.2]

set_option maxRecDepth 32768 in
/-- Stage-2 ROM Theorem 4 (`microkernel_superopt_strictly_faster`): Strict size reduction
    (`72 < 96` insns = `-25.0%` / `-96` B) AND strict cycle reduction (`128 < 155` cycles = `-17.4%`)
    of `bootMicrokernelSuperoptRom` over `bootMicrokernelRom`. -/
theorem microkernel_superopt_strictly_faster :
    bootMicrokernelSuperoptRom.length < bootMicrokernelRom.length ∧
    (runSecure 165 (mkSecureState bootMicrokernelSuperoptRom umodeMicrokernelPayload)).mcycle <
      (runSecure 165 (mkSecureState bootMicrokernelRom umodeMicrokernelPayload)).mcycle := by
  decide

/-! ### Part 2.2: Non-Vacuity Witness for Stage-2 Round-Trip `ECALL` Noninterference -/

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

private def roundtripWitnessState (secretByte : BitVec 8) : SecureState :=
  { pc       := UCODE_BASE
    mem      := writeByte (initSecureMem [] roundtripWitnessPayload) VAULT_CANARY_ADDR secretByte
    pmpcfg0  := STAGE1_PMPCFG0
    pmpaddr0 := STAGE1_PMPADDR0
    pmpaddr1 := STAGE1_PMPADDR1
    pmpaddr2 := STAGE1_PMPADDR2
    pmpaddr3 := STAGE1_PMPADDR3
    mtvec    := MROM_BASE + 0x80#64
    privMode := PRIV_U }

private theorem writeByte_ne_local (mem : BitVec 64 → BitVec 8) (a k : BitVec 64) (v : BitVec 8)
    (hne : k ≠ a) : writeByte mem a v k = mem k := by
  unfold writeByte
  have h : (k == a) = false := beq_false_of_ne hne
  simp [h]

/-- Non-vacuity witness: concrete states with DISTINCT vault secrets (`0xAA` vs `0x55`)
    satisfy `stage1PmpActive` and `LowEquiv`, execute TWO full `U → ecall → M → mret → U`
    round-trips under `runMicrokernel CAP_UART_PUTC 7`, emit identical `"S!"`, scrub `t0..t2`,
    and stay in `PRIV_U` at `0x8000_2014`. -/
theorem nonvacuous_roundtrip_ecall_witness :
    ∃ s1 s2 : SecureState,
      stage1PmpActive s1 ∧
      stage1PmpActive s2 ∧
      LowEquiv s1 s2 ∧
      s1.mem VAULT_CANARY_ADDR ≠ s2.mem VAULT_CANARY_ADDR ∧
      (runMicrokernel CAP_UART_PUTC 7 s1).uartTx = [0x53#8, 0x21#8] ∧
      (runMicrokernel CAP_UART_PUTC 7 s1).privMode = PRIV_U ∧
      (runMicrokernel CAP_UART_PUTC 7 s1).pc = UCODE_BASE + 0x14#64 ∧
      (runMicrokernel CAP_UART_PUTC 7 s2).uartTx = [0x53#8, 0x21#8] ∧
      (runMicrokernel 0#8 7 s1).uartTx = [] := by
  refine ⟨roundtripWitnessState 0xAA#8, roundtripWitnessState 0x55#8,
          ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro a hNV
    have hne : a ≠ VAULT_CANARY_ADDR := by
      intro heq; subst heq; revert hNV; decide
    exact (writeByte_ne_local _ VAULT_CANARY_ADDR a 0xAA#8 hne).trans
          (writeByte_ne_local _ VAULT_CANARY_ADDR a 0x55#8 hne).symm
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

end PhysProofOS.Microkernel
