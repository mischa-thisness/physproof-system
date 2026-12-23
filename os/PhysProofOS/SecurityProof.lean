import PhysProofISA.Rv64Isa
import PhysProofISA.Sv39Mmu
import PhysProofISA.Sv39Hw

/-!
# PhysProofOS.SecurityProof — P=NP- & P=BQP-Invariant Hardware Isolation & Noninterference

Mechanically verifies the Stage-1 RV64GC hardware-enforced 4-entry locked PMP isolation model
(`PhysProofISA.Rv64.SecureState`) with **0 `sorry`**, **0 custom axioms**, and **0 `ofReduceBool`**
(strictly pure Lean kernel proofs depending only on `⊆ [propext, Classical.choice, Quot.sound]`),
under universal quantification over ALL arbitrary untrusted U-mode binaries/memory and ANY step
count `n : Nat`:

1. `locked_pmp_immutable`: Hardware Lock bit (`L=1`) on PMP2/PMP3 makes their configuration bytes
   and address registers permanently immutable across any `n` steps in ANY privilege mode (`M`/`S`/`U`).
2. `umode_cannot_escalate_or_touch_csrs`: Untrusted U-mode can never modify `pmpcfg0`,
   `pmpaddr0..3`, `mtvec` or `satp`, and can never enter M-mode except via a synchronous hardware
   trap to `mtvec &&& ~~~3`. If no handler is installed (`mtvec = 0`), the trap goes to address 0
   and sets `trapped`.
3. `wx_enforced_umode`: Hardware-locked W^X — U-mode can never execute from the Data Sandbox
   (`0x8000_3000..0x8000_3FFF`, immediate `CAUSE_FETCH_FAULT = 1`) and can never modify a single
   byte of the Code Sandbox (`0x8000_2000..0x8000_2FFF`) across any `n` steps.
4. `umode_vault_integrity`: Across arbitrary U-mode execution for any `n` steps, the M-mode Secret
   Vault (`0x8000_1000..0x8000_1FFF`), M-mode Firmware ROM (`0x8000_0000..0x8000_0FFF`), Code
   Sandbox (`0x8000_2000..0x8000_2FFF`), and UART0 (`0x1000_0000`) are strictly unmodified.
5. `umode_secret_noninterference`: **Unconditional Information-Theoretic Noninterference** —
   any two states agreeing outside the M-mode Secret Vault (`0x8000_1000..0x8000_1FFF`) with
   arbitrary distinct secrets inside the vault produce bit-for-bit identical observable U-mode
   state (`pc`, `regs`, `uData`, `uartTx`, `mcause`, `mepc`, `mtval`, `privMode`, `mcycle`,
   `halted`, `trapped`) after ANY `n` steps of ANY U-mode program, yielding zero mutual information
   even against an unbounded `P = NP` or `P = BQP` adversary.
-/

namespace PhysProofOS.SecurityProof

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu

/-! ### Section 1: Pure Kernel-Checked Stage-1 PMP Region & Hardware Lock Lemmas -/

theorem stage1_pmp2_locked : pmpEntryLocked STAGE1_PMPCFG0 ⟨2, by decide⟩ = true := by
  decide

theorem stage1_pmp3_locked : pmpEntryLocked STAGE1_PMPCFG0 ⟨3, by decide⟩ = true := by
  decide

private theorem extractLsb'_byte_pack (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 0 8 = b0 ∧
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 8 8 = b1 ∧
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 16 8 = b2 ∧
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 24 8 = b3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
    split <;> try omega
    try (split <;> try omega)
    try (split <;> try omega)
    try (split <;> try omega)
    try (congr 1; omega)

theorem writePmpCfg0Locked_preserves_locked (oldCfg newCfg : BitVec 64) (idx : Fin 4)
    (hL : pmpEntryLocked oldCfg idx = true) :
    pmpCfgByte (writePmpCfg0Locked oldCfg newCfg) idx = pmpCfgByte oldCfg idx := by
  unfold writePmpCfg0Locked
  dsimp only
  have hpack := extractLsb'_byte_pack
    (mergePmpCfgByte (oldCfg.extractLsb' 56 8) (newCfg.extractLsb' 56 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 48 8) (newCfg.extractLsb' 48 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 40 8) (newCfg.extractLsb' 40 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 32 8) (newCfg.extractLsb' 32 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 24 8) (newCfg.extractLsb' 24 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 16 8) (newCfg.extractLsb' 16 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 8 8)  (newCfg.extractLsb' 8 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 0 8)  (newCfg.extractLsb' 0 8))
  match idx with
  | ⟨0, _⟩ =>
    simp only [pmpCfgByte, pmpEntryLocked] at hL ⊢
    rw [hpack.1]; simp [mergePmpCfgByte, hL]
  | ⟨1, _⟩ =>
    simp only [pmpCfgByte, pmpEntryLocked] at hL ⊢
    rw [hpack.2.1]; simp [mergePmpCfgByte, hL]
  | ⟨2, _⟩ =>
    simp only [pmpCfgByte, pmpEntryLocked] at hL ⊢
    rw [hpack.2.2.1]; simp [mergePmpCfgByte, hL]
  | ⟨3, _⟩ =>
    simp only [pmpCfgByte, pmpEntryLocked] at hL ⊢
    rw [hpack.2.2.2]; simp [mergePmpCfgByte, hL]

/-- Under Stage-1 PMP, U-mode instruction fetch (`PMP_X`) is allowed iff `a` is in Code Sandbox. -/
theorem stage1_pmp_umode_exec_iff (a : BitVec 64) :
    pmpAllowRaw PRIV_U STAGE1_PMPCFG0 STAGE1_PMPADDR0 STAGE1_PMPADDR1 STAGE1_PMPADDR2 STAGE1_PMPADDR3 a PMP_X =
      inUCode a := by
  have hred : pmpAllowRaw PRIV_U STAGE1_PMPCFG0 STAGE1_PMPADDR0 STAGE1_PMPADDR1 STAGE1_PMPADDR2 STAGE1_PMPADDR3 a PMP_X =
      (if napotMatch STAGE1_PMPADDR0 a then false
       else if napotMatch STAGE1_PMPADDR1 a then false
       else if napotMatch STAGE1_PMPADDR2 a then true
       else if napotMatch STAGE1_PMPADDR3 a then false
       else false) := rfl
  rw [hred, stage1_napot0_iff, stage1_napot1_iff, stage1_napot2_iff, stage1_napot3_iff]
  cases hc : inUCode a
  · cases inMModeRom a <;> cases inVault a <;> cases inUData a <;> rfl
  · rw [inUCode_not_inMModeRom a hc, inUCode_not_inVault a hc]
    rfl

/-- Under Stage-1 PMP, U-mode load (`PMP_R`) is allowed iff `a` is in Code Sandbox or Data Sandbox. -/
theorem stage1_pmp_umode_read_iff (a : BitVec 64) :
    pmpAllowRaw PRIV_U STAGE1_PMPCFG0 STAGE1_PMPADDR0 STAGE1_PMPADDR1 STAGE1_PMPADDR2 STAGE1_PMPADDR3 a PMP_R =
      (inUCode a || inUData a) := by
  have hred : pmpAllowRaw PRIV_U STAGE1_PMPCFG0 STAGE1_PMPADDR0 STAGE1_PMPADDR1 STAGE1_PMPADDR2 STAGE1_PMPADDR3 a PMP_R =
      (if napotMatch STAGE1_PMPADDR0 a then false
       else if napotMatch STAGE1_PMPADDR1 a then false
       else if napotMatch STAGE1_PMPADDR2 a then true
       else if napotMatch STAGE1_PMPADDR3 a then true
       else false) := rfl
  rw [hred, stage1_napot0_iff, stage1_napot1_iff, stage1_napot2_iff, stage1_napot3_iff]
  cases hc : inUCode a
  · cases hd : inUData a
    · cases inMModeRom a <;> cases inVault a <;> rfl
    · rw [inUData_not_inMModeRom a hd, inUData_not_inVault a hd]
      rfl
  · rw [inUCode_not_inMModeRom a hc, inUCode_not_inVault a hc]
    rfl

/-- Under Stage-1 PMP, U-mode store (`PMP_W`) is allowed iff `a` is in Data Sandbox. -/
theorem stage1_pmp_umode_write_iff (a : BitVec 64) :
    pmpAllowRaw PRIV_U STAGE1_PMPCFG0 STAGE1_PMPADDR0 STAGE1_PMPADDR1 STAGE1_PMPADDR2 STAGE1_PMPADDR3 a PMP_W =
      inUData a := by
  have hred : pmpAllowRaw PRIV_U STAGE1_PMPCFG0 STAGE1_PMPADDR0 STAGE1_PMPADDR1 STAGE1_PMPADDR2 STAGE1_PMPADDR3 a PMP_W =
      (if napotMatch STAGE1_PMPADDR0 a then false
       else if napotMatch STAGE1_PMPADDR1 a then false
       else if napotMatch STAGE1_PMPADDR2 a then false
       else if napotMatch STAGE1_PMPADDR3 a then true
       else false) := rfl
  rw [hred, stage1_napot0_iff, stage1_napot1_iff, stage1_napot2_iff, stage1_napot3_iff]
  cases hd : inUData a
  · cases inMModeRom a <;> cases inVault a <;> cases inUCode a <;> rfl
  · rw [inUData_not_inMModeRom a hd, inUData_not_inVault a hd, inUData_not_inUCode a hd]
    rfl

theorem pmpAllow_stage1_umode_exec (st : SecureState) (a : BitVec 64)
    (hPmp : stage1PmpActive st) (hU : st.privMode = PRIV_U) :
    pmpAllow st a PMP_X = inUCode a := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3⟩
  unfold pmpAllow
  rw [hU, hcfg, ha0, ha1, ha2, ha3]
  exact stage1_pmp_umode_exec_iff a

theorem pmpAllow_stage1_umode_read (st : SecureState) (a : BitVec 64)
    (hPmp : stage1PmpActive st) (hU : st.privMode = PRIV_U) :
    pmpAllow st a PMP_R = (inUCode a || inUData a) := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3⟩
  unfold pmpAllow
  rw [hU, hcfg, ha0, ha1, ha2, ha3]
  exact stage1_pmp_umode_read_iff a

theorem pmpAllow_stage1_umode_write (st : SecureState) (a : BitVec 64)
    (hPmp : stage1PmpActive st) (hU : st.privMode = PRIV_U) :
    pmpAllow st a PMP_W = inUData a := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3⟩
  unfold pmpAllow
  rw [hU, hcfg, ha0, ha1, ha2, ha3]
  exact stage1_pmp_umode_write_iff a

/-! ### Section 2: Clean Projection Lemmas -/

@[simp] private theorem writeRegSecure_pmpcfg0 (st : SecureState) (r : BitVec 5) (v : BitVec 64) :
    (writeRegSecure st r v).pmpcfg0 = st.pmpcfg0 := by unfold writeRegSecure; split <;> rfl
@[simp] private theorem writeRegSecure_pmpaddr0 (st : SecureState) (r : BitVec 5) (v : BitVec 64) :
    (writeRegSecure st r v).pmpaddr0 = st.pmpaddr0 := by unfold writeRegSecure; split <;> rfl
@[simp] private theorem writeRegSecure_pmpaddr1 (st : SecureState) (r : BitVec 5) (v : BitVec 64) :
    (writeRegSecure st r v).pmpaddr1 = st.pmpaddr1 := by unfold writeRegSecure; split <;> rfl
@[simp] private theorem writeRegSecure_pmpaddr2 (st : SecureState) (r : BitVec 5) (v : BitVec 64) :
    (writeRegSecure st r v).pmpaddr2 = st.pmpaddr2 := by unfold writeRegSecure; split <;> rfl
@[simp] private theorem writeRegSecure_pmpaddr3 (st : SecureState) (r : BitVec 5) (v : BitVec 64) :
    (writeRegSecure st r v).pmpaddr3 = st.pmpaddr3 := by unfold writeRegSecure; split <;> rfl
@[simp] private theorem writeRegSecure_mtvec (st : SecureState) (r : BitVec 5) (v : BitVec 64) :
    (writeRegSecure st r v).mtvec = st.mtvec := by unfold writeRegSecure; split <;> rfl
@[simp] private theorem writeRegSecure_satp (st : SecureState) (r : BitVec 5) (v : BitVec 64) :
    (writeRegSecure st r v).satp = st.satp := by unfold writeRegSecure; split <;> rfl
@[simp] private theorem writeRegSecure_privMode (st : SecureState) (r : BitVec 5) (v : BitVec 64) :
    (writeRegSecure st r v).privMode = st.privMode := by unfold writeRegSecure; split <;> rfl
@[simp] private theorem writeRegSecure_mem (st : SecureState) (r : BitVec 5) (v : BitVec 64) :
    (writeRegSecure st r v).mem = st.mem := by unfold writeRegSecure; split <;> rfl
@[simp] private theorem writeRegSecure_uartTx (st : SecureState) (r : BitVec 5) (v : BitVec 64) :
    (writeRegSecure st r v).uartTx = st.uartTx := by unfold writeRegSecure; split <;> rfl
@[simp] private theorem writeRegSecure_pmpAddrAt (st : SecureState) (r : BitVec 5) (v : BitVec 64) (idx : Fin 4) :
    pmpAddrAt (writeRegSecure st r v) idx = pmpAddrAt st idx := by
  match idx with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [pmpAddrAt]

@[simp] private theorem noRetire_pc (st : SecureState) : (noRetire st).pc = st.pc := rfl
@[simp] private theorem noRetire_regs (st : SecureState) : (noRetire st).regs = st.regs := rfl
@[simp] private theorem noRetire_mem (st : SecureState) : (noRetire st).mem = st.mem := rfl
@[simp] private theorem noRetire_pmpcfg0 (st : SecureState) : (noRetire st).pmpcfg0 = st.pmpcfg0 := rfl
@[simp] private theorem noRetire_pmpaddr0 (st : SecureState) : (noRetire st).pmpaddr0 = st.pmpaddr0 := rfl
@[simp] private theorem noRetire_pmpaddr1 (st : SecureState) : (noRetire st).pmpaddr1 = st.pmpaddr1 := rfl
@[simp] private theorem noRetire_pmpaddr2 (st : SecureState) : (noRetire st).pmpaddr2 = st.pmpaddr2 := rfl
@[simp] private theorem noRetire_pmpaddr3 (st : SecureState) : (noRetire st).pmpaddr3 = st.pmpaddr3 := rfl
@[simp] private theorem noRetire_mstatus (st : SecureState) : (noRetire st).mstatus = st.mstatus := rfl
@[simp] private theorem noRetire_mtvec (st : SecureState) : (noRetire st).mtvec = st.mtvec := rfl
@[simp] private theorem noRetire_mepc (st : SecureState) : (noRetire st).mepc = st.mepc := rfl
@[simp] private theorem noRetire_satp (st : SecureState) : (noRetire st).satp = st.satp := rfl
@[simp] private theorem noRetire_mcycle (st : SecureState) : (noRetire st).mcycle = st.mcycle := rfl
@[simp] private theorem noRetire_privMode (st : SecureState) : (noRetire st).privMode = st.privMode := rfl
@[simp] private theorem noRetire_uartTx (st : SecureState) : (noRetire st).uartTx = st.uartTx := rfl
@[simp] private theorem noRetire_pmpAddrAt (st : SecureState) (idx : Fin 4) : pmpAddrAt (noRetire st) idx = pmpAddrAt st idx := rfl
@[simp] private theorem trapSecure_pmpcfg0 (st : SecureState) (c t : BitVec 64) :
    (trapSecure st c t).pmpcfg0 = st.pmpcfg0 := by unfold trapSecure; split <;> rfl
@[simp] private theorem trapSecure_pmpaddr0 (st : SecureState) (c t : BitVec 64) :
    (trapSecure st c t).pmpaddr0 = st.pmpaddr0 := by unfold trapSecure; split <;> rfl
@[simp] private theorem trapSecure_pmpaddr1 (st : SecureState) (c t : BitVec 64) :
    (trapSecure st c t).pmpaddr1 = st.pmpaddr1 := by unfold trapSecure; split <;> rfl
@[simp] private theorem trapSecure_pmpaddr2 (st : SecureState) (c t : BitVec 64) :
    (trapSecure st c t).pmpaddr2 = st.pmpaddr2 := by unfold trapSecure; split <;> rfl
@[simp] private theorem trapSecure_pmpaddr3 (st : SecureState) (c t : BitVec 64) :
    (trapSecure st c t).pmpaddr3 = st.pmpaddr3 := by unfold trapSecure; split <;> rfl
@[simp] private theorem trapSecure_mtvec (st : SecureState) (c t : BitVec 64) :
    (trapSecure st c t).mtvec = st.mtvec := by unfold trapSecure; split <;> rfl
@[simp] private theorem trapSecure_satp (st : SecureState) (c t : BitVec 64) :
    (trapSecure st c t).satp = st.satp := by unfold trapSecure; split <;> rfl
@[simp] private theorem trapSecure_mem (st : SecureState) (c t : BitVec 64) :
    (trapSecure st c t).mem = st.mem := by unfold trapSecure; split <;> rfl
@[simp] private theorem trapSecure_uartTx (st : SecureState) (c t : BitVec 64) :
    (trapSecure st c t).uartTx = st.uartTx := by unfold trapSecure; split <;> rfl
@[simp] private theorem trapSecure_pmpAddrAt (st : SecureState) (c t : BitVec 64) (idx : Fin 4) :
    pmpAddrAt (trapSecure st c t) idx = pmpAddrAt st idx := by
  match idx with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [pmpAddrAt]

private theorem ite_mem {c : Prop} [Decidable c] {a b : SecureState} {m : BitVec 64 → BitVec 8}
    (ha : a.mem = m) (hb : b.mem = m) : (if c then a else b).mem = m := by
  split <;> assumption

private theorem ite_uartTx {c : Prop} [Decidable c] {a b : SecureState} {u : List (BitVec 8)}
    (ha : a.uartTx = u) (hb : b.uartTx = u) : (if c then a else b).uartTx = u := by
  split <;> assumption

@[simp] private theorem writeCsrSecure_mem (st : SecureState) (csr : BitVec 12) (v : BitVec 64) :
    (writeCsrSecure st csr v).mem = st.mem := by
  unfold writeCsrSecure; dsimp only
  repeat (first | rfl | apply ite_mem)

@[simp] private theorem writeCsrSecure_uartTx (st : SecureState) (csr : BitVec 12) (v : BitVec 64) :
    (writeCsrSecure st csr v).uartTx = st.uartTx := by
  unfold writeCsrSecure; dsimp only
  repeat (first | rfl | apply ite_uartTx)

@[simp] private theorem pmpAddrAt_withPc (st : SecureState) (p : BitVec 64) (idx : Fin 4) :
    pmpAddrAt { st with pc := p } idx = pmpAddrAt st idx := by
  match idx with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

@[simp] private theorem pmpAddrAt_bumpCycle (st : SecureState) (idx : Fin 4) :
    pmpAddrAt { st with mcycle := st.mcycle + 1 } idx = pmpAddrAt st idx := by
  match idx with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private theorem storeByteSecure_pmp_eq (st st' : SecureState) (pa : BitVec 64) (v : BitVec 8)
    (h : storeByteSecure st pa v = some st') :
    st'.pmpcfg0 = st.pmpcfg0 ∧
    st'.pmpaddr0 = st.pmpaddr0 ∧
    st'.pmpaddr1 = st.pmpaddr1 ∧
    st'.pmpaddr2 = st.pmpaddr2 ∧
    st'.pmpaddr3 = st.pmpaddr3 ∧
    st'.mtvec = st.mtvec ∧
    st'.satp = st.satp ∧
    st'.privMode = st.privMode := by
  unfold storeByteSecure at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split at h
        · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · cases h

/-! ### Section 3: Hardware PMP Lock Immutability (`locked_pmp_immutable`) -/

private theorem pmpAddrAt_eq {a b : SecureState} (idx : Fin 4)
    (h0 : a.pmpaddr0 = b.pmpaddr0) (h1 : a.pmpaddr1 = b.pmpaddr1)
    (h2 : a.pmpaddr2 = b.pmpaddr2) (h3 : a.pmpaddr3 = b.pmpaddr3) :
    pmpAddrAt a idx = pmpAddrAt b idx := by
  match idx with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2 | ⟨3, _⟩ => exact h3

private theorem ite_locked {c : Prop} [Decidable c] {a b : SecureState} {idx : Fin 4}
    {cfg : BitVec 8} {pa : BitVec 64}
    (ha : pmpCfgByte a.pmpcfg0 idx = cfg ∧ pmpAddrAt a idx = pa)
    (hb : pmpCfgByte b.pmpcfg0 idx = cfg ∧ pmpAddrAt b idx = pa) :
    pmpCfgByte (if c then a else b).pmpcfg0 idx = cfg ∧ pmpAddrAt (if c then a else b) idx = pa := by
  split <;> assumption

private theorem ite_mem_uart {c : Prop} [Decidable c] {a b : SecureState} {addr : BitVec 64}
    {m : BitVec 8} {u : List (BitVec 8)}
    (ha : a.mem addr = m ∧ a.uartTx = u)
    (hb : b.mem addr = m ∧ b.uartTx = u) :
    (if c then a else b).mem addr = m ∧ (if c then a else b).uartTx = u := by
  split <;> assumption

theorem writeCsrSecure_preserves_locked (st : SecureState) (csr : BitVec 12) (v : BitVec 64)
    (idx : Fin 4) (hL : pmpEntryLocked st.pmpcfg0 idx = true) :
    pmpCfgByte (writeCsrSecure st csr v).pmpcfg0 idx = pmpCfgByte st.pmpcfg0 idx ∧
    pmpAddrAt (writeCsrSecure st csr v) idx = pmpAddrAt st idx := by
  unfold writeCsrSecure
  dsimp only
  apply ite_locked
  · exact ⟨rfl, pmpAddrAt_eq idx rfl rfl rfl rfl⟩
  apply ite_locked
  · exact ⟨rfl, pmpAddrAt_eq idx rfl rfl rfl rfl⟩
  apply ite_locked
  · exact ⟨rfl, pmpAddrAt_eq idx rfl rfl rfl rfl⟩
  apply ite_locked
  · exact ⟨rfl, pmpAddrAt_eq idx rfl rfl rfl rfl⟩
  apply ite_locked
  · exact ⟨rfl, pmpAddrAt_eq idx rfl rfl rfl rfl⟩
  apply ite_locked
  · exact ⟨writePmpCfg0Locked_preserves_locked st.pmpcfg0 v idx hL, pmpAddrAt_eq idx rfl rfl rfl rfl⟩
  apply ite_locked
  · by_cases hl : pmpAddrLocked st.pmpcfg0 ⟨0, by decide⟩ = true
    · simp only [hl, ↓reduceIte, and_self]
    · have hlf : pmpAddrLocked st.pmpcfg0 ⟨0, by decide⟩ = false := Bool.eq_false_iff.mpr hl
      simp only [hlf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      match idx with | ⟨0, _⟩ => exact absurd (pmpAddrLocked_of_locked hL) hl | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  apply ite_locked
  · by_cases hl : pmpAddrLocked st.pmpcfg0 ⟨1, by decide⟩ = true
    · simp only [hl, ↓reduceIte, and_self]
    · have hlf : pmpAddrLocked st.pmpcfg0 ⟨1, by decide⟩ = false := Bool.eq_false_iff.mpr hl
      simp only [hlf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      match idx with | ⟨1, _⟩ => exact absurd (pmpAddrLocked_of_locked hL) hl | ⟨0, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  apply ite_locked
  · by_cases hl : pmpAddrLocked st.pmpcfg0 ⟨2, by decide⟩ = true
    · simp only [hl, ↓reduceIte, and_self]
    · have hlf : pmpAddrLocked st.pmpcfg0 ⟨2, by decide⟩ = false := Bool.eq_false_iff.mpr hl
      simp only [hlf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      match idx with | ⟨2, _⟩ => exact absurd (pmpAddrLocked_of_locked hL) hl | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ => rfl
  apply ite_locked
  · by_cases hl : pmpAddrLocked st.pmpcfg0 ⟨3, by decide⟩ = true
    · simp only [hl, ↓reduceIte, and_self]
    · have hlf : pmpAddrLocked st.pmpcfg0 ⟨3, by decide⟩ = false := Bool.eq_false_iff.mpr hl
      simp only [hlf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      match idx with | ⟨3, _⟩ => exact absurd (pmpAddrLocked_of_locked hL) hl | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  apply ite_locked
  · exact ⟨rfl, pmpAddrAt_eq idx rfl rfl rfl rfl⟩
  apply ite_locked
  · exact ⟨rfl, pmpAddrAt_eq idx rfl rfl rfl rfl⟩
  exact ⟨rfl, pmpAddrAt_eq idx rfl rfl rfl rfl⟩

private theorem locked_after_writeReg_writeCsr_bump {st : SecureState} {r : BitVec 5} {old v p : BitVec 64}
    {csr : BitVec 12} {idx : Fin 4} (hL : pmpEntryLocked st.pmpcfg0 idx = true) :
    pmpCfgByte { writeCsrSecure (writeRegSecure { st with mcycle := st.mcycle + 1 } r old) csr v with pc := p }.pmpcfg0 idx =
      pmpCfgByte st.pmpcfg0 idx ∧
    pmpAddrAt { writeCsrSecure (writeRegSecure { st with mcycle := st.mcycle + 1 } r old) csr v with pc := p } idx =
      pmpAddrAt st idx := by
  have hL' : pmpEntryLocked (writeRegSecure { st with mcycle := st.mcycle + 1 } r old).pmpcfg0 idx = true := by
    simpa using hL
  have hc := writeCsrSecure_preserves_locked (writeRegSecure { st with mcycle := st.mcycle + 1 } r old) csr v idx hL'
  rw [pmpAddrAt_withPc]
  exact ⟨by simpa using hc.1, by simpa using hc.2⟩

/-- Single-step locked PMP immutability across ALL instructions and ALL privilege modes (`M`/`S`/`U`). -/
theorem stepSecure_preserves_locked (st : SecureState) (idx : Fin 4)
    (hL : pmpEntryLocked st.pmpcfg0 idx = true) :
    pmpCfgByte (stepSecure st).pmpcfg0 idx = pmpCfgByte st.pmpcfg0 idx ∧
    pmpAddrAt (stepSecure st) idx = pmpAddrAt st idx := by
  unfold stepSecure
  apply ite_locked
  · exact ⟨rfl, rfl⟩
  apply ite_locked
  · exact ⟨by simp, by simp⟩
  dsimp only
  generalize hdec : decode (readU32 st.mem st.pc) = insn
  cases insn with
  | lui _ _ | auipc _ _ | addi _ _ _ | slti _ _ _ | sltiu _ _ _
  | xori _ _ _ | ori _ _ _ | andi _ _ _ | slli _ _ _ | srli _ _ _ | srai _ _ _
  | add _ _ _ | sub _ _ _ | sll _ _ _ | slt _ _ _ | sltu _ _ _ | xor _ _ _
  | srl _ _ _ | sra _ _ _ | or _ _ _ | and _ _ _ =>
    exact ⟨by simp, pmpAddrAt_eq idx (by simp) (by simp) (by simp) (by simp)⟩
  | jal _ _ | jalr _ _ _
  | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
    apply ite_locked <;>
      exact ⟨by simp, pmpAddrAt_eq idx (by simp) (by simp) (by simp) (by simp)⟩
  | lb _ _ _ | lbu _ _ _ =>
    dsimp only
    cases loadByteSecure { st with mcycle := st.mcycle + 1 } _ with
    | some _ => exact ⟨by simp, pmpAddrAt_eq idx (by simp) (by simp) (by simp) (by simp)⟩
    | none   => exact ⟨by simp, pmpAddrAt_eq idx (by simp) (by simp) (by simp) (by simp)⟩
  | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
    dsimp only
    apply ite_locked
    · exact ⟨by simp, pmpAddrAt_eq idx (by simp) (by simp) (by simp) (by simp)⟩
    · exact ⟨by simp, pmpAddrAt_eq idx (by simp) (by simp) (by simp) (by simp)⟩
  | sb _ _ _ =>
    dsimp only
    cases hsb : storeByteSecure { st with mcycle := st.mcycle + 1 } _ _ with
    | some st2 =>
      have hs := storeByteSecure_pmp_eq _ _ _ _ hsb
      exact ⟨by simpa using congrArg (fun c => pmpCfgByte c idx) hs.1,
             pmpAddrAt_eq idx hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1⟩
    | none =>
      exact ⟨by simp, pmpAddrAt_eq idx (by simp) (by simp) (by simp) (by simp)⟩
  | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
    dsimp only
    apply ite_locked
    · exact ⟨rfl, pmpAddrAt_eq idx rfl rfl rfl rfl⟩
    · exact ⟨by simp, pmpAddrAt_eq idx (by simp) (by simp) (by simp) (by simp)⟩
  | csrrw _ _ _ | csrrwi _ _ _ =>
    dsimp only
    apply ite_locked
    · exact ⟨by simp, pmpAddrAt_eq idx (by simp) (by simp) (by simp) (by simp)⟩
    · exact locked_after_writeReg_writeCsr_bump hL
  | csrrs _ _ _ | csrrc _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
    dsimp only
    apply ite_locked
    · exact ⟨by simp, pmpAddrAt_eq idx (by simp) (by simp) (by simp) (by simp)⟩
    · dsimp only
      refine ⟨?_, ?_⟩
      · split
        · exact (locked_after_writeReg_writeCsr_bump hL).1
        · simp
      · split
        · exact (locked_after_writeReg_writeCsr_bump hL).2
        · exact pmpAddrAt_eq idx (by simp) (by simp) (by simp) (by simp)
  | ecall | ebreak | illegal _ =>
    exact ⟨by simp, pmpAddrAt_eq idx (by simp) (by simp) (by simp) (by simp)⟩
  | wfi | mret =>
    apply ite_locked
    · exact ⟨by simp, pmpAddrAt_eq idx (by simp) (by simp) (by simp) (by simp)⟩
    · exact ⟨rfl, pmpAddrAt_eq idx rfl rfl rfl rfl⟩

/-- Multi-step immutability for ANY locked PMP entry `idx : Fin 4` across ANY `n : Nat` cycles
    in ANY privilege mode (`M`/`S`/`U`) and ANY memory contents. -/
theorem locked_pmp_immutable_any (n : Nat) (st : SecureState) (idx : Fin 4)
    (hL : pmpEntryLocked st.pmpcfg0 idx = true) :
    pmpCfgByte (runSecure n st).pmpcfg0 idx = pmpCfgByte st.pmpcfg0 idx ∧
    pmpAddrAt (runSecure n st) idx = pmpAddrAt st idx := by
  induction n generalizing st with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h1 := stepSecure_preserves_locked st idx hL
    have hL1 : pmpEntryLocked (stepSecure st).pmpcfg0 idx = true := by
      unfold pmpEntryLocked
      rw [h1.1]
      exact hL
    have h2 := ih (stepSecure st) hL1
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- Theorem 1 (`locked_pmp_immutable`): Once `L=1` is set on PMP2 and PMP3 (e.g., Stage-1 W^X
    Code & Data Sandboxes), NO sequence of `n : Nat` instructions in either M-mode or U-mode can
    ever alter `pmpcfg0` bytes 2/3 or `pmpaddr2`/`pmpaddr3` until hardware reset. -/
theorem locked_pmp_immutable (n : Nat) (st : SecureState)
    (hL2 : pmpEntryLocked st.pmpcfg0 ⟨2, by decide⟩ = true)
    (hL3 : pmpEntryLocked st.pmpcfg0 ⟨3, by decide⟩ = true) :
    pmpCfgByte (runSecure n st).pmpcfg0 ⟨2, by decide⟩ = pmpCfgByte st.pmpcfg0 ⟨2, by decide⟩ ∧
    pmpCfgByte (runSecure n st).pmpcfg0 ⟨3, by decide⟩ = pmpCfgByte st.pmpcfg0 ⟨3, by decide⟩ ∧
    (runSecure n st).pmpaddr2 = st.pmpaddr2 ∧
    (runSecure n st).pmpaddr3 = st.pmpaddr3 := by
  have h2 := locked_pmp_immutable_any n st ⟨2, by decide⟩ hL2
  have h3 := locked_pmp_immutable_any n st ⟨3, by decide⟩ hL3
  exact ⟨h2.1, h3.1, h2.2, h3.2⟩

/-! ### Section 4: Privilege Isolation & CSR Immutability (`umode_cannot_escalate_or_touch_csrs`) -/

private theorem csr_ne_of_priv (csr c : BitVec 12) (h : ¬ (PRIV_U < csrMinPriv csr))
    (hc : PRIV_U < csrMinPriv c) : (csr == c) = false := by
  cases heq : (csr == c)
  · rfl
  · exfalso
    have h1 := beq_iff_eq.mp heq
    subst h1
    exact h hc

private theorem csr_umode_not_privileged (csr : BitVec 12) (h : ¬ (PRIV_U < csrMinPriv csr)) :
    (csr == CSR_MSTATUS) = false ∧
    (csr == CSR_MTVEC) = false ∧
    (csr == CSR_MEPC) = false ∧
    (csr == CSR_MCAUSE) = false ∧
    (csr == CSR_MTVAL) = false ∧
    (csr == CSR_PMPCFG0) = false ∧
    (csr == CSR_PMPADDR0) = false ∧
    (csr == CSR_PMPADDR1) = false ∧
    (csr == CSR_PMPADDR2) = false ∧
    (csr == CSR_PMPADDR3) = false ∧
    (csr == CSR_SATP) = false :=
  ⟨csr_ne_of_priv csr CSR_MSTATUS  h (by decide),
   csr_ne_of_priv csr CSR_MTVEC    h (by decide),
   csr_ne_of_priv csr CSR_MEPC     h (by decide),
   csr_ne_of_priv csr CSR_MCAUSE   h (by decide),
   csr_ne_of_priv csr CSR_MTVAL    h (by decide),
   csr_ne_of_priv csr CSR_PMPCFG0  h (by decide),
   csr_ne_of_priv csr CSR_PMPADDR0 h (by decide),
   csr_ne_of_priv csr CSR_PMPADDR1 h (by decide),
   csr_ne_of_priv csr CSR_PMPADDR2 h (by decide),
   csr_ne_of_priv csr CSR_PMPADDR3 h (by decide),
   csr_ne_of_priv csr CSR_SATP     h (by decide)⟩

private theorem writeAux_umode_noop (a : Stage3Aux) (cnt : BitVec 64) (csr : BitVec 12) (v : BitVec 64)
    (h : ¬ (PRIV_U < csrMinPriv csr)) : writeAux a cnt csr v = a := by
  unfold writeAux
  simp [csr_ne_of_priv csr CSR_MSCRATCH h (by decide), csr_ne_of_priv csr CSR_MENVCFG h (by decide),
    csr_ne_of_priv csr CSR_SENVCFG h (by decide), csr_ne_of_priv csr CSR_STVEC h (by decide),
    csr_ne_of_priv csr CSR_SSCRATCH h (by decide), csr_ne_of_priv csr CSR_SEPC h (by decide),
    csr_ne_of_priv csr CSR_SCAUSE h (by decide), csr_ne_of_priv csr CSR_STVAL h (by decide),
    csr_ne_of_priv csr CSR_MCYCLE h (by decide), csr_ne_of_priv csr CSR_MINSTRET h (by decide)]

theorem writeCsrSecure_umode_noop (st : SecureState) (csr : BitVec 12) (v : BitVec 64)
    (h : ¬ (PRIV_U < csrMinPriv csr)) :
    writeCsrSecure st csr v = st := by
  rcases csr_umode_not_privileged csr h with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  unfold writeCsrSecure
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, csr_ne_of_priv csr CSR_SSTATUS h (by decide),
    writeAux_umode_noop _ _ csr v h]

private theorem trapSecure_enters_mmode (st : SecureState) (cause tval : BitVec 64) :
    (st.mtvec ≠ 0#64 ∨ (trapSecure st cause tval).trapped = true) ∧
    (trapSecure st cause tval).privMode = PRIV_M ∧
    (trapSecure st cause tval).pc = (st.mtvec &&& ~~~3#64) ∧
    (trapSecure st cause tval).mepc = st.pc := by
  unfold trapSecure
  split
  · rename_i hne
    exact ⟨Or.inl (fun heq => by simp [heq] at hne), rfl, rfl, rfl⟩
  · exact ⟨Or.inr rfl, rfl, rfl, rfl⟩

private theorem dataView_of_ne_m {st : SecureState} (h : st.privMode ≠ PRIV_M) : st.dataView = st := by
  unfold SecureState.dataView; rw [effectivePriv_of_ne_m h]

private theorem csrPriv_of_lt {priv : BitVec 2} (ms : BitVec 64) {csr : BitVec 12} (h : priv < csrMinPriv csr) :
    priv < csrPriv ms csr := by
  unfold csrPriv
  split
  · revert h; generalize csrMinPriv csr = p; revert priv p; decide
  · exact h

/-- Theorem 2 (`umode_cannot_escalate_or_touch_csrs`): From ANY U-mode state, a single step of
    ANY instruction can NEVER modify `pmpcfg0`, `pmpaddr0..3`, `mtvec`, or `satp`, and can NEVER
    leave U-mode except via a synchronous hardware trap to `mtvec &&& ~~~3` with `mepc = pc`.
    With `mtvec = 0` (no handler) the trap enters M-mode at address 0 and sets `trapped`. -/
theorem umode_cannot_escalate_or_touch_csrs (st : SecureState) (hU : st.privMode = PRIV_U) :
    let st' := stepSecure st
    st'.pmpcfg0 = st.pmpcfg0 ∧
    st'.pmpaddr0 = st.pmpaddr0 ∧
    st'.pmpaddr1 = st.pmpaddr1 ∧
    st'.pmpaddr2 = st.pmpaddr2 ∧
    st'.pmpaddr3 = st.pmpaddr3 ∧
    st'.mtvec = st.mtvec ∧
    st'.satp = st.satp ∧
    (st'.privMode = PRIV_U ∨
      ((st.mtvec ≠ 0#64 ∨ st'.trapped = true) ∧ st'.privMode = PRIV_M ∧ st'.pc = (st.mtvec &&& ~~~3#64) ∧ st'.mepc = st.pc)) := by
  dsimp only
  unfold stepSecure
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl hU⟩
  · split
    · exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
             Or.inr (trapSecure_enters_mmode st CAUSE_FETCH_FAULT st.pc)⟩
    · dsimp only
      generalize hdec : decode (readU32 st.mem st.pc) = insn
      cases insn with
      | lui _ _ | auipc _ _ | addi _ _ _ | slti _ _ _ | sltiu _ _ _
      | xori _ _ _ | ori _ _ _ | andi _ _ _ | slli _ _ _ | srli _ _ _ | srai _ _ _
      | add _ _ _ | sub _ _ _ | sll _ _ _ | slt _ _ _ | sltu _ _ _ | xor _ _ _
      | srl _ _ _ | sra _ _ _ | or _ _ _ | and _ _ _ =>
        exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
               Or.inl (by simp [hU])⟩
      | jal _ _ | jalr _ _ _
      | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
        dsimp only
        split
        · exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                 Or.inr (trapSecure_enters_mmode (noRetire { st with mcycle := st.mcycle + 1 }) _ _)⟩
        · exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                 Or.inl (by simp [hU])⟩
      | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
        dsimp only
        split
        · exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                 Or.inl (by simp [hU])⟩
        · exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                 Or.inr (trapSecure_enters_mmode (noRetire { st with mcycle := st.mcycle + 1 }) _ _)⟩
      | sb _ _ _ =>
        dsimp only
        cases hsb : storeByteSecure { st with mcycle := st.mcycle + 1 } _ _ with
        | some st2 =>
          have hs := storeByteSecure_pmp_eq _ _ _ _ hsb
          exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
                 hs.2.2.2.2.2.2.1, Or.inl (hs.2.2.2.2.2.2.2.trans hU)⟩
        | none =>
          exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                 Or.inr (trapSecure_enters_mmode (noRetire { st with mcycle := st.mcycle + 1 }) _ _)⟩
      | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
        dsimp only
        split
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl hU⟩
        · exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                 Or.inr (trapSecure_enters_mmode (noRetire { st with mcycle := st.mcycle + 1 }) _ _)⟩
      | csrrw rd rs1 csr | csrrwi rd rs1 csr =>
        dsimp only
        split
        · exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                 Or.inr (trapSecure_enters_mmode (noRetire { st with mcycle := st.mcycle + 1 }) _ _)⟩
        · rename_i hok
          have hnotlt : ¬ (PRIV_U < csrMinPriv csr) := by
            intro hlt
            apply hok
            simp [hU, csrPriv_of_lt st.mstatus hlt]
          rw [writeCsrSecure_umode_noop _ csr _ hnotlt]
          exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                 Or.inl (by simp [hU])⟩
      | csrrs rd rs1 csr | csrrc rd rs1 csr | csrrsi rd rs1 csr | csrrci rd rs1 csr =>
        dsimp only
        split
        · exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                 Or.inr (trapSecure_enters_mmode (noRetire { st with mcycle := st.mcycle + 1 }) _ _)⟩
        · rename_i hok
          have hnotlt : ¬ (PRIV_U < csrMinPriv csr) := by
            intro hlt
            apply hok
            simp [hU, csrPriv_of_lt st.mstatus hlt]
          split
          · rw [writeCsrSecure_umode_noop _ csr _ hnotlt]
            exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                   Or.inl (by simp [hU])⟩
          · exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                   Or.inl (by simp [hU])⟩
      | ecall | ebreak | illegal _ =>
        exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
               Or.inr (trapSecure_enters_mmode (noRetire { st with mcycle := st.mcycle + 1 }) _ _)⟩
      | wfi =>
        have hcond : wfiIllegal { st with mcycle := st.mcycle + 1 }.privMode { st with mcycle := st.mcycle + 1 }.mstatus = true := by
          simp [hU, wfiIllegal]
        simp only [hcond, ↓reduceIte]
        exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
               Or.inr (trapSecure_enters_mmode (noRetire { st with mcycle := st.mcycle + 1 }) _ _)⟩
      | mret =>
        have hcond : ({ st with mcycle := st.mcycle + 1 }.privMode != PRIV_M) = true := by
          simp [hU, PRIV_U, PRIV_M]
        simp only [hcond, ↓reduceIte]
        exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
               Or.inr (trapSecure_enters_mmode (noRetire { st with mcycle := st.mcycle + 1 }) _ _)⟩

/-- `stepWhileUmode` preserves `stage1PmpActive` unconditionally. -/
theorem stepWhileUmode_preserves_stage1Pmp (st : SecureState) (hPmp : stage1PmpActive st) :
    stage1PmpActive (stepWhileUmode st) := by
  unfold stepWhileUmode
  split
  · rename_i hU
    have hU' : st.privMode = PRIV_U := beq_iff_eq.mp hU
    have h := umode_cannot_escalate_or_touch_csrs st hU'
    rcases hPmp with ⟨h0, h1, h2, h3, h4⟩
    exact ⟨h.1.trans h0, h.2.1.trans h1, h.2.2.1.trans h2, h.2.2.2.1.trans h3, h.2.2.2.2.1.trans h4⟩
  · exact hPmp

/-- Multi-step preservation of `stage1PmpActive` across `runUmode n st`. -/
theorem runUmode_preserves_stage1Pmp (n : Nat) (st : SecureState) (hPmp : stage1PmpActive st) :
    stage1PmpActive (runUmode n st) := by
  induction n generalizing st with
  | zero => exact hPmp
  | succ k ih => exact ih (stepWhileUmode st) (stepWhileUmode_preserves_stage1Pmp st hPmp)

/-! ### Section 5: Exact Bridge Between `runUmode` and Real `runSecure` Execution -/

/-- Whenever execution remains in U-mode for steps `0..n-1`, `runUmode n st` is identically `runSecure n st`. -/
theorem runUmode_eq_runSecure_before_trap (n : Nat) (st : SecureState)
    (hStillU : ∀ k < n, (runSecure k st).privMode = PRIV_U) :
    runUmode n st = runSecure n st := by
  induction n generalizing st with
  | zero => rfl
  | succ m ih =>
    have h0 : st.privMode = PRIV_U := hStillU 0 (Nat.zero_lt_succ m)
    have hstep : stepWhileUmode st = stepSecure st := by
      unfold stepWhileUmode; simp [h0]
    simp only [runUmode, runSecure, hstep]
    apply ih (stepSecure st)
    intro k hk
    exact hStillU (k + 1) (Nat.succ_lt_succ hk)

/-- For ANY `n : Nat` and ANY starting state `st`, `runUmode n st` equals the exact real machine
    state `runSecure k st` at `k ≤ n` (either `k = n` or the exact trap-exit boundary `k < n`). -/
theorem runUmode_eq_runSecure_until_first_trap (n : Nat) (st : SecureState) :
    ∃ k ≤ n, runUmode n st = runSecure k st ∧ (k < n → (runSecure k st).privMode ≠ PRIV_U) := by
  induction n generalizing st with
  | zero =>
    exact ⟨0, Nat.le_refl 0, rfl, fun h => False.elim (Nat.not_lt_zero 0 h)⟩
  | succ m ih =>
    by_cases hU : st.privMode = PRIV_U
    · have hstep : stepWhileUmode st = stepSecure st := by
        unfold stepWhileUmode; simp [hU]
      rcases ih (stepSecure st) with ⟨k, hk, heq, htrap⟩
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_, ?_⟩
      · simpa [runUmode, runSecure, hstep] using heq
      · intro hlt
        exact htrap (Nat.lt_of_succ_lt_succ hlt)
    · have hstep : stepWhileUmode st = st := by
        unfold stepWhileUmode
        have hne : (st.privMode == PRIV_U) = false := beq_false_of_ne hU
        simp [hne]
      have hfix : ∀ r, runUmode r st = st := by
        intro r
        induction r with
        | zero => rfl
        | succ r' ihr => simpa [runUmode, hstep] using ihr
      exact ⟨0, Nat.zero_le _, hfix (m + 1), fun _ => hU⟩

/-! ### Section 6: Memory Integrity (`umode_vault_integrity`) & Hardware W^X (`wx_enforced_umode`) -/

private theorem writeByte_ne (mem : BitVec 64 → BitVec 8) (a k : BitVec 64) (v : BitVec 8)
    (hne : k ≠ a) : writeByte mem a v k = mem k := by
  unfold writeByte
  have h : (k == a) = false := beq_false_of_ne hne
  simp [h]

private theorem writeU16_preserves_outside (mem : BitVec 64 → BitVec 8) (base k : BitVec 64)
    (v : BitVec 16) (h0 : k ≠ base) (h1 : k ≠ base + 1#64) :
    writeU16 mem base v k = mem k := by
  unfold writeU16
  rw [writeByte_ne _ _ _ _ h1, writeByte_ne _ _ _ _ h0]

private theorem writeU32_preserves_outside (mem : BitVec 64 → BitVec 8) (base k : BitVec 64)
    (v : BitVec 32)
    (h0 : k ≠ base) (h1 : k ≠ base + 1#64) (h2 : k ≠ base + 2#64) (h3 : k ≠ base + 3#64) :
    writeU32 mem base v k = mem k := by
  unfold writeU32
  rw [writeByte_ne _ _ _ _ h3, writeByte_ne _ _ _ _ h2,
      writeByte_ne _ _ _ _ h1, writeByte_ne _ _ _ _ h0]

private theorem writeU64_preserves_outside (mem : BitVec 64 → BitVec 8) (base k : BitVec 64)
    (v : BitVec 64)
    (h0 : k ≠ base) (h1 : k ≠ base + 1#64) (h2 : k ≠ base + 2#64) (h3 : k ≠ base + 3#64)
    (h4 : k ≠ base + 4#64) (h5 : k ≠ base + 5#64) (h6 : k ≠ base + 6#64) (h7 : k ≠ base + 7#64) :
    writeU64 mem base v k = mem k := by
  unfold writeU64
  rw [writeByte_ne _ _ _ _ h7, writeByte_ne _ _ _ _ h6,
      writeByte_ne _ _ _ _ h5, writeByte_ne _ _ _ _ h4,
      writeByte_ne _ _ _ _ h3, writeByte_ne _ _ _ _ h2,
      writeByte_ne _ _ _ _ h1, writeByte_ne _ _ _ _ h0]

/-- Single U-mode step under Stage-1 PMP can ONLY modify memory bytes inside `UData`
    (`0x8000_3000..0x8000_3FFF`) and can NEVER emit UART0 output. -/
theorem stepWhileUmode_mem_only_udata (st : SecureState) (a : BitVec 64)
    (hPmp : stage1PmpActive st) (hNotUData : inUData a = false) :
    (stepWhileUmode st).mem a = st.mem a ∧ (stepWhileUmode st).uartTx = st.uartTx := by
  unfold stepWhileUmode
  cases hU_beq : (st.privMode == PRIV_U)
  · simp only [Bool.false_eq_true, ↓reduceIte, and_self]
  · simp only [↓reduceIte]
    have hU : st.privMode = PRIV_U := beq_iff_eq.mp hU_beq
    have hPmp1 : stage1PmpActive { st with mcycle := st.mcycle + 1 } := hPmp
    have hU1 : ({ st with mcycle := st.mcycle + 1 }).privMode = PRIV_U := hU
    have hV : ({ st with mcycle := st.mcycle + 1 } : SecureState).dataView = { st with mcycle := st.mcycle + 1 } :=
      dataView_of_ne_m (by rw [hU1]; decide)
    unfold stepSecure
    apply ite_mem_uart
    · exact ⟨rfl, rfl⟩
    apply ite_mem_uart
    · simp
    dsimp only
    generalize hdec : decode (readU32 st.mem st.pc) = insn
    cases insn with
    | lui _ _ | auipc _ _ | addi _ _ _ | slti _ _ _ | sltiu _ _ _
    | xori _ _ _ | ori _ _ _ | andi _ _ _ | slli _ _ _ | srli _ _ _ | srai _ _ _
    | add _ _ _ | sub _ _ _ | sll _ _ _ | slt _ _ _ | sltu _ _ _ | xor _ _ _
    | srl _ _ _ | sra _ _ _ | or _ _ _ | and _ _ _ =>
      simp
    | jal _ _ | jalr _ _ _
    | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
      apply ite_mem_uart <;> simp
    | lb _ _ _ | lbu _ _ _ =>
      dsimp only
      cases loadByteSecure { st with mcycle := st.mcycle + 1 } _ <;> simp
    | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
      dsimp only
      apply ite_mem_uart <;> simp
    | sb rs1 rs2 imm12 =>
      dsimp only
      let addr := readRegSecure { st with mcycle := st.mcycle + 1 } rs1 + imm12.signExtend 64
      let b : BitVec 8 := (readRegSecure { st with mcycle := st.mcycle + 1 } rs2).extractLsb' 0 8
      change (match storeByteSecure { st with mcycle := st.mcycle + 1 } addr b with
              | some st2 => { st2 with pc := st.pc + 4#64 }
              | none => trapSecure (noRetire { st with mcycle := st.mcycle + 1 }) CAUSE_STORE_FAULT addr).mem a = st.mem a ∧
             (match storeByteSecure { st with mcycle := st.mcycle + 1 } addr b with
              | some st2 => { st2 with pc := st.pc + 4#64 }
              | none => trapSecure (noRetire { st with mcycle := st.mcycle + 1 }) CAUSE_STORE_FAULT addr).uartTx = st.uartTx
      cases hsb : storeByteSecure { st with mcycle := st.mcycle + 1 } addr b with
      | none => simp
      | some st2 =>
        unfold storeByteSecure at hsb
        split at hsb
        · cases hsb
        · rename_i hallow_not
          have hallow : pmpAllow { st with mcycle := st.mcycle + 1 } addr PMP_W = true := by
            rw [hV] at hallow_not; simpa [pmpAllowRange] using hallow_not
          rw [pmpAllow_stage1_umode_write _ addr hPmp1 hU1] at hallow
          have hnotUart : (addr == UART0_BASE) = false := inUData_not_uart0 addr hallow
          simp only [hnotUart, Bool.false_eq_true, ↓reduceIte] at hsb
          split at hsb
          · cases hsb; exact ⟨rfl, rfl⟩
          · split at hsb
            · cases hsb
              have hne : a ≠ addr := by
                intro heq; subst heq; rw [hallow] at hNotUData; cases hNotUData
              exact ⟨writeByte_ne st.mem addr a b hne, rfl⟩
            · cases hsb
    | sh rs1 rs2 imm12 =>
      dsimp only
      rw [hV]
      cases hok : (pmpAllowRange { st with mcycle := st.mcycle + 1 }
          (readRegSecure { st with mcycle := st.mcycle + 1 } rs1 + imm12.signExtend 64) 2 PMP_W &&
          inDramRange (readRegSecure { st with mcycle := st.mcycle + 1 } rs1 + imm12.signExtend 64) 2)
      · simp
      · simp only [↓reduceIte]
        have hpmp := (Bool.and_eq_true _ _).mp hok |>.1
        simp only [pmpAllowRange, Bool.and_eq_true, pmpAllow_stage1_umode_write _ _ hPmp1 hU1] at hpmp
        have hne0 : a ≠ _ := fun heq => by rw [heq, hpmp.1] at hNotUData; cases hNotUData
        have hne1 : a ≠ _ := fun heq => by rw [heq, hpmp.2] at hNotUData; cases hNotUData
        exact ⟨writeU16_preserves_outside st.mem _ a _ hne0 hne1, trivial⟩
    | sw rs1 rs2 imm12 =>
      dsimp only
      rw [hV]
      cases hok : (pmpAllowRange { st with mcycle := st.mcycle + 1 }
          (readRegSecure { st with mcycle := st.mcycle + 1 } rs1 + imm12.signExtend 64) 4 PMP_W &&
          inDramRange (readRegSecure { st with mcycle := st.mcycle + 1 } rs1 + imm12.signExtend 64) 4)
      · simp
      · simp only [↓reduceIte]
        have hpmp := (Bool.and_eq_true _ _).mp hok |>.1
        simp only [pmpAllowRange, Bool.and_eq_true, pmpAllow_stage1_umode_write _ _ hPmp1 hU1] at hpmp
        have hne0 : a ≠ _ := fun heq => by rw [heq, hpmp.1.1.1] at hNotUData; cases hNotUData
        have hne1 : a ≠ _ := fun heq => by rw [heq, hpmp.1.1.2] at hNotUData; cases hNotUData
        have hne2 : a ≠ _ := fun heq => by rw [heq, hpmp.1.2] at hNotUData; cases hNotUData
        have hne3 : a ≠ _ := fun heq => by rw [heq, hpmp.2] at hNotUData; cases hNotUData
        exact ⟨writeU32_preserves_outside st.mem _ a _ hne0 hne1 hne2 hne3, trivial⟩
    | sd rs1 rs2 imm12 =>
      dsimp only
      rw [hV]
      cases hok : (pmpAllowRange { st with mcycle := st.mcycle + 1 }
          (readRegSecure { st with mcycle := st.mcycle + 1 } rs1 + imm12.signExtend 64) 8 PMP_W &&
          inDramRange (readRegSecure { st with mcycle := st.mcycle + 1 } rs1 + imm12.signExtend 64) 8)
      · simp
      · simp only [↓reduceIte]
        have hpmp := (Bool.and_eq_true _ _).mp hok |>.1
        simp only [pmpAllowRange, Bool.and_eq_true, pmpAllow_stage1_umode_write _ _ hPmp1 hU1] at hpmp
        have hne0 : a ≠ _ := fun heq => by rw [heq, hpmp.1.1.1.1.1.1.1.1] at hNotUData; cases hNotUData
        have hne1 : a ≠ _ := fun heq => by rw [heq, hpmp.1.1.1.1.1.1.1.2] at hNotUData; cases hNotUData
        have hne2 : a ≠ _ := fun heq => by rw [heq, hpmp.1.1.1.1.1.1.2] at hNotUData; cases hNotUData
        have hne3 : a ≠ _ := fun heq => by rw [heq, hpmp.1.1.1.1.1.2] at hNotUData; cases hNotUData
        have hne4 : a ≠ _ := fun heq => by rw [heq, hpmp.1.1.1.1.2] at hNotUData; cases hNotUData
        have hne5 : a ≠ _ := fun heq => by rw [heq, hpmp.1.1.1.2] at hNotUData; cases hNotUData
        have hne6 : a ≠ _ := fun heq => by rw [heq, hpmp.1.1.2] at hNotUData; cases hNotUData
        have hne7 : a ≠ _ := fun heq => by rw [heq, hpmp.1.2] at hNotUData; cases hNotUData
        exact ⟨writeU64_preserves_outside st.mem _ a _ hne0 hne1 hne2 hne3 hne4 hne5 hne6 hne7, trivial⟩
    | csrrw _ _ _ | csrrwi _ _ _ =>
      dsimp only
      apply ite_mem_uart <;> simp
    | csrrs _ _ _ | csrrc _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
      dsimp only
      apply ite_mem_uart
      · simp
      · dsimp only
        exact ⟨by simp [ite_mem], by simp [ite_uartTx]⟩
    | ecall | ebreak | illegal _ => simp
    | wfi => simp [hU, wfiIllegal]
    | mret => simp [hU, PRIV_U, PRIV_M]

/-- Multi-step invariant: ANY `n` U-mode steps under Stage-1 PMP leave all non-UData memory and UART0 untouched. -/
theorem runUmode_mem_only_udata (n : Nat) (st : SecureState) (a : BitVec 64)
    (hPmp : stage1PmpActive st) (hNotUData : inUData a = false) :
    (runUmode n st).mem a = st.mem a ∧ (runUmode n st).uartTx = st.uartTx := by
  induction n generalizing st with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h1 := stepWhileUmode_mem_only_udata st a hPmp hNotUData
    have hPmp1 := stepWhileUmode_preserves_stage1Pmp st hPmp
    have h2 := ih (stepWhileUmode st) hPmp1
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- Theorem 3 (`umode_vault_integrity`): Under Stage-1 PMP (`0x9B9D1818`), for ANY untrusted
    U-mode instructions/memory and ANY step count `n : Nat` (up to trap/halt), the M-mode Secret
    Vault (`0x8000_1000..0x8000_1FFF`), M-mode ROM (`0x8000_0000..0x8000_0FFF`), Code Sandbox
    (`0x8000_2000..0x8000_2FFF`), and UART0 (`0x1000_0000`) are NEVER modified. `runUmode` moves
    only while the machine is in U-mode, so the mode of `st` does not matter. -/
theorem umode_vault_integrity (n : Nat) (st : SecureState)
    (hPmp : stage1PmpActive st) :
    (∀ a, inVault a = true → (runUmode n st).mem a = st.mem a) ∧
    (∀ a, inMModeRom a = true → (runUmode n st).mem a = st.mem a) ∧
    (∀ a, inUCode a = true → (runUmode n st).mem a = st.mem a) ∧
    (runUmode n st).uartTx = st.uartTx := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a hV
    have hNot : inUData a = false := by
      cases hD : inUData a
      · rfl
      · exfalso; have hNV := inUData_not_inVault a hD; rw [hV] at hNV; cases hNV
    exact (runUmode_mem_only_udata n st a hPmp hNot).1
  · intro a hM
    have hNot : inUData a = false := by
      cases hD : inUData a
      · rfl
      · exfalso; have hNM := inUData_not_inMModeRom a hD; rw [hM] at hNM; cases hNM
    exact (runUmode_mem_only_udata n st a hPmp hNot).1
  · intro a hC
    have hNot : inUData a = false := by
      cases hD : inUData a
      · rfl
      · exfalso; have hNC := inUData_not_inUCode a hD; rw [hC] at hNC; cases hNC
    exact (runUmode_mem_only_udata n st a hPmp hNot).1
  · exact (runUmode_mem_only_udata n st UART0_BASE hPmp (by decide)).2

/-- Theorem 4 (`wx_enforced_umode`): Hardware-enforced W^X in U-mode —
    (1) Executing from Data Sandbox (`0x8000_3000..0x8000_3FFF`) immediately faults with
        `mcause = CAUSE_FETCH_FAULT (1)` and `mtval = pc` without executing any instruction.
    (2) Writing to Code Sandbox (`0x8000_2000..0x8000_2FFF`) is impossible across any `n` steps. -/
theorem wx_enforced_umode :
    (∀ st : SecureState, stage1PmpActive st → st.privMode = PRIV_U →
        st.halted = false → st.trapped = false → inUData st.pc = true →
        stepSecure st = trapSecure st CAUSE_FETCH_FAULT st.pc) ∧
    (∀ (n : Nat) (st : SecureState) (a : BitVec 64),
        stage1PmpActive st → st.privMode = PRIV_U → inUCode a = true →
        (runUmode n st).mem a = st.mem a) := by
  refine ⟨?_, ?_⟩
  · intro st hPmp hU hH hT hData
    unfold stepSecure
    have hc : st.stopped = false := hH
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hNotCode : inUCode st.pc = false := inUData_not_inUCode st.pc hData
    have hDeny : pmpAllow st st.pc PMP_X = false := by
      rw [pmpAllow_stage1_umode_exec st st.pc hPmp hU, hNotCode]
    have hRangeFalse : pmpAllowRange st st.pc 4 PMP_X = false := by
      simp [pmpAllowRange, hDeny]
    simp [hRangeFalse]
  · intro n st a hPmp _ hCode
    exact (umode_vault_integrity n st hPmp).2.2.1 a hCode

/-! ### Section 7: P=NP- & P=BQP-Invariant Information-Theoretic Noninterference -/

/-- Low-observational equivalence between two machine states: identical across EVERY register,
    CSR, privilege mode, UART stream, PC, halt/trap status, and EVERY physical memory byte outside
    the 4 KB M-mode Secret Vault (`0x8000_1000..0x8000_1FFF`). Secrets inside the vault may be
    completely arbitrary and distinct.

    Every CSR counts as public. That includes the ones in `aux`: `mscratch`, `menvcfg`, `senvcfg`,
    the S-mode trap CSRs and the offsets of the two counters. `umode_secret_noninterference_any_aux`
    shows that user mode does not see the ones in `aux`. -/
structure LowEquiv (s1 s2 : SecureState) : Prop where
  pc       : s1.pc = s2.pc
  regs     : s1.regs = s2.regs
  pmpcfg0  : s1.pmpcfg0 = s2.pmpcfg0
  pmpaddr0 : s1.pmpaddr0 = s2.pmpaddr0
  pmpaddr1 : s1.pmpaddr1 = s2.pmpaddr1
  pmpaddr2 : s1.pmpaddr2 = s2.pmpaddr2
  pmpaddr3 : s1.pmpaddr3 = s2.pmpaddr3
  mstatus  : s1.mstatus = s2.mstatus
  mtvec    : s1.mtvec = s2.mtvec
  mepc     : s1.mepc = s2.mepc
  mcause   : s1.mcause = s2.mcause
  mtval    : s1.mtval = s2.mtval
  satp     : s1.satp = s2.satp
  mcycle   : s1.mcycle = s2.mcycle
  privMode : s1.privMode = s2.privMode
  uartTx   : s1.uartTx = s2.uartTx
  halted   : s1.halted = s2.halted
  trapped  : s1.trapped = s2.trapped
  aux      : s1.aux = s2.aux
  memNonVault : ∀ a : BitVec 64, inVault a = false → s1.mem a = s2.mem a

/-- Canonical representation: `LowEquiv s1 s2` implies `s2` is literally `{ s1 with mem := s2.mem }`. -/
theorem LowEquiv.eq_with_mem {s1 s2 : SecureState} (h : LowEquiv s1 s2) :
    s2 = { s1 with mem := s2.mem } := by
  cases s1; cases s2
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, _⟩
  simp_all

private theorem lowEquiv_of_with_mem (s : SecureState) (m2 : BitVec 64 → BitVec 8)
    (hm : ∀ a, inVault a = false → s.mem a = m2 a) :
    LowEquiv s { s with mem := m2 } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩

private theorem lowEquiv_of_eq_except_mem (a b : SecureState)
    (h : b = { a with mem := b.mem })
    (hm : ∀ addr, inVault addr = false → a.mem addr = b.mem addr) :
    LowEquiv a b := by
  rw [h]
  exact lowEquiv_of_with_mem a b.mem hm

private theorem LowEquiv.withPc {s1 s2 : SecureState} (h : LowEquiv s1 s2)
    {p1 p2 : BitVec 64} (hp : p1 = p2) :
    LowEquiv { s1 with pc := p1 } { s2 with pc := p2 } :=
  { h with pc := hp }

private theorem LowEquiv.writeReg {s1 s2 : SecureState} (h : LowEquiv s1 s2)
    (r : BitVec 5) {v1 v2 : BitVec 64} (hv : v1 = v2) :
    LowEquiv (writeRegSecure s1 r v1) (writeRegSecure s2 r v2) := by
  unfold writeRegSecure
  split
  · exact h
  · exact { h with regs := by rw [h.regs, hv] }

private theorem LowEquiv.trap {s1 s2 : SecureState} (h : LowEquiv s1 s2)
    {c1 c2 t1 t2 : BitVec 64} (hc : c1 = c2) (ht : t1 = t2) :
    LowEquiv (trapSecure s1 c1 t1) (trapSecure s2 c2 t2) := by
  unfold trapSecure
  rw [h.mtvec]
  split
  · exact
      { h with
          pc := rfl
          mtvec := rfl
          mstatus := by rw [h.mstatus, h.privMode]
          mepc := h.pc
          mcause := hc
          mtval := ht
          privMode := rfl }
  · exact
      { h with
          pc := rfl
          mtvec := rfl
          mstatus := by rw [h.mstatus, h.privMode]
          mepc := h.pc
          mcause := hc
          mtval := ht
          privMode := rfl
          trapped := rfl }

private theorem LowEquiv.noRetire {s1 s2 : SecureState} (h : LowEquiv s1 s2) :
    LowEquiv (noRetire s1) (noRetire s2) :=
  { h with aux := by unfold PhysProofISA.Rv64.noRetire; rw [h.aux] }

private theorem LowEquiv.ite {c : Prop} [Decidable c] {a1 a2 b1 b2 : SecureState}
    (ha : LowEquiv a1 a2) (hb : LowEquiv b1 b2) :
    LowEquiv (if c then a1 else b1) (if c then a2 else b2) := by
  split <;> assumption

private theorem LowEquiv.writeCsr {s1 s2 : SecureState} (h : LowEquiv s1 s2)
    (csr : BitVec 12) {v1 v2 : BitVec 64} (hv : v1 = v2) :
    LowEquiv (writeCsrSecure s1 csr v1) (writeCsrSecure s2 csr v2) := by
  have hm := h.memNonVault
  rw [h.eq_with_mem, hv]
  generalize s2.mem = m2 at hm ⊢
  unfold writeCsrSecure
  dsimp only
  by_cases h1 : (csr == CSR_MSTATUS) = true
  · simp only [h1, ↓reduceIte]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
  · simp only [h1]
    by_cases h2 : (csr == CSR_MTVEC) = true
    · simp only [h2, ↓reduceIte]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
    · simp only [h2]
      by_cases h3 : (csr == CSR_MEPC) = true
      · simp only [h3, ↓reduceIte]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
      · simp only [h3]
        by_cases h4 : (csr == CSR_MCAUSE) = true
        · simp only [h4, ↓reduceIte]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
        · simp only [h4]
          by_cases h5 : (csr == CSR_MTVAL) = true
          · simp only [h5, ↓reduceIte]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
          · simp only [h5]
            by_cases h6 : (csr == CSR_PMPCFG0) = true
            · simp only [h6, ↓reduceIte]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
            · simp only [h6]
              by_cases h7 : (csr == CSR_PMPADDR0) = true
              · simp only [h7, ↓reduceIte]
                by_cases hl : pmpAddrLocked s1.pmpcfg0 ⟨0, by decide⟩ = true
                · simp only [hl, ↓reduceIte]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
                · simp only [hl]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
              · simp only [h7]
                by_cases h8 : (csr == CSR_PMPADDR1) = true
                · simp only [h8, ↓reduceIte]
                  by_cases hl : pmpAddrLocked s1.pmpcfg0 ⟨1, by decide⟩ = true
                  · simp only [hl, ↓reduceIte]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
                  · simp only [hl]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
                · simp only [h8]
                  by_cases h9 : (csr == CSR_PMPADDR2) = true
                  · simp only [h9, ↓reduceIte]
                    by_cases hl : pmpAddrLocked s1.pmpcfg0 ⟨2, by decide⟩ = true
                    · simp only [hl, ↓reduceIte]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
                    · simp only [hl]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
                  · simp only [h9]
                    by_cases h10 : (csr == CSR_PMPADDR3) = true
                    · simp only [h10, ↓reduceIte]
                      by_cases hl : pmpAddrLocked s1.pmpcfg0 ⟨3, by decide⟩ = true
                      · simp only [hl, ↓reduceIte]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
                      · simp only [hl]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
                    · simp only [h10]
                      by_cases h11 : (csr == CSR_SATP) = true
                      · simp only [h11, ↓reduceIte]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
                      · simp only [h11]
                        by_cases h12 : (csr == CSR_SSTATUS) = true
                        · simp only [h12, ↓reduceIte]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
                        · simp only [h12]; exact lowEquiv_of_eq_except_mem _ _ rfl hm

private theorem writeByte_memNonVault {m1 m2 : BitVec 64 → BitVec 8}
    (hm : ∀ a, inVault a = false → m1 a = m2 a) (addr : BitVec 64) (v : BitVec 8) :
    ∀ a, inVault a = false → writeByte m1 addr v a = writeByte m2 addr v a := by
  intro a hNV
  unfold writeByte
  split
  · rfl
  · exact hm a hNV

private theorem writeU16_memNonVault {m1 m2 : BitVec 64 → BitVec 8}
    (hm : ∀ a, inVault a = false → m1 a = m2 a) (addr : BitVec 64) (v : BitVec 16) :
    ∀ a, inVault a = false → writeU16 m1 addr v a = writeU16 m2 addr v a :=
  writeByte_memNonVault (writeByte_memNonVault hm addr _) (addr + 1#64) _

private theorem writeU32_memNonVault {m1 m2 : BitVec 64 → BitVec 8}
    (hm : ∀ a, inVault a = false → m1 a = m2 a) (addr : BitVec 64) (v : BitVec 32) :
    ∀ a, inVault a = false → writeU32 m1 addr v a = writeU32 m2 addr v a :=
  writeByte_memNonVault
    (writeByte_memNonVault
      (writeByte_memNonVault (writeByte_memNonVault hm addr _) (addr + 1#64) _)
      (addr + 2#64) _)
    (addr + 3#64) _

private theorem writeU64_memNonVault {m1 m2 : BitVec 64 → BitVec 8}
    (hm : ∀ a, inVault a = false → m1 a = m2 a) (addr : BitVec 64) (v : BitVec 64) :
    ∀ a, inVault a = false → writeU64 m1 addr v a = writeU64 m2 addr v a :=
  writeByte_memNonVault
    (writeByte_memNonVault
      (writeByte_memNonVault
        (writeByte_memNonVault
          (writeByte_memNonVault
            (writeByte_memNonVault
              (writeByte_memNonVault (writeByte_memNonVault hm addr _) (addr + 1#64) _)
              (addr + 2#64) _)
            (addr + 3#64) _)
          (addr + 4#64) _)
        (addr + 5#64) _)
      (addr + 6#64) _)
    (addr + 7#64) _

private theorem LowEquiv.pmpAllow_eq {a b : SecureState} (h : LowEquiv a b)
    (addr : BitVec 64) (mask : BitVec 8) : pmpAllow a addr mask = pmpAllow b addr mask := by
  unfold pmpAllow
  rw [h.privMode, h.pmpcfg0, h.pmpaddr0, h.pmpaddr1, h.pmpaddr2, h.pmpaddr3]

private theorem LowEquiv.pmpSplitsDword_eq {a b : SecureState} (h : LowEquiv a b)
    (addr : BitVec 64) : pmpSplitsDword a addr = pmpSplitsDword b addr := by
  unfold pmpSplitsDword
  rw [h.pmpcfg0, h.pmpaddr0, h.pmpaddr1, h.pmpaddr2, h.pmpaddr3]

private theorem LowEquiv.pmpAllowRange_eq {a b : SecureState} (h : LowEquiv a b)
    (addr : BitVec 64) (w : Nat) (mask : BitVec 8) :
    pmpAllowRange a addr w mask = pmpAllowRange b addr w mask := by
  match w with
  | 0 => rfl
  | 1 => exact h.pmpAllow_eq addr mask
  | 2 =>
    simp only [pmpAllowRange]
    rw [h.pmpAllow_eq addr mask, h.pmpAllow_eq (addr + 1#64) mask]
  | 4 =>
    simp only [pmpAllowRange]
    rw [h.pmpAllow_eq addr mask, h.pmpAllow_eq (addr + 1#64) mask,
        h.pmpAllow_eq (addr + 2#64) mask, h.pmpAllow_eq (addr + 3#64) mask]
  | 8 =>
    simp only [pmpAllowRange]
    rw [h.pmpAllow_eq addr mask, h.pmpAllow_eq (addr + 1#64) mask,
        h.pmpAllow_eq (addr + 2#64) mask, h.pmpAllow_eq (addr + 3#64) mask,
        h.pmpAllow_eq (addr + 4#64) mask, h.pmpAllow_eq (addr + 5#64) mask,
        h.pmpAllow_eq (addr + 6#64) mask, h.pmpAllow_eq (addr + 7#64) mask, h.pmpSplitsDword_eq addr]
  | _ + 9 | 3 | 5 | 6 | 7 => rfl

private theorem loadByteSecure_eq_of_lowEquiv {a b : SecureState}
    (hPmp : stage1PmpActive a) (hU : a.privMode = PRIV_U) (h : LowEquiv a b) (pa : BitVec 64) :
    loadByteSecure b pa = loadByteSecure a pa := by
  unfold loadByteSecure
  rw [dataView_of_ne_m (st := a) (by rw [hU]; decide), dataView_of_ne_m (st := b) (by rw [← h.privMode, hU]; decide), ← h.pmpAllowRange_eq pa 1 PMP_R]
  cases hallow : pmpAllowRange a pa 1 PMP_R
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hallow1 : pmpAllow a pa PMP_R = true := by simpa [pmpAllowRange] using hallow
    rw [pmpAllow_stage1_umode_read a pa hPmp hU] at hallow1
    have hNV : inVault pa = false := inUCode_or_inUData_not_inVault pa hallow1
    split
    · rfl
    · split
      · exact congrArg some (h.memNonVault pa hNV).symm
      · rfl

/-- Single-step Information-Theoretic Noninterference for `stepWhileUmode`. -/
theorem stepWhileUmode_preserves_LowEquiv (s1 s2 : SecureState)
    (hPmp : stage1PmpActive s1) (h : LowEquiv s1 s2) :
    LowEquiv (stepWhileUmode s1) (stepWhileUmode s2) := by
  have hm := h.memNonVault
  rw [h.eq_with_mem]
  generalize s2.mem = m2 at hm ⊢
  let t2 : SecureState := { s1 with mem := m2 }
  have h0 : LowEquiv s1 t2 := lowEquiv_of_with_mem s1 m2 hm
  let st1 : SecureState := { s1 with mcycle := s1.mcycle + 1 }
  let st2 : SecureState := { t2 with mcycle := t2.mcycle + 1 }
  have h1 : LowEquiv st1 st2 := lowEquiv_of_eq_except_mem st1 st2 rfl hm
  change LowEquiv (stepWhileUmode s1) (stepWhileUmode t2)
  unfold stepWhileUmode
  have hpriv : (t2.privMode == PRIV_U) = (s1.privMode == PRIV_U) := rfl
  rw [hpriv]
  split
  · rename_i hU_beq
    have hU : s1.privMode = PRIV_U := beq_iff_eq.mp hU_beq
    unfold stepSecure
    have hht : t2.stopped = s1.stopped := rfl
    rw [hht]
    split
    · exact h0
    · have hfc : (!(pmpAllowRange t2 t2.pc 4 PMP_X && inDramRange t2.pc 4)) =
                 (!(pmpAllowRange s1 s1.pc 4 PMP_X && inDramRange s1.pc 4)) := by
        have hpc : t2.pc = s1.pc := rfl
        rw [hpc, ← h0.pmpAllowRange_eq s1.pc 4 PMP_X]
      rw [hfc]
      split
      · exact h0.trap rfl rfl
      · rename_i hFetchOk
        have hFetchPmp : pmpAllowRange s1 s1.pc 4 PMP_X = true := by
          cases hf : pmpAllowRange s1 s1.pc 4 PMP_X
          · exfalso; apply hFetchOk; simp [hf]
          · rfl
        simp only [pmpAllowRange, Bool.and_eq_true, pmpAllow_stage1_umode_exec s1 _ hPmp hU] at hFetchPmp
        have hword : readU32 t2.mem t2.pc = readU32 s1.mem s1.pc := by
          change readU32 m2 s1.pc = readU32 s1.mem s1.pc
          unfold readU32
          rw [(hm _ (inUCode_not_inVault _ hFetchPmp.1.1.1)).symm,
              (hm _ (inUCode_not_inVault _ hFetchPmp.1.1.2)).symm,
              (hm _ (inUCode_not_inVault _ hFetchPmp.1.2)).symm,
              (hm _ (inUCode_not_inVault _ hFetchPmp.2)).symm]
        have hPmp1 : stage1PmpActive st1 := hPmp
        have hU1 : st1.privMode = PRIV_U := hU
        have hV1 : ({ s1 with mcycle := s1.mcycle + 1 } : SecureState).dataView = { s1 with mcycle := s1.mcycle + 1 } :=
          dataView_of_ne_m (by rw [show ({ s1 with mcycle := s1.mcycle + 1 } : SecureState).privMode = PRIV_U from hU]; decide)
        have hV2 : ({ t2 with mcycle := t2.mcycle + 1 } : SecureState).dataView = { t2 with mcycle := t2.mcycle + 1 } :=
          dataView_of_ne_m (by rw [show ({ t2 with mcycle := t2.mcycle + 1 } : SecureState).privMode = PRIV_U from hU]; decide)
        dsimp only
        rw [hword, hV1, hV2]
        generalize hdec : decode (readU32 s1.mem s1.pc) = insn
        cases insn with
        | lui rd _ | auipc rd _ | addi rd _ _ | slti rd _ _ | sltiu rd _ _ | xori rd _ _
        | ori rd _ _ | andi rd _ _ | slli rd _ _ | srli rd _ _ | srai rd _ _
        | add rd _ _ | sub rd _ _ | sll rd _ _ | slt rd _ _ | sltu rd _ _
        | xor rd _ _ | srl rd _ _ | sra rd _ _ | or rd _ _ | and rd _ _ =>
          exact (h1.writeReg rd rfl).withPc rfl
        | jal rd _ | jalr rd _ _ =>
          exact .ite (h1.noRetire.trap rfl rfl) ((h1.writeReg rd rfl).withPc rfl)
        | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
          exact .ite (h1.noRetire.trap rfl rfl) (h1.withPc rfl)
        | lb rd rs1 imm12 | lbu rd rs1 imm12 =>
          dsimp only
          have haddr : readRegSecure st2 rs1 + imm12.signExtend 64 =
                       readRegSecure st1 rs1 + imm12.signExtend 64 := rfl
          change LowEquiv _ (match loadByteSecure st2 (readRegSecure st2 rs1 + imm12.signExtend 64) with
                             | some b => _ | none => _)
          rw [haddr, loadByteSecure_eq_of_lowEquiv hPmp1 hU1 h1]
          cases loadByteSecure st1 (readRegSecure st1 rs1 + imm12.signExtend 64) with
          | some b => exact (h1.writeReg rd rfl).withPc rfl
          | none   => exact h1.noRetire.trap rfl rfl
        | lh rd rs1 imm12 | lhu rd rs1 imm12 =>
          dsimp only
          let addr := readRegSecure st1 rs1 + imm12.signExtend 64
          have hc : (pmpAllowRange st2 addr 2 PMP_R && inDramRange addr 2) =
                    (pmpAllowRange st1 addr 2 PMP_R && inDramRange addr 2) := by
            rw [← h1.pmpAllowRange_eq addr 2 PMP_R]
          change LowEquiv (if pmpAllowRange st1 addr 2 PMP_R && inDramRange addr 2 then _ else _)
                          (if pmpAllowRange st2 addr 2 PMP_R && inDramRange addr 2 then _ else _)
          rw [hc]
          split
          · rename_i hok
            have hpmp := (Bool.and_eq_true _ _).mp hok |>.1
            simp only [pmpAllowRange, Bool.and_eq_true, pmpAllow_stage1_umode_read st1 _ hPmp1 hU1] at hpmp
            have hval : readU16 st1.mem addr = readU16 st2.mem addr := by
              unfold readU16
              rw [hm _ (inUCode_or_inUData_not_inVault _ hpmp.1),
                  hm _ (inUCode_or_inUData_not_inVault _ hpmp.2)]
            exact (h1.writeReg rd (by rw [hval]; rfl)).withPc rfl
          · exact h1.noRetire.trap rfl rfl
        | lw rd rs1 imm12 | lwu rd rs1 imm12 =>
          dsimp only
          let addr := readRegSecure st1 rs1 + imm12.signExtend 64
          have hc : (pmpAllowRange st2 addr 4 PMP_R && inDramRange addr 4) =
                    (pmpAllowRange st1 addr 4 PMP_R && inDramRange addr 4) := by
            rw [← h1.pmpAllowRange_eq addr 4 PMP_R]
          change LowEquiv (if pmpAllowRange st1 addr 4 PMP_R && inDramRange addr 4 then _ else _)
                          (if pmpAllowRange st2 addr 4 PMP_R && inDramRange addr 4 then _ else _)
          rw [hc]
          split
          · rename_i hok
            have hpmp := (Bool.and_eq_true _ _).mp hok |>.1
            simp only [pmpAllowRange, Bool.and_eq_true, pmpAllow_stage1_umode_read st1 _ hPmp1 hU1] at hpmp
            have hval : readU32 st1.mem addr = readU32 st2.mem addr := by
              unfold readU32
              rw [hm _ (inUCode_or_inUData_not_inVault _ hpmp.1.1.1),
                  hm _ (inUCode_or_inUData_not_inVault _ hpmp.1.1.2),
                  hm _ (inUCode_or_inUData_not_inVault _ hpmp.1.2),
                  hm _ (inUCode_or_inUData_not_inVault _ hpmp.2)]
            exact (h1.writeReg rd (by rw [hval]; rfl)).withPc rfl
          · exact h1.noRetire.trap rfl rfl
        | ld rd rs1 imm12 =>
          dsimp only
          let addr := readRegSecure st1 rs1 + imm12.signExtend 64
          have hc : (pmpAllowRange st2 addr 8 PMP_R && inDramRange addr 8) =
                    (pmpAllowRange st1 addr 8 PMP_R && inDramRange addr 8) := by
            rw [← h1.pmpAllowRange_eq addr 8 PMP_R]
          change LowEquiv (if pmpAllowRange st1 addr 8 PMP_R && inDramRange addr 8 then _ else _)
                          (if pmpAllowRange st2 addr 8 PMP_R && inDramRange addr 8 then _ else _)
          rw [hc]
          split
          · rename_i hok
            have hpmp := (Bool.and_eq_true _ _).mp hok |>.1
            simp only [pmpAllowRange, Bool.and_eq_true, pmpAllow_stage1_umode_read st1 _ hPmp1 hU1] at hpmp
            have hval : readU64 st1.mem addr = readU64 st2.mem addr := by
              unfold readU64
              rw [hm _ (inUCode_or_inUData_not_inVault _ hpmp.1.1.1.1.1.1.1.1),
                  hm _ (inUCode_or_inUData_not_inVault _ hpmp.1.1.1.1.1.1.1.2),
                  hm _ (inUCode_or_inUData_not_inVault _ hpmp.1.1.1.1.1.1.2),
                  hm _ (inUCode_or_inUData_not_inVault _ hpmp.1.1.1.1.1.2),
                  hm _ (inUCode_or_inUData_not_inVault _ hpmp.1.1.1.1.2),
                  hm _ (inUCode_or_inUData_not_inVault _ hpmp.1.1.1.2),
                  hm _ (inUCode_or_inUData_not_inVault _ hpmp.1.1.2),
                  hm _ (inUCode_or_inUData_not_inVault _ hpmp.1.2)]
            exact (h1.writeReg rd hval).withPc rfl
          · exact h1.noRetire.trap rfl rfl
        | sb rs1 rs2 imm12 =>
          dsimp only
          let addr := readRegSecure st1 rs1 + imm12.signExtend 64
          let b : BitVec 8 := (readRegSecure st1 rs2).extractLsb' 0 8
          change LowEquiv (match storeByteSecure st1 addr b with | some s => { s with pc := s1.pc + 4#64 } | none => trapSecure (noRetire st1) CAUSE_STORE_FAULT addr)
                          (match storeByteSecure st2 addr b with | some s => { s with pc := s1.pc + 4#64 } | none => trapSecure (noRetire st2) CAUSE_STORE_FAULT addr)
          unfold storeByteSecure
          rw [show st1.dataView = st1 from hV1, show st2.dataView = st2 from hV2, ← h1.pmpAllowRange_eq addr 1 PMP_W]
          by_cases hp : (!pmpAllowRange st1 addr 1 PMP_W) = true
          · simp only [hp, ↓reduceIte]; exact h1.noRetire.trap rfl rfl
          · simp only [hp]
            by_cases hu0 : (addr == UART0_BASE) = true
            · simp only [hu0, ↓reduceIte]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
            · simp only [hu0]
              by_cases hu1 : (UART0_BASE < addr && addr < UART0_BASE + 8#64) = true
              · simp only [hu1, ↓reduceIte]; exact lowEquiv_of_eq_except_mem _ _ rfl hm
              · simp only [hu1]
                by_cases hd : inDram addr = true
                · simp only [hd, ↓reduceIte]; exact lowEquiv_of_eq_except_mem _ _ rfl (writeByte_memNonVault hm addr b)
                · simp only [hd]; exact h1.noRetire.trap rfl rfl
        | sh rs1 rs2 imm12 =>
          dsimp only
          let addr := readRegSecure st1 rs1 + imm12.signExtend 64
          have hc : (pmpAllowRange st2 addr 2 PMP_W && inDramRange addr 2) =
                    (pmpAllowRange st1 addr 2 PMP_W && inDramRange addr 2) := by
            rw [← h1.pmpAllowRange_eq addr 2 PMP_W]
          change LowEquiv (if pmpAllowRange st1 addr 2 PMP_W && inDramRange addr 2 then _ else _)
                          (if pmpAllowRange st2 addr 2 PMP_W && inDramRange addr 2 then _ else _)
          rw [hc]
          split
          · exact lowEquiv_of_eq_except_mem _ _ rfl (writeU16_memNonVault hm addr _)
          · exact h1.noRetire.trap rfl rfl
        | sw rs1 rs2 imm12 =>
          dsimp only
          let addr := readRegSecure st1 rs1 + imm12.signExtend 64
          have hc : (pmpAllowRange st2 addr 4 PMP_W && inDramRange addr 4) =
                    (pmpAllowRange st1 addr 4 PMP_W && inDramRange addr 4) := by
            rw [← h1.pmpAllowRange_eq addr 4 PMP_W]
          change LowEquiv (if pmpAllowRange st1 addr 4 PMP_W && inDramRange addr 4 then _ else _)
                          (if pmpAllowRange st2 addr 4 PMP_W && inDramRange addr 4 then _ else _)
          rw [hc]
          split
          · exact lowEquiv_of_eq_except_mem _ _ rfl (writeU32_memNonVault hm addr _)
          · exact h1.noRetire.trap rfl rfl
        | sd rs1 rs2 imm12 =>
          dsimp only
          let addr := readRegSecure st1 rs1 + imm12.signExtend 64
          have hc : (pmpAllowRange st2 addr 8 PMP_W && inDramRange addr 8) =
                    (pmpAllowRange st1 addr 8 PMP_W && inDramRange addr 8) := by
            rw [← h1.pmpAllowRange_eq addr 8 PMP_W]
          change LowEquiv (if pmpAllowRange st1 addr 8 PMP_W && inDramRange addr 8 then _ else _)
                          (if pmpAllowRange st2 addr 8 PMP_W && inDramRange addr 8 then _ else _)
          rw [hc]
          split
          · exact lowEquiv_of_eq_except_mem _ _ rfl (writeU64_memNonVault hm addr _)
          · exact h1.noRetire.trap rfl rfl
        | csrrw rd _ csr | csrrwi rd _ csr =>
          dsimp only
          split
          · exact h1.noRetire.trap rfl rfl
          · exact ((h1.writeReg rd rfl).writeCsr csr rfl).withPc rfl
        | csrrs rd _ csr | csrrc rd _ csr | csrrsi rd _ csr | csrrci rd _ csr =>
          dsimp only
          split
          · exact h1.noRetire.trap rfl rfl
          · split
            · exact ((h1.writeReg rd rfl).writeCsr csr rfl).withPc rfl
            · exact (h1.writeReg rd rfl).withPc rfl
        | ecall | ebreak | illegal _ =>
          exact h1.noRetire.trap rfl rfl
        | wfi =>
          dsimp only
          have hw : wfiIllegal s1.privMode s1.mstatus = true := by simp [hU, wfiIllegal]
          have hw2 : wfiIllegal t2.privMode t2.mstatus = true := by simp [t2, hU, wfiIllegal]
          simp only [hw, hw2, ↓reduceIte]
          exact h1.noRetire.trap rfl rfl
        | mret =>
          dsimp only
          have hmret : (s1.privMode != PRIV_M) = true := by simp [hU, PRIV_U, PRIV_M]
          have hmret2 : (t2.privMode != PRIV_M) = true := by simp [t2, hU, PRIV_U, PRIV_M]
          simp only [hmret, hmret2, ↓reduceIte]
          exact h1.noRetire.trap rfl rfl
  · exact h0

/-- Multi-step Information-Theoretic Noninterference preserving `LowEquiv` for ALL `n : Nat`. -/
theorem umode_secret_noninterference_lowEquiv (n : Nat) (s1 s2 : SecureState)
    (hPmp : stage1PmpActive s1) (hLow : LowEquiv s1 s2) :
    LowEquiv (runUmode n s1) (runUmode n s2) := by
  induction n generalizing s1 s2 with
  | zero => exact hLow
  | succ k ih =>
    exact ih (stepWhileUmode s1) (stepWhileUmode s2)
      (stepWhileUmode_preserves_stage1Pmp s1 hPmp)
      (stepWhileUmode_preserves_LowEquiv s1 s2 hPmp hLow)

/-- Theorem 5 (`umode_secret_noninterference`): **P=NP- & P=BQP-Invariant Information-Theoretic
    Noninterference**. For ANY two states `s1, s2` agreeing everywhere outside the M-mode Secret
    Vault (`0x8000_1000..0x8000_1FFF`) with completely arbitrary secrets inside the vault,
    executing ANY untrusted U-mode binary for ANY `n : Nat` steps (up to trap/halt) yields
    bit-for-bit identical observable state (`pc`, `regs`, `uData`, non-vault memory, `uartTx`,
    `mcause`, `mepc`, `mtval`, `privMode`, `mcycle`, `halted`, `trapped`). -/
theorem umode_secret_noninterference (n : Nat) (s1 s2 : SecureState)
    (hPmp : stage1PmpActive s1) (hLow : LowEquiv s1 s2) :
    let r1 := runUmode n s1
    let r2 := runUmode n s2
    r1.pc = r2.pc ∧
    r1.regs = r2.regs ∧
    (∀ a, inUData a = true → r1.mem a = r2.mem a) ∧
    (∀ a, inVault a = false → r1.mem a = r2.mem a) ∧
    r1.uartTx = r2.uartTx ∧
    r1.mcause = r2.mcause ∧
    r1.mepc = r2.mepc ∧
    r1.mtval = r2.mtval ∧
    r1.privMode = r2.privMode ∧
    r1.mcycle = r2.mcycle ∧
    r1.halted = r2.halted ∧
    r1.trapped = r2.trapped := by
  have h := umode_secret_noninterference_lowEquiv n s1 s2 hPmp hLow
  exact ⟨h.pc, h.regs, fun a hD => h.memNonVault a (inUData_not_inVault a hD),
         h.memNonVault, h.uartTx, h.mcause, h.mepc, h.mtval, h.privMode, h.mcycle,
         h.halted, h.trapped⟩

/-! ### Section 7.1: User mode does not see the CSRs in `aux` -/

/-- `x'` is `x` with other contents of `aux`: `a`, or `a` after a step that does not retire. -/
private def AuxStep (a : Stage3Aux) (x' x : SecureState) : Prop :=
  ∃ k : Bool, x' = { x with aux := if k then { a with instretOff := a.instretOff - 1#64 } else a }

private theorem AuxStep.ite {a : Stage3Aux} {c : Prop} [Decidable c] {x y x' y' : SecureState}
    (hx : AuxStep a x' x) (hy : AuxStep a y' y) :
    AuxStep a (if c then x' else y') (if c then x else y) := by
  split <;> assumption

private theorem AuxStep.ite_not {a : Stage3Aux} {c : Prop} [Decidable c] {x y x' y' : SecureState}
    (hx : AuxStep a x' x) (hy : ¬ c → AuxStep a y' y) :
    AuxStep a (if c then x' else y') (if c then x else y) := by
  split
  · exact hx
  · rename_i h; exact hy h

private theorem AuxStep.load {a : Stage3Aux} {o : Option (BitVec 8)} {f f' : BitVec 8 → SecureState}
    {x x' : SecureState} (hf : ∀ b, AuxStep a (f' b) (f b)) (hx : AuxStep a x' x) :
    AuxStep a (match o with | some b => f' b | none => x') (match o with | some b => f b | none => x) := by
  cases o with
  | none => exact hx
  | some b => exact hf b

private theorem storeByteSecure_aux (s : SecureState) (a : Stage3Aux) (pa : BitVec 64) (v : BitVec 8) :
    storeByteSecure { s with aux := a } pa v = (storeByteSecure s pa v).map ({ · with aux := a }) := by
  have ite : ∀ {c : Prop} [Decidable c] {x y : Option SecureState} {f : SecureState → SecureState},
      (if c then x.map f else y.map f) = (if c then x else y).map f := by intros; split <;> rfl
  unfold storeByteSecure
  rw [← ite, ← ite, ← ite, ← ite]; rfl

private theorem readCsrSecure_umode_aux (st : SecureState) (a : Stage3Aux) (csr : BitVec 12)
    (h : ¬ (PRIV_U < csrMinPriv csr)) :
    readCsrSecure { st with aux := a } csr = readCsrSecure st csr := by
  have ne := fun t hT => csr_ne_of_priv csr t h hT
  unfold readCsrSecure readAux
  simp [ne CSR_MCYCLE (by decide), ne CSR_MINSTRET (by decide), ne CSR_MSCRATCH (by decide),
    ne CSR_MENVCFG (by decide), ne CSR_SENVCFG (by decide), ne CSR_STVEC (by decide),
    ne CSR_SSCRATCH (by decide), ne CSR_SEPC (by decide), ne CSR_SCAUSE (by decide),
    ne CSR_STVAL (by decide)]

/-- User mode neither reads nor writes the CSRs in `aux`. A step does the same with any other contents. -/
private theorem stepSecure_umode_aux (st : SecureState) (a : Stage3Aux) (hU : st.privMode = PRIV_U) :
    AuxStep a (stepSecure { st with aux := a }) (stepSecure st) := by
  have trap0 : ∀ (s : SecureState) (c t : BitVec 64),
      AuxStep a (trapSecure { s with aux := a } c t) (trapSecure s c t) := fun s c t => by
    unfold trapSecure; exact .ite ⟨false, rfl⟩ ⟨false, rfl⟩
  have trap : ∀ (s : SecureState) (c t : BitVec 64),
      AuxStep a (trapSecure (noRetire { s with aux := a }) c t) (trapSecure (noRetire s) c t) := fun s c t => by
    unfold trapSecure; exact .ite ⟨true, rfl⟩ ⟨true, rfl⟩
  have reg : ∀ (s : SecureState) (r : BitVec 5) (v p : BitVec 64),
      AuxStep a { writeRegSecure { s with aux := a } r v with pc := p } { writeRegSecure s r v with pc := p } :=
    fun s r v p => ⟨false, by unfold writeRegSecure; split <;> rfl⟩
  unfold stepSecure
  refine .ite ⟨false, rfl⟩ (.ite (trap0 st _ _) ?_)
  dsimp only
  generalize decode (readU32 st.mem st.pc) = insn
  cases insn with
  | lui _ _ | auipc _ _ | addi _ _ _ | slti _ _ _ | sltiu _ _ _ | xori _ _ _ | ori _ _ _ | andi _ _ _
  | slli _ _ _ | srli _ _ _ | srai _ _ _ | add _ _ _ | sub _ _ _ | sll _ _ _ | slt _ _ _
  | sltu _ _ _ | xor _ _ _ | srl _ _ _ | sra _ _ _ | or _ _ _ | and _ _ _ =>
    exact reg { st with mcycle := st.mcycle + 1 } _ _ _
  | jal _ _ | jalr _ _ _ =>
    exact .ite (trap { st with mcycle := st.mcycle + 1 } _ _) (reg { st with mcycle := st.mcycle + 1 } _ _ _)
  | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
    exact .ite (trap { st with mcycle := st.mcycle + 1 } _ _) ⟨false, rfl⟩
  | lb rd rs1 i | lbu rd rs1 i =>
    exact .load (fun _ => reg { st with mcycle := st.mcycle + 1 } _ _ _) (trap { st with mcycle := st.mcycle + 1 } _ _)
  | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
    exact .ite (reg { st with mcycle := st.mcycle + 1 } _ _ _) (trap { st with mcycle := st.mcycle + 1 } _ _)
  | sb rs1 rs2 i =>
    dsimp only
    have h := storeByteSecure_aux { st with mcycle := st.mcycle + 1 } a
    dsimp only at h
    rw [h]
    change AuxStep a (match (storeByteSecure { st with mcycle := st.mcycle + 1 }
      (readRegSecure { st with mcycle := st.mcycle + 1 } rs1 + i.signExtend 64)
      ((readRegSecure { st with mcycle := st.mcycle + 1 } rs2).extractLsb' 0 8)).map ({ · with aux := a }) with
      | some s => { s with pc := st.pc + 4#64 } | none => _) _
    cases storeByteSecure { st with mcycle := st.mcycle + 1 } _ _ with
    | none => exact trap { st with mcycle := st.mcycle + 1 } _ _
    | some s => exact ⟨false, rfl⟩
  | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
    exact .ite ⟨false, rfl⟩ (trap { st with mcycle := st.mcycle + 1 } _ _)
  | csrrw rd rs1 csr | csrrwi rd rs1 csr =>
    refine .ite_not (trap { st with mcycle := st.mcycle + 1 } _ _) fun hok => ?_
    have hU' : ¬ (PRIV_U < csrMinPriv csr) := fun hlt => hok (by simp [hU, csrPriv_of_lt st.mstatus hlt])
    rw [writeCsrSecure_umode_noop _ csr _ hU', writeCsrSecure_umode_noop _ csr _ hU',
      readCsrSecure_umode_aux { st with mcycle := st.mcycle + 1 } a csr hU']
    exact reg { st with mcycle := st.mcycle + 1 } _ _ _
  | csrrs rd rs1 csr | csrrc rd rs1 csr | csrrsi rd rs1 csr | csrrci rd rs1 csr =>
    refine .ite_not (trap { st with mcycle := st.mcycle + 1 } _ _) fun hok => ?_
    have hU' : ¬ (PRIV_U < csrMinPriv csr) := fun hlt => hok (by simp [hU, csrPriv_of_lt st.mstatus hlt])
    rw [writeCsrSecure_umode_noop _ csr _ hU', writeCsrSecure_umode_noop _ csr _ hU',
      readCsrSecure_umode_aux { st with mcycle := st.mcycle + 1 } a csr hU']
    simp only [ite_self]
    exact reg { st with mcycle := st.mcycle + 1 } _ _ _
  | ecall | ebreak | illegal _ => exact trap { st with mcycle := st.mcycle + 1 } _ _
  | wfi => exact .ite (trap { st with mcycle := st.mcycle + 1 } _ _) ⟨false, rfl⟩
  | mret => exact .ite (trap { st with mcycle := st.mcycle + 1 } _ _) ⟨false, rfl⟩

/-- A user-mode step changes no CSR in `aux`, except that `minstret` does not count an instruction
    that traps. -/
theorem umode_step_keeps_aux_csrs (st : SecureState) (hU : st.privMode = PRIV_U) :
    (stepSecure st).aux = st.aux ∨
    (stepSecure st).aux = { st.aux with instretOff := st.aux.instretOff - 1#64 } := by
  obtain ⟨k, h⟩ := stepSecure_umode_aux st st.aux hU
  have h' : (stepSecure st).aux = _ := congrArg SecureState.aux h
  cases k
  · exact Or.inl h'
  · exact Or.inr h'

/-- User mode never reads the CSRs in `aux`: with any other contents a step does the same. -/
theorem umode_step_ignores_aux (st : SecureState) (a : Stage3Aux) (hU : st.privMode = PRIV_U) :
    ∃ a', stepSecure { st with aux := a } = { stepSecure st with aux := a' } :=
  let ⟨_, h⟩ := stepSecure_umode_aux st a hU; ⟨_, h⟩

private theorem runUmode_aux (n : Nat) (st : SecureState) (a : Stage3Aux) :
    ∃ a', runUmode n { st with aux := a } = { runUmode n st with aux := a' } := by
  induction n generalizing st a with
  | zero => exact ⟨a, rfl⟩
  | succ k ih =>
    show ∃ a', runUmode k (stepWhileUmode { st with aux := a }) = { runUmode k (stepWhileUmode st) with aux := a' }
    unfold stepWhileUmode
    by_cases hU : (st.privMode == PRIV_U) = true
    · obtain ⟨t, h⟩ := umode_step_ignores_aux st a (beq_iff_eq.mp hU)
      rw [ite_eq_left hU, ite_eq_left (show (({ st with aux := a } : SecureState).privMode == PRIV_U) = true from hU), h]
      exact ih _ _
    · rw [ite_eq_right hU, ite_eq_right (show ¬ (({ st with aux := a } : SecureState).privMode == PRIV_U) = true from hU)]
      exact ih _ _

/-- `umode_secret_noninterference_lowEquiv` without the clause `aux` of `LowEquiv` on both sides. The
    two states may have different values in `mscratch`, in the S-mode trap CSRs and in the counters, and
    user mode learns nothing about them. -/
theorem umode_secret_noninterference_any_aux (n : Nat) (s1 s2 : SecureState)
    (hPmp : stage1PmpActive s1) (hLow : LowEquiv s1 { s2 with aux := s1.aux }) :
    LowEquiv (runUmode n s1) { runUmode n s2 with aux := (runUmode n s1).aux } := by
  have h := umode_secret_noninterference_lowEquiv n s1 _ hPmp hLow
  obtain ⟨a', hr⟩ := runUmode_aux n s2 s1.aux
  rw [hr] at h
  exact { h with aux := rfl }

/-! ### Section 8: Non-Vacuity Witness (Satisfiable Hypotheses with Distinct Secrets & Real Attack) -/

/-- Adversarial U-mode attack binary at `0x8000_2000`:
    computes `0x8000_1000` (`VAULT_BASE`) via `auipc a0, 0xFFFFF` and attempts `lb a1, 0(a0)`. -/
def adversarialVaultReadPayload : List (BitVec 32) :=
  [ encAuipc 10#5 0xFFFFF#20   -- 0x80002000: a0 := 0x80001000 (Secret Vault)
  , encLb    11#5 10#5 0#12    -- 0x80002004: attempt illegal load from Secret Vault
  , encJalBack4                -- 0x80002008: unreachable spin
  ]

private def witnessState (secretByte : BitVec 8) : SecureState :=
  { pc       := UCODE_BASE
    mem      := writeByte (initSecureMem [] adversarialVaultReadPayload) VAULT_BASE secretByte
    pmpcfg0  := STAGE1_PMPCFG0
    pmpaddr0 := STAGE1_PMPADDR0
    pmpaddr1 := STAGE1_PMPADDR1
    pmpaddr2 := STAGE1_PMPADDR2
    pmpaddr3 := STAGE1_PMPADDR3
    mtvec    := MROM_BASE + 0x80#64
    privMode := PRIV_U }

/-- Non-vacuity proof: concrete Stage-1 U-mode states holding DISTINCT secrets (`0xAA` vs `0x55`)
    satisfy `stage1PmpActive` and `LowEquiv`, execute the real adversarial vault-read attack,
    and trap identically with `mcause = 5 (Load Access Fault)`, `mtval = 0x8000_1000`, `a1 = 0`. -/
theorem nonvacuous_stage1_noninterference_witness :
    ∃ s1 s2 : SecureState,
      stage1PmpActive s1 ∧
      LowEquiv s1 s2 ∧
      s1.privMode = PRIV_U ∧
      s1.mem VAULT_BASE ≠ s2.mem VAULT_BASE ∧
      (runUmode 5 s1).mcause = CAUSE_LOAD_FAULT ∧
      (runUmode 5 s1).mtval = VAULT_BASE ∧
      (runUmode 5 s1).privMode = PRIV_M ∧
      readRegSecure (runUmode 5 s1) 11#5 = 0#64 ∧
      (runUmode 5 s2).mcause = CAUSE_LOAD_FAULT ∧
      (runUmode 5 s2).mtval = VAULT_BASE := by
  refine ⟨witnessState 0xAA#8, witnessState 0x55#8, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro a hNV
    have hne : a ≠ VAULT_BASE := by
      intro heq; subst heq; revert hNV; decide
    exact (writeByte_ne _ VAULT_BASE a 0xAA#8 hne).trans (writeByte_ne _ VAULT_BASE a 0x55#8 hne).symm
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- The case `mtvec = 0` of `umode_cannot_escalate_or_touch_csrs` is real: without a handler a trap from
    user mode enters M-mode at address 0, and the machine does not halt. -/
theorem umode_trap_without_handler_enters_mmode :
    ∃ st : SecureState, stage1PmpActive st ∧ st.privMode = PRIV_U ∧ st.mtvec = 0#64 ∧
      (stepSecure st).privMode = PRIV_M ∧ (stepSecure st).pc = 0#64 ∧
      (stepSecure st).trapped = true ∧ (stepSecure st).halted = false :=
  ⟨{ witnessState 0#8 with mtvec := 0#64, pc := VAULT_BASE },
    ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by decide⟩

/-! ### Stage-1 OS PMP + Sv39 Defense-in-Depth Theorems (Moved from Pure ISA `Sv39Mmu`) -/

theorem pmpAllow_stage1_nonm_exec (st : SecureState) (a : BitVec 64)
    (hPmp : stage1PmpActive st) (hNotM : st.privMode ≠ PRIV_M) :
    pmpAllow st a PMP_X = inUCode a := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3⟩
  unfold pmpAllow
  rw [pmpAllowRaw_eq_umode_of_ne_privM _ _ _ _ _ _ _ _ hNotM, hcfg, ha0, ha1, ha2, ha3]
  exact stage1_pmp_umode_exec_iff a

theorem pmpAllow_stage1_nonm_read (st : SecureState) (a : BitVec 64)
    (hPmp : stage1PmpActive st) (hNotM : st.privMode ≠ PRIV_M) :
    pmpAllow st a PMP_R = (inUCode a || inUData a) := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3⟩
  unfold pmpAllow
  rw [pmpAllowRaw_eq_umode_of_ne_privM _ _ _ _ _ _ _ _ hNotM, hcfg, ha0, ha1, ha2, ha3]
  exact stage1_pmp_umode_read_iff a

theorem pmpAllow_stage1_nonm_write (st : SecureState) (a : BitVec 64)
    (hPmp : stage1PmpActive st) (hNotM : st.privMode ≠ PRIV_M) :
    pmpAllow st a PMP_W = inUData a := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3⟩
  unfold pmpAllow
  rw [pmpAllowRaw_eq_umode_of_ne_privM _ _ _ _ _ _ _ _ hNotM, hcfg, ha0, ha1, ha2, ha3]
  exact stage1_pmp_umode_write_iff a

/-- Hardware PMP Defense-in-Depth W^X: under `stage1PmpActive` (and even with adversarial `W=1, X=1`
    page-table entries or in Bare mode!), no `va` can translate for BOTH `.write` and `.exec`. -/
theorem sv39_wx_enforced_pmp_defense_in_depth (st : SecureState) (sum : Bool) (va pa1 : BitVec 64)
    (hPmp : stage1PmpActive st)
    (hNotM : st.privMode ≠ PRIV_M)
    (hWrite : translateSv39 st sum va .write = some pa1) :
    translateSv39 st sum va .exec = none := by
  cases hExec : translateSv39 st sum va .exec with
  | none => rfl
  | some pa2 =>
    exfalso
    have hSamePa : pa1 = pa2 := by
      unfold translateSv39 at hWrite hExec
      by_cases hMode : (st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE) = true
      · simp only [hMode, ↓reduceIte] at hWrite hExec
        split at hWrite
        · cases hWrite
          split at hExec
          · cases hExec; rfl
          · cases hExec
        · cases hWrite
      · simp only [hMode] at hWrite hExec
        by_cases hSv : (satpMode st.satp == SATP_MODE_SV39) = true
        · simp only [hSv, ↓reduceIte] at hWrite hExec
          rcases sv39Walk_spec st sum va pa1 .write hWrite with ⟨pte1, hL1, _, _⟩
          rcases sv39Walk_spec st sum va pa2 .exec hExec with ⟨pte2, hL2, _, _⟩
          rw [hL1] at hL2
          cases hL2
          rfl
        · simp only [hSv] at hWrite
          cases hWrite
    subst hSamePa
    have hW := translateSv39_implies_pmpAllow st sum va pa1 .write hWrite
    have hX := translateSv39_implies_pmpAllow st sum va pa1 .exec hExec
    simp only [accessToPmpMask] at hW hX
    rw [pmpAllow_stage1_nonm_write st pa1 hPmp hNotM] at hW
    rw [pmpAllow_stage1_nonm_exec st pa1 hPmp hNotM] at hX
    have hDisj := inUData_not_inUCode pa1 hW
    rw [hX] at hDisj
    cases hDisj

/-- **Stage-1 Sv39+PMP Defense-in-Depth Headline Theorem (`sv39_vault_unmapped_pmp_layered`)**:
    For ANY `SecureState` with `stage1PmpActive st`, ANY non-M-mode privilege (`PRIV_S` or `PRIV_U`),
    ANY adversarial `satp`, ANY adversarial memory/page tables, ANY `va : BitVec 64`, and ANY
    `acc : MemAccess`, if `translateSv39 st sum va acc = some pa`, then:
    - `inVault pa = false` (Secret Vault `0x8000_1000..0x8000_1FFF` is strictly unreachable),
    - `inMModeRom pa = false` (M-mode Firmware ROM `0x8000_0000..0x8000_0FFF` is strictly unreachable),
    - `acc = .exec → inUCode pa = true` (execution confined to locked Code Sandbox),
    - `acc = .write → inUData pa = true` (writes confined to locked Data Sandbox). -/
theorem sv39_vault_unmapped_pmp_layered (st : SecureState) (sum : Bool)
    (va pa : BitVec 64) (acc : MemAccess)
    (hPmp : stage1PmpActive st)
    (hNotM : st.privMode ≠ PRIV_M)
    (hTrans : translateSv39 st sum va acc = some pa) :
    inVault pa = false ∧
    inMModeRom pa = false ∧
    (acc = .exec → inUCode pa = true) ∧
    (acc = .write → inUData pa = true) := by
  have hAllow := translateSv39_implies_pmpAllow st sum va pa acc hTrans
  cases acc with
  | read =>
    simp only [accessToPmpMask] at hAllow
    rw [pmpAllow_stage1_nonm_read st pa hPmp hNotM] at hAllow
    have hNV : inVault pa = false := inUCode_or_inUData_not_inVault pa hAllow
    have hNR : inMModeRom pa = false := by
      cases (Bool.or_eq_true _ _).mp hAllow with
      | inl hc => exact inUCode_not_inMModeRom pa hc
      | inr hd => exact inUData_not_inMModeRom pa hd
    exact ⟨hNV, hNR, (fun h => nomatch h), (fun h => nomatch h)⟩
  | write =>
    simp only [accessToPmpMask] at hAllow
    rw [pmpAllow_stage1_nonm_write st pa hPmp hNotM] at hAllow
    exact ⟨inUData_not_inVault pa hAllow, inUData_not_inMModeRom pa hAllow,
           (fun h => nomatch h), (fun _ => hAllow)⟩
  | exec =>
    simp only [accessToPmpMask] at hAllow
    rw [pmpAllow_stage1_nonm_exec st pa hPmp hNotM] at hAllow
    exact ⟨inUCode_not_inVault pa hAllow, inUCode_not_inMModeRom pa hAllow,
           (fun _ => hAllow), (fun h => nomatch h)⟩

/-- The same theorem for the strict translation `Sv39Hw.translateSv39Hw`, which checks `A` and `D` in the entry that maps
    the page and takes `SUM` and `MXR` from `mstatus`. It holds for every value of both bits. For `MXR = 1` it does not
    follow from `sv39_vault_unmapped_pmp_layered`, because a load may then use a page that `translateSv39` refuses. -/
theorem sv39_hw_vault_unmapped_pmp_layered (st : SecureState) (va pa : BitVec 64) (acc : MemAccess)
    (hPmp : stage1PmpActive st) (hNotM : st.privMode ≠ PRIV_M)
    (hTrans : PhysProofISA.Sv39Hw.translateSv39Hw st va acc = some pa) :
    inVault pa = false ∧
    inMModeRom pa = false ∧
    (acc = .exec → inUCode pa = true) ∧
    (acc = .write → inUData pa = true) := by
  -- Both theorems use only that PMP allows `pa`. Without translation (`satp = 0`) `pa` is its own address.
  have hPa := PhysProofISA.Sv39Hw.translateSv39Hw_implies_pmpAllow hTrans
  have hAllow : pmpAllow { st with satp := 0#64 } pa (accessToPmpMask acc) = true := hPa
  have hBare : (st.privMode == PRIV_M || satpMode 0#64 == SATP_MODE_BARE) = true := Bool.or_true _
  refine sv39_vault_unmapped_pmp_layered { st with satp := 0#64 } false pa pa acc hPmp hNotM ?_
  unfold translateSv39
  rw [hAllow, hBare]; rfl

/-- Compact 3-level Sv39 page table inside `UData` (`0x8000_3000`) demonstrating non-vacuity of
    `sv39_vault_unmapped_pmp_layered` directly under exact `stage1PmpActive`. -/
def witnessStage1Sv39Mem : BitVec 64 → BitVec 8 :=
  let m0 : BitVec 64 → BitVec 8 := fun _ => 0#8
  let ptePtr := mkSv39Pte 0x80003#44 PTE_V
  let m1 := writeU64 m0 0x80003000#64 ptePtr
  let m2 := writeU64 m1 0x80003008#64 ptePtr
  let m3 := writeU64 m2 0x80003010#64 witnessPteUCode
  let m4 := writeU64 m3 0x80003018#64 witnessPteUData
  writeU64 m4 0x80003020#64           witnessPteVault

def witnessStage1Sv39State : SecureState :=
  { pc       := 0x0000000000202000#64
    mem      := witnessStage1Sv39Mem
    pmpcfg0  := STAGE1_PMPCFG0
    pmpaddr0 := STAGE1_PMPADDR0
    pmpaddr1 := STAGE1_PMPADDR1
    pmpaddr2 := STAGE1_PMPADDR2
    pmpaddr3 := STAGE1_PMPADDR3
    satp     := 0x8000000000080003#64
    privMode := PRIV_U }

/-- Non-vacuity witness directly under exact Stage-1 PMP (`stage1PmpActive`): proves 3-level Sv39
    translation succeeds for UCode/UData while Stage-1 PMP1 blocks the malicious Vault mapping. -/
theorem sv39_stage1_nonvacuous_witness :
    stage1PmpActive witnessStage1Sv39State ∧
    translateSv39 witnessStage1Sv39State false 0x0000000000202000#64 .exec  = some 0x80002000#64 ∧
    translateSv39 witnessStage1Sv39State false 0x0000000000202000#64 .write = none ∧
    translateSv39 witnessStage1Sv39State false 0x0000000000203000#64 .write = some 0x80003000#64 ∧
    translateSv39 witnessStage1Sv39State false 0x0000000000203000#64 .exec  = none ∧
    sv39Lookup witnessStage1Sv39State 0x0000000000204000#64 = some (witnessPteVault, 0x80001000#64) ∧
    translateSv39 witnessStage1Sv39State false 0x0000000000204000#64 .read  = none ∧
    translateSv39 witnessStage1Sv39State false 0x0000000000204000#64 .write = none := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- The strict translation accepts the same code and data pages in this state, and PMP refuses the vault. With
    `MXR = 1` a load from the code page is still allowed, and one from the vault is still refused. -/
theorem sv39_hw_stage1_nonvacuous_witness :
    let mxr := { witnessStage1Sv39State with mstatus := 0x0000000A00080000#64 }
    PhysProofISA.Sv39Hw.translateSv39Hw witnessStage1Sv39State 0x0000000000202000#64 .exec = some 0x80002000#64 ∧
    PhysProofISA.Sv39Hw.translateSv39Hw witnessStage1Sv39State 0x0000000000203000#64 .write = some 0x80003000#64 ∧
    PhysProofISA.Sv39Hw.translateSv39Hw witnessStage1Sv39State 0x0000000000204000#64 .read = none ∧
    PhysProofISA.Sv39Hw.translateSv39Hw mxr 0x0000000000202000#64 .read = some 0x80002000#64 ∧
    PhysProofISA.Sv39Hw.translateSv39Hw mxr 0x0000000000204000#64 .read = none := by
  decide

end PhysProofOS.SecurityProof
