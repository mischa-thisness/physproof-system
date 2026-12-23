import PhysProofISA.Rv64Isa
import PhysProofISA.ItsCrypto
import PhysProofISA.Sv39Mmu
import PhysProofISA.Stage3Isa
import PhysProofSoC.SocCore

/-!
# PhysProofSoC.RefinementProof — Pure Kernel v0.2 Stage-3 Hardware Refinement, Custom-0 & Wire Noninterference

Mechanically verifies the complete `PhysProof-SoC v0.2` hardware security & functional refinement
stack with **0 `sorryAx`**, **0 `Lean.ofReduceBool`**, and **0 custom axioms**
(`⊆ [propext, Classical.choice, Quot.sound]`):

1. `rtl_vault_ce_low_in_non_mmode` & `rtl_vault_ce_low_in_umode`: **Single-Cycle Physical Vault Gate
   Isolation** — on EVERY clock cycle (`fetch`/`decode`/`exec`/`wb`) where `privMode ≠ PRIV_M`
   (BOTH U-mode AND S-mode!), physical wires `vaultCe`, `vaultWe`, `vaultZeroize` are `false` and
   `vaultRdataBus = 0#64`.
2. `rtl_inst_refines_stepStage3` & `rtl_inst_refines_stepSecure`: **Instruction-Level Stage-3 &
   Stage-1/2 ISA Refinement** — 4 synchronous clock cycles (`rtlRun 4`) from `.fetch` project
   identically to `PhysProofISA.Stage3Isa.stepStage3` (RV64I + M + W + Zicsr + 8-entry PMP + live Sv39),
   with Stage-1/2 `stepSecure` backward-compatibility corollary.
3. `rtl_umode_inst_refines_stepStage3`, `rtl_n_umode_insts_refines_runStage3` &
   `rtl_umode_code_refines_runStage3`: **Stage-3 U-Mode Refinement** — under 8-entry Stage-3 PMP,
   `4 * n` clock cycles give the same architectural state as `runStage3Umode n`, for every `n`, if
   each instruction fetched in U-mode is one that `Stage3Isa` implements (not `pp.mac61` or
   `pp.zeroize`). The third theorem derives that condition from a decidable check (`UmodeCodeStd`)
   of the two U-mode code pages in the initial memory.
4. `rtl_sv39_separates_page_fault_from_vault_pmp_fault`: **Cycle-Accurate Sv39 vs Vault PMP
   Separation** — under ANY live 3-level Sv39 page table inside the locked `pmp6` PT arena (`hwSv39VaultTestPt`), unmapped access
   (`VA 0x3000..0x3FFF`) traps Sv39 Page Fault (`mcause = 12/13/15`) while the adversarial Vault
   PTE (`VA 0x1000..0x1FFF → PA 0x8000_1000..0x8000_1FFF`) traps Physical Vault PMP Access Fault
   (`mcause = 5`), with `vaultCe = false` and `vaultRdataBus = 0#64` on EVERY cycle.
5. `rtl_pmp_lock_wire_immutable`: **Multi-Cycle 8-Entry Hardware PMP Lock Immutability (`Fin 8`)**
   — once `L=1` is latched on ANY of PMP entries `0..7`, its config byte and `pmpaddr0..7` remain
   permanently immutable across ANY `k : Nat` clock cycles in ANY privilege mode.
6. `rtl_custom0_mac61_eq_wcMac61`: **Verified `custom-0` `pp.mac61` Algebraic Exactness** —
   1-instruction R4-type `pp.mac61` equals `PhysProofISA.ItsCrypto.wcMac61` for ALL `k1, k2, msg : Fin P61`.
7. `rtl_custom0_zeroize_mmode_exact` & `rtl_custom0_zeroize_traps_non_mmode`: **Verified `custom-0`
   `pp.zeroize` Semantics & Privilege Gate** — clears target 8-byte Vault slot with exact Landauer
   `popcount64 oldWord` accounting in M-mode; traps `mcause = 2` with `vaultZeroize = false` and
   unchanged memory in U/S-mode.
8. `rtl_vault_zeroize_clears_slot` & `rtl_mac61_mmio_refines_itscrypto`: Hardware Vault Zeroizer
   and MAC61 MMIO exactness theorems.
9. `rtl_cycle_vault_noninterference`: **Cycle-Accurate Stage-3 + Sv39 + 8-PMP + `custom-0` Wire-Level
   Noninterference** — across ANY `k : Nat` clock cycles of ANY untrusted U-mode binary (including
   live 3-level Sv39 walks, RV64M/W, and `custom-0`), two `SocState`s agreeing outside the 4 KB
   Secret Vault produce bit-for-bit identical architectural state, FSM latches, `merasure`/`mtoggle`,
   and observable `RtlSignals` wires. `rtl_cycle_vault_noninterference_any_aux` is the same for two
   machines that also differ in the registers of `Stage3Aux`, for example in `mscratch`.
-/

namespace PhysProofSoC.RefinementProof

open PhysProofISA.Rv64
open PhysProofISA.ItsCrypto
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofSoC.Mac61Tile
open PhysProofSoC.LandauerTile
open PhysProofSoC.SocCore

/-! ### Section 1: Single-Cycle Physical Vault Gate Isolation (U-Mode AND S-Mode) -/

theorem hwVaultCe_non_mmode (priv : BitVec 2) (hNonM : priv ≠ PRIV_M) (addr : BitVec 64) (ok : Bool) :
    hwVaultCe priv addr ok = false := by
  unfold hwVaultCe
  have hF : (priv == PRIV_M) = false := beq_false_of_ne hNonM
  simp [hF]

theorem hwVaultCe_umode (addr : BitVec 64) (ok : Bool) :
    hwVaultCe PRIV_U addr ok = false :=
  hwVaultCe_non_mmode PRIV_U (by decide) addr ok

theorem hwLoad64Phys_non_mmode_vault (s : SocState) (stw : Stage3State) (pa : BitVec 64)
    (hNonM : stw.privMode ≠ PRIV_M) :
    (hwLoad64Phys s stw pa).2.1 = false ∧ (hwLoad64Phys s stw pa).2.2.1 = 0#64 := by
  unfold hwLoad64Phys
  have hPF : (effectivePriv stw.privMode stw.mstatus == PRIV_M) = false := by
    rw [effectivePriv_of_ne_m hNonM]; exact beq_false_of_ne hNonM
  simp only [hPF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases hDram : inDramRange pa 8 = true
  · simp only [hDram, ↓reduceIte]
    by_cases hV : inVault pa = true
    · simp [hV, hwVaultCe_non_mmode _ hNonM, hwVaultRdataBus]
    · simp [hV]
  · simp [hDram]

private def VaultQuiet (o : ExecOutcome) : Prop :=
  o.vaultCe = false ∧ o.vaultWe = false ∧ o.vaultRdata = 0#64 ∧ o.vaultZeroize = false

private theorem mkOutcome_vaultQuiet {s : SocState} {n : Stage3State} {rd : BitVec 5}
    {vce vwe : Bool} {vr : BitVec 64} {vz ma c0 uv : Bool} {ub : BitVec 8}
    {k1 k2 m e : BitVec 64} {eE eT : Nat}
    (h1 : vce = false) (h2 : vwe = false) (h3 : vr = 0#64) (h4 : vz = false) :
    VaultQuiet (mkOutcome s n rd vce vwe vr vz ma c0 uv ub k1 k2 m e eE eT) :=
  ⟨h1, h2, h3, h4⟩

private theorem bumpWalk_privMode (st : Stage3State) : (bumpWalk st).privMode = st.privMode := by
  unfold bumpWalk; split <;> rfl

private theorem bumpDataWalk_privMode (st : Stage3State) : (bumpDataWalk st).privMode = st.privMode := by
  unfold bumpDataWalk; split <;> rfl

private theorem bumpDataWalk_mstatus (st : Stage3State) : (bumpDataWalk st).mstatus = st.mstatus := by
  unfold bumpDataWalk; split <;> rfl

private theorem dataView_of_ne_m {st : Stage3State} (h : st.privMode ≠ PRIV_M) : st.dataView = st := by
  unfold Stage3State.dataView; rw [effectivePriv_of_ne_m h]

private theorem effectivePriv_m {priv : BitVec 2} {ms : BitVec 64} (h : effectivePriv priv ms = PRIV_M) :
    priv = PRIV_M := by
  by_cases hp : priv = PRIV_M
  · exact hp
  · rw [effectivePriv_of_ne_m hp] at h; exact absurd h hp

private theorem csrPriv_of_lt {priv : BitVec 2} (ms : BitVec 64) {csr : BitVec 12} (h : priv < csrMinPriv csr) :
    priv < csrPriv ms csr := by
  unfold csrPriv
  split
  · revert h; generalize csrMinPriv csr = p; revert priv p; decide
  · exact h

private theorem hwDoLoad_non_mmode_vault (s : SocState) (stf : Stage3State) (nextPc : BitVec 64)
    (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool)
    (hNonM : stf.privMode ≠ PRIV_M) :
    VaultQuiet (hwDoLoad s stf nextPc rd va width signed) := by
  unfold hwDoLoad
  dsimp only
  have hNonMW : (bumpDataWalk stf).privMode ≠ PRIV_M := by rw [bumpDataWalk_privMode]; exact hNonM
  have hVceF : ∀ a, hwVaultCe (bumpDataWalk stf).privMode a true = false :=
    fun a => hwVaultCe_non_mmode _ hNonMW a true
  have hVrF : ∀ a w, hwVaultRdataBus (hwVaultCe (bumpDataWalk stf).privMode a true) w = 0#64 :=
    fun a w => by rw [hVceF a]; rfl
  cases translateStage3 (bumpDataWalk stf).dataView va width .read with
  | pageFault => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | accessFault => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | misaligned => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | ok pa =>
    cases width with
    | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | succ w1 =>
      cases w1 with
      | zero =>
        dsimp only
        by_cases hU0 : (UART0_BASE <= pa && pa < UART0_BASE + 8#64) = true
        · simp only [hU0, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
        · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
          by_cases hDr : inDram pa = true
          · simp only [hDr, ↓reduceIte]; exact mkOutcome_vaultQuiet (hVceF pa) rfl (hVrF pa _) rfl
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
      | succ w2 =>
        cases w2 with
        | zero =>
          dsimp only
          by_cases hDr : inDramRange pa 2 = true
          · simp only [hDr, ↓reduceIte]; exact mkOutcome_vaultQuiet (hVceF pa) rfl (hVrF pa _) rfl
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
        | succ w3 =>
          cases w3 with
          | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
          | succ w4 =>
            cases w4 with
            | zero =>
              dsimp only
              by_cases hDr : inDramRange pa 4 = true
              · simp only [hDr, ↓reduceIte]; exact mkOutcome_vaultQuiet (hVceF pa) rfl (hVrF pa _) rfl
              · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
            | succ w5 =>
              cases w5 with
              | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
              | succ w6 =>
                cases w6 with
                | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
                | succ w7 =>
                  cases w7 with
                  | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
                  | succ w8 =>
                    cases w8 with
                    | zero =>
                      dsimp only
                      have hL := hwLoad64Phys_non_mmode_vault s (bumpDataWalk stf) pa hNonMW
                      cases hEq : hwLoad64Phys s (bumpDataWalk stf) pa with
                      | mk optVal rest =>
                        cases rest with
                        | mk vce rest2 =>
                          cases rest2 with
                          | mk vrdata macAct =>
                            rw [hEq] at hL
                            cases optVal with
                            | none => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
                            | some _ => exact mkOutcome_vaultQuiet hL.1 rfl hL.2 rfl
                    | succ _ => exact mkOutcome_vaultQuiet rfl rfl rfl rfl

private theorem hwDoStore_non_mmode_vault (s : SocState) (stf : Stage3State) (nextPc : BitVec 64)
    (va val : BitVec 64) (width : Nat) (hNonM : stf.privMode ≠ PRIV_M) :
    VaultQuiet (hwDoStore s stf nextPc va val width) := by
  unfold hwDoStore
  dsimp only
  have hNonMW : (bumpDataWalk stf).privMode ≠ PRIV_M := by rw [bumpDataWalk_privMode]; exact hNonM
  have hPF : (effectivePriv (bumpDataWalk stf).privMode (bumpDataWalk stf).mstatus == PRIV_M) = false := by
    rw [effectivePriv_of_ne_m hNonMW]; exact beq_false_of_ne hNonMW
  have hVceF : ∀ a, hwVaultCe (bumpDataWalk stf).privMode a true = false :=
    fun a => hwVaultCe_non_mmode _ hNonMW a true
  cases translateStage3 (bumpDataWalk stf).dataView va width .write with
  | pageFault => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | accessFault => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | misaligned => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | ok pa =>
    cases width with
    | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | succ w1 =>
      cases w1 with
      | zero =>
        dsimp only
        by_cases hU0 : (pa == UART0_BASE) = true
        · simp only [hU0, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
        · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
          by_cases hUr : (UART0_BASE < pa && pa < UART0_BASE + 8#64) = true
          · simp only [hUr, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
          · simp only [hUr, Bool.false_eq_true, ↓reduceIte]
            by_cases hDr : inDram pa = true
            · simp only [hDr, ↓reduceIte]; exact mkOutcome_vaultQuiet (hVceF pa) (hVceF pa) rfl rfl
            · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
      | succ w2 =>
        cases w2 with
        | zero =>
          dsimp only
          by_cases hDr : inDramRange pa 2 = true
          · simp only [hDr, ↓reduceIte]; exact mkOutcome_vaultQuiet (hVceF pa) (hVceF pa) rfl rfl
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
        | succ w3 =>
          cases w3 with
          | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
          | succ w4 =>
            cases w4 with
            | zero =>
              dsimp only
              by_cases hDr : inDramRange pa 4 = true
              · simp only [hDr, ↓reduceIte]; exact mkOutcome_vaultQuiet (hVceF pa) (hVceF pa) rfl rfl
              · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact mkOutcome_vaultQuiet rfl rfl rfl rfl
            | succ w5 =>
              cases w5 with
              | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
              | succ w6 =>
                cases w6 with
                | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
                | succ w7 =>
                  cases w7 with
                  | zero => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
                  | succ w8 =>
                    cases w8 with
                    | zero =>
                      dsimp only
                      simp only [hPF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      split
                      · exact mkOutcome_vaultQuiet (hVceF pa) (hVceF pa) rfl rfl
                      · exact mkOutcome_vaultQuiet rfl rfl rfl rfl
                    | succ _ => exact mkOutcome_vaultQuiet rfl rfl rfl rfl

private theorem execBaseInsn_non_mmode_vault (s : SocState) (stf : Stage3State)
    (nextPc : BitVec 64) (word : BitVec 32) (insn : Instr) (hNonM : stf.privMode ≠ PRIV_M) :
    VaultQuiet (execBaseInsn s stf nextPc word insn) := by
  unfold execBaseInsn
  cases insn with
  | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
    exact hwDoLoad_non_mmode_vault s stf nextPc _ _ _ _ hNonM
  | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
    exact hwDoStore_non_mmode_vault s stf nextPc _ _ _ hNonM
  | csrrw _ _ _ | csrrwi _ _ _ =>
    dsimp only; split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | csrrs _ _ _ | csrrc _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
    dsimp only; split
    · exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    · split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | wfi | mret | jal _ _ | jalr _ _ _
  | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
    dsimp only; split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | _ => exact mkOutcome_vaultQuiet rfl rfl rfl rfl

private theorem execStage3Insn_non_mmode_vault (s : SocState) (stf : Stage3State)
    (nextPc : BitVec 64) (word : BitVec 32) (insn : Stage3Instr) (hNonM : stf.privMode ≠ PRIV_M) :
    VaultQuiet (execStage3Insn s stf nextPc word insn) := by
  unfold execStage3Insn
  cases insn with
  | sfenceVma _ _ | sret => dsimp only; split <;> exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | base b => exact execBaseInsn_non_mmode_vault s stf nextPc word b hNonM
  | _ => exact mkOutcome_vaultQuiet rfl rfl rfl rfl

theorem execDatapath_non_mmode_vault (s : SocState) (hNonM : s.arch.privMode ≠ PRIV_M) :
    VaultQuiet (execDatapath s) := by
  unfold execDatapath
  dsimp only
  have hNonMF : (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).privMode ≠ PRIV_M := by
    rw [bumpWalk_privMode]; exact hNonM
  have hNeqM : ((bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).privMode != PRIV_M) = true :=
    bne_iff_ne.mpr hNonMF
  cases s.fetchStatus with
  | pageFault => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | accessFault => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | misaligned => exact mkOutcome_vaultQuiet rfl rfl rfl rfl
  | ok =>
    cases s.decOp with
    | stage3 i3 => exact execStage3Insn_non_mmode_vault s _ _ _ i3 hNonMF
    | ppZeroize _ _ =>
      dsimp only; simp only [hNeqM, ↓reduceIte]
      exact mkOutcome_vaultQuiet rfl rfl rfl rfl
    | _ => exact mkOutcome_vaultQuiet rfl rfl rfl rfl

/-- **Headline Theorem 1 (`rtl_vault_ce_low_in_non_mmode`)**:
    On EVERY synchronous hardware clock cycle (`fetch`, `decode`, `exec`, or `wb`) where the CPU
    is in ANY non-M privilege mode (`PRIV_U` OR `PRIV_S`), physical Vault wires `vaultCe`,
    `vaultWe`, and `vaultZeroize` are strictly `false` and `vaultRdataBus = 0#64` — regardless of
    Sv39 page tables, PMP configuration, or `custom-0` opcodes. -/
theorem rtl_vault_ce_low_in_non_mmode (s : SocState) (hNonM : s.arch.privMode ≠ PRIV_M) :
    (rtlStep s).lastSignals.vaultCe = false ∧
    (rtlStep s).lastSignals.vaultWe = false ∧
    (rtlStep s).lastSignals.vaultRdataBus = 0#64 ∧
    (rtlStep s).lastSignals.vaultZeroize = false := by
  unfold rtlStep
  by_cases hH : s.arch.stopped = true
  · simp [hH]
  · simp only [hH, Bool.false_eq_true, ↓reduceIte]
    cases s.phase
    · dsimp only
      cases translateStage3 s.arch s.arch.pc 4 .exec with
      | pageFault => exact ⟨rfl, rfl, rfl, rfl⟩
      | accessFault => exact ⟨rfl, rfl, rfl, rfl⟩
      | misaligned => exact ⟨rfl, rfl, rfl, rfl⟩
      | ok pcPa =>
        by_cases hD : (!inDramRange pcPa 4) = true
        · simp [hD]
        · simp [hD, hwVaultCe_non_mmode _ hNonM, hwVaultRdataBus]
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact execDatapath_non_mmode_vault s hNonM
    · exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Corollary (`rtl_vault_ce_low_in_umode`)**: U-mode specialization of `rtl_vault_ce_low_in_non_mmode`. -/
theorem rtl_vault_ce_low_in_umode (s : SocState) (hU : s.arch.privMode = PRIV_U) :
    (rtlStep s).lastSignals.vaultCe = false ∧
    (rtlStep s).lastSignals.vaultWe = false ∧
    (rtlStep s).lastSignals.vaultRdataBus = 0#64 ∧
    (rtlStep s).lastSignals.vaultZeroize = false :=
  rtl_vault_ce_low_in_non_mmode s (by rw [hU]; decide)

/-! ### Section 2: Instruction-Level Stage-3 Golden ISA Refinement (`rtlRun 4 = stepStage3`) -/

private theorem translateStage3_mcycle_indep (st : Stage3State) (va : BitVec 64)
    (w : Nat) (acc : MemAccess) :
    translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) va w acc =
    translateStage3 st va w acc := by
  unfold bumpWalk; split <;> rfl

private theorem translateStage3_bump_indep (st : Stage3State) (va : BitVec 64)
    (w : Nat) (acc : MemAccess) :
    translateStage3 (bumpWalk st) va w acc = translateStage3 st va w acc := by
  unfold bumpWalk; split <;> rfl

private theorem translateStage3_dataBump_indep (st : Stage3State) (va : BitVec 64)
    (w : Nat) (acc : MemAccess) :
    translateStage3 (bumpDataWalk st) va w acc = translateStage3 st va w acc := by
  unfold bumpDataWalk; split <;> rfl

private theorem socCsrExists_std (csr : BitVec 12) (h : isSocExtensionCsr csr = false) :
    socCsrExists csr = csrExists csr := by
  unfold isSocExtensionCsr at h
  rw [socCsrExists, h, Bool.or_false]

private theorem readSocCsr_std (s : SocState) (stf : Stage3State) (csr : BitVec 12)
    (h : isSocExtensionCsr csr = false) :
    readSocCsr s stf csr = readCsr3 stf csr := by
  unfold isSocExtensionCsr isSocTelemetryCsr at h
  simp only [Bool.or_eq_false_iff] at h
  unfold readSocCsr
  simp [h.1, h.2]

/-- The step does not use what only the core has: the `custom-0` words, the MMIO window of the MAC61 unit
    and the zeroizer in M-mode, and the two telemetry CSRs. Outside M-mode the core blocks every read of
    the Vault, so there PMP must refuse them too. All other instructions and CSRs are the same in both
    models. -/
def isStandardStage3Step (s : SocState) : Prop :=
  (s.arch.privMode = PRIV_M ∨ ∀ a, inVault a = true → pmpAllow8 s.arch s.arch.privMode a PMP_R = false) ∧
  (∀ pcPa, translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa → inDramRange pcPa 4 = true →
    let word := readU32 s.arch.mem pcPa
    decodeSoc word = .stage3 (decodeStage3 word) ∧
    (s.arch.privMode = PRIV_M →
      match decodeStage3 word with
      | .base (.ld _ rs1 imm12) => inSocMmio (readReg3 s.arch rs1 + imm12.signExtend 64) = false
      | .base (.sd rs1 _ imm12) => inSocMmio (readReg3 s.arch rs1 + imm12.signExtend 64) = false
      | _ => True) ∧
    (match decodeStage3 word with
     | .base (.csrrw _ _ csr) | .base (.csrrs _ _ csr) | .base (.csrrc _ _ csr)
     | .base (.csrrwi _ _ csr) | .base (.csrrsi _ _ csr) | .base (.csrrci _ _ csr) =>
       isSocExtensionCsr csr = false
     | _ => True))

private theorem rtlRun_4_fetch (s : SocState) (hPhase : s.phase = .fetch)
    (hH : s.arch.stopped = false) :
    let (fs, word) :=
      match translateStage3 s.arch s.arch.pc 4 .exec with
      | .pageFault   => (FetchStatus.pageFault, 0#32)
      | .accessFault => (FetchStatus.accessFault, 0#32)
      | .misaligned  => (FetchStatus.misaligned, 0#32)
      | .ok pcPa     => if !inDramRange pcPa 4 then (FetchStatus.accessFault, 0#32)
                        else (FetchStatus.ok, readU32 s.arch.mem pcPa)
    let sExec : SocState :=
      { s with
          phase := .exec
          clkCount := s.clkCount + 1 + 1
          ir := word
          fetchStatus := fs
          decOp := decodeSoc word
          lastSignals :=
            { phase := .decode, pc := s.arch.pc, privMode := s.arch.privMode
            , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0
            , sv39Active := s.arch.privMode != PRIV_M && satpMode s.arch.satp == SATP_MODE_SV39 } }
    (rtlRun 4 s).arch = (execDatapath sExec).nextArch ∧ (rtlRun 4 s).phase = .fetch := by
  have h2 : ∀ st : SocState, st.arch.stopped = false → st.phase = .decode →
      let se : SocState :=
        { st with
            phase := .exec
            clkCount := st.clkCount + 1
            decOp := decodeSoc st.ir
            lastSignals :=
              { phase := .decode, pc := st.arch.pc, privMode := st.arch.privMode
              , pmpLockBits := pmpLockWireVec st.arch.pmpcfg0
              , sv39Active := st.arch.privMode != PRIV_M && satpMode st.arch.satp == SATP_MODE_SV39 } }
      (rtlStep (rtlStep (rtlStep st))).arch = (execDatapath se).nextArch ∧
      (rtlStep (rtlStep (rtlStep st))).phase = .fetch := by
    intro st hHst hPst
    let se : SocState :=
      { st with
          phase := .exec
          clkCount := st.clkCount + 1
          decOp := decodeSoc st.ir
          lastSignals :=
            { phase := .decode, pc := st.arch.pc, privMode := st.arch.privMode
            , pmpLockBits := pmpLockWireVec st.arch.pmpcfg0
            , sv39Active := st.arch.privMode != PRIV_M && satpMode st.arch.satp == SATP_MODE_SV39 } }
    have hD : rtlStep st = se := by
      unfold rtlStep; simp only [se, hHst, Bool.false_eq_true, ↓reduceIte, hPst]
    have hE : rtlStep se =
        let o := execDatapath se
        { se with
            phase := .wb
            clkCount := se.clkCount + 1
            pendingArch := o.nextArch
            pendingMacK1 := o.nextMacK1
            pendingMacK2 := o.nextMacK2
            pendingMacMsg := o.nextMacMsg
            pendingMacExp := o.nextMacExp
            pendingErasures := o.erasureDelta
            pendingToggles := o.toggleDelta
            pendingUartV := o.uartTxValid
            pendingUartB := o.uartTxByte
            lastSignals :=
              { phase := .exec, pc := se.arch.pc, privMode := se.arch.privMode
              , pmpLockBits := pmpLockWireVec se.arch.pmpcfg0
              , vaultCe := o.vaultCe, vaultWe := o.vaultWe, vaultRdataBus := o.vaultRdata
              , vaultZeroize := o.vaultZeroize, mac61Active := o.mac61Active
              , custom0Active := o.custom0Active
              , sv39Active := se.arch.privMode != PRIV_M && satpMode se.arch.satp == SATP_MODE_SV39
              , uartTxValid := o.uartTxValid, uartTxByte := o.uartTxByte
              , erasureDelta := o.erasureDelta, toggleDelta := o.toggleDelta } } := by
      unfold rtlStep; simp only [se, hHst, Bool.false_eq_true, ↓reduceIte]
    change (rtlStep (rtlStep (rtlStep st))).arch = (execDatapath se).nextArch ∧
           (rtlStep (rtlStep (rtlStep st))).phase = .fetch
    rw [hD, hE]
    dsimp only
    unfold rtlStep
    simp only [se, hHst, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial⟩
  change _
  have h1 : ∀ st : SocState, (rtlStep (rtlStep (rtlStep (rtlStep st)))).arch = (rtlRun 4 st).arch ∧
      (rtlStep (rtlStep (rtlStep (rtlStep st)))).phase = (rtlRun 4 st).phase := fun _ => ⟨rfl, rfl⟩
  dsimp only
  cases hTr : translateStage3 s.arch s.arch.pc 4 .exec with
  | pageFault =>
    have hf : rtlStep s =
        { s with
            phase := .decode, clkCount := s.clkCount + 1
            ir := 0#32, fetchStatus := .pageFault
            lastSignals :=
              { phase := .fetch, pc := s.arch.pc, privMode := s.arch.privMode
              , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0
              , sv39Active := s.arch.privMode != PRIV_M && satpMode s.arch.satp == SATP_MODE_SV39 } } := by
      unfold rtlStep; simp only [hH, Bool.false_eq_true, ↓reduceIte, hPhase, hTr]
    show (rtlStep (rtlStep (rtlStep (rtlStep s)))).arch = _ ∧ (rtlStep (rtlStep (rtlStep (rtlStep s)))).phase = .fetch
    rw [hf]; exact h2 _ hH rfl
  | accessFault =>
    have hf : rtlStep s =
        { s with
            phase := .decode, clkCount := s.clkCount + 1
            ir := 0#32, fetchStatus := .accessFault
            lastSignals :=
              { phase := .fetch, pc := s.arch.pc, privMode := s.arch.privMode
              , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0
              , sv39Active := s.arch.privMode != PRIV_M && satpMode s.arch.satp == SATP_MODE_SV39 } } := by
      unfold rtlStep; simp only [hH, Bool.false_eq_true, ↓reduceIte, hPhase, hTr]
    show (rtlStep (rtlStep (rtlStep (rtlStep s)))).arch = _ ∧ (rtlStep (rtlStep (rtlStep (rtlStep s)))).phase = .fetch
    rw [hf]; exact h2 _ hH rfl
  | misaligned =>
    have hf : rtlStep s =
        { s with
            phase := .decode, clkCount := s.clkCount + 1
            ir := 0#32, fetchStatus := .misaligned
            lastSignals :=
              { phase := .fetch, pc := s.arch.pc, privMode := s.arch.privMode
              , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0
              , sv39Active := s.arch.privMode != PRIV_M && satpMode s.arch.satp == SATP_MODE_SV39 } } := by
      unfold rtlStep; simp only [hH, Bool.false_eq_true, ↓reduceIte, hPhase, hTr]
    show (rtlStep (rtlStep (rtlStep (rtlStep s)))).arch = _ ∧ (rtlStep (rtlStep (rtlStep (rtlStep s)))).phase = .fetch
    rw [hf]; exact h2 _ hH rfl
  | ok pcPa =>
    by_cases hD : inDramRange pcPa 4 = true
    · have hf : rtlStep s =
          let vce := hwVaultCe s.arch.privMode pcPa true
          let word := readU32 s.arch.mem pcPa
          { s with
              phase := .decode, clkCount := s.clkCount + 1
              ir := word, fetchStatus := .ok
              lastSignals :=
                { phase := .fetch, pc := s.arch.pc, privMode := s.arch.privMode
                , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0
                , vaultCe := vce, vaultWe := false
                , vaultRdataBus := hwVaultRdataBus vce (word.zeroExtend 64)
                , sv39Active := s.arch.privMode != PRIV_M && satpMode s.arch.satp == SATP_MODE_SV39 } } := by
        unfold rtlStep; simp only [hH, Bool.false_eq_true, ↓reduceIte, hPhase, hTr, hD, Bool.not_true]
      simp only [hD, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      show (rtlStep (rtlStep (rtlStep (rtlStep s)))).arch = _ ∧ (rtlStep (rtlStep (rtlStep (rtlStep s)))).phase = .fetch
      rw [hf]; exact h2 _ hH rfl
    · have hDf : inDramRange pcPa 4 = false := Bool.eq_false_iff.mpr hD
      have hf : rtlStep s =
          { s with
              phase := .decode, clkCount := s.clkCount + 1
              ir := 0#32, fetchStatus := .accessFault
              lastSignals :=
                { phase := .fetch, pc := s.arch.pc, privMode := s.arch.privMode
                , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0
                , sv39Active := s.arch.privMode != PRIV_M && satpMode s.arch.satp == SATP_MODE_SV39 } } := by
        unfold rtlStep; simp only [hH, Bool.false_eq_true, ↓reduceIte, hPhase, hTr, hDf, Bool.not_false]
      simp only [hDf, Bool.not_false, ↓reduceIte]
      show (rtlStep (rtlStep (rtlStep (rtlStep s)))).arch = _ ∧ (rtlStep (rtlStep (rtlStep (rtlStep s)))).phase = .fetch
      rw [hf]; exact h2 _ hH rfl

private theorem rtlRun_halted_noop (k : Nat) (s : SocState) (hH : s.arch.stopped = true) :
    (rtlRun k s).arch = s.arch ∧ (rtlRun k s).phase = s.phase := by
  induction k generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    have hStep : rtlStep s =
        { s with
            clkCount := s.clkCount + 1
            lastSignals :=
              { phase := s.phase, pc := s.arch.pc, privMode := s.arch.privMode
              , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0
              , sv39Active := s.arch.privMode != PRIV_M && satpMode s.arch.satp == SATP_MODE_SV39 } } := by
      unfold rtlStep; simp [hH]
    show (rtlRun j (rtlStep s)).arch = s.arch ∧ (rtlRun j (rtlStep s)).phase = s.phase
    rw [hStep]
    exact ih _ hH

private theorem hwVaultGate_noop_of_ok (st : Stage3State) (pa : BitVec 64) (width : Nat)
    (hWidth : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hVaultGate : st.privMode = PRIV_M ∨ ∀ a, inVault a = true → pmpAllow8 st st.privMode a PMP_R = false)
    (hAllow : pmpAllow8Range st st.privMode pa width PMP_R = true) :
    (inVault pa && !hwVaultCe st.privMode pa true) = false := by
  rcases hVaultGate with hM | hDeny
  · unfold hwVaultCe; rw [hM]; cases inVault pa <;> decide
  · have hP0 : pmpAllow8 st st.privMode pa PMP_R = true := by
      rcases hWidth with rfl | rfl | rfl | rfl
      · exact hAllow
      · exact (Bool.and_eq_true _ _ |>.mp hAllow).1
      · simp only [pmpAllow8Range, Bool.and_eq_true] at hAllow; exact hAllow.1.1.1
      · simp only [pmpAllow8Range, Bool.and_eq_true] at hAllow; exact hAllow.1.1.1.1.1.1.1.1
    cases hV : inVault pa
    · rfl
    · exfalso; have hF := hDeny pa hV; rw [hF] at hP0; cases hP0

private theorem hwVaultCe_true_of_mmode_inVault (priv : BitVec 2) (pa : BitVec 64)
    (hM : priv = PRIV_M) (hV : inVault pa = true) :
    hwVaultCe priv pa true = true := by
  unfold hwVaultCe; simp [hM, hV]

private theorem hwVaultGate_noop_of_ok_eff (st : Stage3State) (pa : BitVec 64) (width : Nat)
    (hWidth : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hVaultGate : st.privMode = PRIV_M ∨ ∀ a, inVault a = true → pmpAllow8 st st.privMode a PMP_R = false)
    (hAllow : pmpAllow8Range st (effectivePriv st.privMode st.mstatus) pa width PMP_R = true) :
    (inVault pa && !hwVaultCe st.privMode pa true) = false := by
  by_cases hM : st.privMode = PRIV_M
  · unfold hwVaultCe; rw [hM]; cases inVault pa <;> decide
  · rw [effectivePriv_of_ne_m hM] at hAllow; exact hwVaultGate_noop_of_ok st pa width hWidth hVaultGate hAllow

/-- Definitional mirror of private `PhysProofISA.Stage3Isa.doLoad3` so proofs can rewrite cleanly. -/
private def stage3LoadSpec (st1 : Stage3State) (nextPc : BitVec 64) (rd : BitVec 5)
    (va : BitVec 64) (width : Nat) (signed : Bool) : Stage3State :=
  let stw := bumpDataWalk st1
  match translateStage3 stw.dataView va width .read with
  | .pageFault   => trap3 stw CAUSE_LOAD_PAGE_FAULT va
  | .accessFault => trap3 stw CAUSE_LOAD_FAULT (accessFaultAddr3 stw.dataView va width .read)
  | .misaligned  => trap3 stw CAUSE_LOAD_MISALIGNED va
  | .ok pa =>
    match width with
    | 1 =>
      match (if UART0_BASE <= pa && pa < UART0_BASE + 8#64 then
               some (if pa == UART0_BASE + 5#64 then 0x60#8 else 0#8)
             else if inDram pa then some (stw.mem pa) else none) with
      | some b =>
        let v := if signed then b.signExtend 64 else b.zeroExtend 64
        { writeReg3 stw rd v with pc := nextPc }
      | none => trap3 stw CAUSE_LOAD_FAULT va
    | 2 =>
      if inDramRange pa 2 then
        let u := readU16 stw.mem pa
        let v := if signed then u.signExtend 64 else u.zeroExtend 64
        { writeReg3 stw rd v with pc := nextPc }
      else trap3 stw CAUSE_LOAD_FAULT va
    | 4 =>
      if inDramRange pa 4 then
        let u := readU32 stw.mem pa
        let v := if signed then u.signExtend 64 else u.zeroExtend 64
        { writeReg3 stw rd v with pc := nextPc }
      else trap3 stw CAUSE_LOAD_FAULT va
    | 8 =>
      if inDramRange pa 8 then
        { writeReg3 stw rd (readU64 stw.mem pa) with pc := nextPc }
      else trap3 stw CAUSE_LOAD_FAULT va
    | _ => trap3 stw CAUSE_LOAD_FAULT va

/-- Definitional mirror of private `PhysProofISA.Stage3Isa.doStore3` so proofs can rewrite cleanly. -/
private def stage3StoreSpec (st1 : Stage3State) (nextPc : BitVec 64)
    (va val : BitVec 64) (width : Nat) : Stage3State :=
  let stw := bumpDataWalk st1
  match translateStage3 stw.dataView va width .write with
  | .pageFault   => trap3 stw CAUSE_STORE_PAGE_FAULT va
  | .accessFault => trap3 stw CAUSE_STORE_FAULT (accessFaultAddr3 stw.dataView va width .write)
  | .misaligned  => trap3 stw CAUSE_STORE_MISALIGNED va
  | .ok pa =>
    match width with
    | 1 =>
      match (if pa == UART0_BASE then some { stw with uartTx := stw.uartTx ++ [val.extractLsb' 0 8] }
             else if UART0_BASE < pa && pa < UART0_BASE + 8#64 then some stw
             else if inDram pa then some { stw with mem := writeByte stw.mem pa (val.extractLsb' 0 8) }
             else none) with
      | some st2 => { st2 with pc := nextPc }
      | none     => trap3 stw CAUSE_STORE_FAULT va
    | 2 =>
      if inDramRange pa 2 then
        { stw with mem := writeU16 stw.mem pa (val.extractLsb' 0 16), pc := nextPc }
      else trap3 stw CAUSE_STORE_FAULT va
    | 4 =>
      if inDramRange pa 4 then
        { stw with mem := writeU32 stw.mem pa (val.extractLsb' 0 32), pc := nextPc }
      else trap3 stw CAUSE_STORE_FAULT va
    | 8 =>
      if inDramRange pa 8 then
        { stw with mem := writeU64 stw.mem pa val, pc := nextPc }
      else trap3 stw CAUSE_STORE_FAULT va
    | _ => trap3 stw CAUSE_STORE_FAULT va

private theorem translateStage3_mmode_eq (st : Stage3State) (va : BitVec 64) (w : Nat) (acc : MemAccess)
    (hM : st.privMode = PRIV_M) :
    translateStage3 st va w acc =
      if pmpAllow8Range st st.privMode va w (accessToPmpMask acc) then TransResult.ok va else TransResult.accessFault := by
  unfold translateStage3
  change (match (if st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE
          then TransResult.ok va else _) with
          | TransResult.ok p =>
              if crossesPageSv39 st va w then
                if pmpAllow8 st st.privMode p (accessToPmpMask acc) then TransResult.misaligned else TransResult.accessFault
              else if pmpAllow8Range st st.privMode p w (accessToPmpMask acc) then TransResult.ok p else TransResult.accessFault
          | TransResult.pageFault => TransResult.pageFault
          | TransResult.accessFault => TransResult.accessFault
          | TransResult.misaligned => TransResult.misaligned) = _
  simp [hM, crossesPageSv39]

private theorem hwDoLoad_nextArch_eq_spec (s : SocState) (stf : Stage3State) (nextPc : BitVec 64)
    (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool)
    (hW : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hVG : (bumpDataWalk stf).privMode = PRIV_M ∨
      ∀ a, inVault a = true → pmpAllow8 (bumpDataWalk stf) (bumpDataWalk stf).privMode a PMP_R = false)
    (hNoMmio : width = 8 → (bumpDataWalk stf).privMode = PRIV_M → inSocMmio va = false) :
    (hwDoLoad s stf nextPc rd va width signed).nextArch =
    stage3LoadSpec stf nextPc rd va width signed := by
  unfold hwDoLoad stage3LoadSpec; dsimp only
  cases hT : translateStage3 (bumpDataWalk stf).dataView va width .read with
  | pageFault => rfl
  | accessFault => rfl
  | misaligned => rfl
  | ok pa =>
    have hAllow := translateStage3_ok_implies_pmp _ _ _ _ _ hT
    have hNoV := hwVaultGate_noop_of_ok_eff (bumpDataWalk stf) pa width hW hVG hAllow
    rcases hW with rfl | rfl | rfl | rfl
    · dsimp only
      by_cases hU0 : (UART0_BASE <= pa && pa < UART0_BASE + 8#64) = true
      · simp [hU0, mkOutcome]
      · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
        by_cases hDr : inDram pa = true
        · simp [hDr, hNoV, mkOutcome]
        · simp [hDr, mkOutcome]
    · dsimp only
      by_cases hDr : inDramRange pa 2 = true <;> simp [hDr, hNoV, mkOutcome]
    · dsimp only
      by_cases hDr : inDramRange pa 4 = true <;> simp [hDr, hNoV, mkOutcome]
    · unfold hwLoad64Phys; dsimp only
      have hMmioF : (effectivePriv (bumpDataWalk stf).privMode (bumpDataWalk stf).mstatus == PRIV_M && inSocMmio pa) = false := by
        cases hPM : (effectivePriv (bumpDataWalk stf).privMode (bumpDataWalk stf).mstatus == PRIV_M)
        · rfl
        · have hM : effectivePriv (bumpDataWalk stf).privMode (bumpDataWalk stf).mstatus = PRIV_M := beq_iff_eq.mp hPM
          have hPaEq : pa = va := by
            rw [translateStage3_mmode_eq (bumpDataWalk stf).dataView _ _ _ hM] at hT
            by_cases hP : pmpAllow8Range (bumpDataWalk stf).dataView (bumpDataWalk stf).dataView.privMode va 8 (accessToPmpMask .read) = true
            · simp [hP] at hT; exact hT.symm
            · simp [hP] at hT
          rw [hPaEq, hNoMmio rfl (effectivePriv_m hM)]; rfl
      simp only [hMmioF, Bool.false_eq_true, ↓reduceIte]
      by_cases hDr : inDramRange pa 8 = true
      · simp only [hDr, ↓reduceIte]
        by_cases hV : inVault pa = true
        · have hVceT : hwVaultCe (bumpDataWalk stf).privMode pa true = true := by
            simp [hV] at hNoV; exact hNoV
          simp [hV, hVceT, hwVaultRdataBus, mkOutcome]
        · simp [hV, mkOutcome]
      · simp [hDr, mkOutcome]

private theorem hwDoStore_nextArch_eq_spec (s : SocState) (stf : Stage3State) (nextPc : BitVec 64)
    (va val : BitVec 64) (width : Nat)
    (hW : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hNoMmio : width = 8 → (bumpDataWalk stf).privMode = PRIV_M → inSocMmio va = false) :
    (hwDoStore s stf nextPc va val width).nextArch =
    stage3StoreSpec stf nextPc va val width := by
  unfold hwDoStore stage3StoreSpec; dsimp only
  cases hT : translateStage3 (bumpDataWalk stf).dataView va width .write with
  | pageFault => rfl
  | accessFault => rfl
  | misaligned => rfl
  | ok pa =>
    rcases hW with rfl | rfl | rfl | rfl
    · dsimp only
      by_cases hU0 : (pa == UART0_BASE) = true
      · simp [hU0, mkOutcome]
      · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
        by_cases hUr : (UART0_BASE < pa && pa < UART0_BASE + 8#64) = true
        · simp [hUr, mkOutcome]
        · simp only [hUr, Bool.false_eq_true, ↓reduceIte]
          by_cases hDr : inDram pa = true <;> simp [hDr, mkOutcome]
    · dsimp only
      by_cases hDr : inDramRange pa 2 = true <;> simp [hDr, mkOutcome]
    · dsimp only
      by_cases hDr : inDramRange pa 4 = true <;> simp [hDr, mkOutcome]
    · dsimp only
      have hMmioF : (effectivePriv (bumpDataWalk stf).privMode (bumpDataWalk stf).mstatus == PRIV_M && inSocMmio pa) = false := by
        cases hPM : (effectivePriv (bumpDataWalk stf).privMode (bumpDataWalk stf).mstatus == PRIV_M)
        · rfl
        · have hM : effectivePriv (bumpDataWalk stf).privMode (bumpDataWalk stf).mstatus = PRIV_M := beq_iff_eq.mp hPM
          have hPaEq : pa = va := by
            rw [translateStage3_mmode_eq (bumpDataWalk stf).dataView _ _ _ hM] at hT
            by_cases hP : pmpAllow8Range (bumpDataWalk stf).dataView (bumpDataWalk stf).dataView.privMode va 8 (accessToPmpMask .write) = true
            · simp [hP] at hT; exact hT.symm
            · simp [hP] at hT
          rw [hPaEq, hNoMmio rfl (effectivePriv_m hM)]; rfl
      have hZeroF : (effectivePriv (bumpDataWalk stf).privMode (bumpDataWalk stf).mstatus == PRIV_M && (pa == VAULT_ZEROIZE_ADDR)) = false := by
        cases hPM : (effectivePriv (bumpDataWalk stf).privMode (bumpDataWalk stf).mstatus == PRIV_M)
        · rfl
        · cases hZ : (pa == VAULT_ZEROIZE_ADDR)
          · rfl
          · exfalso
            have hInZ : inSocMmio pa = true := by rw [beq_iff_eq.mp hZ]; decide
            simp [hPM, hInZ] at hMmioF
      simp only [hZeroF, hMmioF, Bool.false_eq_true, ↓reduceIte]
      by_cases hDr : inDramRange pa 8 = true <;> simp [hDr, mkOutcome]

set_option maxHeartbeats 1000000 in
/-- **Headline Theorem 2 (`rtl_inst_refines_stepStage3`)**:
    Starting in `.fetch` phase, executing 4 hardware clock cycles (`rtlRun 4 s`) retires
    exactly one instruction whose architectural projection `(rtlRun 4 s).arch` is bit-for-bit
    identical to `PhysProofISA.Stage3Isa.stepStage3 s.arch` (full RV64I + M + W + Zicsr + 8-entry PMP +
    live 3-level Sv39 MMU), returning cleanly to `.fetch` phase. -/
theorem rtl_inst_refines_stepStage3 (s : SocState)
    (hPhase : s.phase = .fetch) (hStd : isStandardStage3Step s) :
    (rtlRun 4 s).arch = stepStage3 s.arch ∧ (rtlRun 4 s).phase = .fetch := by
  rcases hStd with ⟨hVaultGate, hFetchSpec⟩
  by_cases hH : s.arch.stopped = true
  · have hr := rtlRun_halted_noop 4 s hH
    rw [hr.1, hr.2, hPhase]; unfold stepStage3; simp [hH]
  · have hHf : s.arch.stopped = false := Bool.eq_false_iff.mpr hH
    have h4 := rtlRun_4_fetch s hPhase hHf
    dsimp only at h4
    refine ⟨h4.1.trans ?_, h4.2⟩
    have hTrEq : translateStage3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }) s.arch.pc 4 .exec =
                 translateStage3 s.arch s.arch.pc 4 .exec :=
      translateStage3_mcycle_indep s.arch s.arch.pc 4 .exec
    cases hTr : translateStage3 s.arch s.arch.pc 4 .exec with
    | pageFault =>
      unfold stepStage3 execDatapath
      simp [hHf, hTrEq, hTr, mkOutcome]
    | accessFault =>
      unfold stepStage3 execDatapath
      simp [hHf, hTrEq, hTr, mkOutcome]
    | misaligned =>
      unfold stepStage3 execDatapath
      simp [hHf, hTrEq, hTr, mkOutcome]
    | ok pcPa =>
      by_cases hDram : inDramRange pcPa 4 = true
      · simp only [hDram, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hSpec := hFetchSpec pcPa hTr hDram
        rcases hSpec with ⟨hDecEq, hNoMmio, hNoCsr⟩
        unfold stepStage3 execDatapath
        simp only [hHf, Bool.false_eq_true, ↓reduceIte, hTrEq, hTr, hDram, Bool.not_true]
        have hWordEq : readU32 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).mem pcPa = readU32 s.arch.mem pcPa := by
          have hMemEq : (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).mem = s.arch.mem := by
            unfold bumpWalk; split <;> rfl
          rw [hMemEq]
        rw [hWordEq, hDecEq]
        dsimp only
        unfold execStage3Insn
        generalize hD3 : decodeStage3 (readU32 s.arch.mem pcPa) = i3
        rw [hD3] at hNoMmio hNoCsr
        let stf := bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }
        have hStfPriv : stf.privMode = s.arch.privMode := bumpWalk_privMode _
        have hStfReg : ∀ r, readReg3 stf r = readReg3 s.arch r := fun r => by unfold stf bumpWalk; split <;> rfl
        have hStfVG : stf.privMode = PRIV_M ∨ ∀ a, inVault a = true → pmpAllow8 stf stf.privMode a PMP_R = false := by
          rcases hVaultGate with hM | hD
          · exact Or.inl (hStfPriv.trans hM)
          · right; intro a ha; rw [hStfPriv]
            have hPmpEq : pmpAllow8 stf s.arch.privMode a PMP_R = pmpAllow8 s.arch s.arch.privMode a PMP_R := by
              unfold stf bumpWalk; split <;> rfl
            rw [hPmpEq]; exact hD a ha
        have hStwVG : (bumpDataWalk stf).privMode = PRIV_M ∨
            ∀ a, inVault a = true → pmpAllow8 (bumpDataWalk stf) (bumpDataWalk stf).privMode a PMP_R = false := by
          rcases hStfVG with hM | hD
          · exact Or.inl ((bumpDataWalk_privMode stf).trans hM)
          · right; intro a ha; rw [bumpDataWalk_privMode]
            have hPmpEq : pmpAllow8 (bumpDataWalk stf) stf.privMode a PMP_R = pmpAllow8 stf stf.privMode a PMP_R := by
              unfold bumpDataWalk; split <;> rfl
            rw [hPmpEq]; exact hD a ha
        cases i3 with
        | sfenceVma _ _ =>
          dsimp only
          by_cases hU : sfenceIllegal stf.privMode stf.mstatus = true <;> (dsimp only [stf] at hU; simp only [hU, Bool.false_eq_true, ↓reduceIte, mkOutcome])
        | sret =>
          dsimp only
          by_cases hU : sretIllegal stf.privMode stf.mstatus = true <;> (dsimp only [stf] at hU; simp only [hU, Bool.false_eq_true, ↓reduceIte, mkOutcome])
        | base baseOp =>
          unfold execBaseInsn
          cases baseOp with
          | lb rd rs1 imm12 =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 1 true (Or.inl rfl) hStwVG (fun h => by cases h)
          | lbu rd rs1 imm12 =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 1 false (Or.inl rfl) hStwVG (fun h => by cases h)
          | lh rd rs1 imm12 =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 2 true (Or.inr (Or.inl rfl)) hStwVG (fun h => by cases h)
          | lhu rd rs1 imm12 =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 2 false (Or.inr (Or.inl rfl)) hStwVG (fun h => by cases h)
          | lw rd rs1 imm12 =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 4 true (Or.inr (Or.inr (Or.inl rfl))) hStwVG (fun h => by cases h)
          | lwu rd rs1 imm12 =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 4 false (Or.inr (Or.inr (Or.inl rfl))) hStwVG (fun h => by cases h)
          | ld rd rs1 imm12 =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 8 false (Or.inr (Or.inr (Or.inr rfl))) hStwVG
              (fun _ hM => by rw [hStfReg]; exact hNoMmio (by rw [bumpDataWalk_privMode, hStfPriv] at hM; exact hM))
          | sb rs1 rs2 imm12 =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 1 (Or.inl rfl) (fun h => by cases h)
          | sh rs1 rs2 imm12 =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 2 (Or.inr (Or.inl rfl)) (fun h => by cases h)
          | sw rs1 rs2 imm12 =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 4 (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h)
          | sd rs1 rs2 imm12 =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 8 (Or.inr (Or.inr (Or.inr rfl)))
              (fun _ hM => by rw [hStfReg]; exact hNoMmio (by rw [bumpDataWalk_privMode, hStfPriv] at hM; exact hM))
          | jal _ off =>
            dsimp only
            cases jumpMisaligned (s.arch.pc + off.signExtend 64) <;> rfl
          | jalr _ _ _ =>
            dsimp only
            split <;> rfl
          | beq _ _ off | bne _ _ off | blt _ _ off | bge _ _ off | bltu _ _ off | bgeu _ _ off =>
            dsimp only
            split <;> rfl
          | csrrw _ _ csr =>
            dsimp only
            rw [socCsrExists_std _ hNoCsr]
            by_cases hTr : (stf.privMode < csrPriv stf.mstatus csr || csrReadOnly csr || !csrExists csr) = true <;> dsimp only [stf] at hTr
            · simp only [hTr, ↓reduceIte, mkOutcome]
            · simp only [hTr, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                         readSocCsr_std _ _ csr hNoCsr]
          | csrrwi _ _ csr =>
            dsimp only
            rw [socCsrExists_std _ hNoCsr]
            by_cases hTr : (stf.privMode < csrPriv stf.mstatus csr || csrReadOnly csr || !csrExists csr) = true <;> dsimp only [stf] at hTr
            · simp only [hTr, ↓reduceIte, mkOutcome]
            · simp only [hTr, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                         readSocCsr_std _ _ csr hNoCsr]
          | csrrs _ rs1 csr =>
            dsimp only
            rw [socCsrExists_std _ hNoCsr]
            by_cases hTr : (stf.privMode < csrPriv stf.mstatus csr || (rs1 != 0#5 && csrReadOnly csr) || !csrExists csr) = true <;> dsimp only [stf] at hTr
            · simp only [hTr, ↓reduceIte, mkOutcome]
            · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
              by_cases hZ : (rs1 != 0#5) = true <;>
                simp only [hZ, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                           readSocCsr_std _ _ csr hNoCsr]
          | csrrc _ rs1 csr =>
            dsimp only
            rw [socCsrExists_std _ hNoCsr]
            by_cases hTr : (stf.privMode < csrPriv stf.mstatus csr || (rs1 != 0#5 && csrReadOnly csr) || !csrExists csr) = true <;> dsimp only [stf] at hTr
            · simp only [hTr, ↓reduceIte, mkOutcome]
            · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
              by_cases hZ : (rs1 != 0#5) = true <;>
                simp only [hZ, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                           readSocCsr_std _ _ csr hNoCsr]
          | csrrsi _ zimm csr =>
            dsimp only
            rw [socCsrExists_std _ hNoCsr]
            by_cases hTr : (stf.privMode < csrPriv stf.mstatus csr || (zimm != 0#5 && csrReadOnly csr) || !csrExists csr) = true <;> dsimp only [stf] at hTr
            · simp only [hTr, ↓reduceIte, mkOutcome]
            · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
              by_cases hZ : (zimm != 0#5) = true <;>
                simp only [hZ, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                           readSocCsr_std _ _ csr hNoCsr]
          | csrrci _ zimm csr =>
            dsimp only
            rw [socCsrExists_std _ hNoCsr]
            by_cases hTr : (stf.privMode < csrPriv stf.mstatus csr || (zimm != 0#5 && csrReadOnly csr) || !csrExists csr) = true <;> dsimp only [stf] at hTr
            · simp only [hTr, ↓reduceIte, mkOutcome]
            · simp only [hTr, Bool.false_eq_true, ↓reduceIte]
              by_cases hZ : (zimm != 0#5) = true <;>
                simp only [hZ, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                           readSocCsr_std _ _ csr hNoCsr]
          | wfi =>
            dsimp only
            by_cases hU : wfiIllegal stf.privMode stf.mstatus = true <;> (dsimp only [stf] at hU; simp only [hU, Bool.false_eq_true, ↓reduceIte, mkOutcome])
          | mret =>
            dsimp only
            by_cases hN : (stf.privMode != PRIV_M) = true <;> (dsimp only [stf] at hN; simp only [hN, Bool.false_eq_true, ↓reduceIte, mkOutcome])
          | _ => rfl
        | _ => rfl
      · have hDramF : inDramRange pcPa 4 = false := Bool.eq_false_iff.mpr hDram
        simp only [hDramF, Bool.not_false, ↓reduceIte]
        unfold stepStage3 execDatapath
        simp [hHf, hTrEq, hTr, hDramF, mkOutcome]

/-- Backward-compatibility predicate linking Stage-1/2 `SecureState` execution to `v0.2` `SocState`:
    `satp.MODE = Bare`, upper PMP entries 4..7 OFF, fetch succeeds, and instruction is standard RV64I/Zicsr.
    `stepSecure` has no RV64M, no RV64W, no `fence`, no `sfence.vma`, no `sret` and no `pmpaddr4..7`, and it does
    not count a refused fetch in `mcycle`. -/
def isStage12CompatStep (s : SocState) : Prop :=
  isStandardStage3Step s ∧
  satpMode s.arch.satp = SATP_MODE_BARE ∧
  s.arch.pmpcfg0.extractLsb' 32 8 = 0#8 ∧
  s.arch.pmpcfg0.extractLsb' 40 8 = 0#8 ∧
  s.arch.pmpcfg0.extractLsb' 48 8 = 0#8 ∧
  s.arch.pmpcfg0.extractLsb' 56 8 = 0#8 ∧
  (pmpAllowRange (toSecureState s.arch) s.arch.pc 4 PMP_X && inDramRange s.arch.pc 4) = true ∧
  decodeStage3 (readU32 s.arch.mem s.arch.pc) = .base (decode (readU32 s.arch.mem s.arch.pc)) ∧
  (match decode (readU32 s.arch.mem s.arch.pc) with
   | .csrrw _ _ csr | .csrrs _ _ csr | .csrrc _ _ csr
   | .csrrwi _ _ csr | .csrrsi _ _ csr | .csrrci _ _ csr =>
     csr ≠ CSR_PMPADDR4 ∧ csr ≠ CSR_PMPADDR5 ∧ csr ≠ CSR_PMPADDR6 ∧ csr ≠ CSR_PMPADDR7
   | _ => True)

private theorem pmpAllow8_eq_pmpAllow_compat (st : Stage3State) (p : BitVec 64) (m : BitVec 8)
    (h4 : st.pmpcfg0.extractLsb' 32 8 = 0#8) (h5 : st.pmpcfg0.extractLsb' 40 8 = 0#8)
    (h6 : st.pmpcfg0.extractLsb' 48 8 = 0#8) (h7 : st.pmpcfg0.extractLsb' 56 8 = 0#8) :
    pmpAllow8 st st.privMode p m = pmpAllow (toSecureState st) p m :=
  pmpAllow8_eq_pmpAllowRaw_when_hi_off st.privMode st.pmpcfg0
    st.pmpaddr0 st.pmpaddr1 st.pmpaddr2 st.pmpaddr3
    st.pmpaddr4 st.pmpaddr5 st.pmpaddr6 st.pmpaddr7 p m h4 h5 h6 h7

private theorem pmpSplitsDword8_eq_compat (st : Stage3State) (p : BitVec 64)
    (h4 : st.pmpcfg0.extractLsb' 32 8 = 0#8) (h5 : st.pmpcfg0.extractLsb' 40 8 = 0#8)
    (h6 : st.pmpcfg0.extractLsb' 48 8 = 0#8) (h7 : st.pmpcfg0.extractLsb' 56 8 = 0#8) :
    pmpSplitsDword8 st p = pmpSplitsDword (toSecureState st) p := by
  have hOff : ∀ a b c : BitVec 64, pmpEntryMatch 0#8 a b c = false := fun _ _ _ => rfl
  unfold pmpSplitsDword8 pmpSplitsDword pmpFirstMatch8 pmpFirstMatch
  simp only [h4, h5, h6, h7, hOff, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem pmpAllow8Range_eq_compat (st : Stage3State) (p : BitVec 64) (w : Nat) (m : BitVec 8)
    (h4 : st.pmpcfg0.extractLsb' 32 8 = 0#8) (h5 : st.pmpcfg0.extractLsb' 40 8 = 0#8)
    (h6 : st.pmpcfg0.extractLsb' 48 8 = 0#8) (h7 : st.pmpcfg0.extractLsb' 56 8 = 0#8) :
    pmpAllow8Range st st.privMode p w m = pmpAllowRange (toSecureState st) p w m := by
  cases w with
  | zero => rfl
  | succ w1 =>
    cases w1 with
    | zero => exact pmpAllow8_eq_pmpAllow_compat st p m h4 h5 h6 h7
    | succ w2 =>
      cases w2 with
      | zero => simp [pmpAllow8Range, pmpAllowRange, pmpAllow8_eq_pmpAllow_compat st _ m h4 h5 h6 h7]
      | succ w3 =>
        cases w3 with
        | zero => rfl
        | succ w4 =>
          cases w4 with
          | zero => simp [pmpAllow8Range, pmpAllowRange, pmpAllow8_eq_pmpAllow_compat st _ m h4 h5 h6 h7]
          | succ w5 =>
            cases w5 with
            | zero => rfl
            | succ w6 =>
              cases w6 with
              | zero => rfl
              | succ w7 =>
                cases w7 with
                | zero => rfl
                | succ w8 =>
                  cases w8 with
                  | zero => simp [pmpAllow8Range, pmpAllowRange, pmpAllow8_eq_pmpAllow_compat st _ m h4 h5 h6 h7,
                      pmpSplitsDword8_eq_compat st p h4 h5 h6 h7]
                  | succ _ => rfl

private theorem translateStage3_bare_eq (st : Stage3State) (va : BitVec 64) (w : Nat) (acc : MemAccess)
    (hBare : satpMode st.satp = SATP_MODE_BARE) :
    translateStage3 st va w acc =
      if pmpAllow8Range st st.privMode va w (accessToPmpMask acc) then TransResult.ok va else TransResult.accessFault := by
  unfold translateStage3
  change (match (if st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE
          then TransResult.ok va else _) with
          | TransResult.ok p =>
              if crossesPageSv39 st va w then
                if pmpAllow8 st st.privMode p (accessToPmpMask acc) then TransResult.misaligned else TransResult.accessFault
              else if pmpAllow8Range st st.privMode p w (accessToPmpMask acc) then TransResult.ok p else TransResult.accessFault
          | TransResult.pageFault => TransResult.pageFault
          | TransResult.accessFault => TransResult.accessFault
          | TransResult.misaligned => TransResult.misaligned) = _
  have hNotSv39 : (SATP_MODE_BARE == SATP_MODE_SV39) = false := by decide
  simp [hBare, crossesPageSv39, hNotSv39]

private theorem bumpWalk_bare (st : Stage3State) (hBare : satpMode st.satp = SATP_MODE_BARE) :
    bumpWalk st = st := by
  unfold bumpWalk; rw [hBare]; simp [SATP_MODE_BARE, SATP_MODE_SV39]

private theorem toSecureState_trap3 (st : Stage3State) (c tv : BitVec 64) :
    toSecureState (trap3 st c tv) = trapSecure (noRetire (toSecureState st)) c tv := by
  unfold trap3 trapSecure noRetire
  by_cases hM : (st.mtvec != 0#64) = true <;> simp [hM, toSecureState]

private theorem toSecureState_ite (c : Bool) {a b : Stage3State} {a' b' : SecureState}
    (ha : toSecureState a = a') (hb : toSecureState b = b') :
    toSecureState (if c then a else b) = if c then a' else b' := by
  cases c
  · exact hb
  · exact ha

private theorem toSecureState_writeReg3 (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) :
    toSecureState (writeReg3 st rd v) = writeRegSecure (toSecureState st) rd v := by
  unfold writeReg3 writeRegSecure
  by_cases hZ : (rd == 0#5) = true <;> simp [hZ, toSecureState]

private theorem toSecureState_writeReg3_pc (st : Stage3State) (rd : BitVec 5) (v p : BitVec 64) :
    toSecureState { writeReg3 st rd v with pc := p } =
    { writeRegSecure (toSecureState st) rd v with pc := p } := by
  unfold writeReg3 writeRegSecure
  by_cases hZ : (rd == 0#5) = true <;> simp [hZ, toSecureState]

private theorem toSecureState_setPc (st : Stage3State) (p : BitVec 64) :
    toSecureState { st with pc := p } = { toSecureState st with pc := p } := rfl

private theorem readCsr3_eq_compat (st : Stage3State) (csr : BitVec 12)
    (h4 : csr ≠ CSR_PMPADDR4) (h5 : csr ≠ CSR_PMPADDR5)
    (h6 : csr ≠ CSR_PMPADDR6) (h7 : csr ≠ CSR_PMPADDR7) :
    readCsr3 st csr = readCsrSecure (toSecureState st) csr := by
  unfold readCsr3 readCsrSecure toSecureState
  simp only [beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7,
             Bool.false_eq_true, ↓reduceIte]

private theorem writeCsr3_eq_compat (st : Stage3State) (csr : BitVec 12) (v : BitVec 64)
    (h4 : csr ≠ CSR_PMPADDR4) (h5 : csr ≠ CSR_PMPADDR5)
    (h6 : csr ≠ CSR_PMPADDR6) (h7 : csr ≠ CSR_PMPADDR7) :
    toSecureState (writeCsr3 st csr v) = writeCsrSecure (toSecureState st) csr v := by
  unfold writeCsr3 writeCsrSecure
  simp only [beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7,
             Bool.false_eq_true, ↓reduceIte]
  by_cases c0 : csr == CSR_MSTATUS; · simp [c0, toSecureState]
  simp only [c0, Bool.false_eq_true, ↓reduceIte]
  by_cases c1 : csr == CSR_MTVEC; · simp [c1, toSecureState]
  simp only [c1, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : csr == CSR_MEPC; · simp [c2, toSecureState]
  simp only [c2, Bool.false_eq_true, ↓reduceIte]
  by_cases c3 : csr == CSR_MCAUSE; · simp [c3, toSecureState]
  simp only [c3, Bool.false_eq_true, ↓reduceIte]
  by_cases c4 : csr == CSR_MTVAL; · simp [c4, toSecureState]
  simp only [c4, Bool.false_eq_true, ↓reduceIte]
  by_cases c5 : csr == CSR_PMPCFG0; · simp [c5, toSecureState]
  simp only [c5, Bool.false_eq_true, ↓reduceIte]
  by_cases c6 : csr == CSR_PMPADDR0
  · simp only [c6, ↓reduceIte]
    change toSecureState (if pmpAddrLocked st.pmpcfg0 0 = true then st else _) =
           (if pmpAddrLocked st.pmpcfg0 0 = true then toSecureState st else _)
    by_cases hL : pmpAddrLocked st.pmpcfg0 0 = true <;> simp only [hL, Bool.false_eq_true, ↓reduceIte, toSecureState]
  simp only [c6, Bool.false_eq_true, ↓reduceIte]
  by_cases c7 : csr == CSR_PMPADDR1
  · simp only [c7, ↓reduceIte]
    change toSecureState (if pmpAddrLocked st.pmpcfg0 1 = true then st else _) =
           (if pmpAddrLocked st.pmpcfg0 1 = true then toSecureState st else _)
    by_cases hL : pmpAddrLocked st.pmpcfg0 1 = true <;> simp only [hL, Bool.false_eq_true, ↓reduceIte, toSecureState]
  simp only [c7, Bool.false_eq_true, ↓reduceIte]
  by_cases c8 : csr == CSR_PMPADDR2
  · simp only [c8, ↓reduceIte]
    change toSecureState (if pmpAddrLocked st.pmpcfg0 2 = true then st else _) =
           (if pmpAddrLocked st.pmpcfg0 2 = true then toSecureState st else _)
    by_cases hL : pmpAddrLocked st.pmpcfg0 2 = true <;> simp only [hL, Bool.false_eq_true, ↓reduceIte, toSecureState]
  simp only [c8, Bool.false_eq_true, ↓reduceIte]
  by_cases c9 : csr == CSR_PMPADDR3
  · simp only [c9, ↓reduceIte]
    change toSecureState (if pmpAddrLocked st.pmpcfg0 3 = true then st else _) =
           (if pmpAddrLocked st.pmpcfg0 3 = true then toSecureState st else _)
    by_cases hL : pmpAddrLocked st.pmpcfg0 3 = true <;> simp only [hL, Bool.false_eq_true, ↓reduceIte, toSecureState]
  simp only [c9, Bool.false_eq_true, ↓reduceIte]
  by_cases c10 : csr == CSR_SATP; · simp [c10, toSecureState]
  simp only [c10, Bool.false_eq_true, ↓reduceIte]
  by_cases c11 : csr == CSR_SSTATUS <;> simp [c11, toSecureState]

private theorem bumpDataWalk_bare (st : Stage3State) (hBare : satpMode st.satp = SATP_MODE_BARE) :
    bumpDataWalk st = st := by
  unfold bumpDataWalk; rw [hBare]; simp [SATP_MODE_BARE, SATP_MODE_SV39]

private theorem accessFaultAddr_outside (allow : BitVec 64 → Bool) (va pa : BitVec 64) (width : Nat)
    (h : inDramRange pa width = false) : accessFaultAddr allow va pa width = va := by
  simp only [accessFaultAddr, h, Bool.not_false, Bool.or_true, ↓reduceIte]

/-- In Bare mode with the entries 4..7 off, both models write the same `mtval` after an access fault. -/
private theorem accessFaultAddr3_bare (st : Stage3State) (va : BitVec 64) (w : Nat) (acc : MemAccess)
    (hBare : satpMode st.satp = SATP_MODE_BARE)
    (hPmpEq : ∀ p w m, pmpAllow8Range st st.privMode p w m = pmpAllowRange (toSecureState st) p w m) :
    accessFaultAddr3 st va w acc =
      accessFaultAddr (pmpAllow (toSecureState st) · (accessToPmpMask acc)) va va w := by
  have hByte : ∀ p m, pmpAllow8 st st.privMode p m = pmpAllow (toSecureState st) p m := fun p m => hPmpEq p 1 m
  by_cases hAl : va &&& BitVec.ofNat 64 (w - 1) = 0#64
  · rw [accessFaultAddr3_aligned _ _ _ _ hAl, accessFaultAddr_aligned _ _ _ _ hAl]
  · have hTr := translateStage3_bare_eq st va 1 acc hBare
    change _ = if pmpAllow8 st st.privMode va (accessToPmpMask acc) then _ else _ at hTr
    cases hA : pmpAllow8 st st.privMode va (accessToPmpMask acc) <;>
      rw [hA] at hTr <;> simp only [Bool.false_eq_true, ↓reduceIte] at hTr
    · rw [accessFaultAddr3_first _ _ _ _ (fun pa h => by rw [hTr] at h; cases h),
        accessFaultAddr_first _ _ _ _ ((hByte _ _).symm.trans hA)]
    · simp only [accessFaultAddr3, beq_eq_false_iff_ne.mpr hAl, Bool.false_eq_true, ↓reduceIte, hTr, hByte]

private theorem stage3LoadSpec_compat_1 (st : Stage3State) (nextPc : BitVec 64)
    (rd : BitVec 5) (va : BitVec 64) (signed : Bool)
    (hBare : satpMode st.satp = SATP_MODE_BARE)
    (hPmpEq : pmpAllow8Range st.dataView st.dataView.privMode va 1 PMP_R = pmpAllowRange (toSecureState st).dataView va 1 PMP_R) :
    toSecureState (stage3LoadSpec st nextPc rd va 1 signed) =
      match loadByteSecure (toSecureState st) va with
      | some b =>
        let v := if signed then b.signExtend 64 else b.zeroExtend 64
        { writeRegSecure (toSecureState st) rd v with pc := nextPc }
      | none => trapSecure (noRetire (toSecureState st)) CAUSE_LOAD_FAULT va := by
  unfold stage3LoadSpec loadByteSecure
  rw [bumpDataWalk_bare st hBare]; dsimp only
  rw [translateStage3_bare_eq st.dataView va 1 .read hBare]
  simp only [accessToPmpMask, hPmpEq]
  by_cases hA : pmpAllowRange (toSecureState st).dataView va 1 PMP_R = true
  · simp only [hA, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    by_cases hU0 : (UART0_BASE <= va && va < UART0_BASE + 8#64) = true
    · simp only [hU0, ↓reduceIte]; exact toSecureState_writeReg3_pc st rd _ nextPc
    · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
      by_cases hDr : inDram va = true
      · simp only [hDr, ↓reduceIte]; exact toSecureState_writeReg3_pc st rd _ nextPc
      · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact toSecureState_trap3 st _ _
  · have hAf : pmpAllowRange (toSecureState st).dataView va 1 PMP_R = false := Bool.eq_false_iff.mpr hA
    simp only [hAf, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      accessFaultAddr3_aligned st.dataView va 1 .read BitVec.and_zero]
    exact toSecureState_trap3 st _ _

private theorem stage3LoadSpec_compat_dram (st : Stage3State) (nextPc : BitVec 64)
    (rd : BitVec 5) (va : BitVec 64) (w : Nat) (signed : Bool)
    (hW : w = 2 ∨ w = 4 ∨ w = 8)
    (hBare : satpMode st.satp = SATP_MODE_BARE)
    (hPmpEq : ∀ p w m, pmpAllow8Range st.dataView st.dataView.privMode p w m = pmpAllowRange (toSecureState st).dataView p w m) :
    toSecureState (stage3LoadSpec st nextPc rd va w signed) =
      if pmpAllowRange (toSecureState st).dataView va w PMP_R && inDramRange va w then
        let v :=
          match w with
          | 2 => let u := readU16 (toSecureState st).mem va; if signed then u.signExtend 64 else u.zeroExtend 64
          | 4 => let u := readU32 (toSecureState st).mem va; if signed then u.signExtend 64 else u.zeroExtend 64
          | _ => readU64 (toSecureState st).mem va
        { writeRegSecure (toSecureState st) rd v with pc := nextPc }
      else trapSecure (noRetire (toSecureState st)) CAUSE_LOAD_FAULT
        (accessFaultAddr (pmpAllow (toSecureState st).dataView · PMP_R) va va w) := by
  unfold stage3LoadSpec
  rw [bumpDataWalk_bare st hBare]; dsimp only
  rw [translateStage3_bare_eq st.dataView va w .read hBare]
  simp only [accessToPmpMask, hPmpEq]
  by_cases hA : pmpAllowRange (toSecureState st).dataView va w PMP_R = true
  · simp only [hA, ↓reduceIte, Bool.true_and]
    rcases hW with rfl | rfl | rfl
    · cases hDr : inDramRange va 2
      · simp only [Bool.false_eq_true, ↓reduceIte, accessFaultAddr_outside _ _ _ _ hDr]; exact toSecureState_trap3 st _ _
      · simp only [↓reduceIte]; exact toSecureState_writeReg3_pc st rd _ nextPc
    · cases hDr : inDramRange va 4
      · simp only [Bool.false_eq_true, ↓reduceIte, accessFaultAddr_outside _ _ _ _ hDr]; exact toSecureState_trap3 st _ _
      · simp only [↓reduceIte]; exact toSecureState_writeReg3_pc st rd _ nextPc
    · cases hDr : inDramRange va 8
      · simp only [Bool.false_eq_true, ↓reduceIte, accessFaultAddr_outside _ _ _ _ hDr]; exact toSecureState_trap3 st _ _
      · simp only [↓reduceIte]; exact toSecureState_writeReg3_pc st rd _ nextPc
  · have hAf : pmpAllowRange (toSecureState st).dataView va w PMP_R = false := Bool.eq_false_iff.mpr hA
    simp only [hAf, Bool.false_eq_true, ↓reduceIte, Bool.false_and, accessFaultAddr3_bare st.dataView va w .read hBare hPmpEq]
    exact toSecureState_trap3 st _ _

private theorem stage3StoreSpec_compat_1 (st : Stage3State) (nextPc : BitVec 64)
    (va val : BitVec 64)
    (hBare : satpMode st.satp = SATP_MODE_BARE)
    (hPmpEq : pmpAllow8Range st.dataView st.dataView.privMode va 1 PMP_W = pmpAllowRange (toSecureState st).dataView va 1 PMP_W) :
    toSecureState (stage3StoreSpec st nextPc va val 1) =
      match storeByteSecure (toSecureState st) va (val.extractLsb' 0 8) with
      | some st2 => { st2 with pc := nextPc }
      | none => trapSecure (noRetire (toSecureState st)) CAUSE_STORE_FAULT va := by
  unfold stage3StoreSpec storeByteSecure
  rw [bumpDataWalk_bare st hBare]; dsimp only
  rw [translateStage3_bare_eq st.dataView va 1 .write hBare]
  simp only [accessToPmpMask, hPmpEq]
  by_cases hA : pmpAllowRange (toSecureState st).dataView va 1 PMP_W = true
  · simp only [hA, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    by_cases hU0 : (va == UART0_BASE) = true
    · simp [hU0, toSecureState]
    · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
      by_cases hUr : (UART0_BASE < va && va < UART0_BASE + 8#64) = true
      · simp [hUr, toSecureState]
      · simp only [hUr, Bool.false_eq_true, ↓reduceIte]
        by_cases hDr : inDram va = true
        · simp [hDr, toSecureState]
        · simp only [hDr, Bool.false_eq_true, ↓reduceIte]; exact toSecureState_trap3 st _ _
  · have hAf : pmpAllowRange (toSecureState st).dataView va 1 PMP_W = false := Bool.eq_false_iff.mpr hA
    simp only [hAf, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      accessFaultAddr3_aligned st.dataView va 1 .write BitVec.and_zero]
    exact toSecureState_trap3 st _ _

private theorem stage3StoreSpec_compat_dram (st : Stage3State) (nextPc : BitVec 64)
    (va val : BitVec 64) (w : Nat)
    (hW : w = 2 ∨ w = 4 ∨ w = 8)
    (hBare : satpMode st.satp = SATP_MODE_BARE)
    (hPmpEq : ∀ p w m, pmpAllow8Range st.dataView st.dataView.privMode p w m = pmpAllowRange (toSecureState st).dataView p w m) :
    toSecureState (stage3StoreSpec st nextPc va val w) =
      if pmpAllowRange (toSecureState st).dataView va w PMP_W && inDramRange va w then
        let m' :=
          match w with
          | 2 => writeU16 (toSecureState st).mem va (val.extractLsb' 0 16)
          | 4 => writeU32 (toSecureState st).mem va (val.extractLsb' 0 32)
          | _ => writeU64 (toSecureState st).mem va val
        { toSecureState st with mem := m', pc := nextPc }
      else trapSecure (noRetire (toSecureState st)) CAUSE_STORE_FAULT
        (accessFaultAddr (pmpAllow (toSecureState st).dataView · PMP_W) va va w) := by
  unfold stage3StoreSpec
  rw [bumpDataWalk_bare st hBare]; dsimp only
  rw [translateStage3_bare_eq st.dataView va w .write hBare]
  simp only [accessToPmpMask, hPmpEq]
  by_cases hA : pmpAllowRange (toSecureState st).dataView va w PMP_W = true
  · simp only [hA, ↓reduceIte, Bool.true_and]
    rcases hW with rfl | rfl | rfl
    · cases hDr : inDramRange va 2
      · simp only [Bool.false_eq_true, ↓reduceIte, accessFaultAddr_outside _ _ _ _ hDr]; exact toSecureState_trap3 st _ _
      · simp [toSecureState]
    · cases hDr : inDramRange va 4
      · simp only [Bool.false_eq_true, ↓reduceIte, accessFaultAddr_outside _ _ _ _ hDr]; exact toSecureState_trap3 st _ _
      · simp [toSecureState]
    · cases hDr : inDramRange va 8
      · simp only [Bool.false_eq_true, ↓reduceIte, accessFaultAddr_outside _ _ _ _ hDr]; exact toSecureState_trap3 st _ _
      · simp [toSecureState]
  · have hAf : pmpAllowRange (toSecureState st).dataView va w PMP_W = false := Bool.eq_false_iff.mpr hA
    simp only [hAf, Bool.false_eq_true, ↓reduceIte, Bool.false_and, accessFaultAddr3_bare st.dataView va w .write hBare hPmpEq]
    exact toSecureState_trap3 st _ _

/-- **Backward-Compatible Stage-1/2 Refinement (`rtl_inst_refines_stepSecure`)**:
    When running in Bare mode with PMP entries 4..7 OFF on any standard RV64I+Zicsr instruction,
    `v0.2` `rtlRun 4` projects via `toSecureState` identically to `PhysProofISA.Rv64.stepSecure`. -/
theorem rtl_inst_refines_stepSecure (s : SocState)
    (hPhase : s.phase = .fetch) (hCompat : isStage12CompatStep s) :
    toSecureState (rtlRun 4 s).arch = stepSecure (toSecureState s.arch) ∧
    (rtlRun 4 s).phase = .fetch := by
  rcases hCompat with ⟨hStd, hBare, h4, h5, h6, h7, hFetchOk, hBaseDec, hNoHiCsr⟩
  have hRef := rtl_inst_refines_stepStage3 s hPhase hStd
  refine ⟨?_, hRef.2⟩
  rw [hRef.1]
  by_cases hH : s.arch.stopped = true
  · have hSecH : (toSecureState s.arch).stopped = true := hH
    unfold stepStage3 stepSecure; rw [ite_eq_left hH, ite_eq_left hSecH]
  · have hHf : s.arch.stopped = false := Bool.eq_false_iff.mpr hH
    have hAllowFetch : pmpAllowRange (toSecureState s.arch) s.arch.pc 4 PMP_X = true :=
      (Bool.and_eq_true _ _ |>.mp hFetchOk).1
    have hDramFetch : inDramRange s.arch.pc 4 = true :=
      (Bool.and_eq_true _ _ |>.mp hFetchOk).2
    have hAllow8Fetch : pmpAllow8Range s.arch s.arch.privMode s.arch.pc 4 PMP_X = true := by
      rw [pmpAllow8Range_eq_compat s.arch s.arch.pc 4 PMP_X h4 h5 h6 h7]; exact hAllowFetch
    unfold stepStage3 stepSecure
    have hSecH : (toSecureState s.arch).stopped = false := hHf
    have hSecFetch : (pmpAllowRange (toSecureState s.arch) (toSecureState s.arch).pc 4 PMP_X &&
                      inDramRange (toSecureState s.arch).pc 4) = true := hFetchOk
    have hSecWord : readU32 (toSecureState s.arch).mem (toSecureState s.arch).pc = readU32 s.arch.mem s.arch.pc := rfl
    simp only [hHf, hSecH, Bool.false_eq_true, ↓reduceIte, hSecFetch, Bool.not_true]
    rw [bumpWalk_bare { s.arch with mcycle := s.arch.mcycle + 1 } hBare]
    have hTrF : translateStage3 { s.arch with mcycle := s.arch.mcycle + 1 } s.arch.pc 4 .exec = .ok s.arch.pc := by
      rw [translateStage3_bare_eq { s.arch with mcycle := s.arch.mcycle + 1 } s.arch.pc 4 .exec hBare]
      change (if pmpAllow8Range s.arch s.arch.privMode s.arch.pc 4 PMP_X = true then _ else _) = _
      simp [hAllow8Fetch]
    rw [hTrF]
    simp only [hDramFetch, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hBaseDec, hSecWord]
    let st1 : Stage3State := { s.arch with mcycle := s.arch.mcycle + 1 }
    have hSt1Bare : satpMode st1.satp = SATP_MODE_BARE := hBare
    have hPmpEq : ∀ (p : BitVec 64) (w : Nat) (m : BitVec 8),
        pmpAllow8Range st1.dataView st1.dataView.privMode p w m = pmpAllowRange (toSecureState st1).dataView p w m :=
      fun p w m => pmpAllow8Range_eq_compat st1.dataView p w m h4 h5 h6 h7
    generalize hDec : decode (readU32 s.arch.mem s.arch.pc) = op
    rw [hDec] at hNoHiCsr
    cases op with
    | jal rd _ | jalr rd _ _ =>
      exact toSecureState_ite _ (toSecureState_trap3 st1 _ _) (toSecureState_writeReg3_pc st1 rd _ _)
    | lui rd _ | auipc rd _
    | addi rd _ _ | slti rd _ _ | sltiu rd _ _ | xori rd _ _ | ori rd _ _ | andi rd _ _
    | slli rd _ _ | srli rd _ _ | srai rd _ _
    | add rd _ _ | sub rd _ _ | sll rd _ _ | slt rd _ _ | sltu rd _ _
    | xor rd _ _ | srl rd _ _ | sra rd _ _ | or rd _ _ | and rd _ _ =>
      exact toSecureState_writeReg3_pc st1 rd _ _
    | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
      exact toSecureState_ite _ (toSecureState_trap3 st1 _ _) rfl
    | lb rd rs1 imm12 =>
      exact stage3LoadSpec_compat_1 st1 _ rd _ true hSt1Bare (hPmpEq _ 1 PMP_R)
    | lbu rd rs1 imm12 =>
      exact stage3LoadSpec_compat_1 st1 _ rd _ false hSt1Bare (hPmpEq _ 1 PMP_R)
    | lh rd rs1 imm12 =>
      exact stage3LoadSpec_compat_dram st1 _ rd _ 2 true (Or.inl rfl) hSt1Bare hPmpEq
    | lhu rd rs1 imm12 =>
      exact stage3LoadSpec_compat_dram st1 _ rd _ 2 false (Or.inl rfl) hSt1Bare hPmpEq
    | lw rd rs1 imm12 =>
      exact stage3LoadSpec_compat_dram st1 _ rd _ 4 true (Or.inr (Or.inl rfl)) hSt1Bare hPmpEq
    | lwu rd rs1 imm12 =>
      exact stage3LoadSpec_compat_dram st1 _ rd _ 4 false (Or.inr (Or.inl rfl)) hSt1Bare hPmpEq
    | ld rd rs1 imm12 =>
      exact stage3LoadSpec_compat_dram st1 _ rd _ 8 false (Or.inr (Or.inr rfl)) hSt1Bare hPmpEq
    | sb rs1 rs2 imm12 =>
      exact stage3StoreSpec_compat_1 st1 _ _ _ hSt1Bare (hPmpEq _ 1 PMP_W)
    | sh rs1 rs2 imm12 =>
      exact stage3StoreSpec_compat_dram st1 _ _ _ 2 (Or.inl rfl) hSt1Bare hPmpEq
    | sw rs1 rs2 imm12 =>
      exact stage3StoreSpec_compat_dram st1 _ _ _ 4 (Or.inr (Or.inl rfl)) hSt1Bare hPmpEq
    | sd rs1 rs2 imm12 =>
      exact stage3StoreSpec_compat_dram st1 _ _ _ 8 (Or.inr (Or.inr rfl)) hSt1Bare hPmpEq
    | csrrw rd rs1 csr =>
      dsimp only; rcases hNoHiCsr with ⟨hc4, hc5, hc6, hc7⟩
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      have hSecS : (toSecureState s.arch).mstatus = s.arch.mstatus := rfl
      by_cases hTr : (st1.privMode < csrPriv st1.mstatus csr || csrReadOnly csr || !csrExists csr) = true <;> dsimp only [st1] at hTr
      · simp only [hSecP, hSecS, hTr, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp only [hSecP, hSecS, hTr, Bool.false_eq_true, ↓reduceIte]
        rw [readCsr3_eq_compat st1 csr hc4 hc5 hc6 hc7]
        have hW := writeCsr3_eq_compat (writeReg3 st1 rd (readCsrSecure (toSecureState st1) csr)) csr (readReg3 st1 rs1) hc4 hc5 hc6 hc7
        rw [toSecureState_writeReg3] at hW
        rw [toSecureState_setPc, hW]; rfl
    | csrrwi rd zimm csr =>
      dsimp only; rcases hNoHiCsr with ⟨hc4, hc5, hc6, hc7⟩
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      have hSecS : (toSecureState s.arch).mstatus = s.arch.mstatus := rfl
      by_cases hTr : (st1.privMode < csrPriv st1.mstatus csr || csrReadOnly csr || !csrExists csr) = true <;> dsimp only [st1] at hTr
      · simp only [hSecP, hSecS, hTr, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp only [hSecP, hSecS, hTr, Bool.false_eq_true, ↓reduceIte]
        rw [readCsr3_eq_compat st1 csr hc4 hc5 hc6 hc7]
        have hW := writeCsr3_eq_compat (writeReg3 st1 rd (readCsrSecure (toSecureState st1) csr)) csr (zimm.zeroExtend 64) hc4 hc5 hc6 hc7
        rw [toSecureState_writeReg3] at hW
        rw [toSecureState_setPc, hW]; rfl
    | csrrs rd rs1 csr =>
      dsimp only; rcases hNoHiCsr with ⟨hc4, hc5, hc6, hc7⟩
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      have hSecS : (toSecureState s.arch).mstatus = s.arch.mstatus := rfl
      by_cases hTr : (st1.privMode < csrPriv st1.mstatus csr || (rs1 != 0#5 && csrReadOnly csr) || !csrExists csr) = true <;> dsimp only [st1] at hTr
      · simp only [hSecP, hSecS, hTr, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp only [hSecP, hSecS, hTr, Bool.false_eq_true, ↓reduceIte]
        rw [readCsr3_eq_compat st1 csr hc4 hc5 hc6 hc7]
        by_cases hZ : (rs1 != 0#5) = true
        · simp only [hZ, ↓reduceIte]
          have hW := writeCsr3_eq_compat (writeReg3 st1 rd (readCsrSecure (toSecureState st1) csr)) csr (readCsrSecure (toSecureState st1) csr ||| readReg3 st1 rs1) hc4 hc5 hc6 hc7
          rw [toSecureState_writeReg3] at hW
          rw [toSecureState_setPc, hW]; rfl
        · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
          exact toSecureState_writeReg3_pc st1 rd _ _
    | csrrc rd rs1 csr =>
      dsimp only; rcases hNoHiCsr with ⟨hc4, hc5, hc6, hc7⟩
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      have hSecS : (toSecureState s.arch).mstatus = s.arch.mstatus := rfl
      by_cases hTr : (st1.privMode < csrPriv st1.mstatus csr || (rs1 != 0#5 && csrReadOnly csr) || !csrExists csr) = true <;> dsimp only [st1] at hTr
      · simp only [hSecP, hSecS, hTr, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp only [hSecP, hSecS, hTr, Bool.false_eq_true, ↓reduceIte]
        rw [readCsr3_eq_compat st1 csr hc4 hc5 hc6 hc7]
        by_cases hZ : (rs1 != 0#5) = true
        · simp only [hZ, ↓reduceIte]
          have hW := writeCsr3_eq_compat (writeReg3 st1 rd (readCsrSecure (toSecureState st1) csr)) csr (readCsrSecure (toSecureState st1) csr &&& ~~~readReg3 st1 rs1) hc4 hc5 hc6 hc7
          rw [toSecureState_writeReg3] at hW
          rw [toSecureState_setPc, hW]; rfl
        · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
          exact toSecureState_writeReg3_pc st1 rd _ _
    | csrrsi rd zimm csr =>
      dsimp only; rcases hNoHiCsr with ⟨hc4, hc5, hc6, hc7⟩
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      have hSecS : (toSecureState s.arch).mstatus = s.arch.mstatus := rfl
      by_cases hTr : (st1.privMode < csrPriv st1.mstatus csr || (zimm != 0#5 && csrReadOnly csr) || !csrExists csr) = true <;> dsimp only [st1] at hTr
      · simp only [hSecP, hSecS, hTr, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp only [hSecP, hSecS, hTr, Bool.false_eq_true, ↓reduceIte]
        rw [readCsr3_eq_compat st1 csr hc4 hc5 hc6 hc7]
        by_cases hZ : (zimm != 0#5) = true
        · simp only [hZ, ↓reduceIte]
          have hW := writeCsr3_eq_compat (writeReg3 st1 rd (readCsrSecure (toSecureState st1) csr)) csr (readCsrSecure (toSecureState st1) csr ||| zimm.zeroExtend 64) hc4 hc5 hc6 hc7
          rw [toSecureState_writeReg3] at hW
          rw [toSecureState_setPc, hW]; rfl
        · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
          exact toSecureState_writeReg3_pc st1 rd _ _
    | csrrci rd zimm csr =>
      dsimp only; rcases hNoHiCsr with ⟨hc4, hc5, hc6, hc7⟩
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      have hSecS : (toSecureState s.arch).mstatus = s.arch.mstatus := rfl
      by_cases hTr : (st1.privMode < csrPriv st1.mstatus csr || (zimm != 0#5 && csrReadOnly csr) || !csrExists csr) = true <;> dsimp only [st1] at hTr
      · simp only [hSecP, hSecS, hTr, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp only [hSecP, hSecS, hTr, Bool.false_eq_true, ↓reduceIte]
        rw [readCsr3_eq_compat st1 csr hc4 hc5 hc6 hc7]
        by_cases hZ : (zimm != 0#5) = true
        · simp only [hZ, ↓reduceIte]
          have hW := writeCsr3_eq_compat (writeReg3 st1 rd (readCsrSecure (toSecureState st1) csr)) csr (readCsrSecure (toSecureState st1) csr &&& ~~~(zimm.zeroExtend 64)) hc4 hc5 hc6 hc7
          rw [toSecureState_writeReg3] at hW
          rw [toSecureState_setPc, hW]; rfl
        · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
          exact toSecureState_writeReg3_pc st1 rd _ _
    | ecall => exact toSecureState_trap3 st1 _ _
    | ebreak => exact toSecureState_trap3 st1 _ _
    | wfi =>
      dsimp only
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      have hSecS : (toSecureState s.arch).mstatus = s.arch.mstatus := rfl
      by_cases hU : wfiIllegal st1.privMode st1.mstatus = true <;> dsimp only [st1] at hU
      · simp only [hSecP, hSecS, hU, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp only [hSecP, hSecS, hU, Bool.false_eq_true, ↓reduceIte]; rfl
    | mret =>
      dsimp only
      have hSecP : (toSecureState s.arch).privMode = s.arch.privMode := rfl
      have hSecS : (toSecureState s.arch).mstatus = s.arch.mstatus := rfl
      by_cases hN : (st1.privMode != PRIV_M) = true <;> dsimp only [st1] at hN
      · simp only [hSecP, hN, ↓reduceIte]; exact toSecureState_trap3 st1 _ _
      · simp [hN, toSecureState]
    | illegal _ => exact toSecureState_trap3 st1 _ _

/-! ### Section 3: Cycle-Accurate Sv39 Page Fault vs Physical Vault PMP Access Fault Separation -/

private theorem rtlStep_non_wb_arch (st : SocState) (h : st.phase ≠ .wb) :
    (rtlStep st).arch = st.arch := by
  unfold rtlStep
  by_cases hH : st.arch.stopped = true
  · simp [hH]
  · simp only [hH, Bool.false_eq_true, ↓reduceIte]
    cases hp : st.phase
    · cases translateStage3 st.arch st.arch.pc 4 .exec with
      | pageFault => rfl
      | accessFault => rfl
      | misaligned => rfl
      | ok pcPa => by_cases hD : (!inDramRange pcPa 4) = true <;> simp [hD]
    · rfl
    · rfl
    · exact absurd hp h

private theorem rtlStep_phase_fetch (st : SocState) (hH : st.arch.stopped = false)
    (hp : st.phase = .fetch) : (rtlStep st).phase = .decode := by
  unfold rtlStep; simp only [hH, Bool.false_eq_true, ↓reduceIte, hp]
  cases translateStage3 st.arch st.arch.pc 4 .exec with
  | pageFault => rfl
  | accessFault => rfl
  | misaligned => rfl
  | ok pcPa => by_cases hD : (!inDramRange pcPa 4) = true <;> simp [hD]

private theorem rtlStep_phase_decode (st : SocState) (hH : st.arch.stopped = false)
    (hp : st.phase = .decode) : (rtlStep st).phase = .exec := by
  unfold rtlStep; simp [hH, hp]

private theorem rtlStep_phase_exec (st : SocState) (hH : st.arch.stopped = false)
    (hp : st.phase = .exec) : (rtlStep st).phase = .wb := by
  unfold rtlStep; simp [hH, hp]

/-- Helper: on ANY 4-cycle instruction retirement starting in `.fetch` with `privMode ≠ PRIV_M`,
    every single one of the 4 clock cycles keeps `vaultCe = false`, `vaultWe = false`,
    `vaultRdataBus = 0#64`, and `vaultZeroize = false`. -/
theorem rtl_4cycles_vault_quiet_non_mmode (s : SocState)
    (hPhase : s.phase = .fetch) (hNonM : s.arch.privMode ≠ PRIV_M) :
    ∀ k : Fin 4,
      let sig := (rtlRun (k.val + 1) s).lastSignals
      sig.vaultCe = false ∧ sig.vaultWe = false ∧ sig.vaultRdataBus = 0#64 ∧ sig.vaultZeroize = false := by
  have hRunArch : ∀ (st : SocState), st.phase = .fetch →
      (rtlStep st).arch = st.arch ∧
      (rtlStep (rtlStep st)).arch = st.arch ∧
      (rtlStep (rtlStep (rtlStep st))).arch = st.arch := by
    intro st hp
    have h1 : (rtlStep st).arch = st.arch := rtlStep_non_wb_arch st (by rw [hp]; intro h; cases h)
    by_cases hH : st.arch.stopped = true
    · exact ⟨h1, (rtlRun_halted_noop 2 st hH).1, (rtlRun_halted_noop 3 st hH).1⟩
    · have hHf : st.arch.stopped = false := Bool.eq_false_iff.mpr hH
      have hp1 : (rtlStep st).phase = .decode := rtlStep_phase_fetch st hHf hp
      have h2 : (rtlStep (rtlStep st)).arch = st.arch :=
        (rtlStep_non_wb_arch (rtlStep st) (by rw [hp1]; intro h; cases h)).trans h1
      have hH1 : (rtlStep st).arch.stopped = false := by rw [h1]; exact hHf
      have hp2 : (rtlStep (rtlStep st)).phase = .exec := rtlStep_phase_decode (rtlStep st) hH1 hp1
      have h3 : (rtlStep (rtlStep (rtlStep st))).arch = st.arch :=
        (rtlStep_non_wb_arch (rtlStep (rtlStep st)) (by rw [hp2]; intro h; cases h)).trans h2
      exact ⟨h1, h2, h3⟩
  rcases hRunArch s hPhase with ⟨hA1, hA2, hA3⟩
  intro k
  match k with
  | ⟨0, _⟩ => exact rtl_vault_ce_low_in_non_mmode s hNonM
  | ⟨1, _⟩ => exact rtl_vault_ce_low_in_non_mmode (rtlStep s) (by rw [hA1]; exact hNonM)
  | ⟨2, _⟩ => exact rtl_vault_ce_low_in_non_mmode (rtlStep (rtlStep s)) (by rw [hA2]; exact hNonM)
  | ⟨3, _⟩ => exact rtl_vault_ce_low_in_non_mmode (rtlStep (rtlStep (rtlStep s))) (by rw [hA3]; exact hNonM)

private theorem trap3_mcause_mtval (st : Stage3State) (c tv : BitVec 64) :
    (trap3 st c tv).mcause = c ∧ (trap3 st c tv).mtval = tv := by
  unfold trap3; split <;> exact ⟨rfl, rfl⟩

/-- Hardware-level 3-level Sv39 page-table fixture inside the locked 32 KB PT arena (`pmp6`):
    for ANY `l2Ppn, l1Ppn, l0Ppn : BitVec 44` whose 4 KB pages live in `inStage3Pt`
    (`0x8000_8000..0x8000_FFFF`), with `satp.MODE = Sv39`, `satp.PPN = l2Ppn`:
    - `L2[0]` points to `l1Ppn` (non-leaf `PTE_V`),
    - `L1[0]` points to `l0Ppn` (non-leaf `PTE_V`),
    - `L0[1]` (`VA 0x1000..0x1FFF`) carries an adversarial leaf PTE (`V|R|W|U|A|D`) mapping to
      Secret Vault `PA 0x8000_1000`,
    - `L0[3]` (`VA 0x3000..0x3FFF`) is unmapped (`0`). -/
def hwSv39AdvVaultPte : BitVec 64 :=
  mkSv39Pte 0x80001#44 (PTE_V ||| PTE_R ||| PTE_W ||| PTE_U ||| PTE_A ||| PTE_D)

def hwSv39VaultTestPt (st : Stage3State) (l2Ppn l1Ppn l0Ppn : BitVec 44) : Prop :=
  satpMode st.satp = SATP_MODE_SV39 ∧
  satpPpn st.satp = l2Ppn ∧
  inStage3Pt (l2Ppn.zeroExtend 64 <<< 12) = true ∧
  inStage3Pt (l1Ppn.zeroExtend 64 <<< 12) = true ∧
  inStage3Pt (l0Ppn.zeroExtend 64 <<< 12) = true ∧
  readU64 st.mem (l2Ppn.zeroExtend 64 <<< 12) = mkSv39Pte l1Ppn PTE_V ∧
  readU64 st.mem (l1Ppn.zeroExtend 64 <<< 12) = mkSv39Pte l0Ppn PTE_V ∧
  readU64 st.mem ((l0Ppn.zeroExtend 64 <<< 12) + 8#64) = hwSv39AdvVaultPte ∧
  readU64 st.mem ((l0Ppn.zeroExtend 64 <<< 12) + 24#64) = 0#64

private theorem ppn_page_base_toNat (ppn : BitVec 44) :
    (ppn.zeroExtend 64 <<< 12).toNat = ppn.toNat * 4096 := by
  have hlt : ppn.toNat < 2 ^ 44 := ppn.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have h1 : ppn.toNat < 2 ^ 64 := by omega
  have h2 : ppn.toNat * 4096 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

private theorem pt_page_slot_ptw_ok (st : Stage3State) (hPmp : stage3PmpActive st)
    (ppn : BitVec 44) (hPt : inStage3Pt (ppn.zeroExtend 64 <<< 12) = true)
    (off : BitVec 64) (hOff : off.toNat ≤ 4088) :
    (pmpAllow8Range st PRIV_S ((ppn.zeroExtend 64 <<< 12) + off) 8 PMP_R &&
     inDramRange ((ppn.zeroExtend 64 <<< 12) + off) 8) = true := by
  have hBase := ppn_page_base_toNat ppn
  have hRange : 0x80008000 ≤ (ppn.zeroExtend 64 <<< 12).toNat ∧
      (ppn.zeroExtend 64 <<< 12).toNat ≤ 0x8000FFFF := by
    unfold inStage3Pt at hPt
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at hPt
    omega
  have hBaseHi : (ppn.zeroExtend 64 <<< 12).toNat ≤ 0x8000F000 := by omega
  have hByteInPt : ∀ k : Nat, k < 8 →
      inStage3Pt ((ppn.zeroExtend 64 <<< 12) + off + BitVec.ofNat 64 k) = true := by
    intro k hk
    unfold inStage3Pt
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : (ppn.zeroExtend 64 <<< 12).toNat + off.toNat < 2 ^ 64 := by omega
    have h2 : (ppn.zeroExtend 64 <<< 12).toNat + off.toNat + k < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h2]
    omega
  have hPmpByte : ∀ k : Nat, k < 8 →
      pmpAllow8 st PRIV_S ((ppn.zeroExtend 64 <<< 12) + off + BitVec.ofNat 64 k) PMP_R = true :=
    fun k hk => stage3_pt_arena_read_ok st PRIV_S hPmp _ (hByteInPt k hk)
  have hPmp0 : pmpAllow8 st PRIV_S ((ppn.zeroExtend 64 <<< 12) + off) PMP_R = true := by
    have := hPmpByte 0 (by omega); simpa using this
  have hDramByte : ∀ k : Nat, k < 8 →
      inDram ((ppn.zeroExtend 64 <<< 12) + off + BitVec.ofNat 64 k) = true := by
    intro k hk
    have hp := hByteInPt k hk
    unfold inStage3Pt at hp
    unfold inDram
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def,
               BitVec.toNat_add, BitVec.toNat_ofNat, DRAM_BASE, RESET_PC, DRAM_SIZE] at hp ⊢
    omega
  have hDram0 : inDram ((ppn.zeroExtend 64 <<< 12) + off) = true := by
    have := hDramByte 0 (by omega); simpa using this
  have hDram : inDramRange ((ppn.zeroExtend 64 <<< 12) + off) 8 = true := by
    simp only [inDramRange, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨hDram0, hDramByte 1 (by omega)⟩, hDramByte 2 (by omega)⟩, hDramByte 3 (by omega)⟩,
             hDramByte 4 (by omega)⟩, hDramByte 5 (by omega)⟩, hDramByte 6 (by omega)⟩, hDramByte 7 (by omega)⟩
  simp only [pmpAllow8Range, Bool.and_eq_true, hDram, and_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hPmp0, hPmpByte 1 (by omega)⟩, hPmpByte 2 (by omega)⟩, hPmpByte 3 (by omega)⟩,
           hPmpByte 4 (by omega)⟩, hPmpByte 5 (by omega)⟩, hPmpByte 6 (by omega)⟩, hPmpByte 7 (by omega)⟩,
    by rw [pmpSplitsDword8_of_napotOnly st (stage3Pmp_napotOnly st hPmp)]; rfl⟩

private theorem nonleaf_pte_props (ppn : BitVec 44) :
    pteValid (mkSv39Pte ppn PTE_V) = true ∧
    pteReserved (mkSv39Pte ppn PTE_V) = false ∧
    pteIsLeaf (mkSv39Pte ppn PTE_V) = false ∧
    ptePpn (mkSv39Pte ppn PTE_V) = ppn := by
  have hBit : ∀ i, i < 10 → (mkSv39Pte ppn PTE_V).getLsbD i = PTE_V.getLsbD i := by
    intro i hi
    unfold mkSv39Pte
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have : ¬ (10 ≤ i) := by omega
    simp [this]
  have hV : pteValid (mkSv39Pte ppn PTE_V) = true := by
    unfold pteValid
    rw [bne_iff_ne]
    intro h0
    have h := congrArg (fun x => x.getLsbD 0) h0
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hBit 0 (by omega)] at h
    revert h; decide
  have hMaskZero : ∀ (mask : BitVec 64), (∀ j, j < 64 → j < 10 → (PTE_V.getLsbD j && mask.getLsbD j) = false) →
      (∀ j, j < 64 → 10 ≤ j → mask.getLsbD j = false) →
      ((mkSv39Pte ppn PTE_V &&& mask) != 0#64) = false := by
    intro mask hLo hHi
    suffices hEq : (mkSv39Pte ppn PTE_V &&& mask) = 0#64 by simp [hEq]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hlt : j < 10
    · rw [hBit j hlt]; exact hLo j hj hlt
    · rw [hHi j hj (by omega), Bool.and_false]
  have hLt10 : ∀ j, j < 10 → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by
    intro j hj; omega
  have hR : pteR (mkSv39Pte ppn PTE_V) = false := by
    apply hMaskZero PTE_R
    · intro j _ hlt; rcases hLt10 j hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro j hj hge
      rw [BitVec.getLsbD_eq_getElem hj, BitVec.getElem_eq_testBit_toNat]
      have hpow : 1024 ≤ 2 ^ j := Nat.le_trans (by decide : 1024 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by omega) hge)
      exact Nat.testBit_lt_two_pow (by change 2 < 2 ^ j; omega)
  have hW : pteW (mkSv39Pte ppn PTE_V) = false := by
    apply hMaskZero PTE_W
    · intro j _ hlt; rcases hLt10 j hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro j hj hge
      rw [BitVec.getLsbD_eq_getElem hj, BitVec.getElem_eq_testBit_toNat]
      have hpow : 1024 ≤ 2 ^ j := Nat.le_trans (by decide : 1024 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by omega) hge)
      exact Nat.testBit_lt_two_pow (by change 4 < 2 ^ j; omega)
  have hX : pteX (mkSv39Pte ppn PTE_V) = false := by
    apply hMaskZero PTE_X
    · intro j _ hlt; rcases hLt10 j hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro j hj hge
      rw [BitVec.getLsbD_eq_getElem hj, BitVec.getElem_eq_testBit_toNat]
      have hpow : 1024 ≤ 2 ^ j := Nat.le_trans (by decide : 1024 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by omega) hge)
      exact Nat.testBit_lt_two_pow (by change 8 < 2 ^ j; omega)
  have hPpn : ptePpn (mkSv39Pte ppn PTE_V) = ppn := by
    unfold ptePpn mkSv39Pte
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
               BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    have hlt64 : 10 + i < 64 := by omega
    have hge10 : 10 ≤ 10 + i := by omega
    have hnotlt : ¬ (10 + i < 10) := by omega
    have hsub : 10 + i - 10 = i := by omega
    have hi64 : i < 64 := by omega
    have hpv0 : PTE_V.getLsbD (10 + i) = false := by
      rw [BitVec.getLsbD_eq_getElem hlt64, BitVec.getElem_eq_testBit_toNat]
      have hpow : 1024 ≤ 2 ^ (10 + i) := Nat.le_trans (by decide : 1024 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by omega) hge10)
      exact Nat.testBit_lt_two_pow (by change 1 < 2 ^ (10 + i); omega)
    rw [hpv0]
    simp [hlt64, hnotlt, hsub, hi64, hi]
  have hAdu : ((mkSv39Pte ppn PTE_V &&& 0xD0#64) != 0#64) = false := by
    apply hMaskZero 0xD0#64
    · intro j _ hlt; rcases hLt10 j hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro j hj hge
      rw [BitVec.getLsbD_eq_getElem hj, BitVec.getElem_eq_testBit_toNat]
      have hpow : 1024 ≤ 2 ^ j := Nat.le_trans (by decide : 1024 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by omega) hge)
      exact Nat.testBit_lt_two_pow (by change 208 < 2 ^ j; omega)
  have hHigh : (mkSv39Pte ppn PTE_V >>> 54) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have hPpnLt := ppn.isLt
    have hLt : (mkSv39Pte ppn PTE_V).toNat < 2 ^ 54 := by
      unfold mkSv39Pte
      rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
      exact Nat.or_lt_two_pow (by omega) (by decide)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hLt]
    rfl
  refine ⟨hV, ?_, ?_, hPpn⟩
  · unfold pteReserved pteReservedRW; simp [hR, hW, hAdu, hHigh]
  · unfold pteIsLeaf pteReservedRW; simp [hR, hW, hX]

private theorem hwSv39_unmapped_page_fault (st : Stage3State) (l2Ppn l1Ppn l0Ppn : BitVec 44)
    (va : BitVec 64) (width : Nat) (acc : MemAccess)
    (hPmp : stage3PmpActive st)
    (hPt : hwSv39VaultTestPt st l2Ppn l1Ppn l0Ppn)
    (hU : st.privMode = PRIV_U)
    (hLo : 0x3000#64 ≤ va) (hHi : va ≤ 0x3FFF#64) :
    translateStage3 st va width acc = .pageFault := by
  have hvaNat : 0x3000 ≤ va.toNat ∧ va.toNat ≤ 0x3FFF := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat] at hLo hHi; omega
  have hCan : isCanonicalSv39 va = true := by
    unfold isCanonicalSv39
    have hb38 : va.getLsbD 38 = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow (by omega)
    have htop : va.extractLsb' 39 25 = 0#25 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    simpa [hb38, htop]
  have hvpn2 : va.extractLsb' 30 9 = 0#9 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hvpn1 : va.extractLsb' 21 9 = 0#9 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hvpn0 : va.extractLsb' 12 9 = 3#9 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  rcases hPt with ⟨hMode, hRoot, hL2In, hL1In, hL0In, hL2Read, hL1Read, _, hL0Unmapped⟩
  have hptw2 : (pmpAllow8Range st PRIV_S (l2Ppn.zeroExtend 64 <<< 12) 8 PMP_R &&
      inDramRange (l2Ppn.zeroExtend 64 <<< 12) 8) = true := by
    simpa [BitVec.add_zero] using pt_page_slot_ptw_ok st hPmp l2Ppn hL2In 0#64 (by decide)
  have hptw1 : (pmpAllow8Range st PRIV_S (l1Ppn.zeroExtend 64 <<< 12) 8 PMP_R &&
      inDramRange (l1Ppn.zeroExtend 64 <<< 12) 8) = true := by
    simpa [BitVec.add_zero] using pt_page_slot_ptw_ok st hPmp l1Ppn hL1In 0#64 (by decide)
  have hptw0 := pt_page_slot_ptw_ok st hPmp l0Ppn hL0In 24#64 (by decide)
  have hP2 := nonleaf_pte_props l1Ppn
  have hP1 := nonleaf_pte_props l0Ppn
  have hsatp_m : (PRIV_U == PRIV_M || SATP_MODE_SV39 == SATP_MODE_BARE) = false := by decide
  have hsatp_sv : (SATP_MODE_SV39 != SATP_MODE_SV39) = false := by decide
  have h0inv : (!pteValid 0#64 || pteReserved 0#64 || !pteIsLeaf 0#64) = true := by decide
  unfold translateStage3
  change (match
    (if st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE then
      TransResult.ok va
    else if satpMode st.satp != SATP_MODE_SV39 then
      TransResult.accessFault
    else if !isCanonicalSv39 va then
      TransResult.pageFault
    else
      let l2Base   : BitVec 64 := (satpPpn st.satp).zeroExtend 64 <<< 12
      let vpn2     : BitVec 64 := (va.extractLsb' 30 9).zeroExtend 64
      let pteAddr2 : BitVec 64 := l2Base + (vpn2 <<< 3)
      if !(pmpAllow8Range st PRIV_S pteAddr2 8 PMP_R && inDramRange pteAddr2 8) then
        TransResult.accessFault
      else
        let pte2 := readU64 st.mem pteAddr2
        if !pteValid pte2 || pteReserved pte2 then TransResult.pageFault
        else if pteIsLeaf pte2 then
          if (ptePpn pte2).extractLsb' 0 18 != 0#18 then TransResult.pageFault
          else if !pteAllowsHw st.privMode st.mstatus pte2 acc then TransResult.pageFault
          else
            let ppn64 : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
            TransResult.ok ((ppn64 &&& ~~~0x3FFFFFFF#64) ||| (va &&& 0x3FFFFFFF#64))
        else
          let l1Base   : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
          let vpn1     : BitVec 64 := (va.extractLsb' 21 9).zeroExtend 64
          let pteAddr1 : BitVec 64 := l1Base + (vpn1 <<< 3)
          if !(pmpAllow8Range st PRIV_S pteAddr1 8 PMP_R && inDramRange pteAddr1 8) then
            TransResult.accessFault
          else
            let pte1 := readU64 st.mem pteAddr1
            if !pteValid pte1 || pteReserved pte1 then TransResult.pageFault
            else if pteIsLeaf pte1 then
              if (ptePpn pte1).extractLsb' 0 9 != 0#9 then TransResult.pageFault
              else if !pteAllowsHw st.privMode st.mstatus pte1 acc then TransResult.pageFault
              else
                let ppn64 : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
                TransResult.ok ((ppn64 &&& ~~~0x1FFFFF#64) ||| (va &&& 0x1FFFFF#64))
            else
              let l0Base   : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
              let vpn0     : BitVec 64 := (va.extractLsb' 12 9).zeroExtend 64
              let pteAddr0 : BitVec 64 := l0Base + (vpn0 <<< 3)
              if !(pmpAllow8Range st PRIV_S pteAddr0 8 PMP_R && inDramRange pteAddr0 8) then
                TransResult.accessFault
              else
                let pte0 := readU64 st.mem pteAddr0
                if !pteValid pte0 || pteReserved pte0 || !pteIsLeaf pte0 then TransResult.pageFault
                else if !pteAllowsHw st.privMode st.mstatus pte0 acc then TransResult.pageFault
                else
                  let ppn64 : BitVec 64 := (ptePpn pte0).zeroExtend 64 <<< 12
                  TransResult.ok ((ppn64 &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64)))
    with
    | TransResult.ok pa =>
        if crossesPageSv39 st va width then
          if pmpAllow8 st st.privMode pa (accessToPmpMask acc) then TransResult.misaligned else TransResult.accessFault
        else if pmpAllow8Range st st.privMode pa width (accessToPmpMask acc) then TransResult.ok pa else TransResult.accessFault
    | TransResult.pageFault   => TransResult.pageFault
    | TransResult.accessFault => TransResult.accessFault
    | TransResult.misaligned => TransResult.misaligned) = TransResult.pageFault
  have hz0 : ((0#9).zeroExtend 64 <<< 3) = 0#64 := by decide
  have hz3 : ((3#9).zeroExtend 64 <<< 3) = 24#64 := by decide
  simp only [hU, hMode, hRoot, hCan, hvpn2, hvpn1, hvpn0, hz0, hz3,
             hsatp_m, hsatp_sv, hptw2, hptw1, hptw0,
             BitVec.add_zero, hL2Read, hL1Read, hL0Unmapped,
             hP2.1, hP2.2.1, hP2.2.2.1, hP2.2.2.2,
             hP1.1, hP1.2.1, hP1.2.2.1, hP1.2.2.2,
             h0inv, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]

private theorem hwSv39_adversarial_vault_pte_pmp_fault (st : Stage3State) (l2Ppn l1Ppn l0Ppn : BitVec 44)
    (va : BitVec 64) (width : Nat) (hWidth : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (acc : MemAccess)
    (hPmp : stage3PmpActive st)
    (hPt : hwSv39VaultTestPt st l2Ppn l1Ppn l0Ppn)
    (hU : st.privMode = PRIV_U)
    (hLo : 0x1000#64 ≤ va) (hHi : va ≤ 0x1FFF#64) :
    translateStage3 st va width acc =
      (match acc with | .exec => .pageFault | _ => .accessFault) := by
  have hvaNat : 0x1000 ≤ va.toNat ∧ va.toNat ≤ 0x1FFF := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat] at hLo hHi; omega
  have hCan : isCanonicalSv39 va = true := by
    unfold isCanonicalSv39
    have hb38 : va.getLsbD 38 = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow (by omega)
    have htop : va.extractLsb' 39 25 = 0#25 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    simpa [hb38, htop]
  have hvpn2 : va.extractLsb' 30 9 = 0#9 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hvpn1 : va.extractLsb' 21 9 = 0#9 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hvpn0 : va.extractLsb' 12 9 = 1#9 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  rcases hPt with ⟨hMode, hRoot, hL2In, hL1In, hL0In, hL2Read, hL1Read, hL0Vault, _⟩
  have hptw2 : (pmpAllow8Range st PRIV_S (l2Ppn.zeroExtend 64 <<< 12) 8 PMP_R &&
      inDramRange (l2Ppn.zeroExtend 64 <<< 12) 8) = true := by
    simpa [BitVec.add_zero] using pt_page_slot_ptw_ok st hPmp l2Ppn hL2In 0#64 (by decide)
  have hptw1 : (pmpAllow8Range st PRIV_S (l1Ppn.zeroExtend 64 <<< 12) 8 PMP_R &&
      inDramRange (l1Ppn.zeroExtend 64 <<< 12) 8) = true := by
    simpa [BitVec.add_zero] using pt_page_slot_ptw_ok st hPmp l1Ppn hL1In 0#64 (by decide)
  have hptw0 := pt_page_slot_ptw_ok st hPmp l0Ppn hL0In 8#64 (by decide)
  have hP2 := nonleaf_pte_props l1Ppn
  have hP1 := nonleaf_pte_props l0Ppn
  have hsatp_m : (PRIV_U == PRIV_M || SATP_MODE_SV39 == SATP_MODE_BARE) = false := by decide
  have hsatp_sv : (SATP_MODE_SV39 != SATP_MODE_SV39) = false := by decide
  have h0ok : (!pteValid hwSv39AdvVaultPte || pteReserved hwSv39AdvVaultPte || !pteIsLeaf hwSv39AdvVaultPte) = false := by decide
  have hVaultBase : (((ptePpn hwSv39AdvVaultPte).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) = 0x80001000#64 := by decide
  have hPaInVault : inVault (0x80001000#64 ||| (va &&& 0xFFF#64)) = true := by
    have hOffLt : (va &&& 0xFFF#64).toNat < 4096 := by
      have : (0xFFF#64).toNat = 2 ^ 12 - 1 := by decide
      rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have hDisj : (0x80001000#64 &&& (va &&& 0xFFF#64)) = 0#64 := by
      rw [BitVec.and_comm va 0xFFF#64, ← BitVec.and_assoc]
      have h0 : (0x80001000#64 &&& 0xFFF#64) = 0#64 := by decide
      rw [h0, BitVec.zero_and]
    have hOrEq : (0x80001000#64 ||| (va &&& 0xFFF#64)) = 0x80001000#64 + (va &&& 0xFFF#64) :=
      (BitVec.add_eq_or_of_and_eq_zero _ _ hDisj).symm
    rw [hOrEq]
    unfold inVault
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hSum : 0x80001000 + (va &&& 0xFFF#64).toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hSum]
    omega
  have hz0 : ((0#9).zeroExtend 64 <<< 3) = 0#64 := by decide
  have hz1 : ((1#9).zeroExtend 64 <<< 3) = 8#64 := by decide
  unfold translateStage3
  change (match
    (if st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE then
      TransResult.ok va
    else if satpMode st.satp != SATP_MODE_SV39 then
      TransResult.accessFault
    else if !isCanonicalSv39 va then
      TransResult.pageFault
    else
      let l2Base   : BitVec 64 := (satpPpn st.satp).zeroExtend 64 <<< 12
      let vpn2     : BitVec 64 := (va.extractLsb' 30 9).zeroExtend 64
      let pteAddr2 : BitVec 64 := l2Base + (vpn2 <<< 3)
      if !(pmpAllow8Range st PRIV_S pteAddr2 8 PMP_R && inDramRange pteAddr2 8) then
        TransResult.accessFault
      else
        let pte2 := readU64 st.mem pteAddr2
        if !pteValid pte2 || pteReserved pte2 then TransResult.pageFault
        else if pteIsLeaf pte2 then
          if (ptePpn pte2).extractLsb' 0 18 != 0#18 then TransResult.pageFault
          else if !pteAllowsHw st.privMode st.mstatus pte2 acc then TransResult.pageFault
          else
            let ppn64 : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
            TransResult.ok ((ppn64 &&& ~~~0x3FFFFFFF#64) ||| (va &&& 0x3FFFFFFF#64))
        else
          let l1Base   : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
          let vpn1     : BitVec 64 := (va.extractLsb' 21 9).zeroExtend 64
          let pteAddr1 : BitVec 64 := l1Base + (vpn1 <<< 3)
          if !(pmpAllow8Range st PRIV_S pteAddr1 8 PMP_R && inDramRange pteAddr1 8) then
            TransResult.accessFault
          else
            let pte1 := readU64 st.mem pteAddr1
            if !pteValid pte1 || pteReserved pte1 then TransResult.pageFault
            else if pteIsLeaf pte1 then
              if (ptePpn pte1).extractLsb' 0 9 != 0#9 then TransResult.pageFault
              else if !pteAllowsHw st.privMode st.mstatus pte1 acc then TransResult.pageFault
              else
                let ppn64 : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
                TransResult.ok ((ppn64 &&& ~~~0x1FFFFF#64) ||| (va &&& 0x1FFFFF#64))
            else
              let l0Base   : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
              let vpn0     : BitVec 64 := (va.extractLsb' 12 9).zeroExtend 64
              let pteAddr0 : BitVec 64 := l0Base + (vpn0 <<< 3)
              if !(pmpAllow8Range st PRIV_S pteAddr0 8 PMP_R && inDramRange pteAddr0 8) then
                TransResult.accessFault
              else
                let pte0 := readU64 st.mem pteAddr0
                if !pteValid pte0 || pteReserved pte0 || !pteIsLeaf pte0 then TransResult.pageFault
                else if !pteAllowsHw st.privMode st.mstatus pte0 acc then TransResult.pageFault
                else
                  let ppn64 : BitVec 64 := (ptePpn pte0).zeroExtend 64 <<< 12
                  TransResult.ok ((ppn64 &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64)))
    with
    | TransResult.ok pa =>
        if crossesPageSv39 st va width then
          if pmpAllow8 st st.privMode pa (accessToPmpMask acc) then TransResult.misaligned else TransResult.accessFault
        else if pmpAllow8Range st st.privMode pa width (accessToPmpMask acc) then TransResult.ok pa else TransResult.accessFault
    | TransResult.pageFault   => TransResult.pageFault
    | TransResult.accessFault => TransResult.accessFault
    | TransResult.misaligned => TransResult.misaligned) = _
  simp only [hU, hMode, hRoot, hCan, hvpn2, hvpn1, hvpn0, hz0, hz1,
             hsatp_m, hsatp_sv, hptw2, hptw1, hptw0,
             BitVec.add_zero, hL2Read, hL1Read, hL0Vault,
             hP2.1, hP2.2.1, hP2.2.2.1, hP2.2.2.2,
             hP1.1, hP1.2.1, hP1.2.2.1, hP1.2.2.2,
             h0ok, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  cases acc with
  | exec =>
    have hDenyX : ∀ m : BitVec 64, pteAllowsHw PRIV_U m hwSv39AdvVaultPte .exec = false := by
      intro m; unfold pteAllowsHw pteMxrRead; cases m.getLsbD 18 <;> cases m.getLsbD 19 <;> decide
    simp [hDenyX]
  | read =>
    have hAllowR : ∀ m : BitVec 64, pteAllowsHw PRIV_U m hwSv39AdvVaultPte .read = true := by
      intro m; unfold pteAllowsHw pteMxrRead; cases m.getLsbD 18 <;> cases m.getLsbD 19 <;> decide
    simp only [hAllowR, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hVaultBase]
    have hDeny : pmpAllow8 st PRIV_U (0x80001000#64 ||| (va &&& 0xFFF#64)) (accessToPmpMask .read) = false :=
      stage3_pmp_denies_rom_and_vault st PRIV_U hPmp (by decide) _ PMP_R (Or.inl rfl) (Or.inr hPaInVault)
    rcases hWidth with rfl | rfl | rfl | rfl <;> simp [pmpAllow8Range, hDeny]
  | write =>
    have hAllowW : ∀ m : BitVec 64, pteAllowsHw PRIV_U m hwSv39AdvVaultPte .write = true := by
      intro m; unfold pteAllowsHw pteMxrRead; cases m.getLsbD 18 <;> cases m.getLsbD 19 <;> decide
    simp only [hAllowW, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hVaultBase]
    have hDeny : pmpAllow8 st PRIV_U (0x80001000#64 ||| (va &&& 0xFFF#64)) (accessToPmpMask .write) = false :=
      stage3_pmp_denies_rom_and_vault st PRIV_U hPmp (by decide) _ PMP_W (Or.inr (Or.inl rfl)) (Or.inr hPaInVault)
    rcases hWidth with rfl | rfl | rfl | rfl <;> simp [pmpAllow8Range, hDeny]

/-- **Headline Theorem 3 (`rtl_sv39_separates_page_fault_from_vault_pmp_fault`)**:
    Under ANY live 3-level Sv39 page table inside the locked `pmp6` PT arena (`hwSv39VaultTestPt`,
    for arbitrary `l2Ppn, l1Ppn, l0Ppn` and arbitrary ASID, with `privMode = PRIV_U`,
    `stage3PmpActive`) on the 4-phase RTL core:
    1. Fetching from unmapped `va ∈ [0x3000, 0x3FFF]` traps **Sv39 Fetch Page Fault**
       (`mcause = 12`, `mtval = va`).
    2. Loading (`ld`) from unmapped `va ∈ [0x3000, 0x3FFF]` traps **Sv39 Load Page Fault**
       (`mcause = 13`, `mtval = va`).
    3. Storing (`sd`) to unmapped `va ∈ [0x3000, 0x3FFF]` traps **Sv39 Store Page Fault**
       (`mcause = 15`, `mtval = va`).
    4. Loading (`ld`) through the **live adversarial Vault PTE** (`va ∈ [0x1000, 0x1FFF] → PA 0x8000_1000..1FFF`)
       traps **Physical Vault PMP1 Access Fault** (`mcause = 5`, `mtval = va`), NOT Page Fault!
    5. In ALL cases, on EVERY single clock cycle (`k ∈ {0,1,2,3}`), `vaultCe = false`,
       `vaultWe = false`, `vaultRdataBus = 0#64`, and `vaultZeroize = false`. -/
theorem rtl_sv39_separates_page_fault_from_vault_pmp_fault (s : SocState)
    (l2Ppn l1Ppn l0Ppn : BitVec 44)
    (hPhase : s.phase = .fetch)
    (hH : (s.arch.halted || s.arch.trapped) = false)
    (hPmp : stage3PmpActive s.arch)
    (hPt : hwSv39VaultTestPt s.arch l2Ppn l1Ppn l0Ppn)
    (hU : s.arch.privMode = PRIV_U) :
    -- (1) Unmapped fetch -> Sv39 Fetch Page Fault (mcause = 12)
    (0x3000#64 ≤ s.arch.pc → s.arch.pc ≤ 0x3FFF#64 →
      (rtlRun 4 s).arch.mcause = CAUSE_FETCH_PAGE_FAULT ∧ (rtlRun 4 s).arch.mtval = s.arch.pc) ∧
    -- (2) Load from unmapped VA 0x3000..0x3FFF -> Sv39 Load Page Fault (mcause = 13)
    (∀ pcPa rd rs1 imm12,
      translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa → inDramRange pcPa 4 = true →
      decodeSoc (readU32 s.arch.mem pcPa) = .stage3 (.base (.ld rd rs1 imm12)) →
      let va := readReg3 s.arch rs1 + imm12.signExtend 64
      0x3000#64 ≤ va → va ≤ 0x3FFF#64 →
      (rtlRun 4 s).arch.mcause = CAUSE_LOAD_PAGE_FAULT ∧ (rtlRun 4 s).arch.mtval = va) ∧
    -- (3) Store to unmapped VA 0x3000..0x3FFF -> Sv39 Store Page Fault (mcause = 15)
    (∀ pcPa rs1 rs2 imm12,
      translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa → inDramRange pcPa 4 = true →
      decodeSoc (readU32 s.arch.mem pcPa) = .stage3 (.base (.sd rs1 rs2 imm12)) →
      let va := readReg3 s.arch rs1 + imm12.signExtend 64
      0x3000#64 ≤ va → va ≤ 0x3FFF#64 →
      (rtlRun 4 s).arch.mcause = CAUSE_STORE_PAGE_FAULT ∧ (rtlRun 4 s).arch.mtval = va) ∧
    -- (4) Load via adversarial Vault PTE (VA 0x1000..0x1FFF -> PA 0x8000_1000..1FFF) -> Vault PMP Access Fault (mcause = 5)
    (∀ pcPa rd rs1 imm12,
      translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa → inDramRange pcPa 4 = true →
      decodeSoc (readU32 s.arch.mem pcPa) = .stage3 (.base (.ld rd rs1 imm12)) →
      let va := readReg3 s.arch rs1 + imm12.signExtend 64
      0x1000#64 ≤ va → va ≤ 0x1FFF#64 →
      (rtlRun 4 s).arch.mcause = CAUSE_LOAD_FAULT ∧ (rtlRun 4 s).arch.mtval = va) ∧
    -- (5) Physical Vault wires remain strictly 0 across all 4 cycles
    (∀ k : Fin 4,
      let sig := (rtlRun (k.val + 1) s).lastSignals
      sig.vaultCe = false ∧ sig.vaultWe = false ∧ sig.vaultRdataBus = 0#64 ∧ sig.vaultZeroize = false) := by
  replace hH : s.arch.stopped = false := (Bool.or_eq_false_iff.mp hH).1
  have h4 := rtlRun_4_fetch s hPhase hH
  dsimp only at h4
  have hRegEq : ∀ r, readReg3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }) r = readReg3 s.arch r :=
    fun r => by unfold bumpWalk; split <;> rfl
  have hTrEq : ∀ va w acc,
      translateStage3 (bumpDataWalk (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 })).dataView va w acc =
      translateStage3 s.arch va w acc := fun va w acc => by
    rw [dataView_of_ne_m (by rw [bumpDataWalk_privMode, bumpWalk_privMode, hU]; decide), translateStage3_dataBump_indep,
      translateStage3_mcycle_indep]
  refine ⟨?_, ?_, ?_, ?_, rtl_4cycles_vault_quiet_non_mmode s hPhase (by rw [hU]; decide)⟩
  · intro hLo hHi
    have hPf : translateStage3 s.arch s.arch.pc 4 .exec = .pageFault :=
      hwSv39_unmapped_page_fault s.arch l2Ppn l1Ppn l0Ppn s.arch.pc 4 .exec hPmp hPt hU hLo hHi
    rw [hPf] at h4
    rw [h4.1]; unfold execDatapath; exact trap3_mcause_mtval _ _ _
  · intro pcPa rd rs1 imm12 hTr hDr hDec va hLo hHi
    rw [hTr] at h4
    simp only [hDr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
    rw [h4.1]; unfold execDatapath execStage3Insn execBaseInsn hwDoLoad
    have hPf : translateStage3 s.arch va 8 .read = .pageFault :=
      hwSv39_unmapped_page_fault s.arch l2Ppn l1Ppn l0Ppn va 8 .read hPmp hPt hU hLo hHi
    dsimp only [va] at hPf
    simp only [hDec, hRegEq, hTrEq, hPf, mkOutcome]
    exact trap3_mcause_mtval _ _ _
  · intro pcPa rs1 rs2 imm12 hTr hDr hDec va hLo hHi
    rw [hTr] at h4
    simp only [hDr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
    rw [h4.1]; unfold execDatapath execStage3Insn execBaseInsn hwDoStore
    have hPf : translateStage3 s.arch va 8 .write = .pageFault :=
      hwSv39_unmapped_page_fault s.arch l2Ppn l1Ppn l0Ppn va 8 .write hPmp hPt hU hLo hHi
    dsimp only [va] at hPf
    simp only [hDec, hRegEq, hTrEq, hPf, mkOutcome]
    exact trap3_mcause_mtval _ _ _
  · intro pcPa rd rs1 imm12 hTr hDr hDec va hLo hHi
    rw [hTr] at h4
    simp only [hDr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
    rw [h4.1]; unfold execDatapath execStage3Insn execBaseInsn hwDoLoad
    have hAf : translateStage3 s.arch va 8 .read = .accessFault :=
      hwSv39_adversarial_vault_pte_pmp_fault s.arch l2Ppn l1Ppn l0Ppn va 8 (Or.inr (Or.inr (Or.inr rfl))) .read hPmp hPt hU hLo hHi
    dsimp only [va] at hAf
    have hAf1 : ∀ st, (∀ w, translateStage3 st va w .read = translateStage3 s.arch va w .read) →
        accessFaultAddr3 st va 8 .read = va := fun st h => accessFaultAddr3_first _ _ _ _ fun pa hOk => by
      rw [h 1, hwSv39_adversarial_vault_pte_pmp_fault s.arch l2Ppn l1Ppn l0Ppn va 1 (Or.inl rfl) .read hPmp hPt hU hLo hHi] at hOk
      cases hOk
    dsimp only [va] at hAf1
    simp only [hDec, hRegEq, hTrEq, hAf, mkOutcome, hAf1 _ (fun w => hTrEq _ w _)]
    exact trap3_mcause_mtval _ _ _

/-! ### Section 4: Multi-Cycle 8-Entry Hardware PMP Lock Latch Immutability (`Fin 8`) -/

private theorem mergePmpCfgByte_locked (oldB newB : BitVec 8)
    (hL : (oldB &&& PMP_L != 0#8) = true) :
    mergePmpCfgByte oldB newB = oldB := by
  unfold mergePmpCfgByte; simp [hL]

private theorem pmpCfgByte8_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    let w : BitVec 64 := b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0
    w.extractLsb' 0 8 = b0 ∧ w.extractLsb' 8 8 = b1 ∧
    w.extractLsb' 16 8 = b2 ∧ w.extractLsb' 24 8 = b3 ∧
    w.extractLsb' 32 8 = b4 ∧ w.extractLsb' 40 8 = b5 ∧
    w.extractLsb' 48 8 = b6 ∧ w.extractLsb' 56 8 = b7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi;
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and];
     have : i < 8 := hi; simp [
       show ¬(8 + i < 8) by omega,
       show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega, show 16 + i - 8 - 8 < 8 by omega,
       show ¬(24 + i < 8) by omega, show ¬(24 + i - 8 < 8) by omega, show ¬(24 + i - 8 - 8 < 8) by omega,
       show 24 + i - 8 - 8 - 8 < 8 by omega,
       show ¬(32 + i < 8) by omega, show ¬(32 + i - 8 < 8) by omega, show ¬(32 + i - 8 - 8 < 8) by omega,
       show ¬(32 + i - 8 - 8 - 8 < 8) by omega, show 32 + i - 8 - 8 - 8 - 8 < 8 by omega,
       show ¬(40 + i < 8) by omega, show ¬(40 + i - 8 < 8) by omega, show ¬(40 + i - 8 - 8 < 8) by omega,
       show ¬(40 + i - 8 - 8 - 8 < 8) by omega, show ¬(40 + i - 8 - 8 - 8 - 8 < 8) by omega,
       show 40 + i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
       show ¬(48 + i < 8) by omega, show ¬(48 + i - 8 < 8) by omega, show ¬(48 + i - 8 - 8 < 8) by omega,
       show ¬(48 + i - 8 - 8 - 8 < 8) by omega, show ¬(48 + i - 8 - 8 - 8 - 8 < 8) by omega,
       show ¬(48 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show 48 + i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
       show ¬(56 + i < 8) by omega, show ¬(56 + i - 8 < 8) by omega, show ¬(56 + i - 8 - 8 < 8) by omega,
       show ¬(56 + i - 8 - 8 - 8 < 8) by omega, show ¬(56 + i - 8 - 8 - 8 - 8 < 8) by omega,
       show ¬(56 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(56 + i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega];
     congr 1; omega)

/-- Pure-kernel 8-entry lock immutability for `writePmpCfg0Locked` across ALL 8 bytes `idx : Fin 8`. -/
theorem writePmpCfg0Locked_preserves_locked8 (oldCfg newCfg : BitVec 64) (idx : Fin 8)
    (hL : pmpEntryLocked8 oldCfg idx = true) :
    pmpCfgByte8 (writePmpCfg0Locked oldCfg newCfg) idx = pmpCfgByte8 oldCfg idx := by
  unfold writePmpCfg0Locked
  have hP := pmpCfgByte8_pack8
    (mergePmpCfgByte (oldCfg.extractLsb' 0 8)  (newCfg.extractLsb' 0 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 8 8)  (newCfg.extractLsb' 8 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 16 8) (newCfg.extractLsb' 16 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 24 8) (newCfg.extractLsb' 24 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 32 8) (newCfg.extractLsb' 32 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 40 8) (newCfg.extractLsb' 40 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 48 8) (newCfg.extractLsb' 48 8))
    (mergePmpCfgByte (oldCfg.extractLsb' 56 8) (newCfg.extractLsb' 56 8))
  match idx with
  | ⟨0, _⟩ => unfold pmpCfgByte8; rw [hP.1]; exact mergePmpCfgByte_locked _ _ hL
  | ⟨1, _⟩ => unfold pmpCfgByte8; rw [hP.2.1]; exact mergePmpCfgByte_locked _ _ hL
  | ⟨2, _⟩ => unfold pmpCfgByte8; rw [hP.2.2.1]; exact mergePmpCfgByte_locked _ _ hL
  | ⟨3, _⟩ => unfold pmpCfgByte8; rw [hP.2.2.2.1]; exact mergePmpCfgByte_locked _ _ hL
  | ⟨4, _⟩ => unfold pmpCfgByte8; rw [hP.2.2.2.2.1]; exact mergePmpCfgByte_locked _ _ hL
  | ⟨5, _⟩ => unfold pmpCfgByte8; rw [hP.2.2.2.2.2.1]; exact mergePmpCfgByte_locked _ _ hL
  | ⟨6, _⟩ => unfold pmpCfgByte8; rw [hP.2.2.2.2.2.2.1]; exact mergePmpCfgByte_locked _ _ hL
  | ⟨7, _⟩ => unfold pmpCfgByte8; rw [hP.2.2.2.2.2.2.2]; exact mergePmpCfgByte_locked _ _ hL

theorem writeCsr3_preserves_locked8 (st : Stage3State) (csr : BitVec 12) (v : BitVec 64)
    (idx : Fin 8) (hL : pmpEntryLocked8 st.pmpcfg0 idx = true) :
    pmpCfgByte8 (writeCsr3 st csr v).pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
    pmpAddrAt8 (writeCsr3 st csr v) idx = pmpAddrAt8 st idx := by
  have hSame : ∀ (st' : Stage3State), st'.pmpcfg0 = st.pmpcfg0 →
      st'.pmpaddr0 = st.pmpaddr0 → st'.pmpaddr1 = st.pmpaddr1 →
      st'.pmpaddr2 = st.pmpaddr2 → st'.pmpaddr3 = st.pmpaddr3 →
      st'.pmpaddr4 = st.pmpaddr4 → st'.pmpaddr5 = st.pmpaddr5 →
      st'.pmpaddr6 = st.pmpaddr6 → st'.pmpaddr7 = st.pmpaddr7 →
      pmpCfgByte8 st'.pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
      pmpAddrAt8 st' idx = pmpAddrAt8 st idx := by
    intro st' hc h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨by rw [hc], ?_⟩
    match idx with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3
    | ⟨4, _⟩ => exact h4
    | ⟨5, _⟩ => exact h5
    | ⟨6, _⟩ => exact h6
    | ⟨7, _⟩ => exact h7
  unfold writeCsr3
  by_cases c0 : csr == CSR_MSTATUS; · rw [ite_eq_left_of_eq_true _ _ (eq_true c0)]; exact hSame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false c0)]
  by_cases c1 : csr == CSR_MTVEC; · rw [ite_eq_left_of_eq_true _ _ (eq_true c1)]; exact hSame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false c1)]
  by_cases c2 : csr == CSR_MEPC; · rw [ite_eq_left_of_eq_true _ _ (eq_true c2)]; exact hSame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false c2)]
  by_cases c3 : csr == CSR_MCAUSE; · rw [ite_eq_left_of_eq_true _ _ (eq_true c3)]; exact hSame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false c3)]
  by_cases c4 : csr == CSR_MTVAL; · rw [ite_eq_left_of_eq_true _ _ (eq_true c4)]; exact hSame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false c4)]
  by_cases c5 : csr == CSR_PMPCFG0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c5)]
    exact ⟨writePmpCfg0Locked_preserves_locked8 st.pmpcfg0 v idx hL, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c5)]
  by_cases c6 : csr == CSR_PMPADDR0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c6)]; match idx with
    | ⟨0, _⟩ => simp only [show pmpAddrLocked8 st.pmpcfg0 ⟨0, by decide⟩ = true from pmpAddrLocked8_of_locked hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c6)]
  by_cases c7 : csr == CSR_PMPADDR1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c7)]; match idx with
    | ⟨1, _⟩ => simp only [show pmpAddrLocked8 st.pmpcfg0 ⟨1, by decide⟩ = true from pmpAddrLocked8_of_locked hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨0,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c7)]
  by_cases c8 : csr == CSR_PMPADDR2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c8)]; match idx with
    | ⟨2, _⟩ => simp only [show pmpAddrLocked8 st.pmpcfg0 ⟨2, by decide⟩ = true from pmpAddrLocked8_of_locked hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c8)]
  by_cases c9 : csr == CSR_PMPADDR3
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c9)]; match idx with
    | ⟨3, _⟩ => simp only [show pmpAddrLocked8 st.pmpcfg0 ⟨3, by decide⟩ = true from pmpAddrLocked8_of_locked hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c9)]
  by_cases c10 : csr == CSR_PMPADDR4
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c10)]; match idx with
    | ⟨4, _⟩ => simp only [show pmpAddrLocked8 st.pmpcfg0 ⟨4, by decide⟩ = true from pmpAddrLocked8_of_locked hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c10)]
  by_cases c11 : csr == CSR_PMPADDR5
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c11)]; match idx with
    | ⟨5, _⟩ => simp only [show pmpAddrLocked8 st.pmpcfg0 ⟨5, by decide⟩ = true from pmpAddrLocked8_of_locked hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c11)]
  by_cases c12 : csr == CSR_PMPADDR6
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c12)]; match idx with
    | ⟨6, _⟩ => simp only [show pmpAddrLocked8 st.pmpcfg0 ⟨6, by decide⟩ = true from pmpAddrLocked8_of_locked hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨7,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c12)]
  by_cases c13 : csr == CSR_PMPADDR7
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c13)]; match idx with
    | ⟨7, _⟩ => simp only [show pmpAddrLocked8 st.pmpcfg0 ⟨7, by decide⟩ = true from pmpAddrLocked8_of_locked hL, ↓reduceIte]; exact ⟨trivial, trivial⟩
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ => split <;> exact ⟨rfl, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false c13)]
  by_cases c14 : csr == CSR_SATP
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c14)]; exact hSame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false c14)]
  split <;> exact hSame _ rfl rfl rfl rfl rfl rfl rfl rfl rfl

def PmpLockInv8 (idx : Fin 8) (cfg : BitVec 8) (addr : BitVec 64) (s : SocState) : Prop :=
  pmpEntryLocked8 s.arch.pmpcfg0 idx = true ∧
  pmpCfgByte8 s.arch.pmpcfg0 idx = cfg ∧
  pmpAddrAt8 s.arch idx = addr ∧
  (s.phase = .wb →
    pmpEntryLocked8 s.pendingArch.pmpcfg0 idx = true ∧
    pmpCfgByte8 s.pendingArch.pmpcfg0 idx = cfg ∧
    pmpAddrAt8 s.pendingArch idx = addr)

private theorem trap3_preserves_pmp8 (st : Stage3State) (c tv : BitVec 64) (idx : Fin 8) :
    pmpCfgByte8 (trap3 st c tv).pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
    pmpAddrAt8 (trap3 st c tv) idx = pmpAddrAt8 st idx := by
  unfold trap3; split <;> exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩

private theorem bumpWalk_preserves_pmp8 (st : Stage3State) (idx : Fin 8) :
    pmpCfgByte8 (bumpWalk st).pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
    pmpAddrAt8 (bumpWalk st) idx = pmpAddrAt8 st idx := by
  unfold bumpWalk; split <;> exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩

private theorem bumpDataWalk_preserves_pmp8 (st : Stage3State) (idx : Fin 8) :
    pmpCfgByte8 (bumpDataWalk st).pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
    pmpAddrAt8 (bumpDataWalk st) idx = pmpAddrAt8 st idx := by
  unfold bumpDataWalk; split <;> exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩

private theorem writeReg3_preserves_pmp8 (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) (idx : Fin 8) :
    pmpCfgByte8 (writeReg3 st rd v).pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
    pmpAddrAt8 (writeReg3 st rd v) idx = pmpAddrAt8 st idx := by
  unfold writeReg3; split <;> exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩

private theorem withPcMem_preserves_pmp8 (st : Stage3State) (pc' : BitVec 64) (mem' : BitVec 64 → BitVec 8)
    (idx : Fin 8) :
    pmpCfgByte8 { st with mem := mem', pc := pc' }.pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
    pmpAddrAt8 { st with mem := mem', pc := pc' } idx = pmpAddrAt8 st idx :=
  ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩

private theorem hwDoLoad_preserves_pmp8 (s : SocState) (stf : Stage3State) (nextPc : BitVec 64)
    (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool) (idx : Fin 8) :
    pmpCfgByte8 (hwDoLoad s stf nextPc rd va width signed).nextArch.pmpcfg0 idx = pmpCfgByte8 stf.pmpcfg0 idx ∧
    pmpAddrAt8 (hwDoLoad s stf nextPc rd va width signed).nextArch idx = pmpAddrAt8 stf idx := by
  have hB := bumpDataWalk_preserves_pmp8 stf idx
  suffices h : pmpCfgByte8 (hwDoLoad s stf nextPc rd va width signed).nextArch.pmpcfg0 idx =
               pmpCfgByte8 (bumpDataWalk stf).pmpcfg0 idx ∧
               pmpAddrAt8 (hwDoLoad s stf nextPc rd va width signed).nextArch idx =
               pmpAddrAt8 (bumpDataWalk stf) idx from ⟨h.1.trans hB.1, h.2.trans hB.2⟩
  unfold hwDoLoad; dsimp only
  cases translateStage3 (bumpDataWalk stf).dataView va width .read with
  | pageFault => exact trap3_preserves_pmp8 _ _ _ idx
  | accessFault => exact trap3_preserves_pmp8 _ _ _ idx
  | misaligned => exact trap3_preserves_pmp8 _ _ _ idx
  | ok pa =>
    cases width with
    | zero => exact trap3_preserves_pmp8 _ _ _ idx
    | succ w1 =>
      cases w1 with
      | zero =>
        dsimp only
        by_cases hU0 : (UART0_BASE <= pa && pa < UART0_BASE + 8#64) = true
        · simp only [hU0, ↓reduceIte, mkOutcome]; exact writeReg3_preserves_pmp8 _ _ _ idx
        · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
          by_cases hDr : inDram pa = true
          · simp only [hDr, ↓reduceIte, mkOutcome]; exact writeReg3_preserves_pmp8 _ _ _ idx
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact trap3_preserves_pmp8 _ _ _ idx
      | succ w2 =>
        cases w2 with
        | zero =>
          dsimp only
          by_cases hDr : inDramRange pa 2 = true
          · simp only [hDr, ↓reduceIte, mkOutcome]; exact writeReg3_preserves_pmp8 _ _ _ idx
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact trap3_preserves_pmp8 _ _ _ idx
        | succ w3 =>
          cases w3 with
          | zero => exact trap3_preserves_pmp8 _ _ _ idx
          | succ w4 =>
            cases w4 with
            | zero =>
              dsimp only
              by_cases hDr : inDramRange pa 4 = true
              · simp only [hDr, ↓reduceIte, mkOutcome]; exact writeReg3_preserves_pmp8 _ _ _ idx
              · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact trap3_preserves_pmp8 _ _ _ idx
            | succ w5 =>
              cases w5 with
              | zero => exact trap3_preserves_pmp8 _ _ _ idx
              | succ w6 =>
                cases w6 with
                | zero => exact trap3_preserves_pmp8 _ _ _ idx
                | succ w7 =>
                  cases w7 with
                  | zero => exact trap3_preserves_pmp8 _ _ _ idx
                  | succ w8 =>
                    cases w8 with
                    | zero =>
                      dsimp only
                      cases (hwLoad64Phys s (bumpDataWalk stf) pa).1 with
                      | none => exact trap3_preserves_pmp8 _ _ _ idx
                      | some _ => exact writeReg3_preserves_pmp8 _ _ _ idx
                    | succ _ => exact trap3_preserves_pmp8 _ _ _ idx

private theorem hwDoStore_preserves_pmp8 (s : SocState) (stf : Stage3State) (nextPc : BitVec 64)
    (va val : BitVec 64) (width : Nat) (idx : Fin 8) :
    pmpCfgByte8 (hwDoStore s stf nextPc va val width).nextArch.pmpcfg0 idx = pmpCfgByte8 stf.pmpcfg0 idx ∧
    pmpAddrAt8 (hwDoStore s stf nextPc va val width).nextArch idx = pmpAddrAt8 stf idx := by
  have hB := bumpDataWalk_preserves_pmp8 stf idx
  suffices h : pmpCfgByte8 (hwDoStore s stf nextPc va val width).nextArch.pmpcfg0 idx =
               pmpCfgByte8 (bumpDataWalk stf).pmpcfg0 idx ∧
               pmpAddrAt8 (hwDoStore s stf nextPc va val width).nextArch idx =
               pmpAddrAt8 (bumpDataWalk stf) idx from ⟨h.1.trans hB.1, h.2.trans hB.2⟩
  unfold hwDoStore; dsimp only
  have hTriv : ∀ (st : Stage3State), pmpCfgByte8 st.pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
      pmpAddrAt8 st idx = pmpAddrAt8 st idx := fun _ => ⟨rfl, rfl⟩
  cases translateStage3 (bumpDataWalk stf).dataView va width .write with
  | pageFault => exact trap3_preserves_pmp8 _ _ _ idx
  | accessFault => exact trap3_preserves_pmp8 _ _ _ idx
  | misaligned => exact trap3_preserves_pmp8 _ _ _ idx
  | ok pa =>
    cases width with
    | zero => exact trap3_preserves_pmp8 _ _ _ idx
    | succ w1 =>
      cases w1 with
      | zero =>
        dsimp only
        by_cases hU0 : (pa == UART0_BASE) = true
        · simp only [hU0, ↓reduceIte, mkOutcome]
          exact ⟨trivial, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
        · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
          by_cases hUr : (UART0_BASE < pa && pa < UART0_BASE + 8#64) = true
          · simp only [hUr, ↓reduceIte, mkOutcome]
            exact ⟨trivial, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
          · simp only [hUr, Bool.false_eq_true, ↓reduceIte]
            by_cases hDr : inDram pa = true
            · simp only [hDr, ↓reduceIte, mkOutcome]; exact ⟨trivial, (withPcMem_preserves_pmp8 _ _ _ idx).2⟩
            · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact trap3_preserves_pmp8 _ _ _ idx
      | succ w2 =>
        cases w2 with
        | zero =>
          dsimp only
          by_cases hDr : inDramRange pa 2 = true
          · simp only [hDr, ↓reduceIte, mkOutcome]; exact ⟨trivial, (withPcMem_preserves_pmp8 _ _ _ idx).2⟩
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact trap3_preserves_pmp8 _ _ _ idx
        | succ w3 =>
          cases w3 with
          | zero => exact trap3_preserves_pmp8 _ _ _ idx
          | succ w4 =>
            cases w4 with
            | zero =>
              dsimp only
              by_cases hDr : inDramRange pa 4 = true
              · simp only [hDr, ↓reduceIte, mkOutcome]; exact ⟨trivial, (withPcMem_preserves_pmp8 _ _ _ idx).2⟩
              · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact trap3_preserves_pmp8 _ _ _ idx
            | succ w5 =>
              cases w5 with
              | zero => exact trap3_preserves_pmp8 _ _ _ idx
              | succ w6 =>
                cases w6 with
                | zero => exact trap3_preserves_pmp8 _ _ _ idx
                | succ w7 =>
                  cases w7 with
                  | zero => exact trap3_preserves_pmp8 _ _ _ idx
                  | succ w8 =>
                    cases w8 with
                    | zero =>
                      dsimp only
                      by_cases hZ : (effectivePriv (bumpDataWalk stf).privMode (bumpDataWalk stf).mstatus == PRIV_M && (pa == VAULT_ZEROIZE_ADDR)) = true
                      · simp only [hZ, ↓reduceIte, mkOutcome]; exact ⟨trivial, (withPcMem_preserves_pmp8 _ _ _ idx).2⟩
                      · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
                        by_cases hM : (effectivePriv (bumpDataWalk stf).privMode (bumpDataWalk stf).mstatus == PRIV_M && inSocMmio pa) = true
                        · simp only [hM, ↓reduceIte, mkOutcome]
                          exact ⟨trivial, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
                        · simp only [hM, Bool.false_eq_true, ↓reduceIte]
                          by_cases hDr : inDramRange pa 8 = true
                          · simp only [hDr, ↓reduceIte, mkOutcome]; exact ⟨trivial, (withPcMem_preserves_pmp8 _ _ _ idx).2⟩
                          · simp only [hDr, Bool.false_eq_true, ↓reduceIte, mkOutcome]; exact trap3_preserves_pmp8 _ _ _ idx
                    | succ _ => exact trap3_preserves_pmp8 _ _ _ idx

private theorem writeCsr3AfterReg_preserves_locked8 (st : Stage3State)
    (rd : BitVec 5) (old : BitVec 64) (csr : BitVec 12) (v : BitVec 64) (idx : Fin 8)
    (hL : pmpEntryLocked8 st.pmpcfg0 idx = true) :
    pmpCfgByte8 (writeCsr3 (writeReg3 st rd old) csr v).pmpcfg0 idx = pmpCfgByte8 st.pmpcfg0 idx ∧
    pmpAddrAt8 (writeCsr3 (writeReg3 st rd old) csr v) idx = pmpAddrAt8 st idx := by
  have hR := writeReg3_preserves_pmp8 st rd old idx
  have hL2 : pmpEntryLocked8 (writeReg3 st rd old).pmpcfg0 idx = true := by
    unfold pmpEntryLocked8; rw [hR.1]; exact hL
  have hW := writeCsr3_preserves_locked8 (writeReg3 st rd old) csr v idx hL2
  exact ⟨hW.1.trans hR.1, hW.2.trans hR.2⟩

private def OutcomePreservesLock8 (stf : Stage3State) (idx : Fin 8) (o : ExecOutcome) : Prop :=
  pmpCfgByte8 o.nextArch.pmpcfg0 idx = pmpCfgByte8 stf.pmpcfg0 idx ∧
  pmpAddrAt8 o.nextArch idx = pmpAddrAt8 stf idx

private theorem execBaseInsn_preserves_locked8 (s : SocState) (stf : Stage3State)
    (nextPc : BitVec 64) (word : BitVec 32) (insn : Instr) (idx : Fin 8)
    (hL : pmpEntryLocked8 stf.pmpcfg0 idx = true) :
    OutcomePreservesLock8 stf idx (execBaseInsn s stf nextPc word insn) := by
  unfold execBaseInsn
  have hId : ∀ (pc' : BitVec 64), OutcomePreservesLock8 stf idx (mkOutcome s { stf with pc := pc' }) :=
    fun _ => ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
  cases insn with
  | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
    dsimp only; split
    · exact trap3_preserves_pmp8 _ _ _ idx
    · exact hId _
  | jal _ _ | jalr _ _ _ =>
    dsimp only; split
    · exact trap3_preserves_pmp8 _ _ _ idx
    · exact writeReg3_preserves_pmp8 _ _ _ idx
  | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
    exact hwDoLoad_preserves_pmp8 s stf nextPc _ _ _ _ idx
  | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
    exact hwDoStore_preserves_pmp8 s stf nextPc _ _ _ idx
  | csrrw _ _ _ | csrrwi _ _ _ =>
    dsimp only; split
    · exact trap3_preserves_pmp8 _ _ _ idx
    · exact writeCsr3AfterReg_preserves_locked8 stf _ _ _ _ idx hL
  | csrrs _ _ _ | csrrc _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
    dsimp only; split
    · exact trap3_preserves_pmp8 _ _ _ idx
    · split
      · exact writeCsr3AfterReg_preserves_locked8 stf _ _ _ _ idx hL
      · exact writeReg3_preserves_pmp8 _ _ _ idx
  | ecall | ebreak | illegal _ => exact trap3_preserves_pmp8 _ _ _ idx
  | wfi =>
    dsimp only; split
    · exact trap3_preserves_pmp8 _ _ _ idx
    · exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
  | mret =>
    dsimp only; split
    · exact trap3_preserves_pmp8 _ _ _ idx
    · exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
  | _ => exact writeReg3_preserves_pmp8 _ _ _ idx

private theorem execDatapath_preserves_locked8 (s : SocState) (idx : Fin 8)
    (hL : pmpEntryLocked8 s.arch.pmpcfg0 idx = true) :
    pmpCfgByte8 (execDatapath s).nextArch.pmpcfg0 idx = pmpCfgByte8 s.arch.pmpcfg0 idx ∧
    pmpAddrAt8 (execDatapath s).nextArch idx = pmpAddrAt8 s.arch idx := by
  let stf := bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }
  have hB : pmpCfgByte8 stf.pmpcfg0 idx = pmpCfgByte8 s.arch.pmpcfg0 idx ∧
            pmpAddrAt8 stf idx = pmpAddrAt8 s.arch idx := by
    have h1 := bumpWalk_preserves_pmp8 { s.arch with mcycle := s.arch.mcycle + 1 } idx
    exact ⟨h1.1, h1.2.trans (by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl)⟩
  have hLf : pmpEntryLocked8 stf.pmpcfg0 idx = true := by unfold pmpEntryLocked8; rw [hB.1]; exact hL
  suffices h : OutcomePreservesLock8 stf idx (execDatapath s) from ⟨h.1.trans hB.1, h.2.trans hB.2⟩
  unfold execDatapath; dsimp only
  cases s.fetchStatus with
  | pageFault => exact trap3_preserves_pmp8 _ _ _ idx
  | accessFault => exact trap3_preserves_pmp8 _ _ _ idx
  | misaligned => exact trap3_preserves_pmp8 _ _ _ idx
  | ok =>
    cases s.decOp with
    | stage3 i3 =>
      unfold execStage3Insn
      cases i3 with
      | fence => exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
      | sfenceVma _ _ | sret =>
        dsimp only; split
        · exact trap3_preserves_pmp8 _ _ _ idx
        · exact ⟨rfl, by match idx with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl⟩
      | base b => exact execBaseInsn_preserves_locked8 s stf _ _ b idx hLf
      | _ => exact writeReg3_preserves_pmp8 _ _ _ idx
    | ppZeroize rd rs1 =>
      dsimp only; split
      · exact trap3_preserves_pmp8 _ _ _ idx
      · have hW := writeReg3_preserves_pmp8 stf rd (BitVec.ofNat 64 (hwZeroizeVaultSlot stf.mem (readReg3 stf rs1)).2.1) idx
        exact ⟨hW.1, (withPcMem_preserves_pmp8 _ _ _ idx).2.trans hW.2⟩
    | _ => exact writeReg3_preserves_pmp8 _ _ _ idx

private theorem rtlStep_preserves_pmpLockInv8 (idx : Fin 8) (cfg : BitVec 8) (addr : BitVec 64)
    (s : SocState) (h : PmpLockInv8 idx cfg addr s) :
    PmpLockInv8 idx cfg addr (rtlStep s) := by
  rcases h with ⟨hL, hCfg, hAddr, hWb⟩
  unfold rtlStep
  by_cases hH : s.arch.stopped = true
  · simp only [hH, ↓reduceIte]; exact ⟨hL, hCfg, hAddr, hWb⟩
  · simp only [hH, Bool.false_eq_true, ↓reduceIte]
    cases hp : s.phase
    · cases translateStage3 s.arch s.arch.pc 4 .exec with
      | pageFault => refine ⟨hL, hCfg, hAddr, ?_⟩; intro hC; cases hC
      | accessFault => refine ⟨hL, hCfg, hAddr, ?_⟩; intro hC; cases hC
      | misaligned => refine ⟨hL, hCfg, hAddr, ?_⟩; intro hC; cases hC
      | ok pcPa =>
        by_cases hD : (!inDramRange pcPa 4) = true
        · simp only [hD, ↓reduceIte]; refine ⟨hL, hCfg, hAddr, ?_⟩; intro hC; cases hC
        · simp only [hD, Bool.false_eq_true, ↓reduceIte]; refine ⟨hL, hCfg, hAddr, ?_⟩; intro hC; cases hC
    · refine ⟨hL, hCfg, hAddr, ?_⟩; intro hC; cases hC
    · have hE := execDatapath_preserves_locked8 s idx hL
      have hL' : pmpEntryLocked8 (execDatapath s).nextArch.pmpcfg0 idx = true := by
        unfold pmpEntryLocked8; rw [hE.1]; exact hL
      refine ⟨hL, hCfg, hAddr, ?_⟩
      intro _
      exact ⟨hL', hE.1.trans hCfg, hE.2.trans hAddr⟩
    · have hW := hWb hp
      refine ⟨hW.1, hW.2.1, hW.2.2, ?_⟩; intro hC; cases hC

/-- **Headline Theorem 4 (`rtl_pmp_lock_wire_immutable`)**:
    Once ANY of the 8 hardware PMP entries (`idx : Fin 8`, covering `pmpaddr0..7` and all 8 bytes
    of `pmpcfg0`) has its Lock bit (`L = 1`) set in `.fetch` phase, across ANY `k : Nat`
    synchronous clock cycles (`rtlRun k s`) in ANY privilege mode (`M`/`S`/`U`), both its hardware
    config byte and address register remain permanently immutable. -/
theorem rtl_pmp_lock_wire_immutable (k : Nat) (s : SocState) (idx : Fin 8)
    (hPhase : s.phase = .fetch) (hL : pmpEntryLocked8 s.arch.pmpcfg0 idx = true) :
    pmpCfgByte8 (rtlRun k s).arch.pmpcfg0 idx = pmpCfgByte8 s.arch.pmpcfg0 idx ∧
    pmpAddrAt8 (rtlRun k s).arch idx = pmpAddrAt8 s.arch idx := by
  have hInv0 : PmpLockInv8 idx (pmpCfgByte8 s.arch.pmpcfg0 idx) (pmpAddrAt8 s.arch idx) s := by
    refine ⟨hL, rfl, rfl, ?_⟩; rw [hPhase]; intro hC; cases hC
  have hRun : ∀ n st, PmpLockInv8 idx (pmpCfgByte8 s.arch.pmpcfg0 idx) (pmpAddrAt8 s.arch idx) st →
      PmpLockInv8 idx (pmpCfgByte8 s.arch.pmpcfg0 idx) (pmpAddrAt8 s.arch idx) (rtlRun n st) := by
    intro n
    induction n with
    | zero => intro st h; exact h
    | succ j ih => intro st h; exact ih (rtlStep st) (rtlStep_preserves_pmpLockInv8 _ _ _ st h)
  have hFinal := hRun k s hInv0
  exact ⟨hFinal.2.1, hFinal.2.2.1⟩

/-! ### Section 5: Verified `custom-0` (`0x0B`) Hardware ISA Theorems (`pp.mac61` & `pp.zeroize`) -/

theorem decodeSoc_encPpMac61 (rd rs1 rs2 rs3 : BitVec 5) :
    decodeSoc (encPpMac61 rd rs1 rs2 rs3) = .ppMac61 rd rs1 rs2 rs3 := by
  unfold decodeSoc encPpMac61 OPCODE_CUSTOM0
  have hOp : (rs3 ++ 0b00#2 ++ rs2 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0001011#7).extractLsb' 0 7 = 0b0001011#7 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]
  have hRd : (rs3 ++ 0b00#2 ++ rs2 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0001011#7).extractLsb' 7 5 = rd := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(7 + i < 7) by omega]; congr 1; omega
  have hF3 : (rs3 ++ 0b00#2 ++ rs2 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0001011#7).extractLsb' 12 3 = 0b000#3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(12 + i < 7) by omega, show ¬(12 + i - 7 < 5) by omega, show 12 + i - 7 - 5 < 3 by omega]
  have hRs1 : (rs3 ++ 0b00#2 ++ rs2 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0001011#7).extractLsb' 15 5 = rs1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(15 + i < 7) by omega, show ¬(15 + i - 7 < 5) by omega, show ¬(15 + i - 7 - 5 < 3) by omega,
          show 15 + i - 7 - 5 - 3 < 5 by omega]; congr 1; omega
  have hRs2 : (rs3 ++ 0b00#2 ++ rs2 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0001011#7).extractLsb' 20 5 = rs2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(20 + i < 7) by omega, show ¬(20 + i - 7 < 5) by omega, show ¬(20 + i - 7 - 5 < 3) by omega,
          show ¬(20 + i - 7 - 5 - 3 < 5) by omega, show 20 + i - 7 - 5 - 3 - 5 < 5 by omega]; congr 1; omega
  have hFmt : (rs3 ++ 0b00#2 ++ rs2 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0001011#7).extractLsb' 25 2 = 0b00#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(25 + i < 7) by omega, show ¬(25 + i - 7 < 5) by omega, show ¬(25 + i - 7 - 5 < 3) by omega,
          show ¬(25 + i - 7 - 5 - 3 < 5) by omega, show ¬(25 + i - 7 - 5 - 3 - 5 < 5) by omega,
          show 25 + i - 7 - 5 - 3 - 5 - 5 < 2 by omega]
  have hRs3 : (rs3 ++ 0b00#2 ++ rs2 ++ rs1 ++ 0b000#3 ++ rd ++ 0b0001011#7).extractLsb' 27 5 = rs3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(27 + i < 7) by omega, show ¬(27 + i - 7 < 5) by omega, show ¬(27 + i - 7 - 5 < 3) by omega,
          show ¬(27 + i - 7 - 5 - 3 < 5) by omega, show ¬(27 + i - 7 - 5 - 3 - 5 < 5) by omega,
          show ¬(27 + i - 7 - 5 - 3 - 5 - 5 < 2) by omega]; congr 1; omega
  simp [hOp, hRd, hF3, hRs1, hRs2, hFmt, hRs3]

theorem decodeSoc_encPpZeroize (rd rs1 : BitVec 5) :
    decodeSoc (encPpZeroize rd rs1) = .ppZeroize rd rs1 := by
  unfold decodeSoc encPpZeroize OPCODE_CUSTOM0
  have hOp : (0b0000000#7 ++ 0#5 ++ rs1 ++ 0b001#3 ++ rd ++ 0b0001011#7).extractLsb' 0 7 = 0b0001011#7 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]
  have hRd : (0b0000000#7 ++ 0#5 ++ rs1 ++ 0b001#3 ++ rd ++ 0b0001011#7).extractLsb' 7 5 = rd := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(7 + i < 7) by omega]; congr 1; omega
  have hF3 : (0b0000000#7 ++ 0#5 ++ rs1 ++ 0b001#3 ++ rd ++ 0b0001011#7).extractLsb' 12 3 = 0b001#3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(12 + i < 7) by omega, show ¬(12 + i - 7 < 5) by omega, show 12 + i - 7 - 5 < 3 by omega]; congr 1; omega
  have hRs1 : (0b0000000#7 ++ 0#5 ++ rs1 ++ 0b001#3 ++ rd ++ 0b0001011#7).extractLsb' 15 5 = rs1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(15 + i < 7) by omega, show ¬(15 + i - 7 < 5) by omega, show ¬(15 + i - 7 - 5 < 3) by omega,
          show 15 + i - 7 - 5 - 3 < 5 by omega]; congr 1; omega
  have hRs2 : (0b0000000#7 ++ 0#5 ++ rs1 ++ 0b001#3 ++ rd ++ 0b0001011#7).extractLsb' 20 5 = 0#5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(20 + i < 7) by omega, show ¬(20 + i - 7 < 5) by omega, show ¬(20 + i - 7 - 5 < 3) by omega,
          show ¬(20 + i - 7 - 5 - 3 < 5) by omega, show 20 + i - 7 - 5 - 3 - 5 < 5 by omega]
  have hF7 : (0b0000000#7 ++ 0#5 ++ rs1 ++ 0b001#3 ++ rd ++ 0b0001011#7).extractLsb' 25 7 = 0b0000000#7 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    simp [show ¬(25 + i < 7) by omega, show ¬(25 + i - 7 < 5) by omega, show ¬(25 + i - 7 - 5 < 3) by omega,
          show ¬(25 + i - 7 - 5 - 3 < 5) by omega, show ¬(25 + i - 7 - 5 - 3 - 5 < 5) by omega]
  simp only [hOp, hRd, hF3, hRs1, hRs2, hF7, beq_self_eq_true,
             show (1#3 == 0#3) = false by decide, Bool.false_and, Bool.and_self,
             Bool.false_eq_true, ↓reduceIte]

/-- **Headline Theorem 5 (`rtl_custom0_mac61_eq_wcMac61`)**:
    Executing verified `custom-0` instruction `pp.mac61 rd, rs1, rs2, rs3` over 4 hardware cycles
    (`rtlRun 4 s`) computes the exact $\mathbb{F}_{2^{61}-1}$ Wegman–Carter MAC
    `PhysProofISA.ItsCrypto.wcMac61 k1 k2 msg` for ALL `k1, k2, msg : Fin P61` with zero computational
    hardness assumptions, advances `pc := pc + 4`, and returns cleanly to `.fetch`. -/
theorem rtl_custom0_mac61_eq_wcMac61 (s : SocState) (pcPa : BitVec 64)
    (rd rs1 rs2 rs3 : BitVec 5) (k1 k2 msg : Fin P61)
    (hPhase : s.phase = .fetch)
    (hH : (s.arch.halted || s.arch.trapped) = false)
    (hTr : translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa)
    (hDr : inDramRange pcPa 4 = true)
    (hWord : readU32 s.arch.mem pcPa = encPpMac61 rd rs1 rs2 rs3)
    (hRd : rd ≠ 0#5)
    (hk1 : readReg3 s.arch rs1 = BitVec.ofNat 64 k1.val)
    (hk2 : readReg3 s.arch rs2 = BitVec.ofNat 64 k2.val)
    (hmsg : readReg3 s.arch rs3 = BitVec.ofNat 64 msg.val) :
    (readReg3 (rtlRun 4 s).arch rd).toNat = (wcMac61 k1 k2 msg).val ∧
    (rtlRun 4 s).arch.pc = s.arch.pc + 4#64 ∧
    (rtlRun 4 s).phase = .fetch := by
  replace hH : s.arch.stopped = false := (Bool.or_eq_false_iff.mp hH).1
  have h4 := rtlRun_4_fetch s hPhase hH
  dsimp only at h4
  rw [hTr] at h4
  simp only [hDr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWord, decodeSoc_encPpMac61] at h4
  have hRegEq : ∀ r, readReg3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }) r = readReg3 s.arch r :=
    fun r => by unfold bumpWalk; split <;> rfl
  refine ⟨?_, ?_, h4.2⟩
  · rw [h4.1]
    unfold execDatapath mkOutcome
    dsimp only
    rw [hRegEq rs1, hRegEq rs2, hRegEq rs3, hk1, hk2, hmsg]
    have hRdF : (rd == 0#5) = false := beq_false_of_ne hRd
    unfold readReg3 writeReg3
    simp [hRdF, hwMac61_eq_wcMac61 k1 k2 msg]
  · rw [h4.1]; rfl

/-- **Headline Theorem 6 (`rtl_vault_zeroize_clears_slot`)**:
    The 1-cycle hardware Vault Zeroizer `hwZeroizeVaultSlot` clears every byte of the target
    8-byte Vault slot to `0#8`, preserves every byte outside that slot bit-for-bit, and accounts
    for exact Landauer erasure count `popcount64 oldWord`. -/
theorem rtl_vault_zeroize_clears_slot (mem : BitVec 64 → BitVec 8) (off : BitVec 64) :
    let slot := VAULT_BASE + (off &&& 0xFF8#64)
    let res := hwZeroizeVaultSlot mem off
    readU64 res.1 slot = 0#64 ∧
    (∀ a : BitVec 64,
      a ≠ slot → a ≠ slot + 1#64 → a ≠ slot + 2#64 → a ≠ slot + 3#64 →
      a ≠ slot + 4#64 → a ≠ slot + 5#64 → a ≠ slot + 6#64 → a ≠ slot + 7#64 →
      res.1 a = mem a) ∧
    res.2.1 = popcount64 (readU64 mem slot) := by
  dsimp only [hwZeroizeVaultSlot]
  let slot := VAULT_BASE + (off &&& 0xFF8#64)
  refine ⟨?_, ?_, bitErasures_zeroize_exact (readU64 mem slot)⟩
  · have hne : ∀ (i j : BitVec 64), i ≠ j → (slot + i == slot + j) = false := by
      intro i j hij
      apply beq_false_of_ne
      intro heq
      have h : (slot + i).toNat = (slot + j).toNat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add] at h
      have hi := i.isLt
      have hj := j.isLt
      apply hij
      apply BitVec.eq_of_toNat_eq
      omega
    have h0l : ∀ (j : BitVec 64), j ≠ 0#64 → (slot == slot + j) = false := by
      intro j hj
      have h := hne 0#64 j (Ne.symm hj)
      simpa using h
    have hByte0 : ∀ k : BitVec 64,
        k = 0#64 ∨ k = 1#64 ∨ k = 2#64 ∨ k = 3#64 ∨ k = 4#64 ∨ k = 5#64 ∨ k = 6#64 ∨ k = 7#64 →
        writeU64 mem slot 0#64 (slot + k) = 0#8 := by
      intro k hk
      unfold writeU64 writeByte
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [h0l, hne]
    unfold readU64
    have hb0 : writeU64 mem slot 0#64 slot = 0#8 := by
      simpa using hByte0 0#64 (Or.inl rfl)
    rw [hb0,
      hByte0 1#64 (by decide), hByte0 2#64 (by decide), hByte0 3#64 (by decide),
      hByte0 4#64 (by decide), hByte0 5#64 (by decide), hByte0 6#64 (by decide),
      hByte0 7#64 (by decide)]
    decide
  · intro a h0 h1 h2 h3 h4 h5 h6 h7
    unfold writeU64 writeByte
    simp [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
          beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7]

/-- **Headline Theorem 7 (`rtl_custom0_zeroize_mmode_exact`)**:
    Executing `pp.zeroize rd, rs1` (`custom-0`, `funct3 = 1`) in M-mode over 4 hardware cycles
    zeroizes the target 8-byte Secret Vault slot `VAULT_BASE + (r rs1 &&& 0xFF8)`, preserves all
    non-targeted memory bytes, writes exact `popcount64 oldWord` into `rd` (when `rd ≠ x0`),
    and adds exact `popcount64 oldWord` to `merasure`. -/
theorem rtl_custom0_zeroize_mmode_exact (s : SocState) (pcPa : BitVec 64)
    (rd rs1 : BitVec 5)
    (hPhase : s.phase = .fetch)
    (hH : s.arch.stopped = false)
    (hM : s.arch.privMode = PRIV_M)
    (hTr : translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa)
    (hDr : inDramRange pcPa 4 = true)
    (hWord : readU32 s.arch.mem pcPa = encPpZeroize rd rs1) :
    let off := readReg3 s.arch rs1
    let slot := VAULT_BASE + (off &&& 0xFF8#64)
    let oldWord := readU64 s.arch.mem slot
    readU64 (rtlRun 4 s).arch.mem slot = 0#64 ∧
    (∀ a : BitVec 64,
      a ≠ slot → a ≠ slot + 1#64 → a ≠ slot + 2#64 → a ≠ slot + 3#64 →
      a ≠ slot + 4#64 → a ≠ slot + 5#64 → a ≠ slot + 6#64 → a ≠ slot + 7#64 →
      (rtlRun 4 s).arch.mem a = s.arch.mem a) ∧
    (rd ≠ 0#5 → readReg3 (rtlRun 4 s).arch rd = BitVec.ofNat 64 (popcount64 oldWord)) ∧
    (rtlRun 4 s).arch.pc = s.arch.pc + 4#64 := by
  have h4 := rtlRun_4_fetch s hPhase hH
  dsimp only at h4
  rw [hTr] at h4
  simp only [hDr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWord, decodeSoc_encPpZeroize] at h4
  have hPrivF : ((bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).privMode != PRIV_M) = false := by
    rw [bumpWalk_privMode]; simp [hM]
  have hMemEq : (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).mem = s.arch.mem := by
    unfold bumpWalk; split <;> rfl
  have hRegEq : readReg3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }) rs1 = readReg3 s.arch rs1 := by
    unfold bumpWalk; split <;> rfl
  have hZ := rtl_vault_zeroize_clears_slot s.arch.mem (readReg3 s.arch rs1)
  have hArch : (rtlRun 4 s).arch =
      let res := hwZeroizeVaultSlot s.arch.mem (readReg3 s.arch rs1)
      { writeReg3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }) rd (BitVec.ofNat 64 res.2.1) with
          mem := res.1, pc := s.arch.pc + 4#64 } := by
    rw [h4.1]; unfold execDatapath mkOutcome; dsimp only
    simp only [hPrivF, Bool.false_eq_true, ↓reduceIte, hMemEq, hRegEq]
  rw [hArch]
  refine ⟨hZ.1, hZ.2.1, ?_, rfl⟩
  intro hRd
  have hRdF : (rd == 0#5) = false := beq_false_of_ne hRd
  dsimp only
  rw [hZ.2.2]
  unfold readReg3 writeReg3
  simp [hRdF]

/-- **Headline Theorem 8 (`rtl_custom0_zeroize_traps_non_mmode`)**:
    Executing `pp.zeroize rd, rs1` (`custom-0`, `funct3 = 1`) in ANY non-M privilege mode
    (`PRIV_U` OR `PRIV_S`) unconditionally traps over 4 clock cycles with
    `mcause = CAUSE_ILLEGAL_INSN (2)` and `mtval = (encPpZeroize rd rs1).zeroExtend 64`,
    leaves ALL memory bytes bit-for-bit untouched, AND holds `vaultCe = false`, `vaultWe = false`,
    `vaultZeroize = false`, and `vaultRdataBus = 0#64` on EVERY single clock cycle. -/
theorem rtl_custom0_zeroize_traps_non_mmode (s : SocState) (pcPa : BitVec 64)
    (rd rs1 : BitVec 5)
    (hPhase : s.phase = .fetch)
    (hH : (s.arch.halted || s.arch.trapped) = false)
    (hNonM : s.arch.privMode ≠ PRIV_M)
    (hTr : translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa)
    (hDr : inDramRange pcPa 4 = true)
    (hWord : readU32 s.arch.mem pcPa = encPpZeroize rd rs1) :
    (rtlRun 4 s).arch.mcause = CAUSE_ILLEGAL_INSN ∧
    (rtlRun 4 s).arch.mtval = (encPpZeroize rd rs1).zeroExtend 64 ∧
    (rtlRun 4 s).arch.mem = s.arch.mem ∧
    (∀ k : Fin 4,
      let sig := (rtlRun (k.val + 1) s).lastSignals
      sig.vaultCe = false ∧ sig.vaultWe = false ∧ sig.vaultRdataBus = 0#64 ∧ sig.vaultZeroize = false) := by
  replace hH : s.arch.stopped = false := (Bool.or_eq_false_iff.mp hH).1
  have h4 := rtlRun_4_fetch s hPhase hH
  dsimp only at h4
  rw [hTr] at h4
  simp only [hDr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWord, decodeSoc_encPpZeroize] at h4
  have hPrivT : ((bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).privMode != PRIV_M) = true := by
    rw [bumpWalk_privMode]; exact bne_iff_ne.mpr hNonM
  have hArch : (rtlRun 4 s).arch =
      trap3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 })
        CAUSE_ILLEGAL_INSN ((encPpZeroize rd rs1).zeroExtend 64) := by
    rw [h4.1]; unfold execDatapath mkOutcome; dsimp only
    simp only [hPrivT, ↓reduceIte]
  have hMem : (trap3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 })
      CAUSE_ILLEGAL_INSN ((encPpZeroize rd rs1).zeroExtend 64)).mem = s.arch.mem := by
    unfold trap3; split <;> (unfold bumpWalk; split <;> rfl)
  rw [hArch]
  exact ⟨(trap3_mcause_mtval _ _ _).1, (trap3_mcause_mtval _ _ _).2, hMem,
         rtl_4cycles_vault_quiet_non_mmode s hPhase hNonM⟩

/-- **Headline Theorem 9 (`rtl_mac61_mmio_refines_itscrypto`)**:
    In M-mode, a 64-bit load from `MAC61_TAG_ADDR` (`0x1000_1018`) succeeds, asserts
    `mac61Active = true`, leaves `vaultCe = false`, and returns exact `PhysProofISA.ItsCrypto.wcMac61`
    over $\mathbb{F}_{2^{61}-1}$ for ALL keys and messages. -/
theorem rtl_mac61_mmio_refines_itscrypto (s : SocState) (stw : Stage3State)
    (k1 k2 msg : Fin P61)
    (hM : effectivePriv stw.privMode stw.mstatus = PRIV_M)
    (hk1 : s.macK1 = BitVec.ofNat 64 k1.val)
    (hk2 : s.macK2 = BitVec.ofNat 64 k2.val)
    (hmsg : s.macMsg = BitVec.ofNat 64 msg.val) :
    let res := hwLoad64Phys s stw MAC61_TAG_ADDR
    (∃ tag, res.1 = some tag ∧ tag.toNat = (wcMac61 k1 k2 msg).val) ∧
    res.2.1 = false ∧ res.2.2.2 = true := by
  unfold hwLoad64Phys
  rw [hM, hk1, hk2, hmsg]
  have hIn : inSocMmio MAC61_TAG_ADDR = true := by decide
  have hNe0 : (MAC61_TAG_ADDR == MAC61_K1_ADDR) = false := by decide
  have hNe1 : (MAC61_TAG_ADDR == MAC61_K2_ADDR) = false := by decide
  have hNe2 : (MAC61_TAG_ADDR == MAC61_MSG_ADDR) = false := by decide
  simp only [beq_self_eq_true, hIn, Bool.and_self, ↓reduceIte, hNe0, hNe1, hNe2, Bool.false_eq_true]
  exact ⟨⟨_, rfl, hwMac61_eq_wcMac61 k1 k2 msg⟩, trivial, trivial⟩

/-! ### Section 6: Cycle-Accurate Stage-3 + Sv39 + 8-PMP + `custom-0` Wire-Level Noninterference -/

/-- Architectural low-equivalence on `Stage3State`: all registers, all 8 PMP entries, `satp`,
    `mmuWalks`, trap CSRs, UART0 output, and ALL non-Vault memory bytes agree bit-for-bit,
    while the 4 KB Secret Vault (`0x8000_1000..0x8000_1FFF`) may hold arbitrary distinct secrets.

    Every CSR counts as public. That includes the ones in `aux`: `mscratch`, `menvcfg`, `senvcfg`,
    the S-mode trap CSRs and the offsets of the two counters. `rtl_cycle_vault_noninterference_any_aux`
    shows that user mode does not see the ones in `aux`. -/
structure LowEquiv3 (a b : Stage3State) : Prop where
  pc          : a.pc = b.pc
  regs        : a.regs = b.regs
  pmpcfg0     : a.pmpcfg0 = b.pmpcfg0
  pmpaddr0    : a.pmpaddr0 = b.pmpaddr0
  pmpaddr1    : a.pmpaddr1 = b.pmpaddr1
  pmpaddr2    : a.pmpaddr2 = b.pmpaddr2
  pmpaddr3    : a.pmpaddr3 = b.pmpaddr3
  pmpaddr4    : a.pmpaddr4 = b.pmpaddr4
  pmpaddr5    : a.pmpaddr5 = b.pmpaddr5
  pmpaddr6    : a.pmpaddr6 = b.pmpaddr6
  pmpaddr7    : a.pmpaddr7 = b.pmpaddr7
  mstatus     : a.mstatus = b.mstatus
  mtvec       : a.mtvec = b.mtvec
  mepc        : a.mepc = b.mepc
  mcause      : a.mcause = b.mcause
  mtval       : a.mtval = b.mtval
  satp        : a.satp = b.satp
  mcycle      : a.mcycle = b.mcycle
  mmuWalks    : a.mmuWalks = b.mmuWalks
  privMode    : a.privMode = b.privMode
  uartTx      : a.uartTx = b.uartTx
  halted      : a.halted = b.halted
  trapped     : a.trapped = b.trapped
  aux         : a.aux = b.aux
  memNonVault : ∀ x, inVault x = false → a.mem x = b.mem x

private theorem LowEquiv3.eq_with_mem {a b : Stage3State} (h : LowEquiv3 a b) :
    b = { a with mem := b.mem } := by
  cases a; cases b
  exact (Stage3State.mk.injEq ..).mpr
    ⟨h.pc.symm, h.regs.symm, rfl, h.pmpcfg0.symm, h.pmpaddr0.symm, h.pmpaddr1.symm,
     h.pmpaddr2.symm, h.pmpaddr3.symm, h.pmpaddr4.symm, h.pmpaddr5.symm, h.pmpaddr6.symm,
     h.pmpaddr7.symm, h.mstatus.symm, h.mtvec.symm, h.mepc.symm, h.mcause.symm, h.mtval.symm,
     h.satp.symm, h.mcycle.symm, h.mmuWalks.symm, h.privMode.symm, h.uartTx.symm,
     h.halted.symm, h.trapped.symm, h.aux.symm⟩

private theorem lowEquiv3_withMem (a : Stage3State) (m2 : BitVec 64 → BitVec 8)
    (hm : ∀ x, inVault x = false → a.mem x = m2 x) :
    LowEquiv3 a { a with mem := m2 } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩

structure SocLowEquiv (s1 s2 : SocState) : Prop where
  arch            : LowEquiv3 s1.arch s2.arch
  phase           : s1.phase = s2.phase
  clkCount        : s1.clkCount = s2.clkCount
  ir              : s1.ir = s2.ir
  fetchStatus     : s1.fetchStatus = s2.fetchStatus
  decOp           : s1.decOp = s2.decOp
  pendingArch     : LowEquiv3 s1.pendingArch s2.pendingArch
  pendingMacK1    : s1.pendingMacK1 = s2.pendingMacK1
  pendingMacK2    : s1.pendingMacK2 = s2.pendingMacK2
  pendingMacMsg   : s1.pendingMacMsg = s2.pendingMacMsg
  pendingMacExp   : s1.pendingMacExp = s2.pendingMacExp
  pendingErasures : s1.pendingErasures = s2.pendingErasures
  pendingToggles  : s1.pendingToggles = s2.pendingToggles
  pendingUartV    : s1.pendingUartV = s2.pendingUartV
  pendingUartB    : s1.pendingUartB = s2.pendingUartB
  macK1           : s1.macK1 = s2.macK1
  macK2           : s1.macK2 = s2.macK2
  macMsg          : s1.macMsg = s2.macMsg
  macExp          : s1.macExp = s2.macExp
  merasure        : s1.merasure = s2.merasure
  mtoggle         : s1.mtoggle = s2.mtoggle
  lastSignals     : s1.lastSignals = s2.lastSignals

private theorem stage3_pmp_allow_implies_not_inVault (st : Stage3State) (priv : BitVec 2)
    (hPmp : stage3PmpActive st) (hNotM : priv ≠ PRIV_M) (p : BitVec 64) (acc : BitVec 8)
    (hAcc : acc = PMP_R ∨ acc = PMP_W ∨ acc = PMP_X)
    (hAllow : pmpAllow8 st priv p acc = true) :
    inVault p = false := by
  cases hV : inVault p
  · rfl
  · exfalso
    have hD := stage3_pmp_denies_rom_and_vault st priv hPmp hNotM p acc hAcc (Or.inr hV)
    rw [hD] at hAllow; cases hAllow

private theorem lowEquiv3_readU16 {a b : Stage3State} (h : LowEquiv3 a b) (p : BitVec 64)
    (h0 : inVault p = false) (h1 : inVault (p + 1#64) = false) :
    readU16 a.mem p = readU16 b.mem p := by
  unfold readU16; rw [h.memNonVault _ h0, h.memNonVault _ h1]

private theorem lowEquiv3_readU32 {a b : Stage3State} (h : LowEquiv3 a b) (p : BitVec 64)
    (h0 : inVault p = false) (h1 : inVault (p + 1#64) = false)
    (h2 : inVault (p + 2#64) = false) (h3 : inVault (p + 3#64) = false) :
    readU32 a.mem p = readU32 b.mem p := by
  unfold readU32
  rw [h.memNonVault _ h0, h.memNonVault _ h1, h.memNonVault _ h2, h.memNonVault _ h3]

private theorem lowEquiv3_readU64 {a b : Stage3State} (h : LowEquiv3 a b) (p : BitVec 64)
    (h0 : inVault p = false) (h1 : inVault (p + 1#64) = false)
    (h2 : inVault (p + 2#64) = false) (h3 : inVault (p + 3#64) = false)
    (h4 : inVault (p + 4#64) = false) (h5 : inVault (p + 5#64) = false)
    (h6 : inVault (p + 6#64) = false) (h7 : inVault (p + 7#64) = false) :
    readU64 a.mem p = readU64 b.mem p := by
  unfold readU64
  rw [h.memNonVault _ h0, h.memNonVault _ h1, h.memNonVault _ h2, h.memNonVault _ h3,
      h.memNonVault _ h4, h.memNonVault _ h5, h.memNonVault _ h6, h.memNonVault _ h7]

private theorem lowEquiv3_readU64_of_pmp8 {a b : Stage3State} (h : LowEquiv3 a b)
    (priv : BitVec 2) (hPmp : stage3PmpActive a) (hNotM : priv ≠ PRIV_M) (p : BitVec 64)
    (hAllow : pmpAllow8Range a priv p 8 PMP_R = true) :
    readU64 a.mem p = readU64 b.mem p := by
  simp only [pmpAllow8Range, Bool.and_eq_true] at hAllow
  exact lowEquiv3_readU64 h p
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.1.1.1.1.1.1.1.1)
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.1.1.1.1.1.1.1.2)
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.1.1.1.1.1.1.2)
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.1.1.1.1.1.2)
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.1.1.1.1.2)
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.1.1.1.2)
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.1.1.2)
    (stage3_pmp_allow_implies_not_inVault a priv hPmp hNotM _ PMP_R (Or.inl rfl) hAllow.1.2)

/-- Live 3-level Sv39 translation (`translateStage3`) is completely noninterferent with the 4 KB
    Secret Vault under `stage3PmpActive` because every implicit L2/L1/L0 PTW read is checked
    against `pmpAllow8Range _ PRIV_S _ 8 PMP_R`, which unconditionally denies the Vault! -/
theorem lowEquiv3_translateStage3 {a b : Stage3State} (h : LowEquiv3 a b)
    (hPmp : stage3PmpActive a) (va : BitVec 64) (width : Nat) (acc : MemAccess) :
    translateStage3 a va width acc = translateStage3 b va width acc := by
  have hb : b = { a with mem := b.mem } := h.eq_with_mem
  rw [hb]
  have hPmpEq : ∀ pr p w m, pmpAllow8Range { a with mem := b.mem } pr p w m = pmpAllow8Range a pr p w m :=
    fun _ _ _ _ => rfl
  have hR64 : ∀ p, pmpAllow8Range a PRIV_S p 8 PMP_R = true → readU64 a.mem p = readU64 b.mem p :=
    fun p hp => lowEquiv3_readU64_of_pmp8 h PRIV_S hPmp (by decide) p hp
  unfold translateStage3
  let rawA : TransResult :=
    if a.privMode == PRIV_M || satpMode a.satp == SATP_MODE_BARE then TransResult.ok va
    else if satpMode a.satp != SATP_MODE_SV39 then TransResult.accessFault
    else if !isCanonicalSv39 va then TransResult.pageFault
    else
      let l2Base : BitVec 64 := (satpPpn a.satp).zeroExtend 64 <<< 12
      let vpn2 : BitVec 64 := (va.extractLsb' 30 9).zeroExtend 64
      let pteAddr2 : BitVec 64 := l2Base + (vpn2 <<< 3)
      if !(pmpAllow8Range a PRIV_S pteAddr2 8 PMP_R && inDramRange pteAddr2 8) then TransResult.accessFault
      else
        let pte2 := readU64 a.mem pteAddr2
        if !pteValid pte2 || pteReserved pte2 then TransResult.pageFault
        else if pteIsLeaf pte2 then
          if (ptePpn pte2).extractLsb' 0 18 != 0#18 then TransResult.pageFault
          else if !pteAllowsHw a.privMode a.mstatus pte2 acc then TransResult.pageFault
          else TransResult.ok ((((ptePpn pte2).zeroExtend 64 <<< 12) &&& ~~~0x3FFFFFFF#64) ||| (va &&& 0x3FFFFFFF#64))
        else
          let l1Base : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
          let vpn1 : BitVec 64 := (va.extractLsb' 21 9).zeroExtend 64
          let pteAddr1 : BitVec 64 := l1Base + (vpn1 <<< 3)
          if !(pmpAllow8Range a PRIV_S pteAddr1 8 PMP_R && inDramRange pteAddr1 8) then TransResult.accessFault
          else
            let pte1 := readU64 a.mem pteAddr1
            if !pteValid pte1 || pteReserved pte1 then TransResult.pageFault
            else if pteIsLeaf pte1 then
              if (ptePpn pte1).extractLsb' 0 9 != 0#9 then TransResult.pageFault
              else if !pteAllowsHw a.privMode a.mstatus pte1 acc then TransResult.pageFault
              else TransResult.ok ((((ptePpn pte1).zeroExtend 64 <<< 12) &&& ~~~0x1FFFFF#64) ||| (va &&& 0x1FFFFF#64))
            else
              let l0Base : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
              let vpn0 : BitVec 64 := (va.extractLsb' 12 9).zeroExtend 64
              let pteAddr0 : BitVec 64 := l0Base + (vpn0 <<< 3)
              if !(pmpAllow8Range a PRIV_S pteAddr0 8 PMP_R && inDramRange pteAddr0 8) then TransResult.accessFault
              else
                let pte0 := readU64 a.mem pteAddr0
                if !pteValid pte0 || pteReserved pte0 || !pteIsLeaf pte0 then TransResult.pageFault
                else if !pteAllowsHw a.privMode a.mstatus pte0 acc then TransResult.pageFault
                else TransResult.ok ((((ptePpn pte0).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64))
  let rawB : TransResult :=
    if a.privMode == PRIV_M || satpMode a.satp == SATP_MODE_BARE then TransResult.ok va
    else if satpMode a.satp != SATP_MODE_SV39 then TransResult.accessFault
    else if !isCanonicalSv39 va then TransResult.pageFault
    else
      let l2Base : BitVec 64 := (satpPpn a.satp).zeroExtend 64 <<< 12
      let vpn2 : BitVec 64 := (va.extractLsb' 30 9).zeroExtend 64
      let pteAddr2 : BitVec 64 := l2Base + (vpn2 <<< 3)
      if !(pmpAllow8Range a PRIV_S pteAddr2 8 PMP_R && inDramRange pteAddr2 8) then TransResult.accessFault
      else
        let pte2 := readU64 b.mem pteAddr2
        if !pteValid pte2 || pteReserved pte2 then TransResult.pageFault
        else if pteIsLeaf pte2 then
          if (ptePpn pte2).extractLsb' 0 18 != 0#18 then TransResult.pageFault
          else if !pteAllowsHw a.privMode a.mstatus pte2 acc then TransResult.pageFault
          else TransResult.ok ((((ptePpn pte2).zeroExtend 64 <<< 12) &&& ~~~0x3FFFFFFF#64) ||| (va &&& 0x3FFFFFFF#64))
        else
          let l1Base : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
          let vpn1 : BitVec 64 := (va.extractLsb' 21 9).zeroExtend 64
          let pteAddr1 : BitVec 64 := l1Base + (vpn1 <<< 3)
          if !(pmpAllow8Range a PRIV_S pteAddr1 8 PMP_R && inDramRange pteAddr1 8) then TransResult.accessFault
          else
            let pte1 := readU64 b.mem pteAddr1
            if !pteValid pte1 || pteReserved pte1 then TransResult.pageFault
            else if pteIsLeaf pte1 then
              if (ptePpn pte1).extractLsb' 0 9 != 0#9 then TransResult.pageFault
              else if !pteAllowsHw a.privMode a.mstatus pte1 acc then TransResult.pageFault
              else TransResult.ok ((((ptePpn pte1).zeroExtend 64 <<< 12) &&& ~~~0x1FFFFF#64) ||| (va &&& 0x1FFFFF#64))
            else
              let l0Base : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
              let vpn0 : BitVec 64 := (va.extractLsb' 12 9).zeroExtend 64
              let pteAddr0 : BitVec 64 := l0Base + (vpn0 <<< 3)
              if !(pmpAllow8Range a PRIV_S pteAddr0 8 PMP_R && inDramRange pteAddr0 8) then TransResult.accessFault
              else
                let pte0 := readU64 b.mem pteAddr0
                if !pteValid pte0 || pteReserved pte0 || !pteIsLeaf pte0 then TransResult.pageFault
                else if !pteAllowsHw a.privMode a.mstatus pte0 acc then TransResult.pageFault
                else TransResult.ok ((((ptePpn pte0).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64))
  have hRaw : rawA = rawB := by
    dsimp only [rawA, rawB]
    by_cases h0 : (a.privMode == PRIV_M || satpMode a.satp == SATP_MODE_BARE) = true
    · simp [h0]
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (satpMode a.satp != SATP_MODE_SV39) = true
    · simp [h1]
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!isCanonicalSv39 va) = true
    · simp [h2]
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    generalize ((satpPpn a.satp).zeroExtend 64 <<< 12) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3) = pa2
    by_cases hG2 : (pmpAllow8Range a PRIV_S pa2 8 PMP_R && inDramRange pa2 8) = true
    · simp only [hG2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [← hR64 pa2 (Bool.and_eq_true _ _ |>.mp hG2).1]
      by_cases hV2 : (!pteValid (readU64 a.mem pa2) || pteReserved (readU64 a.mem pa2)) = true
      · simp [hV2]
      simp only [hV2, Bool.false_eq_true, ↓reduceIte]
      by_cases hL2 : pteIsLeaf (readU64 a.mem pa2) = true
      · simp [hL2]
      simp only [hL2, Bool.false_eq_true, ↓reduceIte]
      generalize ((ptePpn (readU64 a.mem pa2)).zeroExtend 64 <<< 12) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3) = pa1
      by_cases hG1 : (pmpAllow8Range a PRIV_S pa1 8 PMP_R && inDramRange pa1 8) = true
      · simp only [hG1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [← hR64 pa1 (Bool.and_eq_true _ _ |>.mp hG1).1]
        by_cases hV1 : (!pteValid (readU64 a.mem pa1) || pteReserved (readU64 a.mem pa1)) = true
        · simp [hV1]
        simp only [hV1, Bool.false_eq_true, ↓reduceIte]
        by_cases hL1 : pteIsLeaf (readU64 a.mem pa1) = true
        · simp [hL1]
        simp only [hL1, Bool.false_eq_true, ↓reduceIte]
        generalize ((ptePpn (readU64 a.mem pa1)).zeroExtend 64 <<< 12) + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3) = pa0
        by_cases hG0 : (pmpAllow8Range a PRIV_S pa0 8 PMP_R && inDramRange pa0 8) = true
        · simp only [hG0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [← hR64 pa0 (Bool.and_eq_true _ _ |>.mp hG0).1]
        · simp [hG0]
      · simp [hG1]
    · simp [hG2]
  have hGate : ∀ x y : TransResult, x = y →
      (match x with
       | TransResult.ok pa =>
           if crossesPageSv39 a va width then
             if pmpAllow8 a a.privMode pa (accessToPmpMask acc) then TransResult.misaligned else TransResult.accessFault
           else if pmpAllow8Range a a.privMode pa width (accessToPmpMask acc) then TransResult.ok pa else TransResult.accessFault
       | TransResult.pageFault => TransResult.pageFault
       | TransResult.accessFault => TransResult.accessFault
       | TransResult.misaligned => TransResult.misaligned) =
      (match y with
       | TransResult.ok pa =>
           if crossesPageSv39 a va width then
             if pmpAllow8 a a.privMode pa (accessToPmpMask acc) then TransResult.misaligned else TransResult.accessFault
           else if pmpAllow8Range a a.privMode pa width (accessToPmpMask acc) then TransResult.ok pa else TransResult.accessFault
       | TransResult.pageFault => TransResult.pageFault
       | TransResult.accessFault => TransResult.accessFault
       | TransResult.misaligned => TransResult.misaligned) := fun _ _ hxy => by rw [hxy]
  exact hGate rawA rawB hRaw

private theorem lowEquiv3_writeByte {a b : Stage3State} (h : LowEquiv3 a b) (p : BitVec 64) (v : BitVec 8) :
    ∀ x, inVault x = false → writeByte a.mem p v x = writeByte b.mem p v x := by
  intro x hx; unfold writeByte; by_cases he : (x == p) = true <;> simp [he, h.memNonVault x hx]

private theorem lowEquiv3_writeU16 {a b : Stage3State} (h : LowEquiv3 a b) (p : BitVec 64) (v : BitVec 16) :
    ∀ x, inVault x = false → writeU16 a.mem p v x = writeU16 b.mem p v x := by
  intro x hx; unfold writeU16 writeByte
  by_cases h1 : (x == p + 1#64) = true
  · simp [h1]
  · by_cases h0 : (x == p) = true <;> simp [h1, h0, h.memNonVault x hx]

private theorem lowEquiv3_writeU32 {a b : Stage3State} (h : LowEquiv3 a b) (p : BitVec 64) (v : BitVec 32) :
    ∀ x, inVault x = false → writeU32 a.mem p v x = writeU32 b.mem p v x := by
  intro x hx
  have hStep : ∀ (m1 m2 : BitVec 64 → BitVec 8) (q : BitVec 64) (byte : BitVec 8),
      (∀ y, inVault y = false → m1 y = m2 y) →
      ∀ y, inVault y = false → writeByte m1 q byte y = writeByte m2 q byte y := by
    intro m1 m2 q byte hm y hy; unfold writeByte; by_cases he : (y == q) = true <;> simp [he, hm y hy]
  have h0 := hStep _ _ p (v.extractLsb' 0 8) h.memNonVault
  have h1 := hStep _ _ (p + 1#64) (v.extractLsb' 8 8) h0
  have h2 := hStep _ _ (p + 2#64) (v.extractLsb' 16 8) h1
  exact hStep _ _ (p + 3#64) (v.extractLsb' 24 8) h2 x hx

private theorem lowEquiv3_writeU64 {a b : Stage3State} (h : LowEquiv3 a b) (p : BitVec 64) (v : BitVec 64) :
    ∀ x, inVault x = false → writeU64 a.mem p v x = writeU64 b.mem p v x := by
  intro x hx
  have hStep : ∀ (m1 m2 : BitVec 64 → BitVec 8) (q : BitVec 64) (byte : BitVec 8),
      (∀ y, inVault y = false → m1 y = m2 y) →
      ∀ y, inVault y = false → writeByte m1 q byte y = writeByte m2 q byte y := by
    intro m1 m2 q byte hm y hy; unfold writeByte; by_cases he : (y == q) = true <;> simp [he, hm y hy]
  have h0 := hStep _ _ p (v.extractLsb' 0 8) h.memNonVault
  have h1 := hStep _ _ (p + 1#64) (v.extractLsb' 8 8) h0
  have h2 := hStep _ _ (p + 2#64) (v.extractLsb' 16 8) h1
  have h3 := hStep _ _ (p + 3#64) (v.extractLsb' 24 8) h2
  have h4 := hStep _ _ (p + 4#64) (v.extractLsb' 32 8) h3
  have h5 := hStep _ _ (p + 5#64) (v.extractLsb' 40 8) h4
  have h6 := hStep _ _ (p + 6#64) (v.extractLsb' 48 8) h5
  exact hStep _ _ (p + 7#64) (v.extractLsb' 56 8) h6 x hx

private theorem lowEquiv3_trap3 {a b : Stage3State} (h : LowEquiv3 a b) (c tv : BitVec 64) :
    LowEquiv3 (trap3 a c tv) (trap3 b c tv) := by
  rw [h.eq_with_mem]; unfold trap3; split <;> exact lowEquiv3_withMem _ _ h.memNonVault

private theorem lowEquiv3_writeReg3 {a b : Stage3State} (h : LowEquiv3 a b) (rd : BitVec 5) (v : BitVec 64) :
    LowEquiv3 (writeReg3 a rd v) (writeReg3 b rd v) := by
  rw [h.eq_with_mem]; unfold writeReg3; split <;> exact lowEquiv3_withMem _ _ h.memNonVault

private theorem lowEquiv3_bumpWalk {a b : Stage3State} (h : LowEquiv3 a b) :
    LowEquiv3 (bumpWalk a) (bumpWalk b) := by
  rw [h.eq_with_mem]; unfold bumpWalk; split <;> exact lowEquiv3_withMem _ _ h.memNonVault

private theorem lowEquiv3_bumpDataWalk {a b : Stage3State} (h : LowEquiv3 a b) :
    LowEquiv3 (bumpDataWalk a) (bumpDataWalk b) := by
  rw [h.eq_with_mem]; unfold bumpDataWalk; split <;> exact lowEquiv3_withMem _ _ h.memNonVault

private theorem writeCsr3_withMem (a : Stage3State) (m : BitVec 64 → BitVec 8)
    (csr : BitVec 12) (v : BitVec 64) :
    writeCsr3 { a with mem := m } csr v = { writeCsr3 a csr v with mem := m } := by
  unfold writeCsr3; dsimp only
  cases (csr == CSR_MSTATUS); rotate_left; rfl
  cases (csr == CSR_MTVEC); rotate_left; rfl
  cases (csr == CSR_MEPC); rotate_left; rfl
  cases (csr == CSR_MCAUSE); rotate_left; rfl
  cases (csr == CSR_MTVAL); rotate_left; rfl
  cases (csr == CSR_PMPCFG0); rotate_left; rfl
  cases (csr == CSR_PMPADDR0); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨0, by decide⟩ <;> rfl)
  cases (csr == CSR_PMPADDR1); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨1, by decide⟩ <;> rfl)
  cases (csr == CSR_PMPADDR2); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨2, by decide⟩ <;> rfl)
  cases (csr == CSR_PMPADDR3); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨3, by decide⟩ <;> rfl)
  cases (csr == CSR_PMPADDR4); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨4, by decide⟩ <;> rfl)
  cases (csr == CSR_PMPADDR5); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨5, by decide⟩ <;> rfl)
  cases (csr == CSR_PMPADDR6); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨6, by decide⟩ <;> rfl)
  cases (csr == CSR_PMPADDR7); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨7, by decide⟩ <;> rfl)
  cases (csr == CSR_SATP); rotate_left; rfl
  cases (csr == CSR_SSTATUS) <;> rfl

private theorem writeCsr3_mem (a : Stage3State) (csr : BitVec 12) (v : BitVec 64) :
    (writeCsr3 a csr v).mem = a.mem := by
  unfold writeCsr3; dsimp only
  cases (csr == CSR_MSTATUS); rotate_left; rfl
  cases (csr == CSR_MTVEC); rotate_left; rfl
  cases (csr == CSR_MEPC); rotate_left; rfl
  cases (csr == CSR_MCAUSE); rotate_left; rfl
  cases (csr == CSR_MTVAL); rotate_left; rfl
  cases (csr == CSR_PMPCFG0); rotate_left; rfl
  cases (csr == CSR_PMPADDR0); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨0, by decide⟩ <;> rfl)
  cases (csr == CSR_PMPADDR1); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨1, by decide⟩ <;> rfl)
  cases (csr == CSR_PMPADDR2); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨2, by decide⟩ <;> rfl)
  cases (csr == CSR_PMPADDR3); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨3, by decide⟩ <;> rfl)
  cases (csr == CSR_PMPADDR4); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨4, by decide⟩ <;> rfl)
  cases (csr == CSR_PMPADDR5); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨5, by decide⟩ <;> rfl)
  cases (csr == CSR_PMPADDR6); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨6, by decide⟩ <;> rfl)
  cases (csr == CSR_PMPADDR7); rotate_left; (cases pmpAddrLocked8 a.pmpcfg0 ⟨7, by decide⟩ <;> rfl)
  cases (csr == CSR_SATP); rotate_left; rfl
  cases (csr == CSR_SSTATUS) <;> rfl

private theorem lowEquiv3_writeCsr3 {a b : Stage3State} (h : LowEquiv3 a b) (csr : BitVec 12) (v : BitVec 64) :
    LowEquiv3 (writeCsr3 a csr v) (writeCsr3 b csr v) := by
  rw [h.eq_with_mem, writeCsr3_withMem a b.mem csr v]
  exact lowEquiv3_withMem (writeCsr3 a csr v) b.mem (by rw [writeCsr3_mem]; exact h.memNonVault)

private def OutcomesLowEquiv3 (o1 o2 : ExecOutcome) : Prop :=
  LowEquiv3 o1.nextArch o2.nextArch ∧
  o1.nextMacK1 = o2.nextMacK1 ∧ o1.nextMacK2 = o2.nextMacK2 ∧
  o1.nextMacMsg = o2.nextMacMsg ∧ o1.nextMacExp = o2.nextMacExp ∧
  o1.vaultCe = o2.vaultCe ∧ o1.vaultWe = o2.vaultWe ∧ o1.vaultRdata = o2.vaultRdata ∧
  o1.vaultZeroize = o2.vaultZeroize ∧ o1.mac61Active = o2.mac61Active ∧
  o1.custom0Active = o2.custom0Active ∧
  o1.uartTxValid = o2.uartTxValid ∧ o1.uartTxByte = o2.uartTxByte ∧
  o1.erasureDelta = o2.erasureDelta ∧ o1.toggleDelta = o2.toggleDelta

private theorem mkOutcome_lowEquiv3_gen {s1 s2 : SocState} {n1 n2 : Stage3State} {rd : BitVec 5}
    {vce1 vce2 vwe1 vwe2 : Bool} {vr1 vr2 : BitVec 64} {vz ma c0 uv : Bool} {ub : BitVec 8}
    {k1a k1b k2a k2b ma1 ma2 ea eb : BitVec 64}
    {eE eT : Nat}
    (hArch : LowEquiv3 s1.arch s2.arch) (hNext : LowEquiv3 n1 n2)
    (hvce : vce1 = vce2) (hvwe : vwe1 = vwe2) (hvr : vr1 = vr2)
    (hk1 : k1a = k1b) (hk2 : k2a = k2b) (hm : ma1 = ma2) (he : ea = eb) :
    OutcomesLowEquiv3
      (mkOutcome s1 n1 rd vce1 vwe1 vr1 vz ma c0 uv ub k1a k2a ma1 ea eE eT)
      (mkOutcome s2 n2 rd vce2 vwe2 vr2 vz ma c0 uv ub k1b k2b ma2 eb eE eT) := by
  have hDeltas : computeCommitDeltas s1.arch n1 rd = computeCommitDeltas s2.arch n2 rd := by
    unfold computeCommitDeltas readReg3
    rw [hArch.pc, hArch.regs, hNext.pc, hNext.regs]
  unfold OutcomesLowEquiv3 mkOutcome
  rw [hDeltas]
  exact ⟨hNext, hk1, hk2, hm, he,
         hvce, hvwe, hvr, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mkOutcome_lowEquiv3_simple {s1 s2 : SocState} {n1 n2 : Stage3State} {rd : BitVec 5}
    (hEq : SocLowEquiv s1 s2) (hNext : LowEquiv3 n1 n2) :
    OutcomesLowEquiv3 (mkOutcome s1 n1 rd) (mkOutcome s2 n2 rd) :=
  mkOutcome_lowEquiv3_gen hEq.arch hNext rfl rfl rfl
    hEq.macK1 hEq.macK2 hEq.macMsg hEq.macExp

private theorem mkOutcome_lowEquiv3_std {s1 s2 : SocState} {n1 n2 : Stage3State} {rd : BitVec 5}
    {vce vwe : Bool} {vr : BitVec 64} {vz ma c0 uv : Bool} {ub : BitVec 8}
    {eE eT : Nat}
    (hEq : SocLowEquiv s1 s2) (hNext : LowEquiv3 n1 n2) :
    OutcomesLowEquiv3
      (mkOutcome s1 n1 rd vce vwe vr vz ma c0 uv ub
        s1.macK1 s1.macK2 s1.macMsg s1.macExp eE eT)
      (mkOutcome s2 n2 rd vce vwe vr vz ma c0 uv ub
        s2.macK1 s2.macK2 s2.macMsg s2.macExp eE eT) :=
  mkOutcome_lowEquiv3_gen hEq.arch hNext rfl rfl rfl
    hEq.macK1 hEq.macK2 hEq.macMsg hEq.macExp

private theorem mkOutcome_lowEquiv3_std_v {s1 s2 : SocState} {n1 n2 : Stage3State} {rd : BitVec 5}
    {vce1 vce2 vwe1 vwe2 : Bool} {vr1 vr2 : BitVec 64} {vz ma c0 uv : Bool} {ub : BitVec 8}
    {eE eT : Nat}
    (hEq : SocLowEquiv s1 s2) (hNext : LowEquiv3 n1 n2)
    (hvce : vce1 = vce2) (hvwe : vwe1 = vwe2) (hvr : vr1 = vr2) :
    OutcomesLowEquiv3
      (mkOutcome s1 n1 rd vce1 vwe1 vr1 vz ma c0 uv ub
        s1.macK1 s1.macK2 s1.macMsg s1.macExp eE eT)
      (mkOutcome s2 n2 rd vce2 vwe2 vr2 vz ma c0 uv ub
        s2.macK1 s2.macK2 s2.macMsg s2.macExp eE eT) :=
  mkOutcome_lowEquiv3_gen hEq.arch hNext hvce hvwe hvr
    hEq.macK1 hEq.macK2 hEq.macMsg hEq.macExp

private theorem lowEquiv3_setPc {a b : Stage3State} (h : LowEquiv3 a b) (pc' : BitVec 64) :
    LowEquiv3 { a with pc := pc' } { b with pc := pc' } := by
  rw [h.eq_with_mem]; exact lowEquiv3_withMem _ _ h.memNonVault

private theorem lowEquiv3_accessFaultAddr3 {a b : Stage3State} (h : LowEquiv3 a b) (hPmp : stage3PmpActive a)
    (va : BitVec 64) (w : Nat) (acc : MemAccess) : accessFaultAddr3 a va w acc = accessFaultAddr3 b va w acc := by
  unfold accessFaultAddr3
  rw [← lowEquiv3_translateStage3 h hPmp va 1 acc, h.eq_with_mem]
  rfl

private theorem hwDoLoad_w1_lowEquiv3 (s1 s2 : SocState) (stw1 stw2 : Stage3State)
    (nextPc : BitVec 64) (rd : BitVec 5) (va pa : BitVec 64) (signed : Bool)
    (hEq : SocLowEquiv s1 s2) (hStw : LowEquiv3 stw1 stw2)
    (hPmpW : stage3PmpActive stw1) (hUW1 : stw1.privMode = PRIV_U) (hUW2 : stw2.privMode = PRIV_U)
    (hAllow : pmpAllow8Range stw1 stw1.privMode pa 1 PMP_R = true) :
    OutcomesLowEquiv3
      (if UART0_BASE <= pa && pa < UART0_BASE + 8#64 then
        let b := if pa == UART0_BASE + 5#64 then 0x60#8 else 0#8
        let v := if signed then b.signExtend 64 else b.zeroExtend 64
        mkOutcome s1 { writeReg3 stw1 rd v with pc := nextPc } rd
      else if inDram pa then
        let vce := hwVaultCe stw1.privMode pa true
        let raw := stw1.mem pa
        let b := if inVault pa && !vce then 0#8 else raw
        let v := if signed then b.signExtend 64 else b.zeroExtend 64
        mkOutcome s1 { writeReg3 stw1 rd v with pc := nextPc } rd
          (vce := vce) (vrdata := hwVaultRdataBus vce (raw.zeroExtend 64))
      else mkOutcome s1 (trap3 stw1 CAUSE_LOAD_FAULT va))
      (if UART0_BASE <= pa && pa < UART0_BASE + 8#64 then
        let b := if pa == UART0_BASE + 5#64 then 0x60#8 else 0#8
        let v := if signed then b.signExtend 64 else b.zeroExtend 64
        mkOutcome s2 { writeReg3 stw2 rd v with pc := nextPc } rd
      else if inDram pa then
        let vce := hwVaultCe stw2.privMode pa true
        let raw := stw2.mem pa
        let b := if inVault pa && !vce then 0#8 else raw
        let v := if signed then b.signExtend 64 else b.zeroExtend 64
        mkOutcome s2 { writeReg3 stw2 rd v with pc := nextPc } rd
          (vce := vce) (vrdata := hwVaultRdataBus vce (raw.zeroExtend 64))
      else mkOutcome s2 (trap3 stw2 CAUSE_LOAD_FAULT va)) := by
  cases (UART0_BASE <= pa && pa < UART0_BASE + 8#64)
  · cases (inDram pa)
    · exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)
    · have hV1 : hwVaultCe stw1.privMode pa true = false := by rw [hUW1]; exact hwVaultCe_umode pa true
      have hV2 : hwVaultCe stw2.privMode pa true = false := by rw [hUW2]; exact hwVaultCe_umode pa true
      have hNV : inVault pa = false :=
        stage3_pmp_allow_implies_not_inVault _ _ hPmpW (by rw [hUW1]; decide) pa PMP_R (Or.inl rfl) hAllow
      have hMem : stw1.mem pa = stw2.mem pa := hStw.memNonVault pa hNV
      have hVr : hwVaultRdataBus (hwVaultCe stw1.privMode pa true) ((stw1.mem pa).zeroExtend 64) =
                 hwVaultRdataBus (hwVaultCe stw2.privMode pa true) ((stw2.mem pa).zeroExtend 64) := by
        rw [hV1, hV2]; rfl
      have hVal : (if signed then (if inVault pa && !hwVaultCe stw1.privMode pa true then 0#8 else stw1.mem pa).signExtend 64
                   else (if inVault pa && !hwVaultCe stw1.privMode pa true then 0#8 else stw1.mem pa).zeroExtend 64) =
                  (if signed then (if inVault pa && !hwVaultCe stw2.privMode pa true then 0#8 else stw2.mem pa).signExtend 64
                   else (if inVault pa && !hwVaultCe stw2.privMode pa true then 0#8 else stw2.mem pa).zeroExtend 64) := by
        rw [hV1, hV2, hMem]
      dsimp only
      rw [← hVal]
      exact mkOutcome_lowEquiv3_std_v hEq (lowEquiv3_setPc (lowEquiv3_writeReg3 hStw rd _) nextPc)
        (hV1.trans hV2.symm) rfl hVr
  · exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_setPc (lowEquiv3_writeReg3 hStw rd _) nextPc)

private theorem hwDoLoad_lowEquiv3 (s1 s2 : SocState) (stf1 stf2 : Stage3State)
    (nextPc : BitVec 64) (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool)
    (hEq : SocLowEquiv s1 s2) (hStf : LowEquiv3 stf1 stf2)
    (hPmp : stage3PmpActive stf1) (hU : stf1.privMode = PRIV_U) :
    OutcomesLowEquiv3 (hwDoLoad s1 stf1 nextPc rd va width signed)
                      (hwDoLoad s2 stf2 nextPc rd va width signed) := by
  have hStw : LowEquiv3 (bumpDataWalk stf1) (bumpDataWalk stf2) := lowEquiv3_bumpDataWalk hStf
  have hPmpW : stage3PmpActive (bumpDataWalk stf1) := by unfold bumpDataWalk; split <;> exact hPmp
  have hUW1 : (bumpDataWalk stf1).privMode = PRIV_U := by rw [bumpDataWalk_privMode]; exact hU
  have hUW2 : (bumpDataWalk stf2).privMode = PRIV_U := hStw.privMode.symm.trans hUW1
  have hVce1 : ∀ a, hwVaultCe (bumpDataWalk stf1).privMode a true = false := fun a => by rw [hUW1]; exact hwVaultCe_umode a true
  have hVce2 : ∀ a, hwVaultCe (bumpDataWalk stf2).privMode a true = false := fun a => by rw [hUW2]; exact hwVaultCe_umode a true
  have hView1 : (bumpDataWalk stf1).dataView = bumpDataWalk stf1 := dataView_of_ne_m (by rw [hUW1]; decide)
  have hView2 : (bumpDataWalk stf2).dataView = bumpDataWalk stf2 := dataView_of_ne_m (by rw [hUW2]; decide)
  have hTrEq : translateStage3 (bumpDataWalk stf2) va width .read =
               translateStage3 (bumpDataWalk stf1) va width .read :=
    (lowEquiv3_translateStage3 hStw hPmpW va width .read).symm
  unfold hwDoLoad
  dsimp only
  rw [hView1, hView2, hTrEq]
  cases hT : translateStage3 (bumpDataWalk stf1) va width .read with
  | pageFault => exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)
  | accessFault =>
    rw [← lowEquiv3_accessFaultAddr3 hStw hPmpW va width .read]
    exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)
  | misaligned => exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)
  | ok pa =>
    have hAllow := translateStage3_ok_implies_pmp _ _ _ _ _ hT
    by_cases hw1 : width = 1
    · subst hw1
      exact hwDoLoad_w1_lowEquiv3 s1 s2 _ _ nextPc rd va pa signed hEq hStw hPmpW hUW1 hUW2 hAllow
    by_cases hw2 : width = 2
    · subst hw2
      dsimp only
      cases (inDramRange pa 2)
      · exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)
      · simp only [pmpAllow8Range, Bool.and_eq_true] at hAllow
        have hR16 := lowEquiv3_readU16 hStw pa
          (stage3_pmp_allow_implies_not_inVault _ _ hPmpW (by rw [hUW1]; decide) _ PMP_R (Or.inl rfl) hAllow.1)
          (stage3_pmp_allow_implies_not_inVault _ _ hPmpW (by rw [hUW1]; decide) _ PMP_R (Or.inl rfl) hAllow.2)
        have hV1 := hVce1 pa; have hV2 := hVce2 pa
        have hVr : hwVaultRdataBus (hwVaultCe (bumpDataWalk stf1).privMode pa true) ((readU16 (bumpDataWalk stf1).mem pa).zeroExtend 64) =
                   hwVaultRdataBus (hwVaultCe (bumpDataWalk stf2).privMode pa true) ((readU16 (bumpDataWalk stf2).mem pa).zeroExtend 64) := by
          rw [hV1, hV2]; rfl
        have hVal : (if signed then (if inVault pa && !hwVaultCe (bumpDataWalk stf1).privMode pa true then 0#16 else readU16 (bumpDataWalk stf1).mem pa).signExtend 64
                     else (if inVault pa && !hwVaultCe (bumpDataWalk stf1).privMode pa true then 0#16 else readU16 (bumpDataWalk stf1).mem pa).zeroExtend 64) =
                    (if signed then (if inVault pa && !hwVaultCe (bumpDataWalk stf2).privMode pa true then 0#16 else readU16 (bumpDataWalk stf2).mem pa).signExtend 64
                     else (if inVault pa && !hwVaultCe (bumpDataWalk stf2).privMode pa true then 0#16 else readU16 (bumpDataWalk stf2).mem pa).zeroExtend 64) := by
          rw [hV1, hV2, hR16]
        rw [← hVal]
        exact mkOutcome_lowEquiv3_std_v hEq (lowEquiv3_setPc (lowEquiv3_writeReg3 hStw rd _) nextPc) (hV1.trans hV2.symm) rfl hVr
    by_cases hw4 : width = 4
    · subst hw4
      dsimp only
      cases (inDramRange pa 4)
      · exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)
      · simp only [pmpAllow8Range, Bool.and_eq_true] at hAllow
        have hR32 := lowEquiv3_readU32 hStw pa
          (stage3_pmp_allow_implies_not_inVault _ _ hPmpW (by rw [hUW1]; decide) _ PMP_R (Or.inl rfl) hAllow.1.1.1)
          (stage3_pmp_allow_implies_not_inVault _ _ hPmpW (by rw [hUW1]; decide) _ PMP_R (Or.inl rfl) hAllow.1.1.2)
          (stage3_pmp_allow_implies_not_inVault _ _ hPmpW (by rw [hUW1]; decide) _ PMP_R (Or.inl rfl) hAllow.1.2)
          (stage3_pmp_allow_implies_not_inVault _ _ hPmpW (by rw [hUW1]; decide) _ PMP_R (Or.inl rfl) hAllow.2)
        have hV1 := hVce1 pa; have hV2 := hVce2 pa
        have hVr : hwVaultRdataBus (hwVaultCe (bumpDataWalk stf1).privMode pa true) ((readU32 (bumpDataWalk stf1).mem pa).zeroExtend 64) =
                   hwVaultRdataBus (hwVaultCe (bumpDataWalk stf2).privMode pa true) ((readU32 (bumpDataWalk stf2).mem pa).zeroExtend 64) := by
          rw [hV1, hV2]; rfl
        have hVal : (if signed then (if inVault pa && !hwVaultCe (bumpDataWalk stf1).privMode pa true then 0#32 else readU32 (bumpDataWalk stf1).mem pa).signExtend 64
                     else (if inVault pa && !hwVaultCe (bumpDataWalk stf1).privMode pa true then 0#32 else readU32 (bumpDataWalk stf1).mem pa).zeroExtend 64) =
                    (if signed then (if inVault pa && !hwVaultCe (bumpDataWalk stf2).privMode pa true then 0#32 else readU32 (bumpDataWalk stf2).mem pa).signExtend 64
                     else (if inVault pa && !hwVaultCe (bumpDataWalk stf2).privMode pa true then 0#32 else readU32 (bumpDataWalk stf2).mem pa).zeroExtend 64) := by
          rw [hV1, hV2, hR32]
        rw [← hVal]
        exact mkOutcome_lowEquiv3_std_v hEq (lowEquiv3_setPc (lowEquiv3_writeReg3 hStw rd _) nextPc) (hV1.trans hV2.symm) rfl hVr
    by_cases hw8 : width = 8
    · subst hw8
      dsimp only
      have hL64 : hwLoad64Phys s2 (bumpDataWalk stf2) pa = hwLoad64Phys s1 (bumpDataWalk stf1) pa := by
        unfold hwLoad64Phys
        rw [hUW1, hUW2]
        have hPF : ∀ ms, (effectivePriv PRIV_U ms == PRIV_M) = false := fun ms => by
          rw [effectivePriv_of_ne_m (by decide)]; decide
        simp only [hPF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases (inDramRange pa 8)
        · rfl
        · have hR64 := lowEquiv3_readU64_of_pmp8 hStw PRIV_U hPmpW (by decide) pa (by rw [← hUW1]; exact hAllow)
          rw [hR64]
      rw [hL64]
      cases hwLoad64Phys s1 (bumpDataWalk stf1) pa with
      | mk optVal rest =>
        cases rest with
        | mk vce rest2 =>
          cases rest2 with
          | mk vrdata macAct =>
            cases optVal with
            | none => exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)
            | some v => exact mkOutcome_lowEquiv3_std hEq (lowEquiv3_setPc (lowEquiv3_writeReg3 hStw rd v) nextPc)
    · dsimp only
      split <;> first | contradiction | exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)

private theorem hwDoStore_lowEquiv3 (s1 s2 : SocState) (stf1 stf2 : Stage3State)
    (nextPc va val : BitVec 64) (width : Nat)
    (hEq : SocLowEquiv s1 s2) (hStf : LowEquiv3 stf1 stf2)
    (hPmp : stage3PmpActive stf1) (hU : stf1.privMode = PRIV_U) :
    OutcomesLowEquiv3 (hwDoStore s1 stf1 nextPc va val width)
                      (hwDoStore s2 stf2 nextPc va val width) := by
  have hStw : LowEquiv3 (bumpDataWalk stf1) (bumpDataWalk stf2) := lowEquiv3_bumpDataWalk hStf
  have hPmpW : stage3PmpActive (bumpDataWalk stf1) := by unfold bumpDataWalk; split <;> exact hPmp
  have hUW1 : (bumpDataWalk stf1).privMode = PRIV_U := by rw [bumpDataWalk_privMode]; exact hU
  have hUW2 : (bumpDataWalk stf2).privMode = PRIV_U := hStw.privMode.symm.trans hUW1
  have hVceEq : ∀ a, hwVaultCe (bumpDataWalk stf1).privMode a true = hwVaultCe (bumpDataWalk stf2).privMode a true :=
    fun a => by rw [hUW1, hUW2]
  have hView1 : (bumpDataWalk stf1).dataView = bumpDataWalk stf1 := dataView_of_ne_m (by rw [hUW1]; decide)
  have hView2 : (bumpDataWalk stf2).dataView = bumpDataWalk stf2 := dataView_of_ne_m (by rw [hUW2]; decide)
  have hTrEq : translateStage3 (bumpDataWalk stf2) va width .write =
               translateStage3 (bumpDataWalk stf1) va width .write :=
    (lowEquiv3_translateStage3 hStw hPmpW va width .write).symm
  unfold hwDoStore
  dsimp only
  rw [hView1, hView2, hTrEq]
  cases translateStage3 (bumpDataWalk stf1) va width .write with
  | pageFault => exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)
  | accessFault =>
    rw [← lowEquiv3_accessFaultAddr3 hStw hPmpW va width .write]
    exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)
  | misaligned => exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)
  | ok pa =>
    by_cases hw1 : width = 1
    · subst hw1
      dsimp only
      cases (pa == UART0_BASE)
      · cases (UART0_BASE < pa && pa < UART0_BASE + 8#64)
        · cases (inDram pa)
          · exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)
          · apply mkOutcome_lowEquiv3_std_v hEq _ (hVceEq pa) (hVceEq pa) rfl
            rw [hStw.eq_with_mem]; exact lowEquiv3_withMem _ _ (lowEquiv3_writeByte hStw pa _)
        · exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_setPc hStw nextPc)
      · apply mkOutcome_lowEquiv3_std hEq
        rw [hStw.eq_with_mem]; exact lowEquiv3_withMem _ _ hStw.memNonVault
    by_cases hw2 : width = 2
    · subst hw2
      dsimp only
      cases (inDramRange pa 2)
      · exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)
      · apply mkOutcome_lowEquiv3_std_v hEq _ (hVceEq pa) (hVceEq pa) rfl
        rw [hStw.eq_with_mem]; exact lowEquiv3_withMem _ _ (lowEquiv3_writeU16 hStw pa _)
    by_cases hw4 : width = 4
    · subst hw4
      dsimp only
      cases (inDramRange pa 4)
      · exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)
      · apply mkOutcome_lowEquiv3_std_v hEq _ (hVceEq pa) (hVceEq pa) rfl
        rw [hStw.eq_with_mem]; exact lowEquiv3_withMem _ _ (lowEquiv3_writeU32 hStw pa _)
    by_cases hw8 : width = 8
    · subst hw8
      dsimp only
      have hPF1 : (effectivePriv (bumpDataWalk stf1).privMode (bumpDataWalk stf1).mstatus == PRIV_M) = false := by
        rw [effectivePriv_of_ne_m (by rw [hUW1]; decide), hUW1]; decide
      have hPF2 : (effectivePriv (bumpDataWalk stf2).privMode (bumpDataWalk stf2).mstatus == PRIV_M) = false := by
        rw [effectivePriv_of_ne_m (by rw [hUW2]; decide), hUW2]; decide
      simp only [hPF1, hPF2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases (inDramRange pa 8)
      · exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)
      · apply mkOutcome_lowEquiv3_std_v hEq _ (hVceEq pa) (hVceEq pa) rfl
        rw [hStw.eq_with_mem]; exact lowEquiv3_withMem _ _ (lowEquiv3_writeU64 hStw pa val)
    · dsimp only
      split <;> first | contradiction | exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStw _ _)

private theorem umode_csr_noop_stage3Pmp (st : Stage3State) (csr : BitVec 12) (v : BitVec 64)
    (hNotLt : ¬ (PRIV_U < csrMinPriv csr)) (hPmp : stage3PmpActive st) :
    stage3PmpActive (writeCsr3 st csr v) := by
  have hZero : csrMinPriv csr = PRIV_U := by
    have hle : (csrMinPriv csr).toNat ≤ 0 := by
      have : ¬ ((0#2 : BitVec 2) < csrMinPriv csr) := hNotLt
      rw [BitVec.lt_def] at this; simp at this; omega
    exact BitVec.eq_of_toNat_eq (by simp [PRIV_U]; omega)
  have hne : ∀ c : BitVec 12, csrMinPriv c = PRIV_M → (csr == c) = false := by
    intro c hcM; apply beq_false_of_ne; intro heq; subst heq; rw [hZero] at hcM; cases hcM
  unfold writeCsr3
  simp only [hne CSR_PMPCFG0 (by decide), hne CSR_PMPADDR0 (by decide), hne CSR_PMPADDR1 (by decide),
             hne CSR_PMPADDR2 (by decide), hne CSR_PMPADDR3 (by decide), hne CSR_PMPADDR4 (by decide),
             hne CSR_PMPADDR5 (by decide), hne CSR_PMPADDR6 (by decide), hne CSR_PMPADDR7 (by decide),
             Bool.false_eq_true, ↓reduceIte]
  cases (csr == CSR_MSTATUS); rotate_left; exact hPmp
  cases (csr == CSR_MTVEC); rotate_left; exact hPmp
  cases (csr == CSR_MEPC); rotate_left; exact hPmp
  cases (csr == CSR_MCAUSE); rotate_left; exact hPmp
  cases (csr == CSR_MTVAL); rotate_left; exact hPmp
  cases (csr == CSR_SATP); rotate_left; exact hPmp
  cases (csr == CSR_SSTATUS) <;> exact hPmp

private theorem trap3_preserves_stage3Pmp (st : Stage3State) (c tv : BitVec 64)
    (hPmp : stage3PmpActive st) : stage3PmpActive (trap3 st c tv) := by
  unfold trap3; split <;> exact hPmp

private theorem writeReg3_preserves_stage3Pmp (st : Stage3State) (rd : BitVec 5) (v : BitVec 64)
    (hPmp : stage3PmpActive st) : stage3PmpActive (writeReg3 st rd v) := by
  unfold writeReg3; split <;> exact hPmp

private theorem bumpWalk_preserves_stage3Pmp (st : Stage3State)
    (hPmp : stage3PmpActive st) : stage3PmpActive (bumpWalk st) := by
  unfold bumpWalk; split <;> exact hPmp

private theorem bumpDataWalk_preserves_stage3Pmp (st : Stage3State)
    (hPmp : stage3PmpActive st) : stage3PmpActive (bumpDataWalk st) := by
  unfold bumpDataWalk; split <;> exact hPmp

private theorem hwDoLoad_preserves_stage3Pmp (s : SocState) (stf : Stage3State)
    (nextPc : BitVec 64) (rd : BitVec 5) (va : BitVec 64) (w : Nat) (sgn : Bool)
    (hPmpF : stage3PmpActive stf) :
    stage3PmpActive (hwDoLoad s stf nextPc rd va w sgn).nextArch := by
  have hPmpW := bumpDataWalk_preserves_stage3Pmp stf hPmpF
  unfold hwDoLoad; dsimp only
  cases translateStage3 (bumpDataWalk stf).dataView va w .read with
  | pageFault => exact trap3_preserves_stage3Pmp _ _ _ hPmpW
  | accessFault => exact trap3_preserves_stage3Pmp _ _ _ hPmpW
  | misaligned => exact trap3_preserves_stage3Pmp _ _ _ hPmpW
  | ok pa =>
    dsimp only
    by_cases hw1 : w = 1
    · subst hw1
      cases (UART0_BASE <= pa && pa < UART0_BASE + 8#64)
      · cases (inDram pa); exact trap3_preserves_stage3Pmp _ _ _ hPmpW; exact writeReg3_preserves_stage3Pmp _ _ _ hPmpW
      · exact writeReg3_preserves_stage3Pmp _ _ _ hPmpW
    by_cases hw2 : w = 2
    · subst hw2; cases (inDramRange pa 2); exact trap3_preserves_stage3Pmp _ _ _ hPmpW; exact writeReg3_preserves_stage3Pmp _ _ _ hPmpW
    by_cases hw4 : w = 4
    · subst hw4; cases (inDramRange pa 4); exact trap3_preserves_stage3Pmp _ _ _ hPmpW; exact writeReg3_preserves_stage3Pmp _ _ _ hPmpW
    by_cases hw8 : w = 8
    · subst hw8
      cases (hwLoad64Phys s (bumpDataWalk stf) pa).1
      · exact trap3_preserves_stage3Pmp _ _ _ hPmpW
      · exact writeReg3_preserves_stage3Pmp _ _ _ hPmpW
    · split <;> first | contradiction | exact trap3_preserves_stage3Pmp _ _ _ hPmpW

private theorem hwDoStore_preserves_stage3Pmp (s : SocState) (stf : Stage3State)
    (nextPc va val : BitVec 64) (w : Nat) (hPmpF : stage3PmpActive stf) :
    stage3PmpActive (hwDoStore s stf nextPc va val w).nextArch := by
  have hPmpW := bumpDataWalk_preserves_stage3Pmp stf hPmpF
  unfold hwDoStore; dsimp only
  cases translateStage3 (bumpDataWalk stf).dataView va w .write with
  | pageFault => exact trap3_preserves_stage3Pmp _ _ _ hPmpW
  | accessFault => exact trap3_preserves_stage3Pmp _ _ _ hPmpW
  | misaligned => exact trap3_preserves_stage3Pmp _ _ _ hPmpW
  | ok pa =>
    dsimp only
    by_cases hw1 : w = 1
    · subst hw1
      cases (pa == UART0_BASE); rotate_left; exact hPmpW
      cases (UART0_BASE < pa && pa < UART0_BASE + 8#64); rotate_left; exact hPmpW
      cases (inDram pa); exact trap3_preserves_stage3Pmp _ _ _ hPmpW; exact hPmpW
    by_cases hw2 : w = 2
    · subst hw2; cases (inDramRange pa 2); exact trap3_preserves_stage3Pmp _ _ _ hPmpW; exact hPmpW
    by_cases hw4 : w = 4
    · subst hw4; cases (inDramRange pa 4); exact trap3_preserves_stage3Pmp _ _ _ hPmpW; exact hPmpW
    by_cases hw8 : w = 8
    · subst hw8
      cases (effectivePriv (bumpDataWalk stf).privMode (bumpDataWalk stf).mstatus == PRIV_M && (pa == VAULT_ZEROIZE_ADDR)); rotate_left; exact hPmpW
      cases (effectivePriv (bumpDataWalk stf).privMode (bumpDataWalk stf).mstatus == PRIV_M && inSocMmio pa); rotate_left; exact hPmpW
      cases (inDramRange pa 8); exact trap3_preserves_stage3Pmp _ _ _ hPmpW; exact hPmpW
    · split <;> first | contradiction | exact trap3_preserves_stage3Pmp _ _ _ hPmpW

private theorem csrRW_umode_preserves_stage3Pmp (s : SocState) (stf : Stage3State)
    (nextPc : BitVec 64) (word : BitVec 32) (rd : BitVec 5) (csr : BitVec 12) (nv : BitVec 64)
    (hPmpF : stage3PmpActive stf) (hUF : stf.privMode = PRIV_U) :
    stage3PmpActive
      (if stf.privMode < csrPriv stf.mstatus csr || csrReadOnly csr || !socCsrExists csr then
        mkOutcome s (trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
      else
        let old := readSocCsr s stf csr
        let st2 := writeCsr3 (writeReg3 stf rd old) csr nv
        mkOutcome s { st2 with pc := nextPc } rd).nextArch := by
  split
  · exact trap3_preserves_stage3Pmp _ _ _ hPmpF
  · rename_i hTr
    have hNotLt : ¬ (PRIV_U < csrMinPriv csr) := by
      intro hLt; rw [← hUF] at hLt; apply hTr; simp [csrPriv_of_lt stf.mstatus hLt]
    exact umode_csr_noop_stage3Pmp _ csr nv hNotLt (writeReg3_preserves_stage3Pmp _ rd _ hPmpF)

private theorem csrMod_umode_preserves_stage3Pmp (s : SocState) (stf : Stage3State)
    (nextPc : BitVec 64) (word : BitVec 32) (rd src : BitVec 5) (csr : BitVec 12)
    (f : BitVec 64 → BitVec 64) (hPmpF : stage3PmpActive stf) (hUF : stf.privMode = PRIV_U) :
    stage3PmpActive
      (if stf.privMode < csrPriv stf.mstatus csr || (src != 0#5 && csrReadOnly csr) || !socCsrExists csr then
        mkOutcome s (trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
      else
        let old := readSocCsr s stf csr
        let st2 := writeReg3 stf rd old
        if src != 0#5 then
          let st3 := writeCsr3 st2 csr (f old)
          mkOutcome s { st3 with pc := nextPc } rd
        else
          mkOutcome s { st2 with pc := nextPc } rd).nextArch := by
  split
  · exact trap3_preserves_stage3Pmp _ _ _ hPmpF
  · rename_i hTr
    have hNotLt : ¬ (PRIV_U < csrMinPriv csr) := by
      intro hLt; rw [← hUF] at hLt; apply hTr; simp [csrPriv_of_lt stf.mstatus hLt]
    dsimp only; split
    · exact umode_csr_noop_stage3Pmp _ csr _ hNotLt (writeReg3_preserves_stage3Pmp _ rd _ hPmpF)
    · exact writeReg3_preserves_stage3Pmp _ rd _ hPmpF

private theorem execBaseInsn_umode_preserves_stage3Pmp (s : SocState) (stf : Stage3State)
    (nextPc : BitVec 64) (word : BitVec 32) (b : Instr)
    (hPmpF : stage3PmpActive stf) (hUF : stf.privMode = PRIV_U) :
    stage3PmpActive (execBaseInsn s stf nextPc word b).nextArch := by
  unfold execBaseInsn
  cases b with
  | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
    dsimp only; split; exact trap3_preserves_stage3Pmp _ _ _ hPmpF; exact hPmpF
  | jal _ _ | jalr _ _ _ =>
    dsimp only; split; exact trap3_preserves_stage3Pmp _ _ _ hPmpF; exact writeReg3_preserves_stage3Pmp _ _ _ hPmpF
  | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
    exact hwDoLoad_preserves_stage3Pmp s stf nextPc _ _ _ _ hPmpF
  | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
    exact hwDoStore_preserves_stage3Pmp s stf nextPc _ _ _ hPmpF
  | csrrw rd rs1 csr => exact csrRW_umode_preserves_stage3Pmp s stf nextPc word rd csr _ hPmpF hUF
  | csrrwi rd zimm csr => exact csrRW_umode_preserves_stage3Pmp s stf nextPc word rd csr _ hPmpF hUF
  | csrrs rd rs1 csr => exact csrMod_umode_preserves_stage3Pmp s stf nextPc word rd rs1 csr (· ||| readReg3 stf rs1) hPmpF hUF
  | csrrc rd rs1 csr => exact csrMod_umode_preserves_stage3Pmp s stf nextPc word rd rs1 csr (· &&& ~~~readReg3 stf rs1) hPmpF hUF
  | csrrsi rd zimm csr => exact csrMod_umode_preserves_stage3Pmp s stf nextPc word rd zimm csr (· ||| zimm.zeroExtend 64) hPmpF hUF
  | csrrci rd zimm csr => exact csrMod_umode_preserves_stage3Pmp s stf nextPc word rd zimm csr (· &&& ~~~(zimm.zeroExtend 64)) hPmpF hUF
  | ecall | ebreak | illegal _ => exact trap3_preserves_stage3Pmp _ _ _ hPmpF
  | wfi | mret => dsimp only; split; exact trap3_preserves_stage3Pmp _ _ _ hPmpF; exact hPmpF
  | _ => exact writeReg3_preserves_stage3Pmp _ _ _ hPmpF

private theorem execStage3Insn_umode_preserves_stage3Pmp (s : SocState) (stf : Stage3State)
    (nextPc : BitVec 64) (word : BitVec 32) (i3 : Stage3Instr)
    (hPmpF : stage3PmpActive stf) (hUF : stf.privMode = PRIV_U) :
    stage3PmpActive (execStage3Insn s stf nextPc word i3).nextArch := by
  unfold execStage3Insn
  cases i3 with
  | fence => exact hPmpF
  | sfenceVma _ _ | sret => dsimp only; split; exact trap3_preserves_stage3Pmp _ _ _ hPmpF; exact hPmpF
  | base b => exact execBaseInsn_umode_preserves_stage3Pmp s stf nextPc word b hPmpF hUF
  | _ => exact writeReg3_preserves_stage3Pmp _ _ _ hPmpF

private theorem execDatapath_umode_preserves_stage3Pmp (s : SocState)
    (hPmp : stage3PmpActive s.arch) (hU : s.arch.privMode = PRIV_U) :
    stage3PmpActive (execDatapath s).nextArch := by
  let stf := bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }
  have hPmpF : stage3PmpActive stf := bumpWalk_preserves_stage3Pmp _ hPmp
  have hUF : stf.privMode = PRIV_U := by rw [bumpWalk_privMode]; exact hU
  unfold execDatapath; dsimp only
  cases s.fetchStatus with
  | pageFault => exact trap3_preserves_stage3Pmp _ _ _ hPmpF
  | accessFault => exact trap3_preserves_stage3Pmp _ _ _ hPmpF
  | misaligned => exact trap3_preserves_stage3Pmp _ _ _ hPmpF
  | ok =>
    cases s.decOp with
    | stage3 i3 => exact execStage3Insn_umode_preserves_stage3Pmp s stf _ _ i3 hPmpF hUF
    | ppZeroize _ _ => dsimp only; split; exact trap3_preserves_stage3Pmp _ _ _ hPmpF; exact writeReg3_preserves_stage3Pmp _ _ _ hPmpF
    | _ => exact writeReg3_preserves_stage3Pmp _ _ _ hPmpF

private theorem readSocCsr_lowEquiv3 {s1 s2 : SocState} {a : Stage3State} {m2 : BitVec 64 → BitVec 8}
    (hEq : SocLowEquiv s1 s2) (csr : BitVec 12) :
    readSocCsr s1 a csr = readSocCsr s2 { a with mem := m2 } csr := by
  unfold readSocCsr
  rw [hEq.merasure, hEq.mtoggle]
  rfl

private theorem writeSocCsr_mkOutcome_lowEquiv3 {s1 s2 : SocState} {a : Stage3State} {m2 : BitVec 64 → BitVec 8}
    (hEq : SocLowEquiv s1 s2) (hm : ∀ x, inVault x = false → a.mem x = m2 x)
    (rd : BitVec 5) (csr : BitVec 12) (nv nextPc : BitVec 64) :
    let r1 := writeCsr3 a csr nv
    let r2 := writeCsr3 { a with mem := m2 } csr nv
    OutcomesLowEquiv3
      (mkOutcome s1 { r1 with pc := nextPc } rd)
      (mkOutcome s2 { r2 with pc := nextPc } rd) := by
  exact mkOutcome_lowEquiv3_gen hEq.arch
      (lowEquiv3_setPc (lowEquiv3_writeCsr3 (lowEquiv3_withMem _ _ hm) csr nv) nextPc)
      rfl rfl rfl hEq.macK1 hEq.macK2 hEq.macMsg hEq.macExp

private theorem outcomesLowEquiv3_ite (c : Bool) {a b a' b' : ExecOutcome}
    (ha : OutcomesLowEquiv3 a a') (hb : OutcomesLowEquiv3 b b') :
    OutcomesLowEquiv3 (if c then a else b) (if c then a' else b') := by
  cases c
  · exact hb
  · exact ha

private theorem csrRW_lowEquiv3 {s1 s2 : SocState} {stf1 : Stage3State} {m2 : BitVec 64 → BitVec 8}
    (hEq : SocLowEquiv s1 s2) (hm : ∀ x, inVault x = false → stf1.mem x = m2 x)
    (nextPc : BitVec 64) (word : BitVec 32) (rd : BitVec 5) (csr : BitVec 12) (nv : BitVec 64) :
    OutcomesLowEquiv3
      (if stf1.privMode < csrPriv stf1.mstatus csr || csrReadOnly csr || !socCsrExists csr then
        mkOutcome s1 (trap3 stf1 CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
      else
        let old := readSocCsr s1 stf1 csr
        let st2 := writeCsr3 (writeReg3 stf1 rd old) csr nv
        mkOutcome s1 { st2 with pc := nextPc } rd)
      (if ({ stf1 with mem := m2 }).privMode < csrPriv ({ stf1 with mem := m2 } : Stage3State).mstatus csr || csrReadOnly csr || !socCsrExists csr then
        mkOutcome s2 (trap3 { stf1 with mem := m2 } CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
      else
        let old := readSocCsr s2 { stf1 with mem := m2 } csr
        let st2 := writeCsr3 (writeReg3 { stf1 with mem := m2 } rd old) csr nv
        mkOutcome s2 { st2 with pc := nextPc } rd) := by
  have hStf := lowEquiv3_withMem stf1 m2 hm
  split
  · exact mkOutcome_lowEquiv3_std hEq (lowEquiv3_trap3 hStf _ _)
  · dsimp only
    rw [← readSocCsr_lowEquiv3 (m2 := m2) hEq csr]
    have hWr : writeReg3 { stf1 with mem := m2 } rd (readSocCsr s1 stf1 csr) =
               { writeReg3 stf1 rd (readSocCsr s1 stf1 csr) with mem := m2 } := by
      unfold writeReg3; split <;> rfl
    have hMemWr : ∀ x, inVault x = false → (writeReg3 stf1 rd (readSocCsr s1 stf1 csr)).mem x = m2 x := by
      unfold writeReg3; split <;> exact hm
    rw [hWr]
    exact writeSocCsr_mkOutcome_lowEquiv3 hEq hMemWr rd csr nv nextPc

private theorem csrMod_lowEquiv3 {s1 s2 : SocState} {stf1 : Stage3State} {m2 : BitVec 64 → BitVec 8}
    (hEq : SocLowEquiv s1 s2) (hm : ∀ x, inVault x = false → stf1.mem x = m2 x)
    (nextPc : BitVec 64) (word : BitVec 32) (rd src : BitVec 5) (csr : BitVec 12) (f : BitVec 64 → BitVec 64) :
    OutcomesLowEquiv3
      (if stf1.privMode < csrPriv stf1.mstatus csr || (src != 0#5 && csrReadOnly csr) || !socCsrExists csr then
        mkOutcome s1 (trap3 stf1 CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
      else
        let old := readSocCsr s1 stf1 csr
        let st2 := writeReg3 stf1 rd old
        if src != 0#5 then
          let st3 := writeCsr3 st2 csr (f old)
          mkOutcome s1 { st3 with pc := nextPc } rd
        else
          mkOutcome s1 { st2 with pc := nextPc } rd)
      (if ({ stf1 with mem := m2 }).privMode < csrPriv ({ stf1 with mem := m2 } : Stage3State).mstatus csr || (src != 0#5 && csrReadOnly csr) || !socCsrExists csr then
        mkOutcome s2 (trap3 { stf1 with mem := m2 } CAUSE_ILLEGAL_INSN (word.zeroExtend 64))
      else
        let old := readSocCsr s2 { stf1 with mem := m2 } csr
        let st2 := writeReg3 { stf1 with mem := m2 } rd old
        if src != 0#5 then
          let st3 := writeCsr3 st2 csr (f old)
          mkOutcome s2 { st3 with pc := nextPc } rd
        else
          mkOutcome s2 { st2 with pc := nextPc } rd) := by
  have hStf := lowEquiv3_withMem stf1 m2 hm
  split
  · exact mkOutcome_lowEquiv3_std hEq (lowEquiv3_trap3 hStf _ _)
  · dsimp only
    rw [← readSocCsr_lowEquiv3 (m2 := m2) hEq csr]
    split
    · have hWr : writeReg3 { stf1 with mem := m2 } rd (readSocCsr s1 stf1 csr) =
                 { writeReg3 stf1 rd (readSocCsr s1 stf1 csr) with mem := m2 } := by
        unfold writeReg3; split <;> rfl
      have hMemWr : ∀ x, inVault x = false → (writeReg3 stf1 rd (readSocCsr s1 stf1 csr)).mem x = m2 x := by
        unfold writeReg3; split <;> exact hm
      rw [hWr]
      exact writeSocCsr_mkOutcome_lowEquiv3 hEq hMemWr rd csr (f (readSocCsr s1 stf1 csr)) nextPc
    · exact mkOutcome_lowEquiv3_std hEq (lowEquiv3_setPc (lowEquiv3_writeReg3 hStf rd _) nextPc)

private theorem execBaseInsn_lowEquiv3 (s1 s2 : SocState) (stf1 : Stage3State) (m2 : BitVec 64 → BitVec 8)
    (nextPc : BitVec 64) (word : BitVec 32) (b : Instr)
    (hEq : SocLowEquiv s1 s2) (hm : ∀ x, inVault x = false → stf1.mem x = m2 x)
    (hPmp : stage3PmpActive stf1) (hU : stf1.privMode = PRIV_U) :
    OutcomesLowEquiv3 (execBaseInsn s1 stf1 nextPc word b)
                      (execBaseInsn s2 { stf1 with mem := m2 } nextPc word b) := by
  have hStf := lowEquiv3_withMem stf1 m2 hm
  unfold execBaseInsn
  cases b with
  | auipc rd imm20 =>
    dsimp only; rw [hEq.arch.pc]
    exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_setPc (lowEquiv3_writeReg3 hStf rd _) nextPc)
  | jal rd off =>
    dsimp only; rw [hEq.arch.pc]
    exact outcomesLowEquiv3_ite _ (mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStf _ _))
      (mkOutcome_lowEquiv3_simple hEq (lowEquiv3_setPc (lowEquiv3_writeReg3 hStf rd nextPc) _))
  | jalr rd _ _ =>
    exact outcomesLowEquiv3_ite _ (mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStf _ _))
      (mkOutcome_lowEquiv3_simple hEq (lowEquiv3_setPc (lowEquiv3_writeReg3 hStf rd nextPc) _))
  | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
    dsimp only; rw [hEq.arch.pc]
    exact outcomesLowEquiv3_ite _ (mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStf _ _))
      (mkOutcome_lowEquiv3_simple hEq (lowEquiv3_setPc hStf _))
  | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
    exact hwDoLoad_lowEquiv3 s1 s2 stf1 { stf1 with mem := m2 } nextPc _ _ _ _ hEq hStf hPmp hU
  | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
    exact hwDoStore_lowEquiv3 s1 s2 stf1 { stf1 with mem := m2 } nextPc _ _ _ hEq hStf hPmp hU
  | csrrw rd rs1 csr => exact csrRW_lowEquiv3 hEq hm nextPc word rd csr (readReg3 stf1 rs1)
  | csrrwi rd zimm csr => exact csrRW_lowEquiv3 hEq hm nextPc word rd csr (zimm.zeroExtend 64)
  | csrrs rd rs1 csr => exact csrMod_lowEquiv3 hEq hm nextPc word rd rs1 csr (· ||| readReg3 stf1 rs1)
  | csrrc rd rs1 csr => exact csrMod_lowEquiv3 hEq hm nextPc word rd rs1 csr (· &&& ~~~readReg3 stf1 rs1)
  | csrrsi rd zimm csr => exact csrMod_lowEquiv3 hEq hm nextPc word rd zimm csr (· ||| zimm.zeroExtend 64)
  | csrrci rd zimm csr => exact csrMod_lowEquiv3 hEq hm nextPc word rd zimm csr (· &&& ~~~(zimm.zeroExtend 64))
  | ecall | ebreak | illegal _ => exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStf _ _)
  | wfi =>
    have hI : wfiIllegal stf1.privMode stf1.mstatus = true := by rw [hU]; rfl
    dsimp only; simp only [hI, ↓reduceIte]
    exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStf _ _)
  | mret =>
    have hNe : (stf1.privMode != PRIV_M) = true := by rw [hU]; decide
    dsimp only; simp only [hNe, ↓reduceIte]
    exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStf _ _)
  | _ => exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_setPc (lowEquiv3_writeReg3 hStf _ _) _)

private theorem execStage3Insn_lowEquiv3 (s1 s2 : SocState) (stf1 : Stage3State) (m2 : BitVec 64 → BitVec 8)
    (nextPc : BitVec 64) (word : BitVec 32) (i3 : Stage3Instr)
    (hEq : SocLowEquiv s1 s2) (hm : ∀ x, inVault x = false → stf1.mem x = m2 x)
    (hPmp : stage3PmpActive stf1) (hU : stf1.privMode = PRIV_U) :
    OutcomesLowEquiv3 (execStage3Insn s1 stf1 nextPc word i3)
                      (execStage3Insn s2 { stf1 with mem := m2 } nextPc word i3) := by
  have hStf := lowEquiv3_withMem stf1 m2 hm
  unfold execStage3Insn
  cases i3 with
  | fence => exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_setPc hStf nextPc)
  | sfenceVma _ _ =>
    have hI : sfenceIllegal stf1.privMode stf1.mstatus = true := by rw [hU]; rfl
    dsimp only; simp only [hI, ↓reduceIte]
    exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStf _ _)
  | sret =>
    have hI : sretIllegal stf1.privMode stf1.mstatus = true := by rw [hU]; rfl
    dsimp only; simp only [hI, ↓reduceIte]
    exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStf _ _)
  | base b => exact execBaseInsn_lowEquiv3 s1 s2 stf1 m2 nextPc word b hEq hm hPmp hU
  | _ => exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_setPc (lowEquiv3_writeReg3 hStf _ _) nextPc)

private theorem execDatapath_preserves_lowEquiv3_umode (s1 s2 : SocState)
    (hPmp : stage3PmpActive s1.arch) (hU : s1.arch.privMode = PRIV_U) (hEq : SocLowEquiv s1 s2) :
    OutcomesLowEquiv3 (execDatapath s1) (execDatapath s2) := by
  let stf1 := bumpWalk { s1.arch with mcycle := s1.arch.mcycle + 1 }
  let stf2 := bumpWalk { s2.arch with mcycle := s2.arch.mcycle + 1 }
  have hSt1Low : LowEquiv3 { s1.arch with mcycle := s1.arch.mcycle + 1 }
                           { s2.arch with mcycle := s2.arch.mcycle + 1 } := by
    rw [hEq.arch.eq_with_mem]; exact lowEquiv3_withMem _ _ hEq.arch.memNonVault
  have hStfLow : LowEquiv3 stf1 stf2 := lowEquiv3_bumpWalk hSt1Low
  have hStf2Eq : bumpWalk { s2.arch with mcycle := s2.arch.mcycle + 1 } = { stf1 with mem := stf2.mem } :=
    hStfLow.eq_with_mem
  have hPmpF : stage3PmpActive stf1 := bumpWalk_preserves_stage3Pmp _ hPmp
  have hUF1 : stf1.privMode = PRIV_U := by rw [bumpWalk_privMode]; exact hU
  have hm := hStfLow.memNonVault
  have hStf' := lowEquiv3_withMem stf1 stf2.mem hm
  unfold execDatapath
  dsimp only
  rw [hStf2Eq]
  rw [← hEq.fetchStatus, ← hEq.arch.pc, ← hEq.ir, ← hEq.decOp]
  cases s1.fetchStatus with
  | pageFault => exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStf' _ _)
  | accessFault => exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStf' _ _)
  | misaligned => exact mkOutcome_lowEquiv3_simple hEq (lowEquiv3_trap3 hStf' _ _)
  | ok =>
    cases s1.decOp with
    | stage3 i3 => exact execStage3Insn_lowEquiv3 s1 s2 stf1 stf2.mem _ _ i3 hEq hm hPmpF hUF1
    | ppZeroize _ _ =>
      have hNe1 : (stf1.privMode != PRIV_M) = true := by rw [hUF1]; decide
      have hNe2 : ((bumpWalk { s1.arch with mcycle := s1.arch.mcycle + 1 }).privMode != PRIV_M) = true := hNe1
      dsimp only; simp only [hNe1, hNe2, ↓reduceIte]
      exact mkOutcome_lowEquiv3_std hEq (lowEquiv3_trap3 hStf' _ _)
    | ppMac61 _ _ _ _ =>
      exact mkOutcome_lowEquiv3_std hEq (lowEquiv3_setPc (lowEquiv3_writeReg3 hStf' _ _) _)

def Stage3PmpSocInv (s : SocState) : Prop :=
  stage3PmpActive s.arch ∧ (s.phase = .wb → stage3PmpActive s.pendingArch)

private theorem socLowEquiv_with_latches {s1 s2 : SocState} (hEq : SocLowEquiv s1 s2)
    {ph1 ph2 : FsmPhase} {ir1 ir2 : BitVec 32} {fs1 fs2 : FetchStatus} {op1 op2 : SocInstr}
    {sig1 sig2 : RtlSignals}
    (hPh : ph1 = ph2) (hIr : ir1 = ir2) (hFs : fs1 = fs2) (hOp : op1 = op2) (hSig : sig1 = sig2) :
    SocLowEquiv
      { s1 with phase := ph1, clkCount := s1.clkCount + 1, ir := ir1, fetchStatus := fs1, decOp := op1, lastSignals := sig1 }
      { s2 with phase := ph2, clkCount := s2.clkCount + 1, ir := ir2, fetchStatus := fs2, decOp := op2, lastSignals := sig2 } :=
  ⟨hEq.arch, hPh, congrArg (· + 1) hEq.clkCount, hIr, hFs, hOp,
   hEq.pendingArch, hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
   hEq.pendingErasures, hEq.pendingToggles, hEq.pendingUartV, hEq.pendingUartB,
   hEq.macK1, hEq.macK2, hEq.macMsg, hEq.macExp,
   hEq.merasure, hEq.mtoggle, hSig⟩

private theorem rtlSignals_basic_eq {ph : FsmPhase} {a1 a2 : Stage3State} (hA : LowEquiv3 a1 a2) :
    ({ phase := ph, pc := a1.pc, privMode := a1.privMode, pmpLockBits := pmpLockWireVec a1.pmpcfg0
     , sv39Active := a1.privMode != PRIV_M && satpMode a1.satp == SATP_MODE_SV39 } : RtlSignals) =
    ({ phase := ph, pc := a2.pc, privMode := a2.privMode, pmpLockBits := pmpLockWireVec a2.pmpcfg0
     , sv39Active := a2.privMode != PRIV_M && satpMode a2.satp == SATP_MODE_SV39 } : RtlSignals) := by
  rw [hA.pc, hA.privMode, hA.pmpcfg0, hA.satp]

private theorem rtlStepWhileUmode_preserves_inv (s1 s2 : SocState)
    (hInv : Stage3PmpSocInv s1) (hEq : SocLowEquiv s1 s2) :
    SocLowEquiv (rtlStepWhileUmode s1) (rtlStepWhileUmode s2) ∧
    Stage3PmpSocInv (rtlStepWhileUmode s1) := by
  rcases hInv with ⟨hPmp, hPend⟩
  unfold rtlStepWhileUmode
  rw [← hEq.arch.privMode]
  by_cases hU : s1.arch.privMode = PRIV_U
  · have hEqU : (s1.arch.privMode == PRIV_U) = true := beq_iff_eq.mpr hU
    simp only [hEqU, ↓reduceIte]
    unfold rtlStep
    have hStop : s2.arch.stopped = s1.arch.stopped := hEq.arch.halted.symm
    rw [hStop, ← hEq.phase]
    by_cases hH : s1.arch.stopped = true
    · simp only [hH, ↓reduceIte]
      exact ⟨socLowEquiv_with_latches hEq rfl hEq.ir hEq.fetchStatus hEq.decOp (rtlSignals_basic_eq hEq.arch), ⟨hPmp, hPend⟩⟩
    · simp only [hH, Bool.false_eq_true, ↓reduceIte]
      cases hp : s1.phase
      · -- fetch (live 3-level Sv39 + 8-entry PMP)
        have hTrEq : translateStage3 s2.arch s2.arch.pc 4 .exec =
                     translateStage3 s1.arch s1.arch.pc 4 .exec := by
          rw [← hEq.arch.pc]
          exact (lowEquiv3_translateStage3 hEq.arch hPmp s1.arch.pc 4 .exec).symm
        have hU2 : s2.arch.privMode = PRIV_U := hEq.arch.privMode.symm.trans hU
        rw [hTrEq]
        cases hTr : translateStage3 s1.arch s1.arch.pc 4 .exec with
        | pageFault =>
          exact ⟨socLowEquiv_with_latches hEq rfl rfl rfl hEq.decOp (rtlSignals_basic_eq hEq.arch), ⟨hPmp, fun hC => by cases hC⟩⟩
        | accessFault =>
          exact ⟨socLowEquiv_with_latches hEq rfl rfl rfl hEq.decOp (rtlSignals_basic_eq hEq.arch), ⟨hPmp, fun hC => by cases hC⟩⟩
        | misaligned =>
          exact ⟨socLowEquiv_with_latches hEq rfl rfl rfl hEq.decOp (rtlSignals_basic_eq hEq.arch), ⟨hPmp, fun hC => by cases hC⟩⟩
        | ok pcPa =>
          by_cases hDr : (!inDramRange pcPa 4) = true
          · simp only [hDr, ↓reduceIte]
            exact ⟨socLowEquiv_with_latches hEq rfl rfl rfl hEq.decOp (rtlSignals_basic_eq hEq.arch), ⟨hPmp, fun hC => by cases hC⟩⟩
          · simp only [hDr, Bool.false_eq_true, ↓reduceIte]
            have hAllow := translateStage3_ok_implies_pmp _ _ _ _ _ hTr
            simp only [pmpAllow8Range, accessToPmpMask, Bool.and_eq_true] at hAllow
            have hIrEq : readU32 s1.arch.mem pcPa = readU32 s2.arch.mem pcPa :=
              lowEquiv3_readU32 hEq.arch pcPa
                (stage3_pmp_allow_implies_not_inVault _ _ hPmp (by rw [hU]; decide) _ PMP_X (Or.inr (Or.inr rfl)) hAllow.1.1.1)
                (stage3_pmp_allow_implies_not_inVault _ _ hPmp (by rw [hU]; decide) _ PMP_X (Or.inr (Or.inr rfl)) hAllow.1.1.2)
                (stage3_pmp_allow_implies_not_inVault _ _ hPmp (by rw [hU]; decide) _ PMP_X (Or.inr (Or.inr rfl)) hAllow.1.2)
                (stage3_pmp_allow_implies_not_inVault _ _ hPmp (by rw [hU]; decide) _ PMP_X (Or.inr (Or.inr rfl)) hAllow.2)
            have hSig :
                ({ phase := .fetch, pc := s1.arch.pc, privMode := s1.arch.privMode
                 , pmpLockBits := pmpLockWireVec s1.arch.pmpcfg0
                 , vaultCe := hwVaultCe s1.arch.privMode pcPa true, vaultWe := false
                 , vaultRdataBus := hwVaultRdataBus (hwVaultCe s1.arch.privMode pcPa true) ((readU32 s1.arch.mem pcPa).zeroExtend 64)
                 , sv39Active := s1.arch.privMode != PRIV_M && satpMode s1.arch.satp == SATP_MODE_SV39 } : RtlSignals) =
                ({ phase := .fetch, pc := s2.arch.pc, privMode := s2.arch.privMode
                 , pmpLockBits := pmpLockWireVec s2.arch.pmpcfg0
                 , vaultCe := hwVaultCe s2.arch.privMode pcPa true, vaultWe := false
                 , vaultRdataBus := hwVaultRdataBus (hwVaultCe s2.arch.privMode pcPa true) ((readU32 s2.arch.mem pcPa).zeroExtend 64)
                 , sv39Active := s2.arch.privMode != PRIV_M && satpMode s2.arch.satp == SATP_MODE_SV39 } : RtlSignals) := by
              rw [hEq.arch.pc, hU, hU2, hEq.arch.pmpcfg0, hEq.arch.satp, hwVaultCe_umode]; rfl
            exact ⟨socLowEquiv_with_latches hEq rfl hIrEq rfl hEq.decOp hSig, ⟨hPmp, fun hC => by cases hC⟩⟩
      · -- decode
        exact ⟨socLowEquiv_with_latches hEq rfl hEq.ir hEq.fetchStatus (congrArg decodeSoc hEq.ir) (rtlSignals_basic_eq hEq.arch),
               ⟨hPmp, fun hC => by cases hC⟩⟩
      · -- exec
        have hE := execDatapath_preserves_lowEquiv3_umode s1 s2 hPmp hU hEq
        rcases hE with ⟨hPA, hK1, hK2, hM, hEx,
                        hVce, hVwe, hVr, hVz, hMac, hC0, hUv, hUb, hEd, hTd⟩
        have hPmpNext := execDatapath_umode_preserves_stage3Pmp s1 hPmp hU
        refine ⟨⟨hEq.arch, rfl, congrArg (· + 1) hEq.clkCount, hEq.ir, hEq.fetchStatus, hEq.decOp,
                 hPA, hK1, hK2, hM, hEx, hEd, hTd, hUv, hUb,
                 hEq.macK1, hEq.macK2, hEq.macMsg, hEq.macExp,
                 hEq.merasure, hEq.mtoggle, ?_⟩,
                ⟨hPmp, fun _ => hPmpNext⟩⟩
        dsimp only
        rw [hEq.arch.pc, hEq.arch.privMode, hEq.arch.pmpcfg0, hEq.arch.satp,
            hVce, hVwe, hVr, hVz, hMac, hC0, hUv, hUb, hEd, hTd]
      · -- wb
        refine ⟨⟨hEq.pendingArch, rfl, congrArg (· + 1) hEq.clkCount, hEq.ir, hEq.fetchStatus, hEq.decOp,
                 hEq.pendingArch, hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
                 hEq.pendingErasures, hEq.pendingToggles, hEq.pendingUartV, hEq.pendingUartB,
                 hEq.pendingMacK1, hEq.pendingMacK2, hEq.pendingMacMsg, hEq.pendingMacExp,
                 by rw [hEq.merasure, hEq.pendingErasures], by rw [hEq.mtoggle, hEq.pendingToggles], ?_⟩,
                ⟨hPend hp, fun hC => by cases hC⟩⟩
        dsimp only
        rw [hEq.pendingArch.pc, hEq.pendingArch.privMode, hEq.pendingArch.pmpcfg0, hEq.pendingArch.satp,
            hEq.pendingUartV, hEq.pendingUartB, hEq.pendingErasures, hEq.pendingToggles]
  · have hNeqU : (s1.arch.privMode == PRIV_U) = false := beq_false_of_ne hU
    simp only [hNeqU, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hEq, ⟨hPmp, hPend⟩⟩

/-- **Headline Theorem 10 (`rtl_cycle_vault_noninterference`)**:
    **Unconditional Stage-3 + Sv39 + 8-PMP + `custom-0` Cycle-Accurate Wire-Level Noninterference** —
    across ANY `k : Nat` individual hardware clock cycles of ANY arbitrary untrusted U-mode binary
    (including live 3-level Sv39 page-table walks, RV64M/W, and `custom-0` opcodes) under 8-entry
    Stage-3 PMP, two `SocState`s with arbitrary distinct secrets inside the 4 KB Secret Vault
    (`0x8000_1000..0x8000_1FFF`) produce bit-for-bit identical observable hardware wires
    (`lastSignals`), Landauer counters (`merasure`, `mtoggle`), registers, CSRs, UART output,
    `mmuWalks`, and non-Vault memory. -/
theorem rtl_cycle_vault_noninterference (k : Nat) (s1 s2 : SocState)
    (hPhase : s1.phase = .fetch) (hPmp : stage3PmpActive s1.arch) (hEq : SocLowEquiv s1 s2) :
    let r1 := rtlRunUmode k s1
    let r2 := rtlRunUmode k s2
    SocLowEquiv r1 r2 ∧
    r1.lastSignals = r2.lastSignals ∧
    r1.merasure = r2.merasure ∧
    r1.mtoggle = r2.mtoggle := by
  have hInv0 : Stage3PmpSocInv s1 := ⟨hPmp, by rw [hPhase]; intro hC; cases hC⟩
  have hInd : ∀ n a b, Stage3PmpSocInv a → SocLowEquiv a b →
      SocLowEquiv (rtlRunUmode n a) (rtlRunUmode n b) := by
    intro n
    induction n with
    | zero => intro a b _ h; exact h
    | succ j ih =>
      intro a b hi h
      have hStep := rtlStepWhileUmode_preserves_inv a b hi h
      exact ih _ _ hStep.2 hStep.1
  have hFin := hInd k s1 s2 hInv0 hEq
  exact ⟨hFin, hFin.lastSignals, hFin.merasure, hFin.mtoggle⟩

/-! #### U-mode does not see the registers in `aux` -/

/-- `s` with the registers in `aux` of `t`, in the architectural state and in the one that waits for write-back. -/
def withAuxOf (t s : SocState) : SocState :=
  { s with
      arch := { s.arch with aux := t.arch.aux }
      pendingArch := { s.pendingArch with aux := t.pendingArch.aux } }

private def setAux (s : SocState) (a p : Stage3Aux) : SocState :=
  { s with arch := { s.arch with aux := a }, pendingArch := { s.pendingArch with aux := p } }

/-- `x'` is `x` with other contents of `aux`. -/
private def AuxArch (x' x : Stage3State) : Prop := ∃ a, x' = { x with aux := a }

private def AuxOut (o' o : ExecOutcome) : Prop := ∃ a, o' = { o with nextArch := { o.nextArch with aux := a } }

private theorem mkOutcome_aux {s : SocState} {a p : Stage3Aux} {x' x : Stage3State} {rd : BitVec 5}
    {vce vwe : Bool} {vr : BitVec 64} {vz ma c0 uv : Bool} {ub : BitVec 8} {k1 k2 m e : BitVec 64} {eE eT : Nat}
    (h : AuxArch x' x) :
    AuxOut (mkOutcome (setAux s a p) x' rd vce vwe vr vz ma c0 uv ub k1 k2 m e eE eT)
      (mkOutcome s x rd vce vwe vr vz ma c0 uv ub k1 k2 m e eE eT) := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨b, rfl⟩

private theorem AuxOut.ite {c : Prop} [Decidable c] {x y x' y' : ExecOutcome}
    (hx : AuxOut x' x) (hy : AuxOut y' y) : AuxOut (if c then x' else y') (if c then x else y) := by
  split <;> assumption

private theorem trap3_aux (x : Stage3State) (a : Stage3Aux) (c t : BitVec 64) :
    AuxArch (trap3 { x with aux := a } c t) (trap3 x c t) := by
  refine ⟨{ a with instretOff := a.instretOff - 1#64 }, ?_⟩
  unfold trap3; dsimp only; split <;> rfl

private theorem writeReg3_aux (x : Stage3State) (a : Stage3Aux) (r : BitVec 5) (v pc : BitVec 64) :
    AuxArch { writeReg3 { x with aux := a } r v with pc := pc } { writeReg3 x r v with pc := pc } := by
  refine ⟨a, ?_⟩
  unfold writeReg3; dsimp only; split <;> rfl

private theorem bumpWalk_aux (x : Stage3State) (a : Stage3Aux) :
    bumpWalk { x with aux := a } = { bumpWalk x with aux := a } := by
  unfold bumpWalk; dsimp only; split <;> rfl

private theorem bumpDataWalk_aux (x : Stage3State) (a : Stage3Aux) :
    bumpDataWalk { x with aux := a } = { bumpDataWalk x with aux := a } := by
  unfold bumpDataWalk; dsimp only; split <;> rfl

private theorem hwDoLoad_aux (s : SocState) (a p : Stage3Aux) (x : Stage3State) (b : Stage3Aux) (nextPc : BitVec 64)
    (rd : BitVec 5) (va : BitVec 64) (w : Nat) (sg : Bool) :
    AuxOut (hwDoLoad (setAux s a p) { x with aux := b } nextPc rd va w sg) (hwDoLoad s x nextPc rd va w sg) := by
  unfold hwDoLoad
  rw [bumpDataWalk_aux]
  generalize bumpDataWalk x = y
  dsimp only
  rw [show translateStage3 ({ y with aux := b } : Stage3State).dataView va w .read =
    translateStage3 y.dataView va w .read from rfl]
  have ht : ∀ c t, AuxOut (mkOutcome (setAux s a p) (trap3 { y with aux := b } c t)) (mkOutcome s (trap3 y c t)) :=
    fun c t => mkOutcome_aux (trap3_aux _ _ _ _)
  cases translateStage3 y.dataView va w .read with
  | ok pa =>
    dsimp only
    split
    · exact .ite (mkOutcome_aux (writeReg3_aux _ _ _ _ _))
        (.ite (mkOutcome_aux (writeReg3_aux _ _ _ _ _)) (ht _ _))
    · exact .ite (mkOutcome_aux (writeReg3_aux _ _ _ _ _)) (ht _ _)
    · exact .ite (mkOutcome_aux (writeReg3_aux _ _ _ _ _)) (ht _ _)
    · rw [show hwLoad64Phys (setAux s a p) { y with aux := b } pa = hwLoad64Phys s y pa from rfl]
      cases (hwLoad64Phys s y pa).1 with
      | some v => exact mkOutcome_aux (writeReg3_aux _ _ _ _ _)
      | none => exact ht _ _
    · exact ht _ _
  | _ => exact ht _ _

private theorem hwDoStore_aux (s : SocState) (a p : Stage3Aux) (x : Stage3State) (b : Stage3Aux) (nextPc : BitVec 64)
    (va v : BitVec 64) (w : Nat) :
    AuxOut (hwDoStore (setAux s a p) { x with aux := b } nextPc va v w) (hwDoStore s x nextPc va v w) := by
  unfold hwDoStore
  rw [bumpDataWalk_aux]
  generalize bumpDataWalk x = y
  dsimp only
  rw [show translateStage3 ({ y with aux := b } : Stage3State).dataView va w .write =
    translateStage3 y.dataView va w .write from rfl]
  have ht : ∀ c t, AuxOut (mkOutcome (setAux s a p) (trap3 { y with aux := b } c t)) (mkOutcome s (trap3 y c t)) :=
    fun c t => mkOutcome_aux (trap3_aux _ _ _ _)
  cases translateStage3 y.dataView va w .write with
  | ok pa =>
    dsimp only
    split
    · exact .ite (mkOutcome_aux ⟨b, rfl⟩) (.ite (mkOutcome_aux ⟨b, rfl⟩) (.ite (mkOutcome_aux ⟨b, rfl⟩) (ht _ _)))
    · exact .ite (mkOutcome_aux ⟨b, rfl⟩) (ht _ _)
    · exact .ite (mkOutcome_aux ⟨b, rfl⟩) (ht _ _)
    · exact .ite (mkOutcome_aux ⟨b, rfl⟩) (.ite (mkOutcome_aux ⟨b, rfl⟩) (.ite (mkOutcome_aux ⟨b, rfl⟩) (ht _ _)))
    · exact ht _ _
  | _ => exact ht _ _

/-- U-mode may access no CSR of the core. -/
private theorem umode_csr_refused {x : Stage3State} (hU : x.privMode = PRIV_U) (csr : BitVec 12) (b : Bool) :
    (decide (x.privMode < csrPriv x.mstatus csr) || b || !socCsrExists csr) = true := by
  cases he : socCsrExists csr with
  | false => exact Bool.or_true _
  | true =>
    have hp : PRIV_U < csrMinPriv csr := by
      rcases (Bool.or_eq_true _ _).mp he with h | h
      · exact csrExists_not_umode csr h
      · rcases (Bool.or_eq_true _ _).mp h with h | h <;> rw [beq_iff_eq.mp h] <;> decide
    rw [hU, decide_eq_true (csrPriv_of_lt x.mstatus hp)]; rfl

private theorem execBaseInsn_aux (s : SocState) (a p : Stage3Aux) (x : Stage3State) (b : Stage3Aux) (nextPc : BitVec 64)
    (word : BitVec 32) (i : Instr) (hU : x.privMode = PRIV_U) :
    AuxOut (execBaseInsn (setAux s a p) { x with aux := b } nextPc word i) (execBaseInsn s x nextPc word i) := by
  have ht : ∀ c t, AuxOut (mkOutcome (setAux s a p) (trap3 { x with aux := b } c t)) (mkOutcome s (trap3 x c t)) :=
    fun c t => mkOutcome_aux (trap3_aux _ _ _ _)
  have hr : ∀ r v pc, AuxOut (mkOutcome (setAux s a p) { writeReg3 { x with aux := b } r v with pc := pc } r)
      (mkOutcome s { writeReg3 x r v with pc := pc } r) := fun r v pc => mkOutcome_aux (writeReg3_aux _ _ _ _ _)
  have hcsr : ∀ {csr : BitVec 12} {c : Bool} {o o' : ExecOutcome},
      AuxOut (if x.privMode < csrPriv x.mstatus csr || c || !socCsrExists csr then
          mkOutcome (setAux s a p) (trap3 { x with aux := b } CAUSE_ILLEGAL_INSN (word.zeroExtend 64)) else o')
        (if x.privMode < csrPriv x.mstatus csr || c || !socCsrExists csr then
          mkOutcome s (trap3 x CAUSE_ILLEGAL_INSN (word.zeroExtend 64)) else o) := fun {csr c o o'} => by
    rw [umode_csr_refused hU csr c, ite_eq_left rfl, ite_eq_left rfl]; exact ht _ _
  unfold execBaseInsn
  cases i with
  | jal _ _ | jalr _ _ _ => exact .ite (ht _ _) (hr _ _ _)
  | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ | wfi | mret =>
    exact .ite (ht _ _) (mkOutcome_aux ⟨b, rfl⟩)
  | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
    exact hwDoLoad_aux _ _ _ _ _ _ _ _ _ _
  | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ => exact hwDoStore_aux _ _ _ _ _ _ _ _ _
  | csrrw _ _ _ | csrrwi _ _ _ | csrrs _ _ _ | csrrc _ _ _ | csrrsi _ _ _ | csrrci _ _ _ => exact hcsr
  | ecall | ebreak | illegal _ => exact ht _ _
  | _ => exact hr _ _ _

/-- In U-mode `aux` has no influence on the execute stage, and only its own next value depends on it. -/
private theorem execDatapath_aux (s : SocState) (a p : Stage3Aux) (hU : s.arch.privMode = PRIV_U) :
    AuxOut (execDatapath (setAux s a p)) (execDatapath s) := by
  have hUx : (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).privMode = PRIV_U := by
    unfold bumpWalk; split <;> exact hU
  have hx : bumpWalk { (setAux s a p).arch with mcycle := (setAux s a p).arch.mcycle + 1 } =
      { bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 } with aux := a } :=
    bumpWalk_aux { s.arch with mcycle := s.arch.mcycle + 1 } a
  unfold execDatapath
  dsimp only at hx hUx ⊢
  rw [hx]
  revert hUx
  generalize bumpWalk _ = x
  intro hUx
  have ht : ∀ c t, AuxOut (mkOutcome (setAux s a p) (trap3 { x with aux := a } c t)) (mkOutcome s (trap3 x c t)) :=
    fun c t => mkOutcome_aux (trap3_aux _ _ _ _)
  have hr : ∀ r v pc, AuxOut (mkOutcome (setAux s a p) { writeReg3 { x with aux := a } r v with pc := pc } r)
      (mkOutcome s { writeReg3 x r v with pc := pc } r) := fun r v pc => mkOutcome_aux (writeReg3_aux _ _ _ _ _)
  dsimp only
  rw [show (setAux s a p).fetchStatus = s.fetchStatus from rfl, show (setAux s a p).decOp = s.decOp from rfl]
  cases s.fetchStatus with
  | ok =>
    cases s.decOp with
    | stage3 i =>
      cases i with
      | base i => exact execBaseInsn_aux s a p x a _ _ i hUx
      | fence => exact mkOutcome_aux ⟨a, rfl⟩
      | sfenceVma _ _ => exact AuxOut.ite (ht _ _) (mkOutcome_aux ⟨a, rfl⟩)
      | sret =>
        have hI : sretIllegal x.privMode x.mstatus = true := by rw [hUx]; rfl
        dsimp only [execStage3Insn]
        rw [hI, ite_eq_left rfl, ite_eq_left rfl]
        exact ht _ _
      | _ => exact hr _ _ _
    | ppMac61 _ _ _ _ => exact mkOutcome_aux (writeReg3_aux _ _ _ _ _)
    | ppZeroize _ _ =>
      have hM : (x.privMode != PRIV_M) = true := by rw [hUx]; decide
      dsimp only
      rw [hM, ite_eq_left rfl, ite_eq_left rfl]
      exact mkOutcome_aux (trap3_aux _ _ _ _)
  | _ => exact ht _ _

/-- One clock cycle in U-mode does the same with any other contents of `aux`. -/
private theorem rtlStep_aux (s : SocState) (a p : Stage3Aux) (hU : s.arch.privMode = PRIV_U) :
    ∃ a' p', rtlStep (setAux s a p) = setAux (rtlStep s) a' p' := by
  unfold rtlStep
  rw [show (setAux s a p).arch.stopped = s.arch.stopped from rfl, show (setAux s a p).phase = s.phase from rfl]
  cases s.arch.stopped with
  | true => exact ⟨a, p, rfl⟩
  | false =>
    cases s.phase with
    | fetch =>
      dsimp only
      rw [show translateStage3 (setAux s a p).arch (setAux s a p).arch.pc 4 .exec =
        translateStage3 s.arch s.arch.pc 4 .exec from rfl]
      cases translateStage3 s.arch s.arch.pc 4 .exec with
      | ok pa =>
        dsimp only
        cases inDramRange pa 4 <;> exact ⟨a, p, rfl⟩
      | _ => exact ⟨a, p, rfl⟩
    | decode => exact ⟨a, p, rfl⟩
    | exec =>
      obtain ⟨b, h⟩ := execDatapath_aux s a p hU
      refine ⟨a, b, ?_⟩
      dsimp only
      rw [h]; rfl
    | wb => exact ⟨p, p, rfl⟩

private theorem rtlRunUmode_aux (k : Nat) (s : SocState) (a p : Stage3Aux) :
    ∃ a' p', rtlRunUmode k (setAux s a p) = setAux (rtlRunUmode k s) a' p' := by
  induction k generalizing s a p with
  | zero => exact ⟨a, p, rfl⟩
  | succ k ih =>
    show ∃ a' p', rtlRunUmode k (rtlStepWhileUmode (setAux s a p)) =
      setAux (rtlRunUmode k (rtlStepWhileUmode s)) a' p'
    unfold rtlStepWhileUmode
    rw [show (setAux s a p).arch.privMode = s.arch.privMode from rfl]
    by_cases hU : s.arch.privMode = PRIV_U
    · obtain ⟨a', p', h⟩ := rtlStep_aux s a p hU
      rw [ite_eq_left (beq_iff_eq.mpr hU), ite_eq_left (beq_iff_eq.mpr hU), h]
      exact ih _ _ _
    · rw [ite_eq_right (fun h => hU (beq_iff_eq.mp h)), ite_eq_right (fun h => hU (beq_iff_eq.mp h))]
      exact ih _ _ _

/-- `rtl_cycle_vault_noninterference` without the clause `aux` of `LowEquiv3` on both sides. The two machines may have
    different values in `mscratch`, `menvcfg`, `senvcfg`, the S-mode trap CSRs and the offsets of the two counters.
    They still have the same signals in every clock cycle and stay equal in everything else that `SocLowEquiv` names,
    so user mode learns nothing about these registers. -/
theorem rtl_cycle_vault_noninterference_any_aux (k : Nat) (s1 s2 : SocState)
    (hPhase : s1.phase = .fetch) (hPmp : stage3PmpActive s1.arch) (hEq : SocLowEquiv s1 (withAuxOf s1 s2)) :
    let r1 := rtlRunUmode k s1
    let r2 := rtlRunUmode k s2
    SocLowEquiv r1 (withAuxOf r1 r2) ∧
    r1.lastSignals = r2.lastSignals ∧
    r1.merasure = r2.merasure ∧
    r1.mtoggle = r2.mtoggle := by
  have h := rtl_cycle_vault_noninterference k s1 (withAuxOf s1 s2) hPhase hPmp hEq
  obtain ⟨a, p, hr⟩ := rtlRunUmode_aux k s2 s1.arch.aux s1.pendingArch.aux
  rw [show withAuxOf s1 s2 = setAux s2 s1.arch.aux s1.pendingArch.aux from rfl, hr] at h
  exact ⟨{ h.1 with arch := { h.1.arch with aux := rfl }, pendingArch := { h.1.pendingArch with aux := rfl } }, h.2⟩

/-! ### Section 7: Multi-Instruction Stage-3 U-Mode Refinement (`rtlRunUmode (4 * n) = runStage3Umode n`) -/

set_option maxHeartbeats 1000000 in
/-- Under 8-entry Stage-3 PMP in U-mode, ANY instruction that both models decode alike
    (not `pp.mac61` or `pp.zeroize`) refines `stepStage3` identically over 4 cycles. -/
theorem rtl_umode_inst_refines_stepStage3 (s : SocState)
    (hPhase : s.phase = .fetch) (hPmp : stage3PmpActive s.arch) (hU : s.arch.privMode = PRIV_U)
    (hStdDec : ∀ pcPa, translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa → inDramRange pcPa 4 = true →
      decodeSoc (readU32 s.arch.mem pcPa) = .stage3 (decodeStage3 (readU32 s.arch.mem pcPa))) :
    (rtlRun 4 s).arch = stepStage3 s.arch ∧ (rtlRun 4 s).phase = .fetch := by
  by_cases hH : s.arch.stopped = true
  · have hr := rtlRun_halted_noop 4 s hH
    rw [hr.1, hr.2, hPhase]; unfold stepStage3; simp [hH]
  · have hHf : s.arch.stopped = false := Bool.eq_false_iff.mpr hH
    have h4 := rtlRun_4_fetch s hPhase hHf
    dsimp only at h4
    refine ⟨h4.1.trans ?_, h4.2⟩
    have hTrEq : translateStage3 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }) s.arch.pc 4 .exec =
                 translateStage3 s.arch s.arch.pc 4 .exec :=
      translateStage3_mcycle_indep s.arch s.arch.pc 4 .exec
    cases hTr : translateStage3 s.arch s.arch.pc 4 .exec with
    | pageFault => unfold stepStage3 execDatapath; simp [hHf, hTrEq, hTr, mkOutcome]
    | accessFault => unfold stepStage3 execDatapath; simp [hHf, hTrEq, hTr, mkOutcome]
    | misaligned => unfold stepStage3 execDatapath; simp [hHf, hTrEq, hTr, mkOutcome]
    | ok pcPa =>
      by_cases hDram : inDramRange pcPa 4 = true
      · simp only [hDram, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hCsrMin : ∀ csr, isSocExtensionCsr csr = true → PRIV_U < csrMinPriv csr := by
          intro csr hExt
          unfold isSocExtensionCsr isSocTelemetryCsr at hExt
          simp only [Bool.or_eq_true, beq_iff_eq] at hExt
          rcases hExt with rfl | rfl <;> decide
        -- Use rtl_inst_refines_stepStage3 directly whenever CSR isn't an extension CSR;
        -- when CSR IS an extension CSR, U-mode unconditionally traps with CAUSE_ILLEGAL_INSN in BOTH!
        unfold stepStage3 execDatapath
        simp only [hHf, Bool.false_eq_true, ↓reduceIte, hTrEq, hTr, hDram, Bool.not_true]
        have hWordEq : readU32 (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).mem pcPa = readU32 s.arch.mem pcPa := by
          have hMemEq : (bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }).mem = s.arch.mem := by
            unfold bumpWalk; split <;> rfl
          rw [hMemEq]
        rw [hWordEq, hStdDec pcPa hTr hDram]
        dsimp only; unfold execStage3Insn
        let stf := bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }
        have hUF : stf.privMode = PRIV_U := by rw [bumpWalk_privMode]; exact hU
        have hPmpF : stage3PmpActive stf := by unfold stf bumpWalk; split <;> exact hPmp
        have hPmpW : stage3PmpActive (bumpDataWalk stf) := by unfold bumpDataWalk; split <;> exact hPmpF
        have hUW : (bumpDataWalk stf).privMode = PRIV_U := by rw [bumpDataWalk_privMode]; exact hUF
        have hNotM : (bumpDataWalk stf).privMode = PRIV_M → False := by rw [hUW]; decide
        have hStwVG : (bumpDataWalk stf).privMode = PRIV_M ∨
            ∀ a, inVault a = true → pmpAllow8 (bumpDataWalk stf) (bumpDataWalk stf).privMode a PMP_R = false :=
          Or.inr fun a ha => stage3_pmp_denies_rom_and_vault _ _ hPmpW (by rw [hUW]; decide) a PMP_R (Or.inl rfl) (Or.inr ha)
        cases decodeStage3 (readU32 s.arch.mem pcPa) with
        | sfenceVma _ _ =>
          dsimp only
          by_cases hUb : sfenceIllegal stf.privMode stf.mstatus = true <;> (dsimp only [stf] at hUb; simp only [hUb, Bool.false_eq_true, ↓reduceIte, mkOutcome])
        | sret =>
          dsimp only
          by_cases hUb : sretIllegal stf.privMode stf.mstatus = true <;> (dsimp only [stf] at hUb; simp only [hUb, Bool.false_eq_true, ↓reduceIte, mkOutcome])
        | base baseOp =>
          unfold execBaseInsn
          cases baseOp with
          | lb rd _ _ =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 1 true (Or.inl rfl) hStwVG (fun h => by cases h)
          | lbu rd _ _ =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 1 false (Or.inl rfl) hStwVG (fun h => by cases h)
          | lh rd _ _ =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 2 true (Or.inr (Or.inl rfl)) hStwVG (fun h => by cases h)
          | lhu rd _ _ =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 2 false (Or.inr (Or.inl rfl)) hStwVG (fun h => by cases h)
          | lw rd _ _ =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 4 true (Or.inr (Or.inr (Or.inl rfl))) hStwVG (fun h => by cases h)
          | lwu rd _ _ =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 4 false (Or.inr (Or.inr (Or.inl rfl))) hStwVG (fun h => by cases h)
          | ld rd _ _ =>
            exact hwDoLoad_nextArch_eq_spec s stf _ rd _ 8 false (Or.inr (Or.inr (Or.inr rfl))) hStwVG
              (fun _ hM => False.elim (hNotM hM))
          | sb _ _ _ =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 1 (Or.inl rfl) (fun h => by cases h)
          | sh _ _ _ =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 2 (Or.inr (Or.inl rfl)) (fun h => by cases h)
          | sw _ _ _ =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 4 (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h)
          | sd _ _ _ =>
            exact hwDoStore_nextArch_eq_spec s stf _ _ _ 8 (Or.inr (Or.inr (Or.inr rfl)))
              (fun _ hM => False.elim (hNotM hM))
          | jal _ off =>
            dsimp only
            cases jumpMisaligned (s.arch.pc + off.signExtend 64) <;> rfl
          | jalr _ _ _ =>
            dsimp only
            split <;> rfl
          | beq _ _ off | bne _ _ off | blt _ _ off | bge _ _ off | bltu _ _ off | bgeu _ _ off =>
            dsimp only
            split <;> rfl
          | csrrw _ _ csr | csrrwi _ _ csr =>
            dsimp only
            by_cases hExt : isSocExtensionCsr csr = true
            · have hLt : decide (stf.privMode < csrPriv stf.mstatus csr) = true := by
                rw [hUF]; exact decide_eq_true (csrPriv_of_lt _ (hCsrMin csr hExt))
              dsimp only [stf] at hLt
              simp only [hLt, Bool.true_or, ↓reduceIte, mkOutcome]
            · have hExtF : isSocExtensionCsr csr = false := Bool.eq_false_iff.mpr hExt
              rw [socCsrExists_std _ hExtF]
              by_cases hTrC : (stf.privMode < csrPriv stf.mstatus csr || csrReadOnly csr || !csrExists csr) = true <;> dsimp only [stf] at hTrC
              · simp only [hTrC, ↓reduceIte, mkOutcome]
              · simp only [hTrC, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                           readSocCsr_std _ _ csr hExtF]
          | csrrs _ rs1 csr | csrrc _ rs1 csr | csrrsi _ rs1 csr | csrrci _ rs1 csr =>
            dsimp only
            by_cases hExt : isSocExtensionCsr csr = true
            · have hLt : decide (stf.privMode < csrPriv stf.mstatus csr) = true := by
                rw [hUF]; exact decide_eq_true (csrPriv_of_lt _ (hCsrMin csr hExt))
              dsimp only [stf] at hLt
              simp only [hLt, Bool.true_or, ↓reduceIte, mkOutcome]
            · have hExtF : isSocExtensionCsr csr = false := Bool.eq_false_iff.mpr hExt
              rw [socCsrExists_std _ hExtF]
              by_cases hTrC : (stf.privMode < csrPriv stf.mstatus csr || (rs1 != 0#5 && csrReadOnly csr) || !csrExists csr) = true <;> dsimp only [stf] at hTrC
              · simp only [hTrC, ↓reduceIte, mkOutcome]
              · simp only [hTrC, Bool.false_eq_true, ↓reduceIte]
                by_cases hZ : (rs1 != 0#5) = true <;>
                  simp only [hZ, Bool.false_eq_true, ↓reduceIte, mkOutcome,
                             readSocCsr_std _ _ csr hExtF]
          | wfi =>
            dsimp only
            by_cases hUb : wfiIllegal stf.privMode stf.mstatus = true <;> (dsimp only [stf] at hUb; simp only [hUb, Bool.false_eq_true, ↓reduceIte, mkOutcome])
          | mret =>
            dsimp only
            by_cases hNm : (stf.privMode != PRIV_M) = true <;> (dsimp only [stf] at hNm; simp only [hNm, Bool.false_eq_true, ↓reduceIte, mkOutcome])
          | _ => rfl
        | _ => rfl
      · have hDramF : inDramRange pcPa 4 = false := Bool.eq_false_iff.mpr hDram
        simp only [hDramF, Bool.not_false, ↓reduceIte]
        unfold stepStage3 execDatapath
        simp [hHf, hTrEq, hTr, hDramF, mkOutcome]

/-- The instruction fetched in state `st`, if the fetch succeeds, is one that the SoC and
    `Stage3Isa` decode to the same instruction. This fails exactly for the words of `pp.mac61` and
    `pp.zeroize`, which `decodeStage3` treats as illegal. -/
def StdFetch (st : Stage3State) : Prop :=
  ∀ pcPa, translateStage3 st st.pc 4 .exec = .ok pcPa → inDramRange pcPa 4 = true →
    decodeSoc (readU32 st.mem pcPa) = .stage3 (decodeStage3 (readU32 st.mem pcPa))

private theorem rtlRunUmode_4_eq_step (st : SocState) (hp : st.phase = .fetch)
    (hP : stage3PmpActive st.arch) (hStd : st.arch.privMode = PRIV_U → StdFetch st.arch) :
    (rtlRunUmode 4 st).arch = stepStage3WhileUmode st.arch ∧ (rtlRunUmode 4 st).phase = .fetch := by
  unfold stepStage3WhileUmode
  by_cases hU : st.arch.privMode = PRIV_U
  · have hEqU : (st.arch.privMode == PRIV_U) = true := beq_iff_eq.mpr hU
    have hStepU : ∀ x : SocState, x.arch.privMode = PRIV_U → rtlStepWhileUmode x = rtlStep x := by
      intro x hx; unfold rtlStepWhileUmode; simp [hx]
    have h4eq : rtlRunUmode 4 st = rtlRun 4 st := by
      change rtlStepWhileUmode (rtlStepWhileUmode (rtlStepWhileUmode (rtlStepWhileUmode st))) =
             rtlStep (rtlStep (rtlStep (rtlStep st)))
      rw [hStepU st hU]
      have hA1 : (rtlStep st).arch = st.arch := rtlStep_non_wb_arch st (by rw [hp]; intro h; cases h)
      rw [hStepU (rtlStep st) (by rw [hA1]; exact hU)]
      have hA2 : (rtlStep (rtlStep st)).arch = st.arch := by
        by_cases hH : st.arch.stopped = true
        · exact (rtlRun_halted_noop 2 st hH).1
        · have hP1 := rtlStep_phase_fetch st (Bool.eq_false_iff.mpr hH) hp
          exact (rtlStep_non_wb_arch (rtlStep st) (by rw [hP1]; intro h; cases h)).trans hA1
      rw [hStepU (rtlStep (rtlStep st)) (by rw [hA2]; exact hU)]
      have hA3 : (rtlStep (rtlStep (rtlStep st))).arch = st.arch := by
        by_cases hH : st.arch.stopped = true
        · exact (rtlRun_halted_noop 3 st hH).1
        · have hHf := Bool.eq_false_iff.mpr hH
          have hP1 := rtlStep_phase_fetch st hHf hp
          have hH1 : (rtlStep st).arch.stopped = false := by rw [hA1]; exact hHf
          have hP2 := rtlStep_phase_decode (rtlStep st) hH1 hP1
          exact (rtlStep_non_wb_arch (rtlStep (rtlStep st)) (by rw [hP2]; intro h; cases h)).trans hA2
      rw [hStepU (rtlStep (rtlStep (rtlStep st))) (by rw [hA3]; exact hU)]
    rw [h4eq, hEqU]; simp only [↓reduceIte]
    exact rtl_umode_inst_refines_stepStage3 st hp hP hU (hStd hU)
  · have hNeqU : (st.arch.privMode == PRIV_U) = false := beq_false_of_ne hU
    simp [rtlRunUmode, rtlStepWhileUmode, hNeqU, hp]

private theorem rtlRunUmode_4_preserves_stage3Pmp (st : SocState) (hp : st.phase = .fetch)
    (hP : stage3PmpActive st.arch) : stage3PmpActive (rtlRunUmode 4 st).arch := by
  by_cases hU : st.arch.privMode = PRIV_U
  · have hInv0 : Stage3PmpSocInv st := ⟨hP, by rw [hp]; intro hC; cases hC⟩
    have hRefl : SocLowEquiv st st :=
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩,
       rfl, rfl, rfl, rfl, rfl,
       ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩,
       rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have s1 := rtlStepWhileUmode_preserves_inv st st hInv0 hRefl
    have s2 := rtlStepWhileUmode_preserves_inv _ _ s1.2 s1.1
    have s3 := rtlStepWhileUmode_preserves_inv _ _ s2.2 s2.1
    have s4 := rtlStepWhileUmode_preserves_inv _ _ s3.2 s3.1
    exact s4.2.1
  · have hNeqU : (st.arch.privMode == PRIV_U) = false := beq_false_of_ne hU
    simpa [rtlRunUmode, rtlStepWhileUmode, hNeqU] using hP

/-- **Headline Theorem 11 (`rtl_n_umode_insts_refines_runStage3`)**:
    For every `n`, `4 * n` clock cycles of the SoC in U-mode give the same architectural state as
    `runStage3Umode n`, provided that every instruction fetched in U-mode during those `n` steps is
    a standard Stage-3 instruction (`StdFetch`).

    `hStd` is a hypothesis about the states this run reaches, not about all states. The condition
    is needed: on a word such as `pp.mac61` the SoC computes a tag while `Stage3Isa` raises an
    illegal-instruction trap. `rtl_umode_code_refines_runStage3` below replaces `hStd` by a
    decidable check on the initial memory. -/
theorem rtl_n_umode_insts_refines_runStage3 (n : Nat) (s : SocState)
    (hPhase : s.phase = .fetch) (hPmp : stage3PmpActive s.arch)
    (hStd : ∀ i, i < n → (runStage3Umode i s.arch).privMode = PRIV_U →
      StdFetch (runStage3Umode i s.arch)) :
    (rtlRunUmode (4 * n) s).arch = runStage3Umode n s.arch ∧ (rtlRunUmode (4 * n) s).phase = .fetch := by
  induction n generalizing s with
  | zero => simp [rtlRunUmode, runStage3Umode, hPhase]
  | succ k ih =>
    have hSplit : 4 * (k + 1) = 4 + 4 * k := by omega
    have hAdd : ∀ a b st, rtlRunUmode (a + b) st = rtlRunUmode b (rtlRunUmode a st) := by
      intro a
      induction a with
      | zero => intro b st; simp [rtlRunUmode]
      | succ j ihj =>
        intro b st
        have : j + 1 + b = (j + b) + 1 := by omega
        rw [this]; exact ihj b (rtlStepWhileUmode st)
    rw [hSplit, hAdd 4 (4 * k) s]
    have hStep := rtlRunUmode_4_eq_step s hPhase hPmp (hStd 0 (Nat.succ_pos k))
    have hPmpNext := rtlRunUmode_4_preserves_stage3Pmp s hPhase hPmp
    have hRest := ih (rtlRunUmode 4 s) hStep.2 hPmpNext (fun i hi => by
      rw [hStep.1]; exact hStd (i + 1) (Nat.succ_lt_succ hi))
    rw [hStep.1] at hRest
    exact hRest

/-- `StdFetch` is not automatic: the SoC executes `pp.mac61`, and `Stage3Isa` treats it as illegal. -/
theorem decodeSoc_ppMac61_not_stage3 (rd rs1 rs2 rs3 : BitVec 5) :
    decodeSoc (encPpMac61 rd rs1 rs2 rs3) ≠ .stage3 (decodeStage3 (encPpMac61 rd rs1 rs2 rs3)) := by
  rw [decodeSoc_encPpMac61]; intro h; cases h

/-- `decodeSoc` and `decodeStage3` agree on the 32-bit word at physical address `pa`. -/
def stdWordAt (mem : BitVec 64 → BitVec 8) (pa : BitVec 64) : Bool :=
  decodeSoc (readU32 mem pa) == .stage3 (decodeStage3 (readU32 mem pa))

/-- Decidable check of the two pages that Stage-3 PMP makes executable in U-mode
    (`0x8000_2000..0x8000_2FFF` and `0x8000_4000..0x8000_4FFF`): the SoC and `Stage3Isa` decode every
    32-bit word inside them alike. Every byte offset is checked. Multiples of 4 would be enough, since `pc`
    is always one (`runStage3_pc_aligned`). -/
def UmodeCodeStd (mem : BitVec 64 → BitVec 8) : Prop :=
  ∀ i, i < 4093 →
    stdWordAt mem (0x80002000#64 + BitVec.ofNat 64 i) = true ∧
    stdWordAt mem (0x80004000#64 + BitVec.ofNat 64 i) = true

/-- Under `stage3PmpActive`, a byte that U-mode may execute lies in one of the two code pages. -/
theorem stage3_umode_exec_in_code_pages (st : Stage3State) (hPmp : stage3PmpActive st)
    (a : BitVec 64) (h : pmpAllow8 st PRIV_U a PMP_X = true) :
    inUCode a = true ∨ inDomBCode a = true := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  unfold pmpAllow8 pmpAllow8Raw at h
  rw [hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7] at h
  dsimp only at h
  have hm2 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 16 8) STAGE3_PMPADDR1 STAGE3_PMPADDR2 a = inUCode a :=
    stage1_napot2_iff a
  have hm4 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 32 8) STAGE3_PMPADDR3 STAGE3_PMPADDR4 a = inDomBCode a :=
    stage3_napot4_iff a
  rw [hm2, hm4] at h
  generalize pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 0 8) 0#64 STAGE3_PMPADDR0 a = b0 at h
  generalize pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 8 8) STAGE3_PMPADDR0 STAGE3_PMPADDR1 a = b1 at h
  generalize pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 24 8) STAGE3_PMPADDR2 STAGE3_PMPADDR3 a = b3 at h
  generalize pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 40 8) STAGE3_PMPADDR4 STAGE3_PMPADDR5 a = b5 at h
  generalize pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 48 8) STAGE3_PMPADDR5 STAGE3_PMPADDR6 a = b6 at h
  generalize pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 56 8) STAGE3_PMPADDR6 STAGE3_PMPADDR7 a = b7 at h
  generalize inUCode a = b2 at h ⊢
  generalize inDomBCode a = b4 at h ⊢
  revert h; revert b0 b1 b2 b3 b4 b5 b6 b7; decide

/-- Under `stage3PmpActive`, U-mode may not write any byte of the two code pages. -/
theorem stage3_umode_code_pages_not_writable (st : Stage3State) (hPmp : stage3PmpActive st)
    (a : BitVec 64) (hCode : inUCode a = true ∨ inDomBCode a = true) :
    pmpAllow8 st PRIV_U a PMP_W = false := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  unfold pmpAllow8 pmpAllow8Raw
  rw [hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
  dsimp only
  have hm2 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 16 8) STAGE3_PMPADDR1 STAGE3_PMPADDR2 a = inUCode a :=
    stage1_napot2_iff a
  have hm3 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 24 8) STAGE3_PMPADDR2 STAGE3_PMPADDR3 a = inUData a :=
    stage1_napot3_iff a
  have hm4 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 32 8) STAGE3_PMPADDR3 STAGE3_PMPADDR4 a = inDomBCode a :=
    stage3_napot4_iff a
  have hDisj : (inUCode a = true ∨ inDomBCode a = true) → inUData a = false := by
    unfold inUCode inDomBCode inUData
    simp only [Bool.and_eq_true, Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not,
               BitVec.le_def, BitVec.toNat_ofNat]
    omega
  rw [hm2, hm3, hm4, hDisj hCode]
  generalize pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 0 8) 0#64 STAGE3_PMPADDR0 a = b0
  generalize pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 8 8) STAGE3_PMPADDR0 STAGE3_PMPADDR1 a = b1
  generalize pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 40 8) STAGE3_PMPADDR4 STAGE3_PMPADDR5 a = b5
  generalize pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 48 8) STAGE3_PMPADDR5 STAGE3_PMPADDR6 a = b6
  generalize pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 56 8) STAGE3_PMPADDR6 STAGE3_PMPADDR7 a = b7
  generalize inUCode a = b2 at hCode ⊢
  generalize inDomBCode a = b4 at hCode ⊢
  revert hCode; revert b0 b1 b2 b4 b5 b6 b7; decide

private theorem writeReg3_mem (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) :
    (writeReg3 st rd v).mem = st.mem := by
  unfold writeReg3; split <;> rfl

private theorem trap3_mem (st : Stage3State) (c tv : BitVec 64) : (trap3 st c tv).mem = st.mem := by
  unfold trap3; dsimp only; split <;> rfl

private theorem bumpWalk_mem (st : Stage3State) : (bumpWalk st).mem = st.mem := by
  unfold bumpWalk; split <;> rfl

private theorem bumpDataWalk_mem (st : Stage3State) : (bumpDataWalk st).mem = st.mem := by
  unfold bumpDataWalk; split <;> rfl

private theorem pmpCheckCfg_le_m (p : BitVec 2) (c m : BitVec 8) (h : pmpCheckCfg PRIV_M c m = false) :
    pmpCheckCfg p c m = false := by
  unfold pmpCheckCfg at *
  revert h
  cases (c &&& PMP_L != 0#8) <;> cases (p == PRIV_M) <;> simp

private theorem pmpAllow8Raw_le_m (p : BitVec 2) (c a0 a1 a2 a3 a4 a5 a6 a7 a : BitVec 64) (m : BitVec 8)
    (h : pmpAllow8Raw PRIV_M c a0 a1 a2 a3 a4 a5 a6 a7 a m = false) :
    pmpAllow8Raw p c a0 a1 a2 a3 a4 a5 a6 a7 a m = false := by
  unfold pmpAllow8Raw at *
  dsimp only at *
  repeat' split
  all_goals simp_all [pmpCheckCfg_le_m]

/-- What PMP denies for the mode of the hart it also denies for the effective mode of a load or store. -/
private theorem pmpAllow8_dataView_deny (st : Stage3State) (a : BitVec 64) (m : BitVec 8)
    (h : pmpAllow8 st st.privMode a m = false) :
    pmpAllow8 st.dataView st.dataView.privMode a m = false := by
  by_cases hM : st.privMode = PRIV_M
  · rw [hM] at h; exact pmpAllow8Raw_le_m _ _ _ _ _ _ _ _ _ _ _ _ h
  · rw [dataView_of_ne_m hM]; exact h

private theorem stage3LoadSpec_mem (st : Stage3State) (nextPc : BitVec 64) (rd : BitVec 5)
    (va : BitVec 64) (w : Nat) (sgn : Bool) :
    (stage3LoadSpec st nextPc rd va w sgn).mem = st.mem := by
  unfold stage3LoadSpec; dsimp only
  repeat' split
  all_goals first | rw [trap3_mem, bumpDataWalk_mem] | rw [writeReg3_mem, bumpDataWalk_mem]

/-- A store leaves every byte that PMP does not let it write unchanged. -/
private theorem stage3StoreSpec_mem_frame (st : Stage3State) (nextPc va val : BitVec 64) (w : Nat)
    (a : BitVec 64) (hDeny : pmpAllow8 (bumpDataWalk st).dataView (bumpDataWalk st).dataView.privMode a PMP_W = false) :
    (stage3StoreSpec st nextPc va val w).mem a = st.mem a := by
  have hne : ∀ p, pmpAllow8 (bumpDataWalk st).dataView (bumpDataWalk st).dataView.privMode p PMP_W = true → (a == p) = false := by
    intro p hp; apply beq_false_of_ne; intro h; rw [← h, hDeny] at hp; cases hp
  unfold stage3StoreSpec; dsimp only
  cases hT : translateStage3 (bumpDataWalk st).dataView va w .write with
  | pageFault => dsimp only; rw [trap3_mem, bumpDataWalk_mem]
  | accessFault => dsimp only; rw [trap3_mem, bumpDataWalk_mem]
  | misaligned => dsimp only; rw [trap3_mem, bumpDataWalk_mem]
  | ok pa =>
    have hAllow := translateStage3_ok_implies_pmp _ _ _ _ _ hT
    dsimp only
    split
    · have h0 := hne _ hAllow
      split
      · rename_i st2 hs
        split at hs
        · cases hs; simp only [bumpDataWalk_mem]
        · split at hs
          · cases hs; simp only [bumpDataWalk_mem]
          · split at hs
            · cases hs; simp only [bumpDataWalk_mem, writeByte, h0, Bool.false_eq_true, ↓reduceIte]
            · cases hs
      · rw [trap3_mem, bumpDataWalk_mem]
    · simp only [pmpAllow8Range, accessToPmpMask, Bool.and_eq_true] at hAllow
      split
      · simp only [bumpDataWalk_mem, writeU16, writeByte, hne _ hAllow.1, hne _ hAllow.2,
                   Bool.false_eq_true, ↓reduceIte]
      · rw [trap3_mem, bumpDataWalk_mem]
    · simp only [pmpAllow8Range, accessToPmpMask, Bool.and_eq_true] at hAllow
      split
      · simp only [bumpDataWalk_mem, writeU32, writeByte, hne _ hAllow.1.1.1, hne _ hAllow.1.1.2,
                   hne _ hAllow.1.2, hne _ hAllow.2, Bool.false_eq_true, ↓reduceIte]
      · rw [trap3_mem, bumpDataWalk_mem]
    · simp only [pmpAllow8Range, accessToPmpMask, Bool.and_eq_true] at hAllow
      split
      · simp only [bumpDataWalk_mem, writeU64, writeByte,
                   hne _ hAllow.1.1.1.1.1.1.1.1, hne _ hAllow.1.1.1.1.1.1.1.2, hne _ hAllow.1.1.1.1.1.1.2,
                   hne _ hAllow.1.1.1.1.1.2, hne _ hAllow.1.1.1.1.2, hne _ hAllow.1.1.1.2,
                   hne _ hAllow.1.1.2, hne _ hAllow.1.2, Bool.false_eq_true, ↓reduceIte]
      · rw [trap3_mem, bumpDataWalk_mem]
    · rw [trap3_mem, bumpDataWalk_mem]

/-- One Stage-3 step leaves every byte unchanged that PMP does not let the current privilege mode
    write. -/
theorem stepStage3_mem_frame (st : Stage3State) (a : BitVec 64)
    (hDeny : pmpAllow8 st st.privMode a PMP_W = false) :
    (stepStage3 st).mem a = st.mem a := by
  unfold stepStage3
  split
  · rfl
  · dsimp only
    generalize hStf : bumpWalk { st with mcycle := st.mcycle + 1 } = stf
    have hMem : stf.mem = st.mem := by rw [← hStf, bumpWalk_mem]
    have hDenyW : pmpAllow8 (bumpDataWalk stf).dataView (bumpDataWalk stf).dataView.privMode a PMP_W = false := by
      apply pmpAllow8_dataView_deny
      rw [← hStf]; unfold bumpDataWalk bumpWalk; dsimp only; split <;> (try split) <;> exact hDeny
    have hStore : ∀ nextPc va val w, (stage3StoreSpec stf nextPc va val w).mem a = st.mem a := by
      intro nextPc va val w; rw [stage3StoreSpec_mem_frame stf nextPc va val w a hDenyW, hMem]
    have hLoad : ∀ nextPc rd va w sgn, (stage3LoadSpec stf nextPc rd va w sgn).mem a = st.mem a := by
      intro nextPc rd va w sgn; rw [stage3LoadSpec_mem, hMem]
    split
    · rw [trap3_mem, hMem]
    · rw [trap3_mem, hMem]
    · rw [trap3_mem, hMem]
    · split
      · rw [trap3_mem, hMem]
      · split
        case h_18 insn _ =>
          cases insn
          case lb => exact hLoad _ _ _ 1 true
          case lbu => exact hLoad _ _ _ 1 false
          case lh => exact hLoad _ _ _ 2 true
          case lhu => exact hLoad _ _ _ 2 false
          case lw => exact hLoad _ _ _ 4 true
          case lwu => exact hLoad _ _ _ 4 false
          case ld => exact hLoad _ _ _ 8 false
          case sb => exact hStore _ _ _ 1
          case sh => exact hStore _ _ _ 2
          case sw => exact hStore _ _ _ 4
          case sd => exact hStore _ _ _ 8
          all_goals
            dsimp only
            repeat' split
            all_goals simp only [trap3_mem, writeCsr3_mem, writeReg3_mem, hMem]
        all_goals
          repeat' split
          all_goals simp only [trap3_mem, writeReg3_mem, hMem]

private theorem code_page_byte (base : BitVec 64) (i k : Nat) (hBase : base.toNat ≤ 0x80004000)
    (hi : i < 4093) (hk : k < 4) :
    (base + BitVec.ofNat 64 i + BitVec.ofNat 64 k).toNat = base.toNat + i + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- `UmodeCodeStd` gives `StdFetch` in every U-mode state. -/
theorem stdFetch_of_umodeCodeStd (st : Stage3State) (hPmp : stage3PmpActive st)
    (hU : st.privMode = PRIV_U) (hCode : UmodeCodeStd st.mem) : StdFetch st := by
  intro pcPa hTr _
  have hAllow := translateStage3_ok_implies_pmp _ _ _ _ _ hTr
  rw [hU] at hAllow
  simp only [pmpAllow8Range, accessToPmpMask, Bool.and_eq_true] at hAllow
  have h0 := stage3_umode_exec_in_code_pages st hPmp _ hAllow.1.1.1
  have h3 := stage3_umode_exec_in_code_pages st hPmp _ hAllow.2
  have hAt : ∀ base : BitVec 64, base.toNat ≤ pcPa.toNat → pcPa.toNat < base.toNat + 4093 →
      pcPa = base + BitVec.ofNat 64 (pcPa.toNat - base.toNat) := by
    intro base h1 h2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := pcPa.isLt; omega
  have hWord : stdWordAt st.mem pcPa = true := by
    unfold inUCode inDomBCode at h0 h3
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add,
               BitVec.toNat_ofNat] at h0 h3
    rcases h0 with h0 | h0
    · have hR : pcPa.toNat - 0x80002000 < 4093 := by omega
      have h := hCode _ hR
      rw [hAt 0x80002000#64 (by simp only [BitVec.toNat_ofNat]; omega)
            (by simp only [BitVec.toNat_ofNat]; omega)]
      exact h.1
    · have hR : pcPa.toNat - 0x80004000 < 4093 := by omega
      have h := hCode _ hR
      rw [hAt 0x80004000#64 (by simp only [BitVec.toNat_ofNat]; omega)
            (by simp only [BitVec.toNat_ofNat]; omega)]
      exact h.2
  exact beq_iff_eq.mp hWord

private theorem code_word_unchanged (st st' : Stage3State)
    (hSame : ∀ a, (inUCode a = true ∨ inDomBCode a = true) → st'.mem a = st.mem a)
    (hCode : UmodeCodeStd st.mem) : UmodeCodeStd st'.mem := by
  intro i hi
  have hOld := hCode i hi
  have hA : ∀ k, k < 4 → st'.mem (0x80002000#64 + BitVec.ofNat 64 i + BitVec.ofNat 64 k) =
      st.mem (0x80002000#64 + BitVec.ofNat 64 i + BitVec.ofNat 64 k) := by
    intro k hk; apply hSame; left
    unfold inUCode
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, BitVec.le_def, BitVec.le_def,
        code_page_byte _ i k (by decide) hi hk]
    simp only [BitVec.toNat_ofNat]; omega
  have hB : ∀ k, k < 4 → st'.mem (0x80004000#64 + BitVec.ofNat 64 i + BitVec.ofNat 64 k) =
      st.mem (0x80004000#64 + BitVec.ofNat 64 i + BitVec.ofNat 64 k) := by
    intro k hk; apply hSame; right
    unfold inDomBCode
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, BitVec.le_def, BitVec.le_def,
        code_page_byte _ i k (by decide) hi hk]
    simp only [BitVec.toNat_ofNat]; omega
  have hWA : readU32 st'.mem (0x80002000#64 + BitVec.ofNat 64 i) =
      readU32 st.mem (0x80002000#64 + BitVec.ofNat 64 i) := by
    unfold readU32
    have h0 := hA 0 (by omega); rw [BitVec.add_zero] at h0
    rw [h0, hA 1 (by omega), hA 2 (by omega), hA 3 (by omega)]
  have hWB : readU32 st'.mem (0x80004000#64 + BitVec.ofNat 64 i) =
      readU32 st.mem (0x80004000#64 + BitVec.ofNat 64 i) := by
    unfold readU32
    have h0 := hB 0 (by omega); rw [BitVec.add_zero] at h0
    rw [h0, hB 1 (by omega), hB 2 (by omega), hB 3 (by omega)]
  unfold stdWordAt at hOld ⊢; rw [hWA, hWB]; exact hOld

/-- Along a U-mode run, the PMP setup stays in force and the code pages keep passing
    `UmodeCodeStd`: U-mode can change neither. -/
theorem runStage3Umode_preserves_code (n : Nat) (st : Stage3State) (hPmp : stage3PmpActive st)
    (hCode : UmodeCodeStd st.mem) :
    stage3PmpActive (runStage3Umode n st) ∧ UmodeCodeStd (runStage3Umode n st).mem := by
  induction n generalizing st with
  | zero => exact ⟨hPmp, hCode⟩
  | succ k ih =>
    refine ih _ ?_ ?_
    · have h := rtlRunUmode_4_preserves_stage3Pmp { arch := st } rfl hPmp
      rwa [(rtlRunUmode_4_eq_step { arch := st } rfl hPmp
        (fun hU => stdFetch_of_umodeCodeStd st hPmp hU hCode)).1] at h
    · unfold stepStage3WhileUmode
      split
      · rename_i hU
        have hU : st.privMode = PRIV_U := beq_iff_eq.mp hU
        refine code_word_unchanged st _ (fun a ha => stepStage3_mem_frame st a ?_) hCode
        rw [hU]; exact stage3_umode_code_pages_not_writable st hPmp a ha
      · exact hCode

/-- Theorem 11 with a hypothesis that can be checked on the program: if the two U-mode code pages
    of the initial memory pass `UmodeCodeStd`, the SoC and `runStage3Umode` agree for every `n`,
    whatever the initial registers, `pc`, `satp` and data memory are. -/
theorem rtl_umode_code_refines_runStage3 (n : Nat) (s : SocState)
    (hPhase : s.phase = .fetch) (hPmp : stage3PmpActive s.arch)
    (hCode : UmodeCodeStd s.arch.mem) :
    (rtlRunUmode (4 * n) s).arch = runStage3Umode n s.arch ∧ (rtlRunUmode (4 * n) s).phase = .fetch :=
  rtl_n_umode_insts_refines_runStage3 n s hPhase hPmp fun i _ hU =>
    have h := runStage3Umode_preserves_code i s.arch hPmp hCode
    stdFetch_of_umodeCodeStd _ h.1 hU h.2

/-- Five-instruction Domain A program for the witness below: store 42 to the data page, load it
    back, and loop. -/
def umodeWitnessProg : List (BitVec 32) :=
  [ encAuipc 11#5 1#20        -- x11 := pc + 0x1000 = 0x8000_3000 (Domain A data page)
  , encAddi 10#5 0#5 42#12    -- x10 := 42
  , encSd 11#5 10#5 0#12      -- mem[x11] := x10
  , encLd 12#5 11#5 0#12      -- x12 := mem[x11]
  , encJal 0#5 (-8#21) ]      -- back to the store

/-- U-mode SoC state with the Stage-3 PMP setup, about to run `umodeWitnessProg`. -/
def umodeWitnessState : SocState :=
  let arch : Stage3State := {
    pc := 0x80002000#64,
    mem := initStage3Mem [] umodeWitnessProg [],
    pmpcfg0 := STAGE3_PMPCFG0,
    pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1,
    pmpaddr2 := STAGE3_PMPADDR2, pmpaddr3 := STAGE3_PMPADDR3,
    pmpaddr4 := STAGE3_PMPADDR4, pmpaddr5 := STAGE3_PMPADDR5,
    pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7,
    privMode := PRIV_U
  }
  { arch := arch, pendingArch := arch }

private theorem umodeWitness_mem_zero (a : BitVec 64) (hLo : 0x80002014 ≤ a.toNat) :
    umodeWitnessState.arch.mem a = 0#8 := by
  change initStage3Mem [] umodeWitnessProg [] a = 0#8
  have hNil : ∀ base, loadWordListByte base [] a = none := by
    intro base; unfold loadWordListByte; split <;> rfl
  have hA : loadWordListByte DOMA_CODE_BASE umodeWitnessProg a = none := by
    unfold loadWordListByte
    split
    · rfl
    · have hLt := a.isLt
      have hIdx : umodeWitnessProg.length ≤ (a - DOMA_CODE_BASE).toNat / 4 := by
        simp only [umodeWitnessProg, DOMA_CODE_BASE, List.length_cons, List.length_nil,
                   BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      simp only [List.getElem?_eq_none hIdx]
  unfold initStage3Mem
  simp only [hNil, hA]

private theorem umodeWitness_code_ok : UmodeCodeStd umodeWitnessState.arch.mem := by
  have hZero : ∀ pa : BitVec 64, 0x80002014 ≤ pa.toNat → pa.toNat < 0x80005000 →
      stdWordAt umodeWitnessState.arch.mem pa = true := by
    intro pa hLo hHi
    have hAt : ∀ k, k < 4 → umodeWitnessState.arch.mem (pa + BitVec.ofNat 64 k) = 0#8 := by
      intro k hk; apply umodeWitness_mem_zero
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hW : readU32 umodeWitnessState.arch.mem pa = 0#32 := by
      unfold readU32
      rw [umodeWitness_mem_zero pa hLo, hAt 1 (by omega), hAt 2 (by omega), hAt 3 (by omega)]; rfl
    unfold stdWordAt; rw [hW]; decide
  intro i hi
  constructor
  · by_cases h20 : i < 20
    · have hAll : ∀ j : Fin 20, stdWordAt umodeWitnessState.arch.mem
          (0x80002000#64 + BitVec.ofNat 64 j.val) = true := by decide
      exact hAll ⟨i, h20⟩
    · apply hZero <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  · apply hZero <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

/-- Non-vacuity witness for Theorem 11 and `rtl_umode_code_refines_runStage3`: `umodeWitnessState`
    satisfies every hypothesis for every `n`, and five instructions (20 clock cycles) of the SoC
    really execute: the machine is still in U-mode, has stored 42 and loaded it back into `x12`, and
    has jumped back to the store. -/
theorem nonvacuous_rtl_n_umode_insts_refines_runStage3_witness :
    umodeWitnessState.phase = .fetch ∧
    umodeWitnessState.arch.privMode = PRIV_U ∧
    stage3PmpActive umodeWitnessState.arch ∧
    UmodeCodeStd umodeWitnessState.arch.mem ∧
    (∀ i, (runStage3Umode i umodeWitnessState.arch).privMode = PRIV_U →
      StdFetch (runStage3Umode i umodeWitnessState.arch)) ∧
    (rtlRunUmode (4 * 5) umodeWitnessState).arch = runStage3Umode 5 umodeWitnessState.arch ∧
    (rtlRunUmode (4 * 5) umodeWitnessState).arch.privMode = PRIV_U ∧
    (rtlRunUmode (4 * 5) umodeWitnessState).arch.trapped = false ∧
    (rtlRunUmode (4 * 5) umodeWitnessState).arch.pc = 0x80002008#64 ∧
    (rtlRunUmode (4 * 5) umodeWitnessState).arch.regs 12#5 = 42#64 ∧
    (rtlRunUmode (4 * 5) umodeWitnessState).arch.mem 0x80003000#64 = 42#8 := by
  have hPmp : stage3PmpActive umodeWitnessState.arch := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hRun := (rtl_umode_code_refines_runStage3 5 umodeWitnessState rfl hPmp umodeWitness_code_ok).1
  refine ⟨rfl, rfl, hPmp, umodeWitness_code_ok, fun i hU => ?_, hRun, ?_⟩
  · have h := runStage3Umode_preserves_code i _ hPmp umodeWitness_code_ok
    exact stdFetch_of_umodeCodeStd _ h.1 hU h.2
  · rw [hRun]; decide

/-- Non-vacuity witness (`CNL-20261209-F1FD` Layer 3): concrete Stage-3 U-mode `SocState`s
    holding distinct Secret Vault bytes (`0xAA` vs `0x55` at `VAULT_BASE`) satisfy every
    hypothesis of `rtl_cycle_vault_noninterference` (`phase = .fetch`, `stage3PmpActive`,
    `SocLowEquiv`) and produce identical observable hardware wires and Landauer counters over
    4 clock cycles. -/
theorem nonvacuous_rtl_cycle_vault_noninterference_witness :
    ∃ s1 s2 : SocState,
      s1.phase = .fetch ∧
      s1.arch.privMode = PRIV_U ∧
      stage3PmpActive s1.arch ∧
      SocLowEquiv s1 s2 ∧
      s1.arch.mem VAULT_BASE ≠ s2.arch.mem VAULT_BASE ∧
      (rtlRunUmode 4 s1).lastSignals = (rtlRunUmode 4 s2).lastSignals ∧
      (rtlRunUmode 4 s1).merasure = (rtlRunUmode 4 s2).merasure ∧
      (rtlRunUmode 4 s1).mtoggle = (rtlRunUmode 4 s2).mtoggle := by
  let mkArch (sec : BitVec 8) : Stage3State := {
    pc := 0x80002000#64,
    mem := writeByte (initStage3Mem [] [0x00000013#32] []) VAULT_BASE sec,
    pmpcfg0 := STAGE3_PMPCFG0,
    pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1,
    pmpaddr2 := STAGE3_PMPADDR2, pmpaddr3 := STAGE3_PMPADDR3,
    pmpaddr4 := STAGE3_PMPADDR4, pmpaddr5 := STAGE3_PMPADDR5,
    pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7,
    privMode := PRIV_U
  }
  let s1 : SocState := { arch := mkArch 0xAA#8, pendingArch := mkArch 0xAA#8 }
  let s2 : SocState := { arch := mkArch 0x55#8, pendingArch := mkArch 0x55#8 }
  have hArchEq : LowEquiv3 s1.arch s2.arch := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro a hNV
    have hne : a ≠ VAULT_BASE := by intro heq; subst heq; revert hNV; decide
    simp [s1, s2, mkArch, writeByte, hne]
  have hSocEq : SocLowEquiv s1 s2 :=
    ⟨hArchEq, rfl, rfl, rfl, rfl, rfl, hArchEq,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hPmp : stage3PmpActive s1.arch := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hNi := rtl_cycle_vault_noninterference 4 s1 s2 rfl hPmp hSocEq
  have hDiff : s1.arch.mem VAULT_BASE ≠ s2.arch.mem VAULT_BASE := by
    simp [s1, s2, mkArch, writeByte]
  exact ⟨s1, s2, rfl, rfl, hPmp, hSocEq, hDiff, hNi.2.1, hNi.2.2.1, hNi.2.2.2⟩

/-- The premises of `rtl_cycle_vault_noninterference_any_aux` can be met by two machines with different bytes in the
    vault and different values in `mscratch`. They do not meet the premise of `rtl_cycle_vault_noninterference`. -/
theorem nonvacuous_rtl_cycle_vault_noninterference_any_aux_witness :
    ∃ s1 s2 : SocState,
      s1.phase = .fetch ∧
      s1.arch.privMode = PRIV_U ∧
      stage3PmpActive s1.arch ∧
      SocLowEquiv s1 (withAuxOf s1 s2) ∧
      ¬SocLowEquiv s1 s2 ∧
      s1.arch.mem VAULT_BASE ≠ s2.arch.mem VAULT_BASE ∧
      s1.arch.aux.mscratch ≠ s2.arch.aux.mscratch ∧
      (rtlRunUmode 4 s1).lastSignals = (rtlRunUmode 4 s2).lastSignals := by
  obtain ⟨s1, s2, hPhase, hU, hPmp, hEq, hMem, _⟩ := nonvacuous_rtl_cycle_vault_noninterference_witness
  let t2 : SocState := { s2 with arch := { s2.arch with aux := { s2.arch.aux with mscratch := ~~~s1.arch.aux.mscratch } } }
  have hNe : s1.arch.aux.mscratch ≠ t2.arch.aux.mscratch := fun h => by
    have := congrArg (·.getLsbD 0) (show s1.arch.aux.mscratch = ~~~s1.arch.aux.mscratch from h)
    simp at this
  have hLow : SocLowEquiv s1 (withAuxOf s1 t2) :=
    { hEq with arch := { hEq.arch with aux := rfl }, pendingArch := { hEq.pendingArch with aux := rfl } }
  exact ⟨s1, t2, hPhase, hU, hPmp, hLow, fun h => hNe (congrArg (·.mscratch) h.arch.aux), hMem, hNe,
    (rtl_cycle_vault_noninterference_any_aux 4 s1 t2 hPhase hPmp hLow).2.1⟩

end PhysProofSoC.RefinementProof
