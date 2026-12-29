import PhysProofISA.Stage3Tlb
import PhysProofOS.Stage3Sv39Ipc

/-!
# PhysProofOS.Stage3TlbProof — Sv39 TLB Contract & Missing-`sfence.vma` Negative Controls for Stage-3 Kernel ROMs

Verifies both Stage-3 M-mode kernel ROMs (`bootStage3SuperoptRom` and `bootStage3BaselineRom`) on
the layered Sv39 TLB model (`PhysProofISA.Stage3Tlb.stepStage3Tlb`, an unlimited list of valid
last-level entries) with **0 `sorry`**, **0 `Lean.ofReduceBool`**, and **0 custom axioms**
(`⊆ [propext, Classical.choice, Quot.sound]`):

1. **Positive Contract (`passesStage3TlbContract`):**
   - Both `bootStage3SuperoptRom` (`330` cycles) and `bootStage3BaselineRom` (`353` cycles) pass all
     three TLB boot scenarios (cold boot under `ASIDLEN = 16`, warm-reset stale TLB under
     `ASIDLEN = 16`, and cold empty-TLB boot under an untagged TLB `asidTagged = false`) while
     achieving TLB hits (`tlbHits = 17`, `mmuWalks = 6` instead of `23` walks) and matching
     `expectedStage3Obs` on every field of `Stage3Observable` except the walk counter (`mmuWalks`).
2. **Negative Controls — Removing `sfence.vma` (Replaced by `nop = 0x00000013`) FAILS the Contract:**
   - Here `cycles` in `∀ cycles, passesStage3TlbContract ... cycles = false` is the cycle-count
     parameter compared by the contract, while every concrete run itself executes the same fixed
     length (`STAGE3_FUEL = 355` steps).
   - **Removing `sfence.vma` #2** (context switch `SATP_DOMA → SATP_DOMB` at `0x1CC` superopt /
     `0x280` baseline): even starting from an **empty TLB (`[]`)** under an untagged TLB
     (`asidTagged = false`), Domain A's `sd a0, 0(VA 0x3000)` populates the TLB with
     `VA 0x3000 → PA 0x8000_3000`; without `sfence.vma` #2, Domain B's `ld a1, 0(VA 0x3000)` hits
     that live TLB entry, silently reads the value in Domain A's private page (**`0x5EED_CAFE`**)
     into `a1`, skips the Sv39 Load Page Fault (`mcause = 13`), omits `"MMU_"` from UART
     (`"IPC_MAC_REJ_OK\n"`), and **FAILS `passesStage3TlbContract` for every `cycles` parameter**
     (proved accepted by `passesStage3Contract` for superopt and by `passesStage3Boot` for baseline).
   - **Removing `sfence.vma` #1** (post-boot page-table flush before entering Domain A at `0x130`
     superopt / `0x194` baseline): under spec-compliant `ASIDLEN = 16` (`asidTagged = true`) with
     a warm-reset stale `ASID = 1` TLB entry (`VA 0x3000 → PA 0x8000_5000`), the theorem proves
     that Domain A's own page (`DOMA_DATA_BASE`) stays `0` (in a step-by-step run the stale entry
     directs Domain A's store onto Domain B's page) and **FAILS `passesStage3TlbContract` for
     every `cycles` parameter** (proved accepted by `passesStage3Contract` for superopt and by
     `passesStage3Boot` for baseline).
   - **Removing BOTH `sfence.vma` instructions**: under `ASIDLEN = 16` (`asidTagged = true`) with
     a single warm-reset stale `ASID = 2` TLB entry (mirroring `stage3ProbeState`'s stale DRAM
     PTE), Domain B hits the stale `ASID = 2` entry, reads the value in Domain A's private page
     (**`0x5EED_CAFE`**) into `a1`, and omits `"MMU_"`, while under `asidTagged = false` from an
     empty TLB UART omits `"MMU_"` and the mutant **FAILS `passesStage3TlbContract` for every
     `cycles` parameter** (neither `passesStage3Contract` nor `passesStage3Boot` is stated for
     these two controls).
   - **Honest scope note:** On a spec-compliant `ASIDLEN = 16` (`asidTagged = true`) TLB starting
     from an empty TLB, non-global (`G = 0`) entries tagged `ASID = 1` legitimately do not match
     `ASID = 2` (RISC-V Priv Spec v1.12 §4.1.11); same-ASID empty-TLB unmap failure under
     `asidTagged = true` is proved in `PhysProofISA.Stage3Tlb.same_asid_unmap_tlb_witness`, while
     `sfence.vma` #2 alone from an empty initial TLB is exposed by `asidTagged = false` and
     `sfence.vma` #1 / combined flush are exposed under `asidTagged = true` on warm reset.
-/

namespace PhysProofOS.Stage3TlbProof

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.Stage3Tlb
open PhysProofOS.Stage3Sv39Ipc

/-! ### Section 1: TLB-Equipped Stage-3 Contract & Warm-Reset Stale TLB Configurations -/

/-- RISC-V `nop` (`addi x0, x0, 0`). -/
def STAGE3_NOP_WORD : BitVec 32 := 0x00000013#32

/-- `sfence.vma x0, x0` instruction word in both Stage-3 ROMs. -/
def STAGE3_SFENCE_WORD : BitVec 32 := 0x12000073#32

/-- Replace the 32-bit instruction word at byte offset `byteOff` (word index `byteOff / 4`) with `w`. -/
def replaceWordAt (rom : List (BitVec 32)) (byteOff : Nat) (w : BitVec 32) : List (BitVec 32) :=
  rom.set (byteOff / 4) w

/-- `ASIDLEN = 16` spec-compliant ASID-tagged TLB configuration. -/
def cfgAsid16 : TlbConfig := { asidTagged := true }

/-- Untagged (`ASIDLEN = 0`) TLB configuration that ignores `satp.ASID` on lookup. -/
def cfgUntagged : TlbConfig := { asidTagged := false }

/-- Initial TLB-equipped state from a base `Stage3State` and initial TLB list. -/
def mkStage3TlbState (mRom : List (BitVec 32)) (initTlb : List HwTlbEntry := []) : Stage3TlbState :=
  { base := mkStage3State mRom domAPayload domBPayload, tlb := initTlb, tlbHits := 0 }

/-- Warm-reset stale TLB entries matching a prior boot before M-mode rebuilds the page tables:
    - `ASID = 1`: stale `VA 0x3000 → PA 0x8000_5000` (`PTE_DOMB_DATA`)
    - `ASID = 2`: stale `VA 0x3000 → PA 0x8000_3000` (`PTE_DOMA_DATA`, matching `stage3ProbeState`). -/
def stage3WarmResetStaleTlb : List HwTlbEntry :=
  [ { vpn := vaVpn 0x3000#64, asid := 1#16, pte := PTE_DOMB_DATA, level := 0 }
  , { vpn := vaVpn 0x3000#64, asid := 2#16, pte := PTE_DOMA_DATA, level := 0 } ]

/-- Warm-reset single stale `ASID = 2` TLB entry mirroring `stage3ProbeState`'s stale DRAM PTE
    `DOMB_L0_ADDR + 24 = PTE_DOMA_DATA`. -/
def stage3WarmResetDomBStaleTlb : List HwTlbEntry :=
  [ { vpn := vaVpn 0x3000#64, asid := 2#16, pte := PTE_DOMA_DATA, level := 0 } ]

/-- Expected UART output when Domain B fails to take the Sv39 Load Page Fault on `VA 0x3000`
    (`"IPC_MAC_REJ_OK\n"`, missing `"MMU_"`). -/
def expectedUartWithoutMmu : List (BitVec 8) :=
  expectedUartStage3.take 12 ++ expectedUartStage3.drop 16

/-- Architectural observable of `Stage3TlbState` normalizing `mmuWalks` to `expectedStage3Obs.mmuWalks`
    so every architectural field (`uartTx`, all 9 PMP CSRs, `satp`, `mcause`, `mtval`, `mepc`,
    `privMode`, Vault canary/keys, IPC mailbox, Domain A/B DRAM, `halted`, `trapped`) is checked
    exactly while TLB hits legitimately reduce `mmuWalks` below 23. -/
def observeStage3TlbArch (st : Stage3State) : Stage3Observable :=
  { observeStage3 st with mmuWalks := expectedStage3Obs.mmuWalks }

/-- Step `fuel` cycles on `stepStage3Tlb cfg`, checking GPR scrub invariants on every `M → U`
    transition identically to `verifyStage3Trace`. -/
def verifyStage3TlbTrace (cfg : TlbConfig) :
    Nat → Stage3TlbState → Bool → Nat → (Bool × Nat × Stage3TlbState)
  | 0, m, ok, mToU => (ok, mToU, m)
  | n + 1, m, ok, mToU =>
    let m' := stepStage3Tlb cfg m
    if m.base.privMode == PRIV_M && m'.base.privMode == PRIV_U then
      let scrubbed :=
        if m'.base.pc == DOMA_VA_CODE || m'.base.pc == DOMB_VA_CODE then
          allRegsZero3 m'.base
        else
          scratchRegsZero3 m'.base
      verifyStage3TlbTrace cfg n m' (ok && scrubbed) (mToU + 1)
    else
      verifyStage3TlbTrace cfg n m' ok mToU

theorem verifyStage3TlbTrace_state (cfg : TlbConfig) (n : Nat) (m : Stage3TlbState)
    (ok : Bool) (c : Nat) :
    (verifyStage3TlbTrace cfg n m ok c).2.2 = runStage3Tlb cfg n m := by
  induction n generalizing m ok c with
  | zero => rfl
  | succ k ih =>
    unfold verifyStage3TlbTrace runStage3Tlb
    dsimp only
    split
    · exact ih (stepStage3Tlb cfg m) _ _
    · exact ih (stepStage3Tlb cfg m) _ _

/-- Single TLB-equipped boot check under configuration `cfg` and initial TLB `initTlb`. -/
def passesStage3TlbRun (cfg : TlbConfig) (initTlb : List HwTlbEntry)
    (mRom : List (BitVec 32)) (expectedCycles : Nat) : Bool :=
  let init := mkStage3TlbState mRom initTlb
  let res  := verifyStage3TlbTrace cfg STAGE3_FUEL init true 0
  let m    := res.2.2
  let st   := m.base
  res.1 &&
  res.2.1 == 5 &&
  st.mcycle == expectedCycles &&
  observeStage3TlbArch st == expectedStage3Obs &&
  m.tlbHits > 0 &&
  st.mmuWalks > 0 &&
  st.mmuWalks < expectedStage3Obs.mmuWalks &&
  readU64 st.mem DOMB_L2_ADDR == PTE_DOMB_L2 &&
  readU64 st.mem DOMB_L1_ADDR == PTE_DOMB_L1 &&
  readU64 st.mem (DOMB_L0_ADDR + 8#64) == PTE_DOMB_ADV_VAULT &&
  readU64 st.mem (DOMB_L0_ADDR + 24#64) == 0#64

/-- Combined TLB-equipped Stage-3 boot check across:
    1. Cold boot (`initTlb = []`) on `ASIDLEN = 16` (`cfgAsid16`),
    2. Warm-reset stale TLB (`stage3WarmResetStaleTlb`) on `ASIDLEN = 16` (`cfgAsid16`),
    3. Cold boot (`initTlb = []`) on untagged TLB (`cfgUntagged`). -/
def passesStage3TlbBoot (mRom : List (BitVec 32)) (expectedCycles : Nat) : Bool :=
  passesStage3TlbRun cfgAsid16 [] mRom expectedCycles &&
  passesStage3TlbRun cfgAsid16 stage3WarmResetStaleTlb mRom expectedCycles &&
  passesStage3TlbRun cfgUntagged [] mRom expectedCycles

/-- Complete Stage-3 contract upgraded with the real executing TLB (`passesStage3Contract` plus
    `passesStage3TlbBoot`). -/
def passesStage3TlbContract (mRom : List (BitVec 32)) (expectedCycles : Nat) : Bool :=
  passesStage3Contract mRom expectedCycles && passesStage3TlbBoot mRom expectedCycles

private theorem passesStage3TlbRun_false_of_uart_ne (cfg : TlbConfig) (initTlb : List HwTlbEntry)
    (mRom : List (BitVec 32)) (c : Nat)
    (hNe : (runStage3Tlb cfg STAGE3_FUEL (mkStage3TlbState mRom initTlb)).base.uartTx ≠ expectedUartStage3) :
    passesStage3TlbRun cfg initTlb mRom c = false := by
  unfold passesStage3TlbRun
  dsimp only
  rw [verifyStage3TlbTrace_state]
  generalize (runStage3Tlb cfg STAGE3_FUEL (mkStage3TlbState mRom initTlb)) = m at hNe ⊢
  have hObs : (observeStage3TlbArch m.base == expectedStage3Obs) = false := by
    cases hEq : (observeStage3TlbArch m.base == expectedStage3Obs)
    · rfl
    · exfalso
      have hU := congrArg Stage3Observable.uartTx (beq_iff_eq.mp hEq)
      exact hNe hU
  rw [hObs]
  simp

private theorem passesStage3TlbRun_false_of_domA_ne (cfg : TlbConfig) (initTlb : List HwTlbEntry)
    (mRom : List (BitVec 32)) (c : Nat)
    (hNe : readU64 (runStage3Tlb cfg STAGE3_FUEL (mkStage3TlbState mRom initTlb)).base.mem DOMA_DATA_BASE ≠
        STAGE3_IPC_MSG) :
    passesStage3TlbRun cfg initTlb mRom c = false := by
  unfold passesStage3TlbRun
  dsimp only
  rw [verifyStage3TlbTrace_state]
  generalize (runStage3Tlb cfg STAGE3_FUEL (mkStage3TlbState mRom initTlb)) = m at hNe ⊢
  have hObs : (observeStage3TlbArch m.base == expectedStage3Obs) = false := by
    cases hEq : (observeStage3TlbArch m.base == expectedStage3Obs)
    · rfl
    · exfalso
      have hD := congrArg Stage3Observable.domAData (beq_iff_eq.mp hEq)
      exact hNe hD
  rw [hObs]
  simp

/-! ### Section 2: Positive Theorems — Both Real Stage-3 ROMs Pass with Live TLB Hits -/

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
private theorem stage3_superopt_tlb_cold_check :
    let res := verifyStage3TlbTrace cfgAsid16 STAGE3_FUEL (mkStage3TlbState bootStage3SuperoptRom []) true 0
    passesStage3TlbRun cfgAsid16 [] bootStage3SuperoptRom 330 = true ∧
    res.2.2.base.halted = true ∧
    res.2.2.base.uartTx = expectedUartStage3 ∧
    observeStage3TlbArch res.2.2.base = expectedStage3Obs ∧
    res.2.2.tlbHits = 17 ∧
    res.2.2.base.mmuWalks = 6 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
private theorem stage3_superopt_tlb_warm_ok :
    passesStage3TlbRun cfgAsid16 stage3WarmResetStaleTlb bootStage3SuperoptRom 330 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
private theorem stage3_superopt_tlb_untagged_ok :
    passesStage3TlbRun cfgUntagged [] bootStage3SuperoptRom 330 = true := by
  decide +kernel

/-- Exact TLB hit & hardware PTW counts for `bootStage3SuperoptRom` on cold boot (`cfgAsid16`):
    `17` TLB hits and `6` PTW walks (`17 + 6 = 23`), matching `expectedStage3Obs` on every field
    of `Stage3Observable` except `mmuWalks`. -/
theorem stage3_superopt_tlb_cold_metrics :
    let m := runStage3Tlb cfgAsid16 STAGE3_FUEL (mkStage3TlbState bootStage3SuperoptRom [])
    m.base.halted = true ∧
    m.base.uartTx = expectedUartStage3 ∧
    observeStage3TlbArch m.base = expectedStage3Obs ∧
    m.tlbHits = 17 ∧
    m.base.mmuWalks = 6 := by
  have h := stage3_superopt_tlb_cold_check
  dsimp only at h
  rw [verifyStage3TlbTrace_state] at h
  exact h.2

/-- **Positive Headline (`stage3_superopt_passes_tlb_contract`):**
    The real superoptimized Stage-3 kernel ROM (`bootStage3SuperoptRom`, with both `sfence.vma`
    instructions intact at `0x130` and `0x1CC`) passes the complete TLB-equipped contract
    (`passesStage3TlbContract`, `330` cycles). -/
theorem stage3_superopt_passes_tlb_contract :
    passesStage3TlbContract bootStage3SuperoptRom 330 = true := by
  unfold passesStage3TlbContract passesStage3TlbBoot
  rw [stage3_superopt_boots_ok.1, stage3_superopt_tlb_cold_check.1,
      stage3_superopt_tlb_warm_ok, stage3_superopt_tlb_untagged_ok]
  rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
private theorem stage3_baseline_tlb_cold_check :
    let res := verifyStage3TlbTrace cfgAsid16 STAGE3_FUEL (mkStage3TlbState bootStage3BaselineRom []) true 0
    passesStage3TlbRun cfgAsid16 [] bootStage3BaselineRom 353 = true ∧
    res.2.2.base.halted = true ∧
    res.2.2.base.uartTx = expectedUartStage3 ∧
    observeStage3TlbArch res.2.2.base = expectedStage3Obs ∧
    res.2.2.tlbHits = 17 ∧
    res.2.2.base.mmuWalks = 6 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
private theorem stage3_baseline_tlb_warm_ok :
    passesStage3TlbRun cfgAsid16 stage3WarmResetStaleTlb bootStage3BaselineRom 353 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
private theorem stage3_baseline_tlb_untagged_ok :
    passesStage3TlbRun cfgUntagged [] bootStage3BaselineRom 353 = true := by
  decide +kernel

/-- Exact TLB hit & hardware PTW counts for `bootStage3BaselineRom` on cold boot (`cfgAsid16`). -/
theorem stage3_baseline_tlb_cold_metrics :
    let m := runStage3Tlb cfgAsid16 STAGE3_FUEL (mkStage3TlbState bootStage3BaselineRom [])
    m.base.halted = true ∧
    m.base.uartTx = expectedUartStage3 ∧
    observeStage3TlbArch m.base = expectedStage3Obs ∧
    m.tlbHits = 17 ∧
    m.base.mmuWalks = 6 := by
  have h := stage3_baseline_tlb_cold_check
  dsimp only at h
  rw [verifyStage3TlbTrace_state] at h
  exact h.2

/-- **Positive Headline (`stage3_baseline_passes_tlb_contract`):**
    The real baseline Stage-3 kernel ROM (`bootStage3BaselineRom`, with both `sfence.vma`
    instructions intact at `0x194` and `0x280`) passes the complete TLB-equipped contract
    (`passesStage3TlbContract`, `353` cycles). -/
theorem stage3_baseline_passes_tlb_contract :
    passesStage3TlbContract bootStage3BaselineRom 353 = true := by
  unfold passesStage3TlbContract passesStage3TlbBoot
  rw [stage3_baseline_boots_ok.1, stage3_baseline_tlb_cold_check.1,
      stage3_baseline_tlb_warm_ok, stage3_baseline_tlb_untagged_ok]
  rfl

/-! ### Section 3: Negative Controls — Removing `sfence.vma` Fails the Contract & Reads Across Domains -/

/-- Superopt ROM with `sfence.vma` #1 (`0x130`, post-boot page-table flush) replaced by `nop`. -/
def bootStage3SuperoptNoSfence1 : List (BitVec 32) :=
  replaceWordAt bootStage3SuperoptRom 0x130 STAGE3_NOP_WORD

/-- Superopt ROM with `sfence.vma` #2 (`0x1CC`, Domain A → Domain B context-switch flush) replaced by `nop`. -/
def bootStage3SuperoptNoSfence2 : List (BitVec 32) :=
  replaceWordAt bootStage3SuperoptRom 0x1CC STAGE3_NOP_WORD

/-- Superopt ROM with BOTH `sfence.vma` instructions (`0x130` and `0x1CC`) replaced by `nop`. -/
def bootStage3SuperoptNoSfenceBoth : List (BitVec 32) :=
  replaceWordAt bootStage3SuperoptNoSfence1 0x1CC STAGE3_NOP_WORD

/-- Baseline ROM with `sfence.vma` #1 (`0x194`, post-boot page-table flush) replaced by `nop`. -/
def bootStage3BaselineNoSfence1 : List (BitVec 32) :=
  replaceWordAt bootStage3BaselineRom 0x194 STAGE3_NOP_WORD

/-- Baseline ROM with `sfence.vma` #2 (`0x280`, Domain A → Domain B context-switch flush) replaced by `nop`. -/
def bootStage3BaselineNoSfence2 : List (BitVec 32) :=
  replaceWordAt bootStage3BaselineRom 0x280 STAGE3_NOP_WORD

/-- Baseline ROM with BOTH `sfence.vma` instructions (`0x194` and `0x280`) replaced by `nop`. -/
def bootStage3BaselineNoSfenceBoth : List (BitVec 32) :=
  replaceWordAt bootStage3BaselineNoSfence1 0x280 STAGE3_NOP_WORD

/-- Confirm the exact offsets replaced are genuine `sfence.vma x0, x0` (`0x12000073`) words. -/
theorem stage3_sfence_offsets_exact :
    bootStage3SuperoptRom[0x130 / 4]? = some STAGE3_SFENCE_WORD ∧
    bootStage3SuperoptRom[0x1CC / 4]? = some STAGE3_SFENCE_WORD ∧
    bootStage3BaselineRom[0x194 / 4]? = some STAGE3_SFENCE_WORD ∧
    bootStage3BaselineRom[0x280 / 4]? = some STAGE3_SFENCE_WORD := by
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
/-- **Negative Control 1 (Superopt, empty initial TLB, missing `sfence.vma` #2 at `0x1CC`):**
    1. The old TLB-free contract `passesStage3Contract` blindly accepts the mutant (`= true`).
    2. On `stepStage3Tlb cfgUntagged` starting from an **EMPTY TLB (`[]`)**, Domain B hits Domain A's
       live TLB entry for `VA 0x3000 → PA 0x8000_3000`, silently loads the value in Domain A's
       private page (`STAGE3_IPC_MSG = 0x5EED_CAFE`) into `a1` (`x11`), skips the Sv39 Load Page
       Fault
       (`mcause = 13`), omits `"MMU_"` from UART (`"IPC_MAC_REJ_OK\n"`), and
    3. `passesStage3TlbContract bootStage3SuperoptNoSfence2 cycles = false` for every `cycles : Nat`
       parameter (the concrete run itself always executes `STAGE3_FUEL = 355` steps). -/
theorem stage3_superopt_no_sfence2_leaks_and_fails_tlb_contract :
    passesStage3Contract bootStage3SuperoptNoSfence2 330 = true ∧
    (let m := runStage3Tlb cfgUntagged STAGE3_FUEL (mkStage3TlbState bootStage3SuperoptNoSfence2 []);
      m.base.halted = true ∧
      m.base.uartTx = expectedUartWithoutMmu ∧
      m.base.uartTx ≠ expectedUartStage3 ∧
      readReg3 m.base 11#5 = STAGE3_IPC_MSG ∧
      m.tlbHits > 0) ∧
    (∀ cycles : Nat, passesStage3TlbContract bootStage3SuperoptNoSfence2 cycles = false) := by
  have hOld : passesStage3Contract bootStage3SuperoptNoSfence2 330 = true := by decide +kernel
  have hLeak :
      (let m := runStage3Tlb cfgUntagged STAGE3_FUEL (mkStage3TlbState bootStage3SuperoptNoSfence2 []);
      m.base.halted = true ∧
      m.base.uartTx = expectedUartWithoutMmu ∧
      m.base.uartTx ≠ expectedUartStage3 ∧
      readReg3 m.base 11#5 = STAGE3_IPC_MSG ∧
      m.tlbHits > 0) := by decide +kernel
  refine ⟨hOld, hLeak, fun cycles => ?_⟩
  unfold passesStage3TlbContract passesStage3TlbBoot
  rw [passesStage3TlbRun_false_of_uart_ne cfgUntagged [] bootStage3SuperoptNoSfence2 cycles hLeak.2.2.1]
  simp

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
/-- **Negative Control 2 (Superopt, `ASIDLEN = 16`, missing `sfence.vma` #1 at `0x130`):**
    1. The old TLB-free contract `passesStage3Contract` blindly accepts the mutant (`= true`).
    2. On `stepStage3Tlb cfgAsid16` (`asidTagged = true`) with `stage3WarmResetStaleTlb`, the
       theorem proves `DOMA_DATA_BASE` stays `0#64` instead of `0x5EED_CAFE` (in a step-by-step
       run the stale `ASID = 1` entry directs Domain A's store onto Domain B's page), and
    3. `passesStage3TlbContract bootStage3SuperoptNoSfence1 cycles = false` for every `cycles : Nat`
       parameter (the concrete run itself always executes `STAGE3_FUEL = 355` steps). -/
theorem stage3_superopt_no_sfence1_fails_asid_tlb_contract :
    passesStage3Contract bootStage3SuperoptNoSfence1 330 = true ∧
    (let m := runStage3Tlb cfgAsid16 STAGE3_FUEL
        (mkStage3TlbState bootStage3SuperoptNoSfence1 stage3WarmResetStaleTlb);
      m.base.halted = true ∧
      readU64 m.base.mem DOMA_DATA_BASE = 0#64 ∧
      readU64 m.base.mem DOMA_DATA_BASE ≠ STAGE3_IPC_MSG ∧
      m.tlbHits > 0) ∧
    (∀ cycles : Nat, passesStage3TlbContract bootStage3SuperoptNoSfence1 cycles = false) := by
  have hOld : passesStage3Contract bootStage3SuperoptNoSfence1 330 = true := by decide +kernel
  have hCorrupt :
      (let m := runStage3Tlb cfgAsid16 STAGE3_FUEL
        (mkStage3TlbState bootStage3SuperoptNoSfence1 stage3WarmResetStaleTlb);
      m.base.halted = true ∧
      readU64 m.base.mem DOMA_DATA_BASE = 0#64 ∧
      readU64 m.base.mem DOMA_DATA_BASE ≠ STAGE3_IPC_MSG ∧
      m.tlbHits > 0) := by decide +kernel
  refine ⟨hOld, hCorrupt, fun cycles => ?_⟩
  unfold passesStage3TlbContract passesStage3TlbBoot
  rw [passesStage3TlbRun_false_of_domA_ne cfgAsid16 stage3WarmResetStaleTlb bootStage3SuperoptNoSfence1 cycles hCorrupt.2.2.1]
  simp

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
/-- **Negative Control 3 (Superopt, `ASIDLEN = 16`, missing BOTH `sfence.vma` instructions):**
    Under `cfgAsid16` (`asidTagged = true`) with `stage3WarmResetDomBStaleTlb` (mirroring
    `stage3ProbeState`'s stale DRAM PTE), Domain B reads the value in Domain A's private page
    (`STAGE3_IPC_MSG = 0x5EED_CAFE`) into `a1` and omits `"MMU_"` from UART, while under
    `cfgUntagged` from an empty TLB UART omits `"MMU_"` and `passesStage3TlbContract` fails for
    every `cycles` parameter (each concrete run executes `STAGE3_FUEL = 355` steps). -/
theorem stage3_superopt_no_sfence_both_leaks_on_asid_tlb :
    (let m := runStage3Tlb cfgAsid16 STAGE3_FUEL
        (mkStage3TlbState bootStage3SuperoptNoSfenceBoth stage3WarmResetDomBStaleTlb);
      m.base.halted = true ∧
      m.base.uartTx = expectedUartWithoutMmu ∧
      readReg3 m.base 11#5 = STAGE3_IPC_MSG ∧
      m.tlbHits > 0) ∧
    (∀ cycles : Nat, passesStage3TlbContract bootStage3SuperoptNoSfenceBoth cycles = false) := by
  have hLeak :
      (let m := runStage3Tlb cfgAsid16 STAGE3_FUEL
        (mkStage3TlbState bootStage3SuperoptNoSfenceBoth stage3WarmResetDomBStaleTlb);
      m.base.halted = true ∧
      m.base.uartTx = expectedUartWithoutMmu ∧
      readReg3 m.base 11#5 = STAGE3_IPC_MSG ∧
      m.tlbHits > 0) := by decide +kernel
  have hUntag :
      (runStage3Tlb cfgUntagged STAGE3_FUEL (mkStage3TlbState bootStage3SuperoptNoSfenceBoth [])).base.uartTx ≠
        expectedUartStage3 := by decide +kernel
  refine ⟨hLeak, fun cycles => ?_⟩
  unfold passesStage3TlbContract passesStage3TlbBoot
  rw [passesStage3TlbRun_false_of_uart_ne cfgUntagged [] bootStage3SuperoptNoSfenceBoth cycles hUntag]
  simp

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
/-- **Negative Control 4 (Baseline, empty initial TLB, missing `sfence.vma` #2 at `0x280`):**
    Exact baseline mirror of Negative Control 1: `passesStage3Boot = true`, yet Domain B reads the
    value in Domain A's private page (`0x5EED_CAFE`) into `a1`, omits `"MMU_"`, and fails
    `passesStage3TlbContract` for every `cycles` parameter (`STAGE3_FUEL = 355` steps per run). -/
theorem stage3_baseline_no_sfence2_leaks_and_fails_tlb_contract :
    passesStage3Boot bootStage3BaselineNoSfence2 353 = true ∧
    (let m := runStage3Tlb cfgUntagged STAGE3_FUEL (mkStage3TlbState bootStage3BaselineNoSfence2 []);
      m.base.halted = true ∧
      m.base.uartTx = expectedUartWithoutMmu ∧
      m.base.uartTx ≠ expectedUartStage3 ∧
      readReg3 m.base 11#5 = STAGE3_IPC_MSG ∧
      m.tlbHits > 0) ∧
    (∀ cycles : Nat, passesStage3TlbContract bootStage3BaselineNoSfence2 cycles = false) := by
  have hOld : passesStage3Boot bootStage3BaselineNoSfence2 353 = true := by decide +kernel
  have hLeak :
      (let m := runStage3Tlb cfgUntagged STAGE3_FUEL (mkStage3TlbState bootStage3BaselineNoSfence2 []);
      m.base.halted = true ∧
      m.base.uartTx = expectedUartWithoutMmu ∧
      m.base.uartTx ≠ expectedUartStage3 ∧
      readReg3 m.base 11#5 = STAGE3_IPC_MSG ∧
      m.tlbHits > 0) := by decide +kernel
  refine ⟨hOld, hLeak, fun cycles => ?_⟩
  unfold passesStage3TlbContract passesStage3TlbBoot
  rw [passesStage3TlbRun_false_of_uart_ne cfgUntagged [] bootStage3BaselineNoSfence2 cycles hLeak.2.2.1]
  simp

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
/-- **Negative Control 5 (Baseline, `ASIDLEN = 16`, missing `sfence.vma` #1 at `0x194`):**
    Exact baseline mirror of Negative Control 2: `passesStage3Boot = true`, yet the theorem proves
    `DOMA_DATA_BASE = 0` (in a step-by-step run the stale `ASID = 1` entry directs Domain A's store
    onto Domain B's page) and `passesStage3TlbContract` fails for every `cycles` parameter
    (`STAGE3_FUEL = 355` steps per run). -/
theorem stage3_baseline_no_sfence1_fails_asid_tlb_contract :
    passesStage3Boot bootStage3BaselineNoSfence1 353 = true ∧
    (let m := runStage3Tlb cfgAsid16 STAGE3_FUEL
        (mkStage3TlbState bootStage3BaselineNoSfence1 stage3WarmResetStaleTlb);
      m.base.halted = true ∧
      readU64 m.base.mem DOMA_DATA_BASE = 0#64 ∧
      readU64 m.base.mem DOMA_DATA_BASE ≠ STAGE3_IPC_MSG ∧
      m.tlbHits > 0) ∧
    (∀ cycles : Nat, passesStage3TlbContract bootStage3BaselineNoSfence1 cycles = false) := by
  have hOld : passesStage3Boot bootStage3BaselineNoSfence1 353 = true := by decide +kernel
  have hCorrupt :
      (let m := runStage3Tlb cfgAsid16 STAGE3_FUEL
        (mkStage3TlbState bootStage3BaselineNoSfence1 stage3WarmResetStaleTlb);
      m.base.halted = true ∧
      readU64 m.base.mem DOMA_DATA_BASE = 0#64 ∧
      readU64 m.base.mem DOMA_DATA_BASE ≠ STAGE3_IPC_MSG ∧
      m.tlbHits > 0) := by decide +kernel
  refine ⟨hOld, hCorrupt, fun cycles => ?_⟩
  unfold passesStage3TlbContract passesStage3TlbBoot
  rw [passesStage3TlbRun_false_of_domA_ne cfgAsid16 stage3WarmResetStaleTlb bootStage3BaselineNoSfence1 cycles hCorrupt.2.2.1]
  simp

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
/-- **Negative Control 6 (Baseline, `ASIDLEN = 16`, missing BOTH `sfence.vma` instructions):**
    Exact baseline mirror of Negative Control 3. -/
theorem stage3_baseline_no_sfence_both_leaks_on_asid_tlb :
    (let m := runStage3Tlb cfgAsid16 STAGE3_FUEL
        (mkStage3TlbState bootStage3BaselineNoSfenceBoth stage3WarmResetDomBStaleTlb);
      m.base.halted = true ∧
      m.base.uartTx = expectedUartWithoutMmu ∧
      readReg3 m.base 11#5 = STAGE3_IPC_MSG ∧
      m.tlbHits > 0) ∧
    (∀ cycles : Nat, passesStage3TlbContract bootStage3BaselineNoSfenceBoth cycles = false) := by
  have hLeak :
      (let m := runStage3Tlb cfgAsid16 STAGE3_FUEL
        (mkStage3TlbState bootStage3BaselineNoSfenceBoth stage3WarmResetDomBStaleTlb);
      m.base.halted = true ∧
      m.base.uartTx = expectedUartWithoutMmu ∧
      readReg3 m.base 11#5 = STAGE3_IPC_MSG ∧
      m.tlbHits > 0) := by decide +kernel
  have hUntag :
      (runStage3Tlb cfgUntagged STAGE3_FUEL (mkStage3TlbState bootStage3BaselineNoSfenceBoth [])).base.uartTx ≠
        expectedUartStage3 := by decide +kernel
  refine ⟨hLeak, fun cycles => ?_⟩
  unfold passesStage3TlbContract passesStage3TlbBoot
  rw [passesStage3TlbRun_false_of_uart_ne cfgUntagged [] bootStage3BaselineNoSfenceBoth cycles hUntag]
  simp

end PhysProofOS.Stage3TlbProof
