import PhysProofISA.Stage3ClintTlb
import PhysProofOS.Isolation

/-!
# PhysProofOS.IsolationTlb — Two-Program Isolation Carried Over to the Executing `Stage3Tlb` Machine

Carries the arbitrary-program isolation, integrity, and confidentiality theorems of
`PhysProofOS.Isolation` (for `bootStage3SuperoptRom`) directly onto the TLB-equipped executing
machine `PhysProofISA.Stage3Tlb.stepStage3Tlb`, for the kernel's actual `sfence.vma x0, x0`
sequence (at boot offset `0x130` and context-switch offset `0x1CC`), under both ASID-tagged
(`asidTagged = true`) and untagged (`asidTagged = false`) configurations and from any arbitrary
initial TLB contents `initTlb : List HwTlbEntry` (including warm-reset stale or poisoned entries):

* **Multi-Step Refinement & TLB Coherence (`isolationTlb_boot_refines`,
  `isolationTlb_refines_stage3`):** for every `Loaded m`, every `cfg : TlbConfig`, every arbitrary
  `initTlb`, and every step `k : Nat`, `afterTlb cfg k m initTlb` agrees with `Isolation.after k m`
  on every architectural field modulo `mmuWalks`; boot's `sfence.vma x0, x0` empties `tlb` to `[]`
  at `BOOT_STEPS = 82`; and every U-mode step executes with `tlbCoherent3`.
* **Integrity & Confidentiality on `stepStage3Tlb` (`isolationTlb_integrity`,
  `isolationTlb_A_learns_nothing`, `isolationTlb_B_stays_as_loaded`, `isolationTlb_B_untouched`,
  `isolationTlb_mailbox_stays`, `isolationTlb_B_learns_only_the_message`):** carries every theorem
  of `PhysProofOS.Isolation` onto `stepStage3Tlb`, even when two compared runs use different TLB
  configurations `cfg1, cfg2` and different arbitrary initial TLBs `initTlb1, initTlb2`.
* **Concrete Non-Vacuity Witness (`isolationTlb_nonvacuity_witness`):** instantiates both
  `isolationTlb_A_learns_nothing` and `isolationTlb_B_learns_only_the_message` on concrete `Loaded`
  memories differing in the unobserved domain's private data page, under distinct TLB
  configurations (`asidTagged = true` vs `false`) and distinct initial TLBs (`[]` vs warm-reset
  stale entries), with live TLB hits (`tlbHits > 0`).

**Scope limit (one possible TLB model):** `Stage3Tlb` is **one possible** Sv39 TLB model (an
unbounded list of valid leaf entries with configurable `asidTagged : Bool`). It does not cover all
RISC-V TLB architectures, bounded/evicting TLBs, physical caches, or `Core64` RTL (which has no
TLB). All remaining limits of `PhysProofOS.Isolation` (zero-reset spare RAM, single A → B handover,
mod `2^61 - 1` MAC in `bootStage3SuperoptRom`, timing side channels, and no interrupts) still apply;
multi-switch preemptive round-robin with strict MAC and reset-clean boot is carried over to
`Stage3ClintTlb` in `PhysProofOS.RoundRobinTlb`.
-/

namespace PhysProofOS.IsolationTlb

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.Stage3Tlb
open PhysProofISA.Stage3ClintTlb
open PhysProofOS.Stage3Sv39Ipc
open PhysProofOS.Isolation

/-- `ASIDLEN = 16` ASID-tagged TLB configuration. -/
def isoCfgAsid16 : TlbConfig := { asidTagged := true }

/-- Untagged (`ASIDLEN = 0`) TLB configuration. -/
def isoCfgUntagged : TlbConfig := { asidTagged := false }

/-- Warm-reset stale TLB entries matching a prior boot (`ASID = 1` and `ASID = 2` on `VA 0x3000`). -/
def isoWarmResetStaleTlb : List HwTlbEntry :=
  [ { vpn := vaVpn 0x3000#64, asid := 1#16, pte := PTE_DOMB_DATA, level := 0 }
  , { vpn := vaVpn 0x3000#64, asid := 2#16, pte := PTE_DOMA_DATA, level := 0 } ]

/-- The `Stage3Tlb` machine `k` instructions after reset with memory `m` and arbitrary initial TLB
    `initTlb`. -/
def afterTlb (cfg : TlbConfig) (k : Nat) (m : BitVec 64 → BitVec 8)
    (initTlb : List HwTlbEntry) : Stage3TlbState :=
  runStage3Tlb cfg k (PhysProofISA.Stage3Tlb.mkStage3TlbState (start m) initTlb)

/-- Program `d` is running in U-mode on the `Stage3Tlb` machine. -/
def RunningTlb (d : Dom) (mt : Stage3TlbState) : Prop :=
  Running d mt.base

/-- Program `B` runs its first instruction at step `j` on the `Stage3Tlb` machine. -/
def BStartsTlb (cfg : TlbConfig) (j : Nat) (m : BitVec 64 → BitVec 8)
    (initTlb : List HwTlbEntry) : Prop :=
  RunningTlb .B (afterTlb cfg j m initTlb) ∧
  ∀ i, i < j → ¬ RunningTlb .B (afterTlb cfg i m initTlb)

/-! ### Private Helpers: `ArchEqModWalks`, Sv39 Walk Invariance & M-Mode TLB Lifting -/

private theorem archEq_with {a b : Stage3State} (h : ArchEqModWalks a b) :
    b = { a with mmuWalks := b.mmuWalks } := by
  cases a; cases b; unfold ArchEqModWalks at h; cases h; rfl

private theorem archEq_symm {a b : Stage3State} (h : ArchEqModWalks a b) : ArchEqModWalks b a :=
  h.symm

private theorem archEq_trans {a b c : Stage3State} (h1 : ArchEqModWalks a b) (h2 : ArchEqModWalks b c) :
    ArchEqModWalks a c :=
  h1.trans h2

private theorem afterTlb_add (cfg : TlbConfig) (i k : Nat) (m : BitVec 64 → BitVec 8)
    (initTlb : List HwTlbEntry) :
    afterTlb cfg (i + k) m initTlb = runStage3Tlb cfg k (afterTlb cfg i m initTlb) :=
  runStage3Tlb_add cfg i k _

private theorem runStage3Tlb_halted (cfg : TlbConfig) {mt : Stage3TlbState}
    (h : mt.base.halted = true) (k : Nat) :
    runStage3Tlb cfg k mt = mt := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs : stepStage3Tlb cfg mt = mt := by
      unfold stepStage3Tlb
      have hst : mt.base.stopped = true := h
      simp only [hst, ↓reduceIte]
    show runStage3Tlb cfg k (stepStage3Tlb cfg mt) = mt
    rw [hs]; exact ih

private theorem same_of_archEq {hid : BitVec 64 → Bool} {u v : List (BitVec 8)}
    {s1 t1 s2 t2 : Stage3State} (h1 : ArchEqModWalks s1 t1) (h2 : ArchEqModWalks s2 t2)
    (hs : Same hid u v t1 t2) : Same hid u v s1 s2 := by
  have r1 := archEq_with h1
  have r2 := archEq_with h2
  rw [r1, r2] at hs
  exact {
    pc := hs.pc, regs := hs.regs, mem := hs.mem,
    pmpcfg0 := hs.pmpcfg0, pmpaddr0 := hs.pmpaddr0, pmpaddr1 := hs.pmpaddr1, pmpaddr2 := hs.pmpaddr2,
    pmpaddr3 := hs.pmpaddr3, pmpaddr4 := hs.pmpaddr4, pmpaddr5 := hs.pmpaddr5, pmpaddr6 := hs.pmpaddr6,
    pmpaddr7 := hs.pmpaddr7, mstatus := hs.mstatus, mtvec := hs.mtvec, mepc := hs.mepc,
    mcause := hs.mcause, mtval := hs.mtval, satp := hs.satp, priv := hs.priv,
    halted := hs.halted, trapped := hs.trapped, uart := hs.uart }

private theorem runningTlb_iff {d : Dom} {mt : Stage3TlbState} {st : Stage3State}
    (h : ArchEqModWalks mt.base st) :
    RunningTlb d mt ↔ Running d st := by
  rw [archEq_with h]; rfl

private theorem tlbCoherent3_of_archEq {cfg : TlbConfig} {a b : Stage3State} {tlb : List HwTlbEntry}
    (h : ArchEqModWalks a b) (hCoh : tlbCoherent3 cfg a tlb) :
    tlbCoherent3 cfg b tlb := by
  rw [archEq_with h]; exact hCoh

private theorem kernelOk_of_archEq {d : Dom} {a b : Stage3State} (h : ArchEqModWalks a b)
    (hk : KernelOk d b) : KernelOk d a := by
  rw [archEq_with h] at hk
  exact {
    satp := hk.satp, pmp := hk.pmp, mtvec := hk.mtvec, x0 := hk.x0,
    running := hk.running, mem := hk.mem }

private theorem userState_of_archEq {d : Dom} {a b : Stage3State} (h : ArchEqModWalks a b)
    (hu : UserState d b) : UserState d a := by
  rw [archEq_with h] at hu
  exact {
    satp := hu.satp, pmp := hu.pmp, mtvec := hu.mtvec, x0 := hu.x0,
    running := hu.running, mem := hu.mem, priv := hu.priv, mstatus := hu.mstatus }

private theorem archEq_refl (s : Stage3State) : ArchEqModWalks s s := Eq.refl _

private theorem archEq_pc {a b : Stage3State} (h : ArchEqModWalks a b) : a.pc = b.pc :=
  (congrArg Stage3State.pc (archEq_with h)).symm

private theorem isoRom_word_ok :
    ∀ i : Fin 214,
      (match (s3%WordTree.get s3%s3RomTree i.val).map decodeStage3 with
       | some (.sfenceVma rs1 rs2) => rs1 == 0#5 && rs2 == 0#5
       | _ => true) = true := by
  decide +kernel

private theorem pmpGate_eq_translateStage3_mmode (st : Stage3State) (hPriv : st.privMode = PRIV_M)
    (va : BitVec 64) (width : Nat) (acc : MemAccess) :
    pmpGate st va va width acc = translateStage3 st va width acc := by
  unfold translateStage3
  simp only [hPriv, beq_self_eq_true, Bool.true_or, ↓reduceIte]

private theorem s3FastStep_tlb_step (cfg : TlbConfig) (f : s3%S3FastState) (mt : Stage3TlbState)
    (hInv : s3%S3FastInv f) (hEq : ArchEqModWalks mt.base (s3%S3FastState.toStage3State f)) :
    ArchEqModWalks (stepStage3Tlb cfg mt).base (stepStage3 (s3%S3FastState.toStage3State f)) ∧
    (∀ w, s3%S3FastState.halted f = false → s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx f) = some w →
      (decodeStage3 w = .sfenceVma 0#5 0#5 → (stepStage3Tlb cfg mt).tlb = []) ∧
      (decodeStage3 w ≠ .sfenceVma 0#5 0#5 → (stepStage3Tlb cfg mt).tlb = mt.tlb)) ∧
    (s3%S3FastState.halted f = true → (stepStage3Tlb cfg mt).tlb = mt.tlb) := by
  have hRec := archEq_with hEq
  have hPriv : mt.base.privMode = PRIV_M := (congrArg Stage3State.privMode hRec).symm
  have hMprv : mt.base.mstatus.getLsbD 17 = false := by
    have hMs : mt.base.mstatus = (s3%S3FastState.toStage3State f).mstatus :=
      (congrArg Stage3State.mstatus hRec).symm
    rw [hMs]; exact hInv.2.2
  have hMm := stepStage3Tlb_mmode_refines cfg mt hPriv hMprv
  refine ⟨archEq_trans hMm.1 (stepStage3_archEqModWalks hEq), ?_, ?_⟩
  · intro w hHalt hw
    have ⟨_, hTr, hDram, hWord⟩ := s3%s3Fast_fetch_ready f w hInv hw
    have hStop : mt.base.stopped = false := by
      have hH : mt.base.halted = (s3%S3FastState.toStage3State f).halted :=
        (congrArg Stage3State.halted hRec).symm
      exact hH.trans hHalt
    have hPcEq : mt.base.pc = (s3%S3FastState.toStage3State f).pc :=
      (congrArg Stage3State.pc hRec).symm
    have hMemEq : mt.base.mem = (s3%S3FastState.toStage3State f).mem :=
      (congrArg Stage3State.mem hRec).symm
    have hGate : pmpGate { mt.base with mcycle := mt.base.mcycle + 1 } mt.base.pc mt.base.pc 4 .exec = .ok mt.base.pc := by
      have h1 : pmpGate { (s3%S3FastState.toStage3State f) with mcycle := (s3%S3FastState.toStage3State f).mcycle + 1 }
          (s3%S3FastState.toStage3State f).pc (s3%S3FastState.toStage3State f).pc 4 .exec = .ok (s3%S3FastState.toStage3State f).pc := by
        rw [pmpGate_eq_translateStage3_mmode _ rfl]; exact hTr
      rw [hRec] at h1
      exact h1
    have hDram' : inDramRange mt.base.pc 4 = true := by rw [hPcEq]; exact hDram
    have hRead' : readU32 mt.base.mem mt.base.pc = w := by rw [hMemEq, hPcEq]; exact hWord
    refine ⟨fun hSf => hMm.2.1 mt.base.pc hStop hGate hDram' (by rw [hRead']; exact hSf), fun hNe => ?_⟩
    apply hMm.2.2
    intro pcPa _ hGate' _ rs1 rs2 hDec
    have hPa : pcPa = mt.base.pc := by
      have hEqOk := hGate.symm.trans hGate'
      cases hEqOk; rfl
    subst hPa
    rw [hRead'] at hDec
    have hIdx : s3%S3FastState.pcIdx f < 214 := s3%s3RomTree_get_some_lt _ w hw
    have hOk := isoRom_word_ok ⟨s3%S3FastState.pcIdx f, hIdx⟩
    rw [hw] at hOk
    simp only [Option.map_some, hDec, Bool.and_eq_true, beq_iff_eq] at hOk
    rcases hOk with ⟨rfl, rfl⟩
    exact hNe hDec
  · intro hHalt
    have hStop : mt.base.stopped = true := by
      have hH : mt.base.halted = (s3%S3FastState.toStage3State f).halted :=
        (congrArg Stage3State.halted hRec).symm
      exact hH.trans hHalt
    unfold stepStage3Tlb
    simp only [hStop, ↓reduceIte]

private theorem tlbCoherent3_of_subset_iso {cfg : TlbConfig} {st : Stage3State} {t1 t2 : List HwTlbEntry}
    (hSub : ∀ e ∈ t1, e ∈ t2) (hCoh : tlbCoherent3 cfg st t2) :
    tlbCoherent3 cfg st t1 :=
  fun hSv e he va hCan hMatch => hCoh hSv e (hSub e he) va hCan hMatch

private theorem sfenceVmaTlb_subset_iso (cfg : TlbConfig) (st : Stage3State) (rs1 rs2 : BitVec 5)
    (tlb : List HwTlbEntry) :
    ∀ e ∈ sfenceVmaTlb cfg st rs1 rs2 tlb, e ∈ tlb := by
  intro e he
  unfold sfenceVmaTlb at he
  split at he
  · cases he
  · split at he
    · exact (List.mem_filter.mp he).1
    · split at he
      · exact (List.mem_filter.mp he).1
      · exact (List.mem_filter.mp he).1

private theorem stepStage3Tlb_mmode_tlb_subset (cfg : TlbConfig) (mt : Stage3TlbState)
    (hPriv : mt.base.privMode = PRIV_M) (hMprv : mt.base.mstatus.getLsbD 17 = false) :
    ∀ e ∈ (stepStage3Tlb cfg mt).tlb, e ∈ mt.tlb := by
  intro e he
  unfold stepStage3Tlb at he
  cases hStop : mt.base.stopped
  · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at he
    have hF : translateStage3Tlb cfg { mt with base := { mt.base with mcycle := mt.base.mcycle + 1 } }
        mt.base.pc 4 .exec =
        (pmpGate { mt.base with mcycle := mt.base.mcycle + 1 } mt.base.pc mt.base.pc 4 .exec,
          { mt with base := { mt.base with mcycle := mt.base.mcycle + 1 } }) := by
      unfold translateStage3Tlb; simp only [hPriv, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    rw [hF] at he; dsimp only at he
    cases hG : pmpGate { mt.base with mcycle := mt.base.mcycle + 1 } mt.base.pc mt.base.pc 4 .exec with
    | pageFault | accessFault | misaligned => rw [hG] at he; exact he
    | ok pcPa =>
      rw [hG] at he; dsimp only at he
      cases hDr : inDramRange pcPa 4
      · simp only [hDr, Bool.not_false, ↓reduceIte] at he; exact he
      · simp only [hDr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he
        have hDt : ∀ va w acc,
            (translateDataTlb cfg { mt with base := { mt.base with mcycle := mt.base.mcycle + 1 } } va w acc).2.tlb = mt.tlb := by
          intro va w acc
          unfold translateDataTlb translateStage3Tlb Stage3State.dataView effectivePriv
          simp only [hPriv, hMprv, Bool.and_false, Bool.false_eq_true, beq_self_eq_true, Bool.true_or, ↓reduceIte]
        have hLd : ∀ p rd va w sg,
            (doLoad3Tlb cfg { mt with base := { mt.base with mcycle := mt.base.mcycle + 1 } } p rd va w sg).tlb = mt.tlb := by
          intro p rd va w sg
          unfold doLoad3Tlb
          cases hT : translateDataTlb cfg { mt with base := { mt.base with mcycle := mt.base.mcycle + 1 } } va w .read with
          | mk res m2 =>
            have hm2 : m2.tlb = mt.tlb := by have := hDt va w .read; rw [hT] at this; exact this
            dsimp only
            cases res with
            | pageFault | accessFault | misaligned => exact hm2
            | ok pa =>
              dsimp only; split
              · cases loadBytePhys3 m2.base pa <;> exact hm2
              · cases inDramRange pa 2 <;> exact hm2
              · cases inDramRange pa 4 <;> exact hm2
              · cases inDramRange pa 8 <;> exact hm2
              · exact hm2
        have hSt : ∀ p va val w,
            (doStore3Tlb cfg { mt with base := { mt.base with mcycle := mt.base.mcycle + 1 } } p va val w).tlb = mt.tlb := by
          intro p va val w
          unfold doStore3Tlb
          cases hT : translateDataTlb cfg { mt with base := { mt.base with mcycle := mt.base.mcycle + 1 } } va w .write with
          | mk res m2 =>
            have hm2 : m2.tlb = mt.tlb := by have := hDt va w .write; rw [hT] at this; exact this
            dsimp only
            cases res with
            | pageFault | accessFault | misaligned => exact hm2
            | ok pa =>
              dsimp only; split
              · cases storeBytePhys3 m2.base pa (val.extractLsb' 0 8) <;> exact hm2
              · cases inDramRange pa 2 <;> exact hm2
              · cases inDramRange pa 4 <;> exact hm2
              · cases inDramRange pa 8 <;> exact hm2
              · exact hm2
        cases hDec : decodeStage3 (readU32 mt.base.mem pcPa) with
        | sfenceVma rs1 rs2 =>
          rw [hDec] at he; dsimp only at he
          split at he
          · exact he
          · exact sfenceVmaTlb_subset_iso cfg _ rs1 rs2 mt.tlb e he
        | base b =>
          rw [hDec] at he
          cases b with
          | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
            dsimp only at he; rw [hLd] at he; exact he
          | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
            dsimp only at he; rw [hSt] at he; exact he
          | _ => exact he
        | _ => rw [hDec] at he; exact he
  · simp only [hStop, ↓reduceIte] at he; exact he

private theorem s3FastStep_tlb_refines (cfg : TlbConfig) {f f' : s3%S3FastState} {mt : Stage3TlbState}
    (hInv : s3%S3FastInv f) (hStep : s3%s3FastStep f = some f')
    (hEq : ArchEqModWalks mt.base (s3%S3FastState.toStage3State f)) :
    ArchEqModWalks (stepStage3Tlb cfg mt).base (s3%S3FastState.toStage3State f') ∧
    s3%S3FastInv f' ∧
    (∀ e ∈ (stepStage3Tlb cfg mt).tlb, e ∈ mt.tlb) ∧
    (s3%S3FastState.halted f = false →
      s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx f) = some (encSfenceVma 0#5 0#5) →
      (stepStage3Tlb cfg mt).tlb = []) := by
  have ⟨hRef, hInv'⟩ := s3%s3FastStep_refines f f' hInv hStep
  have ⟨hBase, hWord, _⟩ := s3FastStep_tlb_step cfg f mt hInv hEq
  have hRec := archEq_with hEq
  have hPriv : mt.base.privMode = PRIV_M := (congrArg Stage3State.privMode hRec).symm
  have hMprv : mt.base.mstatus.getLsbD 17 = false := by
    have hMs : mt.base.mstatus = (s3%S3FastState.toStage3State f).mstatus :=
      (congrArg Stage3State.mstatus hRec).symm
    rw [hMs]; exact hInv.2.2
  rw [hRef] at hBase
  exact ⟨hBase, hInv', stepStage3Tlb_mmode_tlb_subset cfg mt hPriv hMprv,
    fun hH hw => (hWord _ hH hw).1 (by decide)⟩

private theorem s3FastRun_tlb_refines (cfg : TlbConfig) :
    ∀ (k : Nat) (f g : s3%S3FastState) (mt : Stage3TlbState),
      s3%S3FastInv f → s3%s3FastRun k f = some g →
      ArchEqModWalks mt.base (s3%S3FastState.toStage3State f) →
      (∀ j, j ≤ k → ArchEqModWalks (runStage3Tlb cfg j mt).base (runStage3 j (s3%S3FastState.toStage3State f))) ∧
      ArchEqModWalks (runStage3Tlb cfg k mt).base (s3%S3FastState.toStage3State g) ∧
      s3%S3FastInv g ∧
      (∀ e ∈ (runStage3Tlb cfg k mt).tlb, e ∈ mt.tlb) := by
  intro k
  induction k with
  | zero =>
    intro f g mt hInv hRun hEq
    cases hRun
    exact ⟨fun j hj => by cases Nat.le_zero.mp hj; exact hEq, hEq, hInv, fun _ he => he⟩
  | succ k ih =>
    intro f g mt hInv hRun hEq
    change (match s3%s3FastStep f with | some f' => s3%s3FastRun k f' | none => none) = some g at hRun
    cases hS : s3%s3FastStep f with
    | none => rw [hS] at hRun; cases hRun
    | some f' =>
      rw [hS] at hRun
      have hSpec1 := (s3%s3FastStep_refines f f' hInv hS).1
      obtain ⟨hB1, hI1, hT1, _⟩ := s3FastStep_tlb_refines cfg hInv hS hEq
      obtain ⟨hAll, hBk, hIk, hTk⟩ := ih f' g (stepStage3Tlb cfg mt) hI1 hRun hB1
      refine ⟨fun j hj => ?_, hBk, hIk, fun e he => hT1 e (hTk e he)⟩
      cases j with
      | zero => exact hEq
      | succ j =>
        show ArchEqModWalks (runStage3Tlb cfg j (stepStage3Tlb cfg mt)).base
          (runStage3 j (stepStage3 (s3%S3FastState.toStage3State f)))
        rw [hSpec1]
        exact hAll j (Nat.le_of_succ_le_succ hj)

/-! ### Section 1: Boot Refinement & TLB Flush (`isolationTlb_boot_refines`) -/

private def isoBoot0 : s3%S3FastState :=
  s3%s3ResetState (s3%s3PagesReset s3%zeroPage s3%zeroPage s3%zeroPage)

private def isoBootCheck : Nat → Bool → s3%S3FastState → Bool
  | 0, flushed, f =>
    flushed && !s3%S3FastState.halted f &&
      (s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx f) == some encMret)
  | n + 1, flushed, f =>
    !s3%S3FastState.halted f &&
    (s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx f)).isSome &&
    let hit := s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx f) == some (encSfenceVma 0#5 0#5)
    match s3%s3TStep f with
    | some f' => isoBootCheck n (flushed || hit) f'
    | none => false

set_option maxRecDepth 32768 in
private theorem isoBootCheck_ok : isoBootCheck 81 false isoBoot0 = true := rfl

private theorem isoBoot0_toStage3State :
    s3%S3FastState.toStage3State isoBoot0 = start resetMem := by
  have hReset : resetMem = s3%mkPageMem (s3%s3PagesReset (s3%fastRomPage s3%WordTree.empty)
      (s3%fastRomPage s3%WordTree.empty) s3%zeroPage) :=
    s3%initStage3Mem_eq_mkPageMem [] [] s3%WordTree.empty s3%WordTree.empty
      (fun _ => rfl) (fun _ => rfl) (by decide) (by decide)
  have hZero : s3%fastRomPage s3%WordTree.empty = s3%zeroPage := by
    funext off; rfl
  rw [hZero] at hReset
  exact s3%stage3State_eq_of_check _ _ rfl hReset.symm

private theorem boot_same_reset {m : BitVec 64 → BitVec 8} (h : Loaded m) (k : Nat) (hk : k ≤ BOOT_STEPS) :
    Same (fun a => Dom.A.own a || Dom.B.own a) [] [] (after k m) (after k resetMem) :=
  bootSame m resetMem (fun a => Dom.A.own a || Dom.B.own a) h (fun _ _ _ _ => rfl)
    (fun _ hx => Bool.or_eq_true_iff.mp hx)
    (fun a h1 h2 => h a h1 (Bool.or_eq_false_iff.mp h2).1 (Bool.or_eq_false_iff.mp h2).2) k hk

private theorem rom_addr_nonown {idx : Nat} (hIdx : idx < 214) {i : Nat} (hi : i < 4) :
    let a := MROM_BASE + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 i
    inDram a = true ∧ (Dom.A.own a || Dom.B.own a) = false := by
  intro a
  have ha : a.toNat = 0x80000000 + 4 * idx + i := by
    show (MROM_BASE + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 i).toNat = _
    rw [show MROM_BASE = 0x80000000#64 from rfl, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, ?_⟩
  · show (0x80000000#64 ≤ a && a < 0x80010000#64) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
    omega
  · simp only [Dom.own, Dom.code, Dom.data, inDomACode, inDomAData, inDomBCode, inDomBData,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]
    omega

private theorem isoBoot_step (cfg : TlbConfig) (m : BitVec 64 → BitVec 8) (h : Loaded m)
    (initTlb : List HwTlbEntry) {k : Nat} (hk : k ≤ 81) {f : s3%S3FastState}
    (hInv : s3%S3FastInv f) (hRun : after k resetMem = s3%S3FastState.toStage3State f)
    (hHalt : s3%S3FastState.halted f = false)
    {w : BitVec 32} (hw : s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx f) = some w)
    (hEq : ArchEqModWalks (afterTlb cfg k m initTlb).base (after k m)) :
    ArchEqModWalks (afterTlb cfg (k + 1) m initTlb).base (after (k + 1) m) ∧
    (decodeStage3 w = .sfenceVma 0#5 0#5 → (afterTlb cfg (k + 1) m initTlb).tlb = []) ∧
    (decodeStage3 w ≠ .sfenceVma 0#5 0#5 → (afterTlb cfg (k + 1) m initTlb).tlb = (afterTlb cfg k m initTlb).tlb) := by
  let mt := afterTlb cfg k m initTlb
  have hRec := archEq_with hEq
  have hSame := boot_same_reset h k (by unfold BOOT_STEPS; omega)
  rw [hRun] at hSame
  have hPriv : mt.base.privMode = PRIV_M :=
    ((congrArg Stage3State.privMode hRec).symm).trans hSame.priv
  have hMprv : mt.base.mstatus.getLsbD 17 = false := by
    have hMs : mt.base.mstatus = (s3%S3FastState.toStage3State f).mstatus :=
      ((congrArg Stage3State.mstatus hRec).symm).trans hSame.mstatus
    rw [hMs]; exact hInv.2.2
  have hStop : mt.base.stopped = false :=
    (((congrArg Stage3State.halted hRec).symm).trans hSame.halted).trans hHalt
  have hPcEq : mt.base.pc = (s3%S3FastState.toStage3State f).pc :=
    ((congrArg Stage3State.pc hRec).symm).trans hSame.pc
  have ⟨_, hTr, hDram, hWord⟩ := s3%s3Fast_fetch_ready f w hInv hw
  have hMm := stepStage3Tlb_mmode_refines cfg mt hPriv hMprv
  have hGate : pmpGate { mt.base with mcycle := mt.base.mcycle + 1 } mt.base.pc mt.base.pc 4 .exec = .ok mt.base.pc := by
    have h1 : pmpGate { (s3%S3FastState.toStage3State f) with mcycle := (s3%S3FastState.toStage3State f).mcycle + 1 }
        (s3%S3FastState.toStage3State f).pc (s3%S3FastState.toStage3State f).pc 4 .exec =
        .ok (s3%S3FastState.toStage3State f).pc := by
      rw [pmpGate_eq_translateStage3_mmode _ rfl]; exact hTr
    have hPmpEq : ∀ (s t : Stage3State),
        s.privMode = PRIV_M → t.privMode = PRIV_M →
        s.pmpcfg0 = t.pmpcfg0 → s.pmpaddr0 = t.pmpaddr0 → s.pmpaddr1 = t.pmpaddr1 →
        s.pmpaddr2 = t.pmpaddr2 → s.pmpaddr3 = t.pmpaddr3 → s.pmpaddr4 = t.pmpaddr4 →
        s.pmpaddr5 = t.pmpaddr5 → s.pmpaddr6 = t.pmpaddr6 → s.pmpaddr7 = t.pmpaddr7 →
        ∀ va pa w acc, pmpGate s va pa w acc = pmpGate t va pa w acc := by
      intro s t hs ht c a0 a1 a2 a3 a4 a5 a6 a7 va pa w acc
      have hA8 : ∀ p x bm, pmpAllow8 s p x bm = pmpAllow8 t p x bm := fun p x bm => by
        unfold pmpAllow8; rw [c, a0, a1, a2, a3, a4, a5, a6, a7]
      have hSp : ∀ x, pmpSplitsDword8 s x = pmpSplitsDword8 t x := fun x => by
        unfold pmpSplitsDword8; rw [c, a0, a1, a2, a3, a4, a5, a6, a7]
      have hCr1 : crossesPageSv39 s va w = false := by unfold crossesPageSv39; rw [hs]; rfl
      have hCr2 : crossesPageSv39 t va w = false := by unfold crossesPageSv39; rw [ht]; rfl
      unfold pmpGate
      rw [hCr1, hCr2, hs, ht]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hAR : pmpAllow8Range s PRIV_M pa w (accessToPmpMask acc) =
          pmpAllow8Range t PRIV_M pa w (accessToPmpMask acc) := by
        unfold pmpAllow8Range; simp only [hA8, hSp]
      rw [hAR]
    rw [hPcEq]
    rw [hPmpEq { mt.base with mcycle := mt.base.mcycle + 1 }
      { (s3%S3FastState.toStage3State f) with mcycle := (s3%S3FastState.toStage3State f).mcycle + 1 }
      hPriv rfl
      (((congrArg Stage3State.pmpcfg0 hRec).symm).trans hSame.pmpcfg0)
      (((congrArg Stage3State.pmpaddr0 hRec).symm).trans hSame.pmpaddr0)
      (((congrArg Stage3State.pmpaddr1 hRec).symm).trans hSame.pmpaddr1)
      (((congrArg Stage3State.pmpaddr2 hRec).symm).trans hSame.pmpaddr2)
      (((congrArg Stage3State.pmpaddr3 hRec).symm).trans hSame.pmpaddr3)
      (((congrArg Stage3State.pmpaddr4 hRec).symm).trans hSame.pmpaddr4)
      (((congrArg Stage3State.pmpaddr5 hRec).symm).trans hSame.pmpaddr5)
      (((congrArg Stage3State.pmpaddr6 hRec).symm).trans hSame.pmpaddr6)
      (((congrArg Stage3State.pmpaddr7 hRec).symm).trans hSame.pmpaddr7)]
    exact h1
  have hDram' : inDramRange mt.base.pc 4 = true := by rw [hPcEq]; exact hDram
  have hIdx : s3%S3FastState.pcIdx f < 214 := s3%s3RomTree_get_some_lt _ w hw
  have hRead' : readU32 mt.base.mem mt.base.pc = w := by
    have hMb : ∀ i, i < 4 → mt.base.mem ((s3%S3FastState.toStage3State f).pc + BitVec.ofNat 64 i) =
        (s3%S3FastState.toStage3State f).mem ((s3%S3FastState.toStage3State f).pc + BitVec.ofNat 64 i) := by
      intro i hi
      have hMemEq : mt.base.mem = (after k m).mem := (congrArg Stage3State.mem hRec).symm
      rw [hMemEq]
      have ⟨hd, hno⟩ := rom_addr_nonown hIdx hi
      exact hSame.mem _ hd hno
    have hB0 : mt.base.mem (s3%S3FastState.toStage3State f).pc = (s3%S3FastState.toStage3State f).mem (s3%S3FastState.toStage3State f).pc := by
      have := hMb 0 (by decide); rwa [BitVec.add_zero] at this
    rw [hPcEq]
    unfold readU32
    rw [hB0, hMb 1 (by decide), hMb 2 (by decide), hMb 3 (by decide)]
    exact hWord
  have hNextTlb : afterTlb cfg (k + 1) m initTlb = stepStage3Tlb cfg mt := afterTlb_add cfg k 1 m initTlb
  have hNextSpec : after (k + 1) m = stepStage3 (after k m) := after_add k 1 m
  rw [hNextTlb, hNextSpec]
  refine ⟨archEq_trans hMm.1 (stepStage3_archEqModWalks hEq),
    fun hSf => hMm.2.1 mt.base.pc hStop hGate hDram' (by rw [hRead']; exact hSf),
    fun hNe => ?_⟩
  apply hMm.2.2
  intro pcPa _ hGate' _ rs1 rs2 hDec
  have hPa : pcPa = mt.base.pc := by cases hGate.symm.trans hGate'; rfl
  subst hPa
  rw [hRead'] at hDec
  have hOk := isoRom_word_ok ⟨s3%S3FastState.pcIdx f, hIdx⟩
  rw [hw] at hOk
  simp only [Option.map_some, hDec, Bool.and_eq_true, beq_iff_eq] at hOk
  rcases hOk with ⟨rfl, rfl⟩
  exact hNe hDec

private theorem isoBootCheck_transfer (cfg : TlbConfig) (m : BitVec 64 → BitVec 8) (h : Loaded m)
    (initTlb : List HwTlbEntry) :
    ∀ (n k0 : Nat) (flushed : Bool) (f : s3%S3FastState),
      k0 + n = 81 →
      s3%S3FastInv f →
      isoBootCheck n flushed f = true →
      after k0 resetMem = s3%S3FastState.toStage3State f →
      ArchEqModWalks (afterTlb cfg k0 m initTlb).base (after k0 m) →
      (flushed = true → (afterTlb cfg k0 m initTlb).tlb = []) →
      (∀ k, k0 ≤ k → k ≤ 82 → ArchEqModWalks (afterTlb cfg k m initTlb).base (after k m)) ∧
      (afterTlb cfg 82 m initTlb).tlb = [] := by
  intro n
  induction n with
  | zero =>
    intro k0 flushed f hSum hInv hChk hRun hEq hFl
    have hk0 : k0 = 81 := by omega
    subst hk0
    unfold isoBootCheck at hChk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hChk
    obtain ⟨⟨hF, hH⟩, hMret⟩ := hChk
    have hTlb81 : (afterTlb cfg 81 m initTlb).tlb = [] := hFl hF
    obtain ⟨hEq82, _, hKeep82⟩ := isoBoot_step cfg m h initTlb (Nat.le_refl 81) hInv hRun hH hMret hEq
    refine ⟨fun k hlo hhi => ?_, (hKeep82 (by decide)).trans hTlb81⟩
    rcases Nat.eq_or_lt_of_le hlo with rfl | hgt
    · exact hEq
    · have : k = 82 := by omega
      subst this; exact hEq82
  | succ n ih =>
    intro k0 flushed f hSum hInv hChk hRun hEq hFl
    unfold isoBootCheck at hChk
    dsimp only at hChk
    cases hS : s3%s3TStep f with
    | none =>
      rw [hS] at hChk
      simp only [Bool.and_false] at hChk
      cases hChk
    | some f' =>
      rw [hS] at hChk
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hChk
      obtain ⟨⟨hH, hSome⟩, hChk'⟩ := hChk
      cases hw : s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx f) with
      | none => rw [hw] at hSome; cases hSome
      | some w =>
        have hStep : s3%s3FastStep f = some f' := by rw [← s3%s3TStep_eq]; exact hS
        obtain ⟨hRef1, hInv'⟩ := s3%s3FastStep_refines f f' hInv hStep
        have hRun' : after (k0 + 1) resetMem = s3%S3FastState.toStage3State f' := by
          rw [after_add k0 1 resetMem, hRun]; exact hRef1
        obtain ⟨hEq1, hSf1, hKeep1⟩ := isoBoot_step cfg m h initTlb (by omega) hInv hRun hH hw hEq
        have hFl' : (flushed || (s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx f) ==
            some (encSfenceVma 0#5 0#5))) = true → (afterTlb cfg (k0 + 1) m initTlb).tlb = [] := by
          intro hor
          rcases Bool.or_eq_true_iff.mp hor with hf | hhit
          · by_cases hDec : decodeStage3 w = .sfenceVma 0#5 0#5
            · exact hSf1 hDec
            · exact (hKeep1 hDec).trans (hFl hf)
          · rw [hw] at hhit
            have hwEq : w = encSfenceVma 0#5 0#5 := by
              simpa only [beq_iff_eq, Option.some.injEq] using hhit
            exact hSf1 (by rw [hwEq]; decide)
        obtain ⟨hRest, hTlb82⟩ := ih (k0 + 1) _ f' (by omega) hInv' hChk' hRun' hEq1 hFl'
        refine ⟨fun k hlo hhi => ?_, hTlb82⟩
        rcases Nat.eq_or_lt_of_le hlo with rfl | hgt
        · exact hEq
        · exact hRest k (by omega) hhi

/-- **Boot Refinement & TLB Flush (`isolationTlb_boot_refines`):**
    for every `Loaded m`, every `cfg : TlbConfig`, every arbitrary `initTlb`, and every
    `k ≤ BOOT_STEPS = 82`, `afterTlb` agrees with `Isolation.after` modulo `mmuWalks`, and boot's
    `sfence.vma x0, x0` (`0x130`) flushes `tlb` to `[]` by `BOOT_STEPS`. -/
theorem isolationTlb_boot_refines (cfg : TlbConfig) (m : BitVec 64 → BitVec 8) (h : Loaded m)
    (initTlb : List HwTlbEntry) :
    (∀ k, k ≤ BOOT_STEPS → ArchEqModWalks (afterTlb cfg k m initTlb).base (after k m)) ∧
    (afterTlb cfg BOOT_STEPS m initTlb).tlb = [] := by
  have hInv0 : s3%S3FastInv isoBoot0 := ⟨rfl, .inl rfl, rfl⟩
  have ⟨hAll, hTlb⟩ := isoBootCheck_transfer cfg m h initTlb 81 0 false isoBoot0 rfl hInv0
    isoBootCheck_ok isoBoot0_toStage3State.symm rfl (fun hc => by cases hc)
  exact ⟨fun k hk => hAll k (Nat.zero_le k) hk, hTlb⟩

/-! ### Section 2: Sv39 Walk Invariance & Handler TLB Refinement -/

private theorem resetMem_ge_pt {a : BitVec 64} (ha : 0x80008000 ≤ a.toNat) : resetMem a = 0#8 := by
  have hl : ∀ (b : BitVec 64) (l : List (BitVec 32)), b.toNat ≤ 0x80004000 → l.length ≤ 214 →
      loadWordListByte b l a = none := by
    intro b l hb hlen
    unfold loadWordListByte
    split
    · rfl
    · have hd : (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
      dsimp only
      rw [hd, List.getElem?_eq_none (by omega)]
  unfold resetMem initStage3Mem
  rw [hl MROM_BASE _ (by decide) (by rw [show bootStage3SuperoptRom.length = 214 from rfl]; exact Nat.le_refl _),
      hl DOMA_CODE_BASE [] (by decide) (by decide), hl DOMB_CODE_BASE [] (by decide) (by decide)]

private theorem bootMem_zero_on_nonroot {a : BitVec 64}
    (ha : (0x80008008 ≤ a.toNat ∧ a.toNat ≤ 0x80008FFF) ∨
          (0x80009008 ≤ a.toNat ∧ a.toNat ≤ 0x80009FFF) ∨
          (0x8000B008 ≤ a.toNat ∧ a.toNat ≤ 0x8000BFFF) ∨
          (0x8000C008 ≤ a.toNat ∧ a.toNat ≤ 0x8000CFFF)) :
    bootMem a = 0#8 := by
  have hmiss : ∀ (p : BitVec 64), (a.toNat < p.toNat ∨ p.toNat + 8 ≤ a.toNat) → p.toNat + 8 ≤ 2 ^ 64 →
      ∀ m v, writeU64 m p v a = m a := fun p h hp m v => writeU64_miss m p v a hp h
  have hc : (a == STAGE3_VAULT_CANARY_ADDR) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl
    have : (STAGE3_VAULT_CANARY_ADDR).toNat = 0x80001000 := by decide
    omega
  unfold bootMem
  rw [hmiss (DOMB_L0_ADDR + 40#64) (by have h := (by decide : (DOMB_L0_ADDR + 40#64).toNat = 0x8000D028); omega) (by decide),
      hmiss (DOMB_L0_ADDR + 32#64) (by have h := (by decide : (DOMB_L0_ADDR + 32#64).toNat = 0x8000D020); omega) (by decide),
      hmiss (DOMB_L0_ADDR + 8#64) (by have h := (by decide : (DOMB_L0_ADDR + 8#64).toNat = 0x8000D008); omega) (by decide),
      hmiss DOMB_L1_ADDR (by have h := (by decide : DOMB_L1_ADDR.toNat = 0x8000C000); omega) (by decide),
      hmiss DOMB_L2_ADDR (by have h := (by decide : DOMB_L2_ADDR.toNat = 0x8000B000); omega) (by decide),
      hmiss 0x8000A018#64 (by have h := (by decide : (0x8000A018#64).toNat = 0x8000A018); omega) (by decide),
      hmiss 0x8000A010#64 (by have h := (by decide : (0x8000A010#64).toNat = 0x8000A010); omega) (by decide),
      hmiss 0x80009000#64 (by have h := (by decide : (0x80009000#64).toNat = 0x80009000); omega) (by decide),
      hmiss 0x80008000#64 (by have h := (by decide : (0x80008000#64).toNat = 0x80008000); omega) (by decide),
      hmiss STAGE3_VAULT_K2_ADDR (by have h := (by decide : STAGE3_VAULT_K2_ADDR.toNat = 0x80001028); omega) (by decide),
      hmiss STAGE3_VAULT_K1_ADDR (by have h := (by decide : STAGE3_VAULT_K1_ADDR.toNat = 0x80001020); omega) (by decide)]
  unfold writeByte
  rw [hc]
  exact resetMem_ge_pt (by omega)

private theorem kernelOk_pt_mem {d : Dom} {st : Stage3State} (h : KernelOk d st) {a : BitVec 64}
    (ha : 0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000FFFF) : st.mem a = bootMem a := by
  apply h.mem a
  · show (0x80000000#64 ≤ a && a < 0x80010000#64) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]; omega
  · simp only [Dom.own, Dom.code, Dom.data, inDomACode, inDomAData,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  · simp only [Dom.own, Dom.code, Dom.data, inDomBCode, inDomBData,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  · simp only [inMailbox, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega

private theorem kernelOk_pt_readU64 {d : Dom} {st : Stage3State} (h : KernelOk d st) {a : BitVec 64}
    (ha : 0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000FFF8) : readU64 st.mem a = readU64 bootMem a := by
  have hb : ∀ i, i < 8 → st.mem (a + BitVec.ofNat 64 i) = bootMem (a + BitVec.ofNat 64 i) := fun i hi =>
    kernelOk_pt_mem h (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have h0 : st.mem a = bootMem a := kernelOk_pt_mem h (by omega)
  unfold readU64
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), hb 4 (by decide),
      hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

private theorem bootMem_pt_roots_exact :
    readU64 bootMem 0x80008000#64 = PTE_DOMA_L2 ∧
    readU64 bootMem 0x80009000#64 = PTE_DOMA_L1 ∧
    readU64 bootMem 0x8000B000#64 = PTE_DOMB_L2 ∧
    readU64 bootMem 0x8000C000#64 = PTE_DOMB_L1 := by
  have rC : readU64 bootMem 0x8000C000#64 = PTE_DOMB_L1 := by
    unfold bootMem; dsimp only
    rw [readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide)]
    exact readU64_on _ _ _
  have rB : readU64 bootMem 0x8000B000#64 = PTE_DOMB_L2 := by
    unfold bootMem; dsimp only
    rw [readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide)]
    exact readU64_on _ _ _
  have r9 : readU64 bootMem 0x80009000#64 = PTE_DOMA_L1 := by
    unfold bootMem; dsimp only
    rw [readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide)]
    exact readU64_on _ _ _
  have r8 : readU64 bootMem 0x80008000#64 = PTE_DOMA_L2 := by
    unfold bootMem; dsimp only
    rw [readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide)]
    exact readU64_on _ _ _
  exact ⟨r8, r9, rB, rC⟩

private theorem ptSlot_toNat (base : BitVec 64) (v : BitVec 9) (hb : base.toNat < 0x80010000) :
    (base + (v.zeroExtend 64 <<< 3)).toNat = base.toNat + 8 * v.toNat := by
  have hv := v.isLt
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft,
    show (v.zeroExtend 64).toNat = v.toNat % 2 ^ 64 from BitVec.toNat_setWidth 64 v, Nat.shiftLeft_eq]
  omega

private theorem readU64_bootMem_zero_slot (base : BitVec 64) (v : BitVec 9) (hv : v ≠ 0#9)
    (hb : base = 0x80008000#64 ∨ base = 0x80009000#64 ∨ base = 0x8000B000#64 ∨ base = 0x8000C000#64) :
    readU64 bootMem (base + (v.zeroExtend 64 <<< 3)) = 0#64 := by
  have hvn : 1 ≤ v.toNat ∧ v.toNat < 512 := by
    have hlt := v.isLt
    have hne : v.toNat ≠ 0 := fun h0 => hv (BitVec.eq_of_toNat_eq h0)
    omega
  have ha : (base + (v.zeroExtend 64 <<< 3)).toNat = base.toNat + 8 * v.toNat :=
    ptSlot_toNat base v (by rcases hb with rfl | rfl | rfl | rfl <;> decide)
  have hbyte : ∀ i, i < 8 → bootMem (base + (v.zeroExtend 64 <<< 3) + BitVec.ofNat 64 i) = 0#8 := by
    intro i hi
    apply bootMem_zero_on_nonroot
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, ha]
    rcases hb with rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_ofNat]; omega)
  have h0 : bootMem (base + (v.zeroExtend 64 <<< 3)) = 0#8 := by
    have := hbyte 0 (by decide); rwa [BitVec.add_zero] at this
  unfold readU64
  rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide), hbyte 4 (by decide),
      hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]
  rfl

private theorem sv39WalkCore_eq_of_kernelOk {d : Dom} {s1 s2 : Stage3State}
    (h1 : KernelOk d s1) (h2 : KernelOk d s2) (va : BitVec 64) :
    sv39WalkCore s1.mem s1.satp va
      (fun a => pmpAllow8Range s1 PRIV_S a 8 PMP_R && inDramRange a 8) (fun _ => true) =
    sv39WalkCore s2.mem s2.satp va
      (fun a => pmpAllow8Range s2 PRIV_S a 8 PMP_R && inDramRange a 8) (fun _ => true) := by
  have hPmpEq : (fun a => pmpAllow8Range s1 PRIV_S a 8 PMP_R && inDramRange a 8) =
      (fun a => pmpAllow8Range s2 PRIV_S a 8 PMP_R && inDramRange a 8) := by
    funext a; rw [pmp_same h1.pmp h2.pmp]
  rw [hPmpEq, h1.satp, h2.satp]
  obtain ⟨r8, r9, rB, rC⟩ := bootMem_pt_roots_exact
  unfold sv39WalkCore
  cases isCanonicalSv39 va
  · rfl
  · cases d with
    | A =>
      have hm : satpMode Dom.A.satp = SATP_MODE_SV39 := by decide
      have hb2 : (satpPpn Dom.A.satp).zeroExtend 64 <<< 12 = 0x80008000#64 := by decide
      have hb1 : (ptePpn PTE_DOMA_L2).zeroExtend 64 <<< 12 = 0x80009000#64 := by decide
      have hb0 : (ptePpn PTE_DOMA_L1).zeroExtend 64 <<< 12 = 0x8000A000#64 := by decide
      simp only [hm, hb2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have h2nat : (0x80008000#64 + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)).toNat =
          0x80008000 + 8 * (va.extractLsb' 30 9).toNat := ptSlot_toNat _ _ (by decide)
      have h2lt := (va.extractLsb' 30 9).isLt
      rw [kernelOk_pt_readU64 h1 (by omega), kernelOk_pt_readU64 h2 (by omega)]
      by_cases hv2 : va.extractLsb' 30 9 = 0#9
      · rw [hv2, show 0x80008000#64 + ((0#9).zeroExtend 64 <<< 3) = 0x80008000#64 by decide, r8]
        have hnl2 : (!pteValid PTE_DOMA_L2 || pteReserved PTE_DOMA_L2) = false ∧ pteIsLeaf PTE_DOMA_L2 = false := by decide
        simp only [hnl2.1, hnl2.2, hb1, Bool.false_eq_true, ↓reduceIte]
        have h1nat : (0x80009000#64 + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3)).toNat =
            0x80009000 + 8 * (va.extractLsb' 21 9).toNat := ptSlot_toNat _ _ (by decide)
        have h1lt := (va.extractLsb' 21 9).isLt
        rw [kernelOk_pt_readU64 h1 (by omega), kernelOk_pt_readU64 h2 (by omega)]
        by_cases hv1 : va.extractLsb' 21 9 = 0#9
        · rw [hv1, show 0x80009000#64 + ((0#9).zeroExtend 64 <<< 3) = 0x80009000#64 by decide, r9]
          have hnl1 : (!pteValid PTE_DOMA_L1 || pteReserved PTE_DOMA_L1) = false ∧ pteIsLeaf PTE_DOMA_L1 = false := by decide
          simp only [hnl1.1, hnl1.2, hb0, Bool.false_eq_true, ↓reduceIte]
          have h0nat : (0x8000A000#64 + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3)).toNat =
              0x8000A000 + 8 * (va.extractLsb' 12 9).toNat := ptSlot_toNat _ _ (by decide)
          have h0lt := (va.extractLsb' 12 9).isLt
          rw [kernelOk_pt_readU64 h1 (by omega), kernelOk_pt_readU64 h2 (by omega)]
        · rw [readU64_bootMem_zero_slot 0x80009000#64 _ hv1 (.inr (.inl rfl))]
          simp only [show (!pteValid 0#64 || pteReserved 0#64) = true by decide, ↓reduceIte]
      · rw [readU64_bootMem_zero_slot 0x80008000#64 _ hv2 (.inl rfl)]
        simp only [show (!pteValid 0#64 || pteReserved 0#64) = true by decide, ↓reduceIte]
    | B =>
      have hm : satpMode Dom.B.satp = SATP_MODE_SV39 := by decide
      have hb2 : (satpPpn Dom.B.satp).zeroExtend 64 <<< 12 = 0x8000B000#64 := by decide
      have hb1 : (ptePpn PTE_DOMB_L2).zeroExtend 64 <<< 12 = 0x8000C000#64 := by decide
      have hb0 : (ptePpn PTE_DOMB_L1).zeroExtend 64 <<< 12 = 0x8000D000#64 := by decide
      simp only [hm, hb2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have h2nat : (0x8000B000#64 + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)).toNat =
          0x8000B000 + 8 * (va.extractLsb' 30 9).toNat := ptSlot_toNat _ _ (by decide)
      have h2lt := (va.extractLsb' 30 9).isLt
      rw [kernelOk_pt_readU64 h1 (by omega), kernelOk_pt_readU64 h2 (by omega)]
      by_cases hv2 : va.extractLsb' 30 9 = 0#9
      · rw [hv2, show 0x8000B000#64 + ((0#9).zeroExtend 64 <<< 3) = 0x8000B000#64 by decide, rB]
        have hnl2 : (!pteValid PTE_DOMB_L2 || pteReserved PTE_DOMB_L2) = false ∧ pteIsLeaf PTE_DOMB_L2 = false := by decide
        simp only [hnl2.1, hnl2.2, hb1, Bool.false_eq_true, ↓reduceIte]
        have h1nat : (0x8000C000#64 + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3)).toNat =
            0x8000C000 + 8 * (va.extractLsb' 21 9).toNat := ptSlot_toNat _ _ (by decide)
        have h1lt := (va.extractLsb' 21 9).isLt
        rw [kernelOk_pt_readU64 h1 (by omega), kernelOk_pt_readU64 h2 (by omega)]
        by_cases hv1 : va.extractLsb' 21 9 = 0#9
        · rw [hv1, show 0x8000C000#64 + ((0#9).zeroExtend 64 <<< 3) = 0x8000C000#64 by decide, rC]
          have hnl1 : (!pteValid PTE_DOMB_L1 || pteReserved PTE_DOMB_L1) = false ∧ pteIsLeaf PTE_DOMB_L1 = false := by decide
          simp only [hnl1.1, hnl1.2, hb0, Bool.false_eq_true, ↓reduceIte]
          have h0nat : (0x8000D000#64 + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3)).toNat =
              0x8000D000 + 8 * (va.extractLsb' 12 9).toNat := ptSlot_toNat _ _ (by decide)
          have h0lt := (va.extractLsb' 12 9).isLt
          rw [kernelOk_pt_readU64 h1 (by omega), kernelOk_pt_readU64 h2 (by omega)]
        · rw [readU64_bootMem_zero_slot 0x8000C000#64 _ hv1 (.inr (.inr (.inr rfl)))]
          simp only [show (!pteValid 0#64 || pteReserved 0#64) = true by decide, ↓reduceIte]
      · rw [readU64_bootMem_zero_slot 0x8000B000#64 _ hv2 (.inr (.inr (.inl rfl)))]
        simp only [show (!pteValid 0#64 || pteReserved 0#64) = true by decide, ↓reduceIte]

private theorem tlbCoherent3_of_kernelOk {cfg : TlbConfig} {d : Dom} {s1 s2 : Stage3State}
    {tlb : List HwTlbEntry} (h1 : KernelOk d s1) (h2 : KernelOk d s2)
    (hCoh : tlbCoherent3 cfg s1 tlb) :
    tlbCoherent3 cfg s2 tlb := by
  intro hSv e he va hCan hMatch
  rw [sv39WalkCore_eq_of_kernelOk h2 h1 va]
  rw [h2.satp, ← h1.satp] at hSv hMatch
  exact hCoh hSv e he va hCan hMatch

/-! ### Abstract Handler Run with `sfence.vma x0, x0` Tracking -/

private def hRunTlb (ok : HAbs → Bool) (ne : List (BitVec 5 × BitVec 64)) :
    Nat → Bool → HAbs → Option (List (HAbs × Bool))
  | n, fl, a =>
    if !(ok a && keepsMtvec (s3%S3Abs.pcIdx a)) then none
    else if hEnd (s3%S3Abs.pcIdx a) then some [(a, fl)]
    else
      let fl' := fl || (s3%WordTree.get s3%s3RomTree (s3%S3Abs.pcIdx a) == some (encSfenceVma 0#5 0#5))
      match n with
      | 0 => none
      | n + 1 =>
        match s3%s3AbsStep ne a with
        | some [b] => hRunTlb ok ne n fl' b
        | some [b, c] =>
          match hRunTlb ok ne n fl' b, hRunTlb ok ne n fl' c with
          | some l, some m => some (l ++ m)
          | _, _ => none
        | _ => none

private def hAllTlb (ne : List (BitVec 5 × BitVec 64)) (send : Bool) (cause satp : BitVec 64)
    (a7 : HAV) : Bool :=
  match hRunTlb (hOk satp send) ne 199 false (hEntry cause satp a7) with
  | some l => l.all fun p => hDone satp send p.1 && (!send || p.2)
  | none => false

private theorem all_send_tlb :
    hAllTlb [] true CAUSE_ECALL_U SATP_DOMA (s3%S3AV.const 3#64) = true := by decide +kernel

private theorem all_other_tlb :
    ([SATP_DOMA, SATP_DOMB].all fun satp => otherCauses.all fun c =>
      hAllTlb [] false c satp (s3%S3AV.sym (some 17#5) 0#64)) = true := by decide +kernel

private theorem all_verify_tlb :
    hAllTlb [] false CAUSE_ECALL_U SATP_DOMB (s3%S3AV.const 4#64) = true := by decide +kernel

private theorem all_refuse_A_tlb :
    hAllTlb [(17#5, 3#64)] false CAUSE_ECALL_U SATP_DOMA (s3%S3AV.sym (some 17#5) 0#64) = true := by
  decide +kernel

private theorem all_refuse_B_tlb :
    hAllTlb [(17#5, 4#64)] false CAUSE_ECALL_U SATP_DOMB (s3%S3AV.sym (some 17#5) 0#64) = true := by
  decide +kernel

private theorem hRunTlb_sound (cfg : TlbConfig) {ok : HAbs → Bool}
    {env : Option (BitVec 5) → BitVec 64} {ne : List (BitVec 5 × BitVec 64)}
    (hne : ∀ p ∈ ne, env (some p.1) ≠ p.2) {ps : s3%Stage3Pages} {u0 : List (BitVec 8)}
    {tv : BitVec 64} :
    ∀ (n : Nat) (fl : Bool) (a : HAbs) (g : HFast) (mt : Stage3TlbState) (l : List (HAbs × Bool)),
      s3%S3Rel env ps u0 a g → s3%S3FastState.mtvec g = tv →
      s3%S3FastInv g →
      ArchEqModWalks mt.base (s3%S3FastState.toStage3State g) →
      (fl = true → mt.tlb = []) →
      hRunTlb ok ne n fl a = some l →
      ∃ k, k ≤ n ∧ ∃ p ∈ l, ∃ g',
        s3%s3FastRun k g = some g' ∧ hEnd (s3%S3Abs.pcIdx p.1) = true ∧ ok p.1 = true ∧
        s3%S3Rel env ps u0 p.1 g' ∧ s3%S3FastState.mtvec g' = tv ∧
        (∀ j, j ≤ k → ∃ x, s3%s3FastRun j g = some x ∧ HCover ok env ps u0 tv x) ∧
        (∀ j, j ≤ k → ArchEqModWalks (runStage3Tlb cfg j mt).base (runStage3 j (s3%S3FastState.toStage3State g))) ∧
        (∀ e ∈ (runStage3Tlb cfg k mt).tlb, e ∈ mt.tlb) ∧
        (p.2 = true → (runStage3Tlb cfg k mt).tlb = []) := by
  intro n
  induction n with
  | zero =>
    intro fl a g mt l hR hv hInv hEq hFl h
    unfold hRunTlb at h
    split at h
    · cases h
    · rename_i hO
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hO
      split at h
      · rename_i hM; cases h
        exact ⟨0, Nat.le_refl _, (a, fl), List.mem_singleton.mpr rfl, g, rfl, hM, hO.1, hR, hv,
          fun j hj => by cases Nat.le_zero.mp hj; exact ⟨g, rfl, a, hO.1, hR, hv⟩,
          fun j hj => by cases Nat.le_zero.mp hj; exact hEq,
          fun _ he => he, hFl⟩
      · cases h
  | succ n ih =>
    intro fl a g mt l hR hv hInv hEq hFl h
    unfold hRunTlb at h
    split at h
    · cases h
    · rename_i hO
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hO
      split at h
      · rename_i hM; cases h
        exact ⟨0, Nat.zero_le _, (a, fl), List.mem_singleton.mpr rfl, g, rfl, hM, hO.1, hR, hv,
          fun j hj => by cases Nat.le_zero.mp hj; exact ⟨g, rfl, a, hO.1, hR, hv⟩,
          fun j hj => by cases Nat.le_zero.mp hj; exact hEq,
          fun _ he => he, hFl⟩
      · dsimp only at h
        have hTv : ∀ g', s3%s3FastStep g = some g' → s3%S3FastState.mtvec g' = tv := fun g' hg =>
          (fastStep_mtvec hg (by rw [s3%S3Rel.pc hR]; exact hO.2)).trans hv
        have glue : ∀ (b' : HAbs) (g' : HFast) (l' : List (HAbs × Bool)),
            s3%s3FastStep g = some g' → s3%S3Rel env ps u0 b' g' →
            hRunTlb ok ne n (fl || (s3%WordTree.get s3%s3RomTree (s3%S3Abs.pcIdx a) == some (encSfenceVma 0#5 0#5))) b' = some l' →
            (∀ y ∈ l', y ∈ l) →
            ∃ k, k ≤ n + 1 ∧ ∃ p ∈ l, ∃ g'',
              s3%s3FastRun k g = some g'' ∧ hEnd (s3%S3Abs.pcIdx p.1) = true ∧ ok p.1 = true ∧
              s3%S3Rel env ps u0 p.1 g'' ∧ s3%S3FastState.mtvec g'' = tv ∧
              (∀ j, j ≤ k → ∃ x, s3%s3FastRun j g = some x ∧ HCover ok env ps u0 tv x) ∧
              (∀ j, j ≤ k → ArchEqModWalks (runStage3Tlb cfg j mt).base (runStage3 j (s3%S3FastState.toStage3State g))) ∧
              (∀ e ∈ (runStage3Tlb cfg k mt).tlb, e ∈ mt.tlb) ∧
              (p.2 = true → (runStage3Tlb cfg k mt).tlb = []) := by
          intro b' g' l' hg hR' hl hSub
          obtain ⟨hB1, hI1, hT1, hSf1⟩ := s3FastStep_tlb_refines cfg hInv hg hEq
          have hSpec1 := (s3%s3FastStep_refines g g' hInv hg).1
          have hFl' : (fl || (s3%WordTree.get s3%s3RomTree (s3%S3Abs.pcIdx a) == some (encSfenceVma 0#5 0#5))) = true →
              (stepStage3Tlb cfg mt).tlb = [] := by
            intro hor
            rcases Bool.or_eq_true_iff.mp hor with hf | hhit
            · exact List.eq_nil_iff_forall_not_mem.mpr fun e he => by
                have hm := hT1 e he; rw [hFl hf] at hm; cases hm
            · have hw : s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx g) = some (encSfenceVma 0#5 0#5) := by
                rw [s3%S3Rel.pc hR]; exact eq_of_beq hhit
              exact hSf1 (s3%S3Rel.halted hR) hw
          obtain ⟨k, hk, p, hp, g'', hg', hE, hOc, hR'', hv'', hAll, hAllTlb, hTk, hPf⟩ :=
            ih _ b' g' (stepStage3Tlb cfg mt) l' hR' (hTv g' hg) hI1 hB1 hFl' hl
          have hS : ∀ j, s3%s3FastRun (j + 1) g = s3%s3FastRun j g' := by
            intro j
            change (match s3%s3FastStep g with | some f' => s3%s3FastRun j f' | none => none) = _
            rw [hg]
          refine ⟨k + 1, Nat.succ_le_succ hk, p, hSub p hp, g'', (hS k).trans hg', hE, hOc, hR'', hv'',
            fun j hj => ?_, fun j hj => ?_, fun e he => hT1 e (hTk e he), fun hp2 => hPf hp2⟩
          · cases j with
            | zero => exact ⟨g, rfl, a, hO.1, hR, hv⟩
            | succ j => rw [hS]; exact hAll j (Nat.le_of_succ_le_succ hj)
          · cases j with
            | zero => exact hEq
            | succ j =>
              show ArchEqModWalks (runStage3Tlb cfg j (stepStage3Tlb cfg mt)).base
                (runStage3 j (stepStage3 (s3%S3FastState.toStage3State g)))
              rw [hSpec1]
              exact hAllTlb j (Nat.le_of_succ_le_succ hj)
        split at h
        · rename_i b hS
          obtain ⟨b', hb, g', hg, hR'⟩ := s3%s3AbsStep_sound hne hR hS
          cases List.mem_singleton.mp hb
          exact glue b g' l hg hR' h fun _ hy => hy
        · rename_i b c hS
          obtain ⟨b', hb, g', hg, hR'⟩ := s3%s3AbsStep_sound hne hR hS
          split at h
          · rename_i l1 l2 h1 h2
            cases h
            rcases List.mem_cons.mp hb with hb1 | hb2
            · exact glue b' g' l1 hg hR' (hb1 ▸ h1) fun y hy => List.mem_append_left _ hy
            · exact glue b' g' l2 hg hR' (List.mem_singleton.mp hb2 ▸ h2) fun y hy => List.mem_append_right _ hy
          · cases h
        · cases h

private theorem handlerTlb_of_all (cfg : TlbConfig) {d : Dom} {st : Stage3State} (h : TrapState d st)
    (mt : Stage3TlbState) (hEq : ArchEqModWalks mt.base st)
    (hCoh : tlbCoherent3 cfg mt.base mt.tlb)
    (ne : List (BitVec 5 × BitVec 64)) (send : Bool) (a7 : HAV)
    (h7 : s3%S3AV.den (s3%s3Env st) a7 (st.regs 17#5)) (hne : ∀ p ∈ ne, st.regs p.1 ≠ p.2)
    (hS : send = true → d = .A ∧ st.mcause = CAUSE_ECALL_U ∧ st.regs 17#5 = SYS_IPC_SEND_MAC)
    (hA : hAllTlb ne send st.mcause st.satp a7 = true) :
    ∃ n, n ≤ 200 ∧ Handles d st n ∧
      (∀ j, j ≤ n → ArchEqModWalks (runStage3Tlb cfg j mt).base (runStage3 j st)) ∧
      ((runStage3 n st).halted = true → (runStage3 n st).privMode = PRIV_M) ∧
      ((runStage3Tlb cfg n mt).base.privMode ≠ PRIV_M →
        tlbCoherent3 cfg (runStage3Tlb cfg n mt).base (runStage3Tlb cfg n mt).tlb) ∧
      (send = true → UserState .B (runStage3 n st)) := by
  unfold hAllTlb at hA
  split at hA
  case h_2 => cases hA
  rename_i l hl
  have hR := hEntry_rel h a7 h7
  have hInv0 : s3%S3FastInv (s3%s3OfState st) := ⟨rfl, .inr h.pmp, by
    change st.mstatus.getLsbD 17 = false; rw [h.mstatus]; decide⟩
  have hEq0 : ArchEqModWalks mt.base (s3%S3FastState.toStage3State (s3%s3OfState st)) := by
    rw [ofState_eq h]; exact hEq
  obtain ⟨k, hk, p, hp, g, hg, hE, hOb, hRel, hTv, hSt, hAllTlb, hTlbK, hFlK⟩ :=
    hRunTlb_sound cfg (env := s3%s3Env st) (fun p hp => hne p hp) 199 false _ _ mt l hR rfl hInv0 hEq0
      (fun hc => by cases hc) hl
  have hDp := List.all_eq_true.mp hA p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hDp
  obtain ⟨hD, hSendFl⟩ := hDp
  have hInv : s3%S3FastInv g := ⟨by rw [s3%S3Rel.frame hRel]; rfl, .inr (s3%S3Rel.pmp hRel), by
    rw [s3%S3Rel.mstat hRel]; decide⟩
  have hMem0 : s3%mkPageMem (s3%s3PagesOf st.mem) = st.mem := s3%mkPageMem_s3PagesOf st.mem h.rom
  have hAt : ∀ j, j ≤ k → (runStage3 j st).privMode = PRIV_M ∧ (runStage3 j st).halted = false ∧
      (∀ a, inMailbox a = false → (runStage3 j st).mem a = st.mem a) ∧
      ((runStage3 j st).satp = st.satp ∨ (send = true ∧ (runStage3 j st).satp = SATP_DOMB)) := by
    intro j hj
    obtain ⟨x, hx, a, ha, hRa, _⟩ := hSt j hj
    have h1 := (s3%s3FastRun_runStage3 j _ x hInv0 hx).1
    rw [ofState_eq h] at h1
    rw [h1]
    simp only [hOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ha
    refine ⟨rfl, s3%S3Rel.halted hRa, fun a' ha' => ?_, ?_⟩
    · exact (pages_miss hRa ha.1 a' ha').trans (congrFun hMem0 a')
    · have hs : s3%S3FastState.satp x = s3%S3Abs.satp a := s3%S3Rel.satp hRa
      change s3%S3FastState.satp x = _ ∨ _ ∧ s3%S3FastState.satp x = _
      rw [hs]; exact ha.2
  have hEndEq := (s3%s3FastRun_runStage3 k _ g hInv0 hg).1
  rw [ofState_eq h] at hEndEq
  have hLast : runStage3 (k + 1) st = stepStage3 (s3%S3FastState.toStage3State g) := by
    rw [s3%runStage3_succ_last, hEndEq]
  have hAllSt : ∀ j, j ≤ k → ArchEqModWalks (runStage3Tlb cfg j mt).base (runStage3 j st) := by
    intro j hj
    have := hAllTlb j hj
    rwa [ofState_eq h] at this
  have hEqG : ArchEqModWalks (runStage3Tlb cfg k mt).base (s3%S3FastState.toStage3State g) := by
    rw [← hEndEq]; exact hAllSt k (Nat.le_refl k)
  obtain ⟨hStepBase, hStepWord, _⟩ := s3FastStep_tlb_step cfg g (runStage3Tlb cfg k mt) hInv hEqG
  have hEqLast : ArchEqModWalks (runStage3Tlb cfg (k + 1) mt).base (runStage3 (k + 1) st) := by
    rw [runStage3Tlb_add cfg k 1 mt, hLast]; exact hStepBase
  have hAllLast : ∀ j, j ≤ k + 1 → ArchEqModWalks (runStage3Tlb cfg j mt).base (runStage3 j st) := by
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact hEqLast
    · exact hAllSt j (Nat.le_of_lt_succ hlt)
  have hEmpty : (s3%S3Abs.stores p.1).isEmpty = true → s3%mkPageMem (s3%S3FastState.pages g) = st.mem := fun he => by
    rw [pages_same hRel he]; exact hMem0
  have hSatpG : s3%S3FastState.satp g = s3%S3Abs.satp p.1 := s3%S3Rel.satp hRel
  have hD' : (send = false ∧ (s3%S3Abs.stores p.1).isEmpty = true ∧ s3%S3Abs.satp p.1 = st.satp) ∨
      (send = true ∧ s3%S3Abs.satp p.1 = SATP_DOMB ∧ s3%WordTree.get s3%s3RomTree (s3%S3Abs.pcIdx p.1) = some encMret) := by
    cases hsd : send
    · rw [hsd] at hD
      simp only [hDone, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hD
      exact .inl ⟨rfl, hD⟩
    · rw [hsd] at hD
      simp only [hDone, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hD
      exact .inr ⟨rfl, hD⟩
  have hPc : s3%S3FastState.pcIdx g = s3%S3Abs.pcIdx p.1 := s3%S3Rel.pc hRel
  simp only [hOk, Bool.and_eq_true] at hOb
  replace hE : s3%WordTree.get s3%s3RomTree (s3%S3Abs.pcIdx p.1) = some encMret ∨
      s3%WordTree.get s3%s3RomTree (s3%S3Abs.pcIdx p.1) = some encWfi := by
    unfold PhysProofOS.Isolation.hEnd at hE
    simpa only [Bool.or_eq_true, beq_iff_eq] using hE
  have mkHandles : (∀ a, inMailbox a = false → (runStage3 (k + 1) st).mem a = st.mem a) →
      ((runStage3 (k + 1) st).satp = st.satp ∨ (send = true ∧ (runStage3 (k + 1) st).satp = SATP_DOMB)) →
      (((runStage3 (k + 1) st).halted = true ∧ (runStage3 (k + 1) st).mem = st.mem ∧ (runStage3 (k + 1) st).satp = d.satp) ∨
        (UserState d (runStage3 (k + 1) st) ∧ (runStage3 (k + 1) st).mem = st.mem) ∨
        (send = true ∧ UserState .B (runStage3 (k + 1) st))) →
      (send = false ∨ (send = true ∧ UserState .B (runStage3 (k + 1) st))) →
      Handles d st (k + 1) := by
    intro hm hs hd hsend
    have hSatp : ∀ j, j ≤ k + 1 → (runStage3 j st).satp = st.satp ∨ (send = true ∧ (runStage3 j st).satp = SATP_DOMB) := by
      intro j hj
      rcases Nat.lt_or_ge k j with hlt | hge
      · rw [show j = k + 1 by omega]; exact hs
      · exact (hAt j hge).2.2.2
    refine ⟨fun j hj => (hAt j (by omega)).1, fun j hj => (hAt j (by omega)).2.1, fun j hj => ?_, ?_⟩
    · rcases Nat.lt_or_ge k j with hlt | hge
      · rw [show j = k + 1 by omega]; exact hm
      · exact (hAt j hge).2.2.1
    · rcases hsend with hf | ⟨ht, hu⟩
      · have hSatp' : ∀ j, j ≤ k + 1 → (runStage3 j st).satp = d.satp := fun j hj => by
          rcases hSatp j hj with e | ⟨e, _⟩
          · exact e.trans h.satp
          · rw [hf] at e; cases e
        rcases hd with ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, _⟩
        · exact .inl ⟨a, b, c, hSatp'⟩
        · exact .inr (.inl ⟨a, b, hSatp'⟩)
        · rw [hf] at a; cases a
      · obtain ⟨hdA, hc, h17⟩ := hS ht
        refine .inr (.inr ⟨hdA, hc, h17, hu, fun j hj => ?_⟩)
        rcases hSatp j hj with e | ⟨_, e⟩
        · left; rw [e, h.satp, hdA]; rfl
        · right; exact e
  rcases hE with hMret | hWfi
  · have hM := s3%s3Fast_mret_general g (s3%S3Rel.halted hRel) hInv (hPc ▸ hMret) (s3%S3Rel.mstat hRel)
    rw [hM] at hLast
    have hTlbLast : (runStage3Tlb cfg (k + 1) mt).tlb = (runStage3Tlb cfg k mt).tlb := by
      rw [runStage3Tlb_add cfg k 1 mt]
      exact (hStepWord encMret (s3%S3Rel.halted hRel) (hPc ▸ hMret)).2 (by decide)
    have hMm : ∀ a, inMailbox a = false → (runStage3 (k + 1) st).mem a = st.mem a := fun a ha => by
      rw [hLast]; exact (pages_miss hRel hOb.1 a ha).trans (congrFun hMem0 a)
    have hUser : ∀ e : Dom, s3%S3Abs.satp p.1 = e.satp → UserState e (runStage3 (k + 1) st) := by
      intro e he
      exact {
        satp := by rw [hLast]; exact hSatpG.trans he
        pmp := by rw [hLast]; exact s3%S3Rel.pmp hRel
        mtvec := by rw [hLast]; exact hTv.trans h.mtvec
        x0 := by rw [hLast]; rfl
        running := by rw [hLast]; exact ⟨s3%S3Rel.halted hRel, rfl⟩
        mem := fun a h1 h2 h3 h4 => (hMm a h4).trans (h.mem a h1 h2 h3 h4)
        priv := by rw [hLast]
        mstatus := by rw [hLast] }
    rcases hD' with ⟨hsd, he, hs⟩ | ⟨ht, hs, _⟩
    · have hSame : (runStage3 (k + 1) st).mem = st.mem := by rw [hLast]; exact hEmpty he
      have hU := hUser d (hs.trans h.satp)
      refine ⟨k + 1, by omega, mkHandles hMm (.inl (by rw [hU.satp, h.satp])) (.inr (.inl ⟨hU, hSame⟩)) (.inl hsd),
        hAllLast, (fun hH => by rw [hU.running.1] at hH; cases hH), (fun _ => ?_), (fun hT => by rw [hsd] at hT; cases hT)⟩
      rw [hTlbLast]
      have hCohSt : tlbCoherent3 cfg st mt.tlb := tlbCoherent3_of_archEq hEq hCoh
      have hCohPost : tlbCoherent3 cfg (runStage3 (k + 1) st) mt.tlb :=
        tlbCoherent3_of_kernelOk h.toKernelOk hU.toKernelOk hCohSt
      exact tlbCoherent3_of_subset_iso hTlbK (tlbCoherent3_of_archEq (archEq_symm hEqLast) hCohPost)
    · have hU := hUser .B hs
      have hp2 : p.2 = true := by
        rcases hSendFl with hF | hT
        · rw [ht] at hF; cases hF
        · exact hT
      have hTlbNil : (runStage3Tlb cfg (k + 1) mt).tlb = [] := hTlbLast.trans (hFlK hp2)
      refine ⟨k + 1, by omega, mkHandles hMm (.inr ⟨ht, hU.satp⟩) (.inr (.inr ⟨ht, hU⟩)) (.inr ⟨ht, hU⟩),
        hAllLast, (fun hH => by rw [hU.running.1] at hH; cases hH), (fun _ => ?_), (fun _ => hU)⟩
      rw [hTlbNil]; exact tlbCoherent3_nil cfg _
  · obtain ⟨g', hg', hH, hP, hS'⟩ := fastStep_wfi (s3%S3Rel.halted hRel) (hPc ▸ hWfi)
    have hW := (s3%s3FastStep_refines g g' hInv hg').1
    rw [hW] at hLast
    rcases hD' with ⟨hsd, he, hs⟩ | ⟨_, _, hc⟩
    · have hSame : (runStage3 (k + 1) st).mem = st.mem := by
        rw [hLast]; change s3%mkPageMem (s3%S3FastState.pages g') = _; rw [hP]; exact hEmpty he
      have hSt' : (runStage3 (k + 1) st).satp = st.satp := by
        rw [hLast]; exact hS'.trans (hSatpG.trans hs)
      have hPrivM : (runStage3 (k + 1) st).privMode = PRIV_M := by rw [hLast]; rfl
      refine ⟨k + 1, by omega,
        mkHandles (fun a _ => congrFun hSame a) (.inl hSt')
          (.inl ⟨by rw [hLast]; exact hH, hSame, hSt'.trans h.satp⟩) (.inl hsd),
        hAllLast, (fun _ => hPrivM), (fun hNotM => ?_), (fun hT => by rw [hsd] at hT; cases hT)⟩
      exfalso
      have hPm : (runStage3Tlb cfg (k + 1) mt).base.privMode = PRIV_M :=
        ((congrArg Stage3State.privMode (archEq_with hEqLast)).symm).trans hPrivM
      exact hNotM hPm
    · rw [hWfi] at hc; exact absurd hc (by decide)

private theorem handlerTlb_runs (cfg : TlbConfig) {d : Dom} {st : Stage3State} (h : TrapState d st)
    (mt : Stage3TlbState) (hEq : ArchEqModWalks mt.base st)
    (hCoh : tlbCoherent3 cfg mt.base mt.tlb) :
    ∃ n, n ≤ 200 ∧ Handles d st n ∧
      (∀ j, j ≤ n → ArchEqModWalks (runStage3Tlb cfg j mt).base (runStage3 j st)) ∧
      ((runStage3 n st).halted = true → (runStage3 n st).privMode = PRIV_M) ∧
      ((runStage3Tlb cfg n mt).base.privMode ≠ PRIV_M →
        tlbCoherent3 cfg (runStage3Tlb cfg n mt).base (runStage3Tlb cfg n mt).tlb) := by
  by_cases hc : st.mcause = CAUSE_ECALL_U
  · cases d with
    | A =>
      have hs : st.satp = SATP_DOMA := h.satp
      by_cases h7 : st.regs 17#5 = SYS_IPC_SEND_MAC
      · obtain ⟨n, hn, hh, h1, h2, h3, _⟩ := handlerTlb_of_all cfg h mt hEq hCoh [] true (s3%S3AV.const 3#64) h7 (fun _ hp => nomatch hp)
          (fun _ => ⟨rfl, hc, h7⟩) (by rw [hc, hs]; exact all_send_tlb)
        exact ⟨n, hn, hh, h1, h2, h3⟩
      · obtain ⟨n, hn, hh, h1, h2, h3, _⟩ := handlerTlb_of_all cfg h mt hEq hCoh [(17#5, 3#64)] false (s3%S3AV.sym (some 17#5) 0#64)
          (BitVec.add_zero _).symm (fun p hp => by cases List.mem_singleton.mp hp; exact h7)
          (fun hf => nomatch hf) (by rw [hc, hs]; exact all_refuse_A_tlb)
        exact ⟨n, hn, hh, h1, h2, h3⟩
    | B =>
      have hs : st.satp = SATP_DOMB := h.satp
      by_cases h7 : st.regs 17#5 = SYS_IPC_VERIFY_MAC
      · obtain ⟨n, hn, hh, h1, h2, h3, _⟩ := handlerTlb_of_all cfg h mt hEq hCoh [] false (s3%S3AV.const 4#64) h7 (fun _ hp => nomatch hp)
          (fun hf => nomatch hf) (by rw [hc, hs]; exact all_verify_tlb)
        exact ⟨n, hn, hh, h1, h2, h3⟩
      · obtain ⟨n, hn, hh, h1, h2, h3, _⟩ := handlerTlb_of_all cfg h mt hEq hCoh [(17#5, 4#64)] false (s3%S3AV.sym (some 17#5) 0#64)
          (BitVec.add_zero _).symm (fun p hp => by cases List.mem_singleton.mp hp; exact h7)
          (fun hf => nomatch hf) (by rw [hc, hs]; exact all_refuse_B_tlb)
        exact ⟨n, hn, hh, h1, h2, h3⟩
  · have hmem : st.mcause ∈ otherCauses := List.mem_filter.mpr ⟨h.cause, by rw [bne_iff_ne]; exact hc⟩
    have hsat : st.satp ∈ [SATP_DOMA, SATP_DOMB] := by
      rw [h.satp]; cases d
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨n, hn, hh, h1, h2, h3, _⟩ := handlerTlb_of_all cfg h mt hEq hCoh [] false (s3%S3AV.sym (some 17#5) 0#64)
      (BitVec.add_zero _).symm (fun _ hp => nomatch hp) (fun hf => nomatch hf)
      (List.all_eq_true.mp (List.all_eq_true.mp all_other_tlb _ hsat) _ hmem)
    exact ⟨n, hn, hh, h1, h2, h3⟩

private theorem handles_pos_local {d : Dom} {st : Stage3State} {n : Nat}
    (ht : TrapState d st) (hh : Handles d st n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exfalso
    have hp : ∀ e, ¬ UserState e st := fun e x => by
      have := ht.priv.symm.trans x.priv; revert this; decide
    rcases hh.done with x | x | x
    · have := ht.running.1.symm.trans x.1; cases this
    · exact hp _ x.1
    · exact hp _ x.2.2.2.1
  · exact h

private theorem isolationTlb_after_boot (cfg : TlbConfig) :
    ∀ (n : Nat) (d : Dom) (st : Stage3State) (mt : Stage3TlbState),
      UserState d st →
      ArchEqModWalks mt.base st →
      tlbCoherent3 cfg mt.base mt.tlb →
      ArchEqModWalks (runStage3Tlb cfg n mt).base (runStage3 n st) ∧
      ((runStage3Tlb cfg n mt).base.privMode ≠ PRIV_M →
        tlbCoherent3 cfg (runStage3Tlb cfg n mt).base (runStage3Tlb cfg n mt).tlb) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro d st mt hU hEq hCoh
    cases n with
    | zero => exact ⟨hEq, fun _ => hCoh⟩
    | succ n' =>
      have hRef1 : ArchEqModWalks (stepStage3Tlb cfg mt).base (stepStage3 mt.base) :=
        stepStage3Tlb_refines_stepStage3_of_coherent cfg mt hCoh
      have hEq1 : ArchEqModWalks (stepStage3Tlb cfg mt).base (stepStage3 st) :=
        archEq_trans hRef1 (stepStage3_archEqModWalks hEq)
      have hNext := (stepUser d st hU).1
      have hKok1 : KernelOk d (stepStage3 st) := by
        rcases hNext with hu | ht
        · exact hu.toKernelOk
        · exact ht.toKernelOk
      have hKokM : KernelOk d mt.base := kernelOk_of_archEq hEq hU.toKernelOk
      have hKokM1 : KernelOk d (stepStage3 mt.base) :=
        kernelOk_of_archEq (stepStage3_archEqModWalks hEq) hKok1
      have hCoh1 : tlbCoherent3 cfg (stepStage3Tlb cfg mt).base (stepStage3Tlb cfg mt).tlb :=
        stepStage3Tlb_preserves_coherent cfg mt hCoh (hKokM1.satp.trans hKokM.satp.symm)
          (fun va _ => sv39WalkCore_eq_of_kernelOk hKokM1 hKokM va)
      show ArchEqModWalks (runStage3Tlb cfg n' (stepStage3Tlb cfg mt)).base (runStage3 n' (stepStage3 st)) ∧
        ((runStage3Tlb cfg n' (stepStage3Tlb cfg mt)).base.privMode ≠ PRIV_M →
          tlbCoherent3 cfg (runStage3Tlb cfg n' (stepStage3Tlb cfg mt)).base
            (runStage3Tlb cfg n' (stepStage3Tlb cfg mt)).tlb)
      rcases hNext with hU1 | hT1
      · exact ih n' (Nat.lt_succ_self n') d (stepStage3 st) (stepStage3Tlb cfg mt) hU1 hEq1 hCoh1
      · obtain ⟨m, _, hh, hAll, hHaltM, hPostCoh⟩ := handlerTlb_runs cfg hT1 (stepStage3Tlb cfg mt) hEq1 hCoh1
        rcases Nat.le_total n' m with hle | hge
        · refine ⟨hAll n' hle, fun hNotM => ?_⟩
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt
          · exact hPostCoh hNotM
          · exfalso
            have hPm : (runStage3Tlb cfg n' (stepStage3Tlb cfg mt)).base.privMode = PRIV_M :=
              ((congrArg Stage3State.privMode (archEq_with (hAll n' hle))).symm).trans (hh.mode n' hlt)
            exact hNotM hPm
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
          have hmPos : 0 < m := handles_pos_local hT1 hh
          rw [runStage3Tlb_add cfg m r, runStage3_add m r]
          have hEqM := hAll m (Nat.le_refl m)
          rcases hh.done with x | x | x
          · have hHaltTlb : (runStage3Tlb cfg m (stepStage3Tlb cfg mt)).base.halted = true :=
              ((congrArg Stage3State.halted (archEq_with hEqM)).symm).trans x.1
            rw [runStage3Tlb_halted cfg hHaltTlb r, run_halted x.1 r]
            refine ⟨hEqM, fun hNotM => ?_⟩
            exfalso
            have hPm : (runStage3Tlb cfg m (stepStage3Tlb cfg mt)).base.privMode = PRIV_M :=
              ((congrArg Stage3State.privMode (archEq_with hEqM)).symm).trans (hHaltM x.1)
            exact hNotM hPm
          · have hNotM : (runStage3Tlb cfg m (stepStage3Tlb cfg mt)).base.privMode ≠ PRIV_M := by
              have hPu : (runStage3Tlb cfg m (stepStage3Tlb cfg mt)).base.privMode = PRIV_U :=
                ((congrArg Stage3State.privMode (archEq_with hEqM)).symm).trans x.1.priv
              rw [hPu]; decide
            exact ih r (by omega) d _ _ x.1 hEqM (hPostCoh hNotM)
          · have hNotM : (runStage3Tlb cfg m (stepStage3Tlb cfg mt)).base.privMode ≠ PRIV_M := by
              have hPu : (runStage3Tlb cfg m (stepStage3Tlb cfg mt)).base.privMode = PRIV_U :=
                ((congrArg Stage3State.privMode (archEq_with hEqM)).symm).trans x.2.2.2.1.priv
              rw [hPu]; decide
            exact ih r (by omega) .B _ _ x.2.2.2.1 hEqM (hPostCoh hNotM)

/-! ### Section 3: Main Refinement, Integrity & Confidentiality Theorems -/

/-- **Multi-Step Refinement & U-Mode TLB Coherence (`isolationTlb_refines_stage3`):**
    for every `Loaded m`, every `cfg : TlbConfig`, every arbitrary `initTlb`, and every step
    `k : Nat`, `afterTlb cfg k m initTlb` agrees with `Isolation.after k m` on every architectural
    field modulo `mmuWalks`, and whenever the machine is not in M-mode (in particular, at every
    U-mode step of Domain A and Domain B), `tlbCoherent3` holds. -/
theorem isolationTlb_refines_stage3 (cfg : TlbConfig) (m : BitVec 64 → BitVec 8) (h : Loaded m)
    (initTlb : List HwTlbEntry) (k : Nat) :
    ArchEqModWalks (afterTlb cfg k m initTlb).base (after k m) ∧
    ((afterTlb cfg k m initTlb).base.privMode ≠ PRIV_M →
      tlbCoherent3 cfg (afterTlb cfg k m initTlb).base (afterTlb cfg k m initTlb).tlb) := by
  obtain ⟨hBootAll, hBootTlb⟩ := isolationTlb_boot_refines cfg m h initTlb
  obtain ⟨hU0, _, _, hBootRun⟩ := bootRuns m h
  rcases Nat.le_total k BOOT_STEPS with hle | hge
  · refine ⟨hBootAll k hle, fun hNotM => ?_⟩
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rw [hBootTlb]; exact tlbCoherent3_nil cfg _
    · exfalso
      have hPm : (afterTlb cfg k m initTlb).base.privMode = PRIV_M :=
        ((congrArg Stage3State.privMode (archEq_with (hBootAll k hle))).symm).trans ((hBootRun k hle).2.1 hlt)
      exact hNotM hPm
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [afterTlb_add cfg BOOT_STEPS n m initTlb, after_add BOOT_STEPS n m]
    have hCoh0 : tlbCoherent3 cfg (afterTlb cfg BOOT_STEPS m initTlb).base
        (afterTlb cfg BOOT_STEPS m initTlb).tlb := by
      rw [hBootTlb]; exact tlbCoherent3_nil cfg _
    exact isolationTlb_after_boot cfg n .A (after BOOT_STEPS m) (afterTlb cfg BOOT_STEPS m initTlb)
      hU0 (hBootAll BOOT_STEPS (Nat.le_refl _)) hCoh0

private theorem bStartsTlb_iff (cfg : TlbConfig) {j : Nat} {m : BitVec 64 → BitVec 8}
    (hm : Loaded m) (initTlb : List HwTlbEntry) :
    BStartsTlb cfg j m initTlb ↔ BStarts j m := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(runningTlb_iff (isolationTlb_refines_stage3 cfg m hm initTlb j).1).mp h1, fun i hi hr =>
      h2 i hi ((runningTlb_iff (isolationTlb_refines_stage3 cfg m hm initTlb i).1).mpr hr)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(runningTlb_iff (isolationTlb_refines_stage3 cfg m hm initTlb j).1).mpr h1, fun i hi hr =>
      h2 i hi ((runningTlb_iff (isolationTlb_refines_stage3 cfg m hm initTlb i).1).mp hr)⟩

/-- **Memory Integrity on `stepStage3Tlb` (`isolationTlb_integrity`):**
    carries `Isolation.integrity` onto the TLB-equipped machine for any `cfg` and any arbitrary
    initial TLB `initTlb`. -/
theorem isolationTlb_integrity (cfg : TlbConfig) (m : BitVec 64 → BitVec 8) (h : Loaded m)
    (initTlb : List HwTlbEntry) (k : Nat) :
    ((afterTlb cfg k m initTlb).base.satp ≠ SATP_DOMB →
      ∀ a, Dom.B.own a = true → (afterTlb cfg k m initTlb).base.mem a = m a) ∧
    (∀ j, j ≤ k → RunningTlb .B (afterTlb cfg j m initTlb) →
      ∀ a, Dom.A.own a = true →
        (afterTlb cfg k m initTlb).base.mem a = (afterTlb cfg j m initTlb).base.mem a) ∧
    (∀ a, Dom.A.code a = true ∨ Dom.B.code a = true ∨ inKernelCode a = true →
      (afterTlb cfg k m initTlb).base.mem a = m a) ∧
    (BOOT_STEPS ≤ k → ∀ a, inDram a = true → Dom.A.own a = false → Dom.B.own a = false →
      inMailbox a = false → (afterTlb cfg k m initTlb).base.mem a = bootMem a) := by
  have hRefK := archEq_with (isolationTlb_refines_stage3 cfg m h initTlb k).1
  have hMemK : (afterTlb cfg k m initTlb).base.mem = (after k m).mem :=
    (congrArg Stage3State.mem hRefK).symm
  have hSatpK : (afterTlb cfg k m initTlb).base.satp = (after k m).satp :=
    (congrArg Stage3State.satp hRefK).symm
  obtain ⟨i1, i2, i3, i4⟩ := integrity m h k
  refine ⟨fun hs a ha => by rw [hMemK]; exact i1 (by rw [← hSatpK]; exact hs) a ha,
    fun j hj hr a ha => ?_,
    fun a ha => by rw [hMemK]; exact i3 a ha,
    fun hk a h1 h2 h3 h4 => by rw [hMemK]; exact i4 hk a h1 h2 h3 h4⟩
  have hRefJ := (isolationTlb_refines_stage3 cfg m h initTlb j).1
  have hMemJ : (afterTlb cfg j m initTlb).base.mem = (after j m).mem :=
    (congrArg Stage3State.mem (archEq_with hRefJ)).symm
  rw [hMemK, hMemJ]
  exact i2 j hj ((runningTlb_iff hRefJ).mp hr) a ha

/-- **Domain A Confidentiality on `stepStage3Tlb` (`isolationTlb_A_learns_nothing`):**
    carries `Isolation.A_learns_nothing` onto `stepStage3Tlb`, even across different TLB
    configurations `cfg1, cfg2` and different arbitrary initial TLBs `initTlb1, initTlb2`. -/
theorem isolationTlb_A_learns_nothing (cfg1 cfg2 : TlbConfig) (m m' : BitVec 64 → BitVec 8)
    (h : Loaded m) (h' : Loaded m') (he : ∀ a, Dom.A.own a = true → m a = m' a)
    (initTlb1 initTlb2 : List HwTlbEntry) (k : Nat)
    (hk : ∀ j, j ≤ k → ¬ RunningTlb .B (afterTlb cfg1 j m initTlb1)) :
    Same Dom.B.own [] [] (afterTlb cfg1 k m initTlb1).base (afterTlb cfg2 k m' initTlb2).base := by
  have hk' : ∀ j, j ≤ k → ¬ Running .B (after j m) := fun j hj hr =>
    hk j hj ((runningTlb_iff (isolationTlb_refines_stage3 cfg1 m h initTlb1 j).1).mpr hr)
  exact same_of_archEq
    (isolationTlb_refines_stage3 cfg1 m h initTlb1 k).1
    (isolationTlb_refines_stage3 cfg2 m' h' initTlb2 k).1
    (A_learns_nothing m m' h h' he k hk')

/-- **Domain B Starts As Loaded on `stepStage3Tlb` (`isolationTlb_B_stays_as_loaded`):**
    carries `Isolation.B_stays_as_loaded` onto `stepStage3Tlb`. -/
theorem isolationTlb_B_stays_as_loaded (cfg : TlbConfig) {m : BitVec 64 → BitVec 8} (hm : Loaded m)
    (initTlb : List HwTlbEntry) {j : Nat} (h : BStartsTlb cfg j m initTlb) :
    (∀ a, Dom.B.own a = true → (afterTlb cfg j m initTlb).base.mem a = m a) ∧
    (afterTlb cfg j m initTlb).base.regs = (fun _ => 0#64) ∧
    (afterTlb cfg j m initTlb).base.pc = DOMB_VA_CODE := by
  have hRef := archEq_with (isolationTlb_refines_stage3 cfg m hm initTlb j).1
  obtain ⟨b1, b2, b3⟩ := B_stays_as_loaded hm ((bStartsTlb_iff cfg hm initTlb).mp h)
  exact ⟨fun a ha => ((congrArg Stage3State.mem hRef).symm ▸ b1 a ha),
         ((congrArg Stage3State.regs hRef).symm).trans b2,
         ((congrArg Stage3State.pc hRef).symm).trans b3⟩

/-- **Domain B Untouched Before Start on `stepStage3Tlb` (`isolationTlb_B_untouched`):**
    carries `Isolation.B_untouched` onto `stepStage3Tlb`. -/
theorem isolationTlb_B_untouched (cfg : TlbConfig) {m : BitVec 64 → BitVec 8} (hm : Loaded m)
    (initTlb : List HwTlbEntry) {k : Nat}
    (hk : ∀ i, i < k → ¬ RunningTlb .B (afterTlb cfg i m initTlb))
    (a : BitVec 64) (ha : Dom.B.own a = true) :
    (afterTlb cfg k m initTlb).base.mem a = m a := by
  have hRef := archEq_with (isolationTlb_refines_stage3 cfg m hm initTlb k).1
  have hk' : ∀ i, i < k → ¬ Running .B (after i m) := fun i hi hr =>
    hk i hi ((runningTlb_iff (isolationTlb_refines_stage3 cfg m hm initTlb i).1).mpr hr)
  rw [(congrArg Stage3State.mem hRef).symm]
  exact B_untouched hm hk' a ha

/-- **Mailbox Invariance While B Runs on `stepStage3Tlb` (`isolationTlb_mailbox_stays`):**
    carries `Isolation.mailbox_stays` onto `stepStage3Tlb`. -/
theorem isolationTlb_mailbox_stays (cfg : TlbConfig) {m : BitVec 64 → BitVec 8} (hm : Loaded m)
    (initTlb : List HwTlbEntry) {j k : Nat} (hjk : j ≤ k)
    (hj : RunningTlb .B (afterTlb cfg j m initTlb))
    (hk : RunningTlb .B (afterTlb cfg k m initTlb))
    (a : BitVec 64) (ha : Dom.B.data a = false) :
    (afterTlb cfg k m initTlb).base.mem a = (afterTlb cfg j m initTlb).base.mem a := by
  have hRefJ := (isolationTlb_refines_stage3 cfg m hm initTlb j).1
  have hRefK := (isolationTlb_refines_stage3 cfg m hm initTlb k).1
  rw [(congrArg Stage3State.mem (archEq_with hRefK)).symm,
      (congrArg Stage3State.mem (archEq_with hRefJ)).symm]
  exact mailbox_stays hm hjk ((runningTlb_iff hRefJ).mp hj) ((runningTlb_iff hRefK).mp hk) a ha

/-- **Domain B Confidentiality on `stepStage3Tlb` (`isolationTlb_B_learns_only_the_message`):**
    carries `Isolation.B_learns_only_the_message` onto `stepStage3Tlb`, even across different TLB
    configurations `cfg1, cfg2` and different arbitrary initial TLBs `initTlb1, initTlb2`. -/
theorem isolationTlb_B_learns_only_the_message (cfg1 cfg2 : TlbConfig)
    (m m' : BitVec 64 → BitVec 8) (h : Loaded m) (h' : Loaded m')
    (he : ∀ a, Dom.B.own a = true → m a = m' a)
    (initTlb1 initTlb2 : List HwTlbEntry) (j j' : Nat)
    (hj : BStartsTlb cfg1 j m initTlb1) (hj' : BStartsTlb cfg2 j' m' initTlb2)
    (hmsg : message (afterTlb cfg1 j m initTlb1).base = message (afterTlb cfg2 j' m' initTlb2).base)
    (k : Nat) :
    Same Dom.A.own (afterTlb cfg1 j m initTlb1).base.uartTx (afterTlb cfg2 j' m' initTlb2).base.uartTx
      (afterTlb cfg1 (j + k) m initTlb1).base (afterTlb cfg2 (j' + k) m' initTlb2).base := by
  have hRefJ1 := archEq_with (isolationTlb_refines_stage3 cfg1 m h initTlb1 j).1
  have hRefJ2 := archEq_with (isolationTlb_refines_stage3 cfg2 m' h' initTlb2 j').1
  have hU1 : (afterTlb cfg1 j m initTlb1).base.uartTx = (after j m).uartTx :=
    (congrArg Stage3State.uartTx hRefJ1).symm
  have hU2 : (afterTlb cfg2 j' m' initTlb2).base.uartTx = (after j' m').uartTx :=
    (congrArg Stage3State.uartTx hRefJ2).symm
  have hMsg' : message (after j m) = message (after j' m') := by
    unfold message
    rw [congrArg Stage3State.mem hRefJ1, congrArg Stage3State.mem hRefJ2]
    exact hmsg
  rw [hU1, hU2]
  exact same_of_archEq
    (isolationTlb_refines_stage3 cfg1 m h initTlb1 (j + k)).1
    (isolationTlb_refines_stage3 cfg2 m' h' initTlb2 (j' + k)).1
    (B_learns_only_the_message m m' h h' he j j'
      ((bStartsTlb_iff cfg1 h initTlb1).mp hj)
      ((bStartsTlb_iff cfg2 h' initTlb2).mp hj') hMsg' k)

/-! ### Section 4: Concrete Non-Vacuity Witness with Live TLB Hits -/

/-- Minimal 3-instruction Domain A IPC-send payload (`a0 := 42; a7 := 3; ecall`) for the Domain B
    confidentiality non-vacuity witness. -/
def isoWitDomASend : List (BitVec 32) :=
  [ encAddi 10#5 0#5 42#12
  , encAddi 17#5 0#5 3#12
  , encEcall ]

/-- Minimal 2-instruction Domain B payload (`addi t0, x0, 1; addi t1, x0, 2`) for the Domain B
    confidentiality non-vacuity witness. -/
def isoWitDomBRun : List (BitVec 32) :=
  [ encAddi 5#5 0#5 1#12
  , encAddi 6#5 0#5 2#12 ]

private theorem bootMem_code_ptes :
    readU64 bootMem 0x8000A010#64 = PTE_DOMA_CODE ∧
    readU64 bootMem 0x8000D020#64 = PTE_DOMB_CODE := by
  have rB : readU64 bootMem 0x8000D020#64 = PTE_DOMB_CODE := by
    unfold bootMem; dsimp only
    rw [readU64_off (by decide) (by decide) (by decide)]
    exact readU64_on _ _ _
  have rA : readU64 bootMem 0x8000A010#64 = PTE_DOMA_CODE := by
    unfold bootMem; dsimp only
    rw [readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide),
        readU64_off (by decide) (by decide) (by decide)]
    exact readU64_on _ _ _
  exact ⟨rA, rB⟩

private theorem umode_code_walk_ok {d : Dom} {st : Stage3State} (h : UserState d st)
    (va : BitVec 64)
    (hva : (d = .A ∧ (va = 0x2000#64 ∨ va = 0x2004#64 ∨ va = 0x2008#64)) ∨
           (d = .B ∧ (va = 0x4000#64 ∨ va = 0x4004#64))) :
    let pte := if d = .A then PTE_DOMA_CODE else PTE_DOMB_CODE
    let pa := 0x80000000#64 + va
    sv39WalkStage3 st va .exec = .ok pte pa 0 ∧
    pmpGate st va pa 4 .exec = .ok pa ∧
    inDramRange pa 4 = true := by
  obtain ⟨r8, r9, rB, rC⟩ := bootMem_pt_roots_exact
  obtain ⟨rA0, rB0⟩ := bootMem_code_ptes
  have hPmpOk : ∀ a : BitVec 64, inStage3Pt a = true → 0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000FFF8 →
      (pmpAllow8Range st PRIV_S a 8 PMP_R && inDramRange a 8) = true := by
    intro a _ ha
    have hpt : ∀ i, i < 8 → inStage3Pt (a + BitVec.ofNat 64 i) = true ∧ inDram (a + BitVec.ofNat 64 i) = true := by
      intro i hi
      have hn : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [inStage3Pt, inDram, DRAM_BASE, DRAM_SIZE, RESET_PC, Bool.and_eq_true, decide_eq_true_eq,
        BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_add]
      omega
    have hpt0 : inStage3Pt a = true ∧ inDram a = true := by
      have := hpt 0 (by decide); rwa [BitVec.add_zero] at this
    have ok : ∀ {b}, inStage3Pt b = true → pmpAllow8 st PRIV_S b PMP_R = true :=
      fun hb => stage3_pt_arena_read_ok st PRIV_S h.pmp _ hb
    simp only [pmpAllow8Range, inDramRange, ok hpt0.1,
      ok (hpt 1 (by decide)).1, ok (hpt 2 (by decide)).1, ok (hpt 3 (by decide)).1,
      ok (hpt 4 (by decide)).1, ok (hpt 5 (by decide)).1, ok (hpt 6 (by decide)).1,
      ok (hpt 7 (by decide)).1, hpt0.2,
      (hpt 1 (by decide)).2, (hpt 2 (by decide)).2, (hpt 3 (by decide)).2,
      (hpt 4 (by decide)).2, (hpt 5 (by decide)).2, (hpt 6 (by decide)).2,
      (hpt 7 (by decide)).2,
      pmpSplitsDword8_of_napotOnly st (stage3Pmp_napotOnly st h.pmp),
      Bool.not_false, Bool.and_self]
  have hPmpSt : ∀ pa : BitVec 64, (pa = 0x80002000#64 ∨ pa = 0x80002004#64 ∨ pa = 0x80002008#64 ∨
      pa = 0x80004000#64 ∨ pa = 0x80004004#64) →
      pmpAllow8Range st PRIV_U pa 4 PMP_X = true := by
    intro pa hpa
    obtain ⟨c0, p0, p1, p2, p3, p4, p5, p6, p7⟩ := h.pmp
    unfold pmpAllow8Range pmpAllow8 pmpSplitsDword8
    rw [c0, p0, p1, p2, p3, p4, p5, p6, p7]
    rcases hpa with rfl | rfl | rfl | rfl | rfl <;> decide
  have hRdA8 : readU64 st.mem 0x80008000#64 = PTE_DOMA_L2 :=
    (kernelOk_pt_readU64 h.toKernelOk (a := 0x80008000#64) (by decide)).trans r8
  have hRdA9 : readU64 st.mem 0x80009000#64 = PTE_DOMA_L1 :=
    (kernelOk_pt_readU64 h.toKernelOk (a := 0x80009000#64) (by decide)).trans r9
  have hRdAA : readU64 st.mem 0x8000A010#64 = PTE_DOMA_CODE :=
    (kernelOk_pt_readU64 h.toKernelOk (a := 0x8000A010#64) (by decide)).trans rA0
  have hRdBB : readU64 st.mem 0x8000B000#64 = PTE_DOMB_L2 :=
    (kernelOk_pt_readU64 h.toKernelOk (a := 0x8000B000#64) (by decide)).trans rB
  have hRdBC : readU64 st.mem 0x8000C000#64 = PTE_DOMB_L1 :=
    (kernelOk_pt_readU64 h.toKernelOk (a := 0x8000C000#64) (by decide)).trans rC
  have hRdBD : readU64 st.mem 0x8000D020#64 = PTE_DOMB_CODE :=
    (kernelOk_pt_readU64 h.toKernelOk (a := 0x8000D020#64) (by decide)).trans rB0
  rcases hva with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · refine ⟨?_, ?_, by decide⟩
    · unfold sv39WalkStage3 sv39WalkCore
      rw [h.satp, h.priv, h.mstatus]
      simp only [show (satpMode Dom.A.satp != SATP_MODE_SV39) = false by decide,
        show isCanonicalSv39 0x2000#64 = true by decide,
        show (satpPpn Dom.A.satp).zeroExtend 64 <<< 12 = 0x80008000#64 by decide,
        show (0x80008000#64 + ((BitVec.extractLsb' 30 9 0x2000#64).zeroExtend 64 <<< 3)) = 0x80008000#64 by decide,
        hPmpOk 0x80008000#64 (by decide) (by decide), hRdA8,
        show (ptePpn PTE_DOMA_L2).zeroExtend 64 <<< 12 = 0x80009000#64 by decide,
        show (0x80009000#64 + ((BitVec.extractLsb' 21 9 0x2000#64).zeroExtend 64 <<< 3)) = 0x80009000#64 by decide,
        hPmpOk 0x80009000#64 (by decide) (by decide), hRdA9,
        show (ptePpn PTE_DOMA_L1).zeroExtend 64 <<< 12 = 0x8000A000#64 by decide,
        show (0x8000A000#64 + ((BitVec.extractLsb' 12 9 0x2000#64).zeroExtend 64 <<< 3)) = 0x8000A010#64 by decide,
        hPmpOk 0x8000A010#64 (by decide) (by decide), hRdAA,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    · unfold pmpGate crossesPageSv39; rw [h.priv, h.satp]
      have hAr := hPmpSt 0x80002000#64 (.inl rfl)
      simp only [accessToPmpMask, show (0x80000000#64 + 0x2000#64 : BitVec 64) = 0x80002000#64 by decide, hAr]; rfl
  · refine ⟨?_, ?_, by decide⟩
    · unfold sv39WalkStage3 sv39WalkCore
      rw [h.satp, h.priv, h.mstatus]
      simp only [show (satpMode Dom.A.satp != SATP_MODE_SV39) = false by decide,
        show isCanonicalSv39 0x2004#64 = true by decide,
        show (satpPpn Dom.A.satp).zeroExtend 64 <<< 12 = 0x80008000#64 by decide,
        show (0x80008000#64 + ((BitVec.extractLsb' 30 9 0x2004#64).zeroExtend 64 <<< 3)) = 0x80008000#64 by decide,
        hPmpOk 0x80008000#64 (by decide) (by decide), hRdA8,
        show (ptePpn PTE_DOMA_L2).zeroExtend 64 <<< 12 = 0x80009000#64 by decide,
        show (0x80009000#64 + ((BitVec.extractLsb' 21 9 0x2004#64).zeroExtend 64 <<< 3)) = 0x80009000#64 by decide,
        hPmpOk 0x80009000#64 (by decide) (by decide), hRdA9,
        show (ptePpn PTE_DOMA_L1).zeroExtend 64 <<< 12 = 0x8000A000#64 by decide,
        show (0x8000A000#64 + ((BitVec.extractLsb' 12 9 0x2004#64).zeroExtend 64 <<< 3)) = 0x8000A010#64 by decide,
        hPmpOk 0x8000A010#64 (by decide) (by decide), hRdAA,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    · unfold pmpGate crossesPageSv39; rw [h.priv, h.satp]
      have hAr := hPmpSt 0x80002004#64 (.inr (.inl rfl))
      simp only [accessToPmpMask, show (0x80000000#64 + 0x2004#64 : BitVec 64) = 0x80002004#64 by decide, hAr]; rfl
  · refine ⟨?_, ?_, by decide⟩
    · unfold sv39WalkStage3 sv39WalkCore
      rw [h.satp, h.priv, h.mstatus]
      simp only [show (satpMode Dom.A.satp != SATP_MODE_SV39) = false by decide,
        show isCanonicalSv39 0x2008#64 = true by decide,
        show (satpPpn Dom.A.satp).zeroExtend 64 <<< 12 = 0x80008000#64 by decide,
        show (0x80008000#64 + ((BitVec.extractLsb' 30 9 0x2008#64).zeroExtend 64 <<< 3)) = 0x80008000#64 by decide,
        hPmpOk 0x80008000#64 (by decide) (by decide), hRdA8,
        show (ptePpn PTE_DOMA_L2).zeroExtend 64 <<< 12 = 0x80009000#64 by decide,
        show (0x80009000#64 + ((BitVec.extractLsb' 21 9 0x2008#64).zeroExtend 64 <<< 3)) = 0x80009000#64 by decide,
        hPmpOk 0x80009000#64 (by decide) (by decide), hRdA9,
        show (ptePpn PTE_DOMA_L1).zeroExtend 64 <<< 12 = 0x8000A000#64 by decide,
        show (0x8000A000#64 + ((BitVec.extractLsb' 12 9 0x2008#64).zeroExtend 64 <<< 3)) = 0x8000A010#64 by decide,
        hPmpOk 0x8000A010#64 (by decide) (by decide), hRdAA,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    · unfold pmpGate crossesPageSv39; rw [h.priv, h.satp]
      have hAr := hPmpSt 0x80002008#64 (.inr (.inr (.inl rfl)))
      simp only [accessToPmpMask, show (0x80000000#64 + 0x2008#64 : BitVec 64) = 0x80002008#64 by decide, hAr]; rfl
  · refine ⟨?_, ?_, by decide⟩
    · unfold sv39WalkStage3 sv39WalkCore
      rw [h.satp, h.priv, h.mstatus]
      simp only [show (satpMode Dom.B.satp != SATP_MODE_SV39) = false by decide,
        show isCanonicalSv39 0x4000#64 = true by decide,
        show (satpPpn Dom.B.satp).zeroExtend 64 <<< 12 = 0x8000B000#64 by decide,
        show (0x8000B000#64 + ((BitVec.extractLsb' 30 9 0x4000#64).zeroExtend 64 <<< 3)) = 0x8000B000#64 by decide,
        hPmpOk 0x8000B000#64 (by decide) (by decide), hRdBB,
        show (ptePpn PTE_DOMB_L2).zeroExtend 64 <<< 12 = 0x8000C000#64 by decide,
        show (0x8000C000#64 + ((BitVec.extractLsb' 21 9 0x4000#64).zeroExtend 64 <<< 3)) = 0x8000C000#64 by decide,
        hPmpOk 0x8000C000#64 (by decide) (by decide), hRdBC,
        show (ptePpn PTE_DOMB_L1).zeroExtend 64 <<< 12 = 0x8000D000#64 by decide,
        show (0x8000D000#64 + ((BitVec.extractLsb' 12 9 0x4000#64).zeroExtend 64 <<< 3)) = 0x8000D020#64 by decide,
        hPmpOk 0x8000D020#64 (by decide) (by decide), hRdBD,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    · unfold pmpGate crossesPageSv39; rw [h.priv, h.satp]
      have hAr := hPmpSt 0x80004000#64 (.inr (.inr (.inr (.inl rfl))))
      simp only [accessToPmpMask, show (0x80000000#64 + 0x4000#64 : BitVec 64) = 0x80004000#64 by decide, hAr]; rfl
  · refine ⟨?_, ?_, by decide⟩
    · unfold sv39WalkStage3 sv39WalkCore
      rw [h.satp, h.priv, h.mstatus]
      simp only [show (satpMode Dom.B.satp != SATP_MODE_SV39) = false by decide,
        show isCanonicalSv39 0x4004#64 = true by decide,
        show (satpPpn Dom.B.satp).zeroExtend 64 <<< 12 = 0x8000B000#64 by decide,
        show (0x8000B000#64 + ((BitVec.extractLsb' 30 9 0x4004#64).zeroExtend 64 <<< 3)) = 0x8000B000#64 by decide,
        hPmpOk 0x8000B000#64 (by decide) (by decide), hRdBB,
        show (ptePpn PTE_DOMB_L2).zeroExtend 64 <<< 12 = 0x8000C000#64 by decide,
        show (0x8000C000#64 + ((BitVec.extractLsb' 21 9 0x4004#64).zeroExtend 64 <<< 3)) = 0x8000C000#64 by decide,
        hPmpOk 0x8000C000#64 (by decide) (by decide), hRdBC,
        show (ptePpn PTE_DOMB_L1).zeroExtend 64 <<< 12 = 0x8000D000#64 by decide,
        show (0x8000D000#64 + ((BitVec.extractLsb' 12 9 0x4004#64).zeroExtend 64 <<< 3)) = 0x8000D020#64 by decide,
        hPmpOk 0x8000D020#64 (by decide) (by decide), hRdBD,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    · unfold pmpGate crossesPageSv39; rw [h.priv, h.satp]
      have hAr := hPmpSt 0x80004004#64 (.inr (.inr (.inr (.inr rfl))))
      simp only [accessToPmpMask, show (0x80000000#64 + 0x4004#64 : BitVec 64) = 0x80004004#64 by decide, hAr]; rfl

private theorem umode_addi_step {d : Dom} {st : Stage3State} (h : UserState d st)
    (va : BitVec 64)
    (hva : (d = .A ∧ (va = 0x2000#64 ∨ va = 0x2004#64)) ∨ (d = .B ∧ (va = 0x4000#64 ∨ va = 0x4004#64)))
    (hpc : st.pc = va) (rd : BitVec 5) (imm : BitVec 12)
    (hw : readU32 st.mem (0x80000000#64 + va) = encAddi rd 0#5 imm)
    (hDec : decodeStage3 (encAddi rd 0#5 imm) = .base (.addi rd 0#5 imm)) :
    (stepStage3 st).pc = va + 4#64 ∧
    (stepStage3 st).regs = (writeReg3 st rd (imm.signExtend 64)).regs ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx ∧
    UserState d (stepStage3 st) := by
  have hStop : st.stopped = false := h.running.1
  have ⟨k, hBw⟩ := bumpWalk_eq { st with mcycle := st.mcycle + 1 }
  have hU1 : UserState d (bumpWalk { st with mcycle := st.mcycle + 1 }) := by
    rw [hBw]; exact h.counters (st.mcycle + 1) k
  have hva' : (d = .A ∧ (va = 0x2000#64 ∨ va = 0x2004#64 ∨ va = 0x2008#64)) ∨
      (d = .B ∧ (va = 0x4000#64 ∨ va = 0x4004#64)) := by
    rcases hva with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp
  obtain ⟨hWalk, hGate, hDram⟩ := umode_code_walk_ok hU1 va hva'
  have hTr : translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) va 4 .exec =
      .ok (0x80000000#64 + va) := by
    unfold translateStage3
    have hBare : ((bumpWalk { st with mcycle := st.mcycle + 1 }).privMode == PRIV_M ||
        satpMode (bumpWalk { st with mcycle := st.mcycle + 1 }).satp == SATP_MODE_BARE) = false := by
      rw [hU1.priv, hU1.satp]; cases d <;> decide
    simp only [hBare, Bool.false_eq_true, ↓reduceIte, hWalk]
    exact hGate
  have hRead : readU32 (bumpWalk { st with mcycle := st.mcycle + 1 }).mem (0x80000000#64 + va) =
      encAddi rd 0#5 imm := by rw [hBw]; exact hw
  have hStep : stepStage3 st = { writeReg3 (bumpWalk { st with mcycle := st.mcycle + 1 }) rd (imm.signExtend 64) with pc := va + 4#64 } := by
    unfold stepStage3
    simp only [hStop, Bool.false_eq_true, ↓reduceIte]
    generalize hstf : bumpWalk { st with mcycle := st.mcycle + 1 } = stf
    rw [hstf] at hTr hRead
    rw [hpc, hTr]; dsimp only
    simp only [hDram, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRead, hDec]
    have hR0 : readReg3 stf 0#5 = 0#64 := by unfold readReg3; rfl
    simp only [hR0, BitVec.zero_add]
  rw [hStep]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold writeReg3; rw [hBw]; split <;> rfl
  · unfold writeReg3; rw [hBw]; split <;> rfl
  · unfold writeReg3; rw [hBw]; split <;> rfl
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · unfold writeReg3; split <;> exact hU1.satp
    · unfold writeReg3; split <;> exact hU1.pmp
    · unfold writeReg3; split <;> exact hU1.mtvec
    · unfold writeReg3; split
      · exact hU1.x0
      · rename_i hne
        have hne' : (0#5 == rd) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; exact hne (by rw [← heq]; rfl)
        dsimp only; simp only [hne', Bool.false_eq_true, ↓reduceIte]; exact hU1.x0
    · unfold writeReg3; split <;> exact hU1.running
    · intro a h1 h2 h3 h4; unfold writeReg3; split <;> exact hU1.mem a h1 h2 h3 h4
    · unfold writeReg3; split <;> exact hU1.priv
    · unfold writeReg3; split <;> exact hU1.mstatus

private theorem umode_ecall_step {st : Stage3State} (h : UserState .A st)
    (hpc : st.pc = 0x2008#64) (hw : readU32 st.mem 0x80002008#64 = encEcall) :
    TrapState .A (stepStage3 st) ∧
    (stepStage3 st).mcause = CAUSE_ECALL_U ∧
    (stepStage3 st).mtval = 0#64 ∧
    (stepStage3 st).mepc = 0x2008#64 ∧
    (stepStage3 st).regs = st.regs ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).uartTx = st.uartTx := by
  have hStop : st.stopped = false := h.running.1
  have ⟨k, hBw⟩ := bumpWalk_eq { st with mcycle := st.mcycle + 1 }
  have hU1 : UserState .A (bumpWalk { st with mcycle := st.mcycle + 1 }) := by
    rw [hBw]; exact h.counters (st.mcycle + 1) k
  obtain ⟨hWalk, hGate, hDram⟩ := umode_code_walk_ok hU1 0x2008#64 (.inl ⟨rfl, .inr (.inr rfl)⟩)
  have hPaEq : (0x80000000#64 + 0x2008#64 : BitVec 64) = 0x80002008#64 := by decide
  rw [hPaEq] at hWalk hGate hDram
  have hTr : translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) 0x2008#64 4 .exec =
      .ok 0x80002008#64 := by
    unfold translateStage3
    have hBare : ((bumpWalk { st with mcycle := st.mcycle + 1 }).privMode == PRIV_M ||
        satpMode (bumpWalk { st with mcycle := st.mcycle + 1 }).satp == SATP_MODE_BARE) = false := by
      rw [hU1.priv, hU1.satp]; decide
    simp only [hBare, Bool.false_eq_true, ↓reduceIte, hWalk]
    exact hGate
  have hRead : readU32 (bumpWalk { st with mcycle := st.mcycle + 1 }).mem 0x80002008#64 = encEcall := by
    rw [hBw]; exact hw
  have hDec : decodeStage3 encEcall = .base .ecall := by decide
  have hStep : stepStage3 st = trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) CAUSE_ECALL_U 0#64 := by
    unfold stepStage3
    simp only [hStop, Bool.false_eq_true, ↓reduceIte]
    generalize hstf : bumpWalk { st with mcycle := st.mcycle + 1 } = stf
    rw [hstf] at hTr hRead hU1
    rw [hpc, hTr]; dsimp only
    simp only [hDram, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRead, hDec, hU1.priv, beq_self_eq_true]
  have hTrap : TrapState .A (stepStage3 st) := by
    rcases (stepUser .A st h).1 with hU | hT
    · exfalso
      have hp := hU.priv
      rw [hStep] at hp
      have hm : (trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) CAUSE_ECALL_U 0#64).privMode = PRIV_M := by
        unfold trap3; split <;> rfl
      rw [hm] at hp
      exact absurd hp (by decide)
    · exact hT
  refine ⟨hTrap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hStep]; unfold trap3; split <;> rfl
  · rw [hStep]; unfold trap3; split <;> rfl
  · rw [hStep, hBw]; unfold trap3; split <;> exact hpc
  · rw [hStep, hBw]; unfold trap3; split <;> rfl
  · rw [hStep, hBw]; unfold trap3; split <;> rfl
  · rw [hStep, hBw]; unfold trap3; split <;> rfl

private theorem translateStage3Tlb_tlbHits_ge (cfg : TlbConfig) (m : Stage3TlbState)
    (va : BitVec 64) (width : Nat) (acc : MemAccess) :
    m.tlbHits ≤ (translateStage3Tlb cfg m va width acc).2.tlbHits := by
  unfold translateStage3Tlb
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · cases m.tlb.find? (hwTlbMatches cfg (satpAsid m.base.satp) va) with
        | some _ => dsimp only; split <;> exact Nat.le_succ _
        | none => dsimp only; cases sv39WalkStage3 m.base va acc <;> exact Nat.le_refl _

private theorem doLoad3Tlb_tlbHits_ge (cfg : TlbConfig) (mFetch : Stage3TlbState) (nextPc : BitVec 64)
    (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool) :
    mFetch.tlbHits ≤ (doLoad3Tlb cfg mFetch nextPc rd va width signed).tlbHits := by
  unfold doLoad3Tlb
  cases hTD : translateDataTlb cfg mFetch va width .read with
  | mk res m2 =>
    have hMo : mFetch.tlbHits ≤ m2.tlbHits := by
      have hT : m2 = (translateDataTlb cfg mFetch va width .read).2 := (congrArg Prod.snd hTD).symm
      rw [hT]; unfold translateDataTlb
      exact translateStage3Tlb_tlbHits_ge cfg { mFetch with base := mFetch.base.dataView } va width .read
    dsimp only
    cases res with
    | pageFault | accessFault | misaligned => exact hMo
    | ok pa =>
      dsimp only
      split
      · cases loadBytePhys3 m2.base pa <;> exact hMo
      · cases inDramRange pa 2 <;> exact hMo
      · cases inDramRange pa 4 <;> exact hMo
      · cases inDramRange pa 8 <;> exact hMo
      · exact hMo

private theorem doStore3Tlb_tlbHits_ge (cfg : TlbConfig) (mFetch : Stage3TlbState) (nextPc : BitVec 64)
    (va val : BitVec 64) (width : Nat) :
    mFetch.tlbHits ≤ (doStore3Tlb cfg mFetch nextPc va val width).tlbHits := by
  unfold doStore3Tlb
  cases hTD : translateDataTlb cfg mFetch va width .write with
  | mk res m2 =>
    have hMo : mFetch.tlbHits ≤ m2.tlbHits := by
      have hT : m2 = (translateDataTlb cfg mFetch va width .write).2 := (congrArg Prod.snd hTD).symm
      rw [hT]; unfold translateDataTlb
      exact translateStage3Tlb_tlbHits_ge cfg { mFetch with base := mFetch.base.dataView } va width .write
    dsimp only
    cases res with
    | pageFault | accessFault | misaligned => exact hMo
    | ok pa =>
      dsimp only
      split
      · cases storeBytePhys3 m2.base pa _ <;> exact hMo
      · cases inDramRange pa 2 <;> exact hMo
      · cases inDramRange pa 4 <;> exact hMo
      · cases inDramRange pa 8 <;> exact hMo
      · exact hMo

private theorem stepStage3Tlb_tlbHits_ge_fetch (cfg : TlbConfig) (mt : Stage3TlbState)
    (hStop : mt.base.stopped = false) :
    let m0 : Stage3TlbState := { mt with base := { mt.base with mcycle := mt.base.mcycle + 1 } }
    (translateStage3Tlb cfg m0 mt.base.pc 4 .exec).2.tlbHits ≤ (stepStage3Tlb cfg mt).tlbHits := by
  intro m0
  unfold stepStage3Tlb
  simp only [hStop, Bool.false_eq_true, ↓reduceIte]
  cases hTr : translateStage3Tlb cfg m0 mt.base.pc 4 .exec with
  | mk fRes mFetch =>
    dsimp only
    cases fRes with
    | pageFault | accessFault | misaligned => exact Nat.le_refl _
    | ok pcPa =>
      dsimp only
      split
      · exact Nat.le_refl _
      · cases decodeStage3 (readU32 mFetch.base.mem pcPa) with
        | sfenceVma _ _ => dsimp only; split <;> exact Nat.le_refl _
        | base b =>
          cases b with
          | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
            exact doLoad3Tlb_tlbHits_ge cfg mFetch _ _ _ _ _
          | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
            exact doStore3Tlb_tlbHits_ge cfg mFetch _ _ _ _
          | _ => exact Nat.le_refl _
        | _ => exact Nat.le_refl _

private theorem umode_two_fetches_hit (cfg : TlbConfig) {d : Dom} {mt : Stage3TlbState}
    (hU : UserState d mt.base) (hCoh : tlbCoherent3 cfg mt.base mt.tlb)
    (va0 : BitVec 64) (hva0 : (d = .A ∧ va0 = 0x2000#64) ∨ (d = .B ∧ va0 = 0x4000#64))
    (hpc : mt.base.pc = va0) (rd : BitVec 5) (imm : BitVec 12)
    (hw0 : readU32 mt.base.mem (0x80000000#64 + va0) = encAddi rd 0#5 imm)
    (hDec0 : decodeStage3 (encAddi rd 0#5 imm) = .base (.addi rd 0#5 imm)) :
    (runStage3Tlb cfg 2 mt).tlbHits > mt.tlbHits := by
  have hStop : mt.base.stopped = false := hU.running.1
  let m0 : Stage3TlbState := { mt with base := { mt.base with mcycle := mt.base.mcycle + 1 } }
  have hU0 : UserState d m0.base := hU.counters (mt.base.mcycle + 1) mt.base.mmuWalks
  have hBare0 : (m0.base.privMode == PRIV_M || satpMode m0.base.satp == SATP_MODE_BARE) = false := by
    rw [hU0.priv, hU0.satp]; cases d <;> decide
  have hSv0 : (satpMode m0.base.satp != SATP_MODE_SV39) = false := by
    rw [hU0.satp]; cases d <;> decide
  have hCan0 : isCanonicalSv39 va0 = true := by rcases hva0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  cases hFind : mt.tlb.find? (hwTlbMatches cfg (satpAsid mt.base.satp) va0) with
  | some e =>
    have hFetchHit : (translateStage3Tlb cfg m0 mt.base.pc 4 .exec).2.tlbHits = mt.tlbHits + 1 := by
      unfold translateStage3Tlb
      simp only [hBare0, hSv0, hpc, hCan0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      dsimp only [m0]
      rw [hFind]; dsimp only; split <;> rfl
    have hStep1Hit := stepStage3Tlb_tlbHits_ge_fetch cfg mt hStop
    dsimp only at hStep1Hit
    rw [hFetchHit] at hStep1Hit
    have hStep2Mono := stepStage3Tlb_tlbHits_mono cfg (stepStage3Tlb cfg mt)
    show mt.tlbHits < (stepStage3Tlb cfg (stepStage3Tlb cfg mt)).tlbHits
    omega
  | none =>
    have hva' : (d = .A ∧ (va0 = 0x2000#64 ∨ va0 = 0x2004#64 ∨ va0 = 0x2008#64)) ∨
        (d = .B ∧ (va0 = 0x4000#64 ∨ va0 = 0x4004#64)) := by
      rcases hva0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    obtain ⟨hWalk0, hGate0, hDram0⟩ := umode_code_walk_ok hU0 va0 hva'
    let entry : HwTlbEntry :=
      { asid := satpAsid mt.base.satp, vpn := vaVpn va0, level := 0,
        pte := if d = .A then PTE_DOMA_CODE else PTE_DOMB_CODE }
    have hTr0 : translateStage3Tlb cfg m0 mt.base.pc 4 .exec =
        (.ok (0x80000000#64 + va0), { m0 with base := { m0.base with mmuWalks := m0.base.mmuWalks + 1 }, tlb := entry :: mt.tlb }) := by
      unfold translateStage3Tlb
      simp only [hBare0, hSv0, hpc, hCan0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      dsimp only [m0]
      rw [hFind]; dsimp only
      rw [hWalk0]; dsimp only; rw [hGate0]
    have hStep1 : stepStage3Tlb cfg mt =
        { base := s3ExecBody mt.base { m0.base with mmuWalks := m0.base.mmuWalks + 1 }
            (encAddi rd 0#5 imm) (.base (.addi rd 0#5 imm)),
          tlb := entry :: mt.tlb, tlbHits := mt.tlbHits } := by
      unfold stepStage3Tlb
      simp only [hStop, Bool.false_eq_true, ↓reduceIte]
      change (let (fRes, mFetch) := translateStage3Tlb cfg m0 mt.base.pc 4 .exec; _) = _
      rw [hTr0]; dsimp only
      simp only [hDram0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hR : readU32 { m0.base with mmuWalks := m0.base.mmuWalks + 1 }.mem (0x80000000#64 + va0) =
          encAddi rd 0#5 imm := hw0
      rw [hR, hDec0]
    let mt1 := stepStage3Tlb cfg mt
    have hRef1Eq := stepStage3Tlb_refines_stepStage3_of_coherent cfg mt hCoh
    have hRef1 := archEq_with hRef1Eq
    have hAddi := umode_addi_step hU va0 (by rcases hva0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) hpc rd imm hw0 hDec0
    have hPc1 : mt1.base.pc = va0 + 4#64 := ((congrArg Stage3State.pc hRef1).symm).trans hAddi.1
    have hU1 : UserState d mt1.base := userState_of_archEq hRef1Eq hAddi.2.2.2.2
    have hStop1 : mt1.base.stopped = false := hU1.running.1
    have hTlb1 : mt1.tlb = entry :: mt.tlb := congrArg Stage3TlbState.tlb hStep1
    have hHits1 : mt1.tlbHits = mt.tlbHits := by
      show (stepStage3Tlb cfg mt).tlbHits = mt.tlbHits
      rw [hStep1]
    have hMatch : hwTlbMatches cfg (satpAsid mt1.base.satp) (va0 + 4#64) entry = true := by
      unfold hwTlbMatches vpnMatchesLevel
      dsimp only [entry]
      rw [hU1.satp, show satpAsid mt.base.satp = satpAsid d.satp from congrArg satpAsid hU.satp]
      simp only [beq_self_eq_true, Bool.or_true, Bool.true_and]
      rcases hva0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    let m1 : Stage3TlbState := { mt1 with base := { mt1.base with mcycle := mt1.base.mcycle + 1 } }
    have hBare1 : (m1.base.privMode == PRIV_M || satpMode m1.base.satp == SATP_MODE_BARE) = false := by
      rw [hU1.priv, hU1.satp]; cases d <;> decide
    have hSv1 : (satpMode m1.base.satp != SATP_MODE_SV39) = false := by
      rw [hU1.satp]; cases d <;> decide
    have hCan1 : isCanonicalSv39 (va0 + 4#64) = true := by rcases hva0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    have hFetchHit2 : (translateStage3Tlb cfg m1 mt1.base.pc 4 .exec).2.tlbHits = mt.tlbHits + 1 := by
      unfold translateStage3Tlb
      simp only [hBare1, hSv1, hPc1, hCan1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      dsimp only [m1]
      rw [hTlb1]
      simp only [List.find?, hMatch]
      split <;> rw [hHits1]
    have hStep2Ge := stepStage3Tlb_tlbHits_ge_fetch cfg mt1 hStop1
    dsimp only at hStep2Ge
    rw [hFetchHit2] at hStep2Ge
    show mt.tlbHits < (stepStage3Tlb cfg mt1).tlbHits
    omega

private theorem loaded_initStage3Mem (codeA codeB : List (BitVec 32))
    (hA : codeA.length ≤ 1024) (hB : codeB.length ≤ 1024) :
    Loaded (initStage3Mem bootStage3SuperoptRom codeA codeB) := by
  intro a hd hNotA hNotB
  have hMiss : ∀ (base : BitVec 64) (l : List (BitVec 32)),
      l.length ≤ 1024 → (a.toNat < base.toNat ∨ base.toNat + 4096 ≤ a.toNat) →
      loadWordListByte base l a = none := by
    intro base l hl hOut
    unfold loadWordListByte
    split
    · rfl
    · rename_i hge
      have hge' : base.toNat ≤ a.toNat := by
        simpa [BitVec.ult, BitVec.lt_def] using hge
      have hd' : (a - base).toNat = a.toNat - base.toNat := BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
      dsimp only
      rw [hd', List.getElem?_eq_none (by omega)]
  have hOutA : a.toNat < DOMA_CODE_BASE.toNat ∨ DOMA_CODE_BASE.toNat + 4096 ≤ a.toNat := by
    simp only [Dom.own, Dom.code, Dom.data, inDomACode, inDomAData,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at hNotA
    have : DOMA_CODE_BASE.toNat = 0x80002000 := by decide
    omega
  have hOutB : a.toNat < DOMB_CODE_BASE.toNat ∨ DOMB_CODE_BASE.toNat + 4096 ≤ a.toNat := by
    simp only [Dom.own, Dom.code, Dom.data, inDomBCode, inDomBData,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at hNotB
    have : DOMB_CODE_BASE.toNat = 0x80004000 := by decide
    omega
  unfold resetMem initStage3Mem
  rw [hMiss DOMA_CODE_BASE codeA hA hOutA, hMiss DOMB_CODE_BASE codeB hB hOutB,
      hMiss DOMA_CODE_BASE [] (by decide) hOutA, hMiss DOMB_CODE_BASE [] (by decide) hOutB]

private theorem loaded_writeByte_own {m : BitVec 64 → BitVec 8} (hm : Loaded m) (p : BitVec 64)
    (hp : Dom.A.own p = true ∨ Dom.B.own p = true) (v : BitVec 8) :
    Loaded (writeByte m p v) := by
  intro a hd hNotA hNotB
  have hne : (a == p) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl
    rcases hp with hA | hB
    · rw [hNotA] at hA; cases hA
    · rw [hNotB] at hB; cases hB
  unfold writeByte
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact hm a hd hNotA hNotB

private theorem wit_send_reaches_B {m : BitVec 64 → BitVec 8} (hm : Loaded m)
    (hW0 : readU32 m 0x80002000#64 = encAddi 10#5 0#5 42#12)
    (hW1 : readU32 m 0x80002004#64 = encAddi 17#5 0#5 3#12)
    (hW2 : readU32 m 0x80002008#64 = encEcall) :
    ∃ n, n ≤ 200 ∧ Handles .A (after (BOOT_STEPS + 3) m) n ∧
      TrapState .A (after (BOOT_STEPS + 3) m) ∧
      (after (BOOT_STEPS + 3) m).mcause = CAUSE_ECALL_U ∧
      (after (BOOT_STEPS + 3) m).mtval = 0#64 ∧
      (after (BOOT_STEPS + 3) m).mepc = 0x2008#64 ∧
      (after (BOOT_STEPS + 3) m).regs =
        (writeReg3 (writeReg3 (after BOOT_STEPS m) 10#5 ((42#12).signExtend 64)) 17#5 ((3#12).signExtend 64)).regs ∧
      (after (BOOT_STEPS + 3) m).mem = (after BOOT_STEPS m).mem ∧
      (after (BOOT_STEPS + 3) m).uartTx = (after BOOT_STEPS m).uartTx ∧
      (∀ i, i ≤ BOOT_STEPS + 3 → ¬ Running .B (after i m)) ∧
      UserState .B (after (BOOT_STEPS + 3 + n) m) ∧
      BStarts (BOOT_STEPS + 3 + n) m ∧
      message (after (BOOT_STEPS + 3 + n) m) = 42#64 := by
  obtain ⟨hU0, hPc0, hRegs0, hBoot⟩ := bootRuns m hm
  have hCodeEq : ∀ k a, Dom.A.code a = true → (after k m).mem a = m a := fun k a ha =>
    (integrity m hm k).2.2.1 a (.inl ha)
  have hReadA : ∀ k pa, (pa = 0x80002000#64 ∨ pa = 0x80002004#64 ∨ pa = 0x80002008#64) →
      readU32 (after k m).mem pa = readU32 m pa := by
    intro k pa hpa
    unfold readU32
    rcases hpa with rfl | rfl | rfl <;>
    · rw [hCodeEq k _ (by decide), hCodeEq k _ (by decide), hCodeEq k _ (by decide), hCodeEq k _ (by decide)]
  have hA1 : after (BOOT_STEPS + 1) m = stepStage3 (after BOOT_STEPS m) := after_add BOOT_STEPS 1 m
  have hA2 : after (BOOT_STEPS + 2) m = stepStage3 (after (BOOT_STEPS + 1) m) := after_add (BOOT_STEPS + 1) 1 m
  have hA3 : after (BOOT_STEPS + 3) m = stepStage3 (after (BOOT_STEPS + 2) m) := after_add (BOOT_STEPS + 2) 1 m
  -- Step BOOT_STEPS -> BOOT_STEPS + 1: addi a0, x0, 42
  have hS1 := umode_addi_step hU0 0x2000#64 (.inl ⟨rfl, .inl rfl⟩) hPc0 10#5 42#12
    ((hReadA BOOT_STEPS 0x80002000#64 (.inl rfl)).trans hW0) (by decide)
  rw [← hA1] at hS1
  -- Step BOOT_STEPS + 1 -> BOOT_STEPS + 2: addi a7, x0, 3
  have hS2 := umode_addi_step hS1.2.2.2.2 0x2004#64 (.inl ⟨rfl, .inr rfl⟩) hS1.1 17#5 3#12
    ((hReadA (BOOT_STEPS + 1) 0x80002004#64 (.inr (.inl rfl))).trans hW1) (by decide)
  rw [← hA2] at hS2
  -- Step BOOT_STEPS + 2 -> BOOT_STEPS + 3: ecall
  have hS3 := umode_ecall_step hS2.2.2.2.2 hS2.1
    ((hReadA (BOOT_STEPS + 2) 0x80002008#64 (.inr (.inr rfl))).trans hW2)
  rw [← hA3] at hS3
  have hRegs3 : (after (BOOT_STEPS + 3) m).regs =
      (writeReg3 (writeReg3 (after BOOT_STEPS m) 10#5 ((42#12).signExtend 64)) 17#5 ((3#12).signExtend 64)).regs := by
    rw [hS3.2.2.2.2.1, hS2.2.1]
    unfold writeReg3; simp only [show (17#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
    funext r; split
    · rfl
    · exact congrFun hS1.2.1 r
  have hMem3 : (after (BOOT_STEPS + 3) m).mem = (after BOOT_STEPS m).mem :=
    hS3.2.2.2.2.2.1.trans (hS2.2.2.1.trans hS1.2.2.1)
  have hUart3 : (after (BOOT_STEPS + 3) m).uartTx = (after BOOT_STEPS m).uartTx :=
    hS3.2.2.2.2.2.2.trans (hS2.2.2.2.1.trans hS1.2.2.2.1)
  have hA0_3 : (after (BOOT_STEPS + 3) m).regs 10#5 = 42#64 := by
    rw [hRegs3]; unfold writeReg3; simp
  have hA7_3 : (after (BOOT_STEPS + 3) m).regs 17#5 = SYS_IPC_SEND_MAC := by
    rw [hRegs3]; unfold writeReg3; simp; decide
  have hNoB3 : ∀ i, i ≤ BOOT_STEPS + 3 → ¬ Running .B (after i m) := by
    intro i hi hR
    by_cases hle : i ≤ BOOT_STEPS
    · exact (hBoot i hle).1 hR.2
    · have : i = BOOT_STEPS + 1 ∨ i = BOOT_STEPS + 2 ∨ i = BOOT_STEPS + 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact absurd (hS1.2.2.2.2.satp.symm.trans hR.2) (by decide)
      · exact absurd (hS2.2.2.2.2.satp.symm.trans hR.2) (by decide)
      · exact absurd (hS3.1.priv.symm.trans hR.1) (by decide)
  have hSendEx : ∃ n, n ≤ 200 ∧ Handles .A (after (BOOT_STEPS + 3) m) n ∧
      UserState .B (runStage3 n (after (BOOT_STEPS + 3) m)) := by
    have hGen : ∀ (st : Stage3State), TrapState .A st → st.mcause = CAUSE_ECALL_U →
        st.regs 17#5 = SYS_IPC_SEND_MAC →
        ∃ n, n ≤ 200 ∧ Handles .A st n ∧ UserState .B (runStage3 n st) := by
      intro st hT hC h7
      obtain ⟨n, hn, hh, _, _, _, hSB⟩ := handlerTlb_of_all isoCfgAsid16 hT
        (mkStage3TlbState st []) (archEq_refl st) (tlbCoherent3_nil isoCfgAsid16 st)
        [] true (s3%S3AV.const 3#64) h7 (fun _ hp => nomatch hp)
        (fun _ => ⟨rfl, hC, h7⟩) (by rw [hC, hT.satp]; exact all_send_tlb)
      exact ⟨n, hn, hh, hSB rfl⟩
    exact hGen (after (BOOT_STEPS + 3) m) hS3.1 hS3.2.1 hA7_3
  obtain ⟨n, hnLe, hh, hUB0⟩ := hSendEx
  have hUB : UserState .B (after (BOOT_STEPS + 3 + n) m) := by
    rw [after_add (BOOT_STEPS + 3) n m]; exact hUB0
  have hBS : BStarts (BOOT_STEPS + 3 + n) m := by
    refine ⟨⟨hUB.priv, hUB.satp⟩, fun i hi hR => ?_⟩
    rcases Nat.le_total i (BOOT_STEPS + 3) with hle | hge
    · exact hNoB3 i hle hR
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hge
      have hPm := hh.mode e (by omega)
      rw [← after_add] at hPm
      exact absurd (hPm.symm.trans hR.1) (by decide)
  have hMsg : message (after (BOOT_STEPS + 3 + n) m) = 42#64 := by
    rw [after_add (BOOT_STEPS + 3) n m]
    have hSend := sendResult (after (BOOT_STEPS + 3) m) n hS3.1 hh (by rw [← after_add]; exact hUB)
    unfold message
    rw [hSend.2.2.2.2.2, readU64_off (by decide) (by decide) (by decide), readU64_on, hA0_3]
  exact ⟨n, hnLe, hh, hS3.1, hS3.2.1, hS3.2.2.1, hS3.2.2.2.1, hRegs3, hMem3, hUart3, hNoB3, hUB, hBS, hMsg⟩

private theorem initStage3Mem_ge_domA (codeA codeB : List (BitVec 32)) {a : BitVec 64}
    (ha : 0x80002000 ≤ a.toNat) :
    initStage3Mem bootStage3SuperoptRom codeA codeB a =
      match loadWordListByte DOMA_CODE_BASE codeA a with
      | some b => b
      | none =>
        match loadWordListByte DOMB_CODE_BASE codeB a with
        | some b => b
        | none => 0#8 := by
  have hRomNone : loadWordListByte MROM_BASE bootStage3SuperoptRom a = none := by
    unfold loadWordListByte
    split
    · rfl
    · have hd : (a - MROM_BASE).toNat = a.toNat - MROM_BASE.toNat :=
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def, show MROM_BASE.toNat = 0x80000000 by decide]; omega)
      dsimp only
      rw [hd, List.getElem?_eq_none (by
        rw [show bootStage3SuperoptRom.length = 214 from rfl, show MROM_BASE.toNat = 0x80000000 by decide]; omega)]
  unfold initStage3Mem
  rw [hRomNone]; rfl

private theorem readU32_wit_m1 :
    let m1 := initStage3Mem bootStage3SuperoptRom isoWitDomASend isoWitDomBRun
    readU32 m1 0x80002000#64 = encAddi 10#5 0#5 42#12 ∧
    readU32 m1 0x80002004#64 = encAddi 17#5 0#5 3#12 ∧
    readU32 m1 0x80002008#64 = encEcall ∧
    readU32 m1 0x80004000#64 = encAddi 5#5 0#5 1#12 ∧
    m1 0x80005000#64 = 0#8 ∧
    m1 0x80003000#64 = 0#8 := by
  intro m1
  have hByte : ∀ a : BitVec 64, 0x80002000 ≤ a.toNat →
      m1 a = match loadWordListByte DOMA_CODE_BASE isoWitDomASend a with
        | some b => b
        | none => match loadWordListByte DOMB_CODE_BASE isoWitDomBRun a with
          | some b => b | none => 0#8 := fun a ha => initStage3Mem_ge_domA _ _ ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold readU32
    rw [hByte _ (by decide), hByte _ (by decide), hByte _ (by decide), hByte _ (by decide)]; decide
  · unfold readU32
    rw [hByte _ (by decide), hByte _ (by decide), hByte _ (by decide), hByte _ (by decide)]; decide
  · unfold readU32
    rw [hByte _ (by decide), hByte _ (by decide), hByte _ (by decide), hByte _ (by decide)]; decide
  · unfold readU32
    rw [hByte _ (by decide), hByte _ (by decide), hByte _ (by decide), hByte _ (by decide)]; decide
  · rw [hByte _ (by decide)]; decide
  · rw [hByte _ (by decide)]; decide

/-- **Concrete Non-Vacuity Witness on `stepStage3Tlb` (`isolationTlb_nonvacuity_witness`):**
    1. Instantiates `isolationTlb_A_learns_nothing` on two concrete `Loaded` memories differing in
       Domain B's private page `0x8000_5000`, under distinct TLB configs (`isoCfgAsid16` vs
       `isoCfgUntagged`) and distinct initial TLBs (`[]` vs `isoWarmResetStaleTlb`), with live TLB
       hits (`tlbHits > 0`) on both runs.
    2. Instantiates `isolationTlb_B_learns_only_the_message` on two concrete `Loaded` memories
       differing in Domain A's private page `0x8000_3000` after Domain A sends `42#64` via
       `SYS_IPC_SEND_MAC`, under distinct TLB configs and initial TLBs, with `tlbHits > 0` after
       Domain B executes two instructions. -/
theorem isolationTlb_nonvacuity_witness :
    (let m1 := initStage3Mem bootStage3SuperoptRom isoWitDomASend isoWitDomBRun
     let m2 := writeByte m1 0x80005000#64 0x77#8
     Loaded m1 ∧ Loaded m2 ∧ m1 0x80005000#64 ≠ m2 0x80005000#64 ∧
     Same Dom.B.own [] []
       (afterTlb isoCfgAsid16 (BOOT_STEPS + 2) m1 []).base
       (afterTlb isoCfgUntagged (BOOT_STEPS + 2) m2 isoWarmResetStaleTlb).base ∧
     (afterTlb isoCfgAsid16 (BOOT_STEPS + 2) m1 []).tlbHits > 0 ∧
     (afterTlb isoCfgUntagged (BOOT_STEPS + 2) m2 isoWarmResetStaleTlb).tlbHits > 0) ∧
    (let m1 := initStage3Mem bootStage3SuperoptRom isoWitDomASend isoWitDomBRun
     let m2 := writeByte m1 0x80003000#64 0x99#8
     Loaded m1 ∧ Loaded m2 ∧ m1 0x80003000#64 ≠ m2 0x80003000#64 ∧
     ∃ j, BStartsTlb isoCfgAsid16 j m1 [] ∧ BStartsTlb isoCfgUntagged j m2 isoWarmResetStaleTlb ∧
       message (afterTlb isoCfgAsid16 j m1 []).base = 42#64 ∧
       message (afterTlb isoCfgUntagged j m2 isoWarmResetStaleTlb).base = 42#64 ∧
       Same Dom.A.own
         (afterTlb isoCfgAsid16 j m1 []).base.uartTx
         (afterTlb isoCfgUntagged j m2 isoWarmResetStaleTlb).base.uartTx
         (afterTlb isoCfgAsid16 (j + 2) m1 []).base
         (afterTlb isoCfgUntagged (j + 2) m2 isoWarmResetStaleTlb).base ∧
       (afterTlb isoCfgAsid16 (j + 2) m1 []).tlbHits > (afterTlb isoCfgAsid16 j m1 []).tlbHits ∧
       (afterTlb isoCfgUntagged (j + 2) m2 isoWarmResetStaleTlb).tlbHits >
         (afterTlb isoCfgUntagged j m2 isoWarmResetStaleTlb).tlbHits) := by
  let m1 := initStage3Mem bootStage3SuperoptRom isoWitDomASend isoWitDomBRun
  have hLm1 : Loaded m1 := loaded_initStage3Mem isoWitDomASend isoWitDomBRun (by decide) (by decide)
  obtain ⟨hW1_A0, hW1_A1, hW1_A2, hW1_B0, hM1_5000, hM1_3000⟩ := readU32_wit_m1
  obtain ⟨n1, _, hh1, hT1, hc1, htv1, hmepc1, hR1, hM1, hU1, hNoB1, hUB1, hBS1, hMsg1⟩ :=
    wit_send_reaches_B hLm1 hW1_A0 hW1_A1 hW1_A2
  have hWriteByteMiss : ∀ (p q : BitVec 64) (v : BitVec 8),
      (q == p) = false → (q + 1#64 == p) = false → (q + 2#64 == p) = false → (q + 3#64 == p) = false →
      readU32 (writeByte m1 p v) q = readU32 m1 q := by
    intro p q v h0 h1 h2 h3
    unfold readU32 writeByte
    simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  constructor
  · -- Part 1: A_learns_nothing witness with live TLB hits
    let m2 := writeByte m1 0x80005000#64 0x77#8
    have hLm2 : Loaded m2 := loaded_writeByte_own hLm1 0x80005000#64 (.inr (by decide)) 0x77#8
    have hDiff : m1 0x80005000#64 ≠ m2 0x80005000#64 := by
      have h2 : m2 0x80005000#64 = 0x77#8 := by unfold m2 writeByte; rfl
      rw [show m1 0x80005000#64 = 0#8 from hM1_5000, h2]; decide
    have hAgreeA : ∀ a, Dom.A.own a = true → m1 a = m2 a := by
      intro a ha
      have hne : (a == 0x80005000#64) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; exact absurd ha (by decide)
      show m1 a = writeByte m1 0x80005000#64 0x77#8 a
      unfold writeByte; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hNoBTlb : ∀ j, j ≤ BOOT_STEPS + 2 → ¬ RunningTlb .B (afterTlb isoCfgAsid16 j m1 []) :=
      fun j hj hr => hNoB1 j (by omega)
        ((runningTlb_iff (isolationTlb_refines_stage3 isoCfgAsid16 m1 hLm1 [] j).1).mp hr)
    have hSame := isolationTlb_A_learns_nothing isoCfgAsid16 isoCfgUntagged m1 m2 hLm1 hLm2
      hAgreeA [] isoWarmResetStaleTlb (BOOT_STEPS + 2) hNoBTlb
    have hHit1 : (afterTlb isoCfgAsid16 (BOOT_STEPS + 2) m1 []).tlbHits > 0 := by
      rw [afterTlb_add isoCfgAsid16 BOOT_STEPS 2 m1 []]
      have hRef := (isolationTlb_refines_stage3 isoCfgAsid16 m1 hLm1 [] BOOT_STEPS)
      have hBoot := bootRuns m1 hLm1
      have hU : UserState .A (afterTlb isoCfgAsid16 BOOT_STEPS m1 []).base :=
        userState_of_archEq hRef.1 hBoot.1
      have hPc : (afterTlb isoCfgAsid16 BOOT_STEPS m1 []).base.pc = 0x2000#64 :=
        (archEq_pc hRef.1).trans hBoot.2.1
      have hCoh : tlbCoherent3 isoCfgAsid16 (afterTlb isoCfgAsid16 BOOT_STEPS m1 []).base
          (afterTlb isoCfgAsid16 BOOT_STEPS m1 []).tlb :=
        hRef.2 (by rw [hU.priv]; decide)
      have hRd : readU32 (afterTlb isoCfgAsid16 BOOT_STEPS m1 []).base.mem 0x80002000#64 = encAddi 10#5 0#5 42#12 := by
        have hEqM := (isolationTlb_integrity isoCfgAsid16 m1 hLm1 [] BOOT_STEPS).2.2.1
        unfold readU32
        rw [hEqM _ (.inl (by decide)), hEqM _ (.inl (by decide)), hEqM _ (.inl (by decide)), hEqM _ (.inl (by decide))]
        exact hW1_A0
      have hGt := umode_two_fetches_hit isoCfgAsid16 hU hCoh 0x2000#64 (.inl ⟨rfl, rfl⟩) hPc 10#5 42#12 hRd (by decide)
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) hGt
    have hHit2 : (afterTlb isoCfgUntagged (BOOT_STEPS + 2) m2 isoWarmResetStaleTlb).tlbHits > 0 := by
      rw [afterTlb_add isoCfgUntagged BOOT_STEPS 2 m2 isoWarmResetStaleTlb]
      have hRef := (isolationTlb_refines_stage3 isoCfgUntagged m2 hLm2 isoWarmResetStaleTlb BOOT_STEPS)
      have hBoot := bootRuns m2 hLm2
      have hU : UserState .A (afterTlb isoCfgUntagged BOOT_STEPS m2 isoWarmResetStaleTlb).base :=
        userState_of_archEq hRef.1 hBoot.1
      have hPc : (afterTlb isoCfgUntagged BOOT_STEPS m2 isoWarmResetStaleTlb).base.pc = 0x2000#64 :=
        (archEq_pc hRef.1).trans hBoot.2.1
      have hCoh : tlbCoherent3 isoCfgUntagged (afterTlb isoCfgUntagged BOOT_STEPS m2 isoWarmResetStaleTlb).base
          (afterTlb isoCfgUntagged BOOT_STEPS m2 isoWarmResetStaleTlb).tlb :=
        hRef.2 (by rw [hU.priv]; decide)
      have hRd : readU32 (afterTlb isoCfgUntagged BOOT_STEPS m2 isoWarmResetStaleTlb).base.mem 0x80002000#64 = encAddi 10#5 0#5 42#12 := by
        have hEqM := (isolationTlb_integrity isoCfgUntagged m2 hLm2 isoWarmResetStaleTlb BOOT_STEPS).2.2.1
        unfold readU32
        rw [hEqM _ (.inl (by decide)), hEqM _ (.inl (by decide)), hEqM _ (.inl (by decide)), hEqM _ (.inl (by decide))]
        exact (hWriteByteMiss 0x80005000#64 0x80002000#64 0x77#8 (by decide) (by decide) (by decide) (by decide)).trans hW1_A0
      have hGt := umode_two_fetches_hit isoCfgUntagged hU hCoh 0x2000#64 (.inl ⟨rfl, rfl⟩) hPc 10#5 42#12 hRd (by decide)
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) hGt
    exact ⟨hLm1, hLm2, hDiff, hSame, hHit1, hHit2⟩
  · -- Part 2: B_learns_only_the_message witness with live TLB hits
    let m2 := writeByte m1 0x80003000#64 0x99#8
    have hLm2 : Loaded m2 := loaded_writeByte_own hLm1 0x80003000#64 (.inl (by decide)) 0x99#8
    have hDiff : m1 0x80003000#64 ≠ m2 0x80003000#64 := by
      have h2 : m2 0x80003000#64 = 0x99#8 := by unfold m2 writeByte; rfl
      rw [show m1 0x80003000#64 = 0#8 from hM1_3000, h2]; decide
    have hAgreeB : ∀ a, Dom.B.own a = true → m1 a = m2 a := by
      intro a ha
      have hne : (a == 0x80003000#64) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; exact absurd ha (by decide)
      show m1 a = writeByte m1 0x80003000#64 0x99#8 a
      unfold writeByte; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hW2_A0 : readU32 m2 0x80002000#64 = encAddi 10#5 0#5 42#12 :=
      (hWriteByteMiss 0x80003000#64 0x80002000#64 0x99#8 (by decide) (by decide) (by decide) (by decide)).trans hW1_A0
    have hW2_A1 : readU32 m2 0x80002004#64 = encAddi 17#5 0#5 3#12 :=
      (hWriteByteMiss 0x80003000#64 0x80002004#64 0x99#8 (by decide) (by decide) (by decide) (by decide)).trans hW1_A1
    have hW2_A2 : readU32 m2 0x80002008#64 = encEcall :=
      (hWriteByteMiss 0x80003000#64 0x80002008#64 0x99#8 (by decide) (by decide) (by decide) (by decide)).trans hW1_A2
    have hW2_B0 : readU32 m2 0x80004000#64 = encAddi 5#5 0#5 1#12 :=
      (hWriteByteMiss 0x80003000#64 0x80004000#64 0x99#8 (by decide) (by decide) (by decide) (by decide)).trans hW1_B0
    obtain ⟨n2, _, hh2, hT2, hc2, htv2, hmepc2, hR2, hM2, hU2, hNoB2, hUB2, hBS2, hMsg2⟩ :=
      wit_send_reaches_B hLm2 hW2_A0 hW2_A1 hW2_A2
    have hnEq : n1 = n2 := by
      have hSameBoot := bootSame m1 m2 Dom.A.own hLm1 hLm2 (fun _ x => .inl x) (fun a _ h2 => by
        have hne : (a == 0x80003000#64) = false := by
          rw [beq_eq_false_iff_ne]; rintro rfl; exact absurd (by decide : Dom.A.own 0x80003000#64 = true) (by rw [h2]; decide)
        show m1 a = writeByte m1 0x80003000#64 0x99#8 a
        unfold writeByte; simp only [hne, Bool.false_eq_true, ↓reduceIte]) BOOT_STEPS (Nat.le_refl _)
      obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := hT1.pmp
      obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8⟩ := hT2.pmp
      have hSame3 : Same Dom.A.own [] [] (after (BOOT_STEPS + 3) m1) (after (BOOT_STEPS + 3) m2) := {
        pc := hT1.pc.trans hT2.pc.symm
        regs := by
          rw [hR1, hR2]
          have hB1 := (bootRuns m1 hLm1).2.2.1
          have hB2 := (bootRuns m2 hLm2).2.2.1
          unfold writeReg3
          simp only [show (10#5 == 0#5) = false by decide, show (17#5 == 0#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, hB1, hB2]
        mepc := hmepc1.trans hmepc2.symm
        mcause := hc1.trans hc2.symm
        mtval := htv1.trans htv2.symm
        pmpcfg0 := p0.trans q0.symm, pmpaddr0 := p1.trans q1.symm, pmpaddr1 := p2.trans q2.symm
        pmpaddr2 := p3.trans q3.symm, pmpaddr3 := p4.trans q4.symm, pmpaddr4 := p5.trans q5.symm
        pmpaddr5 := p6.trans q6.symm, pmpaddr6 := p7.trans q7.symm, pmpaddr7 := p8.trans q8.symm
        mstatus := hT1.mstatus.trans hT2.mstatus.symm
        mtvec := hT1.mtvec.trans hT2.mtvec.symm
        satp := hT1.satp.trans hT2.satp.symm
        priv := hT1.priv.trans hT2.priv.symm
        halted := hT1.running.1.trans hT2.running.1.symm
        trapped := hT1.running.2.trans hT2.running.2.symm
        uart := by rw [hU1, hU2]; exact hSameBoot.uart
        mem := fun a ha hNotA => by rw [hM1, hM2]; exact hSameBoot.mem a ha hNotA }
      have hHS := handlerSame .A Dom.A.own [] [] (after (BOOT_STEPS + 3) m1) (after (BOOT_STEPS + 3) m2)
        n1 (fun _ x => .inl x) hT1 hT2 hSame3 hh1
      rcases Nat.lt_trichotomy n1 n2 with hlt | heq | hgt
      · exfalso
        have hP1 : (runStage3 n1 (after (BOOT_STEPS + 3) m1)).privMode = PRIV_U := by
          rw [← after_add]; exact hUB1.priv
        have hP2 : (runStage3 n1 (after (BOOT_STEPS + 3) m2)).privMode = PRIV_M := hh2.mode n1 hlt
        have hEqP := (hHS n1 (Nat.le_refl n1)).priv
        rw [hP1, hP2] at hEqP; revert hEqP; decide
      · exact heq
      · exfalso
        have hP1 : (runStage3 n2 (after (BOOT_STEPS + 3) m1)).privMode = PRIV_M := hh1.mode n2 hgt
        have hP2 : (runStage3 n2 (after (BOOT_STEPS + 3) m2)).privMode = PRIV_U := by
          rw [← after_add]; exact hUB2.priv
        have hEqP := (hHS n2 (Nat.le_of_lt hgt)).priv
        rw [hP1, hP2] at hEqP; revert hEqP; decide
    subst hnEq
    let j := BOOT_STEPS + 3 + n1
    have hBS1Tlb : BStartsTlb isoCfgAsid16 j m1 [] := (bStartsTlb_iff isoCfgAsid16 hLm1 []).mpr hBS1
    have hBS2Tlb : BStartsTlb isoCfgUntagged j m2 isoWarmResetStaleTlb :=
      (bStartsTlb_iff isoCfgUntagged hLm2 isoWarmResetStaleTlb).mpr hBS2
    have hMsg1Tlb : message (afterTlb isoCfgAsid16 j m1 []).base = 42#64 := by
      unfold message
      rw [(congrArg Stage3State.mem (archEq_with (isolationTlb_refines_stage3 isoCfgAsid16 m1 hLm1 [] j).1)).symm]
      exact hMsg1
    have hMsg2Tlb : message (afterTlb isoCfgUntagged j m2 isoWarmResetStaleTlb).base = 42#64 := by
      unfold message
      rw [(congrArg Stage3State.mem (archEq_with (isolationTlb_refines_stage3 isoCfgUntagged m2 hLm2 isoWarmResetStaleTlb j).1)).symm]
      exact hMsg2
    have hSameB := isolationTlb_B_learns_only_the_message isoCfgAsid16 isoCfgUntagged m1 m2 hLm1 hLm2
      hAgreeB [] isoWarmResetStaleTlb j j hBS1Tlb hBS2Tlb (hMsg1Tlb.trans hMsg2Tlb.symm) 2
    have hHitB1 : (afterTlb isoCfgAsid16 (j + 2) m1 []).tlbHits > (afterTlb isoCfgAsid16 j m1 []).tlbHits := by
      rw [afterTlb_add isoCfgAsid16 j 2 m1 []]
      have hRef := isolationTlb_refines_stage3 isoCfgAsid16 m1 hLm1 [] j
      have hU : UserState .B (afterTlb isoCfgAsid16 j m1 []).base :=
        userState_of_archEq hRef.1 hUB1
      have hPc : (afterTlb isoCfgAsid16 j m1 []).base.pc = 0x4000#64 :=
        (isolationTlb_B_stays_as_loaded isoCfgAsid16 hLm1 [] hBS1Tlb).2.2
      have hCoh : tlbCoherent3 isoCfgAsid16 (afterTlb isoCfgAsid16 j m1 []).base
          (afterTlb isoCfgAsid16 j m1 []).tlb := hRef.2 (by rw [hU.priv]; decide)
      have hRd : readU32 (afterTlb isoCfgAsid16 j m1 []).base.mem 0x80004000#64 = encAddi 5#5 0#5 1#12 := by
        have hEqM := (isolationTlb_integrity isoCfgAsid16 m1 hLm1 [] j).2.2.1
        unfold readU32
        rw [hEqM _ (.inr (.inl (by decide))), hEqM _ (.inr (.inl (by decide))),
            hEqM _ (.inr (.inl (by decide))), hEqM _ (.inr (.inl (by decide)))]
        exact hW1_B0
      exact umode_two_fetches_hit isoCfgAsid16 hU hCoh 0x4000#64 (.inr ⟨rfl, rfl⟩) hPc 5#5 1#12 hRd (by decide)
    have hHitB2 : (afterTlb isoCfgUntagged (j + 2) m2 isoWarmResetStaleTlb).tlbHits >
        (afterTlb isoCfgUntagged j m2 isoWarmResetStaleTlb).tlbHits := by
      rw [afterTlb_add isoCfgUntagged j 2 m2 isoWarmResetStaleTlb]
      have hRef := isolationTlb_refines_stage3 isoCfgUntagged m2 hLm2 isoWarmResetStaleTlb j
      have hU : UserState .B (afterTlb isoCfgUntagged j m2 isoWarmResetStaleTlb).base :=
        userState_of_archEq hRef.1 hUB2
      have hPc : (afterTlb isoCfgUntagged j m2 isoWarmResetStaleTlb).base.pc = 0x4000#64 :=
        (isolationTlb_B_stays_as_loaded isoCfgUntagged hLm2 isoWarmResetStaleTlb hBS2Tlb).2.2
      have hCoh : tlbCoherent3 isoCfgUntagged (afterTlb isoCfgUntagged j m2 isoWarmResetStaleTlb).base
          (afterTlb isoCfgUntagged j m2 isoWarmResetStaleTlb).tlb := hRef.2 (by rw [hU.priv]; decide)
      have hRd : readU32 (afterTlb isoCfgUntagged j m2 isoWarmResetStaleTlb).base.mem 0x80004000#64 = encAddi 5#5 0#5 1#12 := by
        have hEqM := (isolationTlb_integrity isoCfgUntagged m2 hLm2 isoWarmResetStaleTlb j).2.2.1
        unfold readU32
        rw [hEqM _ (.inr (.inl (by decide))), hEqM _ (.inr (.inl (by decide))),
            hEqM _ (.inr (.inl (by decide))), hEqM _ (.inr (.inl (by decide)))]
        exact hW2_B0
      exact umode_two_fetches_hit isoCfgUntagged hU hCoh 0x4000#64 (.inr ⟨rfl, rfl⟩) hPc 5#5 1#12 hRd (by decide)
    exact ⟨hLm1, hLm2, hDiff, j, hBS1Tlb, hBS2Tlb, hMsg1Tlb, hMsg2Tlb, hSameB, hHitB1, hHitB2⟩

end PhysProofOS.IsolationTlb
