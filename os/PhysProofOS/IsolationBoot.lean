import PhysProofOS.IsolationDefs

/-!
# PhysProofOS.IsolationBoot — the boot of the kernel with any two programs

The boot code of `bootStage3SuperoptRom` never reads the four pages of the programs and never writes them. So one run of the
fast M-mode evaluator with empty pages (`boot_run`) and one check that no store goes to such a page (`bootCheck_ok`) give
the run for all programs (`swap_step`).
-/

namespace PhysProofOS.Isolation

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc

/-- `unfold` for a private name of `Stage3Sv39Ipc`. -/
local macro "unfold_s3 " f:ident : tactic => do
  let n := Lean.mkIdent (.num (`_private ++ `PhysProofOS.Stage3Sv39Ipc) 0 ++ `PhysProofOS.Stage3Sv39Ipc ++ f.getId)
  `(tactic| unfold $n)

/-- The pages `ps` with the programs and everything the kernel has no page for taken from the memory `m`. -/
private def withMem (m : BitVec 64 → BitVec 8) (ps : s3%Stage3Pages) : s3%Stage3Pages :=
  s3%Stage3Pages.mk (s3%Stage3Pages.p0 ps) (s3%Stage3Pages.p1 ps) (s3%s3RestPage m 2) (s3%s3RestPage m 3) (s3%s3RestPage m 4)
    (s3%s3RestPage m 5) (s3%Stage3Pages.p8 ps) (s3%Stage3Pages.p9 ps) (s3%Stage3Pages.pA ps) (s3%Stage3Pages.pB ps)
    (s3%Stage3Pages.pC ps) (s3%Stage3Pages.pD ps) m

/-- `f` with other pages. -/
private def setPages (f : s3%S3FastState) (ps : s3%Stage3Pages) : s3%S3FastState :=
  s3%S3FastState.mk (s3%S3FastState.pmpaddr7 f) (s3%S3FastState.mtval f) (s3%S3FastState.mcause f)
    (s3%S3FastState.mmuWalks f) (s3%S3FastState.mcycle f) (s3%S3FastState.uartTx f) (s3%S3FastState.halted f)
    (s3%S3FastState.pmpcfg0 f) (s3%S3FastState.pmpaddr0 f) (s3%S3FastState.pmpaddr1 f)
    (s3%S3FastState.pmpaddr2 f) (s3%S3FastState.pmpaddr3 f) (s3%S3FastState.pmpaddr4 f)
    (s3%S3FastState.pmpaddr5 f) (s3%S3FastState.pmpaddr6 f) (s3%S3FastState.mepc f) (s3%S3FastState.mtvec f)
    (s3%S3FastState.satp f) ps (s3%S3FastState.mstatus f) (s3%S3FastState.pcIdx f) (s3%S3FastState.regs f)
    (s3%S3FastState.aux f)

private def swap (m : BitVec 64 → BitVec 8) (f : s3%S3FastState) : s3%S3FastState :=
  setPages f (withMem m (s3%S3FastState.pages f))

/-- The instruction at `f` does not store to a page of a program. -/
private def storeOk (f : s3%S3FastState) : Bool :=
  match (s3%InstrTree.get) s3%s3RomInstrs (s3%S3FastState.pcIdx f) with
  | some (.base (.sd rs1 _ imm)) =>
    let pg := ((s3%RegFile32.get (s3%S3FastState.regs f) rs1 + imm.signExtend 64).toNat - 0x80000000) / 4096
    !(pg == 2 || pg == 3 || pg == 4 || pg == 5)
  | _ => true

private theorem swap_step (m : BitVec 64 → BitVec 8) (f : s3%S3FastState) (h : storeOk f = true) :
    s3%s3TStep (swap m f) = (s3%s3TStep f).map (swap m) := by
  cases f with | mk a7 tv ca w c u h cf a0 a1 a2 a3 a4 a5 a6 ep tvec sa ps ms pc r ax =>
  cases ps
  unfold storeOk at h
  unfold swap setPages withMem
  unfold_s3 s3TStep
  dsimp only at h ⊢
  cases ‹Bool› with
  | true => rfl
  | false =>
    unfold_s3 s3TStepActive
    dsimp only
    cases hI : (s3%InstrTree.get) s3%s3RomInstrs pc with
    | none => rfl
    | some ins =>
      rw [hI] at h
      dsimp only
      cases s3%s3EvalAlu (MROM_BASE + BitVec.ofNat 64 (4 * pc)) r ins with
      | some p => rfl
      | none =>
        dsimp only
        cases hO : s3%s3ClassifyMOp ins with
        | none => rfl
        | some op =>
          have hO' := s3%s3ClassifyMOp_eq ins op hO
          dsimp only
          cases op with
          | sfenceVma _ _ => rfl
          | bne _ _ _ | bltu _ _ _ | jal _ _ | jalr _ _ _ =>
            unfold_s3 s3TExecM; unfold_s3 s3TJump; dsimp only; repeat' split
            all_goals rfl
          | ld _ _ _ => unfold_s3 s3TExecM; unfold_s3 s3StepLd; dsimp only; split <;> rfl
          | sb _ _ _ =>
            unfold_s3 s3TExecM; unfold_s3 s3StepSb; dsimp only; repeat' split
            all_goals rfl
          | csrrw _ _ _ =>
            unfold_s3 s3TExecM; unfold_s3 s3StepCsrrw; dsimp only; repeat' split
            all_goals rfl
          | csrrs _ _ _ | csrrc _ _ _ | wfi =>
            unfold_s3 s3TExecM; dsimp only; repeat' split
            all_goals rfl
          | sd rs1 rs2 imm =>
            subst hO'
            replace h : (!(((s3%RegFile32.get r rs1 + imm.signExtend 64).toNat - 0x80000000) / 4096 == 2 ||
              ((s3%RegFile32.get r rs1 + imm.signExtend 64).toNat - 0x80000000) / 4096 == 3 ||
              ((s3%RegFile32.get r rs1 + imm.signExtend 64).toNat - 0x80000000) / 4096 == 4 ||
              ((s3%RegFile32.get r rs1 + imm.signExtend 64).toNat - 0x80000000) / 4096 == 5)) = true := h
            unfold_s3 s3TExecM; unfold_s3 s3StepSd; dsimp only
            generalize ((s3%RegFile32.get r rs1 + imm.signExtend 64).toNat - 0x80000000) / 4096 = pg at h ⊢
            generalize ((s3%RegFile32.get r rs1 + imm.signExtend 64).toNat - 0x80000000) % 4096 = off
            generalize (s3%RegFile32.get r rs1 + imm.signExtend 64).toNat = pa
            simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
            obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := h
            split
            · rename_i hc
              simp only [Bool.and_eq_true] at hc
              have hv : (pg == 0 || pg == 1 || pg == 2 || pg == 3 || pg == 4 || pg == 5 || pg == 8 || pg == 9 || pg == 10 ||
                pg == 11 || pg == 12 || pg == 13) = true := hc.1.2
              simp only [Bool.or_eq_true, beq_iff_eq] at hv
              rcases hv with (((((((((((e | e) | e) | e) | e) | e) | e) | e) | e) | e) | e) | e) <;>
                first
                | exact absurd e ‹_›
                | (subst e; rfl)
            · rfl

private def bootCheck : Nat → s3%S3FastState → Bool
  | 0, f => s3%S3FastState.satp f != SATP_DOMB
  | n + 1, f => s3%S3FastState.satp f != SATP_DOMB && storeOk f &&
    match s3%s3TStep f with
    | some f' => bootCheck n f'
    | none => false

private def boot0 : s3%S3FastState := s3%s3ResetState (s3%s3PagesReset s3%zeroPage s3%zeroPage s3%zeroPage)
private def boot81 : s3%S3FastState := s3%s3BootState (s3%s3PagesBoot s3%zeroPage s3%zeroPage s3%zeroPage)

set_option maxRecDepth 32768 in
private theorem bootCheck_ok : bootCheck 81 boot0 = true := rfl

set_option maxRecDepth 32768 in
private theorem boot_run : s3%s3TRun 81 boot0 = some boot81 := rfl

/-- Every state of a checked run: it is the state of the model, its address space is not that of `B`, and the run does the
    same with other contents of the pages of the programs. -/
private theorem check_run : ∀ (n : Nat) (f : s3%S3FastState), s3%S3FastInv f → bootCheck n f = true → ∀ k, k ≤ n →
    ∃ g, s3%S3FastInv g ∧ s3%s3TRun k f = some g ∧ runStage3 k ((s3%S3FastState.toStage3State) f) = (s3%S3FastState.toStage3State) g ∧
      s3%S3FastState.satp g ≠ SATP_DOMB ∧ ∀ m, s3%s3TRun k (swap m f) = some (swap m g) := by
  have base : ∀ (n : Nat) (f : s3%S3FastState), bootCheck n f = true → s3%S3FastState.satp f ≠ SATP_DOMB := by
    intro n f h
    cases n with
    | zero => exact bne_iff_ne.mp h
    | succ n => unfold bootCheck at h; simp only [Bool.and_eq_true] at h; exact bne_iff_ne.mp h.1.1
  intro n
  induction n with
  | zero =>
    intro f hI h k hk
    cases Nat.le_zero.mp hk
    exact ⟨f, hI, rfl, rfl, base _ f h, fun _ => rfl⟩
  | succ n ih =>
    intro f hI h k hk
    cases k with
    | zero => exact ⟨f, hI, rfl, rfl, base _ f h, fun _ => rfl⟩
    | succ k =>
      unfold bootCheck at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨_, hs⟩, h⟩ := h
      cases hf : s3%s3TStep f with
      | none => rw [hf] at h; cases h
      | some f' =>
        rw [hf] at h
        obtain ⟨r1, r2⟩ := s3%s3FastStep_refines f f' hI (by rw [← s3%s3TStep_eq]; exact hf)
        obtain ⟨g, g1, g2, g3, g4, g5⟩ := ih f' r2 h k (Nat.le_of_succ_le_succ hk)
        refine ⟨g, g1, ?_, ?_, g4, fun m => ?_⟩
        · unfold_s3 s3TRun; rw [hf]; exact g2
        · unfold runStage3; rw [r1]; exact g3
        · unfold_s3 s3TRun; rw [swap_step m f hs, hf]; exact g5 m

/-! ### Memory -/

private def pageOf (a : BitVec 64) : Nat := (a.toNat - 0x80000000) / 4096

private theorem dram_bounds {a : BitVec 64} (h : inDram a = true) : 0x80000000 ≤ a.toNat ∧ a.toNat < 0x80010000 := by
  rw [show inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) from rfl] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def] at h
  exact h

private theorem mem_eq {a : BitVec 64} (h : inDram a = true) (ps : s3%Stage3Pages) :
    s3%mkPageMem ps a = (s3%Stage3Pages.get) ps (pageOf a) ((a.toNat - 0x80000000) % 4096) := by
  unfold_s3 mkPageMem
  rw [(s3%s3_inPageRange_iff a).mpr (dram_bounds h), ite_eq_left rfl]
  unfold pageOf; exact Eq.refl _

private theorem rest_eq {a : BitVec 64} (h : inDram a = true) (m : BitVec 64 → BitVec 8) :
    s3%s3RestPage m (pageOf a) ((a.toNat - 0x80000000) % 4096) = m a := by
  have hb := dram_bounds h
  unfold_s3 s3RestPage
  refine congrArg m (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_ofNat]; unfold pageOf; omega

/-- The pages that `withMem` takes from the memory. -/
private def fromMem (pg : Nat) : Bool :=
  pg == 2 || pg == 3 || pg == 4 || pg == 5 || pg == 6 || pg == 7 || pg == 14 || pg == 15

private theorem withMem_get (m : BitVec 64 → BitVec 8) (ps : s3%Stage3Pages) (off : Nat) : ∀ pg, pg < 16 →
    (s3%Stage3Pages.get) (withMem m ps) pg off =
      if fromMem pg then s3%s3RestPage m pg off else (s3%Stage3Pages.get) ps pg off
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | n + 16, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 16 n))

private theorem page_lt {a : BitVec 64} (h : inDram a = true) : pageOf a < 16 := by
  have hb := dram_bounds h
  unfold pageOf; omega

private theorem withMem_mem {a : BitVec 64} (h : inDram a = true) (m : BitVec 64 → BitVec 8) (ps : s3%Stage3Pages) :
    s3%mkPageMem (withMem m ps) a =
      if fromMem (pageOf a) then m a else (s3%Stage3Pages.get) ps (pageOf a) ((a.toNat - 0x80000000) % 4096) := by
  rw [mem_eq h, withMem_get m ps _ _ (page_lt h), rest_eq h m]

private theorem own_page {a : BitVec 64} (h : Dom.A.own a = true ∨ Dom.B.own a = true) :
    inDram a = true ∧ (pageOf a = 2 ∨ pageOf a = 3 ∨ pageOf a = 4 ∨ pageOf a = 5) := by
  simp only [Dom.own, Dom.code, Dom.data, inDomACode, inDomAData, inDomBCode, inDomBData, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
  rw [show inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) from rfl]
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
  unfold pageOf
  omega

private theorem not_own {a : BitVec 64} (h : inDram a = true) (hA : Dom.A.own a = false) (hB : Dom.B.own a = false) :
    pageOf a ≠ 2 ∧ pageOf a ≠ 3 ∧ pageOf a ≠ 4 ∧ pageOf a ≠ 5 := by
  have hb := dram_bounds h
  have h1 : ¬ (Dom.A.own a = true ∨ Dom.B.own a = true) := by simp [hA, hB]
  simp only [Dom.own, Dom.code, Dom.data, inDomACode, inDomAData, inDomBCode, inDomBData, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h1
  unfold pageOf
  omega

/-- The pages at reset without the programs. -/
private theorem resetMem_eq : resetMem = s3%mkPageMem (s3%s3PagesReset (s3%fastRomPage (s3%WordTree.empty))
    (s3%fastRomPage (s3%WordTree.empty)) s3%zeroPage) :=
  s3%initStage3Mem_eq_mkPageMem [] [] (s3%WordTree.empty) (s3%WordTree.empty) (fun _ => rfl) (fun _ => rfl) (by decide) (by decide)

private abbrev reset0 : s3%Stage3Pages := s3%s3PagesReset s3%zeroPage s3%zeroPage s3%zeroPage

private theorem loaded_mem {m : BitVec 64 → BitVec 8} (h : Loaded m) : s3%mkPageMem (withMem m reset0) = m := by
  funext a
  cases ha : inDram a with
  | false =>
    have : ¬ (((0x80000000#64).ule a && a.ult 0x80010000#64) = true) := by
      intro hx
      have hb := (s3%s3_inPageRange_iff a).mp hx
      rw [show inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) from rfl] at ha
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at ha
      omega
    unfold_s3 mkPageMem
    rw [ite_eq_right this]; rfl
  | true =>
    rw [withMem_mem ha]
    split
    · rfl
    · rename_i hf
      have hb := dram_bounds ha
      have hp : pageOf a < 16 := by unfold pageOf; omega
      have ho : Dom.A.own a = false ∧ Dom.B.own a = false := by
        constructor <;> (rw [Bool.eq_false_iff]; intro hx)
        · rcases (own_page (.inl hx)).2 with e | e | e | e <;> (rw [e] at hf; exact hf rfl)
        · rcases (own_page (.inr hx)).2 with e | e | e | e <;> (rw [e] at hf; exact hf rfl)
      rw [h a ha ho.1 ho.2, resetMem_eq, mem_eq ha]
      generalize (a.toNat - 0x80000000) % 4096 = off
      generalize pageOf a = pg at hf hp ⊢
      match pg, hp with
      | 0, _ | 1, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ => rfl
      | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 14, _ | 15, _ => exact absurd rfl hf
      | n + 16, h => omega

private theorem start_eq {m : BitVec 64 → BitVec 8} (h : Loaded m) :
    start m = (s3%S3FastState.toStage3State) (swap m boot0) :=
  s3%stage3State_eq_of_check _ _ rfl (loaded_mem h).symm

private theorem inv_swap (m : BitVec 64 → BitVec 8) {f : s3%S3FastState} (h : s3%S3FastInv f) : s3%S3FastInv (swap m f) := h

/-- The state after `k` instructions of the boot, for any programs. -/
private theorem boot_states (k : Nat) (hk : k ≤ 81) : ∃ g, s3%S3FastInv g ∧ s3%s3TRun k boot0 = some g ∧
    s3%S3FastState.satp g ≠ SATP_DOMB ∧ ∀ m, Loaded m → after k m = (s3%S3FastState.toStage3State) (swap m g) := by
  have hI : s3%S3FastInv boot0 := ⟨rfl, Or.inl rfl, rfl⟩
  obtain ⟨g, g1, g2, _, g4, g5⟩ := check_run 81 boot0 hI bootCheck_ok k hk
  refine ⟨g, g1, g2, g4, fun m hm => ?_⟩
  have hr := s3%s3FastRun_runStage3 k (swap m boot0) (swap m g) (inv_swap m hI) (by rw [← s3%s3TRun_eq]; exact g5 m)
  unfold after
  rw [start_eq hm]; exact hr.1

private theorem boot81_inv : s3%S3FastInv boot81 :=
  ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by change (0x0000000A00000000#64).getLsbD 17 = false; decide⟩

/-- The first state of program `A`. -/
private def userStart (m : BitVec 64 → BitVec 8) : Stage3State :=
  { (s3%S3FastState.toStage3State) (swap m boot81) with
    pc := legalEpc 0x2000#64, privMode := PRIV_U, mstatus := 0x0000000A00000080#64, mcycle := 82 }

private theorem after_boot {m : BitVec 64 → BitVec 8} (h : Loaded m) : after 82 m = userStart m := by
  obtain ⟨g, _, g2, _, g4⟩ := boot_states 81 (Nat.le_refl _)
  cases (boot_run.symm.trans g2)
  have hl : after 82 m = stepStage3 (after 81 m) := s3%runStage3_succ_last 81 (start m)
  rw [hl, g4 m h]
  exact s3%s3Fast_mret_general (swap m boot81) rfl (inv_swap m boot81_inv) rfl rfl

private theorem userStart_mem (m : BitVec 64 → BitVec 8) :
    (userStart m).mem = s3%mkPageMem (withMem m (s3%S3FastState.pages boot81)) := rfl

/-- The programs and the code of the kernel do not change. -/
private theorem boot_keeps {m : BitVec 64 → BitVec 8} (h : Loaded m) {ps : s3%Stage3Pages}
    (h0 : s3%Stage3Pages.p0 ps = s3%fastRomPage s3%s3RomTree) {a : BitVec 64}
    (ha : Dom.A.own a = true ∨ Dom.B.own a = true ∨ inKernelCode a = true) : s3%mkPageMem (withMem m ps) a = m a := by
  by_cases ho : Dom.A.own a = true ∨ Dom.B.own a = true
  · obtain ⟨hd, hp⟩ := own_page ho
    rw [withMem_mem hd, ite_eq_left]
    rcases hp with e | e | e | e <;> (rw [e]; rfl)
  · have hk : inKernelCode a = true := by
      rcases ha with x | x | x
      · exact absurd (.inl x) ho
      · exact absurd (.inr x) ho
      · exact x
    simp only [inKernelCode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at hk
    have hd : inDram a = true := by
      rw [show inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) from rfl]
      simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
      omega
    have hp : pageOf a = 0 := by unfold pageOf; omega
    have e : ∀ qs : s3%Stage3Pages, s3%Stage3Pages.p0 qs = s3%fastRomPage s3%s3RomTree →
        s3%mkPageMem (withMem m qs) a = s3%fastRomPage s3%s3RomTree ((a.toNat - 0x80000000) % 4096) := by
      intro qs hq
      rw [withMem_mem hd, hp, ← hq]; rfl
    rw [e ps h0, ← e reset0 rfl, loaded_mem h]

private theorem pd_eq (off : Nat) :
    s3%pageWriteU64 (s3%pageWriteU64 (s3%pageWriteU64 (s3%pageWriteU64 s3%zeroPage 0x020 PTE_DOMB_CODE) 0x028 PTE_DOMB_DATA)
      0x008 PTE_DOMB_ADV_VAULT) 0x018 0#64 off =
    s3%pageWriteU64 (s3%pageWriteU64 (s3%pageWriteU64 s3%zeroPage 0x008 PTE_DOMB_ADV_VAULT) 0x020 PTE_DOMB_CODE) 0x028
      PTE_DOMB_DATA off := by
  by_cases h : off < 64
  · have := (by decide : ∀ i : Fin 64,
      s3%pageWriteU64 (s3%pageWriteU64 (s3%pageWriteU64 (s3%pageWriteU64 s3%zeroPage 0x020 PTE_DOMB_CODE) 0x028 PTE_DOMB_DATA)
        0x008 PTE_DOMB_ADV_VAULT) 0x018 0#64 i.val =
      s3%pageWriteU64 (s3%pageWriteU64 (s3%pageWriteU64 s3%zeroPage 0x008 PTE_DOMB_ADV_VAULT) 0x020 PTE_DOMB_CODE) 0x028
        PTE_DOMB_DATA i.val)
    exact this ⟨off, h⟩
  · have hf : ∀ k, k ≤ 56 → (k.ble off && off.blt (k + 8)) = false := by
      intro k hk
      rw [Bool.and_eq_false_iff]; right
      rw [Bool.eq_false_iff]; intro hx
      have := Nat.blt_eq.mp hx; omega
    unfold_s3 pageWriteU64
    simp only [hf 0x020 (by decide), hf 0x028 (by decide), hf 0x008 (by decide), hf 0x018 (by decide), Bool.false_eq_true, ↓reduceIte]

/-- `bootMem` as pages. -/
private def bootPages : s3%Stage3Pages :=
  s3%Stage3Pages.mk (s3%fastRomPage s3%s3RomTree) (s3%Stage3Pages.p1 (s3%S3FastState.pages boot81))
    (s3%fastRomPage (s3%WordTree.empty)) s3%zeroPage (s3%fastRomPage (s3%WordTree.empty)) s3%zeroPage
    (s3%Stage3Pages.p8 (s3%S3FastState.pages boot81)) (s3%Stage3Pages.p9 (s3%S3FastState.pages boot81))
    (s3%Stage3Pages.pA (s3%S3FastState.pages boot81)) (s3%Stage3Pages.pB (s3%S3FastState.pages boot81))
    (s3%Stage3Pages.pC (s3%S3FastState.pages boot81))
    (s3%pageWriteU64 (s3%pageWriteU64 (s3%pageWriteU64 s3%zeroPage 0x008 PTE_DOMB_ADV_VAULT) 0x020 PTE_DOMB_CODE) 0x028
      PTE_DOMB_DATA) (fun _ => 0#8)

private theorem bootMem_eq : bootMem = s3%mkPageMem bootPages := by
  unfold bootMem
  dsimp only
  rw [resetMem_eq,
    s3%mkPageMem_writeByte _ STAGE3_VAULT_CANARY_ADDR 1 0 _ rfl (by decide) (by decide) rfl,
    s3%mkPageMem_writeU64 _ STAGE3_VAULT_K1_ADDR 1 0x20 _ rfl (by decide) (by decide) rfl,
    s3%mkPageMem_writeU64 _ STAGE3_VAULT_K2_ADDR 1 0x28 _ rfl (by decide) (by decide) rfl,
    s3%mkPageMem_writeU64 _ 0x80008000#64 8 0 _ rfl (by decide) (by decide) rfl,
    s3%mkPageMem_writeU64 _ 0x80009000#64 9 0 _ rfl (by decide) (by decide) rfl,
    s3%mkPageMem_writeU64 _ 0x8000A010#64 10 0x10 _ rfl (by decide) (by decide) rfl,
    s3%mkPageMem_writeU64 _ 0x8000A018#64 10 0x18 _ rfl (by decide) (by decide) rfl,
    s3%mkPageMem_writeU64 _ DOMB_L2_ADDR 11 0 _ rfl (by decide) (by decide) rfl,
    s3%mkPageMem_writeU64 _ DOMB_L1_ADDR 12 0 _ rfl (by decide) (by decide) rfl,
    s3%mkPageMem_writeU64 _ (DOMB_L0_ADDR + 8#64) 13 8 _ rfl (by decide) (by decide) rfl,
    s3%mkPageMem_writeU64 _ (DOMB_L0_ADDR + 32#64) 13 0x20 _ rfl (by decide) (by decide) rfl,
    s3%mkPageMem_writeU64 _ (DOMB_L0_ADDR + 40#64) 13 0x28 _ rfl (by decide) (by decide) rfl]
  rfl

private theorem boot_get (off : Nat) : ∀ pg, pg < 16 → fromMem pg = false →
    (s3%Stage3Pages.get) (s3%S3FastState.pages boot81) pg off = (s3%Stage3Pages.get) bootPages pg off
  | 13, _, _ => pd_eq off
  | 0, _, _ | 1, _, _ | 8, _, _ | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ => rfl
  | 2, _, h | 3, _, h | 4, _, h | 5, _, h | 6, _, h | 7, _, h | 14, _, h | 15, _, h => nomatch h
  | n + 16, h, _ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 16 n))

private theorem spare_get (off : Nat) : ∀ pg, pg < 16 → fromMem pg = true → pg ≠ 2 ∧ pg ≠ 3 ∧ pg ≠ 4 ∧ pg ≠ 5 →
    (s3%Stage3Pages.get) (s3%s3PagesReset (s3%fastRomPage (s3%WordTree.empty)) (s3%fastRomPage (s3%WordTree.empty)) s3%zeroPage)
      pg off = (s3%Stage3Pages.get) bootPages pg off
  | 6, _, _, _ | 7, _, _, _ | 14, _, _, _ | 15, _, _, _ => rfl
  | 0, _, h, _ | 1, _, h, _ | 8, _, h, _ | 9, _, h, _ | 10, _, h, _ | 11, _, h, _ | 12, _, h, _ | 13, _, h, _ => nomatch h
  | 2, _, _, h => absurd rfl h.1
  | 3, _, _, h => absurd rfl h.2.1
  | 4, _, _, h => absurd rfl h.2.2.1
  | 5, _, _, h => absurd rfl h.2.2.2
  | n + 16, h, _, _ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 16 n))

private theorem boot_kernel_mem {m : BitVec 64 → BitVec 8} (h : Loaded m) {a : BitVec 64} (hd : inDram a = true)
    (hA : Dom.A.own a = false) (hB : Dom.B.own a = false) : (userStart m).mem a = bootMem a := by
  rw [userStart_mem, withMem_mem hd, bootMem_eq, mem_eq hd]
  cases hf : fromMem (pageOf a) with
  | false => rw [ite_eq_right Bool.false_ne_true]; exact boot_get _ _ (page_lt hd) hf
  | true =>
    rw [ite_eq_left rfl, h a hd hA hB, resetMem_eq, mem_eq hd]
    exact spare_get _ _ (page_lt hd) hf (not_own hd hA hB)

/-- **The boot, for any two programs.** After 82 instructions program `A` starts, with all registers zero. Until then the
    machine is in M-mode, and neither the programs nor the code of the kernel change. -/
theorem bootRuns : BootRuns := by
  intro m h
  have e : after BOOT_STEPS m = userStart m := after_boot h
  have hr : (userStart m).regs = fun _ => 0#64 := by
    have := s3%s3_bv5_funext (userStart m).regs (fun _ => 0#64) (by rfl)
    exact this
  refine ⟨?_, by rw [e]; show legalEpc 0x2000#64 = 0x2000#64; decide, by rw [e]; exact hr, ?_⟩
  · rw [e]
    exact {
      satp := rfl
      pmp := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      mtvec := rfl
      x0 := congrFun hr 0#5
      running := ⟨rfl, rfl⟩
      mem := fun a hd hA hB _ => boot_kernel_mem h hd hA hB
      priv := rfl
      mstatus := rfl }
  · intro k hk
    by_cases hk' : k ≤ 81
    · obtain ⟨g, g1, _, g3, g4⟩ := boot_states k hk'
      rw [g4 m h]
      exact ⟨g3, fun _ => rfl, fun a ha => boot_keeps h g1.1 ha⟩
    · have : k = BOOT_STEPS := by unfold BOOT_STEPS at hk ⊢; omega
      subst this
      rw [e]
      exact ⟨(by decide : SATP_DOMA ≠ SATP_DOMB), fun x => absurd x (Nat.lt_irrefl _), fun a ha => boot_keeps h rfl ha⟩

/-- **The boot does not depend on the programs.** -/
theorem bootSame : BootSame := by
  intro m m' hid h h' _ hm k hk
  have mem : ∀ (ps : s3%Stage3Pages) (a : BitVec 64), inDram a = true → hid a = false →
      s3%mkPageMem (withMem m ps) a = s3%mkPageMem (withMem m' ps) a := by
    intro ps a hd hh
    rw [withMem_mem hd, withMem_mem hd, hm a hd hh]
  by_cases hk' : k ≤ 81
  · obtain ⟨g, g1, _, g3, g4⟩ := boot_states k hk'
    rw [g4 m h, g4 m' h']
    exact ⟨rfl, rfl, mem _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨_, rfl, rfl⟩⟩
  · have : k = 82 := by unfold BOOT_STEPS at hk; omega
    subst this
    rw [after_boot h, after_boot h']
    exact ⟨rfl, rfl, mem _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨[], rfl, rfl⟩⟩

end PhysProofOS.Isolation
