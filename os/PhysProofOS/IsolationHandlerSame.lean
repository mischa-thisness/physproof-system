import PhysProofOS.IsolationDefs

/-!
# PhysProofOS.IsolationHandlerSame — the kernel does not look at the memory of the programs

Two machines enter the kernel with the same registers and the same kernel memory, but with different contents in the pages of a
program. Then they stay in step until the kernel is done (`handlerSame`). The kernel's fast evaluator `s3FastStep` reads only the
ROM and the Vault page, and an abstract run (`covered`) shows that it covers every path of the handler.
-/

namespace PhysProofOS.Isolation

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc

local macro "unfold_s3 " f:ident l:(Lean.Parser.Tactic.location)? : tactic => do
  let n := Lean.mkIdent (.num (`_private ++ `PhysProofOS.Stage3Sv39Ipc) 0 ++ `PhysProofOS.Stage3Sv39Ipc ++ f.getId)
  match l with
  | some l => `(tactic| unfold $n:ident $l:location)
  | none => `(tactic| unfold $n:ident)

private abbrev FS := s3%S3FastState
private abbrev Pages := s3%Stage3Pages
private abbrev toM : FS → Stage3State := s3%S3FastState.toStage3State

/-- `g` with other program pages, counters and UART history. -/
private def tweak (ps : Pages) (y : List (BitVec 8)) (c w : Nat) (x : Stage3Aux) (g : FS) : FS :=
  s3%S3FastState.mk (s3%S3FastState.pmpaddr7 g) (s3%S3FastState.mtval g) (s3%S3FastState.mcause g) w c y
    (s3%S3FastState.halted g) (s3%S3FastState.pmpcfg0 g) (s3%S3FastState.pmpaddr0 g) (s3%S3FastState.pmpaddr1 g)
    (s3%S3FastState.pmpaddr2 g) (s3%S3FastState.pmpaddr3 g) (s3%S3FastState.pmpaddr4 g) (s3%S3FastState.pmpaddr5 g)
    (s3%S3FastState.pmpaddr6 g) (s3%S3FastState.mepc g) (s3%S3FastState.mtvec g) (s3%S3FastState.satp g)
    (s3%Stage3Pages.set ps 1 (s3%Stage3Pages.p1 (s3%S3FastState.pages g))) (s3%S3FastState.mstatus g)
    (s3%S3FastState.pcIdx g) (s3%S3FastState.regs g) x

private theorem none_elim {α : Type} {c : Prop} [Decidable c] {a : Option α} {b : α}
    (h : (if c then a else none) = some b) : c ∧ a = some b := by
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

/-- What the step of `tweak g` has to be, if the step of `g` is `h`. -/
private def Follows (ps : Pages) (y : List (BitVec 8)) (x : Stage3Aux) (g h : FS) (r : Option FS) : Prop :=
  ∃ c' w' z, s3%S3FastState.uartTx h = s3%S3FastState.uartTx g ++ z ∧ r = some (tweak ps (y ++ z) c' w' x h)

private theorem follows_same {ps : Pages} {y : List (BitVec 8)} {x : Stage3Aux} {g h : FS} {r : Option FS} (c' w' : Nat)
    (h1 : s3%S3FastState.uartTx h = s3%S3FastState.uartTx g) (h2 : r = some (tweak ps y c' w' x h)) : Follows ps y x g h r :=
  ⟨c', w', [], by rw [h1, List.append_nil], by rw [List.append_nil]; exact h2⟩

/-- A store to the Vault page. -/
private theorem set_vault (ps P : Pages) (pg : Nat) (f : (Nat → BitVec 8) → Nat → BitVec 8) (h : pg = 1) :
    s3%Stage3Pages.set (s3%Stage3Pages.set ps 1 (s3%Stage3Pages.p1 P)) pg
        (f (s3%Stage3Pages.get (s3%Stage3Pages.set ps 1 (s3%Stage3Pages.p1 P)) pg)) =
      s3%Stage3Pages.set ps 1 (s3%Stage3Pages.p1 (s3%Stage3Pages.set P pg (f (s3%Stage3Pages.get P pg)))) := by
  subst h; rfl

/-- One step of the kernel does not depend on the program pages, once the PMP is locked. -/
private theorem step_tweak (ps : Pages) (y : List (BitVec 8)) (c w : Nat) (x : Stage3Aux) (g h : FS)
    (hL : s3%S3FastState.pmpcfg0 g ≠ 0#64) (hs : s3%s3FastStep g = some h) :
    Follows ps y x g h (s3%s3FastStep (tweak ps y c w x g)) := by
  unfold_s3 s3FastStep at hs
  unfold_s3 s3FastStep
  change Follows ps y x g h (match s3%S3FastState.halted g with | true => _ | false => _)
  cases hH : s3%S3FastState.halted g with
  | true =>
    rw [hH] at hs; cases hs
    exact follows_same c w rfl rfl
  | false =>
    rw [hH] at hs
    dsimp only at hs ⊢
    unfold_s3 s3FastStepActive at hs
    unfold_s3 s3FastStepActive
    change Follows ps y x g h (match s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx g) with | none => _ | some w => _)
    cases hw : s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx g) with
    | none => rw [hw] at hs; cases hs
    | some iw =>
      rw [hw] at hs
      dsimp only at hs ⊢
      change Follows ps y x g h (match s3%s3EvalAlu (MROM_BASE + BitVec.ofNat 64 (4 * s3%S3FastState.pcIdx g))
        (s3%S3FastState.regs g) (s3%s3Decode iw) with | some (rd, v) => _ | none => _)
      generalize s3%s3Decode iw = ins at hs ⊢
      cases hA : s3%s3EvalAlu (MROM_BASE + BitVec.ofNat 64 (4 * s3%S3FastState.pcIdx g)) (s3%S3FastState.regs g) ins with
      | some p =>
        rw [hA] at hs; cases hs
        exact follows_same (c + 1) w rfl rfl
      | none =>
        rw [hA] at hs
        dsimp only at hs ⊢
        cases hC : s3%s3ClassifyMOp ins with
        | none => rw [hC] at hs; cases hs
        | some op =>
          rw [hC] at hs
          cases op with
          | sfenceVma a b => cases hs; exact follows_same (c + 1) w rfl rfl
          | bne a b off =>
            dsimp only at hs ⊢
            change Follows ps y x g h (match s3%RegFile32.get (s3%S3FastState.regs g) a !=
              s3%RegFile32.get (s3%S3FastState.regs g) b with | true => _ | false => _)
            split at hs
            · rename_i e
              obtain ⟨e2, hs⟩ := none_elim hs; cases hs
              rw [e]; dsimp only
              refine follows_same (c + 1) w rfl ((ite_eq_left e2).trans rfl)
            · rename_i e
              cases hs; rw [e]; exact follows_same (c + 1) w rfl rfl
          | bltu a b off =>
            dsimp only at hs ⊢
            change Follows ps y x g h (match BitVec.ult (s3%RegFile32.get (s3%S3FastState.regs g) a)
              (s3%RegFile32.get (s3%S3FastState.regs g) b) with | true => _ | false => _)
            split at hs
            · rename_i e
              obtain ⟨e2, hs⟩ := none_elim hs; cases hs
              rw [e]; dsimp only
              refine follows_same (c + 1) w rfl ((ite_eq_left e2).trans rfl)
            · rename_i e
              cases hs; rw [e]; exact follows_same (c + 1) w rfl rfl
          | jal rd off =>
            obtain ⟨e2, hs⟩ := none_elim hs; cases hs
            exact follows_same (c + 1) w rfl ((ite_eq_left e2).trans rfl)
          | jalr rd a imm =>
            obtain ⟨e2, hs⟩ := none_elim hs; cases hs
            exact follows_same (c + 1) w rfl ((ite_eq_left e2).trans rfl)
          | ld rd a imm =>
            dsimp only at hs ⊢
            unfold_s3 s3StepLd at hs
            unfold_s3 s3StepLd
            obtain ⟨e2, hs⟩ := none_elim hs; cases hs
            exact follows_same (c + 1) w rfl ((ite_eq_left e2).trans rfl)
          | sd a b imm =>
            dsimp only at hs ⊢
            unfold_s3 s3StepSd at hs
            unfold_s3 s3StepSd
            obtain ⟨e2, hs⟩ := none_elim hs; cases hs
            refine follows_same (c + 1) w rfl ((ite_eq_left e2).trans ?_)
            have hPg := ((Bool.or_eq_true _ _).mp ((Bool.and_eq_true _ _).mp e2).2).resolve_left fun e => hL (eq_of_beq e)
            have hPg := eq_of_beq hPg
            exact congrArg some (Eq.mpr (s3%S3FastState.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                set_vault ps (s3%S3FastState.pages g) _ (fun p => s3%pageWriteU64 p _ _) hPg, rfl, rfl, rfl, rfl⟩)
          | sb a b imm =>
            dsimp only at hs ⊢
            unfold_s3 s3StepSb at hs
            unfold_s3 s3StepSb
            dsimp only at hs ⊢
            change Follows ps y x g h (match s3%RegFile32.get (s3%S3FastState.regs g) a + imm.signExtend 64 == UART0_BASE with
              | true => _ | false => _)
            split at hs
            · rename_i e
              cases hs; rw [e]
              exact ⟨c + 1, w, _, rfl, rfl⟩
            · rename_i e
              obtain ⟨e2, hs⟩ := none_elim hs; cases hs
              rw [e]; dsimp only
              exact follows_same (c + 1) w rfl ((ite_eq_left e2).trans rfl)
          | csrrw rd a csr =>
            dsimp only at hs ⊢
            unfold_s3 s3StepCsrrw at hs
            unfold_s3 s3StepCsrrw
            obtain ⟨e2, hs⟩ := none_elim hs
            dsimp only at hs ⊢
            rw [ite_eq_left e2]
            have hL' : (s3%S3FastState.pmpcfg0 g == 0#64) = false := beq_false_of_ne hL
            split at hs <;>
              first
              | cases hs; exact follows_same (c + 1) w rfl rfl
              | (simp only [hL', Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs; cases hs)
              | cases hs
          | csrrs rd a csr =>
            dsimp only at hs ⊢
            obtain ⟨e2, hs⟩ := none_elim hs
            rw [ite_eq_left e2]
            split at hs
            · rename_i e; cases hs
              exact follows_same (c + 1) w rfl ((ite_eq_left e).trans rfl)
            · rename_i e
              rw [ite_eq_right e]
              split at hs
              · rename_i e; cases hs
                exact follows_same (c + 1) w rfl ((ite_eq_left e).trans rfl)
              · rename_i e
                rw [ite_eq_right e]
                obtain ⟨e3, hs⟩ := none_elim hs; cases hs
                exact follows_same (c + 1) w rfl ((ite_eq_left e3).trans rfl)
          | csrrc rd a csr =>
            obtain ⟨e2, hs⟩ := none_elim hs; cases hs
            exact follows_same (c + 1) w rfl ((ite_eq_left e2).trans rfl)
          | wfi => cases hs; exact follows_same (c + 1) w rfl rfl

private theorem get_set_1 (ps : Pages) (p : Nat → BitVec 8) (q : Nat) (hq : q < 16) (h1 : q ≠ 1) :
    s3%Stage3Pages.get (s3%Stage3Pages.set ps 1 p) q = s3%Stage3Pages.get ps q := by
  match q, hq with
  | 0, _ => rfl
  | 1, _ => exact absurd rfl h1
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | n + 16, h => exact absurd h (by omega)

/-- With the same Vault page, two memories agree wherever they agreed before. -/
private theorem mem_set_1 {ps ps' : Pages} (p : Nat → BitVec 8) {a : BitVec 64} (ha : inDram a = true)
    (h : s3%mkPageMem ps a = s3%mkPageMem ps' a) :
    s3%mkPageMem (s3%Stage3Pages.set ps 1 p) a = s3%mkPageMem (s3%Stage3Pages.set ps' 1 p) a := by
  have hb : 0x80000000 ≤ a.toNat ∧ a.toNat < 0x80010000 := by
    rw [show inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) from rfl] at ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def] at ha
    exact ⟨ha.1, ha.2⟩
  have hR := s3%s3_inPageRange_of_bounds a hb.1 hb.2
  unfold_s3 mkPageMem at h
  unfold_s3 mkPageMem
  simp only [hR, ↓reduceIte] at h ⊢
  by_cases h1 : (a.toNat - 0x80000000) / 4096 = 1
  · rw [h1]; rfl
  · rw [get_set_1 _ _ _ (by omega) h1, get_set_1 _ _ _ (by omega) h1]; exact h

/-- Only the first 4096 bytes of the function for the Vault page matter. -/
private theorem mem_page_1 {ps : Pages} {p : Nat → BitVec 8} (h : ∀ off, off < 4096 → p off = s3%Stage3Pages.get ps 1 off) :
    s3%mkPageMem (s3%Stage3Pages.set ps 1 p) = s3%mkPageMem ps := by
  funext a
  unfold_s3 mkPageMem
  split
  · rename_i hR
    have hb := (s3%s3_inPageRange_iff a).mp hR
    by_cases h1 : (a.toNat - 0x80000000) / 4096 = 1
    · rw [h1]; exact h _ (Nat.mod_lt _ (by decide))
    · rw [get_set_1 _ _ _ (by omega) h1]
  · rfl

private theorem vault_page {off : Nat} (ho : off < 4096) :
    inDram (BitVec.ofNat 64 (0x80000000 + 4096 * 1 + off)) = true ∧
    Dom.A.own (BitVec.ofNat 64 (0x80000000 + 4096 * 1 + off)) = false ∧
    Dom.B.own (BitVec.ofNat 64 (0x80000000 + 4096 * 1 + off)) = false := by
  have ht : (BitVec.ofNat 64 (0x80000000 + 4096 * 1 + off)).toNat = 0x80001000 + off := by
    rw [BitVec.toNat_ofNat]; omega
  generalize BitVec.ofNat 64 (0x80000000 + 4096 * 1 + off) = a at ht ⊢
  have hlo : ∀ (p q : BitVec 64), 0x80002000 ≤ p.toNat → (decide (p ≤ a) && decide (a ≤ q)) = false := by
    intro p q hp
    rw [Bool.and_eq_false_iff]; left
    rw [decide_eq_false_iff_not, BitVec.le_def]; omega
  refine ⟨?_, (Bool.or_eq_false_iff).mpr ⟨hlo _ _ (by decide), hlo _ _ (by decide)⟩,
    (Bool.or_eq_false_iff).mpr ⟨hlo _ _ (by decide), hlo _ _ (by decide)⟩⟩
  change (decide (0x80000000#64 ≤ a) && decide (a < 0x80010000#64)) = true
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, ht]
  exact ⟨Nat.le_trans (by decide) (Nat.le_add_right _ _), Nat.lt_of_lt_of_le (Nat.add_lt_add_left ho _) (by decide)⟩

/-- What `tweak` changes is what `Same` allows. -/
private theorem same_tweak {hid : BitVec 64 → Bool} {ps ps' : Pages} {u v z : List (BitVec 8)} {c w : Nat} {x : Stage3Aux} {g : FS}
    (hm : ∀ a, inDram a = true → hid a = false → s3%mkPageMem ps a = s3%mkPageMem ps' a)
    (hf : s3%S3FastState.pages g = s3%Stage3Pages.set ps 1 (s3%Stage3Pages.p1 (s3%S3FastState.pages g)))
    (hu : s3%S3FastState.uartTx g = u ++ z) : Same hid u v (toM g) (toM (tweak ps' (v ++ z) c w x g)) := by
  refine ⟨rfl, rfl, fun a ha hh => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨z, hu, rfl⟩⟩
  change s3%mkPageMem (s3%S3FastState.pages g) a = s3%mkPageMem (s3%Stage3Pages.set ps' 1 _) a
  rw [hf]
  exact mem_set_1 _ ha (hm a ha hh)

/-- Every path of at most `n` steps from `a` ends at an `mret` or `wfi`, and the abstract run covers it. -/
private def covered : Nat → s3%S3Abs → Bool
  | 0, _ => false
  | n + 1, a =>
    if s3%WordTree.get s3%s3RomTree (s3%S3Abs.pcIdx a) == some encMret then true
    else if s3%WordTree.get s3%s3RomTree (s3%S3Abs.pcIdx a) == some encWfi then true
    else match s3%s3AbsStep [] a with
      | none => false
      | some l => l.all (covered n)

private theorem wfi_step (g : FS) (hh : s3%S3FastState.halted g = false)
    (hw : s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx g) = some encWfi) :
    ∃ h, s3%s3FastStep g = some h ∧ (toM h).halted = true := by
  unfold_s3 s3FastStep
  rw [hh]; dsimp only
  unfold_s3 s3FastStepActive
  rw [hw]
  exact ⟨_, rfl, rfl⟩

private theorem no_facts {env : Option (BitVec 5) → BitVec 64} :
    ∀ p ∈ ([] : List (BitVec 5 × BitVec 64)), env (some p.1) ≠ p.2 := fun _ hp => nomatch hp

private theorem run_same {hid : BitVec 64 → Bool} {env : Option (BitVec 5) → BitVec 64} {ps ps' : Pages} {u v : List (BitVec 8)}
    {u0 : List (BitVec 8)}
    (hm : ∀ a, inDram a = true → hid a = false → s3%mkPageMem ps a = s3%mkPageMem ps' a)
    (h0 : s3%Stage3Pages.p0 ps = s3%fastRomPage s3%s3RomTree) (h0' : s3%Stage3Pages.p0 ps' = s3%fastRomPage s3%s3RomTree) :
    ∀ (n : Nat) (a : s3%S3Abs) (g : FS) (z : List (BitVec 8)) (c w : Nat) (x : Stage3Aux), s3%S3Rel env ps u0 a g → covered n a = true →
      s3%S3FastState.uartTx g = u ++ z → ∀ k,
      (∀ j, j < k → (runStage3 j (toM g)).privMode = PRIV_M ∧ (runStage3 j (toM g)).halted = false) →
      Same hid u v (runStage3 k (toM g)) (runStage3 k (toM (tweak ps' (v ++ z) c w x g))) := by
  intro n
  induction n with
  | zero => intro a g z c w x _ hc; cases hc
  | succ n ih =>
    intro a g z c w x hR hc hu k hk
    have hf := s3%S3Rel.frame hR
    have hPc := s3%S3Rel.pc hR
    have hHalt := s3%S3Rel.halted hR
    have hMs := s3%S3Rel.mstat hR
    have hPmp := s3%S3Rel.pmp hR
    have hInv : s3%S3FastInv g := ⟨by rw [hf]; exact h0, Or.inr hPmp, by rw [hMs]; decide⟩
    have hInv' : s3%S3FastInv (tweak ps' (v ++ z) c w x g) := ⟨h0', Or.inr hPmp, hInv.2.2⟩
    have hL : s3%S3FastState.pmpcfg0 g ≠ 0#64 := by
      rw [show s3%S3FastState.pmpcfg0 g = STAGE3_PMPCFG0 from hPmp.1]; decide
    cases k with
    | zero => exact same_tweak hm hf hu
    | succ k =>
      unfold runStage3
      unfold covered at hc
      -- a step of the evaluator, for both machines
      have key : ∀ h, s3%s3FastStep g = some h → ∃ c' w' z', s3%S3FastState.uartTx h = u ++ z' ∧
          stepStage3 (toM g) = toM h ∧ stepStage3 (toM (tweak ps' (v ++ z) c w x g)) = toM (tweak ps' (v ++ z') c' w' x h) := by
        intro h hs
        obtain ⟨c', w', z', e1, e2⟩ := step_tweak ps' (v ++ z) c w x g h hL hs
        refine ⟨c', w', z ++ z', by rw [e1, hu, List.append_assoc], (s3%s3FastStep_refines g h hInv hs).1, ?_⟩
        rw [← List.append_assoc]
        exact (s3%s3FastStep_refines _ _ hInv' e2).1
      split at hc
      · rename_i hM
        have hw := (congrArg _ hPc).trans (eq_of_beq hM)
        have e1 := s3%s3Fast_mret_general g hHalt hInv hw hMs
        have e2 := s3%s3Fast_mret_general (tweak ps' (v ++ z) c w x g) hHalt hInv' hw hMs
        cases k with
        | succ k =>
          have := (hk 1 (by omega)).1
          rw [show runStage3 1 (toM g) = stepStage3 (toM g) from rfl, e1] at this
          cases this
        | zero =>
          have S : Same hid u v (toM g) (toM (tweak ps' (v ++ z) c w x g)) := same_tweak hm hf hu
          unfold runStage3
          rw [e1, e2]
          exact { S with pc := rfl, priv := rfl, mstatus := rfl }
      · split at hc
        · rename_i hM
          have hw := (congrArg _ hPc).trans (eq_of_beq hM)
          obtain ⟨h, hs, hh⟩ := wfi_step g hHalt hw
          obtain ⟨c', w', z', e0, e1, e2⟩ := key h hs
          cases k with
          | succ k =>
            have := (hk 1 (by omega)).2
            rw [show runStage3 1 (toM g) = stepStage3 (toM g) from rfl, e1, hh] at this
            cases this
          | zero =>
            unfold runStage3
            rw [e1, e2]
            have hp : s3%S3FastState.pages h = s3%S3FastState.pages g := by
              have := hs
              unfold_s3 s3FastStep at this
              rw [hHalt] at this; dsimp only at this
              unfold_s3 s3FastStepActive at this
              rw [hw] at this
              cases this; rfl
            exact same_tweak hm (by rw [hp]; exact hf) e0
        · split at hc
          · cases hc
          · rename_i l hl
            obtain ⟨b, hb, h, hs, hR'⟩ := s3%s3AbsStep_sound no_facts hR hl
            obtain ⟨c', w', z', e0, e1, e2⟩ := key h hs
            rw [e1, e2]
            refine ih b h z' c' w' x hR' (List.all_eq_true.mp hc b hb) e0 k fun j hj => ?_
            have := hk (j + 1) (by omega)
            unfold runStage3 at this
            rwa [e1] at this

/-- The abstract state at the entry of the handler, with nothing known about the registers. -/
private def entry (satp cause : BitVec 64) : s3%S3Abs :=
  s3%S3Abs.mk 82 (fun r => if r == 0#5 then s3%S3AV.const 0#64 else s3%S3AV.sym (some r) 0#64) none cause satp [] []

set_option maxRecDepth 32768 in
private theorem covered_all : ([SATP_DOMA, SATP_DOMB].all fun s => userCauses.all fun c => covered 130 (entry s c)) = true := by
  decide +kernel

private theorem ofState_eq {d : Dom} {st : Stage3State} (h : TrapState d st) (hr : stage3RomLoaded st.mem) :
    toM (s3%s3OfState st) = st := by
  have h1 := h.pc
  have h2 := h.priv
  have h3 := h.running.2
  have h4 : s3%RegFile32.get (s3%RegFile32.ofFun st.regs) = st.regs := s3%RegFile32.get_ofFun _ h.x0
  have h5 := s3%mkPageMem_s3PagesOf st.mem hr
  unfold toM
  unfold_s3 s3OfState
  unfold_s3 S3FastState.toStage3State
  dsimp only
  rw [h4, h5, show MROM_BASE + BitVec.ofNat 64 (4 * 82) = 0x80000148#64 by decide, ← h1, ← h2, ← h3]

private theorem rel_entry {d : Dom} {st : Stage3State} (h : TrapState d st) :
    s3%S3Rel (s3%s3Env st) (s3%s3PagesOf st.mem) st.uartTx (entry d.satp st.mcause) (s3%s3OfState st) := by
  refine s3%S3Rel.mk rfl rfl (fun r => ?_) rfl rfl h.satp rfl rfl (List.append_nil _).symm h.running.1 h.mstatus h.pmp
  change s3%S3AV.den _ (if r == 0#5 then _ else _) (s3%RegFile32.get (s3%RegFile32.ofFun st.regs) r)
  rw [s3%RegFile32.get_ofFun _ h.x0]
  split
  · rename_i hr; rw [eq_of_beq hr]; exact h.x0
  · exact (BitVec.add_zero _).symm

private theorem writeByte_far {m : BitVec 64 → BitVec 8} {p a : BitVec 64} {b : BitVec 8} (h : a ≠ p) : writeByte m p b a = m a := by
  unfold writeByte
  exact ite_eq_right (by simpa using h)

private theorem writeU64_far {m : BitVec 64 → BitVec 8} {p a v : BitVec 64} (hp : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80010000)
    (ha : a.toNat < 0x80001000) : writeU64 m p v a = m a := by
  have k : ∀ i : Nat, i < 8 → a ≠ p + BitVec.ofNat 64 i := by
    intro i hi e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  unfold writeU64
  rw [writeByte_far (k 7 (by decide)), writeByte_far (k 6 (by decide)), writeByte_far (k 5 (by decide)),
    writeByte_far (k 4 (by decide)), writeByte_far (k 3 (by decide)), writeByte_far (k 2 (by decide)),
    writeByte_far (k 1 (by decide)), writeByte_far (by have := k 0 (by decide); rwa [BitVec.add_zero] at this)]

private theorem bootMem_low {a : BitVec 64} (ha : a.toNat < 0x80001000) : bootMem a = resetMem a := by
  unfold bootMem
  have hd : ∀ p : BitVec 64, (decide (0x80001000 ≤ p.toNat) && decide (p.toNat < 0x80010000)) = true →
      0x80001000 ≤ p.toNat ∧ p.toNat < 0x80010000 := fun p h => by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  rw [writeU64_far (hd _ rfl) ha, writeU64_far (hd _ rfl) ha, writeU64_far (hd _ rfl) ha, writeU64_far (hd _ rfl) ha,
    writeU64_far (hd _ rfl) ha, writeU64_far (hd _ rfl) ha, writeU64_far (hd _ rfl) ha, writeU64_far (hd _ rfl) ha,
    writeU64_far (hd _ rfl) ha, writeU64_far (hd _ rfl) ha, writeU64_far (hd _ rfl) ha]
  exact writeByte_far fun e => by
    rw [e] at ha; exact absurd ha (by decide)

/-- The kernel's code is still in its page. -/
private theorem romOf {d : Dom} {st : Stage3State} (h : KernelOk d st) : stage3RomLoaded st.mem := by
  intro off ho
  have ht : (BitVec.ofNat 64 (0x80000000 + off)).toNat = 0x80000000 + off := by
    rw [BitVec.toNat_ofNat]; omega
  generalize BitVec.ofNat 64 (0x80000000 + off) = a at ht ⊢
  have hlo : ∀ (p q : BitVec 64), 0x80001000 ≤ p.toNat → (decide (p ≤ a) && decide (a ≤ q)) = false := by
    intro p q hp
    rw [Bool.and_eq_false_iff]; left
    rw [decide_eq_false_iff_not, BitVec.le_def]; omega
  rw [h.mem a ?_ ?_ ?_ (hlo _ _ (by decide)), bootMem_low (by omega)]
  · rfl
  · change (decide (0x80000000#64 ≤ a) && decide (a < 0x80010000#64)) = true
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, ht]
    exact ⟨Nat.le_add_right _ _, Nat.lt_of_lt_of_le (Nat.add_lt_add_left ho _) (by decide)⟩
  · exact (Bool.or_eq_false_iff).mpr ⟨hlo _ _ (by decide), hlo _ _ (by decide)⟩
  · exact (Bool.or_eq_false_iff).mpr ⟨hlo _ _ (by decide), hlo _ _ (by decide)⟩

/-- **The kernel never reads the memory of a program.** -/
theorem handlerSame : HandlerSame := by
  intro d hid u v s t n hHid hs ht hST hn k hk
  have rs := romOf hs.toKernelOk
  have rt := romOf ht.toKernelOk
  obtain ⟨z, uz, vz⟩ := hST.uart
  have es := ofState_eq hs rs
  have hc : covered 130 (entry d.satp s.mcause) = true := by
    have := List.all_eq_true.mp covered_all d.satp (by cases d <;> simp [Dom.satp])
    exact List.all_eq_true.mp this _ hs.cause
  have tw : toM (tweak (s3%s3PagesOf t.mem) (v ++ z) t.mcycle t.mmuWalks t.aux (s3%s3OfState s)) = t := by
    have hm : s3%mkPageMem (s3%Stage3Pages.set (s3%s3PagesOf t.mem) 1 (s3%s3RestPage s.mem 1)) = t.mem := by
      refine (mem_page_1 fun off ho => ?_).trans (s3%mkPageMem_s3PagesOf _ rt)
      change s.mem (BitVec.ofNat 64 (0x80000000 + 4096 * 1 + off)) = t.mem (BitVec.ofNat 64 (0x80000000 + 4096 * 1 + off))
      obtain ⟨h1, h2, h3⟩ := vault_page ho
      refine hST.mem _ h1 ?_
      cases hh : hid (BitVec.ofNat 64 (0x80000000 + 4096 * 1 + off)) with
      | false => rfl
      | true => rcases hHid _ hh with e | e <;> simp [h2, h3] at e
    have hr : s3%RegFile32.get (s3%RegFile32.ofFun s.regs) = s.regs := s3%RegFile32.get_ofFun _ hs.x0
    have e1 := ht.pc
    have e2 := ht.priv
    have e3 := ht.running.2
    obtain ⟨_, a1, _, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, _, a17, _, _⟩ := hST
    cases t
    exact (Stage3State.mk.injEq ..).mpr ⟨e1.symm, hr.trans a1, hm, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
      a16, rfl, rfl, e2.symm, vz.symm, a17, e3.symm, rfl⟩
  have := run_same (hid := hid) (u := u) (v := v) (ps := s3%s3PagesOf s.mem) (ps' := s3%s3PagesOf t.mem)
    (fun a ha hh => by rw [s3%mkPageMem_s3PagesOf _ rs, s3%mkPageMem_s3PagesOf _ rt]; exact hST.mem a ha hh)
    rfl rfl 130 _ _ z t.mcycle t.mmuWalks t.aux (rel_entry hs) hc uz k
    (fun j hj => by rw [es]; exact ⟨hn.mode j (by omega), hn.live j (by omega)⟩)
  rwa [tw, es] at this

end PhysProofOS.Isolation
