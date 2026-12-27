import PhysProofOS.IsolationDefs

/-!
# PhysProofOS.IsolationHandler — what the kernel does after every exception of a program

`Stage3Sv39Ipc` describes the end of every system call with an abstract run of the kernel. Here the same abstract run is used
for every exception that user mode can raise, and it is followed through all the steps in between.
-/

namespace PhysProofOS.Isolation

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc

/-! ### Names -/

abbrev HFast := s3%S3FastState
abbrev HAbs := s3%S3Abs
abbrev HAV := s3%S3AV

private def pn (s : Lean.Name) : Lean.Name :=
  .num (`_private ++ `PhysProofOS.Stage3Sv39Ipc) 0 ++ `PhysProofOS.Stage3Sv39Ipc ++ s

local macro "unfold_s3 " f:ident : tactic => do `(tactic| unfold $(Lean.mkIdent (pn f.getId)))
local macro "unfold_s3 " f:ident " at " h:ident : tactic => do `(tactic| unfold $(Lean.mkIdent (pn f.getId)) at $h:ident)

/-! ### `mtvec` -/

/-- The instruction at a place of the ROM does not write `mtvec`. -/
def keepsMtvec (idx : Nat) : Bool :=
  match s3%WordTree.get s3%s3RomTree idx with
  | none => true
  | some w =>
    match decodeStage3 w with
    | .base (.csrrw _ _ csr) => csr != CSR_MTVEC
    | _ => true

theorem fastStep_mtvec {f f' : HFast} (h : s3%s3FastStep f = some f') (hT : keepsMtvec (s3%S3FastState.pcIdx f) = true) :
    s3%S3FastState.mtvec f' = s3%S3FastState.mtvec f := by
  unfold keepsMtvec at hT
  unfold_s3 s3FastStep at h
  split at h
  · cases h; rfl
  · unfold_s3 s3FastStepActive at h
    split at h
    · cases h
    · rename_i w hw
      rw [hw] at hT
      dsimp only at h hT
      rw [s3%s3Decode_eq] at h
      split at h
      · cases h; rfl
      · split at h
        · cases h
        · cases h; rfl
        · split at h
          · rcases s3%if_none_elim h with ⟨_, hEq⟩; cases hEq; rfl
          · cases h; rfl
        · split at h
          · rcases s3%if_none_elim h with ⟨_, hEq⟩; cases hEq; rfl
          · cases h; rfl
        · rcases s3%if_none_elim h with ⟨_, hEq⟩; cases hEq; rfl
        · rcases s3%if_none_elim h with ⟨_, hEq⟩; cases hEq; rfl
        · unfold_s3 s3StepLd at h
          rcases s3%if_none_elim h with ⟨_, hEq⟩; cases hEq; rfl
        · unfold_s3 s3StepSd at h
          rcases s3%if_none_elim h with ⟨_, hEq⟩; cases hEq; rfl
        · unfold_s3 s3StepSb at h
          dsimp only at h
          split at h
          · cases h; rfl
          · rcases s3%if_none_elim h with ⟨_, hEq⟩; cases hEq; rfl
        · rename_i rd rs1 csr hOp
          have hI := s3%s3ClassifyMOp_eq _ _ hOp
          have hC : (csr != CSR_MTVEC) = true := by
            rw [hI] at hT; exact hT
          unfold_s3 s3StepCsrrw at h
          rcases s3%if_none_elim h with ⟨_, h⟩
          dsimp only at h
          split at h
          · cases h
          · cases h; rfl
          · rename_i hd
            have := s3%s3ClassifyCsrrw_eq _ _ hd
            rw [this] at hC; cases hC
          · cases h; rfl
          all_goals (rcases s3%if_none_elim h with ⟨_, hEq⟩; cases hEq; rfl)
        · rcases s3%if_none_elim h with ⟨_, h⟩
          rcases s3%if_some_elim h with ⟨_, hEq⟩ | ⟨_, h⟩
          · cases hEq; rfl
          · rcases s3%if_some_elim h with ⟨_, hEq⟩ | ⟨_, h⟩
            · cases hEq; rfl
            · rcases s3%if_none_elim h with ⟨_, hEq⟩; cases hEq; rfl
        · rcases s3%if_none_elim h with ⟨_, hEq⟩; cases hEq; rfl
        · cases h; rfl

/-! ### The abstract run, with a check of every state -/

/-- The run ends at an `mret` or a `wfi`. -/
def hEnd (idx : Nat) : Bool :=
  s3%WordTree.get s3%s3RomTree idx == some encMret || s3%WordTree.get s3%s3RomTree idx == some encWfi

/-- `s3AbsRun`, which also stops at a `wfi` and requires `ok` of every state. -/
def hRun (ok : HAbs → Bool) (ne : List (BitVec 5 × BitVec 64)) : Nat → HAbs → Option (List HAbs)
  | n, a =>
    if !(ok a && keepsMtvec (s3%S3Abs.pcIdx a)) then none
    else if hEnd (s3%S3Abs.pcIdx a) then some [a]
    else
      match n with
      | 0 => none
      | n + 1 =>
        match s3%s3AbsStep ne a with
        | some [b] => hRun ok ne n b
        | some [b, c] =>
          match hRun ok ne n b, hRun ok ne n c with
          | some l, some m => some (l ++ m)
          | _, _ => none
        | _ => none

/-- The machine state `g` is covered by an abstract state that passed the check. -/
def HCover (ok : HAbs → Bool) (env : Option (BitVec 5) → BitVec 64) (ps : s3%Stage3Pages) (u0 : List (BitVec 8))
    (tv : BitVec 64) (g : HFast) : Prop :=
  ∃ a, ok a = true ∧ s3%S3Rel env ps u0 a g ∧ s3%S3FastState.mtvec g = tv

theorem hRun_sound {ok : HAbs → Bool} {env : Option (BitVec 5) → BitVec 64} {ne : List (BitVec 5 × BitVec 64)}
    (hne : ∀ p ∈ ne, env (some p.1) ≠ p.2) {ps : s3%Stage3Pages} {u0 : List (BitVec 8)} {tv : BitVec 64} :
    ∀ (n : Nat) (a : HAbs) (g : HFast) (l : List HAbs), s3%S3Rel env ps u0 a g → s3%S3FastState.mtvec g = tv →
      hRun ok ne n a = some l →
      ∃ k, k ≤ n ∧ ∃ b ∈ l, ∃ g', s3%s3FastRun k g = some g' ∧ hEnd (s3%S3Abs.pcIdx b) = true ∧ ok b = true ∧
        s3%S3Rel env ps u0 b g' ∧ s3%S3FastState.mtvec g' = tv ∧
        ∀ j, j ≤ k → ∃ x, s3%s3FastRun j g = some x ∧ HCover ok env ps u0 tv x := by
  intro n
  induction n with
  | zero =>
    intro a g l hR hv h
    unfold hRun at h
    split at h
    · cases h
    · rename_i hO
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hO
      split at h
      · rename_i hM; cases h
        exact ⟨0, Nat.le_refl _, a, List.mem_singleton.mpr rfl, g, rfl, hM, hO.1, hR, hv,
          fun j hj => by cases Nat.le_zero.mp hj; exact ⟨g, rfl, a, hO.1, hR, hv⟩⟩
      · cases h
  | succ n ih =>
    intro a g l hR hv h
    unfold hRun at h
    split at h
    · cases h
    · rename_i hO
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hO
      split at h
      · rename_i hM; cases h
        exact ⟨0, Nat.zero_le _, a, List.mem_singleton.mpr rfl, g, rfl, hM, hO.1, hR, hv,
          fun j hj => by cases Nat.le_zero.mp hj; exact ⟨g, rfl, a, hO.1, hR, hv⟩⟩
      · dsimp only at h
        have hTv : ∀ g', s3%s3FastStep g = some g' → s3%S3FastState.mtvec g' = tv := fun g' hg =>
          (fastStep_mtvec hg (by rw [s3%S3Rel.pc hR]; exact hO.2)).trans hv
        have glue : ∀ (b' : HAbs) (g' : HFast) (l' : List HAbs), s3%s3FastStep g = some g' → s3%S3Rel env ps u0 b' g' →
            hRun ok ne n b' = some l' → (∀ y ∈ l', y ∈ l) →
            ∃ k, k ≤ n + 1 ∧ ∃ b ∈ l, ∃ g', s3%s3FastRun k g = some g' ∧ hEnd (s3%S3Abs.pcIdx b) = true ∧ ok b = true ∧
              s3%S3Rel env ps u0 b g' ∧ s3%S3FastState.mtvec g' = tv ∧
              ∀ j, j ≤ k → ∃ x, s3%s3FastRun j g = some x ∧ HCover ok env ps u0 tv x := by
          intro b' g' l' hg hR' hl hSub
          obtain ⟨k, hk, c, hc, g'', hg', hE, hOc, hR'', hv'', hAll⟩ := ih b' g' l' hR' (hTv g' hg) hl
          have hS : ∀ j, s3%s3FastRun (j + 1) g = s3%s3FastRun j g' := by
            intro j
            change (match s3%s3FastStep g with | some f' => s3%s3FastRun j f' | none => none) = _
            rw [hg]
          refine ⟨k + 1, Nat.succ_le_succ hk, c, hSub c hc, g'', (hS k).trans hg', hE, hOc, hR'', hv'', fun j hj => ?_⟩
          cases j with
          | zero => exact ⟨g, rfl, a, hO.1, hR, hv⟩
          | succ j => rw [hS]; exact hAll j (Nat.le_of_succ_le_succ hj)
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

/-! ### Memory -/

/-- The stores of the run go to the mailbox. -/
def storesOk (l : List (Nat × HAV)) : Bool := l.all fun p => p.1 == 0x40 || p.1 == 0x48

theorem stores_miss {env : Option (BitVec 5) → BitVec 64} {p0 : Nat → BitVec 8} :
    ∀ (l : List (Nat × HAV)) (p : Nat → BitVec 8), storesOk l = true → s3%S3StoresRel env p0 l p →
      ∀ k, k < 0x40 ∨ 0x50 ≤ k → p k = p0 k
  | [], p, _, h, k, _ => by rw [show p = p0 from h]
  | (off, a) :: l, p, hO, h, k, hk => by
    obtain ⟨q, v, h1, _, rfl⟩ := h
    simp only [storesOk, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hO
    have ih := stores_miss l q hO.2 h1 k hk
    rw [← ih]
    unfold_s3 pageWriteU64
    have : (off.ble k && k.blt (off + 8)) = false := by
      rw [Bool.and_eq_false_iff]
      rcases hk with hk | hk
      · left; rw [Bool.eq_false_iff]; intro hc; have := Nat.le_of_ble_eq_true hc; omega
      · right; rw [Bool.eq_false_iff]; intro hc; have : k + 1 ≤ off + 8 := Nat.le_of_ble_eq_true hc; omega
    rw [this]; rfl

theorem pages_miss {env : Option (BitVec 5) → BitVec 64} {ps : s3%Stage3Pages} {u0 : List (BitVec 8)} {a : HAbs} {g : HFast}
    (hR : s3%S3Rel env ps u0 a g) (hO : storesOk (s3%S3Abs.stores a) = true) (x : BitVec 64) (hx : inMailbox x = false) :
    s3%mkPageMem (s3%S3FastState.pages g) x = s3%mkPageMem ps x := by
  have h1 := stores_miss _ _ hO (s3%S3Rel.stores hR)
  have hF := s3%S3Rel.frame hR
  generalize s3%Stage3Pages.p1 (s3%S3FastState.pages g) = q at h1 hF
  rw [hF]
  unfold_s3 mkPageMem
  split
  · rename_i hIn
    simp only [Bool.and_eq_true, BitVec.ule, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hIn
    have hb : (x.toNat - 0x80000000) / 4096 < 16 := by omega
    by_cases hp : (x.toNat - 0x80000000) / 4096 = 1
    · rw [hp]
      refine h1 _ ?_
      have : ¬ (0x80001040 ≤ x.toNat ∧ x.toNat ≤ 0x8000104F) := by
        intro hc
        have : inMailbox x = true := by
          simp only [inMailbox, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]; omega
        rw [this] at hx; cases hx
      omega
    · generalize (x.toNat - 0x80000000) / 4096 = pg at hb hp
      match pg, hb with
      | 0, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
      | 1, _ => exact absurd rfl hp
      | n + 16, h => exact absurd h (by omega)
  · rfl

theorem pages_same {env : Option (BitVec 5) → BitVec 64} {ps : s3%Stage3Pages} {u0 : List (BitVec 8)} {a : HAbs} {g : HFast}
    (hR : s3%S3Rel env ps u0 a g) (hO : (s3%S3Abs.stores a).isEmpty = true) : s3%S3FastState.pages g = ps := by
  have h1 := s3%S3Rel.stores hR
  have hF := s3%S3Rel.frame hR
  rw [List.isEmpty_iff.mp hO] at h1
  have h2 : s3%Stage3Pages.p1 (s3%S3FastState.pages g) = s3%Stage3Pages.p1 ps := h1
  rw [hF, h2]

theorem writeU64_miss (m : BitVec 64 → BitVec 8) (p v a : BitVec 64) (hp : p.toNat + 8 ≤ 2 ^ 64)
    (h : a.toNat < p.toNat ∨ p.toNat + 8 ≤ a.toNat) : writeU64 m p v a = m a := by
  have key : ∀ i : BitVec 64, i.toNat < 8 → (a == p + i) = false := by
    intro i hi
    rw [beq_eq_false_iff_ne]; intro hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_add] at this
    omega
  have k0 : (a == p) = false := by rw [beq_eq_false_iff_ne]; intro hc; rw [hc] at h; omega
  unfold writeU64 writeByte
  simp only [k0, key 1#64 (by decide), key 2#64 (by decide), key 3#64 (by decide), key 4#64 (by decide), key 5#64 (by decide),
    key 6#64 (by decide), key 7#64 (by decide), Bool.false_eq_true, ↓reduceIte]

/-- The boot does not change the code of the kernel. -/
theorem bootMem_code (a : BitVec 64) (h : inKernelCode a = true) : bootMem a = resetMem a := by
  simp only [inKernelCode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
  have hc : (a == STAGE3_VAULT_CANARY_ADDR) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; exact absurd h.2 (by decide)
  have hlt : a.toNat < 0x80001000 := by omega
  unfold bootMem
  repeat rw [writeU64_miss _ _ _ _ (by decide) (Or.inl (Nat.lt_of_lt_of_le hlt (by decide)))]
  unfold writeByte; rw [hc]; rfl

theorem KernelOk.rom {d : Dom} {st : Stage3State} (h : KernelOk d st) : stage3RomLoaded st.mem := by
  intro off hOff
  generalize hx : BitVec.ofNat 64 (0x80000000 + off) = a
  have ha : a.toNat = 0x80000000 + off := by rw [← hx, BitVec.toNat_ofNat]; omega
  have hk : inKernelCode a = true := by
    simp only [inKernelCode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]; omega
  rw [h.mem a, bootMem_code a hk]
  · rfl
  · show ((0x80000000#64 ≤ a && a < 0x80010000#64 : Bool)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]; omega
  · simp only [Dom.own, Dom.code, Dom.data, inDomACode, inDomAData, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  · simp only [Dom.own, Dom.code, Dom.data, inDomBCode, inDomBData, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  · simp only [inMailbox, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega

/-! ### The entry -/

theorem ofState_eq {d : Dom} {st : Stage3State} (h : TrapState d st) :
    s3%S3FastState.toStage3State (s3%s3OfState st) = st := by
  have h1 := h.pc
  have h2 := h.priv
  have h3 := h.running.2
  have h4 : s3%RegFile32.get (s3%RegFile32.ofFun st.regs) = st.regs := s3%RegFile32.get_ofFun _ h.x0
  have h5 := s3%mkPageMem_s3PagesOf st.mem h.rom
  unfold_s3 s3OfState
  unfold_s3 S3FastState.toStage3State
  dsimp only
  rw [h4, h5, show MROM_BASE + BitVec.ofNat 64 (4 * 82) = 0x80000148#64 by decide, ← h1, ← h2, ← h3]

/-- The abstract state at the entry after an exception. -/
def hEntry (cause satp : BitVec 64) (a7 : HAV) : HAbs :=
  s3%S3Abs.mk 82
    (fun r => if r == 0#5 then s3%S3AV.const 0#64 else if r == 17#5 then a7 else s3%S3AV.sym (some r) 0#64)
    none cause satp [] []

theorem hEntry_rel {d : Dom} {st : Stage3State} (h : TrapState d st) (a7 : HAV)
    (h7 : s3%S3AV.den (s3%s3Env st) a7 (st.regs 17#5)) :
    s3%S3Rel (s3%s3Env st) (s3%s3PagesOf st.mem) st.uartTx (hEntry st.mcause st.satp a7) (s3%s3OfState st) := by
  refine s3%S3Rel.mk rfl rfl ?_ rfl rfl rfl rfl rfl (List.append_nil _).symm h.running.1 h.mstatus h.pmp
  intro r
  change s3%S3AV.den _ (if r == 0#5 then _ else if r == 17#5 then a7 else _)
    (s3%RegFile32.get (s3%RegFile32.ofFun st.regs) r)
  rw [s3%RegFile32.get_ofFun _ h.x0]
  split
  · rename_i hr; rw [eq_of_beq hr]; exact h.x0
  · split
    · rename_i hr; rw [eq_of_beq hr]; exact h7
    · exact (BitVec.add_zero _).symm

/-! ### All exceptions, as closed computations -/

/-- What holds in every state of the run. `send` is set for the call that starts `B`. -/
def hOk (satp : BitVec 64) (send : Bool) (a : HAbs) : Bool :=
  storesOk (s3%S3Abs.stores a) && (s3%S3Abs.satp a == satp || (send && s3%S3Abs.satp a == SATP_DOMB))

/-- What holds at the end. -/
def hDone (satp : BitVec 64) (send : Bool) (a : HAbs) : Bool :=
  if send then s3%S3Abs.satp a == SATP_DOMB && s3%WordTree.get s3%s3RomTree (s3%S3Abs.pcIdx a) == some encMret
  else (s3%S3Abs.stores a).isEmpty && s3%S3Abs.satp a == satp

def hAll (ne : List (BitVec 5 × BitVec 64)) (send : Bool) (cause satp : BitVec 64) (a7 : HAV) : Bool :=
  match hRun (hOk satp send) ne 199 (hEntry cause satp a7) with
  | some l => l.all (hDone satp send)
  | none => false

def otherCauses : List (BitVec 64) := userCauses.filter (· != CAUSE_ECALL_U)

theorem all_other : ([SATP_DOMA, SATP_DOMB].all fun satp => otherCauses.all fun c =>
    hAll [] false c satp (s3%S3AV.sym (some 17#5) 0#64)) = true := by decide +kernel

theorem all_send : hAll [] true CAUSE_ECALL_U SATP_DOMA (s3%S3AV.const 3#64) = true := by decide +kernel

theorem all_verify : hAll [] false CAUSE_ECALL_U SATP_DOMB (s3%S3AV.const 4#64) = true := by decide +kernel

theorem all_refuse_A : hAll [(17#5, 3#64)] false CAUSE_ECALL_U SATP_DOMA (s3%S3AV.sym (some 17#5) 0#64) = true := by
  decide +kernel

theorem all_refuse_B : hAll [(17#5, 4#64)] false CAUSE_ECALL_U SATP_DOMB (s3%S3AV.sym (some 17#5) 0#64) = true := by
  decide +kernel

/-! ### From the computations to the machine -/

theorem fastStep_wfi {g : HFast} (hh : s3%S3FastState.halted g = false)
    (hw : s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx g) = some encWfi) :
    ∃ g', s3%s3FastStep g = some g' ∧ s3%S3FastState.halted g' = true ∧ s3%S3FastState.pages g' = s3%S3FastState.pages g ∧
      s3%S3FastState.satp g' = s3%S3FastState.satp g := by
  unfold_s3 s3FastStep
  rw [hh]
  dsimp only
  unfold_s3 s3FastStepActive
  rw [hw]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem handles_of_all {d : Dom} {st : Stage3State} (h : TrapState d st) (ne : List (BitVec 5 × BitVec 64)) (send : Bool)
    (a7 : HAV) (h7 : s3%S3AV.den (s3%s3Env st) a7 (st.regs 17#5)) (hne : ∀ p ∈ ne, st.regs p.1 ≠ p.2)
    (hS : send = true → d = .A ∧ st.mcause = CAUSE_ECALL_U ∧ st.regs 17#5 = SYS_IPC_SEND_MAC)
    (hA : hAll ne send st.mcause st.satp a7 = true) : ∃ n, n ≤ 200 ∧ Handles d st n := by
  unfold hAll at hA
  split at hA
  case h_2 => cases hA
  rename_i l hl
  have hR := hEntry_rel h a7 h7
  obtain ⟨k, hk, b, hb, g, hg, hE, hOb, hRel, hTv, hSt⟩ :=
    hRun_sound (env := s3%s3Env st) (fun p hp => hne p hp) 199 _ _ l hR rfl hl
  have hD := List.all_eq_true.mp hA b hb
  have hInv0 : s3%S3FastInv (s3%s3OfState st) := ⟨rfl, Or.inr h.pmp, by
    change st.mstatus.getLsbD 17 = false; rw [h.mstatus]; decide⟩
  have hInv : s3%S3FastInv g := ⟨by rw [s3%S3Rel.frame hRel]; rfl, Or.inr (s3%S3Rel.pmp hRel), by
    rw [s3%S3Rel.mstat hRel]; decide⟩
  have hMem0 : s3%mkPageMem (s3%s3PagesOf st.mem) = st.mem := s3%mkPageMem_s3PagesOf st.mem h.rom
  -- every state up to the last instruction of the kernel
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
  have hEnd := (s3%s3FastRun_runStage3 k _ g hInv0 hg).1
  rw [ofState_eq h] at hEnd
  have hLast : runStage3 (k + 1) st = stepStage3 (s3%S3FastState.toStage3State g) := by
    rw [s3%runStage3_succ_last, hEnd]
  -- the state after the last instruction
  have hEmpty : (s3%S3Abs.stores b).isEmpty = true → s3%mkPageMem (s3%S3FastState.pages g) = st.mem := fun he => by
    rw [pages_same hRel he]; exact hMem0
  have hSatpG : s3%S3FastState.satp g = s3%S3Abs.satp b := s3%S3Rel.satp hRel
  have hD : (send = false ∧ (s3%S3Abs.stores b).isEmpty = true ∧ s3%S3Abs.satp b = st.satp) ∨
      (send = true ∧ s3%S3Abs.satp b = SATP_DOMB ∧ s3%WordTree.get s3%s3RomTree (s3%S3Abs.pcIdx b) = some encMret) := by
    cases hsd : send
    · rw [hsd] at hD
      simp only [hDone, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hD
      exact Or.inl ⟨rfl, hD⟩
    · rw [hsd] at hD
      simp only [hDone, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hD
      exact Or.inr ⟨rfl, hD⟩
  have finish : (∀ a, inMailbox a = false → (runStage3 (k + 1) st).mem a = st.mem a) →
      ((runStage3 (k + 1) st).satp = st.satp ∨ (send = true ∧ (runStage3 (k + 1) st).satp = SATP_DOMB)) →
      (((runStage3 (k + 1) st).halted = true ∧ (runStage3 (k + 1) st).mem = st.mem ∧ (runStage3 (k + 1) st).satp = d.satp) ∨
        (UserState d (runStage3 (k + 1) st) ∧ (runStage3 (k + 1) st).mem = st.mem) ∨
        (send = true ∧ UserState .B (runStage3 (k + 1) st))) →
      (send = false ∨ (send = true ∧ UserState .B (runStage3 (k + 1) st))) →
      ∃ n, n ≤ 200 ∧ Handles d st n := by
    intro hm hs hd hsend
    have hSatp : ∀ j, j ≤ k + 1 → (runStage3 j st).satp = st.satp ∨ (send = true ∧ (runStage3 j st).satp = SATP_DOMB) := by
      intro j hj
      rcases Nat.lt_or_ge k j with hlt | hge
      · rw [show j = k + 1 by omega]; exact hs
      · exact (hAt j hge).2.2.2
    refine ⟨k + 1, by omega, fun j hj => (hAt j (by omega)).1, fun j hj => (hAt j (by omega)).2.1, fun j hj => ?_, ?_⟩
    · rcases Nat.lt_or_ge k j with hlt | hge
      · rw [show j = k + 1 by omega]; exact hm
      · exact (hAt j hge).2.2.1
    · rcases hsend with hf | ⟨ht, hu⟩
      · have hSatp' : ∀ j, j ≤ k + 1 → (runStage3 j st).satp = d.satp := fun j hj => by
          rcases hSatp j hj with e | ⟨e, _⟩
          · exact e.trans h.satp
          · rw [hf] at e; cases e
        rcases hd with ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, _⟩
        · exact Or.inl ⟨a, b, c, hSatp'⟩
        · exact Or.inr (Or.inl ⟨a, b, hSatp'⟩)
        · rw [hf] at a; cases a
      · obtain ⟨hdA, hc, h17⟩ := hS ht
        refine Or.inr (Or.inr ⟨hdA, hc, h17, hu, fun j hj => ?_⟩)
        rcases hSatp j hj with e | ⟨_, e⟩
        · left; rw [e, h.satp, hdA]; rfl
        · right; exact e
  have hPc : s3%S3FastState.pcIdx g = s3%S3Abs.pcIdx b := s3%S3Rel.pc hRel
  simp only [hOk, Bool.and_eq_true] at hOb
  replace hE : s3%WordTree.get s3%s3RomTree (s3%S3Abs.pcIdx b) = some encMret ∨
      s3%WordTree.get s3%s3RomTree (s3%S3Abs.pcIdx b) = some encWfi := by
    unfold PhysProofOS.Isolation.hEnd at hE
    simpa only [Bool.or_eq_true, beq_iff_eq] using hE
  rcases hE with hMret | hWfi
  · -- back to a program
    have hM := s3%s3Fast_mret_general g (s3%S3Rel.halted hRel) hInv (hPc ▸ hMret) (s3%S3Rel.mstat hRel)
    rw [hM] at hLast
    have hMm : ∀ a, inMailbox a = false → (runStage3 (k + 1) st).mem a = st.mem a := fun a ha => by
      rw [hLast]; exact (pages_miss hRel hOb.1 a ha).trans (congrFun hMem0 a)
    have hUser : ∀ e : Dom, s3%S3Abs.satp b = e.satp → UserState e (runStage3 (k + 1) st) := by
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
    rcases hD with ⟨hsd, he, hs⟩ | ⟨ht, hs, _⟩
    · have hSame : (runStage3 (k + 1) st).mem = st.mem := by rw [hLast]; exact hEmpty he
      have hU := hUser d (hs.trans h.satp)
      exact finish hMm (Or.inl (by rw [hU.satp, h.satp])) (Or.inr (Or.inl ⟨hU, hSame⟩)) (Or.inl hsd)
    · have hU := hUser .B hs
      exact finish hMm (Or.inr ⟨ht, hU.satp⟩) (Or.inr (Or.inr ⟨ht, hU⟩)) (Or.inr ⟨ht, hU⟩)
  · -- the machine stops
    obtain ⟨g', hg', hH, hP, hS'⟩ := fastStep_wfi (s3%S3Rel.halted hRel) (hPc ▸ hWfi)
    have hW := (s3%s3FastStep_refines g g' hInv hg').1
    rw [hW] at hLast
    rcases hD with ⟨hsd, he, hs⟩ | ⟨_, _, hc⟩
    · have hSame : (runStage3 (k + 1) st).mem = st.mem := by
        rw [hLast]; change s3%mkPageMem (s3%S3FastState.pages g') = _; rw [hP]; exact hEmpty he
      have hSt' : (runStage3 (k + 1) st).satp = st.satp := by
        rw [hLast]; exact hS'.trans (hSatpG.trans hs)
      refine finish (fun a _ => congrFun hSame a) (Or.inl hSt') (Or.inl ⟨by rw [hLast]; exact hH, hSame, hSt'.trans h.satp⟩)
        (Or.inl hsd)
    · rw [hWfi] at hc; exact absurd hc (by decide)

theorem handlerRuns : HandlerRuns := by
  intro d st h
  by_cases hc : st.mcause = CAUSE_ECALL_U
  · cases d with
    | A =>
      have hs : st.satp = SATP_DOMA := h.satp
      by_cases h7 : st.regs 17#5 = SYS_IPC_SEND_MAC
      · exact handles_of_all h [] true (s3%S3AV.const 3#64) h7 (fun _ hp => nomatch hp) (fun _ => ⟨rfl, hc, h7⟩)
          (by rw [hc, hs]; exact all_send)
      · exact handles_of_all h [(17#5, 3#64)] false (s3%S3AV.sym (some 17#5) 0#64) (BitVec.add_zero _).symm
          (fun p hp => by cases List.mem_singleton.mp hp; exact h7) (fun hf => nomatch hf)
          (by rw [hc, hs]; exact all_refuse_A)
    | B =>
      have hs : st.satp = SATP_DOMB := h.satp
      by_cases h7 : st.regs 17#5 = SYS_IPC_VERIFY_MAC
      · exact handles_of_all h [] false (s3%S3AV.const 4#64) h7 (fun _ hp => nomatch hp) (fun hf => nomatch hf)
          (by rw [hc, hs]; exact all_verify)
      · exact handles_of_all h [(17#5, 4#64)] false (s3%S3AV.sym (some 17#5) 0#64) (BitVec.add_zero _).symm
          (fun p hp => by cases List.mem_singleton.mp hp; exact h7) (fun hf => nomatch hf)
          (by rw [hc, hs]; exact all_refuse_B)
  · have hmem : st.mcause ∈ otherCauses := List.mem_filter.mpr ⟨h.cause, by rw [bne_iff_ne]; exact hc⟩
    have hsat : st.satp ∈ [SATP_DOMA, SATP_DOMB] := by
      rw [h.satp]; cases d
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    exact handles_of_all h [] false (s3%S3AV.sym (some 17#5) 0#64) (BitVec.add_zero _).symm (fun _ hp => nomatch hp)
      (fun hf => nomatch hf) (List.all_eq_true.mp (List.all_eq_true.mp all_other _ hsat) _ hmem)

end PhysProofOS.Isolation
