import PhysProofOS.IsolationBoot
import PhysProofOS.IsolationHandler
import PhysProofOS.IsolationMmu
import PhysProofOS.Isolation

/-!
# PhysProofOS.IsolationLimits — what one program can still do to the other

`PhysProofOS.Isolation` is about any two programs. The runs here, all of the kernel `bootStage3SuperoptRom` from reset, show that
its statements are not empty and where the independence of the two programs ends.

* `image_loaded`, `programs_run`: the kernel image with any two programs of at most a page each is a memory that the theorems are
  about, and there are programs for which both run and write to their data page.
* `two_starts`: two different programs `A` that send the same message at different times to the same `B`, as in
  `B_learns_only_the_message`.
* `a_stops_b`, `a_loops`: `B` starts only when `A` sends a message. An `A` that stops the machine with an exception, or that loops,
  keeps every `B` from running.
* `message_flows`: `B` can find out something about the message, as it is meant to. So a theorem about what `B` sees needs equal
  messages.
* `mac_exact`, `mac_same_iff`, `mac_two_flips`, `tampered_message_accepted`: the tag is that of the message modulo `2^61 - 1`. If
  bits 0 and 61 of a message differ, the message with both flipped has the same tag, and the kernel confirms it.
* `forged_text`: `A` too can make the kernel send `MMU_`. The text on the UART does not say which program caused it.

Timing is not covered here either.
-/

namespace PhysProofOS.Isolation

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc

/-- The memory at reset with the kernel image and two programs, given as lists of instructions. -/
def image (a b : List (BitVec 32)) : BitVec 64 → BitVec 8 := initStage3Mem bootStage3SuperoptRom a b

private theorem word_none (base a : BitVec 64) (ws : List (BitVec 32)) (hl : ws.length ≤ 1024)
    (h : a.toNat < base.toNat ∨ base.toNat + 4096 ≤ a.toNat) : loadWordListByte base ws a = none := by
  rcases h with h | h
  · exact s3%loadWordListByte_none_of_lt base a ws h
  · exact s3%loadWordListByte_none_of_ge base a ws (by omega) (by omega)

private theorem outside {lo hi a : BitVec 64} (h : (decide (lo ≤ a) && decide (a ≤ hi)) = false) :
    a.toNat < lo.toNat ∨ hi.toNat + 1 ≤ a.toNat := by
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, Nat.not_le] at h
  exact h

/-- The kernel image with any two programs of at most one page each is a memory as the theorems of `Isolation` assume it. -/
theorem image_loaded (a b : List (BitVec 32)) (ha : a.length ≤ 1024) (hb : b.length ≤ 1024) : Loaded (image a b) := by
  intro x _ hA hB
  simp only [Dom.own, Dom.code, Dom.data, Bool.or_eq_false_iff] at hA hB
  have h1 := word_none DOMA_CODE_BASE x a ha (outside hA.1)
  have h2 := word_none DOMB_CODE_BASE x b hb (outside hB.1)
  have h3 := word_none DOMA_CODE_BASE x [] (by decide) (outside hA.1)
  have h4 := word_none DOMB_CODE_BASE x [] (by decide) (outside hB.1)
  unfold image resetMem initStage3Mem
  rw [h1, h2, h3, h4]

/-! ### Computing a run -/

private abbrev Tree := s3%WordTree
private abbrev Pages := s3%Stage3Pages
private abbrev Fast := s3%S3FastState
private abbrev User := s3%S3UState

private def treeOf : List (BitVec 32) → Tree
  | [] => s3%WordTree.empty
  | w :: ws => s3%WordTree.node 1 (s3%WordTree.leaf w) (treeOf ws)

private theorem treeOf_get : ∀ (ws : List (BitVec 32)) (i : Nat), s3%WordTree.get (treeOf ws) i = ws[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ws, i + 1 => by
    show s3%WordTree.get (treeOf ws) (i + 1 - 1) = _
    rw [Nat.add_sub_cancel, treeOf_get ws i]; rfl

private def reset (a b : List (BitVec 32)) : Fast := s3%s3ResetState (s3%s3Pages0 (treeOf a) (treeOf b))
private def booted (a b : List (BitVec 32)) : Pages :=
  s3%s3PagesBoot (s3%fastRomPage (treeOf a)) (s3%fastRomPage (treeOf b)) s3%zeroPage

/-- The boot does not look at the programs. For two given lists `rfl` proves this. -/
private abbrev Boots (a b : List (BitVec 32)) : Prop :=
  s3%s3TRun 81 (reset a b) = some (s3%s3BootState (booted a b))

private theorem run_add (m n : Nat) (st : Stage3State) : runStage3 (m + n) st = runStage3 n (runStage3 m st) := by
  induction m generalizing st with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact ih _

private theorem start_eq (a b : List (BitVec 32)) (ha : a.length ≤ 1024) (hb : b.length ≤ 1024) :
    start (image a b) = s3%S3FastState.toStage3State (reset a b) := by
  have h := s3%initStage3Mem_eq_mkPageMem a b (treeOf a) (treeOf b) (treeOf_get a) (treeOf_get b)
    (by show 0x80002000 + _ ≤ _; omega) (by show 0x80004000 + _ ≤ _; omega)
  exact s3%stage3State_eq_of_check _ _ rfl h

private theorem boot_run {a b : List (BitVec 32)} (ha : a.length ≤ 1024) (hb : b.length ≤ 1024) (h : Boots a b) :
    after 82 (image a b) = s3%S3UState.toStage3State (s3%s3EnterA (booted a b)) ∧
      ∀ k, k ≤ 81 → (after k (image a b)).privMode = PRIV_M := by
  obtain ⟨h1, h2⟩ := s3%s3FastRun_runStage3 81 (reset a b) _ ⟨rfl, Or.inl rfl, by
    change (0x0000000A00001800#64).getLsbD 17 = false; decide⟩ ((s3%s3TRun_eq _ _).symm.trans h)
  unfold after
  rw [start_eq a b ha hb]
  refine ⟨?_, h2⟩
  rw [show 82 = 81 + 1 from rfl, run_add, h1]
  exact s3%s3_enterA_step _ _ _

/-- The state `n` steps after the boot, as the fast evaluator computes it. -/
private def compute (a b : List (BitVec 32)) (n : Nat) : Option s3%S3Probe :=
  s3%s3TProbeRun (treeOf a) (treeOf b) n ([], .inl (s3%s3EnterA (booted a b)))

private theorem user_run {a b : List (BitVec 32)} (ha : a.length ≤ 1024) (hb : b.length ≤ 1024) (h : Boots a b) (n : Nat)
    {ok : Sum User Fast → Bool} (hn : (compute a b n).any (fun r => ok r.2) = true) :
    ∃ r, after (82 + n) (image a b) = s3%s3ProbeState r ∧ ok r = true := by
  unfold compute at hn
  cases hr : s3%s3TProbeRun (treeOf a) (treeOf b) n ([], .inl (s3%s3EnterA (booted a b))) with
  | none => rw [hr] at hn; cases hn
  | some r =>
    rw [hr] at hn
    refine ⟨r.2, ?_, hn⟩
    have hi : s3%S3UInv (treeOf a) (treeOf b) (s3%s3EnterA (booted a b)) := s3%S3UInv.mk rfl rfl
      (s3%s3PtOk_boot (s3%fastRomPage (treeOf a)) (s3%fastRomPage (treeOf b)) s3%zeroPage)
    have h1 := s3%s3ProbeRun_sound (treeOf a) (treeOf b) n (.inl (s3%s3EnterA (booted a b))) [] r
      ⟨hi, rfl⟩ (s3%s3ProbeRun_of_table hr)
    have h2 := (boot_run ha hb h).1
    unfold after at h2 ⊢
    rw [run_add, h2, ← s3%traceStage3Returns_state n _ []]
    exact congrArg Prod.snd h1.1

private theorem halted_run {st : Stage3State} (h : st.halted = true) (n : Nat) : runStage3 n st = st := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold runStage3
    have hs : st.stopped = true := h
    rw [show stepStage3 st = st by unfold stepStage3; simp only [hs, ↓reduceIte]]
    exact ih

/-! ### Both programs run -/

set_option maxRecDepth 32768 in
private theorem boots_demo : Boots domAPayload domBPayload := rfl

private def bothWrote : Sum User Fast → Bool
  | .inl u => s3%S3UState.isDomB u && s3%mkPageMem (s3%S3UState.pages u) 0x80003000#64 == 0xFE#8 &&
      s3%mkPageMem (s3%S3UState.pages u) 0x80005000#64 == 1#8
  | .inr _ => false

/-- With the two demonstration programs `A` runs after 82 steps. After 234 steps `B` runs, and each of the two has changed its own
    data page, which was zero at reset. -/
theorem programs_run :
    Loaded (image domAPayload domBPayload) ∧ Running .A (after 82 (image domAPayload domBPayload)) ∧
    Running .B (after 234 (image domAPayload domBPayload)) ∧
    image domAPayload domBPayload 0x80003000#64 = 0#8 ∧ image domAPayload domBPayload 0x80005000#64 = 0#8 ∧
    (after 234 (image domAPayload domBPayload)).mem 0x80003000#64 = 0xFE#8 ∧
    (after 234 (image domAPayload domBPayload)).mem 0x80005000#64 = 1#8 := by
  have hB : Running .B (after 234 (image domAPayload domBPayload)) ∧
      (after 234 (image domAPayload domBPayload)).mem 0x80003000#64 = 0xFE#8 ∧
      (after 234 (image domAPayload domBPayload)).mem 0x80005000#64 = 1#8 := by
    obtain ⟨r, hr, hok⟩ := user_run (a := domAPayload) (b := domBPayload) (by decide) (by decide) boots_demo 152
      (ok := bothWrote) (by decide +kernel)
    rw [show 82 + 152 = 234 from rfl] at hr
    rw [hr]
    cases r with
    | inr f => cases hok
    | inl u =>
      simp only [bothWrote, Bool.and_eq_true, beq_iff_eq] at hok
      cases u
      obtain ⟨⟨h1, h2⟩, h3⟩ := hok
      cases h1
      exact ⟨⟨rfl, rfl⟩, h2, h3⟩
  refine ⟨image_loaded _ _ (by decide) (by decide), ?_, hB.1, by decide +kernel, by decide +kernel, hB.2⟩
  rw [(boot_run (by decide) (by decide) boots_demo).1]; exact ⟨rfl, rfl⟩

/-! ### `A` can keep `B` from running -/

/-- The exceptions of `A` after which the kernel stops the machine: all except a call and a page fault of a load. -/
def stopCauses : List (BitVec 64) := userCauses.filter fun c => c != CAUSE_ECALL_U && c != CAUSE_LOAD_PAGE_FAULT

private theorem all_stop : (stopCauses.all fun c =>
    match hRun (hOk SATP_DOMA false) [] 199 (hEntry c SATP_DOMA (s3%S3AV.sym (some 17#5) 0#64)) with
    | some l => l.all fun b => s3%WordTree.get s3%s3RomTree (s3%S3Abs.pcIdx b) == some encWfi
    | none => false) = true := by decide +kernel

/-- After such an exception of `A` the machine stops within 200 instructions, and `B` does not run, however long one waits. -/
theorem exception_stops_b {st : Stage3State} (h : TrapState .A st) (hc : st.mcause ∈ stopCauses) :
    (runStage3 200 st).halted = true ∧ ∀ k, ¬ Running .B (runStage3 k st) := by
  have hA := List.all_eq_true.mp all_stop _ hc
  split at hA
  case h_2 => cases hA
  rename_i l hl
  have hs : st.satp = SATP_DOMA := h.satp
  rw [← hs] at hl
  obtain ⟨k, hk, b, hb, g, hg, _, hOb, hRel, _, hSt⟩ :=
    hRun_sound (env := s3%s3Env st) (by intro _ hp; cases hp) 199 _ _ l
      (hEntry_rel h (s3%S3AV.sym (some 17#5) 0#64) (BitVec.add_zero _).symm) rfl hl
  have hInv0 : s3%S3FastInv (s3%s3OfState st) := ⟨rfl, Or.inr h.pmp, by
    change st.mstatus.getLsbD 17 = false; rw [h.mstatus]; decide⟩
  have hInv : s3%S3FastInv g := ⟨by rw [s3%S3Rel.frame hRel]; rfl, Or.inr (s3%S3Rel.pmp hRel), by
    rw [s3%S3Rel.mstat hRel]; decide⟩
  have hPc : s3%S3FastState.pcIdx g = s3%S3Abs.pcIdx b := s3%S3Rel.pc hRel
  have hWfi := eq_of_beq (List.all_eq_true.mp hA b hb)
  obtain ⟨g', hg', hH, _, _⟩ := fastStep_wfi (s3%S3Rel.halted hRel) (hPc ▸ hWfi)
  have hEnd := (s3%s3FastRun_runStage3 k _ g hInv0 hg).1
  rw [ofState_eq h] at hEnd
  have hLast : runStage3 (k + 1) st = s3%S3FastState.toStage3State g' := by
    rw [s3%runStage3_succ_last, hEnd, (s3%s3FastStep_refines g g' hInv hg').1]
  have hHalt : (runStage3 (k + 1) st).halted = true := by rw [hLast]; exact hH
  have hRest : ∀ j, runStage3 (k + 1 + j) st = runStage3 (k + 1) st := fun j => by
    rw [run_add, halted_run hHalt]
  have hM : ∀ j, (runStage3 j st).privMode = PRIV_M := by
    intro j
    rcases Nat.lt_or_ge k j with hj | hj
    · rw [show j = k + 1 + (j - (k + 1)) by omega, hRest, hLast]; rfl
    · obtain ⟨x, hx, _⟩ := hSt j hj
      have h1 := (s3%s3FastRun_runStage3 j _ x hInv0 hx).1
      rw [ofState_eq h] at h1
      rw [h1]; rfl
  refine ⟨by rw [show 200 = k + 1 + (199 - k) by omega, hRest]; exact hHalt, fun j hj => ?_⟩
  have := hj.1
  rw [hM j] at this
  exact absurd this (by decide)

set_option maxRecDepth 32768 in
private theorem boots_empty : Boots [] [] := rfl

/-- The first instruction of `A` is the one at the start of its code page. -/
private theorem fetch_a {st : Stage3State} (h : UserState .A st) :
    translateStage3 st 0x2000#64 4 .exec = .ok 0x80002000#64 := by
  have h0 := (bootRuns _ (image_loaded [] [] (by decide) (by decide))).1
  rw [translate_same .A st _ h h0]
  have : BOOT_STEPS = 82 := rfl
  rw [this, (boot_run (a := []) (b := []) (by decide) (by decide) boots_empty).1]
  decide +kernel

private theorem trap_a {st : Stage3State} (h : UserState .A st) {c : BitVec 64} (hc : c ∈ userCauses) (hE : c ≠ CAUSE_ECALL_U)
    (v : BitVec 64) : TrapState .A (trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) c v) := by
  obtain ⟨w, hw⟩ := bumpWalk_eq { st with mcycle := st.mcycle + 1 }
  rw [hw]
  have hb : (st.mtvec != 0#64) = true := by rw [h.mtvec]; decide
  unfold trap3
  simp only [hb, ↓reduceIte]
  exact { satp := h.satp, pmp := h.pmp, mtvec := h.mtvec, x0 := h.x0, running := h.running, mem := h.mem
          pc := by show st.mtvec &&& _ = _; rw [h.mtvec]; decide
          priv := rfl
          mstatus := by show mstatusTrap st.mstatus st.privMode = _; rw [h.mstatus, h.priv]; decide
          cause := hc
          tval := fun e => absurd e hE }

private theorem live {d : Dom} {st : Stage3State} (h : KernelOk d st) : st.stopped = false := by
  unfold Stage3State.stopped; rw [h.running.1]

private theorem first_traps {st : Stage3State} (h : UserState .A st) (hpc : st.pc = 0x2000#64)
    (hw : readU32 st.mem 0x80002000#64 = encEbreak ∨ readU32 st.mem 0x80002000#64 = 0#32) :
    TrapState .A (stepStage3 st) ∧ (stepStage3 st).mcause ∈ stopCauses := by
  obtain ⟨w, hbw⟩ := bumpWalk_eq { st with mcycle := st.mcycle + 1 }
  have hf := fetch_a (h.counters (st.mcycle + 1) w)
  rw [← hpc] at hf
  have hx : ∃ c v, c ∈ stopCauses ∧ stepStage3 st = trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) c v := by
    rcases hw with hw | hw
    · refine ⟨CAUSE_BREAKPOINT, 0#64, by decide, stepStage3_ebreak st 0x80002000#64 (live h.toKernelOk) ?_ (by decide) ?_⟩
      · rw [hbw]; exact hf
      · rw [hbw]; exact hw
    · refine ⟨CAUSE_ILLEGAL_INSN, 0#64, by decide, ?_⟩
      have hd : decodeStage3 0#32 = .base (.illegal 0#32) := by decide
      unfold stepStage3
      rw [hbw, live h.toKernelOk]
      dsimp only
      rw [hf]
      simp only [Bool.false_eq_true, ↓reduceIte, show inDramRange 0x80002000#64 4 = true by decide, Bool.not_true, hw, hd]
      rfl
  obtain ⟨c, v, hc, he⟩ := hx
  rw [he]
  refine ⟨trap_a h (List.mem_filter.mp hc).1 (fun e => absurd (e ▸ hc) (by decide)) v, ?_⟩
  unfold trap3
  split <;> exact hc

private theorem first_word {m : BitVec 64 → BitVec 8} (h : Loaded m) :
    readU32 (after BOOT_STEPS m).mem 0x80002000#64 = readU32 m 0x80002000#64 := by
  have k := fun a ha => ((bootRuns m h).2.2.2 BOOT_STEPS (Nat.le_refl _)).2.2 a (Or.inl ha)
  unfold readU32
  rw [k _ (by decide), k _ (by decide), k _ (by decide), k _ (by decide)]

/-- **`A` can keep `B` from running.** If `A` starts with `ebreak`, or if its page is empty (the zero word is an illegal
    instruction), the machine has stopped after 283 instructions and `B` never runs, whatever the program `B` is. -/
theorem a_stops_b (m : BitVec 64 → BitVec 8) (h : Loaded m)
    (hw : readU32 m 0x80002000#64 = encEbreak ∨ readU32 m 0x80002000#64 = 0#32) :
    (after 283 m).halted = true ∧ ∀ k, ¬ Running .B (after k m) := by
  obtain ⟨hU, hpc, _, hB⟩ := bootRuns m h
  rw [← first_word h] at hw
  obtain ⟨hT, hc⟩ := first_traps hU hpc hw
  obtain ⟨h1, h2⟩ := exception_stops_b hT hc
  have hAft : ∀ j, after (83 + j) m = runStage3 j (stepStage3 (after BOOT_STEPS m)) := fun j => by
    unfold after
    rw [run_add, show 83 = BOOT_STEPS + 1 from rfl, run_add BOOT_STEPS 1, runStage3, runStage3]
  refine ⟨by rw [show 283 = 83 + 200 from rfl, hAft]; exact h1, fun k hk => ?_⟩
  rcases Nat.lt_or_ge BOOT_STEPS k with hlt | hge
  · unfold BOOT_STEPS at hlt
    rw [show k = 83 + (k - 83) by omega, hAft] at hk
    exact h2 _ hk
  · exact (hB k hge).1 hk.2

/-- An `A` that loops does the same without an exception: with `jal x0, 0` as its first instruction it runs forever, because the
    kernel has no timer. -/
theorem a_loops (m : BitVec 64 → BitVec 8) (h : Loaded m) (hw : readU32 m 0x80002000#64 = 0x0000006F#32) :
    ∀ k, 82 ≤ k → Running .A (after k m) := by
  obtain ⟨hU, hpc, _, _⟩ := bootRuns m h
  have key : ∀ j, UserState .A (after (82 + j) m) ∧ (after (82 + j) m).pc = 0x2000#64 ∧
      readU32 (after (82 + j) m).mem 0x80002000#64 = 0x0000006F#32 := by
    intro j
    induction j with
    | zero => exact ⟨hU, hpc, (first_word h).trans hw⟩
    | succ j ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      have e : after (82 + (j + 1)) m = stepStage3 (after (82 + j) m) := by
        unfold after; rw [← Nat.add_assoc, run_add (82 + j) 1]; rfl
      rw [e]
      generalize after (82 + j) m = st at i1 i2 i3
      obtain ⟨w, hbw⟩ := bumpWalk_eq { st with mcycle := st.mcycle + 1 }
      have hU' := i1.counters (st.mcycle + 1) w
      have hf := fetch_a hU'
      rw [← i2] at hf
      have hs : stepStage3 st = { st with mcycle := st.mcycle + 1, mmuWalks := w } := by
        have hd : decodeStage3 0x0000006F#32 = .base (.jal 0#5 0#21) := by decide
        unfold stepStage3
        rw [hbw, live i1.toKernelOk]
        dsimp only
        rw [hf]
        simp only [Bool.false_eq_true, ↓reduceIte, show inDramRange 0x80002000#64 4 = true by decide, Bool.not_true, i3, hd]
        have ht : st.pc + (0#21).signExtend 64 = st.pc := by rw [i2]; decide
        have hj : jumpMisaligned st.pc = false := by rw [i2]; decide
        have hx : ∀ s v, writeReg3 s 0#5 v = s := fun _ _ => rfl
        simp only [ht, hj, hx, Bool.false_eq_true, ↓reduceIte]
      rw [hs]
      exact ⟨hU', i2, i3⟩
  intro k hk
  rw [show k = 82 + (k - 82) by omega]
  exact ⟨(key _).1.priv, (key _).1.satp⟩

/-! ### The message reaches `B` -/

/-- `A` sends 0. -/
def sends0 : List (BitVec 32) := [encAddi 17#5 0#5 3#12, encEcall]
/-- `A` sends 1. -/
def sends1 : List (BitVec 32) := [encAddi 10#5 0#5 1#12, encAddi 17#5 0#5 3#12, encEcall]
/-- `B` asks the kernel whether the tag fits the message with the bits 0 to 60 flipped, and stops with the answer in `a0`. `B` never
    gets the message itself: it gives a mask in `a0`, the kernel XORs it into the stored message and answers only yes or no. -/
def asks : List (BitVec 32) :=
  [encAddi 10#5 0#5 0xFFF#12, encSrli 10#5 10#5 3#6, encAddi 17#5 0#5 4#12, encEcall, encEbreak]
/-- `B` asks the same for the message with bits 0 and 61 flipped. -/
def flips : List (BitVec 32) :=
  [encAddi 10#5 0#5 1#12, encSlli 10#5 10#5 61#6, encOri 10#5 10#5 1#12, encAddi 17#5 0#5 4#12, encEcall, encEbreak]
/-- `A` loads from address 0, where it has no page. -/
def loads0 : List (BitVec 32) := [encLd 11#5 0#5 0#12, encEbreak]

private def haltedWith (v : BitVec 64) : Sum User Fast → Bool
  | .inl _ => false
  | .inr f => s3%S3FastState.halted f && s3%S3FastState.satp f == SATP_DOMB && s3%RegFile32.get (s3%S3FastState.regs f) 10#5 == v

private theorem haltedWith_run {a b : List (BitVec 32)} (ha : a.length ≤ 1024) (hb : b.length ≤ 1024) (h : Boots a b)
    {v : BitVec 64} (hn : (compute a b 170).any (fun r => haltedWith v r.2) = true) :
    (after 252 (image a b)).halted = true ∧ (after 252 (image a b)).satp = SATP_DOMB ∧ (after 252 (image a b)).regs 10#5 = v := by
  obtain ⟨r, hr, hok⟩ := user_run ha hb h 170 hn
  rw [show 82 + 170 = 252 from rfl] at hr
  rw [hr]
  cases r with
  | inl u => cases hok
  | inr f =>
    simp only [haltedWith, Bool.and_eq_true, beq_iff_eq] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2⟩

set_option maxRecDepth 32768 in
private theorem boots0 : Boots sends0 asks := rfl
set_option maxRecDepth 32768 in
private theorem boots1 : Boots sends1 asks := rfl
set_option maxRecDepth 32768 in
private theorem boots2 : Boots sends1 flips := rfl

/-- **The message reaches `B`.** The same program `B` has 1 in `a0` at the end after message 0, and 0 after message 1. -/
theorem message_flows :
    Loaded (image sends0 asks) ∧ Loaded (image sends1 asks) ∧ (∀ a, Dom.A.own a = false → image sends0 asks a = image sends1 asks a) ∧
    (after 252 (image sends0 asks)).halted = true ∧ (after 252 (image sends1 asks)).halted = true ∧
    (after 252 (image sends0 asks)).satp = SATP_DOMB ∧ (after 252 (image sends1 asks)).satp = SATP_DOMB ∧
    (after 252 (image sends0 asks)).regs 10#5 = 1#64 ∧ (after 252 (image sends1 asks)).regs 10#5 = 0#64 := by
  have h0 := haltedWith_run (v := 1#64) (by decide) (by decide) boots0 (by decide +kernel)
  have h1 := haltedWith_run (v := 0#64) (by decide) (by decide) boots1 (by decide +kernel)
  refine ⟨image_loaded _ _ (by decide) (by decide), image_loaded _ _ (by decide) (by decide), fun a ha => ?_,
    h0.1, h1.1, h0.2.1, h1.2.1, h0.2.2, h1.2.2⟩
  simp only [Dom.own, Dom.code, Dom.data, Bool.or_eq_false_iff] at ha
  unfold image initStage3Mem
  rw [word_none DOMA_CODE_BASE a sends0 (by decide) (outside ha.1), word_none DOMA_CODE_BASE a sends1 (by decide) (outside ha.1)]

/-! ### Two different runs with the same message -/

private def notYet : Nat → Stage3State → Bool
  | 0, _ => true
  | n + 1, st => !(st.privMode == PRIV_U && st.satp == SATP_DOMB) && notYet n (stepStage3 st)

private theorem notYet_spec : ∀ (n : Nat) (st : Stage3State), notYet n st = true → ∀ i, i < n → ¬ Running .B (runStage3 i st)
  | n + 1, st, h, i, hi => by
    simp only [notYet, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
    cases i with
    | zero => exact fun x => h.1.elim (fun y => y x.1) fun y => y x.2
    | succ i => exact notYet_spec n _ h.2 i (Nat.lt_of_succ_lt_succ hi)

private def startsAt (n : Nat) (st : Stage3State) : Bool :=
  notYet n st && (let e := runStage3 n st; e.privMode == PRIV_U && e.satp == SATP_DOMB && message e == 1#64)

private theorem startsAt_spec {n : Nat} {m : BitVec 64 → BitVec 8} (h : startsAt n (start m) = true) :
    BStarts n m ∧ message (after n m) = 1#64 := by
  simp only [startsAt, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨⟨h.2.1, notYet_spec n _ h.1⟩, h.2.2⟩

/-- `A` does something else first and then sends 1. -/
def sends1Later : List (BitVec 32) := encAddi 5#5 0#5 7#12 :: sends1

set_option maxRecDepth 100000 in
/-- **Two different programs `A` and the same `B`.** `B` starts after 169 instructions in one run and after 170 in the other, with
    the same message. So the hypotheses of `B_learns_only_the_message` can be met by programs that differ. -/
theorem two_starts :
    Loaded (image sends1 asks) ∧ Loaded (image sends1Later asks) ∧
    (∀ a, Dom.A.own a = false → image sends1 asks a = image sends1Later asks a) ∧
    image sends1 asks 0x80002000#64 ≠ image sends1Later asks 0x80002000#64 ∧
    BStarts 169 (image sends1 asks) ∧ BStarts 170 (image sends1Later asks) ∧
    message (after 169 (image sends1 asks)) = message (after 170 (image sends1Later asks)) := by
  have h := startsAt_spec (n := 169) (m := image sends1 asks) (by decide +kernel)
  have h' := startsAt_spec (n := 170) (m := image sends1Later asks) (by decide +kernel)
  refine ⟨image_loaded _ _ (by decide) (by decide), image_loaded _ _ (by decide) (by decide), fun a ha => ?_, by decide +kernel,
    h.1, h'.1, h.2.trans h'.2.symm⟩
  simp only [Dom.own, Dom.code, Dom.data, Bool.or_eq_false_iff] at ha
  unfold image initStage3Mem
  rw [word_none DOMA_CODE_BASE a sends1 (by decide) (outside ha.1), word_none DOMA_CODE_BASE a sends1Later (by decide) (outside ha.1)]

/-! ### What the tag covers -/

private theorem mac_nat (k1 k2 m : BitVec 64) (hk1 : k1.toNat ≤ 3 * 2 ^ 59) (hk2 : k2.toNat < 2 ^ 61) :
    (rv64mMersenne61Mac k1 k2 m).toNat = (k1.toNat * m.toNat + k2.toNat) % (2 ^ 61 - 1) := by
  have hm := m.isLt
  have hp : ((-1#64) >>> 3 : BitVec 64).toNat = 2 ^ 61 - 1 := by decide
  unfold rv64mMersenne61Mac
  dsimp only
  generalize (-1#64) >>> 3 = p at hp
  have low : ∀ x : BitVec 64, (x &&& p).toNat = x.toNat % 2 ^ 61 := fun x => by
    rw [BitVec.toNat_and, hp, Nat.and_two_pow_sub_one_eq_mod]
  have high : ∀ x : BitVec 64, (x >>> 61).toNat = x.toNat / 2 ^ 61 := fun x => by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.shiftRight_eq_div_pow]
  have hlo : (k1 * m).toNat = k1.toNat * m.toNat % 2 ^ 64 := BitVec.toNat_mul _ _
  generalize k1 * m = lo at hlo
  have hP : k1.toNat * m.toNat ≤ 3 * 2 ^ 59 * (2 ^ 64 - 1) := Nat.mul_le_mul hk1 (by omega)
  generalize k1.toNat * m.toNat = P at hP hlo
  have hhi : (BitVec.ofNat 64 (P / 2 ^ 64)).toNat = P / 2 ^ 64 := by rw [BitVec.toNat_ofNat]; omega
  generalize BitVec.ofNat 64 (P / 2 ^ 64) = hi at hhi
  rw [s3%bv64_shift3_or_small hi (lo >>> 61) (by rw [high]; have := lo.isLt; omega)]
  have hup : (BitVec.ofNat 64 (hi.toNat * 8 + (lo >>> 61).toNat)).toNat = P / 2 ^ 61 := by
    rw [BitVec.toNat_ofNat, high]; omega
  generalize BitVec.ofNat 64 (hi.toNat * 8 + (lo >>> 61).toNat) = up at hup
  have hs2 : ((lo &&& p) + up + k2).toNat = P % 2 ^ 61 + P / 2 ^ 61 + k2.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, low, hup]; omega
  generalize (lo &&& p) + up + k2 = s at hs2
  have hf : ((s &&& p) + (s >>> 61)).toNat = s.toNat % 2 ^ 61 + s.toNat / 2 ^ 61 := by
    rw [BitVec.toNat_add, low, high]; have := s.isLt; omega
  generalize (s &&& p) + (s >>> 61) = f at hf
  have hb := s.isLt
  simp only [BitVec.ult, hp]
  split
  · rename_i h; simp only [decide_eq_true_eq] at h; omega
  · rename_i h; simp only [decide_eq_true_eq] at h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hp]; omega), hp]; omega

/-- The tag, as a number: a linear function of the message modulo `2^61 - 1`. -/
theorem mac_exact (m : BitVec 64) : (rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 m).toNat =
    (STAGE3_WC_K1.toNat * m.toNat + STAGE3_WC_K2.toNat) % (2 ^ 61 - 1) := mac_nat _ _ _ (by decide) (by decide)

private theorem mul_congr (k p : Nat) {x y : Nat} (h : x % p = y % p) : k * x % p = k * y % p := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

/-- A linear function whose slope `k` has the inverse `n` modulo `p` is one-to-one modulo `p`. -/
private theorem linear_iff (k n q c p x y : Nat) (hn : n * k = q * p + 1) (hc : c ≤ p) :
    (k * x + c) % p = (k * y + c) % p ↔ x % p = y % p := by
  have undo : ∀ z, n * (k * z) % p = z % p := fun z => by
    rw [← Nat.mul_assoc, hn, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm, Nat.add_comm, Nat.add_mul_mod_self_right]
  have drop : ∀ z, (k * z + c + (p - c)) % p = k * z % p := fun z => by
    rw [Nat.add_assoc, Nat.add_sub_cancel' hc, Nat.add_mod_right]
  constructor
  · intro h
    have h1 : k * x % p = k * y % p := by rw [← drop x, ← drop y, Nat.add_mod, h, ← Nat.add_mod]
    rw [← undo x, ← undo y]
    exact mul_congr n p h1
  · intro h
    rw [Nat.add_mod, mul_congr k p h, ← Nat.add_mod]

/-- **Two messages have the same tag exactly if they agree modulo `2^61 - 1`.** So each tag fits eight or nine messages. -/
theorem mac_same_iff (m m' : BitVec 64) :
    rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 m = rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 m' ↔
      m.toNat % (2 ^ 61 - 1) = m'.toNat % (2 ^ 61 - 1) := by
  rw [← BitVec.toNat_inj, mac_exact, mac_exact]
  exact linear_iff _ 591433333399575742 355134346556703627 _ _ _ _ (by decide) (by decide)

/-- Flipping bits 0 and 61 of a message in which they differ does not change its tag. -/
theorem mac_two_flips (m : BitVec 64) (h : m.getLsbD 0 ≠ m.getLsbD 61) :
    rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 (m ^^^ 0x2000000000000001#64) =
      rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 m := by
  have hM : ∀ i, i < 64 → (0x2000000000000001#64).getLsbD i = (decide (i = 0) || decide (i = 61)) := by decide
  have h1 : ∀ i, i < 64 → (1#64).getLsbD i = decide (i = 0) := by decide
  have h2 : ∀ i, i < 64 → (0x2000000000000000#64).getLsbD i = decide (i = 61) := by decide
  have sum : ∀ x b : BitVec 64, x = (m &&& ~~~0x2000000000000001#64) ||| b → b &&& 0x2000000000000001#64 = b →
      x = (m &&& ~~~0x2000000000000001#64) + b := fun x b hx hb => by
    rw [hx, BitVec.add_eq_or_of_and_eq_zero]
    rw [← hb, BitVec.and_assoc, ← BitVec.and_assoc _ b, BitVec.and_comm _ b, BitVec.and_assoc b,
      show ~~~0x2000000000000001#64 &&& 0x2000000000000001#64 = 0#64 by decide, BitVec.and_zero, BitVec.and_zero]
  have key : ∀ b c : BitVec 64, m = (m &&& ~~~0x2000000000000001#64) + b →
      m ^^^ 0x2000000000000001#64 = (m &&& ~~~0x2000000000000001#64) + c →
      (b = 1#64 ∧ c = 0x2000000000000000#64 ∨ b = 0x2000000000000000#64 ∧ c = 1#64) →
      (m ^^^ 0x2000000000000001#64).toNat % (2 ^ 61 - 1) = m.toNat % (2 ^ 61 - 1) := by
    intro b c e1 e2 e3
    have hr : (m &&& ~~~0x2000000000000001#64).toNat ≤ (~~~0x2000000000000001#64).toNat := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    rw [show (~~~0x2000000000000001#64).toNat = 2 ^ 64 - 2 - 2 ^ 61 by decide] at hr
    have e1 := congrArg BitVec.toNat e1
    rw [e2]
    generalize m &&& ~~~0x2000000000000001#64 = r at *
    rw [BitVec.toNat_add] at e1 ⊢
    rcases e3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show (1#64).toNat = 1 from rfl] at e1; rw [show (0x2000000000000000#64).toNat = 2 ^ 61 from rfl]; omega
    · rw [show (0x2000000000000000#64).toNat = 2 ^ 61 from rfl] at e1; rw [show (1#64).toNat = 1 from rfl]; omega
  rw [mac_same_iff]
  have bits : ∀ b : BitVec 64, ∀ x : BitVec 64, (∀ i, i < 64 → x.getLsbD i =
      ((m.getLsbD i && !(decide (i = 0) || decide (i = 61))) || b.getLsbD i)) →
      x = (m &&& ~~~0x2000000000000001#64) ||| b := fun b x hx => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hx i hi, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hM i hi, decide_eq_true hi, Bool.true_and]
  cases h0 : m.getLsbD 0 <;> cases h61 : m.getLsbD 61 <;> rw [h0, h61] at h
  · exact absurd rfl h
  · refine key 0x2000000000000000#64 1#64 (sum _ _ (bits _ _ ?_) (by decide)) (sum _ _ (bits _ _ ?_) (by decide)) (.inr ⟨rfl, rfl⟩)
    · intro i hi
      rw [h2 i hi]
      by_cases a : i = 0
      · subst a; rw [h0]; decide
      · by_cases b : i = 61
        · subst b; rw [h61]; decide
        · simp [a, b]
    · intro i hi
      rw [BitVec.getLsbD_xor, hM i hi, h1 i hi]
      by_cases a : i = 0
      · subst a; rw [h0]; decide
      · by_cases b : i = 61
        · subst b; rw [h61]; decide
        · simp [a, b]
  · refine key 1#64 0x2000000000000000#64 (sum _ _ (bits _ _ ?_) (by decide)) (sum _ _ (bits _ _ ?_) (by decide)) (.inl ⟨rfl, rfl⟩)
    · intro i hi
      rw [h1 i hi]
      by_cases a : i = 0
      · subst a; rw [h0]; decide
      · by_cases b : i = 61
        · subst b; rw [h61]; decide
        · simp [a, b]
    · intro i hi
      rw [BitVec.getLsbD_xor, hM i hi, h2 i hi]
      by_cases a : i = 0
      · subst a; rw [h0]; decide
      · by_cases b : i = 61
        · subst b; rw [h61]; decide
        · simp [a, b]
  · exact absurd rfl h

/-- **The kernel confirms a changed message.** `A` sends 1, `B` asks for the message with bits 0 and 61 flipped, and the answer
    is 1, the same as for the message itself. -/
theorem tampered_message_accepted :
    Loaded (image sends1 flips) ∧ (after 252 (image sends1 flips)).satp = SATP_DOMB ∧
    (after 252 (image sends1 flips)).regs 10#5 = 1#64 := by
  have h := haltedWith_run (v := 1#64) (by decide) (by decide) boots2 (by decide +kernel)
  exact ⟨image_loaded _ _ (by decide) (by decide), h.2⟩

/-! ### The text on the UART -/

/-- `MMU_` on the UART does not show that `B` was refused something: a load of `A` from a page that `A` does not have makes the
    kernel send it too. Here the machine has stopped before `B` could start. -/
theorem forged_text :
    Loaded (image loads0 []) ∧ (after 130 (image loads0 [])).halted = true ∧ (after 130 (image loads0 [])).satp = SATP_DOMA ∧
    (after 130 (image loads0 [])).uartTx = [0x4D#8, 0x4D#8, 0x55#8, 0x5F#8] := by
  have h : ((after 130 (image loads0 [])).halted && (after 130 (image loads0 [])).satp == SATP_DOMA &&
      (after 130 (image loads0 [])).uartTx == [0x4D#8, 0x4D#8, 0x55#8, 0x5F#8]) = true := by decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨image_loaded _ _ (by decide) (by decide), h.1.1, h.1.2, h.2⟩

end PhysProofOS.Isolation
