import PhysProofOS.IsolationUser
import PhysProofOS.IsolationUserSame
import PhysProofOS.IsolationBoot
import PhysProofOS.IsolationHandler
import PhysProofOS.IsolationHandlerSame
import PhysProofOS.IsolationSend

/-!
# PhysProofOS.Isolation — the two programs cannot read or change each other's memory, and only one message passes

The machine is `stepStage3`, the kernel `bootStage3SuperoptRom`, and the two programs are arbitrary: all bytes of their four
pages (`Loaded`). For every number of instructions after reset:

* `integrity`, `B_stays_as_loaded`: no program changes a byte of the other one or of the kernel, except for the 16 bytes of the
  mailbox. Of all calls and exceptions only the one call with which `A` sends its message leaves the mailbox changed
  (`handlerRuns`), and while `B` runs it stays as it is (`mailbox_stays`).
* `A_learns_nothing`: while only `A` has run, nothing that an instruction can see depends on the memory of `B`.
* `B_learns_only_the_message`: from its first instruction on, nothing that `B` can see depends on the program `A`, its data or its
  history, except for the 64-bit message that `A` hands to the kernel with `SYS_IPC_SEND_MAC` (`the_message`).
* `translate_user` (in `IsolationMmu`): every address that a program may access lies in its own two pages. This is also why it
  cannot read the kernel's keys. The theorems about two runs do not say that, because the keys are the same in both.

What may still flow, and what is not covered (the first three with a proved example in `PhysProofOS.IsolationLimits`):

* The message, and whether and when `A` sends it. If `A` never sends it, or stops the machine by an exception, `B` never runs.
* The kernel's text on the UART does not say which program caused it.
* The tag covers the message only modulo `2^61 - 1`, so a changed message can pass `SYS_IPC_VERIFY_MAC`.
* `A` does not run again after `B` has started (`course`), so there is no statement about a flow from `B` back to `A`.
* Time: a program cannot read a clock in this model. What an observer outside sees of the timing is not covered.
* The registers `x1` to `x31` and all memory outside the kernel image and the two programs are 0 at the start (`start`, `Loaded`).
  A real reset clears neither, and the kernel does not clear all registers before `A` starts.
* The other kernel images, `bootStage3BaselineRom` and `bootStage3StrictRom`. Interrupts and devices other than the UART, which the model does not have.
-/

namespace PhysProofOS.Isolation

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc

/-! ### Runs -/

theorem runStage3_add (i k : Nat) (st : Stage3State) : runStage3 (i + k) st = runStage3 k (runStage3 i st) := by
  induction i generalizing st with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact ih (stepStage3 st)

theorem after_add (i k : Nat) (m : BitVec 64 → BitVec 8) : after (i + k) m = runStage3 k (after i m) := runStage3_add i k _

theorem run_halted {st : Stage3State} (h : st.halted = true) (k : Nat) : runStage3 k st = st := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : stepStage3 st = st := by
      have hs : st.stopped = true := h
      unfold stepStage3; simp only [hs, ↓reduceIte]
    show runStage3 k (stepStage3 st) = st
    rw [e]; exact ih

/-! ### Addresses -/

private theorem range_nat {a lo hi : BitVec 64} : (lo <= a && a <= hi) = true ↔ lo.toNat ≤ a.toNat ∧ a.toNat ≤ hi.toNat := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def]

private theorem own_nat (d : Dom) (a : BitVec 64) : d.own a = true ↔
    match d with
    | .A => 0x80002000 ≤ a.toNat ∧ a.toNat ≤ 0x80003FFF
    | .B => 0x80004000 ≤ a.toNat ∧ a.toNat ≤ 0x80005FFF := by
  cases d <;> simp only [Dom.own, Dom.code, Dom.data, inDomACode, inDomAData, inDomBCode, inDomBData, Bool.or_eq_true, range_nat,
    BitVec.toNat_ofNat] <;> omega

private theorem data_nat (d : Dom) (a : BitVec 64) : d.data a = true ↔
    match d with
    | .A => 0x80003000 ≤ a.toNat ∧ a.toNat ≤ 0x80003FFF
    | .B => 0x80005000 ≤ a.toNat ∧ a.toNat ≤ 0x80005FFF := by
  cases d <;> simp only [Dom.data, inDomAData, inDomBData, range_nat, BitVec.toNat_ofNat] <;> omega

private theorem code_nat (d : Dom) (a : BitVec 64) : d.code a = true ↔
    match d with
    | .A => 0x80002000 ≤ a.toNat ∧ a.toNat ≤ 0x80002FFF
    | .B => 0x80004000 ≤ a.toNat ∧ a.toNat ≤ 0x80004FFF := by
  cases d <;> simp only [Dom.code, inDomACode, inDomBCode, range_nat, BitVec.toNat_ofNat] <;> omega

private theorem mailbox_nat (a : BitVec 64) : inMailbox a = true ↔ 0x80001040 ≤ a.toNat ∧ a.toNat ≤ 0x8000104F := by
  simp only [inMailbox, range_nat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]

private theorem kernelCode_nat (a : BitVec 64) : inKernelCode a = true ↔ 0x80000000 ≤ a.toNat ∧ a.toNat ≤ 0x80000FFF := by
  simp only [inKernelCode, range_nat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]

private theorem not_mailbox {a : BitVec 64} (h : Dom.A.own a = true ∨ Dom.B.own a = true ∨ inKernelCode a = true) :
    inMailbox a = false := by
  rw [own_nat, own_nat, kernelCode_nat] at h
  rw [← Bool.not_eq_true, mailbox_nat]
  dsimp only at h
  omega

private theorem own_data {d e : Dom} {a : BitVec 64} (hne : e ≠ d) (h : d.own a = true) : e.data a = false := by
  rw [← Bool.not_eq_true, data_nat]; rw [own_nat] at h
  cases d <;> cases e <;> first | exact absurd rfl hne | (dsimp only at h ⊢; omega)

private theorem code_own {d : Dom} {a : BitVec 64} (h : d.code a = true) : d.own a = true := by
  unfold Dom.own; rw [h]; rfl

private theorem fixed_data {a : BitVec 64} (h : Dom.A.code a = true ∨ Dom.B.code a = true ∨ inKernelCode a = true) (d : Dom) :
    d.data a = false := by
  rw [code_nat, code_nat, kernelCode_nat] at h
  rw [← Bool.not_eq_true, data_nat]
  cases d <;> (dsimp only at h ⊢; omega)

private theorem satp_ne : Dom.A.satp ≠ SATP_DOMB := by decide

/-! ### The course of a run after the boot -/

/-- Program `d` is running, or the kernel works for it, or the machine has stopped while it was its turn. -/
inductive Turn (m : BitVec 64 → BitVec 8) (d : Dom) (k : Nat) : Prop
  | user (h : UserState d (after k m))
  | kernel (j n : Nat) (ht : TrapState d (after j m)) (hh : Handles d (after j m) n) (h1 : j ≤ k) (h2 : k < j + n)
  | halted (h : (after k m).halted = true) (hs : (after k m).satp = d.satp)

/-- `A` has sent its message, and the kernel has gone to the first instruction of `B`, at step `j`. -/
def Entry (m : BitVec 64 → BitVec 8) (j : Nat) : Prop :=
  ∃ i n, TrapState .A (after i m) ∧ Handles .A (after i m) n ∧ BOOT_STEPS ≤ i ∧ j = i + n ∧ UserState .B (after j m)

variable {m m' : BitVec 64 → BitVec 8}

private theorem handles_pos {d : Dom} {st : Stage3State} {n : Nat} (ht : TrapState d st) (hh : Handles d st n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exfalso
    have hp : ∀ e, ¬ UserState e st := fun e x => by have := ht.priv.symm.trans x.priv; revert this; decide
    rcases hh.done with x | x | x
    · have := ht.running.1.symm.trans x.1; cases this
    · exact hp _ x.1
    · exact hp _ x.2.2.2.1
  · exact h

/-- One instruction: the turn stays, or goes from `A` to `B`, and memory changes in the data page of the program whose turn it is
    and in the mailbox only. -/
theorem Turn.next {d : Dom} {k : Nat} (h : Turn m d k) (hk : BOOT_STEPS ≤ k)
    (hb : ∀ j n, TrapState d (after j m) → Handles d (after j m) n → j ≤ k → k < j + n → BOOT_STEPS ≤ j) :
    (Turn m d (k + 1) ∨ (d = .A ∧ Entry m (k + 1))) ∧
    ∀ a, inMailbox a = false → d.data a = false → (after (k + 1) m).mem a = (after k m).mem a := by
  have e1 : after (k + 1) m = stepStage3 (after k m) := after_add k 1 m
  cases h with
  | user h =>
    obtain ⟨s1, s2, _⟩ := stepUser d _ h
    rw [← e1] at s1 s2
    refine ⟨?_, fun a _ hd => s2 a hd⟩
    rcases s1 with s | s
    · exact .inl (.user s)
    · obtain ⟨n, _, hn⟩ := handlerRuns d _ s
      exact .inl (.kernel (k + 1) n s hn (Nat.le_refl _) (Nat.lt_add_of_pos_right (handles_pos s hn)))
  | kernel j n ht hh h1 h2 =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hi : i + 1 ≤ n := by omega
    refine ⟨?_, fun a ha _ => ?_⟩
    · rcases Nat.lt_or_ge (i + 1) n with hlt | hge
      · exact .inl (.kernel j n ht hh (by omega) (by omega))
      · have hn : n = i + 1 := by omega
        have e : after (j + i + 1) m = runStage3 n (after j m) := by rw [Nat.add_assoc, after_add, hn]
        rcases hh.done with x | x | x
        · exact .inl (.halted (by rw [e]; exact x.1) (by rw [e]; exact x.2.2.1))
        · exact .inl (.user (by rw [e]; exact x.1))
        · obtain ⟨rfl, _, _, x, _⟩ := x
          exact .inr ⟨rfl, j, n, ht, hh, hb j n ht hh (by omega) (by omega), by omega, by rw [e]; exact x⟩
    · rw [Nat.add_assoc, after_add, after_add, hh.mem _ hi a ha, hh.mem _ (by omega) a ha]
  | halted h hs =>
    have e : after (k + 1) m = after k m := by rw [after_add]; exact run_halted h 1
    exact ⟨.inl (.halted (by rw [e]; exact h) (by rw [e]; exact hs)), fun a _ _ => by rw [e]⟩

/-- In the boot the machine never is where an exception of a program leads. -/
private theorem trap_after_boot (hm : Loaded m) {d : Dom} {j : Nat} {n : Nat}
    (hh : Handles d (after j m) n) {k : Nat} (hk : BOOT_STEPS ≤ k) (h2 : k < j + n) : BOOT_STEPS ≤ j := by
  rcases Nat.lt_or_ge j BOOT_STEPS with hlt | hge
  · exfalso
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
    have hp := hh.mode i (by omega)
    rw [← after_add, ← hi, (bootRuns m hm).1.priv] at hp
    revert hp; decide
  · exact hge

theorem Turn.step (hm : Loaded m) {d : Dom} {k : Nat} (h : Turn m d k) (hk : BOOT_STEPS ≤ k) :
    (Turn m d (k + 1) ∨ (d = .A ∧ Entry m (k + 1))) ∧
    ∀ a, inMailbox a = false → d.data a = false → (after (k + 1) m).mem a = (after k m).mem a :=
  h.next hk fun _ _ _ hh _ h2 => trap_after_boot hm hh hk h2

/-- `B` keeps its turn for ever. -/
theorem Turn.forever (hm : Loaded m) {j : Nat} (h : Turn m .B j) (hj : BOOT_STEPS ≤ j) (i : Nat) : Turn m .B (j + i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rcases (ih.step hm (by omega)).1 with x | x
    · exact x
    · cases x.1

/-- **The course of every run.** It is always `A`'s turn, or that ends once, with a message, and then it is always `B`'s turn. -/
theorem course (hm : Loaded m) (k : Nat) (hk : BOOT_STEPS ≤ k) :
    (∀ i, BOOT_STEPS ≤ i → i ≤ k → Turn m .A i) ∨
    ∃ j, j ≤ k ∧ Entry m j ∧ (∀ i, BOOT_STEPS ≤ i → i < j → Turn m .A i) ∧ ∀ i, j ≤ i → Turn m .B i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction n with
  | zero =>
    refine .inl fun i h1 h2 => ?_
    obtain rfl : i = BOOT_STEPS := by omega
    exact .user (bootRuns m hm).1
  | succ n ih =>
    rcases ih (by omega) with h | ⟨j, h1, h2⟩
    · rcases ((h _ (by omega) (Nat.le_refl _)).step hm (by omega)).1 with x | ⟨_, x⟩
      · refine .inl fun i h1 h2 => ?_
        rcases Nat.lt_or_ge (BOOT_STEPS + n) i with hi | hi
        · obtain rfl : i = BOOT_STEPS + n + 1 := by omega
          exact x
        · exact h i h1 hi
      · refine .inr ⟨_, Nat.le_refl _, x, fun i h1 h2 => h i h1 (by omega), fun i hi => ?_⟩
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi
        obtain ⟨_, _, _, _, _, _, hu⟩ := x
        exact (Turn.user hu).forever hm (by omega) e
    · exact .inr ⟨j, by omega, h2⟩

theorem Turn.A_not_B {k : Nat} (h : Turn m .A k) : ¬ Running .B (after k m) := by
  rintro ⟨h1, h2⟩
  cases h with
  | user h => exact satp_ne (h.satp.symm.trans h2)
  | kernel j n ht hh h3 h4 =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h3
    have := hh.mode i (by omega)
    rw [← after_add, h1] at this
    revert this; decide
  | halted h hs => exact satp_ne (hs.symm.trans h2)

theorem Turn.B_satp {k : Nat} (h : Turn m .B k) : (after k m).satp = SATP_DOMB := by
  cases h with
  | user h => exact h.satp
  | kernel j n ht hh h3 h4 =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [after_add]
    rcases hh.done with x | x | x
    · exact x.2.2.2 i (by omega)
    · exact x.2.2 i (by omega)
    · cases x.1
  | halted h hs => exact hs

/-- Memory that is not the data page of the program whose turn it is, and not the mailbox, stays as it is. -/
private theorem mem_stays (hm : Loaded m) {d : Dom} {a : BitVec 64} (h1 : inMailbox a = false) (h2 : d.data a = false) {j : Nat}
    (hj : BOOT_STEPS ≤ j) (i : Nat) (h : ∀ e, e < i → Turn m d (j + e)) : (after (j + i) m).mem a = (after j m).mem a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih fun e he => h e (by omega)]
    exact ((h i (by omega)).step hm (by omega)).2 a h1 h2

/-! ### Integrity -/

private theorem fixed_stays (hm : Loaded m) {a : BitVec 64} (h1 : inMailbox a = false) (h2 : ∀ d : Dom, d.data a = false) {k : Nat}
    (hk : BOOT_STEPS ≤ k) : (after k m).mem a = (after BOOT_STEPS m).mem a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rcases course hm _ hk with h | ⟨j, hj, he, h3, h4⟩
  · exact mem_stays hm h1 (h2 .A) (Nat.le_refl _) n fun e he => h _ (by omega) (by omega)
  · have hb : BOOT_STEPS ≤ j := by obtain ⟨_, _, _, _, _, _, _⟩ := he; omega
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨y, rfl⟩ : ∃ y, n = x + y := ⟨n - x, by omega⟩
    rw [← Nat.add_assoc, mem_stays hm h1 (h2 .B) (by omega) y fun e _ => h4 _ (by omega)]
    exact mem_stays hm h1 (h2 .A) (Nat.le_refl _) x fun e he => h3 _ (by omega) (by omega)

/-- **No program changes the memory of the other one or of the kernel.** For any two programs, after any number `k` of
    instructions: (1) until the kernel has switched to the address space of `B`, the memory of `B` is as it was loaded; (2) from
    any moment on at which `B` runs, the memory of `A` stays as it is; (3) the code of both programs and of the kernel is as it was
    loaded; (4) after the boot all other memory (keys, page tables, unused pages) is as the kernel set it up, except the mailbox.
    `B_stays_as_loaded` closes the gap in (1) between the switch and the first instruction of `B`, and `mailbox_stays` is about the
    mailbox. Not in the statement: the data page of a program while it runs itself, and that of `A` before `B` runs. -/
theorem integrity (m : BitVec 64 → BitVec 8) (h : Loaded m) (k : Nat) :
    ((after k m).satp ≠ SATP_DOMB → ∀ a, Dom.B.own a = true → (after k m).mem a = m a) ∧
    (∀ j, j ≤ k → Running .B (after j m) → ∀ a, Dom.A.own a = true → (after k m).mem a = (after j m).mem a) ∧
    (∀ a, Dom.A.code a = true ∨ Dom.B.code a = true ∨ inKernelCode a = true → (after k m).mem a = m a) ∧
    (BOOT_STEPS ≤ k → ∀ a, inDram a = true → Dom.A.own a = false → Dom.B.own a = false → inMailbox a = false →
      (after k m).mem a = bootMem a) := by
  obtain ⟨b1, _, _, b2⟩ := bootRuns m h
  refine ⟨fun hs a ha => ?_, fun j hj hr a ha => ?_, fun a ha => ?_, fun hk a h1 h2 h3 h4 => ?_⟩
  · rcases Nat.le_total k BOOT_STEPS with hk | hk
    · exact (b2 k hk).2.2 a (.inr (.inl ha))
    · rcases course h k hk with x | ⟨j, hj, _, _, x⟩
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [mem_stays h (not_mailbox (.inr (.inl ha))) (own_data (by decide) ha) (Nat.le_refl _) n fun e he => x _ (by omega) (by omega)]
        exact (b2 _ (Nat.le_refl _)).2.2 a (.inr (.inl ha))
      · exact absurd (x k hj).B_satp hs
  · have hb : BOOT_STEPS ≤ j := by
      rcases Nat.lt_or_ge j BOOT_STEPS with x | x
      · exact absurd hr.2 (b2 j (Nat.le_of_lt x)).1
      · exact x
    rcases course h j hb with x | ⟨i, hi, _, _, x⟩
    · exact absurd hr (x j hb (Nat.le_refl _)).A_not_B
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact mem_stays h (not_mailbox (.inl ha)) (own_data (by decide) ha) hb n fun e _ => x _ (by omega)
  · have ho : Dom.A.own a = true ∨ Dom.B.own a = true ∨ inKernelCode a = true := ha.imp code_own (Or.imp_left code_own)
    rcases Nat.le_total k BOOT_STEPS with hk | hk
    · exact (b2 k hk).2.2 a ho
    · rw [fixed_stays h (not_mailbox ho) (fixed_data ha) hk]
      exact (b2 _ (Nat.le_refl _)).2.2 a ho
  · have hd : ∀ d : Dom, d.data a = false := by
      intro d
      cases d
      · exact (Bool.or_eq_false_iff.mp h2).2
      · exact (Bool.or_eq_false_iff.mp h3).2
    rw [fixed_stays h h4 hd hk]
    exact b1.mem a h1 h2 h3 h4

/-! ### Confidentiality -/

private theorem other_own (d : Dom) : ∀ a, d.other.own a = true → Dom.A.own a = true ∨ Dom.B.own a = true := by
  cases d <;> intro a h
  · exact .inr h
  · exact .inl h

private theorem KernelOk.of_same {d : Dom} {hid : BitVec 64 → Bool} {u v : List (BitVec 8)} {s t : Stage3State}
    (hh : ∀ a, hid a = true → Dom.A.own a = true ∨ Dom.B.own a = true) (h : KernelOk d s) (e : Same hid u v s t) : KernelOk d t where
  satp := by rw [← e.satp]; exact h.satp
  pmp := by
    have := h.pmp
    unfold stage3PmpActive at this ⊢
    rwa [← e.pmpcfg0, ← e.pmpaddr0, ← e.pmpaddr1, ← e.pmpaddr2, ← e.pmpaddr3, ← e.pmpaddr4, ← e.pmpaddr5, ← e.pmpaddr6, ← e.pmpaddr7]
  mtvec := by rw [← e.mtvec]; exact h.mtvec
  x0 := by rw [← e.regs]; exact h.x0
  running := by rw [← e.halted, ← e.trapped]; exact h.running
  mem a h1 h2 h3 h4 := by
    have hf : hid a = false := by
      rw [← Bool.not_eq_true]; intro x
      rcases hh a x with y | y
      · rw [h2] at y; cases y
      · rw [h3] at y; cases y
    rw [← e.mem a h1 hf]; exact h.mem a h1 h2 h3 h4

private theorem UserState.of_same {d : Dom} {hid : BitVec 64 → Bool} {u v : List (BitVec 8)} {s t : Stage3State}
    (hh : ∀ a, hid a = true → Dom.A.own a = true ∨ Dom.B.own a = true) (h : UserState d s) (e : Same hid u v s t) : UserState d t :=
  { h.toKernelOk.of_same hh e with
    priv := by rw [← e.priv]; exact h.priv
    mstatus := by rw [← e.mstatus]; exact h.mstatus }

private theorem TrapState.of_same {d : Dom} {hid : BitVec 64 → Bool} {u v : List (BitVec 8)} {s t : Stage3State}
    (hh : ∀ a, hid a = true → Dom.A.own a = true ∨ Dom.B.own a = true) (h : TrapState d s) (e : Same hid u v s t) : TrapState d t :=
  { h.toKernelOk.of_same hh e with
    pc := by rw [← e.pc]; exact h.pc
    priv := by rw [← e.priv]; exact h.priv
    mstatus := by rw [← e.mstatus]; exact h.mstatus
    cause := by rw [← e.mcause]; exact h.cause
    tval := by rw [← e.mcause, ← e.mtval]; exact h.tval }

/-- Two machines that run the same program and differ only in the memory of the other program stay in step, the kernel included,
    at least until `A` hands over to `B`. -/
theorem lockstep (d : Dom) (u v : List (BitVec 8)) (k : Nat) : ∀ (s t : Stage3State), UserState d s → Same d.other.own u v s t →
    (∀ i, i < k → ¬ (d = .A ∧ UserState .B (runStage3 i s))) → Same d.other.own u v (runStage3 k s) (runStage3 k t) := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro s t hs e hb
    cases k with
    | zero => exact e
    | succ k =>
      have ht := hs.of_same (other_own d) e
      have e1 := stepUserSame d u v s t hs ht e
      show Same d.other.own u v (runStage3 k (stepStage3 s)) (runStage3 k (stepStage3 t))
      rcases (stepUser d s hs).1 with s1 | s1
      · exact ih k (Nat.lt_succ_self k) _ _ s1 e1 fun i hi => hb (i + 1) (by omega)
      · obtain ⟨n, _, hn⟩ := handlerRuns d _ s1
        have hall := handlerSame d d.other.own u v _ _ n (other_own d) s1 (s1.of_same (other_own d) e1) e1 hn
        rcases Nat.le_total k n with hk | hk
        · exact hall k hk
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
          have en := hall n (Nat.le_refl _)
          rw [runStage3_add n i, runStage3_add n i]
          rcases hn.done with x | x | x
          · rw [run_halted x.1, run_halted (en.halted.symm.trans x.1)]; exact en
          · refine ih i (by omega) _ _ x.1 en fun e he => ?_
            rw [← runStage3_add]
            exact hb (n + e + 1) (by omega)
          · rcases Nat.eq_zero_or_pos i with rfl | hi
            · exact en
            · exact absurd ⟨x.1, x.2.2.2.1⟩ (hb (n + 1) (by omega))

private theorem UserState.isRunning {d : Dom} {st : Stage3State} (h : UserState d st) : Running d st := ⟨h.priv, h.satp⟩

/-- **`A` learns nothing about `B`.** Start the machine twice with the same program `A` and any two programs `B`. As long as `B`
    has not run, both machines agree after every instruction, those of the kernel included, in the program counter, all registers,
    the control registers in `Same`, all memory outside `B`'s pages, and the bytes sent. -/
theorem A_learns_nothing (m m' : BitVec 64 → BitVec 8) (h : Loaded m) (h' : Loaded m') (he : ∀ a, Dom.A.own a = true → m a = m' a)
    (k : Nat) (hk : ∀ j, j ≤ k → ¬ Running .B (after j m)) : Same Dom.B.own [] [] (after k m) (after k m') := by
  have hs := bootSame m m' Dom.B.own h h' (fun a x => .inr x) fun a h1 h2 => by
    cases h3 : Dom.A.own a
    · rw [h a h1 h3 h2, h' a h1 h3 h2]
    · exact he a h3
  rcases Nat.le_total k BOOT_STEPS with x | x
  · exact hs k x
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le x
    rw [after_add, after_add]
    refine lockstep .A [] [] n _ _ (bootRuns m h).1 (hs _ (Nat.le_refl _)) fun i hi y => ?_
    rw [← after_add] at y
    exact hk _ (by omega) y.2.isRunning

/-- The first instruction of `B` comes after `j` steps. -/
def BStarts (j : Nat) (m : BitVec 64 → BitVec 8) : Prop := Running .B (after j m) ∧ ∀ i, i < j → ¬ Running .B (after i m)

/-- The message in the mailbox of the kernel. -/
def message (st : Stage3State) : BitVec 64 := readU64 st.mem STAGE3_IPC_MSG_ADDR

private theorem BStarts.entry (hm : Loaded m) {j : Nat} (h : BStarts j m) : Entry m j ∧ ∀ i, BOOT_STEPS ≤ i → i < j → Turn m .A i := by
  have hb : BOOT_STEPS ≤ j := by
    rcases Nat.lt_or_ge j BOOT_STEPS with x | x
    · exact absurd h.1.2 ((bootRuns m hm).2.2.2 j (Nat.le_of_lt x)).1
    · exact x
  rcases course hm j hb with x | ⟨i, hi, x, y, _⟩
  · exact absurd h.1 (x j hb (Nat.le_refl _)).A_not_B
  · have : i = j := by
      rcases Nat.lt_or_ge i j with z | z
      · obtain ⟨_, _, _, _, _, _, hu⟩ := x
        exact absurd hu.isRunning (h.2 i z)
      · omega
    exact this ▸ ⟨x, y⟩

private theorem mailbox_cases {a : BitVec 64} (h : inMailbox a = true) : ∃ i : Fin 16, a = 0x80001040#64 + BitVec.ofNat 64 i.val := by
  rw [mailbox_nat] at h
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h.1
  have h16 : i < 16 := by omega
  refine ⟨⟨i, h16⟩, BitVec.eq_of_toNat_eq ?_⟩
  rw [hi, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 0x80001040 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]

/-- The two writes of the kernel fill the mailbox. -/
private theorem mailbox_filled (f g : BitVec 64 → BitVec 8) (x y : BitVec 64) {a : BitVec 64} (h : inMailbox a = true) :
    writeU64 (writeU64 f STAGE3_IPC_MSG_ADDR x) STAGE3_IPC_TAG_ADDR y a = writeU64 (writeU64 g STAGE3_IPC_MSG_ADDR x) STAGE3_IPC_TAG_ADDR y a := by
  obtain ⟨i, rfl⟩ := mailbox_cases h
  clear h
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | n + 16, h => exact absurd h (by omega)

private theorem message_sent (f : BitVec 64 → BitVec 8) (x y : BitVec 64) :
    readU64 (writeU64 (writeU64 f STAGE3_IPC_MSG_ADDR x) STAGE3_IPC_TAG_ADDR y) STAGE3_IPC_MSG_ADDR = x := by
  rw [readU64_off (by decide) (by decide) (by decide), readU64_on]

/-- What is known about the machine in which `B` starts. -/
private theorem start_of_B (hm : Loaded m) {j : Nat} (h : BStarts j m) : UserState .B (after j m) ∧
    (after j m).pc = DOMB_VA_CODE ∧ (after j m).regs = (fun _ => 0#64) ∧ (after j m).mepc = DOMB_VA_CODE ∧
    (after j m).mcause = CAUSE_ECALL_U ∧ (after j m).mtval = 0#64 ∧
    (∀ a, Dom.B.own a = true → (after j m).mem a = m a) ∧
    ∃ f, (after j m).mem = writeU64 (writeU64 f STAGE3_IPC_MSG_ADDR (message (after j m))) STAGE3_IPC_TAG_ADDR
      (rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 (message (after j m))) := by
  obtain ⟨⟨i, n, ht, hh, hb, rfl, hu⟩, hA⟩ := h.entry hm
  have hu' := hu
  rw [after_add] at hu'
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sendResult _ n ht hh hu'
  have hc : (after i m).mcause = CAUSE_ECALL_U := by
    rcases hh.done with x | x | x
    · exact absurd (x.2.2.1.symm.trans hu'.satp) (by decide)
    · exact absurd (x.1.satp.symm.trans hu'.satp) (by decide)
    · exact x.2.1
  refine ⟨hu, ?_⟩
  rw [after_add]
  have hmsg : message (runStage3 n (after i m)) = (after i m).regs 10#5 := by
    unfold message; rw [r6]; exact message_sent _ _ _
  refine ⟨r1, r2, r3, r4, r5.trans (ht.tval hc), fun a ha => ?_, (after i m).mem, by rw [hmsg]; exact r6⟩
  rw [hh.mem n (Nat.le_refl _) a (not_mailbox (.inr (.inl ha)))]
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hb
  have hp := handles_pos ht hh
  rw [mem_stays hm (not_mailbox (.inr (.inl ha))) (own_data (by decide) ha) (Nat.le_refl _) e fun x hx => hA _ (by omega) (by omega)]
  exact ((bootRuns m hm).2.2.2 _ (Nat.le_refl _)).2.2 a (.inr (.inl ha))

/-- **`B` starts as it was loaded**, code and data, with all registers 0, whatever `A` has done. -/
theorem B_stays_as_loaded (hm : Loaded m) {j : Nat} (h : BStarts j m) :
    (∀ a, Dom.B.own a = true → (after j m).mem a = m a) ∧ (after j m).regs = (fun _ => 0#64) ∧ (after j m).pc = DOMB_VA_CODE :=
  have x := start_of_B hm h
  ⟨x.2.2.2.2.2.2.1, x.2.2.1, x.2.1⟩

/-- **`B` is as it was loaded until it runs.** After any number of instructions before which `B` has not run, those of the kernel
    included, the memory of `B` is as it was loaded. This also covers the time in which the kernel hands over to `B`. -/
theorem B_untouched (hm : Loaded m) {k : Nat} (hk : ∀ i, i < k → ¬ Running .B (after i m)) (a : BitVec 64)
    (ha : Dom.B.own a = true) : (after k m).mem a = m a := by
  induction k with
  | zero => exact ((bootRuns m hm).2.2.2 0 (Nat.zero_le _)).2.2 a (.inr (.inl ha))
  | succ k ih =>
    rcases Nat.lt_or_ge k BOOT_STEPS with x | x
    · exact ((bootRuns m hm).2.2.2 (k + 1) x).2.2 a (.inr (.inl ha))
    · rcases course hm k x with y | ⟨j, hj, ⟨_, _, _, _, _, _, hu⟩, _, _⟩
      · rw [((y k x (Nat.le_refl _)).step hm x).2 a (not_mailbox (.inr (.inl ha))) (own_data (by decide) ha),
          ih fun i hi => hk i (by omega)]
      · exact absurd hu.isRunning (hk j (by omega))

/-- **What the message is.** `B` starts only because `A` has called `SYS_IPC_SEND_MAC`, and the message is what `A` had in `a0`. -/
theorem the_message (hm : Loaded m) {j : Nat} (h : BStarts j m) : ∃ i, i < j ∧ TrapState .A (after i m) ∧
    (after i m).mcause = CAUSE_ECALL_U ∧ (after i m).regs 17#5 = SYS_IPC_SEND_MAC ∧ message (after j m) = (after i m).regs 10#5 := by
  obtain ⟨⟨i, n, ht, hh, hb, rfl, hu⟩, _⟩ := h.entry hm
  have hu' := hu
  rw [after_add] at hu'
  refine ⟨i, Nat.lt_add_of_pos_right (handles_pos ht hh), ht, ?_⟩
  rcases hh.done with x | x | x
  · exact absurd (x.2.2.1.symm.trans hu'.satp) (by decide)
  · exact absurd (x.1.satp.symm.trans hu'.satp) (by decide)
  · refine ⟨x.2.1, x.2.2.1, ?_⟩
    rw [after_add]; unfold message
    rw [(sendResult _ n ht hh hu').2.2.2.2.2]; exact message_sent _ _ _

private theorem B_writes (i : Nat) : ∀ st : Stage3State, UserState .B st → (runStage3 i st).privMode = PRIV_U →
    ∀ a, Dom.B.data a = false → (runStage3 i st).mem a = st.mem a := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro st hs hp a ha
    cases i with
    | zero => rfl
    | succ i =>
      obtain ⟨s1, s2, _⟩ := stepUser .B st hs
      change (runStage3 i (stepStage3 st)).privMode = _ at hp
      show (runStage3 i (stepStage3 st)).mem a = _
      rw [← s2 a ha]
      rcases s1 with s1 | s1
      · exact ih i (Nat.lt_succ_self i) _ s1 hp a ha
      · obtain ⟨n, _, hn⟩ := handlerRuns .B _ s1
        rcases Nat.lt_or_ge i n with hi | hi
        · exact absurd ((hn.mode i hi).symm.trans hp) (by decide)
        · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi
          rw [runStage3_add] at hp ⊢
          rcases hn.done with x | x | x
          · rw [run_halted x.1, x.2.1]
          · rw [ih e (by omega) _ x.1 hp a ha, x.2.1]
          · cases x.1

/-- **The mailbox stays as it is while `B` runs.** Whenever `B` is running, the message, the tag and all other memory outside the
    data page of `B` are as they were at any earlier moment at which it ran. -/
theorem mailbox_stays (hm : Loaded m) {j k : Nat} (hjk : j ≤ k) (hj : Running .B (after j m)) (hk : Running .B (after k m))
    (a : BitVec 64) (ha : Dom.B.data a = false) : (after k m).mem a = (after j m).mem a := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
  have hb : BOOT_STEPS ≤ j := by
    rcases Nat.lt_or_ge j BOOT_STEPS with x | x
    · exact absurd hj.2 ((bootRuns m hm).2.2.2 j (Nat.le_of_lt x)).1
    · exact x
  rw [after_add] at hk ⊢
  rcases course hm j hb with x | ⟨_, h1, _, _, x⟩
  · exact absurd hj (x j hb (Nat.le_refl _)).A_not_B
  · cases x j h1 with
    | user h => exact B_writes i _ h hk.1 a ha
    | kernel l n ht hh h3 h4 =>
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h3
      have := hh.mode e (by omega)
      rw [← after_add] at this
      exact absurd (this.symm.trans hj.1) (by decide)
    | halted h _ => rw [run_halted h]

/-- **`B` learns only the message.** Start the machine twice with the same program `B` and any two programs `A`, which may do
    different things for different times. If `B` starts in both, after `j` and `j'` instructions, and the mailbox holds the same message, then
    from there on both machines agree for ever, after every instruction and those of the kernel included, in the program counter,
    all registers, the control registers in `Same`, all memory outside `A`'s pages, and the bytes sent since. -/
theorem B_learns_only_the_message (m m' : BitVec 64 → BitVec 8) (h : Loaded m) (h' : Loaded m')
    (he : ∀ a, Dom.B.own a = true → m a = m' a) (j j' : Nat) (hj : BStarts j m) (hj' : BStarts j' m')
    (hm : message (after j m) = message (after j' m')) (k : Nat) :
    Same Dom.A.own (after j m).uartTx (after j' m').uartTx (after (j + k) m) (after (j' + k) m') := by
  obtain ⟨u, a1, a2, a3, a4, a5, a6, f, a7⟩ := start_of_B h hj
  obtain ⟨u', b1, b2, b3, b4, b5, b6, f', b7⟩ := start_of_B h' hj'
  rw [after_add, after_add]
  refine lockstep .B _ _ k _ _ u ?_ fun i _ x => by cases x.1
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := u.pmp
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8⟩ := u'.pmp
  exact {
    pc := a1.trans b1.symm, regs := a2.trans b2.symm, mepc := a3.trans b3.symm, mcause := a4.trans b4.symm, mtval := a5.trans b5.symm
    pmpcfg0 := p0.trans q0.symm, pmpaddr0 := p1.trans q1.symm, pmpaddr1 := p2.trans q2.symm, pmpaddr2 := p3.trans q3.symm
    pmpaddr3 := p4.trans q4.symm, pmpaddr4 := p5.trans q5.symm, pmpaddr5 := p6.trans q6.symm, pmpaddr6 := p7.trans q7.symm
    pmpaddr7 := p8.trans q8.symm
    mstatus := u.mstatus.trans u'.mstatus.symm, mtvec := u.mtvec.trans u'.mtvec.symm, satp := u.satp.trans u'.satp.symm
    priv := u.priv.trans u'.priv.symm, halted := u.running.1.trans u'.running.1.symm
    trapped := u.running.2.trans u'.running.2.symm
    uart := ⟨[], (List.append_nil _).symm, (List.append_nil _).symm⟩
    mem := fun a ha hA => by
      cases hB : Dom.B.own a
      · cases hM : inMailbox a
        · rw [u.mem a ha hA hB hM, u'.mem a ha hA hB hM]
        · rw [a7, b7, hm]; exact mailbox_filled _ _ _ _ hM
      · rw [a6 a hB, b6 a hB, he a hB] }

end PhysProofOS.Isolation
