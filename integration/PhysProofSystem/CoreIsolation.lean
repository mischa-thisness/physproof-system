import PhysProofOS.Isolation
import PhysProofOS.IsolationLimits
import PhysProofSoC.Core64Correct

/-!
# PhysProofSystem.CoreIsolation — what the two programs can and cannot do to each other, on the processor

`PhysProofOS.Isolation` is about the ISA model. Here the same is said of the circuit `PhysProofSoC.Core64.core` that starts from
reset with the kernel and two arbitrary programs in its memory.

* Integrity holds in every clock cycle, not only between two instructions. Only the statement about the mailbox
  (`core_mailbox_stays`) is about the starts of instructions of the second program.
* Confidentiality is about the states in which an instruction starts, and about the bytes sent to the UART.

The model's side is `PhysProofOS.Isolation`. The circuit's side is `core_window`: one instruction changes the RAM at most once.

What this does not say:

* **Time.** Nothing here says that the two runs in a confidentiality theorem take the same number of cycles. Instruction `n` can
  start in different cycles. A program cannot read a clock, but what an observer outside sees of the timing is not covered.
* The limits of `PhysProofOS.Isolation` hold here too: the first program can keep the second one from ever running, and the kernel
  confirms some changed messages, because its tag covers the message only modulo `2^61 - 1` (`PhysProofOS.IsolationLimits`).
* Registers of the circuit that no instruction can read, such as the outputs of the memory banks, are not compared.
* The registers `x1` to `x31` and all memory outside the kernel image and the two programs are 0 at the start. A reset clears neither.
-/

namespace PhysProofSystem.CoreIsolation

open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc PhysProofOS.Isolation
open PhysProofSoC.Hdl PhysProofSoC.Core64

/-! ### The circuit from reset -/

/-- The circuit has just been reset, its registers `x1` to `x31` are 0, and its memory has the contents `m`. -/
structure PoweredOn (s : State R M) (m : BitVec 64 → BitVec 8) : Prop where
  reset : ∀ {w} (r : R w), s.reg r = core.init r
  regs  : ∀ r, r ≠ 0#5 → s.mem .regs r = 0#64
  ram   : ∀ a, inDram a = true → ramByte s a = m a

variable {s s' : State R M} {m m' : BitVec 64 → BitVec 8}

theorem PoweredOn.sync (h : PoweredOn s m) : Sync s (start m) where
  rel := ⟨h.reset .pc, h.regs, h.ram, (reset_sync h.reset).rel.csr, h.reset .priv⟩
  phase := h.reset .phase
  phys _ := h.reset .physical
  legal := csrLegal_reset [] [] []
  pc := (reset_sync h.reset).pc

/-- There is such a circuit for any contents of the memory. -/
theorem poweredOn_exists (m : BitVec 64 → BitVec 8) : ∃ s, PoweredOn s m := by
  refine ⟨{ reg := fun r => core.init r
            mem := fun {_ _} x => match x with
              | .regs => fun _ => 0#64
              | .bank i => fun row => m (0x80000000#64 + BitVec.ofNat 64 (8 * row.toNat + i.val)) },
    fun _ => rfl, fun _ _ => rfl, fun a ha => ?_⟩
  show m _ = _
  congr 1
  rw [show inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) from rfl] at ha
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def] at ha
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at *
  omega

/-- The programs can be anything: for all contents `p` of their pages there is a memory with the kernel as the loader leaves it. -/
theorem loaded_exists (p : BitVec 64 → BitVec 8) :
    ∃ m, Loaded m ∧ ∀ (d : Dom) (a : BitVec 64), d.own a = true → m a = p a := by
  refine ⟨fun a => if Dom.A.own a || Dom.B.own a then p a else resetMem a, fun a _ hA hB => ?_, fun d a h => ?_⟩
  · simp only [hA, hB]; rfl
  · cases d <;> simp [h]

theorem after_succ (n : Nat) (m : BitVec 64 → BitVec 8) : after (n + 1) m = stepStage3 (after n m) := by
  have h (n : Nat) (st : Stage3State) : runStage3 (n + 1) st = stepStage3 (runStage3 n st) := by
    induction n generalizing st with
    | zero => rfl
    | succ n ih => exact ih (stepStage3 st)
  exact h n _

/-! ### The instructions in the run of the circuit -/

/-- The instruction with the number `n` starts in the cycle `b n`: there the circuit shows the state of the model after `n` steps
    and has sent the same bytes. In all cycles up to the start of the next one the RAM is as before or as after the instruction. -/
structure Schedule (s : State R M) (m : BitVec 64 → BitVec 8) (b : Nat → Nat) : Prop where
  zero : b 0 = 0
  next : ∀ n, b n < b (n + 1) ∧ b (n + 1) ≤ b n + 75
  sync : ∀ n, Sync (core.run (b n) s) (after n m)
  sent : ∀ n, (after n m).uartTx = sent (b n) s
  ram  : ∀ n, ∃ j, b n ≤ j ∧ j ≤ b (n + 1) ∧
    (∀ c, b n ≤ c → c ≤ j → ∀ a, inDram a = true → ramByte (core.run c s) a = (after n m).mem a) ∧
    (∀ c, j < c → c ≤ b (n + 1) → ∀ a, inDram a = true → ramByte (core.run c s) a = (after (n + 1) m).mem a)

theorem step_of {n c : Nat} (h : Sync (core.run c s) (after n m) ∧ (after n m).uartTx = sent c s) :
    ∃ d, (Sync (core.run d s) (after (n + 1) m) ∧ (after (n + 1) m).uartTx = sent d s) ∧ (c < d ∧ d ≤ c + 75) ∧ ∃ j, c ≤ j ∧ j ≤ d ∧
      (∀ i, c ≤ i → i ≤ j → ∀ a, inDram a = true → ramByte (core.run i s) a = (after n m).mem a) ∧
      (∀ i, j < i → i ≤ d → ∀ a, inDram a = true → ramByte (core.run i s) a = (after (n + 1) m).mem a) := by
  obtain ⟨d, d1, d2, d3, d4, j, j1, j2, j3⟩ := core_window h.1
  rw [← after_succ] at d3 d4
  refine ⟨c + d, ⟨by rw [run_add]; exact d3, by rw [sent_add, d4, h.2]⟩, by omega, c + j, by omega, by omega,
    fun i i1 i2 a ha => ?_, fun i i1 i2 a ha => ?_⟩
  · obtain ⟨e, rfl⟩ : ∃ e, i = c + e := ⟨i - c, by omega⟩
    rw [run_add, j2 e (by omega), h.1.rel.ram a ha]
  · obtain ⟨e, rfl⟩ : ∃ e, i = c + e := ⟨i - c, by omega⟩
    rw [run_add, j3 e (by omega) (by omega), d3.rel.ram a ha]

/-- **Every run has a schedule.** The instructions follow each other at most 75 cycles apart, for ever. -/
theorem schedule_exists (h : PoweredOn s m) : ∃ b, Schedule s m b := by
  let f : (n : Nat) → { c // Sync (core.run c s) (after n m) ∧ (after n m).uartTx = sent c s } := fun n =>
    Nat.rec ⟨0, h.sync, rfl⟩ (fun _ x => ⟨Classical.choose (step_of x.2), (Classical.choose_spec (step_of x.2)).1⟩) n
  exact ⟨fun n => (f n).1, rfl, fun n => (Classical.choose_spec (step_of (f n).2)).2.1, fun n => (f n).2.1, fun n => (f n).2.2,
    fun n => (Classical.choose_spec (step_of (f n).2)).2.2⟩

variable {b b' : Nat → Nat}

theorem Schedule.mono (S : Schedule s m b) {i j : Nat} (h : i ≤ j) : b i ≤ b j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (S.next _).1)

theorem Schedule.between (S : Schedule s m b) (c : Nat) : ∃ n, b n ≤ c ∧ c < b (n + 1) := by
  induction c with
  | zero => exact ⟨0, by rw [S.zero]; exact Nat.le_refl _, by have := S.next 0; omega⟩
  | succ c ih =>
    obtain ⟨n, n1, n2⟩ := ih
    by_cases x : c + 1 < b (n + 1)
    · exact ⟨n, by omega, x⟩
    · exact ⟨n + 1, by omega, by have := S.next (n + 1); omega⟩

/-- **The RAM in every cycle** between the starts of the instructions `i` and `j` is, as a whole, the memory of the model after some
    number of steps from `i` to `j`. -/
theorem Schedule.every (S : Schedule s m b) {i j c : Nat} (h1 : b i ≤ c) (h2 : c ≤ b j) :
    ∃ n, i ≤ n ∧ n ≤ j ∧ ∀ a, inDram a = true → ramByte (core.run c s) a = (after n m).mem a := by
  have low {n : Nat} (x : c < b (n + 1)) : i ≤ n := by
    by_cases y : i ≤ n
    · exact y
    · have := S.mono (show n + 1 ≤ i by omega); omega
  have high {n : Nat} (x : b n < c) : n + 1 ≤ j := by
    by_cases y : n + 1 ≤ j
    · exact y
    · have := S.mono (show j ≤ n by omega); omega
  obtain ⟨n, n1, n2⟩ := S.between c
  obtain ⟨k, k1, k2, k3, k4⟩ := S.ram n
  by_cases x : b n = c
  · by_cases y : n ≤ j
    · exact ⟨n, low n2, y, fun a ha => by rw [← x]; exact (S.sync n).rel.ram a ha⟩
    · have := S.mono (show j + 1 ≤ n by omega); have := S.next j; omega
  · have := high (n := n) (by omega)
    by_cases y : c ≤ k
    · exact ⟨n, low n2, by omega, k3 c n1 y⟩
    · exact ⟨n + 1, by have := low n2; omega, this, k4 c (by omega) (by omega)⟩

/-! ### Integrity, in every cycle -/

/-- The circuit runs the program `d`: user mode with the address space of `d`. -/
def CoreRunning (d : Dom) (s : State R M) : Prop := s.reg .priv = PRIV_U ∧ s.reg (.csr .satp) = d.satp

theorem running_iff {st : Stage3State} (h : Sync s st) (d : Dom) : CoreRunning d s ↔ Running d st := by
  unfold CoreRunning Running; rw [h.rel.priv, h.rel.csr]; rfl

theorem dram_of {a lo hi : BitVec 64} (h : (decide (lo ≤ a) && decide (a ≤ hi)) = true) (h1 : 0x80000000 ≤ lo.toNat)
    (h2 : hi.toNat < 0x80010000) : inDram a = true := by
  rw [show inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) from rfl]
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def] at h ⊢
  rw [show (0x80000000#64).toNat = 0x80000000 from rfl, show (0x80010000#64).toNat = 0x80010000 from rfl]
  omega

theorem code_dram {d : Dom} {a : BitVec 64} (h : d.code a = true) : inDram a = true := by
  cases d <;> exact dram_of h (by decide) (by decide)

theorem own_dram {d : Dom} {a : BitVec 64} (h : d.own a = true) : inDram a = true := by
  unfold Dom.own at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact code_dram h
  · cases d <;> exact dram_of h (by decide) (by decide)

/-- **Code never changes.** In every cycle the code pages of both programs and of the kernel are as they were loaded. -/
theorem core_code (hm : Loaded m) (S : Schedule s m b) (c : Nat) {a : BitVec 64}
    (ha : Dom.A.code a = true ∨ Dom.B.code a = true ∨ inKernelCode a = true) : ramByte (core.run c s) a = m a := by
  obtain ⟨n, n1, n2⟩ := S.between c
  obtain ⟨k, _, _, h⟩ := S.every n1 (Nat.le_of_lt n2)
  have hd : inDram a = true := by
    rcases ha with h | h | h
    · exact code_dram h
    · exact code_dram h
    · exact dram_of h (by decide) (by decide)
  rw [h a hd]
  exact (integrity m hm k).2.2.1 a ha

/-- **The first program cannot change the second one.** Up to the start of any instruction `n` before which the kernel has not
    switched to the second program, the memory of that program is as it was loaded, in every cycle. `core_B_untouched` covers the
    time from the switch to the first instruction of that program. -/
theorem core_integrity_B (hm : Loaded m) (S : Schedule s m b) {n : Nat}
    (hn : ∀ i, i ≤ n → (core.run (b i) s).reg (.csr .satp) ≠ SATP_DOMB) {c : Nat} (hc : c ≤ b n) {a : BitVec 64}
    (ha : Dom.B.own a = true) : ramByte (core.run c s) a = m a := by
  obtain ⟨k, _, k2, h⟩ := S.every (i := 0) (by rw [S.zero]; exact Nat.zero_le _) hc
  rw [h a (own_dram ha)]
  exact (integrity m hm k).1 (fun x => hn k k2 (((S.sync k).rel.csr .satp).trans x)) a ha

/-- **The second program cannot change the first one.** From the start of an instruction of the second program on, the memory of
    the first one stays as it is, in every cycle. -/
theorem core_integrity_A (hm : Loaded m) (S : Schedule s m b) {j : Nat}
    (hj : CoreRunning .B (core.run (b j) s)) {c : Nat} (hc : b j ≤ c) {a : BitVec 64} (ha : Dom.A.own a = true) :
    ramByte (core.run c s) a = ramByte (core.run (b j) s) a := by
  obtain ⟨n, _, n2⟩ := S.between c
  obtain ⟨k, k1, _, h⟩ := S.every hc (Nat.le_of_lt n2)
  rw [h a (own_dram ha), (S.sync j).rel.ram a (own_dram ha)]
  exact (integrity m hm k).2.1 j k1 ((running_iff (S.sync j) .B).mp hj) a ha

/-- **Neither program can change the kernel.** From the end of the boot on, all memory outside the two programs and the mailbox
    has the contents that the kernel gave it, in every cycle. -/
theorem core_integrity_kernel (hm : Loaded m) (S : Schedule s m b) {c : Nat} (hc : b BOOT_STEPS ≤ c)
    {a : BitVec 64} (hd : inDram a = true) (hA : Dom.A.own a = false) (hB : Dom.B.own a = false) (hx : inMailbox a = false) :
    ramByte (core.run c s) a = bootMem a := by
  obtain ⟨n, _, n2⟩ := S.between c
  obtain ⟨k, k1, _, h⟩ := S.every hc (Nat.le_of_lt n2)
  rw [h a hd]
  exact (integrity m hm k).2.2.2 k1 a hd hA hB hx

/-! ### Confidentiality, from instruction to instruction -/

/-- The control registers that the kernel uses. The others are the counters, which only the kernel could read, and registers that
    it never touches. -/
def kernelCsr : Csr → Bool
  | .mstatus | .mtvec | .mepc | .mcause | .mtval | .pmpcfg0 | .pmpaddr _ | .satp => true
  | _ => false

/-- Two circuits at the start of an instruction agree in phase, program counter, registers, mode, the control registers in
    `kernelCsr` and all memory outside `hid`. -/
structure SameCore (hid : BitVec 64 → Bool) (s t : State R M) : Prop where
  phase : s.reg .phase = t.reg .phase
  pc    : s.reg .pc = t.reg .pc
  regs  : ∀ r, r ≠ 0#5 → s.mem .regs r = t.mem .regs r
  priv  : s.reg .priv = t.reg .priv
  csr   : ∀ c, kernelCsr c = true → s.reg (.csr c) = t.reg (.csr c)
  ram   : ∀ a, inDram a = true → hid a = false → ramByte s a = ramByte t a

theorem sameCore {hid : BitVec 64 → Bool} {u v : List (BitVec 8)} {st st' : Stage3State} (h : Sync s st) (h' : Sync s' st')
    (e : Same hid u v st st') : SameCore hid s s' where
  phase := by rw [h.phase, h'.phase, e.halted]
  pc := by rw [h.rel.pc, h'.rel.pc, e.pc]
  regs r hr := by rw [h.rel.regs r hr, h'.rel.regs r hr, e.regs]
  priv := by rw [h.rel.priv, h'.rel.priv, e.priv]
  csr c hc := by
    rw [h.rel.csr, h'.rel.csr]
    cases c
    case pmpaddr i =>
      revert i; apply fin8
      · exact fun _ => e.pmpaddr0
      · exact fun _ => e.pmpaddr1
      · exact fun _ => e.pmpaddr2
      · exact fun _ => e.pmpaddr3
      · exact fun _ => e.pmpaddr4
      · exact fun _ => e.pmpaddr5
      · exact fun _ => e.pmpaddr6
      · exact fun _ => e.pmpaddr7
    case mstatus => exact e.mstatus
    case mtvec => exact e.mtvec
    case mepc => exact e.mepc
    case mcause => exact e.mcause
    case mtval => exact e.mtval
    case pmpcfg0 => exact e.pmpcfg0
    case satp => exact e.satp
    all_goals exact absurd hc (by decide)
  ram a ha hh := by rw [h.rel.ram a ha, h'.rel.ram a ha]; exact e.mem a ha hh

/-- **The first program learns nothing about the second one.** Two circuits with the same first program and any two second programs
    agree at the start of every instruction until the second program runs, and have sent the same bytes. -/
theorem core_A_learns_nothing (hm : Loaded m) (hm' : Loaded m') (he : ∀ a, Dom.A.own a = true → m a = m' a)
    (S : Schedule s m b) (S' : Schedule s' m' b') {n : Nat} (hn : ∀ j, j ≤ n → ¬ CoreRunning .B (core.run (b j) s)) :
    SameCore Dom.B.own (core.run (b n) s) (core.run (b' n) s') ∧ sent (b n) s = sent (b' n) s' := by
  have e := A_learns_nothing m m' hm hm' he n fun j hj x => hn j hj ((running_iff (S.sync j) .B).mpr x)
  obtain ⟨x, x1, x2⟩ := e.uart
  exact ⟨sameCore (S.sync n) (S'.sync n) e, by rw [← S.sent n, ← S'.sent n, x1, x2]⟩

/-- The second program starts with the instruction `j`. -/
def CoreBStarts (s : State R M) (b : Nat → Nat) (j : Nat) : Prop :=
  CoreRunning .B (core.run (b j) s) ∧ ∀ i, i < j → ¬ CoreRunning .B (core.run (b i) s)

/-- The word in the mailbox. -/
def coreMessage (s : State R M) : BitVec 64 := readU64 (ramByte s) STAGE3_IPC_MSG_ADDR

theorem coreMessage_eq {st : Stage3State} (h : Sync s st) : coreMessage s = message st := by
  unfold coreMessage message readU64
  rw [h.rel.ram _ (by decide), h.rel.ram _ (by decide), h.rel.ram _ (by decide), h.rel.ram _ (by decide), h.rel.ram _ (by decide),
    h.rel.ram _ (by decide), h.rel.ram _ (by decide), h.rel.ram _ (by decide)]

theorem bStarts (S : Schedule s m b) {j : Nat} (h : CoreBStarts s b j) : BStarts j m :=
  ⟨(running_iff (S.sync j) .B).mp h.1, fun i hi x => h.2 i hi ((running_iff (S.sync i) .B).mpr x)⟩

/-- **The second program learns only the message about the first one.** Two circuits with the same second program and any two first
    programs that hand over the same word agree at the start of every instruction from the first one of the second program on, and
    send the same bytes from there on. -/
theorem core_B_learns_only_the_message (hm : Loaded m) (hm' : Loaded m')
    (he : ∀ a, Dom.B.own a = true → m a = m' a) (S : Schedule s m b) (S' : Schedule s' m' b') {j j' : Nat}
    (hj : CoreBStarts s b j) (hj' : CoreBStarts s' b' j') (hw : coreMessage (core.run (b j) s) = coreMessage (core.run (b' j') s'))
    (k : Nat) : SameCore Dom.A.own (core.run (b (j + k)) s) (core.run (b' (j' + k)) s') ∧
      ∃ x, sent (b (j + k)) s = sent (b j) s ++ x ∧ sent (b' (j' + k)) s' = sent (b' j') s' ++ x := by
  rw [coreMessage_eq (S.sync j), coreMessage_eq (S'.sync j')] at hw
  have e := B_learns_only_the_message m m' hm hm' he j j' (bStarts S hj) (bStarts S' hj') hw k
  obtain ⟨x, x1, x2⟩ := e.uart
  exact ⟨sameCore (S.sync _) (S'.sync _) e, x, by rw [← S.sent, ← S.sent, x1], by rw [← S'.sent, ← S'.sent, x2]⟩

/-- **The second program is as it was loaded until it runs**, in every cycle up to the start of its first instruction `j`. -/
theorem core_B_untouched (hm : Loaded m) (S : Schedule s m b) {j : Nat} (hj : CoreBStarts s b j) {c : Nat} (hc : c ≤ b j)
    {a : BitVec 64} (ha : Dom.B.own a = true) : ramByte (core.run c s) a = m a := by
  obtain ⟨k, _, k2, h⟩ := S.every (i := 0) (by rw [S.zero]; exact Nat.zero_le _) hc
  rw [h a (own_dram ha)]
  exact B_untouched hm (fun i hi => (bStarts S hj).2 i (by omega)) a ha

/-- **The mailbox stays as it is while the second program runs**: at the start of each of its instructions, the memory outside its
    data page is as it was at the start of any earlier one. -/
theorem core_mailbox_stays (hm : Loaded m) (S : Schedule s m b) {j k : Nat} (hjk : j ≤ k) (hj : CoreRunning .B (core.run (b j) s))
    (hk : CoreRunning .B (core.run (b k) s)) {a : BitVec 64} (hd : inDram a = true) (ha : Dom.B.data a = false) :
    ramByte (core.run (b k) s) a = ramByte (core.run (b j) s) a := by
  rw [(S.sync k).rel.ram a hd, (S.sync j).rel.ram a hd]
  exact mailbox_stays hm hjk ((running_iff (S.sync j) .B).mp hj) ((running_iff (S.sync k) .B).mp hk) a ha

/-- There is a circuit in which the second program starts, so the theorems about it are not empty. -/
theorem core_reaches_B : ∃ s m b j, Loaded m ∧ PoweredOn s m ∧ Schedule s m b ∧ CoreBStarts s b j := by
  obtain ⟨hm, _, _, _, hB, _⟩ := two_starts
  obtain ⟨s, h⟩ := poweredOn_exists (image sends1 asks)
  obtain ⟨b, S⟩ := schedule_exists h
  exact ⟨s, _, b, 169, hm, h, S, (running_iff (S.sync _) .B).mpr hB.1,
    fun i hi x => hB.2 i hi ((running_iff (S.sync i) .B).mp x)⟩

end PhysProofSystem.CoreIsolation
