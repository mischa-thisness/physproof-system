import PhysProofOS.RoundRobinIsolation

/-!
# PhysProofOS.RoundRobinNoTimer — timer-assumption-free multi-switch round-robin confidentiality

Removes the lockstep timer-expiry alignment hypothesis (`hTicks`) from both multi-switch
confidentiality theorems of `PhysProofOS.RoundRobinIsolation` on `PhysProofISA.Stage3Clint.stepClint`
by indexing only **carried-out instructions** (`Exec d`, skipping steps at which Domain `d` is in
U-mode but the CLINT timer has already expired and only the timer interrupt is taken):

* **Carried-out instructions (`Exec`, `Instructions`):** `Exec d mem r0 smps t` holds iff Domain `d`
  is executing in U-mode (`RRRunning d`) at step `t` and the CLINT timer has not expired
  (`BitVec.ult (smps t).tick (afterClint t mem r0 smps).mtimecmp = true`). `Instructions d mem r0 smps s N`
  asserts that `s 0 < s 1 < ... < s N` are the exact steps of Domain `d`'s first `N + 1` carried-out
  instructions, with no carried-out instructions of `d` skipped in between.
* **Domain A confidentiality without any timer assumption (`A_learns_nothing_no_timer`):** for ANY
  two reset memories (`RRRomLoaded`) agreeing on `Dom.A.own`, ANY two initial GPR files `r0, r0'`,
  ANY two sample/timer streams `smps1, smps2` (zero `hTicks` assumption!), and ANY `N`, Domain A's
  observable state (`RRDomViewEq .A`: `pc`, all 32 GPRs `x0..x31`, `Dom.A.own`, and the IPC mailbox)
  is bit-for-bit identical at `(s1 N, s2 N)`.
* **Domain B confidentiality without any timer assumption (`B_learns_only_the_mailbox_no_timer`):**
  for ANY two reset memories (`RRRomLoaded`) agreeing on `Dom.B.own`, ANY two initial GPR files
  `r0, r0'`, ANY two sample/timer streams `smps1, smps2` (zero `hTicks` assumption!), and ANY `N`,
  assuming the IPC mailbox agrees at each of Domain B's carried-out instructions `0..N`, Domain B's
  observable state (`RRDomViewEq .B`: `pc`, all 32 GPRs `x0..x31`, `Dom.B.own`, and the IPC mailbox)
  is bit-for-bit identical at `(s1 N, s2 N)`. (Even if the timer fires immediately upon Domain B's
  first entry before instruction `0` is carried out, Domain B's initial `pc`, `regs`, and private
  RAM do not depend on the mailbox, so mailbox equality at first entry before instruction `0` is not
  needed.)
* **Equal-progress theorems (`A_gets_equally_far`, `A_gets_equally_far_and_learns_nothing`,
  `B_gets_equally_far`, `B_gets_equally_far_and_learns_only_the_mailbox`):** discharge the
  "both runs reach `N`" hypothesis whenever run 2 follows any `ValidSchedule` without 64-bit
  `mtime` wrap (`75 * (RR_BOOT_STEPS + 8723 * N) + 8192 < 2 ^ 64` for Domain A;
  `75 * (17964 + 8723 * N) + 8192 < 2 ^ 64` plus mailbox agreement on prior carried-out
  instructions `i < N` for Domain B), with an explicit linear step bound `s2 N ≤ base + 8723 * N`.
* **Concrete non-vacuity witnesses (`roundRobin_no_timer_instructions_witness`,
  `rr_jal0_multi_switch_execs`, `rr_msg_multi_switch_execs`,
  `roundRobin_no_timer_ipc_pair_witness`):** the first three prove single runs with real
  `A → B → A` and `B → A → B` preemptive context switches (on `roundRobin_multi_switch_witness`, on
  universal `jal x0, 0`, and on a universal 4-instruction strict-MAC IPC send/verify pair
  `rrMsgDomA`/`rrMsgDomB` under every `ValidSchedule`); `roundRobin_no_timer_ipc_pair_witness`
  builds pairs of runs (`mem1 ≠ mem2` differing in an unobserved private RAM byte of the peer
  domain, under arbitrary `ValidSchedule`s `smps1, smps2`) where BOTH runs execute a real context
  switch BEFORE the compared instruction (`A → B → A` for Domain A's pair; `B → A → B` for Domain
  B's pair) AND send + verify the strict-MAC IPC message (`msg = 42`, `tag = tagOf 42`, `a0 = 1`,
  UART `"IPC_MAC_"`), directly instantiating both `A_learns_nothing_no_timer` and
  `B_learns_only_the_mailbox_no_timer`.

What this does not say:
* **Both runs must reach the `N`-th carried-out instruction:** `A_learns_nothing_no_timer` and
  `B_learns_only_the_mailbox_no_timer` take `Instructions` for both runs as hypotheses. Separately,
  `A_gets_equally_far` and `B_gets_equally_far` prove that run 2 reaches `N` whenever run 1 does,
  under any `ValidSchedule` satisfying the 64-bit `mtime` non-wrap bound (and, for Domain B,
  mailbox agreement on prior carried-out instructions `i < N`).
* **Timing side channels:** comparisons are indexed by carried-out instructions (`s1 N`, `s2 N`),
  not wall-clock step or cycle counts.
* **Domain B message arrival timing:** Domain B can poll `SYS_IPC_VERIFY_MAC`, so B learns both the
  mailbox contents and which of its carried-out instructions observes the message arrive; the theorem
  explicitly assumes the mailbox agrees at each of B's carried-out instructions `0..N`.
* **Fixed public MAC keys:** `STAGE3_WC_K1` and `STAGE3_WC_K2` are fixed public constants in the
  kernel ROM; authenticity provides no defense against an adversary who knows them.
* **Serial / UART output:** UART bytes are not part of `RRDomViewEq`.
* **ISA model scope:** these theorems hold on the TLB-free `stepClint` model; RTL circuit lifting on
  `Core64Clint.coreClint` is proved in `PhysProofSystem.CoreRoundRobinNoTimer`.
-/

namespace PhysProofOS.RoundRobin

open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq PhysProofISA.Stage3Clint
open PhysProofOS.Stage3Sv39Ipc
open PhysProofOS.PreemptStrict (afterClint afterClint_add startClint ValidSchedule inPtPages inVaultFixed
  inMailbox cleanPtMem CAUSE_MTI SENTINEL_TAG textIpc textMac P61_BV)
open PhysProofOS.Isolation (Dom)

/-! ### PC alignment helpers -/

private theorem aligned_iff {v : BitVec 64} : jumpMisaligned v = false ↔ v.toNat % 4 = 0 := by
  rw [jumpMisaligned, bne_eq_false_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_and]
  show v.toNat &&& (2 ^ 2 - 1) = 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem mask_mod (v : BitVec 64) : (v &&& ~~~3#64).toNat % 4 = 0 :=
  aligned_iff.mp (jumpMisaligned_mask v)

private theorem legalEpc_of_aligned {v : BitVec 64} (h : jumpMisaligned v = false) : legalEpc v = v := by
  rw [jumpMisaligned, bne_eq_false_iff_eq] at h
  unfold legalEpc
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := congrArg (fun x => x.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases h3 : (3#64).getLsbD i <;> simp_all

private theorem irqHandler_aligned (t : BitVec 64) (c : BitVec 4) :
    jumpMisaligned (irqHandler t c) = false := by
  rw [aligned_iff]; unfold irqHandler
  have h := mask_mod t
  rw [BitVec.toNat_add]
  split
  · have : (BitVec.zeroExtend 64 c <<< 2).toNat % 4 = 0 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    omega
  · simp only [BitVec.toNat_zero]; omega

private theorem bump_pc (st : Stage3State) : (bumpDataWalk (running st)).pc = st.pc := by
  unfold bumpDataWalk running bumpWalk; repeat' split
  all_goals rfl

private theorem stepClint_aligned (i : Sample) (m : ClintState) (h : jumpMisaligned m.irq.base.pc = false) :
    jumpMisaligned (stepClint i m).irq.base.pc = false := by
  have hn := jumpMisaligned_next h
  unfold stepClint
  split
  · unfold ClintState.access; dsimp only
    split <;> (simp only [bump_pc]; exact hn)
  · show jumpMisaligned (stepIrq (m.lines i) m.irq).base.pc = false
    unfold stepIrq
    split
    · split <;> exact h
    · split
      · exact irqHandler_aligned _ _
      · split
        · exact hn
        · exact stepStage3_pc_aligned _ h

private theorem afterClint_aligned (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    (smps : Nat → Sample) : ∀ k, jumpMisaligned (afterClint k mem r0 smps).irq.base.pc = false
  | 0 => by
    have h : (afterClint 0 mem r0 smps).irq.base.pc = (0x80000000#64 : BitVec 64) := rfl
    rw [h]; decide
  | k + 1 => by
    rw [afterClint_add k 1]
    exact stepClint_aligned _ _ (afterClint_aligned mem r0 smps k)

/-! ### Carried-out instructions & domain view -/

/-- Domain `d` carries out an instruction at step `t`: it is running in U-mode and the CLINT
    timer has not expired. -/
def Exec (d : Dom) (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    (smps : Nat → Sample) (t : Nat) : Prop :=
  RRRunning d (afterClint t mem r0 smps) ∧
  BitVec.ult (smps t).tick (afterClint t mem r0 smps).mtimecmp = true

/-- Domain `d`'s visible architectural state, including the mailbox only for Domain `A`
    (for Domain `B`, the mailbox is constrained at carried-out instructions by the caller). -/
structure View (d : Dom) (m1 m2 : ClintState) : Prop where
  user1 : RRUserState d m1
  user2 : RRUserState d m2
  pc    : m1.irq.base.pc = m2.irq.base.pc
  regs  : m1.irq.base.regs = m2.irq.base.regs
  own   : ∀ a, d.own a = true → m1.irq.base.mem a = m2.irq.base.mem a
  mbA   : d = .A → ∀ a, inMailbox a = true → m1.irq.base.mem a = m2.irq.base.mem a

theorem View.trans {d a b c} (h : View d a b) (g : View d b c) : View d a c :=
  ⟨h.user1, g.user2, h.pc.trans g.pc, h.regs.trans g.regs,
   fun x hx => (h.own x hx).trans (g.own x hx),
   fun e x hx => (h.mbA e x hx).trans (g.mbA e x hx)⟩

theorem View.symm {d a b} (h : View d a b) : View d b a :=
  ⟨h.user2, h.user1, h.pc.symm, h.regs.symm,
   fun x hx => (h.own x hx).symm,
   fun e x hx => (h.mbA e x hx).symm⟩

/-- `s 0, ..., s N` are the exact steps of Domain `d`'s first `N + 1` carried-out instructions,
    skipping all steps where only the CLINT timer interrupt is taken. -/
structure Instructions (d : Dom) (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    (smps : Nat → Sample) (s : Nat → Nat) (N : Nat) : Prop where
  first : Exec d mem r0 smps (s 0) ∧ ∀ t, t < s 0 → ¬ Exec d mem r0 smps t
  next  : ∀ i, i < N → s i < s (i + 1) ∧ Exec d mem r0 smps (s (i + 1)) ∧
    ∀ t, s i < t → t < s (i + 1) → ¬ Exec d mem r0 smps t

theorem Instructions.exec {d mem r0 smps s N} (h : Instructions d mem r0 smps s N) :
    ∀ i, i ≤ N → Exec d mem r0 smps (s i)
  | 0, _ => h.first.1
  | i + 1, hi => (h.next i hi).2.1

theorem Instructions.take {d mem r0 smps s N M} (h : Instructions d mem r0 smps s N) (hM : M ≤ N) :
    Instructions d mem r0 smps s M where
  first := h.first
  next i hi := h.next i (Nat.lt_of_lt_of_le hi hM)

/-- Least index `j ∈ (k, k']` satisfying `P`, given `P k'`. -/
theorem next_index {P : Nat → Prop} {k : Nat} : ∀ n k', k' = k + 1 + n → P k' →
    ∃ j, k < j ∧ j ≤ k' ∧ P j ∧ ∀ i, k < i → i < j → ¬ P i := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro k' hk hp
    by_cases h : ∃ i, k < i ∧ i < k' ∧ P i
    · obtain ⟨i, h1, h2, h3⟩ := h
      obtain ⟨j, a, b, c, e⟩ := ih (i - (k + 1)) (by omega) i (by omega) h3
      exact ⟨j, a, by omega, c, e⟩
    · exact ⟨k', by omega, Nat.le_refl _, hp, fun i a b c => h ⟨i, a, b, c⟩⟩

/-- Greatest index `j < bound` satisfying `P`, given `∃ i < bound, P i`. -/
private theorem prev_index {P : Nat → Prop} : ∀ bound, (∃ i, i < bound ∧ P i) →
    ∃ j, j < bound ∧ P j ∧ ∀ i, j < i → i < bound → ¬ P i := by
  intro bound
  induction bound with
  | zero => intro ⟨i, hi, _⟩; exact absurd hi (Nat.not_lt_zero i)
  | succ b ih =>
    intro h
    by_cases hb : P b
    · exact ⟨b, Nat.lt_succ_self b, hb, fun i h1 h2 => by omega⟩
    · obtain ⟨i, hi, hpi⟩ := h
      have hlt : i < b := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h1 | rfl
        · exact h1
        · exact absurd hpi hb
      obtain ⟨j, hj, hpj, hmax⟩ := ih ⟨i, hlt, hpi⟩
      exact ⟨j, Nat.lt_succ_of_lt hj, hpj, fun x hx1 hx2 => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx2) with h1 | rfl
        · exact hmax x hx1 h1
        · exact hb⟩

/-- Every step `T` where `Exec d` holds is the endpoint `s N = T` of a complete carried-out
    instruction sequence `Instructions d ... s N`. -/
theorem exists_instructions_to {d : Dom} {mem : BitVec 64 → BitVec 8}
    {r0 : BitVec 5 → BitVec 64} {smps : Nat → Sample} :
    ∀ T, Exec d mem r0 smps T →
      ∃ N s, Instructions d mem r0 smps s N ∧ s N = T := by
  intro T
  induction T using Nat.strongRecOn with
  | _ T ih =>
    intro hT
    by_cases hPrev : ∃ i, i < T ∧ Exec d mem r0 smps i
    · obtain ⟨j, hjLt, hEj, hMax⟩ := prev_index T hPrev
      obtain ⟨N', s', hI', hEnd'⟩ := ih j hjLt hEj
      refine ⟨N' + 1, fun i => if i ≤ N' then s' i else T, ?_, by simp [show ¬ (N' + 1 ≤ N') by omega]⟩
      refine ⟨?_, ?_⟩
      · simp only [Nat.zero_le, ↓reduceIte]; exact hI'.first
      · intro i hi
        by_cases hlt : i < N'
        · simp only [Nat.le_of_lt hlt, ↓reduceIte, show i + 1 ≤ N' by omega]
          exact hI'.next i hlt
        · have heq : i = N' := by omega
          rw [heq]
          simp only [Nat.le_refl, ↓reduceIte, show ¬ (N' + 1 ≤ N') by omega, hEnd']
          exact ⟨hjLt, hT, hMax⟩
    · refine ⟨0, fun _ => T, ⟨⟨hT, fun t ht hE => hPrev ⟨t, ht, hE⟩⟩, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, rfl⟩

theorem Instructions.strictMono {d mem r0 smps s N} (h : Instructions d mem r0 smps s N) :
    ∀ {i j}, i < j → j ≤ N → s i < s j := by
  intro i j hij hjN
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ j ih =>
    have hstep := (h.next j (Nat.lt_of_succ_le hjN)).1
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · exact Nat.lt_trans (ih hlt (Nat.le_of_succ_le hjN)) hstep
    · exact hstep

theorem Instructions.pos_of_lt {d mem r0 smps s N} (h : Instructions d mem r0 smps s N)
    {t : Nat} (ht : t < s N) (hE : Exec d mem r0 smps t) : 1 ≤ N := by
  cases N with
  | zero => exact absurd hE (h.first.2 t ht)
  | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)

theorem Instructions.unique {d mem r0 smps s1 s2 N}
    (h1 : Instructions d mem r0 smps s1 N) (h2 : Instructions d mem r0 smps s2 N) :
    ∀ i, i ≤ N → s1 i = s2 i := by
  intro i
  induction i with
  | zero =>
    intro _
    have hle1 : s1 0 ≤ s2 0 := Nat.le_of_not_lt fun hlt => h1.first.2 (s2 0) hlt h2.first.1
    have hle2 : s2 0 ≤ s1 0 := Nat.le_of_not_lt fun hlt => h2.first.2 (s1 0) hlt h1.first.1
    omega
  | succ i ih =>
    intro hi
    have heq := ih (by omega)
    have n1 := h1.next i hi
    have n2 := h2.next i hi
    rw [← heq] at n2
    have hle1 : s1 (i + 1) ≤ s2 (i + 1) :=
      Nat.le_of_not_lt fun hlt => n1.2.2 (s2 (i + 1)) n2.1 hlt n2.2.1
    have hle2 : s2 (i + 1) ≤ s1 (i + 1) :=
      Nat.le_of_not_lt fun hlt => n2.2.2 (s1 (i + 1)) n1.1 hlt n1.2.1
    omega

theorem Instructions.le_self {d mem r0 smps s N} (h : Instructions d mem r0 smps s N) :
    ∀ i, i ≤ N → i ≤ s i := by
  intro i
  induction i with
  | zero => intro _; exact Nat.zero_le _
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := (h.next i hi).1
    omega

private theorem running_ge_boot {d : Dom} {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r : BitVec 5 → BitVec 64) (sm : Nat → Sample) {t : Nat}
    (hr : RRRunning d (afterClint t mem r sm)) : RR_BOOT_STEPS ≤ t :=
  Classical.byContradiction fun hlt =>
    absurd ((rr_boot_userA mem hRom r sm).2.2.2.2.2.2.2.2.2.1 _ (Nat.lt_of_not_ge hlt) |>.1.symm.trans hr.1) (by decide)

/-- Between two of its carried-out instructions nothing in `View d` changes, no matter how many
    timer-expiry preemptions occur in between. -/
private theorem gap {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem) (r0 : BitVec 5 → BitVec 64)
    (smps : Nat → Sample) (d : Dom) : ∀ n k k', k' = k + n →
    RR_BOOT_STEPS ≤ k → RRRunning d (afterClint k mem r0 smps) → RRRunning d (afterClint k' mem r0 smps) →
    (∀ i, k ≤ i → i < k' → ¬ Exec d mem r0 smps i) →
    View d (afterClint k mem r0 smps) (afterClint k' mem r0 smps) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro k k' hk hB h1 h2 hNo
    have hU := rr_phase_of_running (rr_course hRom r0 smps k hB) h1
    by_cases h0 : n = 0
    · subst h0; rw [show k' = k by omega]
      exact ⟨hU, hU, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    · obtain ⟨j, a, b, c, e⟩ := next_index (P := fun t => RRRunning d (afterClint t mem r0 smps))
        (k := k) (n - 1) k' (by omega) h2
      have hT : BitVec.ult (smps k).tick (afterClint k mem r0 smps).mtimecmp = false := by
        cases h : BitVec.ult (smps k).tick (afterClint k mem r0 smps).mtimecmp with
        | false => rfl
        | true => exact absurd ⟨h1, h⟩ (hNo k (Nat.le_refl _) (by omega))
      obtain ⟨u, p, r, _, o, mb⟩ := roundRobin_context_preserved hRom r0 smps d hB h1 hT a c e
      have v : View d (afterClint k mem r0 smps) (afterClint j mem r0 smps) :=
        ⟨hU, u, by rw [p, legalEpc_of_aligned (afterClint_aligned mem r0 smps k)],
         funext fun x => (r x).symm,
         fun x hx => (o x hx).symm,
         fun hd x hx => (mb hd x hx).symm⟩
      exact v.trans (ih (k' - j) (by omega) j k' (by omega) (by omega) c h2 fun i hi hi' => hNo i (by omega) hi')

/-- Advance `View d` across one carried-out instruction of `d` in both runs, bridging any
    intervening timer-expiry preemptions on either side independently via `gap`. -/
private theorem advance {mem1 mem2 : BitVec 64 → BitVec 8} (hR1 : RRRomLoaded mem1) (hR2 : RRRomLoaded mem2)
    (r0 r0' : BitVec 5 → BitVec 64) (smps1 smps2 : Nat → Sample) (d : Dom)
    {k1 k2 k1' k2' : Nat} (hB1 : RR_BOOT_STEPS ≤ k1) (hB2 : RR_BOOT_STEPS ≤ k2)
    (hv : View d (afterClint k1 mem1 r0 smps1) (afterClint k2 mem2 r0' smps2))
    (hMb : ∀ a, inMailbox a = true →
      (afterClint k1 mem1 r0 smps1).irq.base.mem a = (afterClint k2 mem2 r0' smps2).irq.base.mem a)
    (e1 : Exec d mem1 r0 smps1 k1) (e2 : Exec d mem2 r0' smps2 k2)
    (l1 : k1 < k1') (l2 : k2 < k2') (f1 : Exec d mem1 r0 smps1 k1') (f2 : Exec d mem2 r0' smps2 k2')
    (n1 : ∀ i, k1 < i → i < k1' → ¬ Exec d mem1 r0 smps1 i)
    (n2 : ∀ i, k2 < i → i < k2' → ¬ Exec d mem2 r0' smps2 i) :
    View d (afterClint k1' mem1 r0 smps1) (afterClint k2' mem2 r0' smps2) := by
  obtain ⟨j1, a1, b1, c1, d1⟩ := next_index (P := fun t => RRRunning d (afterClint t mem1 r0 smps1))
    (k := k1) (k1' - k1 - 1) k1' (by omega) f1.1
  obtain ⟨j2, a2, b2, c2, d2⟩ := next_index (P := fun t => RRRunning d (afterClint t mem2 r0' smps2))
    (k := k2) (k2' - k2 - 1) k2' (by omega) f2.1
  have h := rr_domViewEq_advance hR1 hR2 r0 r0' smps1 smps2 d hB1 hB2
    ⟨hv.user1, hv.user2, hv.pc, hv.regs, hv.own, hMb⟩
    (e1.2.trans e2.2.symm) a1 c1 d1 a2 c2 d2
    (fun _ hf => absurd (hf.symm.trans e1.2) (by decide))
  have v : View d (afterClint j1 mem1 r0 smps1) (afterClint j2 mem2 r0' smps2) :=
    ⟨h.user1, h.user2, h.pc, h.regs, h.own, fun _ => h.mb⟩
  exact ((gap hR1 r0 smps1 d (k1' - j1) j1 k1' (by omega) (by omega) c1 f1.1
    fun i p q => n1 i (by omega) q).symm.trans v).trans
    (gap hR2 r0' smps2 d (k2' - j2) j2 k2' (by omega) (by omega) c2 f2.1
    fun i p q => n2 i (by omega) q)

private theorem domB_own_not_bootWritable {a : BitVec 64} (h : Dom.B.own a = true) :
    inRRBootWritable a = false := by
  have ha : 0x80004000 ≤ a.toNat ∧ a.toNat ≤ 0x80005FFF := by
    simp only [Dom.own, Dom.code, Dom.data, inDomBCode, inDomBData,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
    omega
  unfold inRRBootWritable
  simp only [Bool.or_eq_false_iff]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · unfold inPtPages; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  · unfold inVaultFixed STAGE3_VAULT_CANARY_ADDR STAGE3_VAULT_K1_ADDR STAGE3_VAULT_K2_ADDR
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
      BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat, ne_eq, ← BitVec.toNat_inj]; omega
  · unfold inMailbox; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  · rw [← Bool.not_eq_true, inSchedMeta_iff]; omega
  · rw [← Bool.not_eq_true, inCtxAll_iff]; omega

/-- First entry of Domain B from any step `k0` where `RRRunning .B` holds: gives `f ≤ k0`
    at which Domain B starts with `pc = legalEpc DOMB_VA_CODE`, all 32 GPRs zero, and
    `Dom.B.own` equal to reset memory `mem`. -/
private theorem rr_first_B_entry {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) {k0 : Nat}
    (hRun : RRRunning .B (afterClint k0 mem r0 smps)) :
    ∃ f, RR_BOOT_STEPS < f ∧ f ≤ k0 ∧
      RRUserState .B (afterClint f mem r0 smps) ∧
      (afterClint f mem r0 smps).irq.base.pc = legalEpc DOMB_VA_CODE ∧
      (∀ r, (afterClint f mem r0 smps).irq.base.regs r = 0#64) ∧
      (∀ a, Dom.B.own a = true → (afterClint f mem r0 smps).irq.base.mem a = mem a) := by
  have hGe := running_ge_boot hRom r0 smps hRun
  have hb := rr_boot_userA mem hRom r0 smps
  have hNotBoot : ¬ RRRunning .B (afterClint RR_BOOT_STEPS mem r0 smps) := fun hr =>
    absurd (hb.1.satp.symm.trans hr.2) (by decide)
  have hLt : RR_BOOT_STEPS < k0 := by
    rcases Nat.lt_or_eq_of_le hGe with h | h
    · exact h
    · rw [← h] at hRun; exact absurd hRun hNotBoot
  obtain ⟨f, hGt, hLe, hRunF, hMid⟩ := next_index (P := fun t => RRRunning .B (afterClint t mem r0 smps))
    (k := RR_BOOT_STEPS) (k0 - RR_BOOT_STEPS - 1) k0 (by omega) hRun
  have hNoB : ∀ i, RR_BOOT_STEPS ≤ i → i < f → ¬ RRRunning .B (afterClint i mem r0 smps) := fun i hi1 hi2 => by
    rcases Nat.lt_or_eq_of_le hi1 with h | rfl
    · exact hMid i h hi2
    · exact hNotBoot
  obtain ⟨hMemW, hStW⟩ := rr_while_not_other r0 smps .A hb.1 (by omega) hNoB
  have hV := rrBootInitMem_vault_sched_ctx mem
  rcases hStW with ⟨hu, _⟩ | ⟨j, n, _, _, ho, _, _, _, _, h2⟩ | ⟨hh, _⟩ | ⟨hUb, hPc, hReg, _⟩
  · exact absurd (hu.satp.symm.trans hRunF.2) (by decide)
  · have hm := (ho.mode (f - j) (by omega)).1
    rw [← afterClint_add, show j + (f - j) = f by omega] at hm
    exact absurd (hm.symm.trans hRunF.1) (by decide)
  · exact absurd (hh.priv.symm.trans hRunF.1) (by decide)
  · dsimp only [Dom.other] at hPc hReg
    refine ⟨f, hGt, hLe, hUb, ?_, ?_, ?_⟩
    · rw [hPc, hb.2.2.2.1, hV.2.2.2.2.2.2.2.2.2.2.1]
    · intro r; rw [hReg r, hb.2.2.2.1, hV.2.2.2.2.2.2.2.2.2.2.2 .B r]
    · intro a ha
      rw [hMemW a (.inl ha), hb.2.2.2.1, rrBootInitMem_outside mem (domB_own_not_bootWritable ha)]

/-! ### Timer-assumption-free confidentiality theorems on `stepClint` -/

/-- **Domain A learns nothing, without any assumption about the timer (`A_learns_nothing_no_timer`):**
    for ANY two reset memories (`RRRomLoaded`) agreeing on `Dom.A.own`, ANY two initial GPR files
    `r0, r0'`, ANY two sample/timer streams `smps1, smps2` (NO `hTicks`!), and ANY `N`, Domain A's
    full observable state (`RRDomViewEq .A`: `pc`, all 32 GPRs, `Dom.A.own`, and IPC mailbox) is
    bit-for-bit identical at Domain A's `N`-th carried-out instruction `(s1 N, s2 N)`. -/
theorem A_learns_nothing_no_timer {mem1 mem2 : BitVec 64 → BitVec 8}
    (hR1 : RRRomLoaded mem1) (hR2 : RRRomLoaded mem2)
    (hA : ∀ a, Dom.A.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) (smps1 smps2 : Nat → Sample)
    (s1 s2 : Nat → Nat) (N : Nat)
    (h1 : Instructions .A mem1 r0 smps1 s1 N) (h2 : Instructions .A mem2 r0' smps2 s2 N) :
    RRDomViewEq .A (afterClint (s1 N) mem1 r0 smps1) (afterClint (s2 N) mem2 r0' smps2) := by
  have key : ∀ n, n ≤ N → View .A (afterClint (s1 n) mem1 r0 smps1) (afterClint (s2 n) mem2 r0' smps2) := by
    intro n
    induction n with
    | zero =>
      intro _
      have z := roundRobin_A_learns_nothing hR1 hR2 hA r0 r0' smps1 smps2
        (fun _ => RR_BOOT_STEPS) (fun _ => RR_BOOT_STEPS) 0 rfl rfl
        (fun i hi => absurd hi (Nat.not_lt_zero i))
        (fun i hi => absurd hi (Nat.not_lt_zero i))
        (fun i hi => absurd hi (Nat.not_lt_zero i))
      have g1 := running_ge_boot hR1 r0 smps1 h1.first.1.1
      have g2 := running_ge_boot hR2 r0' smps2 h2.first.1.1
      have v : View .A (afterClint RR_BOOT_STEPS mem1 r0 smps1) (afterClint RR_BOOT_STEPS mem2 r0' smps2) :=
        ⟨z.user1, z.user2, z.pc, z.regs, z.own, fun _ => z.mb⟩
      exact ((gap hR1 r0 smps1 .A (s1 0 - RR_BOOT_STEPS) _ _ (by omega) (Nat.le_refl _)
        ⟨z.user1.priv, z.user1.satp⟩ h1.first.1.1 fun i _ q => h1.first.2 i q).symm.trans v).trans
        (gap hR2 r0' smps2 .A (s2 0 - RR_BOOT_STEPS) _ _ (by omega) (Nat.le_refl _)
        ⟨z.user2.priv, z.user2.satp⟩ h2.first.1.1 fun i _ q => h2.first.2 i q)
    | succ n ih =>
      intro hn
      have v := ih (by omega)
      have e1 := h1.exec n (by omega); have e2 := h2.exec n (by omega)
      have n1 := h1.next n hn; have n2 := h2.next n hn
      exact advance hR1 hR2 r0 r0' smps1 smps2 .A
        (running_ge_boot hR1 _ _ e1.1) (running_ge_boot hR2 _ _ e2.1)
        v (v.mbA rfl) e1 e2 n1.1 n2.1 n1.2.1 n2.2.1 n1.2.2 n2.2.2
  have v := key N (Nat.le_refl _)
  exact ⟨v.user1, v.user2, v.pc, v.regs, v.own, v.mbA rfl⟩

/-- **Domain B learns only the mailbox, without any assumption about the timer
    (`B_learns_only_the_mailbox_no_timer`):**
    for ANY two reset memories (`RRRomLoaded`) agreeing on `Dom.B.own`, ANY two initial GPR files
    `r0, r0'`, ANY two sample/timer streams `smps1, smps2` (NO `hTicks`!), and ANY `N`, provided
    the IPC mailbox agrees at each of Domain B's carried-out instructions `0..N` (`hMb`), Domain B's
    full observable state (`RRDomViewEq .B`: `pc`, all 32 GPRs, `Dom.B.own`, and IPC mailbox) is
    bit-for-bit identical at Domain B's `N`-th carried-out instruction `(s1 N, s2 N)`. -/
theorem B_learns_only_the_mailbox_no_timer {mem1 mem2 : BitVec 64 → BitVec 8}
    (hR1 : RRRomLoaded mem1) (hR2 : RRRomLoaded mem2)
    (hB : ∀ a, Dom.B.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) (smps1 smps2 : Nat → Sample)
    (s1 s2 : Nat → Nat) (N : Nat)
    (h1 : Instructions .B mem1 r0 smps1 s1 N) (h2 : Instructions .B mem2 r0' smps2 s2 N)
    (hMb : ∀ i, i ≤ N → ∀ a, inMailbox a = true →
      (afterClint (s1 i) mem1 r0 smps1).irq.base.mem a =
      (afterClint (s2 i) mem2 r0' smps2).irq.base.mem a) :
    RRDomViewEq .B (afterClint (s1 N) mem1 r0 smps1) (afterClint (s2 N) mem2 r0' smps2) := by
  have key : ∀ n, n ≤ N → View .B (afterClint (s1 n) mem1 r0 smps1) (afterClint (s2 n) mem2 r0' smps2) := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨f1, hF1Gt, hF1Le, hUb1, hPc1, hReg1, hOwn1⟩ := rr_first_B_entry hR1 r0 smps1 h1.first.1.1
      obtain ⟨f2, hF2Gt, hF2Le, hUb2, hPc2, hReg2, hOwn2⟩ := rr_first_B_entry hR2 r0' smps2 h2.first.1.1
      have v : View .B (afterClint f1 mem1 r0 smps1) (afterClint f2 mem2 r0' smps2) :=
        ⟨hUb1, hUb2, hPc1.trans hPc2.symm, funext fun r => (hReg1 r).trans (hReg2 r).symm,
         fun a ha => (hOwn1 a ha).trans ((hB a ha).trans (hOwn2 a ha).symm),
         fun h => nomatch h⟩
      exact ((gap hR1 r0 smps1 .B (s1 0 - f1) f1 (s1 0) (by omega) (by omega)
        ⟨hUb1.priv, hUb1.satp⟩ h1.first.1.1 fun i _ q => h1.first.2 i q).symm.trans v).trans
        (gap hR2 r0' smps2 .B (s2 0 - f2) f2 (s2 0) (by omega) (by omega)
        ⟨hUb2.priv, hUb2.satp⟩ h2.first.1.1 fun i _ q => h2.first.2 i q)
    | succ n ih =>
      intro hn
      have v := ih (by omega)
      have e1 := h1.exec n (by omega); have e2 := h2.exec n (by omega)
      have n1 := h1.next n hn; have n2 := h2.next n hn
      exact advance hR1 hR2 r0 r0' smps1 smps2 .B
        (running_ge_boot hR1 _ _ e1.1) (running_ge_boot hR2 _ _ e2.1)
        v (hMb n (by omega)) e1 e2 n1.1 n2.1 n1.2.1 n2.2.1 n1.2.2 n2.2.2
  have v := key N (Nat.le_refl _)
  exact ⟨v.user1, v.user2, v.pc, v.regs, v.own, hMb N (Nat.le_refl _)⟩

/-! ### Fresh-quantum `Exec` on switch-in & non-vacuity witnesses -/

/-- Under any `ValidSchedule`, Domain A's very first post-boot step (`RR_BOOT_STEPS = 9546`) is a
    carried-out instruction (`Exec .A`). -/
theorem rr_exec_A_at_boot {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) {smps : Nat → Sample} (hS : ValidSchedule smps) :
    Exec .A mem r0 smps RR_BOOT_STEPS := by
  have hb := rr_boot_userA mem hRom r0 smps
  refine ⟨⟨hb.1.priv, hb.1.satp⟩, ?_⟩
  rw [hb.2.2.2.2.2.2.2.2.1]
  exact rr_validSchedule_fresh hS (by decide) (by decide) (by decide)

/-- Under any `ValidSchedule`, whenever Domain `d` first resumes at step `k` after Domain `d.other`
    was running at `j0 < k` (with `75 * k + 8192 < 2^64`), the freshly armed quantum guarantees that
    step `k` is a carried-out instruction (`Exec d`). -/
theorem rr_exec_on_switch_in {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) {smps : Nat → Sample} (hS : ValidSchedule smps) (d : Dom)
    {j0 k : Nat} (hj0 : RR_BOOT_STEPS ≤ j0) (hlt : j0 < k) (hBound : 75 * k + 8192 < 2 ^ 64)
    (hOther : RRRunning d.other (afterClint j0 mem r0 smps))
    (hRun : RRRunning d (afterClint k mem r0 smps))
    (hFirst : ∀ i, j0 < i → i < k → ¬ RRRunning d (afterClint i mem r0 smps)) :
    Exec d mem r0 smps k := by
  have hUo := rr_phase_of_running (rr_course hRom r0 smps j0 hj0) hOther
  have hNoD : ∀ i, j0 ≤ i → i < k - 1 → ¬ RRRunning d.other.other (afterClint i mem r0 smps) := by
    have hOth : d.other.other = d := by cases d <;> rfl
    rw [hOth]
    intro i hi1 hi2 hr
    rcases Nat.lt_or_eq_of_le hi1 with h | rfl
    · exact hFirst i h (by omega) hr
    · exact absurd (hOther.2.symm.trans hr.2) (by cases d <;> decide)
  obtain ⟨_, hSt⟩ := rr_while_not_other r0 smps d.other hUo (by omega) hNoD
  have hOth : d.other.other = d := by cases d <;> rfl
  rcases hSt with ⟨hU', _⟩ | ⟨j, n, kind, ht, ho, _, _, hj1, hj2, hj3⟩ | ⟨hH, _⟩ | ⟨hUd, _⟩
  · have hStep := (rr_stepUser hU' (smps (k - 1))).1
    have hNext : afterClint k mem r0 smps = stepClint (smps (k - 1)) (afterClint (k - 1) mem r0 smps) := by
      rw [show k = (k - 1) + 1 by omega, afterClint_add]; rfl
    rw [← hNext] at hStep
    rcases hStep with hu | htr
    · exact absurd (hu.satp.symm.trans hRun.2) (by cases d <;> decide)
    · exact absurd (htr.priv.symm.trans hRun.1) (by decide)
  · have hEqK : k = j + n := by
      rcases Nat.lt_or_eq_of_le (show k ≤ j + n by omega) with hlt' | heq
      · have hm := (ho.mode (k - j) (by omega)).1
        rw [← afterClint_add, show j + (k - j) = k by omega] at hm
        exact absurd (hm.symm.trans hRun.1) (by decide)
      · exact heq
    cases kind with
    | retSame _ _ =>
      have hP := ho.post; dsimp only at hP
      have hSatp : (afterClint k mem r0 smps).irq.base.satp = d.other.satp := by
        rw [hEqK, afterClint_add]; exact hP.2.2.1
      exact absurd (hSatp.symm.trans hRun.2) (by cases d <;> decide)
    | haltBoth _ =>
      have hP := ho.post; dsimp only at hP
      have hPriv : (afterClint k mem r0 smps).irq.base.privMode = PRIV_M := by
        rw [hEqK, afterClint_add]; exact hP.1
      exact absurd (hPriv.symm.trans hRun.1) (by decide)
    | switchOther _ =>
      have hP := ho.post; dsimp only at hP
      have hCmp : (afterClint k mem r0 smps).mtimecmp = (smps (j + (n - 39))).tick + RR_QUANTUM := by
        rw [hEqK, afterClint_add, hP.2.2.2.2.2.2.2.2.2.2.2, ht.offset, BitVec.add_zero]
      refine ⟨hRun, ?_⟩
      rw [hCmp]
      exact rr_validSchedule_fresh hS (by omega) (by omega) hBound
  · have hNext : afterClint k mem r0 smps = afterClint (k - 1) mem r0 smps := by
      rw [show k = (k - 1) + 1 by omega, afterClint_add]
      exact PhysProofOS.PreemptStrict.halted_mie0_stays hH.halted hH.mie (fun _ => smps (k - 1)) 1
    rw [hNext] at hRun
    exact absurd (hH.priv.symm.trans hRun.1) (by decide)
  · rw [hOth] at hUd
    rcases Nat.lt_or_eq_of_le (show j0 ≤ k - 1 by omega) with hlt' | heq
    · exact absurd ⟨hUd.priv, hUd.satp⟩ (hFirst (k - 1) hlt' (by omega))
    · rw [← heq] at hUd; exact absurd (hOther.2.symm.trans hUd.satp) (by cases d <;> decide)

/-- **Concrete multi-switch non-vacuity witness on `stepClint` (`roundRobin_no_timer_instructions_witness`):**
    for ANY dirty reset DRAM `bg`, ANY initial GPRs `r0`, and ANY external interrupt stream `ext`,
    the concrete 3-switch IPC+MAC trace of `roundRobin_multi_switch_witness` satisfies BOTH:
    1. `Instructions .A` with `NA ≥ 1` spanning an actual `A → B → A` context switch
       (`sA 0 = RR_BOOT_STEPS < kB1 < sA NA` with `RRRunning .B` at `kB1`), and
    2. `Instructions .B` with `NB ≥ 1` spanning an actual `B → A → B` context switch
       (`sB 0 ≤ kB1 < kA2 < sB NB` with `RRRunning .A` at `kA2`). -/
theorem roundRobin_no_timer_instructions_witness (bg : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) (ext : Nat → BitVec 1) :
    let mem := rrOverlayPrograms rrWitnessDomA rrWitnessDomB bg
    let smps := rrWitnessSchedule ext
    ∃ NA sA NB sB kB1 kA2,
      1 ≤ NA ∧ Instructions .A mem r0 smps sA NA ∧
      sA 0 = RR_BOOT_STEPS ∧ sA 0 < kB1 ∧ kB1 < sA NA ∧
      RRRunning .B (afterClint kB1 mem r0 smps) ∧
      1 ≤ NB ∧ Instructions .B mem r0 smps sB NB ∧
      sB 0 ≤ kB1 ∧ kB1 < kA2 ∧ kA2 < sB NB ∧
      RRRunning .A (afterClint kA2 mem r0 smps) := by
  dsimp only
  let mem := rrOverlayPrograms rrWitnessDomA rrWitnessDomB bg
  let smps := rrWitnessSchedule ext
  have hRom : RRRomLoaded mem := rrOverlayPrograms_romLoaded rrWitnessDomA rrWitnessDomB bg
  have hS : ValidSchedule smps := rrWitnessSchedule_valid ext
  obtain ⟨kB1, kA2, kB2, kEnd, hLt1, hLt2, hLt3, hLt4, hLeEnd, hRunB1, _, hRunA2,
          _, _, _, _, _, _, hRunB2, _⟩ := roundRobin_multi_switch_witness bg r0 ext
  have hExecA0 : Exec .A mem r0 smps RR_BOOT_STEPS := rr_exec_A_at_boot hRom r0 hS
  obtain ⟨fB1, hfB1Gt, hfB1Le, hRunFB1, hMidB1⟩ :=
    next_index (P := fun t => RRRunning .B (afterClint t mem r0 smps))
      (k := RR_BOOT_STEPS) (kB1 - RR_BOOT_STEPS - 1) kB1 (by omega) hRunB1
  have hExecFB1 : Exec .B mem r0 smps fB1 :=
    rr_exec_on_switch_in hRom r0 hS .B (Nat.le_refl _) hfB1Gt (by omega) hExecA0.1 hRunFB1 hMidB1
  obtain ⟨fA2, hfA2Gt, hfA2Le, hRunFA2, hMidA2⟩ :=
    next_index (P := fun t => RRRunning .A (afterClint t mem r0 smps))
      (k := kB1) (kA2 - kB1 - 1) kA2 (by omega) hRunA2
  have hExecFA2 : Exec .A mem r0 smps fA2 :=
    rr_exec_on_switch_in hRom r0 hS .A (by omega) hfA2Gt (by omega) hRunB1 hRunFA2 hMidA2
  obtain ⟨fB2, hfB2Gt, hfB2Le, hRunFB2, hMidB2⟩ :=
    next_index (P := fun t => RRRunning .B (afterClint t mem r0 smps))
      (k := kA2) (kB2 - kA2 - 1) kB2 (by omega) hRunB2
  have hExecFB2 : Exec .B mem r0 smps fB2 :=
    rr_exec_on_switch_in hRom r0 hS .B (by omega) hfB2Gt (by omega) hRunA2 hRunFB2 hMidB2
  obtain ⟨NA, sA, hIA, hEndA⟩ := exists_instructions_to fA2 hExecFA2
  obtain ⟨NB, sB, hIB, hEndB⟩ := exists_instructions_to fB2 hExecFB2
  have hsA0 : sA 0 = RR_BOOT_STEPS := by
    have hGe := running_ge_boot hRom r0 smps hIA.first.1.1
    have hLe := Nat.le_of_not_lt fun hlt => hIA.first.2 RR_BOOT_STEPS hlt hExecA0
    omega
  have hsB0 : sB 0 ≤ kB1 :=
    Nat.le_trans (Nat.le_of_not_lt fun hlt => hIB.first.2 fB1 hlt hExecFB1) hfB1Le
  have hNA : 1 ≤ NA := hIA.pos_of_lt (by rw [hEndA]; omega) hExecA0
  have hNB : 1 ≤ NB := hIB.pos_of_lt (by rw [hEndB]; omega) hExecFB1
  exact ⟨NA, sA, NB, sB, kB1, kA2, hNA, hIA, hsA0, by rw [hsA0]; exact hLt1, by rw [hEndA]; exact hfA2Gt,
    hRunB1, hNB, hIB, hsB0, hLt2, by rw [hEndB]; exact hfB2Gt, hRunA2⟩

/-! ### Universal `jal x0, 0` multi-switch workload under EVERY `ValidSchedule` -/

/-- Single-word RV64 self-loop instruction `jal x0, 0` (`0x0000_006F`). -/
def RR_JAL0_WORD : BitVec 32 := 0x0000006F#32

private def jalCanonUser (d : Dom) : Stage3State :=
  { mem := cleanPtMem, satp := d.satp, privMode := PRIV_U, mstatus := 0x0000000A00000080#64
    mtvec := RR_TRAP_HANDLER_PC, pmpcfg0 := STAGE3_PMPCFG0, pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1
    pmpaddr2 := STAGE3_PMPADDR2, pmpaddr3 := STAGE3_PMPADDR3, pmpaddr4 := STAGE3_PMPADDR4
    pmpaddr5 := STAGE3_PMPADDR5, pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7 }

private theorem jal_trans_code {d : Dom} {st : Stage3State} (hSatp : st.satp = d.satp)
    (hPmp : stage3PmpActive st) (hPriv : st.privMode = PRIV_U) (hMs : st.mstatus = 0x0000000A00000080#64)
    (hPt : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a) :
    translateStage3 st (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) 4 .exec =
    .ok (if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) := by
  have hEq := PhysProofOS.PreemptStrict.preempt_translate_same (t := jalCanonUser d) hSatp hPmp hPriv hMs hPt rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ _ => rfl)
    (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) 4 .exec
  rw [hEq]
  cases d <;> decide +kernel

private theorem jal0_step_user {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true)
    (hPc : m.irq.base.pc = if d = .A then DOMA_VA_CODE else DOMB_VA_CODE)
    (hWord : readU32 m.irq.base.mem (if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) = RR_JAL0_WORD) :
    RRUserState d (stepClint i m) ∧
    (stepClint i m).irq.base.pc = m.irq.base.pc ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem := by
  obtain ⟨mw, hbw⟩ := PhysProofOS.Isolation.bumpWalk_eq { m.irq.base with mcycle := m.irq.base.mcycle + 1 }
  have hTr : translateStage3 (bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) m.irq.base.pc 4 .exec =
      .ok (if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) := by
    rw [hbw, hPc]; exact jal_trans_code h.satp h.pmp h.priv h.mstatus h.pt
  have hDr : inDramRange (if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) 4 = true := by
    cases d <;> decide
  have hFw : PhysProofISA.Stage3Irq.fetchWord m.irq.base = some RR_JAL0_WORD := by
    unfold PhysProofISA.Stage3Irq.fetchWord; rw [hTr]; dsimp only; rw [hDr, hWord]; rfl
  have hDec : decodeStage3 RR_JAL0_WORD = .base (.jal 0#5 0#21) := by decide
  have hClintNone : clintAccess m.irq.base = none := by
    unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
  have hIrqNone : irqAccess m.irq.base = none := by
    unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
  have hTaken : m.irq.taken (m.lines i) = none := by
    have hMtime : m.mtime i = i.tick := by unfold ClintState.mtime; rw [h.offset, BitVec.add_zero]
    have hLines : m.lines i = i.ext ++ BitVec.ofBool (!BitVec.ult i.tick m.mtimecmp) ++ 0#1 := by
      unfold ClintState.lines; rw [hMtime, h.msip]
    have hPend : m.irq.pending (m.lines i) = 0#64 := by
      unfold IrqState.pending IrqState.mip
      rw [h.soft, BitVec.zero_or, h.mie, hLines, hNoIrq]
      have hKey : ∀ e : BitVec 1, lineBits (e ++ BitVec.ofBool (!true) ++ 0#1) &&& 0x80#64 = 0#64 := by decide
      exact hKey i.ext
    unfold IrqState.taken irqOn; rw [h.priv, h.mstatus, hPend]; decide
  have hStep : stepClint i m = { m with irq := { m.irq with base := stepStage3 m.irq.base } } := by
    rw [stepClint_of_none hClintNone]; unfold stepIrq
    rw [h.running.1, hTaken]; dsimp only; rw [hIrqNone]; rfl
  have hTr' : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw } m.irq.base.pc 4 .exec =
      .ok (if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) := by
    rw [← hbw]; exact hTr
  have hExec : stepStage3 m.irq.base =
      { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw, pc := m.irq.base.pc } := by
    rw [stepStage3_eq_execBody m.irq.base _ _ RR_JAL0_WORD h.running.1 hbw hTr' hDr hWord, hDec]
    unfold s3ExecBody
    have hAdd : m.irq.base.pc + BitVec.signExtend 64 (0#21 : BitVec 21) = m.irq.base.pc := by
      rw [show BitVec.signExtend 64 (0#21 : BitVec 21) = 0#64 by decide, BitVec.add_zero]
    have hMis : jumpMisaligned m.irq.base.pc = false := by
      rw [hPc]; cases d <;> decide
    simp only [hAdd, hMis, Bool.false_eq_true, ↓reduceIte, writeReg3, beq_self_eq_true]
  have hU : RRUserState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | htr
    · exact hu
    · rw [hStep, hExec] at htr; exact absurd (h.priv.symm.trans htr.priv) (by decide)
  rw [hStep, hExec] at hU ⊢
  exact ⟨hU, rfl, rfl⟩

private theorem readU64_congr_nt {m n : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : ∀ j, j < 8 → m (a + BitVec.ofNat 64 j) = n (a + BitVec.ofNat 64 j)) :
    readU64 m a = readU64 n a := by
  have h0 := h 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU64
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem readU32_congr_nt {m n : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : ∀ j, j < 4 → m (a + BitVec.ofNat 64 j) = n (a + BitVec.ofNat 64 j)) :
    readU32 m a = readU32 n a := by
  have h0 := h 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU32; rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem writeU64_disj_nt {m : BitVec 64 → BitVec 8} {x a : BitVec 64}
    (h : a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat) (hx : x.toNat + 8 < 2 ^ 64) (v : BitVec 64) :
    writeU64 m x v a = m a := by
  have hne : ∀ j, j < 8 → a ≠ x + BitVec.ofNat 64 j := fun j hj e => by
    subst e; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega
  have h0 := hne 0 (by decide); rw [BitVec.add_zero] at h0
  simp only [writeU64, writeByte, beq_false_of_ne h0, beq_false_of_ne (hne 1 (by decide)),
    beq_false_of_ne (hne 2 (by decide)), beq_false_of_ne (hne 3 (by decide)),
    beq_false_of_ne (hne 4 (by decide)), beq_false_of_ne (hne 5 (by decide)),
    beq_false_of_ne (hne 6 (by decide)), beq_false_of_ne (hne 7 (by decide)),
    Bool.false_eq_true, ↓reduceIte]

private theorem jal0_dom_code_word {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (k : Nat) (d : Dom) :
    readU32 (afterClint k mem r0 smps).irq.base.mem (if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) =
    readU32 mem (if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) := by
  refine readU32_congr_nt fun j hj => (roundRobin_integrity mem hRom r0 smps k).1 _ ?_
  cases d
  · left
    simp only [↓reduceIte, Dom.code, inDomACode, DOMA_CODE_BASE, Bool.and_eq_true,
      decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · right; left
    simp only [show (Dom.B = Dom.A) = False by decide, ↓reduceIte, Dom.code, inDomBCode,
      DOMB_CODE_BASE, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add,
      BitVec.toNat_ofNat]; omega

private theorem jal0_invariant {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (hWordA : readU32 mem DOMA_CODE_BASE = RR_JAL0_WORD)
    (hWordB : readU32 mem DOMB_CODE_BASE = RR_JAL0_WORD)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) :
    ∀ m,
      let k := RR_BOOT_STEPS + m
      let st := afterClint k mem r0 smps
      (∃ d, RRUserState d st ∧
          st.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) ∧
          ctxPc st.irq.base.mem d.other = (if d.other = .A then DOMA_VA_CODE else DOMB_VA_CODE) ∧
          readU64 st.irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
          readU64 st.irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
          (∀ a, inMailbox a = true → st.irq.base.mem a = (afterClint RR_BOOT_STEPS mem r0 smps).irq.base.mem a)) ∨
      (∃ d j n, RRTrapState d (afterClint j mem r0 smps) ∧
          RROutcome d (afterClint j mem r0 smps) n (fun i => smps (j + i)) (.switchOther false) ∧
          RRUserState d.other (afterClint (j + n) mem r0 smps) ∧
          (afterClint j mem r0 smps).irq.base.mepc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) ∧
          ctxPc (afterClint j mem r0 smps).irq.base.mem d.other = (if d.other = .A then DOMA_VA_CODE else DOMB_VA_CODE) ∧
          readU64 (afterClint j mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
          readU64 (afterClint j mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
          (∀ a, inMailbox a = true → (afterClint j mem r0 smps).irq.base.mem a = (afterClint RR_BOOT_STEPS mem r0 smps).irq.base.mem a) ∧
          j ≤ k ∧ k < j + n) := by
  intro m
  induction m with
  | zero =>
    dsimp only
    rw [Nat.add_zero]
    have hb := rr_boot_userA mem hRom r0 smps
    have hV := rrBootInitMem_vault_sched_ctx mem
    refine .inl ⟨.A, hb.1, hb.2.1, ?_, ?_, ?_, fun _ _ => rfl⟩
    · dsimp only [Dom.other]; rw [hb.2.2.2.1]; exact hV.2.2.2.2.2.2.2.2.2.2.1
    · rw [hb.2.2.2.1]; exact hV.2.2.2.2.2.2.1
    · rw [hb.2.2.2.1]; exact hV.2.2.2.2.2.2.2.1
  | succ m ih =>
    let k := RR_BOOT_STEPS + m
    have hNextEq : afterClint (RR_BOOT_STEPS + (m + 1)) mem r0 smps =
        stepClint (smps k) (afterClint k mem r0 smps) := by
      rw [show RR_BOOT_STEPS + (m + 1) = k + 1 by omega, afterClint_add k 1]; rfl
    rcases ih with ⟨d, hU, hPc, hCtxO, hExA, hExB, hMb⟩ |
                   ⟨d, j, n, hTr, ho, hUo, hMepc, hCtxO, hExAj, hExBj, hMbj, hj1, hj2⟩
    · cases hT : BitVec.ult (smps k).tick (afterClint k mem r0 smps).mtimecmp with
      | true =>
        have hW : readU32 (afterClint k mem r0 smps).irq.base.mem (if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) = RR_JAL0_WORD := by
          rw [jal0_dom_code_word hRom r0 smps k d]
          cases d with
          | A => exact hWordA
          | B => exact hWordB
        obtain ⟨hU', hPc', hMem'⟩ := jal0_step_user hU (smps k) hT hPc hW
        rw [← hNextEq] at hU' hPc' hMem'
        exact .inl ⟨d, hU', hPc'.trans hPc, by rw [hMem']; exact hCtxO,
          by rw [hMem']; exact hExA, by rw [hMem']; exact hExB,
          fun a ha => by rw [hMem']; exact hMb a ha⟩
      | false =>
        obtain ⟨hTr', hCause', hMepc', _, hMem'⟩ := (rr_stepUser hU (smps k)).2.2.2.2 hT
        rw [← hNextEq] at hTr' hCause' hMepc' hMem'
        obtain ⟨n, kind, ho, hPost, hMti, _⟩ := rr_trap_handles hTr' (fun i => smps (RR_BOOT_STEPS + (m + 1) + i))
        have hExO : readU64 (afterClint (RR_BOOT_STEPS + (m + 1)) mem r0 smps).irq.base.mem (exitedAddr d.other) = 0#64 := by
          rw [hMem']
          cases d with
          | A => exact hExB
          | B => exact hExA
        have hK := hMti hCause'; simp only [hExO, ↓reduceIte] at hK; subst hK
        rw [← afterClint_add] at hPost
        exact .inr ⟨d, RR_BOOT_STEPS + (m + 1), n, hTr', ho, hPost.1, hMepc'.trans hPc,
          by rw [hMem']; exact hCtxO,
          by rw [hMem']; exact hExA, by rw [hMem']; exact hExB,
          fun a ha => by rw [hMem']; exact hMb a ha,
          Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩
    · by_cases hlt : RR_BOOT_STEPS + (m + 1) < j + n
      · exact .inr ⟨d, j, n, hTr, ho, hUo, hMepc, hCtxO, hExAj, hExBj, hMbj, by omega, hlt⟩
      · have heq : RR_BOOT_STEPS + (m + 1) = j + n := by omega
        rw [heq]
        have hP := ho.post; dsimp only at hP
        have hMemEnd : (afterClint (j + n) mem r0 smps).irq.base.mem =
            writeU64 (writeU64 (writeCtx (afterClint j mem r0 smps).irq.base.mem d
              (afterClint j mem r0 smps).irq.base.mepc (afterClint j mem r0 smps).irq.base.regs)
              RR_CUR_DOM_ADDR (domCode d.other)) RR_SWITCH_COUNT_ADDR
              (readU64 (afterClint j mem r0 smps).irq.base.mem RR_SWITCH_COUNT_ADDR + 1#64) := by
          rw [afterClint_add j n]; exact hP.2.2.2.2.1
        have hPcEnd : (afterClint (j + n) mem r0 smps).irq.base.pc =
            (if d.other = .A then DOMA_VA_CODE else DOMB_VA_CODE) := by
          rw [afterClint_add j n, hP.2.2.2.2.2.1, hCtxO]
          cases d <;> decide
        have hCtxBack : ctxPc (afterClint (j + n) mem r0 smps).irq.base.mem d.other.other =
            (if d.other.other = .A then DOMA_VA_CODE else DOMB_VA_CODE) := by
          have hOth : d.other.other = d := by cases d <;> rfl
          rw [hOth, hMemEnd]
          have hOff : ∀ a, inCtx d a = true →
              writeU64 (writeU64 (writeCtx (afterClint j mem r0 smps).irq.base.mem d
                (afterClint j mem r0 smps).irq.base.mepc (afterClint j mem r0 smps).irq.base.regs)
                RR_CUR_DOM_ADDR (domCode d.other)) RR_SWITCH_COUNT_ADDR
                (readU64 (afterClint j mem r0 smps).irq.base.mem RR_SWITCH_COUNT_ADDR + 1#64) a =
              writeCtx (afterClint j mem r0 smps).irq.base.mem d
                (afterClint j mem r0 smps).irq.base.mepc (afterClint j mem r0 smps).irq.base.regs a := by
            intro a ha
            rw [inCtx_iff] at ha
            rw [writeU64_disj_nt (.inr (by unfold RR_SWITCH_COUNT_ADDR; cases d <;> (simp only [BitVec.toNat_ofNat]; omega))) (by decide),
                writeU64_disj_nt (.inr (by unfold RR_CUR_DOM_ADDR; cases d <;> (simp only [BitVec.toNat_ofNat]; omega))) (by decide)]
          have hRead : ctxPc (writeU64 (writeU64 (writeCtx (afterClint j mem r0 smps).irq.base.mem d
                (afterClint j mem r0 smps).irq.base.mepc (afterClint j mem r0 smps).irq.base.regs)
                RR_CUR_DOM_ADDR (domCode d.other)) RR_SWITCH_COUNT_ADDR
                (readU64 (afterClint j mem r0 smps).irq.base.mem RR_SWITCH_COUNT_ADDR + 1#64)) d =
              ctxPc (writeCtx (afterClint j mem r0 smps).irq.base.mem d
                (afterClint j mem r0 smps).irq.base.mepc (afterClint j mem r0 smps).irq.base.regs) d :=
            readU64_congr_nt fun i hi => hOff _ (by
              rw [inCtx_iff]; cases d <;> (simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
          rw [hRead, ctxPc_writeCtx, hMepc]
        have hPresSlot : ∀ (slot : BitVec 64),
            (0x80001040 ≤ slot.toNat ∧ slot.toNat ≤ 0x8000104F) ∨
            (0x80001088 ≤ slot.toNat ∧ slot.toNat ≤ 0x80001097) →
            (afterClint (j + n) mem r0 smps).irq.base.mem slot = (afterClint j mem r0 smps).irq.base.mem slot := by
          intro slot hS
          rw [hMemEnd]
          rw [writeU64_disj_nt (.inl (by unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
          rcases hS with hS | hS
          · rw [writeU64_disj_nt (.inl (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
            exact writeCtx_outside _ _ _ _ (by rw [← Bool.not_eq_true, inCtx_iff]; cases d <;> omega)
          · rw [writeU64_disj_nt (.inr (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
            exact writeCtx_outside _ _ _ _ (by rw [← Bool.not_eq_true, inCtx_iff]; cases d <;> omega)
        have hExAEnd : readU64 (afterClint (j + n) mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 := by
          rw [readU64_congr_nt fun i hi => hPresSlot _ (.inr (by unfold RR_EXITED_A_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
          exact hExAj
        have hExBEnd : readU64 (afterClint (j + n) mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 := by
          rw [readU64_congr_nt fun i hi => hPresSlot _ (.inr (by unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
          exact hExBj
        have hMbEnd : ∀ a, inMailbox a = true →
            (afterClint (j + n) mem r0 smps).irq.base.mem a = (afterClint RR_BOOT_STEPS mem r0 smps).irq.base.mem a := by
          intro a ha
          have hMbA : 0x80001040 ≤ a.toNat ∧ a.toNat ≤ 0x8000104F := by
            unfold inMailbox at ha
            simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha
            exact ha
          exact (hPresSlot a (.inl hMbA)).trans (hMbj a ha)
        exact .inl ⟨d.other, hUo, hPcEnd, hCtxBack, hExAEnd, hExBEnd, hMbEnd⟩

/-- **Universal multi-switch non-vacuity for ANY `ValidSchedule` (`rr_jal0_multi_switch_execs`):**
    for ANY reset memory `mem` holding `bootStage3RoundRobinRom` and `jal x0, 0` at both domains'
    entry addresses (all other DRAM and all 32 initial GPRs `r0` completely arbitrary), under EVERY
    `ValidSchedule smps` (in particular EVERY `ClintSchedule` of `Core64Clint.coreClint`):
    1. Neither domain ever exits, and the IPC mailbox stays at its reset-boot value `(0, SENTINEL_TAG)`
       at every post-boot user step;
    2. `Instructions .A` holds with `NA ≥ 1` spanning a real `A → B → A` switch (`sA 0 < jB1 < sA NA`);
    3. `Instructions .B` holds with `NB ≥ 1` spanning a real `B → A → B` switch (`sB 0 ≤ jB1 < jA2 < sB NB`). -/
theorem rr_jal0_multi_switch_execs {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (hWordA : readU32 mem DOMA_CODE_BASE = RR_JAL0_WORD)
    (hWordB : readU32 mem DOMB_CODE_BASE = RR_JAL0_WORD)
    (r0 : BitVec 5 → BitVec 64) {smps : Nat → Sample} (hS : ValidSchedule smps) :
    ∃ NA sA NB sB jB1 jA2,
      1 ≤ NA ∧ Instructions .A mem r0 smps sA NA ∧
      sA 0 = RR_BOOT_STEPS ∧ sA 0 < jB1 ∧ jB1 < sA NA ∧
      RRRunning .B (afterClint jB1 mem r0 smps) ∧
      1 ≤ NB ∧ Instructions .B mem r0 smps sB NB ∧
      sB 0 ≤ jB1 ∧ jB1 < jA2 ∧ jA2 < sB NB ∧
      RRRunning .A (afterClint jA2 mem r0 smps) ∧
      (∀ k, RR_BOOT_STEPS ≤ k → RRRunning .B (afterClint k mem r0 smps) →
        ∀ a, inMailbox a = true →
          (afterClint k mem r0 smps).irq.base.mem a = (rrBootInitMem (fun _ => 0#8)) a) := by
  have hInv := jal0_invariant hRom hWordA hWordB r0 smps
  have hInvUser : ∀ k d, RR_BOOT_STEPS ≤ k → RRRunning d (afterClint k mem r0 smps) →
      readU64 (afterClint k mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
      readU64 (afterClint k mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
      (∀ a, inMailbox a = true →
        (afterClint k mem r0 smps).irq.base.mem a = (afterClint RR_BOOT_STEPS mem r0 smps).irq.base.mem a) := by
    intro k d hk hRun
    have h := hInv (k - RR_BOOT_STEPS)
    rw [show RR_BOOT_STEPS + (k - RR_BOOT_STEPS) = k by omega] at h
    rcases h with ⟨_, _, _, _, hEA, hEB, hMb⟩ | ⟨_, j, n, _, ho, _, _, _, _, _, _, hj1, hj2⟩
    · exact ⟨hEA, hEB, hMb⟩
    · have hm := (ho.mode (k - j) (by omega)).1
      rw [← afterClint_add, show j + (k - j) = k by omega] at hm
      exact absurd (hm.symm.trans hRun.1) (by decide)
  have hExecA0 : Exec .A mem r0 smps RR_BOOT_STEPS := rr_exec_A_at_boot hRom r0 hS
  obtain ⟨jB1, hjB1Gt, hjB1Le, hUB1, armB1, hArmB1Lt, hCmpB1⟩ := roundRobin_a_loops_b_still_runs hRom r0 hS
  have hExA_B1 : readU64 (afterClint jB1 mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 :=
    (hInvUser jB1 .B (by omega) ⟨hUB1.priv, hUB1.satp⟩).1
  obtain ⟨jA2, hjA2Gt, hjA2Le, hUA2, armA2, hArmA2Lt, hCmpA2⟩ :=
    roundRobin_b_loops_a_still_runs r0 hS hUB1 hCmpB1 hExA_B1 (by unfold RR_BOOT_STEPS at hjB1Gt; omega)
  have hExB_A2 : readU64 (afterClint jA2 mem r0 smps).irq.base.mem (exitedAddr Dom.A.other) = 0#64 :=
    (hInvUser jA2 .A (by omega) ⟨hUA2.priv, hUA2.satp⟩).2.1
  obtain ⟨jB2, hjB2Gt, hjB2Le, hUB2, _⟩ :=
    roundRobin_other_always_runs r0 hS .A hUA2 hCmpA2 hExB_A2 (by omega)
  obtain ⟨fB1, hfB1Gt, hfB1Le, hRunFB1, hMidB1⟩ :=
    next_index (P := fun t => RRRunning .B (afterClint t mem r0 smps))
      (k := RR_BOOT_STEPS) (jB1 - RR_BOOT_STEPS - 1) jB1 (by omega) ⟨hUB1.priv, hUB1.satp⟩
  have hExecFB1 : Exec .B mem r0 smps fB1 :=
    rr_exec_on_switch_in hRom r0 hS .B (Nat.le_refl _) hfB1Gt (by omega) hExecA0.1 hRunFB1 hMidB1
  obtain ⟨fA2, hfA2Gt, hfA2Le, hRunFA2, hMidA2⟩ :=
    next_index (P := fun t => RRRunning .A (afterClint t mem r0 smps))
      (k := jB1) (jA2 - jB1 - 1) jA2 (by omega) ⟨hUA2.priv, hUA2.satp⟩
  have hExecFA2 : Exec .A mem r0 smps fA2 :=
    rr_exec_on_switch_in hRom r0 hS .A (by omega) hfA2Gt (by omega) ⟨hUB1.priv, hUB1.satp⟩ hRunFA2 hMidA2
  obtain ⟨fB2, hfB2Gt, hfB2Le, hRunFB2, hMidB2⟩ :=
    next_index (P := fun t => RRRunning .B (afterClint t mem r0 smps))
      (k := jA2) (jB2 - jA2 - 1) jB2 (by omega) ⟨hUB2.priv, hUB2.satp⟩
  have hExecFB2 : Exec .B mem r0 smps fB2 :=
    rr_exec_on_switch_in hRom r0 hS .B (by omega) hfB2Gt (by omega) ⟨hUA2.priv, hUA2.satp⟩ hRunFB2 hMidB2
  obtain ⟨NA, sA, hIA, hEndA⟩ := exists_instructions_to fA2 hExecFA2
  obtain ⟨NB, sB, hIB, hEndB⟩ := exists_instructions_to fB2 hExecFB2
  have hsA0 : sA 0 = RR_BOOT_STEPS := by
    have hGe := running_ge_boot hRom r0 smps hIA.first.1.1
    have hLe := Nat.le_of_not_lt fun hlt => hIA.first.2 RR_BOOT_STEPS hlt hExecA0
    omega
  have hsB0 : sB 0 ≤ jB1 :=
    Nat.le_trans (Nat.le_of_not_lt fun hlt => hIB.first.2 fB1 hlt hExecFB1) hfB1Le
  have hNA : 1 ≤ NA := hIA.pos_of_lt (by rw [hEndA]; omega) hExecA0
  have hNB : 1 ≤ NB := hIB.pos_of_lt (by rw [hEndB]; omega) hExecFB1
  have hBootMb : ∀ k, RR_BOOT_STEPS ≤ k → RRRunning .B (afterClint k mem r0 smps) →
      ∀ a, inMailbox a = true →
        (afterClint k mem r0 smps).irq.base.mem a = (rrBootInitMem (fun _ => 0#8)) a := by
    intro k hk hRun a ha
    have hMbEq := (hInvUser k .B hk hRun).2.2 a ha
    have hb := rr_boot_userA mem hRom r0 smps
    rw [hMbEq, hb.2.2.2.1]
    have hMbA : 0x80001040 ≤ a.toNat ∧ a.toNat ≤ 0x8000104F := by
      unfold inMailbox at ha
      simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha
      exact ha
    have hV1 := rrBootInitMem_vault_sched_ctx mem
    have hV0 := rrBootInitMem_vault_sched_ctx (fun _ => 0#8)
    have hByteOf : ∀ {m1 m2 : BitVec 64 → BitVec 8} {x : BitVec 64},
        readU64 m1 x = readU64 m2 x → ∀ j, j < 8 → m1 (x + BitVec.ofNat 64 j) = m2 (x + BitVec.ofNat 64 j) := by
      intro m1 m2 x hEq j hj
      have hSplit : ∀ {w : Nat} {u1 u2 : BitVec w} {b1 b2 : BitVec 8}, u1 ++ b1 = u2 ++ b2 → u1 = u2 ∧ b1 = b2 := by
        intro w u1 u2 b1 b2 hApp
        constructor
        · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
          have h1 := congrArg (fun z => z.getLsbD (idx + 8)) hApp
          simpa [BitVec.getLsbD_append, show ¬(idx + 8 < 8) by omega, show idx + 8 - 8 = idx by omega] using h1
        · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
          have h1 := congrArg (fun z => z.getLsbD idx) hApp
          simpa [BitVec.getLsbD_append, hidx] using h1
      unfold readU64 at hEq
      obtain ⟨hEq, h0⟩ := hSplit hEq
      obtain ⟨hEq, h1⟩ := hSplit hEq
      obtain ⟨hEq, h2⟩ := hSplit hEq
      obtain ⟨hEq, h3⟩ := hSplit hEq
      obtain ⟨hEq, h4⟩ := hSplit hEq
      obtain ⟨hEq, h5⟩ := hSplit hEq
      obtain ⟨h7, h6⟩ := hSplit hEq
      match j, hj with
      | 0, _ => simpa [BitVec.add_zero] using h0
      | 1, _ => exact h1
      | 2, _ => exact h2
      | 3, _ => exact h3
      | 4, _ => exact h4
      | 5, _ => exact h5
      | 6, _ => exact h6
      | 7, _ => exact h7
      | _ + 8, h => omega
    by_cases hLo : a.toNat < 0x80001048
    · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001040 := ⟨_, rfl⟩
      have he : a = STAGE3_IPC_MSG_ADDR + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [he]; exact hByteOf (hV1.2.2.2.1.trans hV0.2.2.2.1.symm) j (by omega)
    · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001048 := ⟨_, rfl⟩
      have he : a = STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [he]; exact hByteOf (hV1.2.2.2.2.1.trans hV0.2.2.2.2.1.symm) j (by omega)
  exact ⟨NA, sA, NB, sB, jB1, jA2, hNA, hIA, hsA0, by rw [hsA0]; exact hjB1Gt, by rw [hEndA]; exact hfA2Gt,
    ⟨hUB1.priv, hUB1.satp⟩, hNB, hIB, hsB0, hjA2Gt, by rw [hEndB]; exact hfB2Gt,
    ⟨hUA2.priv, hUA2.satp⟩, hBootMb⟩

/-! ### Equal-progress theorems ("both runs get equally far") on `stepClint` -/

private theorem rr_fresh_arm_on_switch_in {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (d : Dom)
    {j0 k : Nat} (hj0 : RR_BOOT_STEPS ≤ j0) (hlt : j0 < k)
    (hOther : RRRunning d.other (afterClint j0 mem r0 smps))
    (hRun : RRRunning d (afterClint k mem r0 smps))
    (hFirst : ∀ i, j0 < i → i < k → ¬ RRRunning d (afterClint i mem r0 smps)) :
    ∃ arm, arm ≤ k ∧ k - arm ≤ 39 ∧
      (afterClint k mem r0 smps).mtimecmp = (smps arm).tick + RR_QUANTUM := by
  have hUo := rr_phase_of_running (rr_course hRom r0 smps j0 hj0) hOther
  have hOth : d.other.other = d := by cases d <;> rfl
  have hNoD : ∀ i, j0 ≤ i → i < k - 1 → ¬ RRRunning d.other.other (afterClint i mem r0 smps) := by
    rw [hOth]
    intro i hi1 hi2 hr
    rcases Nat.lt_or_eq_of_le hi1 with h | rfl
    · exact hFirst i h (by omega) hr
    · exact absurd (hOther.2.symm.trans hr.2) (by cases d <;> decide)
  obtain ⟨_, hSt⟩ := rr_while_not_other r0 smps d.other hUo (by omega) hNoD
  rcases hSt with ⟨hU', _⟩ | ⟨j, n, kind, ht, ho, _, _, hj1, hj2, hj3⟩ | ⟨hH, _⟩ | ⟨hUd, _⟩
  · have hStep := (rr_stepUser hU' (smps (k - 1))).1
    have hNext : afterClint k mem r0 smps = stepClint (smps (k - 1)) (afterClint (k - 1) mem r0 smps) := by
      rw [show k = (k - 1) + 1 by omega, afterClint_add]; rfl
    rw [← hNext] at hStep
    rcases hStep with hu | htr
    · exact absurd (hu.satp.symm.trans hRun.2) (by cases d <;> decide)
    · exact absurd (htr.priv.symm.trans hRun.1) (by decide)
  · have hEqK : k = j + n := by
      rcases Nat.lt_or_eq_of_le (show k ≤ j + n by omega) with hlt' | heq
      · have hm := (ho.mode (k - j) (by omega)).1
        rw [← afterClint_add, show j + (k - j) = k by omega] at hm
        exact absurd (hm.symm.trans hRun.1) (by decide)
      · exact heq
    cases kind with
    | retSame _ _ =>
      have hP := ho.post; dsimp only at hP
      have hSatp : (afterClint k mem r0 smps).irq.base.satp = d.other.satp := by
        rw [hEqK, afterClint_add]; exact hP.2.2.1
      exact absurd (hSatp.symm.trans hRun.2) (by cases d <;> decide)
    | haltBoth _ =>
      have hP := ho.post; dsimp only at hP
      have hPriv : (afterClint k mem r0 smps).irq.base.privMode = PRIV_M := by
        rw [hEqK, afterClint_add]; exact hP.1
      exact absurd (hPriv.symm.trans hRun.1) (by decide)
    | switchOther _ =>
      have hP := ho.post; dsimp only at hP
      refine ⟨j + (n - 39), by omega, by omega, ?_⟩
      rw [hEqK, afterClint_add, hP.2.2.2.2.2.2.2.2.2.2.2, ht.offset, BitVec.add_zero]
  · have hNext : afterClint k mem r0 smps = afterClint (k - 1) mem r0 smps := by
      rw [show k = (k - 1) + 1 by omega, afterClint_add]
      exact PhysProofOS.PreemptStrict.halted_mie0_stays hH.halted hH.mie (fun _ => smps (k - 1)) 1
    rw [hNext] at hRun
    exact absurd (hH.priv.symm.trans hRun.1) (by decide)
  · rw [hOth] at hUd
    rcases Nat.lt_or_eq_of_le (show j0 ≤ k - 1 by omega) with hlt' | heq
    · exact absurd ⟨hUd.priv, hUd.satp⟩ (hFirst (k - 1) hlt' (by omega))
    · rw [← heq] at hUd; exact absurd (hOther.2.symm.trans hUd.satp) (by cases d <;> decide)

private theorem bound_step_user {k n : Nat} (hn : n ≤ 132) (h : 75 * (k + 8590) + 8192 < 2 ^ 64) :
    75 * (max (k + 1 + n) (k + 1 + (n - 39) + 8192) + 265) + 8192 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (by omega) h

private theorem bound_next_exec {k2 n2 : Nat} (hn2 : n2 ≤ 132) (h : 75 * (k2 + 8723) + 8192 < 2 ^ 64) :
    75 * (k2 + 1 + n2 + 8590) + 8192 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (by omega) h

private theorem bound_next_exec_u {k2 : Nat} (h : 75 * (k2 + 8723) + 8192 < 2 ^ 64) :
    75 * (k2 + 1 + 8590) + 8192 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (by omega) h

private theorem bound_step_n {base n N s2n : Nat} (hn : n < N) (hs : s2n ≤ base + 8723 * n)
    (h : 75 * (base + 8723 * N) + 8192 < 2 ^ 64) :
    75 * (s2n + 8723) + 8192 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (by omega) h

/-- From any `RRUserState d` at step `k ≥ RR_BOOT_STEPS`, under any `ValidSchedule` without 64-bit
    `mtime` wrap, Domain `d` reaches its next carried-out instruction within `8,590` steps
    (immediately at `k` if its timer has not expired, or after one timer-interrupt handler and at
    most one peer quantum if its timer has expired). -/
private theorem next_exec_of_user {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) {smps : Nat → Sample} (hS : ValidSchedule smps) (d : Dom)
    {k : Nat} (hB : RR_BOOT_STEPS ≤ k)
    (hU : RRUserState d (afterClint k mem r0 smps))
    (hBound : 75 * (k + 8590) + 8192 < 2 ^ 64) :
    ∃ k', k ≤ k' ∧ k' ≤ k + 8590 ∧ Exec d mem r0 smps k' ∧
      ∀ i, k ≤ i → i < k' → ¬ Exec d mem r0 smps i := by
  cases hT : BitVec.ult (smps k).tick (afterClint k mem r0 smps).mtimecmp with
  | true =>
    exact ⟨k, Nat.le_refl _, by omega, ⟨⟨hU.priv, hU.satp⟩, hT⟩, fun i hi1 hi2 => by omega⟩
  | false =>
    have hNext : afterClint (k + 1) mem r0 smps = stepClint (smps k) (afterClint k mem r0 smps) := by
      rw [afterClint_add]; rfl
    obtain ⟨hTr, hCause, _, _, _⟩ := (rr_stepUser hU (smps k)).2.2.2.2 hT
    rw [← hNext] at hTr hCause
    obtain ⟨n, kind, ho, hPost, hMti, _⟩ := rr_trap_handles hTr (fun i => smps (k + 1 + i))
    have hK := hMti hCause
    split at hK
    · subst hK
      rw [← afterClint_add] at hPost
      have hP := ho.post; dsimp only at hP
      have hCmp1 : (afterClint (k + 1 + n) mem r0 smps).mtimecmp =
          (smps (k + 1 + (n - 39))).tick + RR_QUANTUM := by
        rw [afterClint_add (k + 1) n, hP.2.2.2.2.2.2.2.2.2.2.2, hTr.offset, BitVec.add_zero]
      have hOth : d.other.other = d := by cases d <;> rfl
      have hExD : readU64 (afterClint (k + 1 + n) mem r0 smps).irq.base.mem (exitedAddr d.other.other) = 0#64 := by
        rw [hOth]; exact hPost.2.1
      have hBnd1 := bound_step_user ho.bound hBound
      obtain ⟨j2, hj2Gt, hj2Le, hU2, _⟩ :=
        roundRobin_other_always_runs r0 hS d.other hPost.1 hCmp1 hExD hBnd1
      rw [hOth] at hU2
      obtain ⟨f, hfGt, hfLe, hRunF, hMid⟩ :=
        next_index (P := fun t => RRRunning d (afterClint t mem r0 smps))
          (k := k + 1 + n) (j2 - (k + 1 + n) - 1) j2 (by omega) ⟨hU2.priv, hU2.satp⟩
      have hFLe : f ≤ k + 8590 := by have := ho.bound; omega
      have hBndF : 75 * f + 8192 < 2 ^ 64 := by omega
      have hExecF : Exec d mem r0 smps f :=
        rr_exec_on_switch_in hRom r0 hS d (by omega) hfGt hBndF
          ⟨hPost.1.priv, hPost.1.satp⟩ hRunF hMid
      refine ⟨f, by omega, hFLe, hExecF, fun i hi1 hi2 hE => ?_⟩
      by_cases hiK : i = k
      · subst hiK; exact absurd (hT.symm.trans hE.2) (by decide)
      · by_cases hiMid : i < k + 1 + n
        · have hm := (ho.mode (i - (k + 1)) (by omega)).1
          rw [← afterClint_add, show k + 1 + (i - (k + 1)) = i by omega] at hm
          exact absurd (hm.symm.trans hE.1.1) (by decide)
        · by_cases hiEq : i = k + 1 + n
          · subst hiEq; exact absurd (hPost.1.satp.symm.trans hE.1.2) (by cases d <;> decide)
          · exact hMid i (by omega) hi2 hE.1
    · subst hK
      rw [← afterClint_add] at hPost
      have hP := ho.post; dsimp only at hP
      have hCmp1 : (afterClint (k + 1 + n) mem r0 smps).mtimecmp =
          (smps (k + 1 + (n - 39))).tick + RR_QUANTUM := by
        rw [afterClint_add (k + 1) n, hP.2.2.2.2.2.2.1]; simp [hTr.offset]
      have hEndLe : k + 1 + n ≤ k + 8590 := by have := ho.bound; omega
      have hBndE : 75 * (k + 1 + n) + 8192 < 2 ^ 64 := by omega
      have hFresh : BitVec.ult (smps (k + 1 + n)).tick (afterClint (k + 1 + n) mem r0 smps).mtimecmp = true := by
        rw [hCmp1]; exact rr_validSchedule_fresh hS (by omega) (by omega) hBndE
      refine ⟨k + 1 + n, by omega, hEndLe, ⟨⟨hPost.priv, hPost.satp⟩, hFresh⟩,
        fun i hi1 hi2 hE => ?_⟩
      by_cases hiK : i = k
      · subst hiK; exact absurd (hT.symm.trans hE.2) (by decide)
      · have hm := (ho.mode (i - (k + 1)) (by omega)).1
        rw [← afterClint_add, show k + 1 + (i - (k + 1)) = i by omega] at hm
        exact absurd (hm.symm.trans hE.1.1) (by decide)

private theorem byte_of_readU64_eq_nt {m1 m2 : BitVec 64 → BitVec 8} {x : BitVec 64}
    (hEq : readU64 m1 x = readU64 m2 x) :
    ∀ j, j < 8 → m1 (x + BitVec.ofNat 64 j) = m2 (x + BitVec.ofNat 64 j) := by
  have hSplit : ∀ {w : Nat} {u1 u2 : BitVec w} {b1 b2 : BitVec 8}, u1 ++ b1 = u2 ++ b2 → u1 = u2 ∧ b1 = b2 := by
    intro w u1 u2 b1 b2 hApp
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      have h1 := congrArg (fun z => z.getLsbD (idx + 8)) hApp
      simpa [BitVec.getLsbD_append, show ¬(idx + 8 < 8) by omega, show idx + 8 - 8 = idx by omega] using h1
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      have h1 := congrArg (fun z => z.getLsbD idx) hApp
      simpa [BitVec.getLsbD_append, hidx] using h1
  unfold readU64 at hEq
  obtain ⟨hEq, h0⟩ := hSplit hEq
  obtain ⟨hEq, h1⟩ := hSplit hEq
  obtain ⟨hEq, h2⟩ := hSplit hEq
  obtain ⟨hEq, h3⟩ := hSplit hEq
  obtain ⟨hEq, h4⟩ := hSplit hEq
  obtain ⟨hEq, h5⟩ := hSplit hEq
  obtain ⟨h7, h6⟩ := hSplit hEq
  intro j hj
  match j, hj with
  | 0, _ => simpa [BitVec.add_zero] using h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7
  | _ + 8, h => omega

private theorem byte_of_readU32_eq_nt {m1 m2 : BitVec 64 → BitVec 8} {x : BitVec 64}
    (hEq : readU32 m1 x = readU32 m2 x) :
    ∀ j, j < 4 → m1 (x + BitVec.ofNat 64 j) = m2 (x + BitVec.ofNat 64 j) := by
  have hSplit : ∀ {w : Nat} {u1 u2 : BitVec w} {b1 b2 : BitVec 8}, u1 ++ b1 = u2 ++ b2 → u1 = u2 ∧ b1 = b2 := by
    intro w u1 u2 b1 b2 hApp
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      have h1 := congrArg (fun z => z.getLsbD (idx + 8)) hApp
      simpa [BitVec.getLsbD_append, show ¬(idx + 8 < 8) by omega, show idx + 8 - 8 = idx by omega] using h1
    · apply BitVec.eq_of_getLsbD_eq; intro idx hidx
      have h1 := congrArg (fun z => z.getLsbD idx) hApp
      simpa [BitVec.getLsbD_append, hidx] using h1
  unfold readU32 at hEq
  obtain ⟨hEq, h0⟩ := hSplit hEq
  obtain ⟨hEq, h1⟩ := hSplit hEq
  obtain ⟨h3, h2⟩ := hSplit hEq
  intro j hj
  match j, hj with
  | 0, _ => simpa [BitVec.add_zero] using h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | _ + 4, h => omega

private theorem rrRomLoaded_bytes_eq_nt {m1 m2 : BitVec 64 → BitVec 8}
    (h1 : RRRomLoaded m1) (h2 : RRRomLoaded m2) {a : BitVec 64} (ha : inRRRomBytes a = true) :
    m1 a = m2 a := by
  have hb := (inRRRomBytes_iff a).mp ha
  obtain ⟨idx, hidxEq⟩ : ∃ idx, idx = (a.toNat - 0x80000000) / 4 := ⟨_, rfl⟩
  obtain ⟨off, hoffEq⟩ : ∃ off, off = (a.toNat - 0x80000000) % 4 := ⟨_, rfl⟩
  have hIdx : idx < 322 := by omega
  have hEq32 : readU32 m1 (rrPcOf idx) = readU32 m2 (rrPcOf idx) := (h1 idx hIdx).trans (h2 idx hIdx).symm
  have hAddr : a = rrPcOf idx + BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    unfold rrPcOf
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hAddr]
  exact byte_of_readU32_eq_nt hEq32 off (by omega)

private def rrStepHiddenNt (d : Dom) (a : BitVec 64) : Bool :=
  !(d.own a || inRRKernelFixed a || inMailbox a)

private theorem rrDomViewEq_to_rrSame_nt {d : Dom} {m1 m2 : ClintState} (h : RRDomViewEq d m1 m2) :
    RRSame (rrStepHiddenNt d) m1.irq.base.uartTx m2.irq.base.uartTx m1 m2 := by
  have hMem : ∀ a, inDram a = true → rrStepHiddenNt d a = false → m1.irq.base.mem a = m2.irq.base.mem a := by
    intro a _ hVis
    unfold rrStepHiddenNt inRRKernelFixed at hVis
    simp only [Bool.not_eq_false', Bool.or_eq_true] at hVis
    rcases hVis with ((hOwn | ((hRom | hPt) | hVf)) | hMb)
    · exact h.own a hOwn
    · exact rrRomLoaded_bytes_eq_nt h.user1.rom h.user2.rom hRom
    · rw [h.user1.pt a hPt, h.user2.pt a hPt]
    · unfold inVaultFixed STAGE3_VAULT_CANARY_ADDR STAGE3_VAULT_K1_ADDR STAGE3_VAULT_K2_ADDR at hVf
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, BitVec.le_def,
        BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat] at hVf
      rcases hVf with (hCan | hK1) | hK2
      · rw [hCan]; exact h.user1.canary.trans h.user2.canary.symm
      · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001020 := ⟨_, rfl⟩
        have he : a = STAGE3_VAULT_K1_ADDR + BitVec.ofNat 64 j := by
          apply BitVec.eq_of_toNat_eq; unfold STAGE3_VAULT_K1_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [he]; exact byte_of_readU64_eq_nt (h.user1.k1.trans h.user2.k1.symm) j (by omega)
      · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001028 := ⟨_, rfl⟩
        have he : a = STAGE3_VAULT_K2_ADDR + BitVec.ofNat 64 j := by
          apply BitVec.eq_of_toNat_eq; unfold STAGE3_VAULT_K2_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [he]; exact byte_of_readU64_eq_nt (h.user1.k2.trans h.user2.k2.symm) j (by omega)
    · exact h.mb a hMb
  have hPmp1 := h.user1.pmp; have hPmp2 := h.user2.pmp
  unfold stage3PmpActive at hPmp1 hPmp2
  exact {
    pc := h.pc, regs := h.regs, mem := hMem,
    uart := ⟨[], by simp, by simp⟩
    satp := h.user1.satp.trans h.user2.satp.symm
    mstatus := h.user1.mstatus.trans h.user2.mstatus.symm
    mtvec := h.user1.mtvec.trans h.user2.mtvec.symm
    trapCsrs := fun hM => absurd (h.user1.priv.symm.trans hM) (by decide)
    priv := h.user1.priv.trans h.user2.priv.symm
    halted := h.user1.running.1.trans h.user2.running.1.symm
    trapped := h.user1.running.2.trans h.user2.running.2.symm
    pmpcfg0 := hPmp1.1.trans hPmp2.1.symm
    pmpaddr0 := hPmp1.2.1.trans hPmp2.2.1.symm
    pmpaddr1 := hPmp1.2.2.1.trans hPmp2.2.2.1.symm
    pmpaddr2 := hPmp1.2.2.2.1.trans hPmp2.2.2.2.1.symm
    pmpaddr3 := hPmp1.2.2.2.2.1.trans hPmp2.2.2.2.2.1.symm
    pmpaddr4 := hPmp1.2.2.2.2.2.1.trans hPmp2.2.2.2.2.2.1.symm
    pmpaddr5 := hPmp1.2.2.2.2.2.2.1.trans hPmp2.2.2.2.2.2.2.1.symm
    pmpaddr6 := hPmp1.2.2.2.2.2.2.2.1.trans hPmp2.2.2.2.2.2.2.2.1.symm
    pmpaddr7 := hPmp1.2.2.2.2.2.2.2.2.trans hPmp2.2.2.2.2.2.2.2.2.symm
    mie := h.user1.mie.trans h.user2.mie.symm
    soft := h.user1.soft.trans h.user2.soft.symm
    msip := h.user1.msip.trans h.user2.msip.symm
    offset := h.user1.offset.trans h.user2.offset.symm
    mscratch := h.user1.mscratch.trans h.user2.mscratch.symm }

private theorem trap3_mcause_nt (st : Stage3State) (c t : BitVec 64) :
    (trap3 st c t).mcause = c := by
  unfold trap3; split <;> rfl

private theorem bumpWalk_priv_nt (st : Stage3State) : (bumpWalk st).privMode = st.privMode := by
  unfold bumpWalk; split <;> rfl

private theorem bumpDataWalk_priv_nt (st : Stage3State) : (bumpDataWalk st).privMode = st.privMode := by
  unfold bumpDataWalk; split <;> rfl

private theorem writeReg3_priv_nt (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) :
    (writeReg3 st rd v).privMode = st.privMode := by
  unfold writeReg3; split <;> rfl

private theorem writeCsr3_priv_nt (st : Stage3State) (csr : BitVec 12) (v : BitVec 64) :
    (writeCsr3 st csr v).privMode = st.privMode := by
  simp only [writeCsr3, apply_ite Stage3State.privMode]
  simp

private theorem doLoad3_umode_ne_mti {st : Stage3State} (hU : st.privMode = PRIV_U)
    (nextPc : BitVec 64) (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool)
    (hM : (doLoad3 st nextPc rd va width signed).privMode = PRIV_M) :
    (doLoad3 st nextPc rd va width signed).mcause ≠ CAUSE_MTI := by
  have hp : (bumpDataWalk st).privMode = PRIV_U := (bumpDataWalk_priv_nt st).trans hU
  revert hM
  unfold doLoad3
  dsimp only
  split
  · intro _; rw [trap3_mcause_nt]; decide
  · intro _; rw [trap3_mcause_nt]; decide
  · intro _; rw [trap3_mcause_nt]; decide
  · split
    · split
      · intro hM; dsimp only at hM; rw [writeReg3_priv_nt, hp] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_nt]; decide
    · split
      · intro hM; dsimp only at hM; rw [writeReg3_priv_nt, hp] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_nt]; decide
    · split
      · intro hM; dsimp only at hM; rw [writeReg3_priv_nt, hp] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_nt]; decide
    · split
      · intro hM; dsimp only at hM; rw [writeReg3_priv_nt, hp] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_nt]; decide
    · intro _; rw [trap3_mcause_nt]; decide

private theorem storeBytePhys3_priv_nt {st st2 : Stage3State} {pa : BitVec 64} {v : BitVec 8}
    (h : storeBytePhys3 st pa v = some st2) : st2.privMode = st.privMode := by
  unfold storeBytePhys3 at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h

private theorem doStore3_umode_ne_mti {st : Stage3State} (hU : st.privMode = PRIV_U)
    (nextPc va val : BitVec 64) (width : Nat)
    (hM : (doStore3 st nextPc va val width).privMode = PRIV_M) :
    (doStore3 st nextPc va val width).mcause ≠ CAUSE_MTI := by
  have hp : (bumpDataWalk st).privMode = PRIV_U := (bumpDataWalk_priv_nt st).trans hU
  revert hM
  unfold doStore3
  dsimp only
  split
  · intro _; rw [trap3_mcause_nt]; decide
  · intro _; rw [trap3_mcause_nt]; decide
  · intro _; rw [trap3_mcause_nt]; decide
  · split
    · split
      · rename_i st2 hst2
        intro hM
        have hp2 : st2.privMode = PRIV_U := (storeBytePhys3_priv_nt hst2).trans hp
        dsimp only at hM; rw [hp2] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_nt]; decide
    · split
      · intro hM; dsimp only at hM; rw [hp] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_nt]; decide
    · split
      · intro hM; dsimp only at hM; rw [hp] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_nt]; decide
    · split
      · intro hM; dsimp only at hM; rw [hp] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_nt]; decide
    · intro _; rw [trap3_mcause_nt]; decide

private theorem stepStage3_umode_trap_ne_mti {st : Stage3State}
    (hU : st.privMode = PRIV_U) (hH : st.halted = false)
    (hM : (stepStage3 st).privMode = PRIV_M) :
    (stepStage3 st).mcause ≠ CAUSE_MTI := by
  have hStop : st.stopped = false := hH
  have hpf : (bumpWalk { st with mcycle := st.mcycle + 1 }).privMode = PRIV_U :=
    (bumpWalk_priv_nt _).trans hU
  revert hM
  unfold stepStage3
  rw [hStop]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · intro _; rw [trap3_mcause_nt]; decide
  · intro _; rw [trap3_mcause_nt]; decide
  · intro _; rw [trap3_mcause_nt]; decide
  · split
    · intro _; rw [trap3_mcause_nt]; decide
    · generalize decodeStage3 _ = ins
      cases ins with
      | fence => intro hM; dsimp only at hM; rw [hpf] at hM; exact absurd hM (by decide)
      | sfenceVma _ _ =>
        dsimp only
        split
        · intro _; rw [trap3_mcause_nt]; decide
        · intro hM; dsimp only at hM; rw [hpf] at hM; exact absurd hM (by decide)
      | sret =>
        dsimp only
        split
        · intro _; rw [trap3_mcause_nt]; decide
        · intro hM; dsimp only at hM; split at hM <;> exact absurd hM (by decide)
      | base bi =>
        cases bi with
        | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
          exact doLoad3_umode_ne_mti hpf _ _ _ _ _
        | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
          exact doStore3_umode_ne_mti hpf _ _ _ _
        | jal _ _ | jalr _ _ _ | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
          dsimp only
          split
          · intro _; rw [trap3_mcause_nt]; decide
          · intro hM; dsimp only at hM; first | (rw [writeReg3_priv_nt, hpf] at hM; exact absurd hM (by decide))
                                              | (rw [hpf] at hM; exact absurd hM (by decide))
        | csrrw _ _ _ | csrrwi _ _ _ =>
          dsimp only
          split
          · intro _; rw [trap3_mcause_nt]; decide
          · intro hM; dsimp only at hM; rw [writeCsr3_priv_nt, writeReg3_priv_nt, hpf] at hM; exact absurd hM (by decide)
        | csrrs _ _ _ | csrrc _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
          dsimp only
          split
          · intro _; rw [trap3_mcause_nt]; decide
          · intro hM; dsimp only at hM
            split at hM
            · rw [writeCsr3_priv_nt, writeReg3_priv_nt, hpf] at hM; exact absurd hM (by decide)
            · rw [writeReg3_priv_nt, hpf] at hM; exact absurd hM (by decide)
        | ecall =>
          intro _; dsimp only; rw [hpf]
          simp only [show (PRIV_U == PRIV_S) = false by decide,
            Bool.false_eq_true, ↓reduceIte, trap3_mcause_nt]
          decide
        | ebreak => intro _; dsimp only; rw [trap3_mcause_nt]; decide
        | illegal _ => intro _; dsimp only; rw [trap3_mcause_nt]; decide
        | mret =>
          intro _; dsimp only; rw [hpf]
          simp only [show (PRIV_U != PRIV_M) = true by decide, ↓reduceIte, trap3_mcause_nt]
          decide
        | wfi =>
          dsimp only
          split
          · intro _; rw [trap3_mcause_nt]; decide
          · intro hM; dsimp only at hM; rw [hpf] at hM; exact absurd hM (by decide)
        | _ =>
          intro hM; dsimp only at hM
          rw [writeReg3_priv_nt, hpf] at hM
          exact absurd hM (by decide)
      | _ =>
        intro hM; dsimp only at hM
        rw [writeReg3_priv_nt, hpf] at hM
        exact absurd hM (by decide)

private theorem rr_stepUser_trap_ne_mti {d : Dom} {m : ClintState} (h : RRUserState d m)
    (i : Sample) (hNoIrq : BitVec.ult i.tick m.mtimecmp = true)
    (hM : (stepClint i m).irq.base.privMode = PRIV_M) :
    (stepClint i m).irq.base.mcause ≠ CAUSE_MTI := by
  have hTaken : m.irq.taken (m.lines i) = none := by
    have hMtime : m.mtime i = i.tick := by unfold ClintState.mtime; rw [h.offset, BitVec.add_zero]
    have hLines : m.lines i = i.ext ++ BitVec.ofBool (!BitVec.ult i.tick m.mtimecmp) ++ 0#1 := by
      unfold ClintState.lines; rw [hMtime, h.msip]
    have hPend : m.irq.pending (m.lines i) = 0#64 := by
      unfold IrqState.pending IrqState.mip
      rw [h.soft, BitVec.zero_or, h.mie, hLines, hNoIrq]
      have hKey : ∀ e : BitVec 1, lineBits (e ++ BitVec.ofBool (!true) ++ 0#1) &&& 0x80#64 = 0#64 := by decide
      exact hKey i.ext
    unfold IrqState.taken irqOn; rw [h.priv, h.mstatus, hPend]; decide
  have hIrqNone : irqAccess m.irq.base = none := by
    unfold irqAccess
    cases fetchWord m.irq.base with
    | none => rfl
    | some w =>
      dsimp only
      cases csrAccessOf m.irq.base (decodeStage3 w) with
      | none => rfl
      | some a => simp [h.priv, show (PRIV_U == PRIV_M) = false by decide]
  unfold stepClint at hM ⊢
  cases hC : (if m.starts i then clintAccess m.irq.base else none) with
  | some x =>
    rw [hC] at hM
    rcases x with ⟨a, r, p⟩
    unfold ClintState.access at hM
    dsimp only at hM
    split at hM
    · have hp : (bumpDataWalk (running m.irq.base)).privMode = PRIV_U :=
        (bumpDataWalk_priv_nt _).trans ((bumpWalk_priv_nt _).trans h.priv)
      dsimp only at hM; rw [hp] at hM; exact absurd hM (by decide)
    · have hp : ∀ v, (writeReg3 (bumpDataWalk (running m.irq.base)) a.rd v).privMode = PRIV_U := fun v =>
        (writeReg3_priv_nt _ _ v).trans ((bumpDataWalk_priv_nt _).trans ((bumpWalk_priv_nt _).trans h.priv))
      dsimp only at hM; rw [hp] at hM; exact absurd hM (by decide)
  | none =>
    rw [hC] at hM
    dsimp only at hM ⊢
    unfold stepIrq at hM ⊢
    rw [h.running.1, hTaken] at hM ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, hIrqNone] at hM ⊢
    exact stepStage3_umode_trap_ne_mti h.priv h.running.1 hM

private theorem rr_parked_never_runs_nt {mem : BitVec 64 → BitVec 8}
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (d : Dom) {j0 : Nat}
    (hU0 : RRUserState d.other (afterClint j0 mem r0 smps))
    (hEx : readU64 (afterClint j0 mem r0 smps).irq.base.mem (exitedAddr d) = 1#64) :
    ∀ m, ¬ RRRunning d (afterClint (j0 + m) mem r0 smps) := by
  have hOth : d.other.other = d := by cases d <;> rfl
  have hInv : ∀ m,
      (RRUserState d.other (afterClint (j0 + m) mem r0 smps) ∧
        readU64 (afterClint (j0 + m) mem r0 smps).irq.base.mem (exitedAddr d) = 1#64) ∨
      (∃ j n kind, RRTrapState d.other (afterClint j mem r0 smps) ∧
        RROutcome d.other (afterClint j mem r0 smps) n (fun i => smps (j + i)) kind ∧
        (match kind with
         | .retSame _ _ => RRUserState d.other (afterClint (j + n) mem r0 smps) ∧
             readU64 (afterClint (j + n) mem r0 smps).irq.base.mem (exitedAddr d) = 1#64
         | .switchOther _ => False
         | .haltBoth _ => RRHalted (afterClint (j + n) mem r0 smps)) ∧
        j ≤ j0 + m ∧ j0 + m < j + n) ∨
      RRHalted (afterClint (j0 + m) mem r0 smps) := by
    intro m
    induction m with
    | zero => exact .inl ⟨hU0, hEx⟩
    | succ m ih =>
      have hNext : afterClint (j0 + (m + 1)) mem r0 smps =
          stepClint (smps (j0 + m)) (afterClint (j0 + m) mem r0 smps) := by
        rw [show j0 + (m + 1) = (j0 + m) + 1 by omega, afterClint_add]; rfl
      rcases ih with ⟨hUm, hExm⟩ | ⟨j, n, kind, ht, ho, hEnd, hj1, hj2⟩ | hHm
      · have hStep := rr_stepUser hUm (smps (j0 + m))
        have hEx' : readU64 (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.mem (exitedAddr d) = 1#64 := by
          rw [hNext]
          refine (readU64_congr_nt fun i hi => hStep.2.1 _ ?_).trans hExm
          cases d <;> (simp only [Dom.other, Dom.data, inDomAData, inDomBData, exitedAddr,
            RR_EXITED_A_ADDR, RR_EXITED_B_ADDR, Bool.and_eq_false_iff, decide_eq_false_iff_not,
            BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        rcases hStep.1 with hu' | ht'
        · rw [← hNext] at hu'; exact .inl ⟨hu', hEx'⟩
        · rw [← hNext] at ht'
          obtain ⟨n, kind, ho, hPost, hMti, hExit, hFault, hSend, hVer, hOther⟩ :=
            rr_trap_handles ht' (fun i => smps (j0 + (m + 1) + i))
          refine .inr (.inl ⟨j0 + (m + 1), n, kind, ht', ho, ?_, Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩)
          cases kind with
          | retSame rearmed _ =>
            rw [afterClint_add (j0 + (m + 1)) n]
            refine ⟨hPost, ?_⟩
            have hP := ho.post; dsimp only at hP
            cases rearmed with
            | true =>
              rw [(hP.2.2.2.2.2.2.2.1 rfl).1]
              refine (readU64_congr_nt fun i hi => writeCtx_outside _ _ _ _ ?_).trans hEx'
              rw [← Bool.not_eq_true, inCtx_iff]
              cases d <;> (simp only [Dom.other, exitedAddr, RR_EXITED_A_ADDR, RR_EXITED_B_ADDR,
                BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            | false =>
              refine (readU64_congr_nt fun i hi => (hP.2.2.2.2.2.2.2.2 rfl).2.2.1 _ ?_ ?_).trans hEx'
              · unfold inMailbox; cases d <;> (simp only [exitedAddr, RR_EXITED_A_ADDR, RR_EXITED_B_ADDR,
                  Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              · rw [← Bool.not_eq_true, inCtx_iff]
                cases d <;> (simp only [Dom.other, exitedAddr, RR_EXITED_A_ADDR, RR_EXITED_B_ADDR,
                  BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          | switchOther _ =>
            rw [hOth] at hMti hExit hFault
            rcases ht'.cause with hC | hC
            · have h := hMti hC; simp only [hEx', show (1#64 : BitVec 64) = 0#64 ↔ False by decide, ↓reduceIte] at h; cases h
            · by_cases hEc : (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.mcause = CAUSE_ECALL_U
              · by_cases hEx7 : (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.regs 17#5 = SYS_EXIT
                · have h := hExit hEc hEx7; simp only [hEx', show (1#64 : BitVec 64) = 0#64 ↔ False by decide, ↓reduceIte] at h; cases h
                · by_cases hOwn : (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.regs 17#5 =
                      (if d.other = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC)
                  · cases d with
                    | B => have h := hSend rfl hEc hOwn; split at h <;> cases h.1
                    | A => have h := hVer rfl hEc hOwn; dsimp only at h; split at h <;> cases h.1
                  · cases (hOther hEc hEx7 hOwn).1
              · have h := hFault hC hEc; simp only [hEx', show (1#64 : BitVec 64) = 0#64 ↔ False by decide, ↓reduceIte] at h; cases h
          | haltBoth _ =>
            rw [afterClint_add (j0 + (m + 1)) n]; exact hPost
      · by_cases hlt : j0 + (m + 1) < j + n
        · exact .inr (.inl ⟨j, n, kind, ht, ho, hEnd, by omega, hlt⟩)
        · have heq : j0 + (m + 1) = j + n := by omega
          rw [heq]
          cases kind with
          | retSame _ _ => exact .inl hEnd
          | switchOther _ => exact hEnd.elim
          | haltBoth _ => exact .inr (.inr hEnd)
      · have hStay : afterClint (j0 + (m + 1)) mem r0 smps = afterClint (j0 + m) mem r0 smps := by
          rw [show j0 + (m + 1) = (j0 + m) + 1 by omega, afterClint_add]
          exact PhysProofOS.PreemptStrict.halted_mie0_stays hHm.halted hHm.mie (fun _ => smps (j0 + m)) 1
        rw [hStay]; exact .inr (.inr hHm)
  intro m hRun
  rcases hInv m with ⟨hUm, _⟩ | ⟨j, n, _, _, ho, _, hj1, hj2⟩ | hHm
  · exact absurd (hUm.satp.symm.trans hRun.2) (by cases d <;> decide)
  · have hm := (ho.mode (j0 + m - j) (by omega)).1
    rw [← afterClint_add, show j + (j0 + m - j) = j0 + m by omega] at hm
    exact absurd (hm.symm.trans hRun.1) (by decide)
  · exact absurd (hHm.priv.symm.trans hRun.1) (by decide)

private theorem step_to_next_exec {mem1 mem2 : BitVec 64 → BitVec 8}
    (hR2 : RRRomLoaded mem2) (r0 r0' : BitVec 5 → BitVec 64)
    {smps1 smps2 : Nat → Sample} (hS2 : ValidSchedule smps2) (d : Dom)
    {k1 k2 k1' : Nat} (hB2 : RR_BOOT_STEPS ≤ k2)
    (hv : View d (afterClint k1 mem1 r0 smps1) (afterClint k2 mem2 r0' smps2))
    (hMb : ∀ a, inMailbox a = true →
      (afterClint k1 mem1 r0 smps1).irq.base.mem a = (afterClint k2 mem2 r0' smps2).irq.base.mem a)
    (e1 : Exec d mem1 r0 smps1 k1) (e2 : Exec d mem2 r0' smps2 k2)
    (hlt1 : k1 < k1') (f1 : Exec d mem1 r0 smps1 k1')
    (hBound : 75 * (k2 + 8723) + 8192 < 2 ^ 64) :
    ∃ k2', k2 < k2' ∧ k2' ≤ k2 + 8723 ∧ Exec d mem2 r0' smps2 k2' ∧
      ∀ i, k2 < i → i < k2' → ¬ Exec d mem2 r0' smps2 i := by
  have hEq : RRDomViewEq d (afterClint k1 mem1 r0 smps1) (afterClint k2 mem2 r0' smps2) :=
    ⟨hv.user1, hv.user2, hv.pc, hv.regs, hv.own, hMb⟩
  have hSame0 := rrDomViewEq_to_rrSame_nt hEq
  have hHid : ∀ a, d.own a = true → rrStepHiddenNt d a = false := fun a ha => by
    unfold rrStepHiddenNt; simp [ha]
  have hSame1 := rr_stepUserSame hHid hEq.user1 hEq.user2 hSame0 (smps1 k1) (smps2 k2) (e1.2.trans e2.2.symm)
  have hN1 : afterClint (k1 + 1) mem1 r0 smps1 = stepClint (smps1 k1) (afterClint k1 mem1 r0 smps1) := by
    rw [afterClint_add]; rfl
  have hN2 : afterClint (k2 + 1) mem2 r0' smps2 = stepClint (smps2 k2) (afterClint k2 mem2 r0' smps2) := by
    rw [afterClint_add]; rfl
  rw [← hN1, ← hN2] at hSame1
  have hSt1 := (rr_stepUser hEq.user1 (smps1 k1)).1
  have hSt2 := (rr_stepUser hEq.user2 (smps2 k2)).1
  rw [← hN1] at hSt1; rw [← hN2] at hSt2
  rcases hSt1 with hU1 | hTr1
  · have hU2 : RRUserState d (afterClint (k2 + 1) mem2 r0' smps2) := by
      rcases hSt2 with hu2 | htr2
      · exact hu2
      · exact absurd (hU1.priv.symm.trans (hSame1.priv.trans htr2.priv)) (by decide)
    obtain ⟨k2', hGe, hLe, hEx, hNo⟩ :=
      next_exec_of_user hR2 r0' hS2 d (by omega) hU2 (bound_next_exec_u hBound)
    exact ⟨k2', by omega, by omega, hEx, fun i hi1 hi2 => hNo i (by omega) hi2⟩
  · have hTr2 : RRTrapState d (afterClint (k2 + 1) mem2 r0' smps2) := by
      rcases hSt2 with hu2 | htr2
      · exact absurd (hTr1.priv.symm.trans (hSame1.priv.trans hu2.priv)) (by decide)
      · exact htr2
    have hTrCsrs := hSame1.trapCsrs hTr1.priv
    obtain ⟨n1, kind1, ho1, hPost1, hMti1, hExit1, hFault1, hSend1, hVer1, hOther1⟩ :=
      rr_trap_handles hTr1 (fun i => smps1 (k1 + 1 + i))
    obtain ⟨n2, kind2, ho2, hPost2, _, _, _, hSend2, hVer2, hOther2⟩ :=
      rr_trap_handles hTr2 (fun i => smps2 (k2 + 1 + i))
    have hLe1 : k1 + 1 + n1 ≤ k1' := Classical.byContradiction fun hgt => by
      have hm := (ho1.mode (k1' - (k1 + 1)) (by omega)).1
      rw [← afterClint_add, show k1 + 1 + (k1' - (k1 + 1)) = k1' by omega] at hm
      exact absurd (hm.symm.trans f1.1.1) (by decide)
    have hNeMti1 : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.mcause ≠ CAUSE_MTI := by
      rw [hN1]
      exact rr_stepUser_trap_ne_mti hEq.user1 (smps1 k1) e1.2 (by rw [← hN1]; exact hTr1.priv)
    have hNotParked1 : ∀ parked, kind1 ≠ .switchOther parked := fun parked hK => by
      subst hK
      have hParkedTrue : parked = true := by
        rcases hTr1.cause with hC | hC
        · exact absurd hC hNeMti1
        · by_cases hEc : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.mcause = CAUSE_ECALL_U
          · by_cases hEx : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.regs 17#5 = SYS_EXIT
            · have h := hExit1 hEc hEx; split at h <;> cases h; rfl
            · by_cases hOwn : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.regs 17#5 =
                  (if d = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC)
              · cases d with
                | A => have h := hSend1 rfl hEc hOwn; split at h <;> cases h.1
                | B => have h := hVer1 rfl hEc hOwn; dsimp only at h; split at h <;> cases h.1
              · cases (hOther1 hEc hEx hOwn).1
          · have h := hFault1 hC hEc; split at h <;> cases h; rfl
      subst hParkedTrue
      obtain ⟨hUo, hExD, _⟩ := hPost1
      rw [← afterClint_add] at hUo hExD
      have hNever := rr_parked_never_runs_nt r0 smps1 d hUo hExD (k1' - (k1 + 1 + n1))
      rw [show k1 + 1 + n1 + (k1' - (k1 + 1 + n1)) = k1' by omega] at hNever
      exact hNever f1.1
    have hNotHalt1 : ∀ ce, kind1 ≠ .haltBoth ce := fun ce hK => by
      subst hK; rw [← afterClint_add] at hPost1
      have hEqH : afterClint k1' mem1 r0 smps1 = afterClint (k1 + 1 + n1) mem1 r0 smps1 := by
        rw [show k1' = (k1 + 1 + n1) + (k1' - (k1 + 1 + n1)) by omega, afterClint_add]
        exact PhysProofOS.PreemptStrict.halted_mie0_stays hPost1.halted hPost1.mie _ _
      have hPriv1' : (afterClint k1' mem1 r0 smps1).irq.base.privMode = PRIV_M := by
        rw [hEqH]; exact hPost1.priv
      exact absurd (hPriv1'.symm.trans f1.1.1) (by decide)
    have hEc1 : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.mcause = CAUSE_ECALL_U := by
      rcases hTr1.cause with hC | hC
      · exact absurd hC hNeMti1
      · exact Classical.byContradiction fun hNe => by
          have h := hFault1 hC hNe; split at h
          · exact hNotParked1 true h
          · exact hNotHalt1 false h
    have hNoExit1 : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.regs 17#5 ≠ SYS_EXIT := by
      intro hEx; have h := hExit1 hEc1 hEx; split at h
      · exact hNotParked1 true h
      · exact hNotHalt1 true h
    have hEc2 : (afterClint (k2 + 1) mem2 r0' smps2).irq.base.mcause = CAUSE_ECALL_U :=
      hTrCsrs.2.1.symm.trans hEc1
    have hNoExit2 : (afterClint (k2 + 1) mem2 r0' smps2).irq.base.regs 17#5 ≠ SYS_EXIT := by
      rw [← hSame1.regs]; exact hNoExit1
    have hKind2Ret : ∃ txt2, kind2 = .retSame false txt2 := by
      by_cases hOwn2 : (afterClint (k2 + 1) mem2 r0' smps2).irq.base.regs 17#5 =
          (if d = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC)
      · cases d with
        | A =>
          have hS := hSend2 rfl hEc2 hOwn2
          split at hS
          · exact ⟨textIpc, hS.1⟩
          · exact ⟨[], hS.1⟩
        | B =>
          have hV := hVer2 rfl hEc2 hOwn2
          dsimp only at hV
          split at hV
          · exact ⟨[], hV.1⟩
          · exact ⟨_, hV.1⟩
      · exact ⟨[], (hOther2 hEc2 hNoExit2 hOwn2).1⟩
    obtain ⟨txt2, hK2⟩ := hKind2Ret
    subst hK2
    rw [← afterClint_add] at hPost2
    obtain ⟨k2', hGe, hLe, hEx, hNo⟩ :=
      next_exec_of_user hR2 r0' hS2 d (by omega) hPost2 (bound_next_exec ho2.bound hBound)
    refine ⟨k2', by have := ho2.pos; omega, by have := ho2.bound; omega, hEx, fun i hi1 hi2 hEi => ?_⟩
    by_cases hMid : i < k2 + 1 + n2
    · have hm := (ho2.mode (i - (k2 + 1)) (by omega)).1
      rw [← afterClint_add, show k2 + 1 + (i - (k2 + 1)) = i by omega] at hm
      exact absurd (hm.symm.trans hEi.1.1) (by decide)
    · exact hNo i (by omega) hi2 hEi

/-- **Equal-progress theorem for Domain A (`A_gets_equally_far`):**
    if run 1 reaches Domain A's `N`-th carried-out instruction (`Instructions .A mem1 r0 smps1 s1 N`),
    then for ANY reset-clean memory `mem2` agreeing on `Dom.A.own`, ANY initial GPRs `r0'`, and
    ANY `ValidSchedule smps2` without 64-bit `mtime` wrap (`75 * (RR_BOOT_STEPS + 8723 * N) + 8192 < 2^64`),
    run 2 ALSO reaches Domain A's `N`-th carried-out instruction, within `RR_BOOT_STEPS + 8723 * N` steps. -/
theorem A_gets_equally_far {mem1 mem2 : BitVec 64 → BitVec 8}
    (hR1 : RRRomLoaded mem1) (hR2 : RRRomLoaded mem2)
    (hA : ∀ a, Dom.A.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) {smps1 smps2 : Nat → Sample}
    (hS2 : ValidSchedule smps2)
    (s1 : Nat → Nat) (N : Nat)
    (h1 : Instructions .A mem1 r0 smps1 s1 N)
    (hBound : 75 * (RR_BOOT_STEPS + 8723 * N) + 8192 < 2 ^ 64) :
    ∃ s2, Instructions .A mem2 r0' smps2 s2 N ∧ s2 N ≤ RR_BOOT_STEPS + 8723 * N := by
  have key : ∀ n, n ≤ N → ∃ s2, Instructions .A mem2 r0' smps2 s2 n ∧
      s2 n ≤ RR_BOOT_STEPS + 8723 * n ∧
      View .A (afterClint (s1 n) mem1 r0 smps1) (afterClint (s2 n) mem2 r0' smps2) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hEx2 : Exec .A mem2 r0' smps2 RR_BOOT_STEPS := rr_exec_A_at_boot hR2 r0' hS2
      let s0 : Nat → Nat := fun _ => RR_BOOT_STEPS
      have hI2 : Instructions .A mem2 r0' smps2 s0 0 :=
        ⟨⟨hEx2, fun t ht hE => by
          dsimp only [s0] at ht
          exact absurd (running_ge_boot hR2 r0' smps2 hE.1) (by omega)⟩,
         fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      have hV := A_learns_nothing_no_timer hR1 hR2 hA r0 r0' smps1 smps2 s1 s0 0
        (h1.take (Nat.zero_le N)) hI2
      exact ⟨s0, hI2, Nat.le_add_right RR_BOOT_STEPS _,
        ⟨hV.user1, hV.user2, hV.pc, hV.regs, hV.own, fun _ => hV.mb⟩⟩
    | succ n ih =>
      intro hn
      obtain ⟨s2p, hI2p, hLep, hv⟩ := ih (by omega)
      have e1 := h1.exec n (by omega)
      have e2 := hI2p.exec n (Nat.le_refl _)
      have n1 := h1.next n hn
      obtain ⟨next2, hGt, hLe, hEx, hNo⟩ :=
        step_to_next_exec hR2 r0 r0' hS2 .A (running_ge_boot hR2 r0' smps2 e2.1)
          hv (hv.mbA rfl) e1 e2 n1.1 n1.2.1 (bound_step_n hn hLep hBound)
      let s2 : Nat → Nat := fun i => if i ≤ n then s2p i else next2
      have hI2 : Instructions .A mem2 r0' smps2 s2 (n + 1) := by
        refine ⟨?_, ?_⟩
        · simp only [s2, Nat.zero_le, ↓reduceIte]; exact hI2p.first
        · intro i hi
          by_cases hlt : i < n
          · simp only [s2, Nat.le_of_lt hlt, ↓reduceIte, show i + 1 ≤ n by omega]
            exact hI2p.next i hlt
          · have heq : i = n := by omega
            rw [heq]
            simp only [s2, Nat.le_refl, ↓reduceIte, show ¬ (n + 1 ≤ n) by omega]
            exact ⟨hGt, hEx, hNo⟩
      have hV' := A_learns_nothing_no_timer hR1 hR2 hA r0 r0' smps1 smps2 s1 s2 (n + 1)
        (h1.take hn) hI2
      have hLeS2 : s2 (n + 1) ≤ RR_BOOT_STEPS + 8723 * (n + 1) := by
        change (if n + 1 ≤ n then s2p (n + 1) else next2) ≤ RR_BOOT_STEPS + 8723 * (n + 1)
        simp only [show ¬ (n + 1 ≤ n) by omega, ↓reduceIte]
        exact Nat.le_trans hLe (by rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.add_le_add_right hLep 8723)
      exact ⟨s2, hI2, hLeS2, ⟨hV'.user1, hV'.user2, hV'.pc, hV'.regs, hV'.own, fun _ => hV'.mb⟩⟩
  obtain ⟨s2, hI2, hLe, _⟩ := key N (Nat.le_refl _)
  exact ⟨s2, hI2, hLe⟩

/-- **Combined equal-progress + timer-free confidentiality for Domain A (`A_gets_equally_far_and_learns_nothing`):**
    whenever run 1 reaches Domain A's `N`-th carried-out instruction, any agreeing `ValidSchedule`
    run 2 without 64-bit `mtime` wrap ALSO reaches Domain A's `N`-th carried-out instruction (within
    `RR_BOOT_STEPS + 8723 * N` steps) AND has bit-for-bit identical `RRDomViewEq .A` there. -/
theorem A_gets_equally_far_and_learns_nothing {mem1 mem2 : BitVec 64 → BitVec 8}
    (hR1 : RRRomLoaded mem1) (hR2 : RRRomLoaded mem2)
    (hA : ∀ a, Dom.A.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) {smps1 smps2 : Nat → Sample}
    (hS2 : ValidSchedule smps2)
    (s1 : Nat → Nat) (N : Nat)
    (h1 : Instructions .A mem1 r0 smps1 s1 N)
    (hBound : 75 * (RR_BOOT_STEPS + 8723 * N) + 8192 < 2 ^ 64) :
    ∃ s2, Instructions .A mem2 r0' smps2 s2 N ∧ s2 N ≤ RR_BOOT_STEPS + 8723 * N ∧
      RRDomViewEq .A (afterClint (s1 N) mem1 r0 smps1) (afterClint (s2 N) mem2 r0' smps2) := by
  obtain ⟨s2, h2, hLe⟩ := A_gets_equally_far hR1 hR2 hA r0 r0' hS2 s1 N h1 hBound
  exact ⟨s2, h2, hLe, A_learns_nothing_no_timer hR1 hR2 hA r0 r0' smps1 smps2 s1 s2 N h1 h2⟩

/-- **Equal-progress theorem for Domain B (`B_gets_equally_far`):**
    if run 1 reaches Domain B's `N`-th carried-out instruction (`Instructions .B mem1 r0 smps1 s1 N`),
    then for ANY reset-clean memory `mem2` agreeing on `Dom.B.own`, ANY initial GPRs `r0'`, and
    ANY `ValidSchedule smps2` without 64-bit `mtime` wrap (`75 * (17964 + 8723 * N) + 8192 < 2^64`),
    provided that whenever run 2 reaches Domain B's `i`-th carried-out instruction (`i < N`) its
    IPC mailbox agrees with run 1 at `s1 i` (`hMb`), run 2 ALSO reaches Domain B's `N`-th
    carried-out instruction, within `17964 + 8723 * N` steps. -/
theorem B_gets_equally_far {mem1 mem2 : BitVec 64 → BitVec 8}
    (hR1 : RRRomLoaded mem1) (hR2 : RRRomLoaded mem2)
    (hB : ∀ a, Dom.B.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) {smps1 smps2 : Nat → Sample}
    (hS2 : ValidSchedule smps2)
    (s1 : Nat → Nat) (N : Nat)
    (h1 : Instructions .B mem1 r0 smps1 s1 N)
    (hBound : 75 * (17964 + 8723 * N) + 8192 < 2 ^ 64)
    (hMb : ∀ i (s2' : Nat → Nat), i < N →
      Instructions .B mem2 r0' smps2 s2' i →
      ∀ a, inMailbox a = true →
        (afterClint (s1 i) mem1 r0 smps1).irq.base.mem a =
        (afterClint (s2' i) mem2 r0' smps2).irq.base.mem a) :
    ∃ s2, Instructions .B mem2 r0' smps2 s2 N ∧ s2 N ≤ 17964 + 8723 * N := by
  have key : ∀ n, n ≤ N → ∃ s2, Instructions .B mem2 r0' smps2 s2 n ∧
      s2 n ≤ 17964 + 8723 * n ∧
      View .B (afterClint (s1 n) mem1 r0 smps1) (afterClint (s2 n) mem2 r0' smps2) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hExA0 : Exec .A mem2 r0' smps2 RR_BOOT_STEPS := rr_exec_A_at_boot hR2 r0' hS2
      obtain ⟨jB, hjBGt, hjBLe, hUB, _⟩ := roundRobin_a_loops_b_still_runs hR2 r0' hS2
      obtain ⟨fB, hfBGt, hfBLe, hRunFB, hMidB⟩ :=
        next_index (P := fun t => RRRunning .B (afterClint t mem2 r0' smps2))
          (k := RR_BOOT_STEPS) (jB - RR_BOOT_STEPS - 1) jB (by omega) ⟨hUB.priv, hUB.satp⟩
      have hExFB : Exec .B mem2 r0' smps2 fB :=
        rr_exec_on_switch_in hR2 r0' hS2 .B (Nat.le_refl _) hfBGt (by omega) hExA0.1 hRunFB hMidB
      have hI2 : Instructions .B mem2 r0' smps2 (fun _ => fB) 0 := by
        refine ⟨⟨hExFB, fun t ht hE => ?_⟩, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
        have hGe := running_ge_boot hR2 r0' smps2 hE.1
        rcases Nat.lt_or_eq_of_le hGe with hgt | heq
        · exact hMidB t hgt ht hE.1
        · rw [← heq] at hE; exact absurd (hExA0.1.2.symm.trans hE.1.2) (by decide)
      obtain ⟨f1, hF1Gt, hF1Le, hUb1, hPc1, hReg1, hOwn1⟩ := rr_first_B_entry hR1 r0 smps1 h1.first.1.1
      obtain ⟨f2, hF2Gt, hF2Le, hUb2, hPc2, hReg2, hOwn2⟩ := rr_first_B_entry hR2 r0' smps2 hI2.first.1.1
      have v0 : View .B (afterClint f1 mem1 r0 smps1) (afterClint f2 mem2 r0' smps2) :=
        ⟨hUb1, hUb2, hPc1.trans hPc2.symm, funext fun r => (hReg1 r).trans (hReg2 r).symm,
         fun a ha => (hOwn1 a ha).trans ((hB a ha).trans (hOwn2 a ha).symm),
         fun h => nomatch h⟩
      have v : View .B (afterClint (s1 0) mem1 r0 smps1) (afterClint fB mem2 r0' smps2) :=
        ((gap hR1 r0 smps1 .B (s1 0 - f1) f1 (s1 0) (by omega) (by omega)
          ⟨hUb1.priv, hUb1.satp⟩ h1.first.1.1 fun i _ q => h1.first.2 i q).symm.trans v0).trans
          (gap hR2 r0' smps2 .B (fB - f2) f2 fB (by omega) (by omega)
          ⟨hUb2.priv, hUb2.satp⟩ hExFB.1 fun i _ q => hI2.first.2 i q)
      exact ⟨fun _ => fB, hI2, by dsimp only; omega, v⟩
    | succ n ih =>
      intro hn
      obtain ⟨s2p, hI2p, hLep, hv⟩ := ih (by omega)
      have e1 := h1.exec n (by omega)
      have e2 := hI2p.exec n (Nat.le_refl _)
      have n1 := h1.next n hn
      have hMbN := hMb n s2p hn hI2p
      obtain ⟨next2, hGt, hLe, hEx, hNo⟩ :=
        step_to_next_exec hR2 r0 r0' hS2 .B (running_ge_boot hR2 r0' smps2 e2.1)
          hv hMbN e1 e2 n1.1 n1.2.1 (bound_step_n hn hLep hBound)
      let s2 : Nat → Nat := fun i => if i ≤ n then s2p i else next2
      have hI2 : Instructions .B mem2 r0' smps2 s2 (n + 1) := by
        refine ⟨?_, ?_⟩
        · simp only [s2, Nat.zero_le, ↓reduceIte]; exact hI2p.first
        · intro i hi
          by_cases hlt : i < n
          · simp only [s2, Nat.le_of_lt hlt, ↓reduceIte, show i + 1 ≤ n by omega]
            exact hI2p.next i hlt
          · have heq : i = n := by omega
            rw [heq]
            simp only [s2, Nat.le_refl, ↓reduceIte, show ¬ (n + 1 ≤ n) by omega]
            exact ⟨hGt, hEx, hNo⟩
      have hv' : View .B (afterClint (s1 (n + 1)) mem1 r0 smps1) (afterClint next2 mem2 r0' smps2) :=
        advance hR1 hR2 r0 r0' smps1 smps2 .B
          (running_ge_boot hR1 _ _ e1.1) (running_ge_boot hR2 _ _ e2.1)
          hv hMbN e1 e2 n1.1 hGt n1.2.1 hEx n1.2.2 hNo
      have hLeS2 : s2 (n + 1) ≤ 17964 + 8723 * (n + 1) := by
        change (if n + 1 ≤ n then s2p (n + 1) else next2) ≤ 17964 + 8723 * (n + 1)
        simp only [show ¬ (n + 1 ≤ n) by omega, ↓reduceIte]
        exact Nat.le_trans hLe (by rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.add_le_add_right hLep 8723)
      refine ⟨s2, hI2, hLeS2, ?_⟩
      change View .B (afterClint (s1 (n + 1)) mem1 r0 smps1)
        (afterClint (if n + 1 ≤ n then s2p (n + 1) else next2) mem2 r0' smps2)
      simp only [show ¬ (n + 1 ≤ n) by omega, ↓reduceIte]
      exact hv'
  obtain ⟨s2, hI2, hLe, _⟩ := key N (Nat.le_refl _)
  exact ⟨s2, hI2, hLe⟩

/-- **Combined equal-progress + timer-free confidentiality for Domain B
    (`B_gets_equally_far_and_learns_only_the_mailbox`):**
    whenever run 1 reaches Domain B's `N`-th carried-out instruction, any agreeing `ValidSchedule`
    run 2 without 64-bit `mtime` wrap whose IPC mailbox matches run 1 whenever run 2 reaches
    Domain B's `i`-th carried-out instruction (`i ≤ N`) ALSO reaches Domain B's `N`-th carried-out
    instruction (within `17964 + 8723 * N` steps) AND has bit-for-bit identical `RRDomViewEq .B`. -/
theorem B_gets_equally_far_and_learns_only_the_mailbox {mem1 mem2 : BitVec 64 → BitVec 8}
    (hR1 : RRRomLoaded mem1) (hR2 : RRRomLoaded mem2)
    (hB : ∀ a, Dom.B.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) {smps1 smps2 : Nat → Sample}
    (hS2 : ValidSchedule smps2)
    (s1 : Nat → Nat) (N : Nat)
    (h1 : Instructions .B mem1 r0 smps1 s1 N)
    (hBound : 75 * (17964 + 8723 * N) + 8192 < 2 ^ 64)
    (hMb : ∀ i (s2' : Nat → Nat), i ≤ N →
      Instructions .B mem2 r0' smps2 s2' i →
      ∀ a, inMailbox a = true →
        (afterClint (s1 i) mem1 r0 smps1).irq.base.mem a =
        (afterClint (s2' i) mem2 r0' smps2).irq.base.mem a) :
    ∃ s2, Instructions .B mem2 r0' smps2 s2 N ∧ s2 N ≤ 17964 + 8723 * N ∧
      RRDomViewEq .B (afterClint (s1 N) mem1 r0 smps1) (afterClint (s2 N) mem2 r0' smps2) := by
  obtain ⟨s2, h2, hLe⟩ :=
    B_gets_equally_far hR1 hR2 hB r0 r0' hS2 s1 N h1 hBound (fun i s2' hi => hMb i s2' (Nat.le_of_lt hi))
  exact ⟨s2, h2, hLe, B_learns_only_the_mailbox_no_timer hR1 hR2 hB r0 r0' smps1 smps2 s1 s2 N h1 h2
    (fun i hi => hMb i s2 hi (h2.take hi))⟩

/-! ### Universal multi-switch authenticated-IPC pair witness under EVERY `ValidSchedule` -/

/-- 4-instruction Domain A IPC-send + loop workload (`VA 0x2000..0x200C`):
    sends authenticated message `42` (`SYS_IPC_SEND_MAC`, `"IPC_"`) then loops at `jal x0, 0`. -/
def rrMsgDomA : List (BitVec 32) :=
  [ encAddi 10#5 0#5 42#12,
    encAddi 17#5 0#5 3#12,
    encEcall,
    RR_JAL0_WORD ]

/-- 4-instruction Domain B IPC-verify + loop workload (`VA 0x4000..0x400C`):
    verifies the strict-MAC IPC mailbox with `mask = 0` (`SYS_IPC_VERIFY_MAC`, `a0 = 1`, `"MAC_"`)
    then loops at `jal x0, 0`. -/
def rrMsgDomB : List (BitVec 32) :=
  [ encAddi 10#5 0#5 0#12,
    encAddi 17#5 0#5 4#12,
    encEcall,
    RR_JAL0_WORD ]

private theorem msg_trans_code {d : Dom} {st : Stage3State} (hSatp : st.satp = d.satp)
    (hPmp : stage3PmpActive st) (hPriv : st.privMode = PRIV_U) (hMs : st.mstatus = 0x0000000A00000080#64)
    (hPt : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a)
    {off : BitVec 64} (hoff : off = 0#64 ∨ off = 4#64 ∨ off = 8#64 ∨ off = 12#64) :
    translateStage3 st ((if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + off) 4 .exec =
    .ok ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + off) := by
  have hEq := PhysProofOS.PreemptStrict.preempt_translate_same (t := jalCanonUser d) hSatp hPmp hPriv hMs hPt rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ _ => rfl)
    ((if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + off) 4 .exec
  rw [hEq]
  rcases hoff with rfl | rfl | rfl | rfl <;> cases d <;> decide +kernel

private theorem msg_dom_code_word {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (k : Nat) (d : Dom)
    {off : BitVec 64} (hoff : off = 0#64 ∨ off = 4#64 ∨ off = 8#64 ∨ off = 12#64) :
    readU32 (afterClint k mem r0 smps).irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + off) =
    readU32 mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + off) := by
  refine readU32_congr_nt fun j hj => (roundRobin_integrity mem hRom r0 smps k).1 _ ?_
  rcases hoff with rfl | rfl | rfl | rfl <;> cases d
  all_goals first
    | (left; simp only [↓reduceIte, Dom.code, inDomACode, DOMA_CODE_BASE, Bool.and_eq_true,
        decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    | (right; left; simp only [show (Dom.B = Dom.A) = False by decide, ↓reduceIte, Dom.code, inDomBCode,
        DOMB_CODE_BASE, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem msg_step_no_irq {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true)
    (hClintNone : clintAccess m.irq.base = none) (hIrqNone : irqAccess m.irq.base = none) :
    stepClint i m = { m with irq := { m.irq with base := stepStage3 m.irq.base } } := by
  have hTaken : m.irq.taken (m.lines i) = none := by
    have hMtime : m.mtime i = i.tick := by unfold ClintState.mtime; rw [h.offset, BitVec.add_zero]
    have hLines : m.lines i = i.ext ++ BitVec.ofBool (!BitVec.ult i.tick m.mtimecmp) ++ 0#1 := by
      unfold ClintState.lines; rw [hMtime, h.msip]
    have hPend : m.irq.pending (m.lines i) = 0#64 := by
      unfold IrqState.pending IrqState.mip
      rw [h.soft, BitVec.zero_or, h.mie, hLines, hNoIrq]
      have hKey : ∀ e : BitVec 1, lineBits (e ++ BitVec.ofBool (!true) ++ 0#1) &&& 0x80#64 = 0#64 := by decide
      exact hKey i.ext
    unfold IrqState.taken irqOn; rw [h.priv, h.mstatus, hPend]; decide
  rw [stepClint_of_none hClintNone]; unfold stepIrq
  rw [h.running.1, hTaken]; dsimp only; rw [hIrqNone]; rfl

private theorem addi_x0_step_user {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true)
    {off : BitVec 64} (hoff : off = 0#64 ∨ off = 4#64 ∨ off = 8#64 ∨ off = 12#64)
    {rd : BitVec 5} {imm : BitVec 12} (hRd : rd ≠ 0#5)
    (hDec : decodeStage3 (encAddi rd 0#5 imm) = .base (.addi rd 0#5 imm))
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + off)
    (hWord : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + off) = encAddi rd 0#5 imm) :
    RRUserState d (stepClint i m) ∧
    (stepClint i m).irq.base.pc = m.irq.base.pc + 4#64 ∧
    (stepClint i m).irq.base.regs rd = imm.signExtend 64 ∧
    (∀ r, r ≠ rd → (stepClint i m).irq.base.regs r = m.irq.base.regs r) ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mw, hbw⟩ := PhysProofOS.Isolation.bumpWalk_eq { m.irq.base with mcycle := m.irq.base.mcycle + 1 }
  have hTr : translateStage3 (bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) m.irq.base.pc 4 .exec =
      .ok ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + off) := by
    rw [hbw, hPc]; exact msg_trans_code h.satp h.pmp h.priv h.mstatus h.pt hoff
  have hDr : inDramRange ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + off) 4 = true := by
    rcases hoff with rfl | rfl | rfl | rfl <;> cases d <;> decide
  have hFw : PhysProofISA.Stage3Irq.fetchWord m.irq.base = some (encAddi rd 0#5 imm) := by
    unfold PhysProofISA.Stage3Irq.fetchWord; rw [hTr]; dsimp only; rw [hDr, hWord]; rfl
  have hClintNone : clintAccess m.irq.base = none := by
    unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
  have hIrqNone : irqAccess m.irq.base = none := by
    unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
  have hStep := msg_step_no_irq h i hNoIrq hClintNone hIrqNone
  have hTr' : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw } m.irq.base.pc 4 .exec =
      .ok ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + off) := by
    rw [← hbw]; exact hTr
  have hExec : stepStage3 m.irq.base =
      { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw } rd (imm.signExtend 64) with
        pc := m.irq.base.pc + 4#64 } := by
    rw [stepStage3_eq_execBody m.irq.base _ _ (encAddi rd 0#5 imm) h.running.1 hbw hTr' hDr hWord, hDec]
    unfold s3ExecBody readReg3
    simp only [beq_self_eq_true, ↓reduceIte, BitVec.zero_add]
  have hU : RRUserState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | htr
    · exact hu
    · rw [hStep, hExec] at htr
      have hp : (writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw } rd (imm.signExtend 64)).privMode = PRIV_U :=
        (writeReg3_priv_nt _ _ _).trans h.priv
      exact absurd (hp.symm.trans htr.priv) (by decide)
  rw [hStep, hExec] at hU ⊢
  refine ⟨hU, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  · intro r hr; simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hr]
  · simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte]
  · simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte]

private theorem ecall_step_user {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + 8#64)
    (hWord : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + 8#64) = encEcall) :
    RRTrapState d (stepClint i m) ∧
    (stepClint i m).irq.base.mepc = m.irq.base.pc ∧
    (stepClint i m).irq.base.mcause = CAUSE_ECALL_U ∧
    (stepClint i m).irq.base.regs = m.irq.base.regs ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mw, hbw⟩ := PhysProofOS.Isolation.bumpWalk_eq { m.irq.base with mcycle := m.irq.base.mcycle + 1 }
  have hTr : translateStage3 (bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) m.irq.base.pc 4 .exec =
      .ok ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + 8#64) := by
    rw [hbw, hPc]; exact msg_trans_code h.satp h.pmp h.priv h.mstatus h.pt (.inr (.inr (.inl rfl)))
  have hDr : inDramRange ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + 8#64) 4 = true := by
    cases d <;> decide
  have hFw : PhysProofISA.Stage3Irq.fetchWord m.irq.base = some encEcall := by
    unfold PhysProofISA.Stage3Irq.fetchWord; rw [hTr]; dsimp only; rw [hDr, hWord]; rfl
  have hDec : decodeStage3 encEcall = .base .ecall := by decide
  have hClintNone : clintAccess m.irq.base = none := by
    unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
  have hIrqNone : irqAccess m.irq.base = none := by
    unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
  have hStep := msg_step_no_irq h i hNoIrq hClintNone hIrqNone
  have hTr' : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw } m.irq.base.pc 4 .exec =
      .ok ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + 8#64) := by
    rw [← hbw]; exact hTr
  have hExec : stepStage3 m.irq.base =
      trap3 { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw } CAUSE_ECALL_U 0#64 := by
    rw [stepStage3_eq_execBody m.irq.base _ _ encEcall h.running.1 hbw hTr' hDr hWord, hDec]
    unfold s3ExecBody
    simp [h.priv]
  have hMtvecNz : (m.irq.base.mtvec != 0#64) = true := by rw [h.mtvec]; decide
  have hTrap : RRTrapState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | htr
    · have hp : (stepClint i m).irq.base.privMode = PRIV_M := by
        rw [hStep, hExec]; unfold trap3; simp only [hMtvecNz, ↓reduceIte]
      exact absurd (hp.symm.trans hu.priv) (by decide)
    · exact htr
  refine ⟨hTrap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rw [hStep, hExec]; try (unfold trap3; simp only [hMtvecNz, ↓reduceIte]))

private theorem jal0_at12_step_user {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + 12#64)
    (hWord : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + 12#64) = RR_JAL0_WORD) :
    RRUserState d (stepClint i m) ∧
    (stepClint i m).irq.base.pc = m.irq.base.pc ∧
    (stepClint i m).irq.base.regs = m.irq.base.regs ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx := by
  obtain ⟨mw, hbw⟩ := PhysProofOS.Isolation.bumpWalk_eq { m.irq.base with mcycle := m.irq.base.mcycle + 1 }
  have hTr : translateStage3 (bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) m.irq.base.pc 4 .exec =
      .ok ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + 12#64) := by
    rw [hbw, hPc]; exact msg_trans_code h.satp h.pmp h.priv h.mstatus h.pt (.inr (.inr (.inr rfl)))
  have hDr : inDramRange ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + 12#64) 4 = true := by
    cases d <;> decide
  have hFw : PhysProofISA.Stage3Irq.fetchWord m.irq.base = some RR_JAL0_WORD := by
    unfold PhysProofISA.Stage3Irq.fetchWord; rw [hTr]; dsimp only; rw [hDr, hWord]; rfl
  have hDec : decodeStage3 RR_JAL0_WORD = .base (.jal 0#5 0#21) := by decide
  have hClintNone : clintAccess m.irq.base = none := by
    unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
  have hIrqNone : irqAccess m.irq.base = none := by
    unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
  have hStep := msg_step_no_irq h i hNoIrq hClintNone hIrqNone
  have hTr' : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw } m.irq.base.pc 4 .exec =
      .ok ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + 12#64) := by
    rw [← hbw]; exact hTr
  have hExec : stepStage3 m.irq.base =
      { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw, pc := m.irq.base.pc } := by
    rw [stepStage3_eq_execBody m.irq.base _ _ RR_JAL0_WORD h.running.1 hbw hTr' hDr hWord, hDec]
    unfold s3ExecBody
    have hAdd : m.irq.base.pc + BitVec.signExtend 64 (0#21 : BitVec 21) = m.irq.base.pc := by
      rw [show BitVec.signExtend 64 (0#21 : BitVec 21) = 0#64 by decide, BitVec.add_zero]
    have hMis : jumpMisaligned m.irq.base.pc = false := by
      rw [hPc]; cases d <;> decide
    simp only [hAdd, hMis, Bool.false_eq_true, ↓reduceIte, writeReg3, beq_self_eq_true]
  have hU : RRUserState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | htr
    · exact hu
    · rw [hStep, hExec] at htr; exact absurd (h.priv.symm.trans htr.priv) (by decide)
  rw [hStep, hExec] at hU ⊢
  exact ⟨hU, rfl, rfl, rfl, rfl⟩

/-- **Universal multi-switch authenticated-IPC trace under EVERY `ValidSchedule`
    (`rr_msg_multi_switch_execs`):**
    for ANY reset memory `mem` holding `bootStage3RoundRobinRom`, `rrMsgDomA` at `DOMA_CODE_BASE`,
    and `rrMsgDomB` at `DOMB_CODE_BASE` (all remaining DRAM and all 32 initial GPRs completely
    arbitrary), under EVERY `ValidSchedule smps` (in particular EVERY `ClintSchedule` on
    `Core64Clint.coreClint`):
    1. Domain A sends authenticated message `42` (`"IPC_"`, mailbox `= (42, tagOf 42)`), then loops;
    2. Domain B enters on switch 1 (`jB1`), verifies the strict-MAC message (`a0 = 1`, `"MAC_"`),
       then loops;
    3. Domain A resumes on switch 2 (`sA NA > jB1 > sA 0`), proving `Instructions .A` across
       `A → B → A` with `NA ≥ 1` and `sA NA ≤ 27000`;
    4. Domain B resumes on switch 3 (`sB NB > jA2 > jB1 ≥ sB 0`), proving `Instructions .B` across
       `B → A → B` with `NB ≥ 1`, `sB NB ≤ 36000`, and `regs a0 = 1#64` preserved across the switch;
    5. From `sA NA` onwards (at every user/post-verify step), `uartTx = textIpc ++ textMac`
       (`"IPC_MAC_"`), `msg = 42#64`, `tag = tagOf 42#64`, and whenever `RRRunning .B` holds,
       `regs a0 = 1#64`; and at EVERY Domain B user step in the entire run (`RR_BOOT_STEPS ≤ k`),
       the mailbox holds `(42#64, tagOf 42#64)`. -/
theorem rr_msg_multi_switch_execs {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (hA0 : readU32 mem (DOMA_CODE_BASE + 0#64) = encAddi 10#5 0#5 42#12)
    (hA1 : readU32 mem (DOMA_CODE_BASE + 4#64) = encAddi 17#5 0#5 3#12)
    (hA2 : readU32 mem (DOMA_CODE_BASE + 8#64) = encEcall)
    (hA3 : readU32 mem (DOMA_CODE_BASE + 12#64) = RR_JAL0_WORD)
    (hB0 : readU32 mem (DOMB_CODE_BASE + 0#64) = encAddi 10#5 0#5 0#12)
    (hB1 : readU32 mem (DOMB_CODE_BASE + 4#64) = encAddi 17#5 0#5 4#12)
    (hB2 : readU32 mem (DOMB_CODE_BASE + 8#64) = encEcall)
    (hB3 : readU32 mem (DOMB_CODE_BASE + 12#64) = RR_JAL0_WORD)
    (r0 : BitVec 5 → BitVec 64) {smps : Nat → Sample} (hS : ValidSchedule smps) :
    ∃ NA sA NB sB jB1 jA2,
      1 ≤ NA ∧ Instructions .A mem r0 smps sA NA ∧
      sA 0 = RR_BOOT_STEPS ∧ sA 0 < jB1 ∧ jB1 < sA NA ∧ sA NA = jA2 ∧ sA NA ≤ 27000 ∧
      RRRunning .B (afterClint jB1 mem r0 smps) ∧
      1 ≤ NB ∧ Instructions .B mem r0 smps sB NB ∧
      sB 0 ≤ jB1 ∧ jB1 < jA2 ∧ jA2 < sB NB ∧ sB NB ≤ 36000 ∧
      RRRunning .A (afterClint jA2 mem r0 smps) ∧
      (∀ k d, sA NA ≤ k → RRRunning d (afterClint k mem r0 smps) →
        (afterClint k mem r0 smps).irq.base.uartTx = textIpc ++ textMac ∧
        readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
        readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
        (d = .B → (afterClint k mem r0 smps).irq.base.regs 10#5 = 1#64)) ∧
      (∀ k, RR_BOOT_STEPS ≤ k → RRRunning .B (afterClint k mem r0 smps) →
        readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
        readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 42#64) := by
  -- Phase 0: boot -> Domain A runs 3 instructions (addi a0=42, addi a7=3, ecall) -> SYS_IPC_SEND_MAC
  obtain ⟨k0, hk0Eq⟩ : ∃ k0, k0 = RR_BOOT_STEPS := ⟨_, rfl⟩
  obtain ⟨arm0, harm0Eq⟩ : ∃ arm0, arm0 = RR_BOOT_ARM_STEP := ⟨_, rfl⟩
  have hk0Val : k0 = 9546 := hk0Eq
  have harm0Val : arm0 = 9507 := harm0Eq
  have hb := rr_boot_userA mem hRom r0 smps
  rw [← hk0Eq, ← harm0Eq] at hb
  have hV := rrBootInitMem_vault_sched_ctx mem
  have hExecA0 : Exec .A mem r0 smps k0 := by rw [hk0Eq]; exact rr_exec_A_at_boot hRom r0 hS
  have hW_A0 : readU32 (afterClint k0 mem r0 smps).irq.base.mem (DOMA_CODE_BASE + 0#64) = encAddi 10#5 0#5 42#12 :=
    (msg_dom_code_word hRom r0 smps k0 .A (.inl rfl)).trans hA0
  have hS0 := addi_x0_step_user hb.1 (smps k0) hExecA0.2 (.inl rfl) (by decide) (by decide)
    (by rw [hb.2.1]; decide) hW_A0
  have hEq1 : afterClint (k0 + 1) mem r0 smps = stepClint (smps k0) (afterClint k0 mem r0 smps) := by
    rw [afterClint_add]; rfl
  rw [← hEq1] at hS0
  have hFresh1 : BitVec.ult (smps (k0 + 1)).tick (afterClint (k0 + 1) mem r0 smps).mtimecmp = true := by
    rw [hS0.2.2.2.2.2.2, hb.2.2.2.2.2.2.2.2.1]
    exact rr_validSchedule_fresh hS (by omega) (by omega) (by omega)
  have hW_A1 : readU32 (afterClint (k0 + 1) mem r0 smps).irq.base.mem (DOMA_CODE_BASE + 4#64) = encAddi 17#5 0#5 3#12 :=
    (msg_dom_code_word hRom r0 smps (k0 + 1) .A (.inr (.inl rfl))).trans hA1
  have hS1 := addi_x0_step_user hS0.1 (smps (k0 + 1)) hFresh1 (.inr (.inl rfl)) (by decide) (by decide)
    (by rw [hS0.2.1, hb.2.1]; decide) hW_A1
  have hEq2 : afterClint (k0 + 2) mem r0 smps = stepClint (smps (k0 + 1)) (afterClint (k0 + 1) mem r0 smps) := by
    rw [show k0 + 2 = (k0 + 1) + 1 by omega, afterClint_add]; rfl
  rw [← hEq2] at hS1
  have hFresh2 : BitVec.ult (smps (k0 + 2)).tick (afterClint (k0 + 2) mem r0 smps).mtimecmp = true := by
    rw [hS1.2.2.2.2.2.2, hS0.2.2.2.2.2.2, hb.2.2.2.2.2.2.2.2.1]
    exact rr_validSchedule_fresh hS (by omega) (by omega) (by omega)
  have hW_A2 : readU32 (afterClint (k0 + 2) mem r0 smps).irq.base.mem (DOMA_CODE_BASE + 8#64) = encEcall :=
    (msg_dom_code_word hRom r0 smps (k0 + 2) .A (.inr (.inr (.inl rfl)))).trans hA2
  have hS2 := ecall_step_user hS1.1 (smps (k0 + 2)) hFresh2
    (by rw [hS1.2.1, hS0.2.1, hb.2.1]; decide) hW_A2
  have hEq3 : afterClint (k0 + 3) mem r0 smps = stepClint (smps (k0 + 2)) (afterClint (k0 + 2) mem r0 smps) := by
    rw [show k0 + 3 = (k0 + 2) + 1 by omega, afterClint_add]; rfl
  rw [← hEq3] at hS2
  have hMem3 : (afterClint (k0 + 3) mem r0 smps).irq.base.mem = rrBootInitMem mem := by
    rw [hS2.2.2.2.2.1, hS1.2.2.2.2.1, hS0.2.2.2.2.1, hb.2.2.2.1]
  have hA0_3 : (afterClint (k0 + 3) mem r0 smps).irq.base.regs 10#5 = 42#64 := by
    rw [hS2.2.2.2.1, hS1.2.2.2.1 10#5 (by decide), hS0.2.2.1]; decide
  have hA7_3 : (afterClint (k0 + 3) mem r0 smps).irq.base.regs 17#5 = SYS_IPC_SEND_MAC := by
    rw [hS2.2.2.2.1, hS1.2.2.1]; decide
  have hUart3 : (afterClint (k0 + 3) mem r0 smps).irq.base.uartTx = [] := by
    rw [hS2.2.2.2.2.2.1, hS1.2.2.2.2.2.1, hS0.2.2.2.2.2.1, hb.2.2.2.2.1]
  have hCmp3 : (afterClint (k0 + 3) mem r0 smps).mtimecmp = (smps arm0).tick + RR_QUANTUM := by
    rw [hS2.2.2.2.2.2.2, hS1.2.2.2.2.2.2, hS0.2.2.2.2.2.2, hb.2.2.2.2.2.2.2.2.1]
  obtain ⟨nS, kindS, hoS, hPostS, _, _, _, hSendS, _, _⟩ :=
    rr_trap_handles hS2.1 (fun i => smps (k0 + 3 + i))
  have hSendCond : readU64 (afterClint (k0 + 3) mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧
      BitVec.ult ((afterClint (k0 + 3) mem r0 smps).irq.base.regs 10#5) P61_BV = true := by
    rw [hMem3, hA0_3]; exact ⟨hV.2.2.2.2.1, by decide⟩
  have hSp := hSendS rfl hS2.2.2.1 hA7_3
  simp only [hSendCond, and_self, ↓reduceIte] at hSp
  obtain ⟨hKS, _, hMsgS, hTagS⟩ := hSp
  subst hKS
  let kA_loop := k0 + 3 + nS
  rw [← afterClint_add] at hPostS hMsgS hTagS
  rw [hA0_3] at hMsgS hTagS
  have hPS := hoS.post; dsimp only at hPS
  rw [← afterClint_add] at hPS
  have hPcALoop : (afterClint kA_loop mem r0 smps).irq.base.pc = DOMA_VA_CODE + 12#64 := by
    rw [(hPS.2.2.2.2.2.2.2.2 rfl).1, hS2.2.1, hS1.2.1, hS0.2.1, hb.2.1]; decide
  have hUartALoop : (afterClint kA_loop mem r0 smps).irq.base.uartTx = textIpc := by
    rw [hPS.2.2.2.2.1, hUart3]; rfl
  have hCmpALoop : (afterClint kA_loop mem r0 smps).mtimecmp = (smps arm0).tick + RR_QUANTUM := by
    rw [hPS.2.2.2.2.2.2.1]; exact hCmp3
  have hPresALoop : ∀ a, inMailbox a = false → inCtx .A a = false →
      (afterClint kA_loop mem r0 smps).irq.base.mem a = rrBootInitMem mem a := fun a h1 h2 =>
    ((hPS.2.2.2.2.2.2.2.2 rfl).2.2.1 a h1 h2).trans (by rw [hMem3])
  have hExA_ALoop : readU64 (afterClint kA_loop mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 := by
    rw [readU64_congr_nt fun i hi => hPresALoop _
      (by unfold inMailbox RR_EXITED_A_ADDR; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [← Bool.not_eq_true, inCtx_iff]; unfold RR_EXITED_A_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    exact hV.2.2.2.2.2.2.1
  have hExB_ALoop : readU64 (afterClint kA_loop mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 := by
    rw [readU64_congr_nt fun i hi => hPresALoop _
      (by unfold inMailbox RR_EXITED_B_ADDR; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [← Bool.not_eq_true, inCtx_iff]; unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    exact hV.2.2.2.2.2.2.2.1
  have hCtxB_ALoop : ctxPc (afterClint kA_loop mem r0 smps).irq.base.mem .B = DOMB_VA_CODE := by
    unfold ctxPc
    rw [readU64_congr_nt fun i hi => hPresALoop _
      (by unfold inMailbox ctxBase RR_CTX_B_BASE; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [← Bool.not_eq_true, inCtx_iff]; unfold ctxBase RR_CTX_B_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    exact hV.2.2.2.2.2.2.2.2.2.2.1
  -- Phase 1: from kA_loop, Domain A loops at 0x200C until first switch into Domain B at fB1
  obtain ⟨jB1_raw, hjB1Gt, hjB1Le, hUB1_raw, _⟩ :=
    roundRobin_other_always_runs r0 hS .A hPostS hCmpALoop hExB_ALoop (by have := hoS.bound; omega)
  obtain ⟨fB1, hfB1Gt, hfB1Le, hRunFB1, hMidB1⟩ :=
    next_index (P := fun t => RRRunning .B (afterClint t mem r0 smps))
      (k := kA_loop) (jB1_raw - kA_loop - 1) jB1_raw (by omega) ⟨hUB1_raw.priv, hUB1_raw.satp⟩
  have hPhase1 : ∀ m, kA_loop + m ≤ fB1 →
      (kA_loop + m < fB1 ∧
        ((RRUserState .A (afterClint (kA_loop + m) mem r0 smps) ∧
          (afterClint (kA_loop + m) mem r0 smps).irq.base.pc = DOMA_VA_CODE + 12#64 ∧
          (afterClint (kA_loop + m) mem r0 smps).irq.base.uartTx = textIpc ∧
          readU64 (afterClint (kA_loop + m) mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
          readU64 (afterClint (kA_loop + m) mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
          readU64 (afterClint (kA_loop + m) mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
          readU64 (afterClint (kA_loop + m) mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
          ctxPc (afterClint (kA_loop + m) mem r0 smps).irq.base.mem .B = DOMB_VA_CODE) ∨
         (∃ j n, RRTrapState .A (afterClint j mem r0 smps) ∧
          RROutcome .A (afterClint j mem r0 smps) n (fun i => smps (j + i)) (.switchOther false) ∧
          RRUserState .B (afterClint (j + n) mem r0 smps) ∧
          (afterClint j mem r0 smps).irq.base.mepc = DOMA_VA_CODE + 12#64 ∧
          (afterClint j mem r0 smps).irq.base.uartTx = textIpc ∧
          readU64 (afterClint j mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
          readU64 (afterClint j mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
          readU64 (afterClint j mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
          readU64 (afterClint j mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
          ctxPc (afterClint j mem r0 smps).irq.base.mem .B = DOMB_VA_CODE ∧
          j ≤ kA_loop + m ∧ kA_loop + m < j + n))) ∨
      (kA_loop + m = fB1 ∧
        RRUserState .B (afterClint fB1 mem r0 smps) ∧
        (afterClint fB1 mem r0 smps).irq.base.pc = DOMB_VA_CODE ∧
        (afterClint fB1 mem r0 smps).irq.base.uartTx = textIpc ∧
        readU64 (afterClint fB1 mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
        readU64 (afterClint fB1 mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
        readU64 (afterClint fB1 mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
        readU64 (afterClint fB1 mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
        ctxPc (afterClint fB1 mem r0 smps).irq.base.mem .A = DOMA_VA_CODE + 12#64) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact .inl ⟨by omega, .inl ⟨hPostS, hPcALoop, hUartALoop, hMsgS, hTagS, hExA_ALoop, hExB_ALoop, hCtxB_ALoop⟩⟩
    | succ m ih =>
      intro hle
      rcases ih (by omega) with ⟨hlt, hIn⟩ | ⟨heq, _⟩
      · let k := kA_loop + m
        have hNextEq : afterClint (kA_loop + (m + 1)) mem r0 smps =
            stepClint (smps k) (afterClint k mem r0 smps) := by
          rw [show kA_loop + (m + 1) = k + 1 by omega, afterClint_add]; rfl
        rcases hIn with ⟨hU, hPc, hUart, hMsg, hTag, hExA, hExB, hCtxB⟩ |
                        ⟨j, n, hTr, ho, hUb, hMepc, hUartj, hMsgj, hTagj, hExAj, hExBj, hCtxBj, hj1, hj2⟩
        · cases hT : BitVec.ult (smps k).tick (afterClint k mem r0 smps).mtimecmp with
          | true =>
            have hW := (msg_dom_code_word hRom r0 smps k .A (.inr (.inr (.inr rfl)))).trans hA3
            obtain ⟨hU', hPc', _, hMem', hUart'⟩ := jal0_at12_step_user hU (smps k) hT hPc hW
            rw [← hNextEq] at hU' hPc' hMem' hUart'
            have hlt' : kA_loop + (m + 1) < fB1 := by
              rcases Nat.lt_or_eq_of_le hle with h | h
              · exact h
              · rw [h] at hU'; exact absurd (hU'.satp.symm.trans hRunFB1.2) (by decide)
            exact .inl ⟨hlt', .inl ⟨hU', hPc'.trans hPc, hUart'.trans hUart,
              by rw [hMem']; exact hMsg, by rw [hMem']; exact hTag,
              by rw [hMem']; exact hExA, by rw [hMem']; exact hExB, by rw [hMem']; exact hCtxB⟩⟩
          | false =>
            obtain ⟨hTr', hCause', hMepc', _, hMem'⟩ := (rr_stepUser hU (smps k)).2.2.2.2 hT
            have hUart' := (rr_stepUser hU (smps k)).2.2.1
            rw [← hNextEq] at hTr' hCause' hMepc' hMem' hUart'
            obtain ⟨n, kind, ho, hPost, hMti, _⟩ := rr_trap_handles hTr' (fun i => smps (kA_loop + (m + 1) + i))
            have hExO : readU64 (afterClint (kA_loop + (m + 1)) mem r0 smps).irq.base.mem (exitedAddr Dom.A.other) = 0#64 := by
              rw [hMem']; exact hExB
            have hK := hMti hCause'; simp only [hExO, ↓reduceIte] at hK; subst hK
            rw [← afterClint_add] at hPost
            have hlt' : kA_loop + (m + 1) < fB1 := by
              rcases Nat.lt_or_eq_of_le hle with h | h
              · exact h
              · rw [h] at hTr'; exact absurd (hTr'.priv.symm.trans hRunFB1.1) (by decide)
            exact .inl ⟨hlt', .inr ⟨kA_loop + (m + 1), n, hTr', ho, hPost.1, hMepc'.trans hPc,
              hUart'.trans hUart, by rw [hMem']; exact hMsg, by rw [hMem']; exact hTag,
              by rw [hMem']; exact hExA, by rw [hMem']; exact hExB, by rw [hMem']; exact hCtxB,
              Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩⟩
        · by_cases hltJn : kA_loop + (m + 1) < j + n
          · have hlt' : kA_loop + (m + 1) < fB1 := by
              rcases Nat.lt_or_eq_of_le hle with h | h
              · exact h
              · have hm := (ho.mode (fB1 - j) (by omega)).1
                rw [← afterClint_add, show j + (fB1 - j) = fB1 by omega] at hm
                exact absurd (hm.symm.trans hRunFB1.1) (by decide)
            exact .inl ⟨hlt', .inr ⟨j, n, hTr, ho, hUb, hMepc, hUartj, hMsgj, hTagj, hExAj, hExBj, hCtxBj, by omega, hltJn⟩⟩
          · have heqJn : kA_loop + (m + 1) = j + n := by omega
            have heqF : j + n = fB1 := by
              rcases Nat.lt_or_eq_of_le (show j + n ≤ fB1 by omega) with h | h
              · exact absurd ⟨hUb.priv, hUb.satp⟩ (hMidB1 (j + n) (by omega) h)
              · exact h
            have hP := ho.post; dsimp only at hP
            have hMemEnd : (afterClint fB1 mem r0 smps).irq.base.mem =
                writeU64 (writeU64 (writeCtx (afterClint j mem r0 smps).irq.base.mem .A
                  (afterClint j mem r0 smps).irq.base.mepc (afterClint j mem r0 smps).irq.base.regs)
                  RR_CUR_DOM_ADDR (domCode .B)) RR_SWITCH_COUNT_ADDR
                  (readU64 (afterClint j mem r0 smps).irq.base.mem RR_SWITCH_COUNT_ADDR + 1#64) := by
              rw [← heqF, afterClint_add j n]; exact hP.2.2.2.2.1
            have hPres : ∀ (slot : BitVec 64),
                (0x80001040 ≤ slot.toNat ∧ slot.toNat ≤ 0x8000104F) ∨
                (0x80001088 ≤ slot.toNat ∧ slot.toNat ≤ 0x80001097) →
                (afterClint fB1 mem r0 smps).irq.base.mem slot = (afterClint j mem r0 smps).irq.base.mem slot := by
              intro slot hS
              rw [hMemEnd, writeU64_disj_nt (.inl (by unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
              rcases hS with hS | hS
              · rw [writeU64_disj_nt (.inl (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
                exact writeCtx_outside _ _ _ _ (by rw [← Bool.not_eq_true, inCtx_iff]; omega)
              · rw [writeU64_disj_nt (.inr (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
                exact writeCtx_outside _ _ _ _ (by rw [← Bool.not_eq_true, inCtx_iff]; omega)
            have hCtxAEnd : ctxPc (afterClint fB1 mem r0 smps).irq.base.mem .A = DOMA_VA_CODE + 12#64 := by
              rw [← heqF, afterClint_add j n]
              have hRd : ctxPc (afterClint fB1 mem r0 smps).irq.base.mem .A =
                  ctxPc (writeCtx (afterClint j mem r0 smps).irq.base.mem .A
                    (afterClint j mem r0 smps).irq.base.mepc (afterClint j mem r0 smps).irq.base.regs) .A :=
                readU64_congr_nt fun i hi => by
                  rw [hMemEnd, writeU64_disj_nt (.inr (by unfold RR_SWITCH_COUNT_ADDR ctxBase RR_CTX_A_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide),
                      writeU64_disj_nt (.inr (by unfold RR_CUR_DOM_ADDR ctxBase RR_CTX_A_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide)]
              rw [← afterClint_add j n, heqF, hRd, ctxPc_writeCtx, hMepc]
            refine .inr ⟨by omega, by rwa [← heqF], ?_, ?_, ?_, ?_, ?_, ?_, hCtxAEnd⟩
            · rw [← heqF, afterClint_add j n, hP.2.2.2.2.2.1]; dsimp only [Dom.other]; rw [hCtxBj]; decide
            · rw [← heqF, afterClint_add j n, hP.2.2.2.2.2.2.2.2.2.1]; exact hUartj
            · rw [readU64_congr_nt fun i hi => hPres _ (.inl (by unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hMsgj
            · rw [readU64_congr_nt fun i hi => hPres _ (.inl (by unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hTagj
            · rw [readU64_congr_nt fun i hi => hPres _ (.inr (by unfold RR_EXITED_A_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hExAj
            · rw [readU64_congr_nt fun i hi => hPres _ (.inr (by unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hExBj
      · omega
  have hAtFB1 : RRUserState .B (afterClint fB1 mem r0 smps) ∧
      (afterClint fB1 mem r0 smps).irq.base.pc = DOMB_VA_CODE ∧
      (afterClint fB1 mem r0 smps).irq.base.uartTx = textIpc ∧
      readU64 (afterClint fB1 mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
      readU64 (afterClint fB1 mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
      readU64 (afterClint fB1 mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
      readU64 (afterClint fB1 mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
      ctxPc (afterClint fB1 mem r0 smps).irq.base.mem .A = DOMA_VA_CODE + 12#64 := by
    have h := hPhase1 (fB1 - kA_loop) (by omega)
    rw [show kA_loop + (fB1 - kA_loop) = fB1 by omega] at h
    rcases h with ⟨hlt, _⟩ | ⟨_, rest⟩
    · omega
    · exact rest
  have hNoBBeforeFB1 : ∀ t, k0 ≤ t → t < fB1 → ¬ RRRunning .B (afterClint t mem r0 smps) := by
    intro t ht1 ht2 hRun
    by_cases hLtKL : t < kA_loop
    · by_cases ht0 : t = k0
      · subst ht0; exact absurd (hb.1.satp.symm.trans hRun.2) (by decide)
      · by_cases ht1' : t = k0 + 1
        · subst ht1'; exact absurd (hS0.1.satp.symm.trans hRun.2) (by decide)
        · by_cases ht2' : t = k0 + 2
          · subst ht2'; exact absurd (hS1.1.satp.symm.trans hRun.2) (by decide)
          · have hm := (hoS.mode (t - (k0 + 3)) (by omega)).1
            rw [← afterClint_add, show k0 + 3 + (t - (k0 + 3)) = t by omega] at hm
            exact absurd (hm.symm.trans hRun.1) (by decide)
    · by_cases hEqKL : t = kA_loop
      · subst hEqKL; exact absurd (hPostS.satp.symm.trans hRun.2) (by decide)
      · exact hMidB1 t (by omega) ht2 hRun
  have hFB1Le17964 : fB1 ≤ 17964 := by have := hoS.bound; omega
  obtain ⟨armB1, hArmB1Le, hArmB1Diff, hCmpFB1⟩ :=
    rr_fresh_arm_on_switch_in hRom r0 smps .B (by omega) hfB1Gt
      ⟨hPostS.priv, hPostS.satp⟩ hRunFB1 hMidB1
  -- Phase 2: at fB1, Domain B runs 3 instructions (addi a0=0, addi a7=4, ecall) -> SYS_IPC_VERIFY_MAC (a0 = 1, "MAC_")
  have hFreshB0 : BitVec.ult (smps fB1).tick (afterClint fB1 mem r0 smps).mtimecmp = true := by
    rw [hCmpFB1]; exact rr_validSchedule_fresh hS hArmB1Le (by omega) (by omega)
  have hW_B0 := (msg_dom_code_word hRom r0 smps fB1 .B (.inl rfl)).trans hB0
  have hSB0 := addi_x0_step_user hAtFB1.1 (smps fB1) hFreshB0 (.inl rfl) (by decide) (by decide)
    (by rw [hAtFB1.2.1]; decide) hW_B0
  have hEqB1 : afterClint (fB1 + 1) mem r0 smps = stepClint (smps fB1) (afterClint fB1 mem r0 smps) := by
    rw [afterClint_add]; rfl
  rw [← hEqB1] at hSB0
  have hFreshB1 : BitVec.ult (smps (fB1 + 1)).tick (afterClint (fB1 + 1) mem r0 smps).mtimecmp = true := by
    rw [hSB0.2.2.2.2.2.2, hCmpFB1]; exact rr_validSchedule_fresh hS (by omega) (by omega) (by omega)
  have hW_B1 := (msg_dom_code_word hRom r0 smps (fB1 + 1) .B (.inr (.inl rfl))).trans hB1
  have hSB1 := addi_x0_step_user hSB0.1 (smps (fB1 + 1)) hFreshB1 (.inr (.inl rfl)) (by decide) (by decide)
    (by rw [hSB0.2.1, hAtFB1.2.1]; decide) hW_B1
  have hEqB2 : afterClint (fB1 + 2) mem r0 smps = stepClint (smps (fB1 + 1)) (afterClint (fB1 + 1) mem r0 smps) := by
    rw [show fB1 + 2 = (fB1 + 1) + 1 by omega, afterClint_add]; rfl
  rw [← hEqB2] at hSB1
  have hFreshB2 : BitVec.ult (smps (fB1 + 2)).tick (afterClint (fB1 + 2) mem r0 smps).mtimecmp = true := by
    rw [hSB1.2.2.2.2.2.2, hSB0.2.2.2.2.2.2, hCmpFB1]; exact rr_validSchedule_fresh hS (by omega) (by omega) (by omega)
  have hW_B2 := (msg_dom_code_word hRom r0 smps (fB1 + 2) .B (.inr (.inr (.inl rfl)))).trans hB2
  have hSB2 := ecall_step_user hSB1.1 (smps (fB1 + 2)) hFreshB2
    (by rw [hSB1.2.1, hSB0.2.1, hAtFB1.2.1]; decide) hW_B2
  have hEqB3 : afterClint (fB1 + 3) mem r0 smps = stepClint (smps (fB1 + 2)) (afterClint (fB1 + 2) mem r0 smps) := by
    rw [show fB1 + 3 = (fB1 + 2) + 1 by omega, afterClint_add]; rfl
  rw [← hEqB3] at hSB2
  have hMemB3 : (afterClint (fB1 + 3) mem r0 smps).irq.base.mem = (afterClint fB1 mem r0 smps).irq.base.mem := by
    rw [hSB2.2.2.2.2.1, hSB1.2.2.2.2.1, hSB0.2.2.2.2.1]
  have hA0_B3 : (afterClint (fB1 + 3) mem r0 smps).irq.base.regs 10#5 = 0#64 := by
    rw [hSB2.2.2.2.1, hSB1.2.2.2.1 10#5 (by decide), hSB0.2.2.1]; decide
  have hA7_B3 : (afterClint (fB1 + 3) mem r0 smps).irq.base.regs 17#5 = SYS_IPC_VERIFY_MAC := by
    rw [hSB2.2.2.2.1, hSB1.2.2.1]; decide
  have hUartB3 : (afterClint (fB1 + 3) mem r0 smps).irq.base.uartTx = textIpc := by
    rw [hSB2.2.2.2.2.2.1, hSB1.2.2.2.2.2.1, hSB0.2.2.2.2.2.1, hAtFB1.2.2.1]
  have hCmpB3 : (afterClint (fB1 + 3) mem r0 smps).mtimecmp = (smps armB1).tick + RR_QUANTUM := by
    rw [hSB2.2.2.2.2.2.2, hSB1.2.2.2.2.2.2, hSB0.2.2.2.2.2.2, hCmpFB1]
  obtain ⟨nV, kindV, hoV, hPostV, _, _, _, _, hVerV, _⟩ :=
    rr_trap_handles hSB2.1 (fun i => smps (fB1 + 3 + i))
  have hVp := hVerV rfl hSB2.2.2.1 hA7_B3
  dsimp only at hVp
  rw [hMemB3, hAtFB1.2.2.2.1, hAtFB1.2.2.2.2.1, hA0_B3] at hVp
  have hCand : (42#64 ^^^ 0#64) = 42#64 := by decide
  simp only [↓reduceIte, hCand, beq_self_eq_true] at hVp
  obtain ⟨hKV, hA0_V⟩ := hVp
  subst hKV
  let kB_loop := fB1 + 3 + nV
  rw [← afterClint_add] at hPostV hA0_V
  have hPV := hoV.post; dsimp only at hPV
  rw [← afterClint_add] at hPV
  have hPcBLoop : (afterClint kB_loop mem r0 smps).irq.base.pc = DOMB_VA_CODE + 12#64 := by
    rw [(hPV.2.2.2.2.2.2.2.2 rfl).1, hSB2.2.1, hSB1.2.1, hSB0.2.1, hAtFB1.2.1]; decide
  have hUartBLoop : (afterClint kB_loop mem r0 smps).irq.base.uartTx = textIpc ++ textMac := by
    rw [hPV.2.2.2.2.1, hUartB3]
  have hCmpBLoop : (afterClint kB_loop mem r0 smps).mtimecmp = (smps armB1).tick + RR_QUANTUM := by
    rw [hPV.2.2.2.2.2.2.1]; exact hCmpB3
  have hPresBLoopMb : ∀ a, inMailbox a = true →
      (afterClint kB_loop mem r0 smps).irq.base.mem a = (afterClint fB1 mem r0 smps).irq.base.mem a :=
    fun a ha => ((hPV.2.2.2.2.2.2.2.2 rfl).2.2.2 rfl a ha).trans (by rw [hMemB3])
  have hPresBLoopOut : ∀ a, inMailbox a = false → inCtx .B a = false →
      (afterClint kB_loop mem r0 smps).irq.base.mem a = (afterClint fB1 mem r0 smps).irq.base.mem a :=
    fun a h1 h2 => ((hPV.2.2.2.2.2.2.2.2 rfl).2.2.1 a h1 h2).trans (by rw [hMemB3])
  have hMsgBLoop : readU64 (afterClint kB_loop mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 := by
    rw [readU64_congr_nt fun i hi => hPresBLoopMb _ (by unfold inMailbox STAGE3_IPC_MSG_ADDR; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    exact hAtFB1.2.2.2.1
  have hTagBLoop : readU64 (afterClint kB_loop mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 42#64 := by
    rw [readU64_congr_nt fun i hi => hPresBLoopMb _ (by unfold inMailbox STAGE3_IPC_TAG_ADDR; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    exact hAtFB1.2.2.2.2.1
  have hExA_BLoop : readU64 (afterClint kB_loop mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 := by
    rw [readU64_congr_nt fun i hi => hPresBLoopOut _
      (by unfold inMailbox RR_EXITED_A_ADDR; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [← Bool.not_eq_true, inCtx_iff]; unfold RR_EXITED_A_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    exact hAtFB1.2.2.2.2.2.1
  have hExB_BLoop : readU64 (afterClint kB_loop mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 := by
    rw [readU64_congr_nt fun i hi => hPresBLoopOut _
      (by unfold inMailbox RR_EXITED_B_ADDR; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [← Bool.not_eq_true, inCtx_iff]; unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    exact hAtFB1.2.2.2.2.2.2.1
  have hCtxA_BLoop : ctxPc (afterClint kB_loop mem r0 smps).irq.base.mem .A = DOMA_VA_CODE + 12#64 := by
    unfold ctxPc
    rw [readU64_congr_nt fun i hi => hPresBLoopOut _
      (by unfold inMailbox ctxBase RR_CTX_A_BASE; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [← Bool.not_eq_true, inCtx_iff]; unfold ctxBase RR_CTX_A_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    exact hAtFB1.2.2.2.2.2.2.2
  -- Phase 3: post-verify invariant from kB_loop onwards (both domains loop at +12, UART="IPC_MAC_", mailbox=(42,tagOf 42), B's a0=1)
  have hInv : ∀ m,
      let k := kB_loop + m
      let st := afterClint k mem r0 smps
      (∃ d, RRUserState d st ∧
          st.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + 12#64 ∧
          ctxPc st.irq.base.mem d.other = (if d.other = .A then DOMA_VA_CODE else DOMB_VA_CODE) + 12#64 ∧
          st.irq.base.uartTx = textIpc ++ textMac ∧
          readU64 st.irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
          readU64 st.irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
          readU64 st.irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
          readU64 st.irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
          (d = .B → st.irq.base.regs 10#5 = 1#64) ∧
          (d = .A → ctxReg st.irq.base.mem .B 10#5 = 1#64)) ∨
      (∃ d j n, RRTrapState d (afterClint j mem r0 smps) ∧
          RROutcome d (afterClint j mem r0 smps) n (fun i => smps (j + i)) (.switchOther false) ∧
          RRUserState d.other (afterClint (j + n) mem r0 smps) ∧
          (afterClint j mem r0 smps).irq.base.mepc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + 12#64 ∧
          ctxPc (afterClint j mem r0 smps).irq.base.mem d.other = (if d.other = .A then DOMA_VA_CODE else DOMB_VA_CODE) + 12#64 ∧
          (afterClint j mem r0 smps).irq.base.uartTx = textIpc ++ textMac ∧
          readU64 (afterClint j mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
          readU64 (afterClint j mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
          readU64 (afterClint j mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
          readU64 (afterClint j mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
          (d = .B → (afterClint j mem r0 smps).irq.base.regs 10#5 = 1#64) ∧
          (d = .A → ctxReg (afterClint j mem r0 smps).irq.base.mem .B 10#5 = 1#64) ∧
          j ≤ k ∧ k < j + n) := by
    intro m
    induction m with
    | zero =>
      dsimp only; rw [Nat.add_zero]
      exact .inl ⟨.B, hPostV, hPcBLoop, hCtxA_BLoop, hUartBLoop, hMsgBLoop, hTagBLoop,
        hExA_BLoop, hExB_BLoop, fun _ => hA0_V, fun h => nomatch h⟩
    | succ m ih =>
      let k := kB_loop + m
      have hNextEq : afterClint (kB_loop + (m + 1)) mem r0 smps =
          stepClint (smps k) (afterClint k mem r0 smps) := by
        rw [show kB_loop + (m + 1) = k + 1 by omega, afterClint_add]; rfl
      rcases ih with ⟨d, hU, hPc, hCtxO, hUart, hMsg, hTag, hExA, hExB, hB10, hA10⟩ |
                     ⟨d, j, n, hTr, ho, hUo, hMepc, hCtxO, hUartj, hMsgj, hTagj, hExAj, hExBj, hB10j, hA10j, hj1, hj2⟩
      · cases hT : BitVec.ult (smps k).tick (afterClint k mem r0 smps).mtimecmp with
        | true =>
          have hW : readU32 (afterClint k mem r0 smps).irq.base.mem
              ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + 12#64) = RR_JAL0_WORD := by
            rw [msg_dom_code_word hRom r0 smps k d (.inr (.inr (.inr rfl)))]
            cases d <;> first | exact hA3 | exact hB3
          obtain ⟨hU', hPc', hRegs', hMem', hUart'⟩ := jal0_at12_step_user hU (smps k) hT hPc hW
          rw [← hNextEq] at hU' hPc' hRegs' hMem' hUart'
          exact .inl ⟨d, hU', hPc'.trans hPc, by rw [hMem']; exact hCtxO, hUart'.trans hUart,
            by rw [hMem']; exact hMsg, by rw [hMem']; exact hTag,
            by rw [hMem']; exact hExA, by rw [hMem']; exact hExB,
            fun hB => by rw [hRegs']; exact hB10 hB,
            fun hA => by rw [hMem']; exact hA10 hA⟩
        | false =>
          obtain ⟨hTr', hCause', hMepc', hRegs', hMem'⟩ := (rr_stepUser hU (smps k)).2.2.2.2 hT
          have hUart' := (rr_stepUser hU (smps k)).2.2.1
          rw [← hNextEq] at hTr' hCause' hMepc' hRegs' hMem' hUart'
          obtain ⟨n, kind, ho, hPost, hMti, _⟩ := rr_trap_handles hTr' (fun i => smps (kB_loop + (m + 1) + i))
          have hExO : readU64 (afterClint (kB_loop + (m + 1)) mem r0 smps).irq.base.mem (exitedAddr d.other) = 0#64 := by
            rw [hMem']; cases d <;> first | exact hExB | exact hExA
          have hK := hMti hCause'; simp only [hExO, ↓reduceIte] at hK; subst hK
          rw [← afterClint_add] at hPost
          exact .inr ⟨d, kB_loop + (m + 1), n, hTr', ho, hPost.1, hMepc'.trans hPc,
            by rw [hMem']; exact hCtxO, hUart'.trans hUart,
            by rw [hMem']; exact hMsg, by rw [hMem']; exact hTag,
            by rw [hMem']; exact hExA, by rw [hMem']; exact hExB,
            fun hB => by rw [hRegs']; exact hB10 hB,
            fun hA => by rw [hMem']; exact hA10 hA,
            Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩
      · by_cases hlt : kB_loop + (m + 1) < j + n
        · exact .inr ⟨d, j, n, hTr, ho, hUo, hMepc, hCtxO, hUartj, hMsgj, hTagj, hExAj, hExBj, hB10j, hA10j, by omega, hlt⟩
        · have heq : kB_loop + (m + 1) = j + n := by omega
          rw [heq]
          have hP := ho.post; dsimp only at hP
          have hMemEnd : (afterClint (j + n) mem r0 smps).irq.base.mem =
              writeU64 (writeU64 (writeCtx (afterClint j mem r0 smps).irq.base.mem d
                (afterClint j mem r0 smps).irq.base.mepc (afterClint j mem r0 smps).irq.base.regs)
                RR_CUR_DOM_ADDR (domCode d.other)) RR_SWITCH_COUNT_ADDR
                (readU64 (afterClint j mem r0 smps).irq.base.mem RR_SWITCH_COUNT_ADDR + 1#64) := by
            rw [afterClint_add j n]; exact hP.2.2.2.2.1
          have hPcEnd : (afterClint (j + n) mem r0 smps).irq.base.pc =
              (if d.other = .A then DOMA_VA_CODE else DOMB_VA_CODE) + 12#64 := by
            rw [afterClint_add j n, hP.2.2.2.2.2.1, hCtxO]; cases d <;> decide
          have hOth : d.other.other = d := by cases d <;> rfl
          have hOff : ∀ a, inCtx d a = true →
              (afterClint (j + n) mem r0 smps).irq.base.mem a =
              writeCtx (afterClint j mem r0 smps).irq.base.mem d
                (afterClint j mem r0 smps).irq.base.mepc (afterClint j mem r0 smps).irq.base.regs a := by
            intro a ha
            rw [hMemEnd]; rw [inCtx_iff] at ha
            rw [writeU64_disj_nt (.inr (by unfold RR_SWITCH_COUNT_ADDR; cases d <;> (simp only [BitVec.toNat_ofNat]; omega))) (by decide),
                writeU64_disj_nt (.inr (by unfold RR_CUR_DOM_ADDR; cases d <;> (simp only [BitVec.toNat_ofNat]; omega))) (by decide)]
          have hCtxBack : ctxPc (afterClint (j + n) mem r0 smps).irq.base.mem d.other.other =
              (if d.other.other = .A then DOMA_VA_CODE else DOMB_VA_CODE) + 12#64 := by
            rw [hOth]
            have hRd : ctxPc (afterClint (j + n) mem r0 smps).irq.base.mem d =
                ctxPc (writeCtx (afterClint j mem r0 smps).irq.base.mem d
                  (afterClint j mem r0 smps).irq.base.mepc (afterClint j mem r0 smps).irq.base.regs) d :=
              readU64_congr_nt fun i hi => hOff _ (by
                rw [inCtx_iff]; cases d <;> (simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
            rw [hRd, ctxPc_writeCtx, hMepc]
          have hPresSlot : ∀ (slot : BitVec 64),
              (0x80001040 ≤ slot.toNat ∧ slot.toNat ≤ 0x8000104F) ∨
              (0x80001088 ≤ slot.toNat ∧ slot.toNat ≤ 0x80001097) →
              (afterClint (j + n) mem r0 smps).irq.base.mem slot = (afterClint j mem r0 smps).irq.base.mem slot := by
            intro slot hS
            rw [hMemEnd, writeU64_disj_nt (.inl (by unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
            rcases hS with hS | hS
            · rw [writeU64_disj_nt (.inl (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
              exact writeCtx_outside _ _ _ _ (by rw [← Bool.not_eq_true, inCtx_iff]; cases d <;> omega)
            · rw [writeU64_disj_nt (.inr (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
              exact writeCtx_outside _ _ _ _ (by rw [← Bool.not_eq_true, inCtx_iff]; cases d <;> omega)
          refine .inl ⟨d.other, hUo, hPcEnd, hCtxBack, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [afterClint_add j n, hP.2.2.2.2.2.2.2.2.2.1]; exact hUartj
          · rw [readU64_congr_nt fun i hi => hPresSlot _ (.inl (by unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hMsgj
          · rw [readU64_congr_nt fun i hi => hPresSlot _ (.inl (by unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hTagj
          · rw [readU64_congr_nt fun i hi => hPresSlot _ (.inr (by unfold RR_EXITED_A_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hExAj
          · rw [readU64_congr_nt fun i hi => hPresSlot _ (.inr (by unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]; exact hExBj
          · intro hOthB
            have hdA : d = .A := by cases d <;> first | rfl | exact nomatch hOthB
            subst hdA
            rw [afterClint_add j n, hP.2.2.2.2.2.2.1 10#5]
            exact hA10j rfl
          · intro hOthA
            have hdB : d = .B := by cases d <;> first | rfl | exact nomatch hOthA
            subst hdB
            have hRd : ctxReg (afterClint (j + n) mem r0 smps).irq.base.mem .B 10#5 =
                ctxReg (writeCtx (afterClint j mem r0 smps).irq.base.mem .B
                  (afterClint j mem r0 smps).irq.base.mepc (afterClint j mem r0 smps).irq.base.regs) .B 10#5 := by
              unfold ctxReg
              simp only [show (10#5 == 0#5) = false by decide]
              exact readU64_congr_nt fun i hi => hOff _ (by
                rw [inCtx_iff]; simp only [ctxBase, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_shiftLeft,
                  BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega)
            rw [hRd, ctxReg_writeCtx _ .B _ _ hTr.x0 10#5]
            exact hB10j rfl
  -- Extract switches 2 (B -> A) and 3 (A -> B)
  have hInvUser : ∀ k d, kB_loop ≤ k → RRRunning d (afterClint k mem r0 smps) →
      (afterClint k mem r0 smps).irq.base.uartTx = textIpc ++ textMac ∧
      readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
      readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
      readU64 (afterClint k mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
      readU64 (afterClint k mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
      (d = .B → (afterClint k mem r0 smps).irq.base.regs 10#5 = 1#64) := by
    intro k d hk hRun
    have h := hInv (k - kB_loop)
    rw [show kB_loop + (k - kB_loop) = k by omega] at h
    rcases h with ⟨d', hU, _, _, hUart, hMsg, hTag, hEA, hEB, hB10, _⟩ |
                  ⟨_, j, n, _, ho, _, _, _, _, _, _, _, _, _, _, hj1, hj2⟩
    · have hdd : d' = d := by
        cases d' <;> cases d <;> first | rfl | exact absurd (hU.satp.symm.trans hRun.2) (by decide)
      subst hdd
      exact ⟨hUart, hMsg, hTag, hEA, hEB, hB10⟩
    · have hm := (ho.mode (k - j) (by omega)).1
      rw [← afterClint_add, show j + (k - j) = k by omega] at hm
      exact absurd (hm.symm.trans hRun.1) (by decide)
  obtain ⟨jA2_raw, hjA2Gt, hjA2Le, hUA2_raw, _⟩ :=
    roundRobin_b_loops_a_still_runs r0 hS hPostV hCmpBLoop hExA_BLoop (by have := hoV.bound; omega)
  obtain ⟨fA2, hfA2Gt, hfA2Le, hRunFA2, hMidA2⟩ :=
    next_index (P := fun t => RRRunning .A (afterClint t mem r0 smps))
      (k := kB_loop) (jA2_raw - kB_loop - 1) jA2_raw (by omega) ⟨hUA2_raw.priv, hUA2_raw.satp⟩
  have hFA2Le : fA2 ≤ 27000 := by have := hoV.bound; omega
  have hExecFA2 : Exec .A mem r0 smps fA2 :=
    rr_exec_on_switch_in hRom r0 hS .A (by omega) hfA2Gt (by omega)
      ⟨hPostV.priv, hPostV.satp⟩ hRunFA2 hMidA2
  obtain ⟨armA2, hArmA2Le, _, hCmpFA2⟩ :=
    rr_fresh_arm_on_switch_in hRom r0 smps .A (by omega) hfA2Gt
      ⟨hPostV.priv, hPostV.satp⟩ hRunFA2 hMidA2
  have hUFA2 : RRUserState .A (afterClint fA2 mem r0 smps) :=
    rr_phase_of_running (rr_course hRom r0 smps fA2 (by omega)) hRunFA2
  have hExB_FA2 : readU64 (afterClint fA2 mem r0 smps).irq.base.mem (exitedAddr Dom.A.other) = 0#64 :=
    (hInvUser fA2 .A (by omega) hRunFA2).2.2.2.2.1
  obtain ⟨jB2_raw, hjB2Gt, hjB2Le, hUB2_raw, _⟩ :=
    roundRobin_other_always_runs r0 hS .A hUFA2 hCmpFA2 hExB_FA2 (by omega)
  obtain ⟨fB2, hfB2Gt, hfB2Le, hRunFB2, hMidB2⟩ :=
    next_index (P := fun t => RRRunning .B (afterClint t mem r0 smps))
      (k := fA2) (jB2_raw - fA2 - 1) jB2_raw (by omega) ⟨hUB2_raw.priv, hUB2_raw.satp⟩
  have hFB2Le : fB2 ≤ 36000 := by omega
  have hExecFB2 : Exec .B mem r0 smps fB2 :=
    rr_exec_on_switch_in hRom r0 hS .B (by omega) hfB2Gt (by omega)
      hRunFA2 hRunFB2 hMidB2
  obtain ⟨NA, sA, hIA, hEndA⟩ := exists_instructions_to fA2 hExecFA2
  obtain ⟨NB, sB, hIB, hEndB⟩ := exists_instructions_to fB2 hExecFB2
  have hsA0 : sA 0 = RR_BOOT_STEPS := by
    have hGe := running_ge_boot hRom r0 smps hIA.first.1.1
    have hLe := Nat.le_of_not_lt fun hlt => hIA.first.2 k0 (by omega) hExecA0
    omega
  have hExecFB1 : Exec .B mem r0 smps fB1 := ⟨hRunFB1, hFreshB0⟩
  have hsB0 : sB 0 = fB1 := by
    have hGe : fB1 ≤ sB 0 := Classical.byContradiction fun hlt =>
      hNoBBeforeFB1 (sB 0) (by have := running_ge_boot hRom r0 smps hIB.first.1.1; omega) (by omega) hIB.first.1.1
    have hLe : sB 0 ≤ fB1 := Nat.le_of_not_lt fun hlt => hIB.first.2 fB1 hlt hExecFB1
    omega
  have hNA : 1 ≤ NA := hIA.pos_of_lt (by rw [hEndA]; omega) hExecA0
  have hNB : 1 ≤ NB := hIB.pos_of_lt (by rw [hEndB]; omega) hExecFB1
  have hAllBMb : ∀ k, RR_BOOT_STEPS ≤ k → RRRunning .B (afterClint k mem r0 smps) →
      readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
      readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 42#64 := by
    intro k hk hRun
    by_cases hltF : k < fB1
    · exact absurd hRun (hNoBBeforeFB1 k (by omega) hltF)
    · by_cases hltL : k < kB_loop
      · by_cases hk0 : k = fB1
        · subst hk0; exact ⟨hAtFB1.2.2.2.1, hAtFB1.2.2.2.2.1⟩
        · by_cases hk1 : k = fB1 + 1
          · subst hk1; rw [hSB0.2.2.2.2.1]; exact ⟨hAtFB1.2.2.2.1, hAtFB1.2.2.2.2.1⟩
          · by_cases hk2 : k = fB1 + 2
            · subst hk2; rw [hSB1.2.2.2.2.1, hSB0.2.2.2.2.1]; exact ⟨hAtFB1.2.2.2.1, hAtFB1.2.2.2.2.1⟩
            · have hm := (hoV.mode (k - (fB1 + 3)) (by omega)).1
              rw [← afterClint_add, show fB1 + 3 + (k - (fB1 + 3)) = k by omega] at hm
              exact absurd (hm.symm.trans hRun.1) (by decide)
      · have h := hInvUser k .B (by omega) hRun
        exact ⟨h.2.1, h.2.2.1⟩
  refine ⟨NA, sA, NB, sB, fB1, fA2, hNA, hIA, hsA0, by omega,
    by rw [hEndA]; omega, hEndA, by rw [hEndA]; exact hFA2Le, hRunFB1,
    hNB, hIB, by omega, by omega, by rw [hEndB]; exact hfB2Gt,
    by rw [hEndB]; exact hFB2Le, hRunFA2, ?_, hAllBMb⟩
  intro k d hk hRun
  have h := hInvUser k d (by rw [hEndA] at hk; omega) hRun
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩

private theorem msg_mailbox_bytes_eq {m1 m2 : BitVec 64 → BitVec 8}
    (h1 : readU64 m1 STAGE3_IPC_MSG_ADDR = 42#64 ∧ readU64 m1 STAGE3_IPC_TAG_ADDR = tagOf 42#64)
    (h2 : readU64 m2 STAGE3_IPC_MSG_ADDR = 42#64 ∧ readU64 m2 STAGE3_IPC_TAG_ADDR = tagOf 42#64) :
    ∀ a, inMailbox a = true → m1 a = m2 a := by
  intro a ha
  have hMbA : 0x80001040 ≤ a.toNat ∧ a.toNat ≤ 0x8000104F := by
    unfold inMailbox at ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha
    exact ha
  by_cases hLo : a.toNat < 0x80001048
  · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001040 := ⟨_, rfl⟩
    have he : a = STAGE3_IPC_MSG_ADDR + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [he]; exact byte_of_readU64_eq_nt (h1.1.trans h2.1.symm) j (by omega)
  · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001048 := ⟨_, rfl⟩
    have he : a = STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [he]; exact byte_of_readU64_eq_nt (h1.2.trans h2.2.symm) j (by omega)

/-- **Concrete multi-switch authenticated-IPC pair witness on `stepClint`
    (`roundRobin_no_timer_ipc_pair_witness`):**
    for ANY two initial GPR files `r0, r0'` and ANY two `ValidSchedule`s `smps1, smps2` (with
    completely independent cycle-per-step timings and external interrupts):
    1. **Domain A pair:** constructs `mem1, mem2` (`RRRomLoaded`) differing in Domain B's private
       RAM (`0x80005000`: `0x11 ≠ 0x22`), proves BOTH runs execute a real `A → B → A` context
       switch BEFORE the compared instruction `N` (`s1 0 < jB1 < s1 N` with `RRRunning .B` in run 1
       AND `s2 0 < jB2 < s2 N` with `RRRunning .B` in run 2), BOTH send + verify the strict-MAC
       IPC message `42` (`uartTx = "IPC_MAC_"`, `msg = 42`, `tag = tagOf 42`), and directly
       instantiates `A_learns_nothing_no_timer` (`RRDomViewEq .A`) at `(s1 N, s2 N)`;
    2. **Domain B pair:** constructs `mem1, mem2` (`RRRomLoaded`) differing in Domain A's private
       RAM (`0x80003000`: `0x33 ≠ 0x44`), proves BOTH runs execute a real `B → A → B` context
       switch BEFORE the compared instruction `M` (`s1 0 < jA1 < s1 M` with `RRRunning .A` in run 1
       AND `s2 0 < jA2 < s2 M` with `RRRunning .A` in run 2), BOTH send + verify the strict-MAC
       IPC message `42` (`regs a0 = 1#64`, `uartTx = "IPC_MAC_"`, `msg = 42`, `tag = tagOf 42`),
       and directly instantiates `B_learns_only_the_mailbox_no_timer` (`RRDomViewEq .B`) at
       `(s1 M, s2 M)`. -/
theorem roundRobin_no_timer_ipc_pair_witness (r0 r0' : BitVec 5 → BitVec 64)
    {smps1 smps2 : Nat → Sample} (hS1 : ValidSchedule smps1) (hS2 : ValidSchedule smps2) :
    (∃ mem1 mem2 s1 s2 N jB1 jB2,
      RRRomLoaded mem1 ∧ RRRomLoaded mem2 ∧
      mem1 0x80005000#64 ≠ mem2 0x80005000#64 ∧
      1 ≤ N ∧ Instructions .A mem1 r0 smps1 s1 N ∧ Instructions .A mem2 r0' smps2 s2 N ∧
      s1 0 < jB1 ∧ jB1 < s1 N ∧ RRRunning .B (afterClint jB1 mem1 r0 smps1) ∧
      s2 0 < jB2 ∧ jB2 < s2 N ∧ RRRunning .B (afterClint jB2 mem2 r0' smps2) ∧
      (afterClint (s1 N) mem1 r0 smps1).irq.base.uartTx = textIpc ++ textMac ∧
      (afterClint (s2 N) mem2 r0' smps2).irq.base.uartTx = textIpc ++ textMac ∧
      readU64 (afterClint (s1 N) mem1 r0 smps1).irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
      readU64 (afterClint (s2 N) mem2 r0' smps2).irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
      readU64 (afterClint (s1 N) mem1 r0 smps1).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
      readU64 (afterClint (s2 N) mem2 r0' smps2).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
      RRDomViewEq .A (afterClint (s1 N) mem1 r0 smps1) (afterClint (s2 N) mem2 r0' smps2)) ∧
    (∃ mem1 mem2 s1 s2 M jA1 jA2,
      RRRomLoaded mem1 ∧ RRRomLoaded mem2 ∧
      mem1 0x80003000#64 ≠ mem2 0x80003000#64 ∧
      1 ≤ M ∧ Instructions .B mem1 r0 smps1 s1 M ∧ Instructions .B mem2 r0' smps2 s2 M ∧
      s1 0 < jA1 ∧ jA1 < s1 M ∧ RRRunning .A (afterClint jA1 mem1 r0 smps1) ∧
      s2 0 < jA2 ∧ jA2 < s2 M ∧ RRRunning .A (afterClint jA2 mem2 r0' smps2) ∧
      (afterClint (s1 M) mem1 r0 smps1).irq.base.regs 10#5 = 1#64 ∧
      (afterClint (s2 M) mem2 r0' smps2).irq.base.regs 10#5 = 1#64 ∧
      (afterClint (s1 M) mem1 r0 smps1).irq.base.uartTx = textIpc ++ textMac ∧
      (afterClint (s2 M) mem2 r0' smps2).irq.base.uartTx = textIpc ++ textMac ∧
      readU64 (afterClint (s1 M) mem1 r0 smps1).irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
      readU64 (afterClint (s2 M) mem2 r0' smps2).irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
      readU64 (afterClint (s1 M) mem1 r0 smps1).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
      readU64 (afterClint (s2 M) mem2 r0' smps2).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
      RRDomViewEq .B (afterClint (s1 M) mem1 r0 smps1) (afterClint (s2 M) mem2 r0' smps2)) := by
  have hOvEq : ∀ (bg1 bg2 : BitVec 64 → BitVec 8) (a : BitVec 64),
      bg1 a = bg2 a →
      rrOverlayPrograms rrMsgDomA rrMsgDomB bg1 a = rrOverlayPrograms rrMsgDomA rrMsgDomB bg2 a := by
    intro bg1 bg2 a hEq
    unfold rrOverlayPrograms
    cases loadWordListByte MROM_BASE bootStage3RoundRobinRom a with
    | some _ => rfl
    | none =>
      cases loadWordListByte DOMA_CODE_BASE rrMsgDomA a with
      | some _ => rfl
      | none =>
        cases loadWordListByte DOMB_CODE_BASE rrMsgDomB a with
        | some _ => rfl
        | none => exact hEq
  have hOvKeep : ∀ (bg : BitVec 64 → BitVec 8) (a : BitVec 64),
      a = 0x80003000#64 ∨ a = 0x80005000#64 →
      rrOverlayPrograms rrMsgDomA rrMsgDomB bg a = bg a := by
    intro bg a ha
    have h1 : loadWordListByte MROM_BASE bootStage3RoundRobinRom a = none := by rcases ha with rfl | rfl <;> decide +kernel
    have h2 : loadWordListByte DOMA_CODE_BASE rrMsgDomA a = none := by rcases ha with rfl | rfl <;> decide +kernel
    have h3 : loadWordListByte DOMB_CODE_BASE rrMsgDomB a = none := by rcases ha with rfl | rfl <;> decide +kernel
    unfold rrOverlayPrograms; rw [h1, h2, h3]
  have hWords : ∀ (bg : BitVec 64 → BitVec 8),
      let mem := rrOverlayPrograms rrMsgDomA rrMsgDomB bg
      readU32 mem (DOMA_CODE_BASE + 0#64) = encAddi 10#5 0#5 42#12 ∧
      readU32 mem (DOMA_CODE_BASE + 4#64) = encAddi 17#5 0#5 3#12 ∧
      readU32 mem (DOMA_CODE_BASE + 8#64) = encEcall ∧
      readU32 mem (DOMA_CODE_BASE + 12#64) = RR_JAL0_WORD ∧
      readU32 mem (DOMB_CODE_BASE + 0#64) = encAddi 10#5 0#5 0#12 ∧
      readU32 mem (DOMB_CODE_BASE + 4#64) = encAddi 17#5 0#5 4#12 ∧
      readU32 mem (DOMB_CODE_BASE + 8#64) = encEcall ∧
      readU32 mem (DOMB_CODE_BASE + 12#64) = RR_JAL0_WORD := fun bg =>
    ⟨rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 0) (by decide) (by decide),
     rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 1) (by decide) (by decide),
     rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 2) (by decide) (by decide),
     rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 3) (by decide) (by decide),
     rrOverlayPrograms_domB_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 0) (by decide) (by decide) (by decide),
     rrOverlayPrograms_domB_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 1) (by decide) (by decide) (by decide),
     rrOverlayPrograms_domB_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 2) (by decide) (by decide) (by decide),
     rrOverlayPrograms_domB_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 3) (by decide) (by decide) (by decide)⟩
  constructor
  · let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x11#8 else 0#8
    let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x22#8 else 0#8
    let mem1 := rrOverlayPrograms rrMsgDomA rrMsgDomB bg1
    let mem2 := rrOverlayPrograms rrMsgDomA rrMsgDomB bg2
    have hR1 : RRRomLoaded mem1 := rrOverlayPrograms_romLoaded rrMsgDomA rrMsgDomB bg1
    have hR2 : RRRomLoaded mem2 := rrOverlayPrograms_romLoaded rrMsgDomA rrMsgDomB bg2
    have hAgreeA : ∀ a, Dom.A.own a = true → mem1 a = mem2 a := by
      intro a ha; apply hOvEq
      have hNe : a ≠ 0x80005000#64 := fun e => by
        subst e; unfold Dom.own Dom.code Dom.data inDomACode inDomAData at ha; exact absurd ha (by decide)
      simp [bg1, bg2, hNe]
    have hDiffB : mem1 0x80005000#64 ≠ mem2 0x80005000#64 := by
      change rrOverlayPrograms rrMsgDomA rrMsgDomB bg1 0x80005000#64 ≠ rrOverlayPrograms rrMsgDomA rrMsgDomB bg2 0x80005000#64
      rw [hOvKeep bg1 _ (.inr rfl), hOvKeep bg2 _ (.inr rfl)]; decide
    have w1 := hWords bg1; have w2 := hWords bg2
    obtain ⟨NA1, sA1, _, _, jB1, _, hNA1, hIA1, _, hLt1a, hLt1b, _, hLe1, hRunB1, _, _, _, _, _, _, _, hPost1, _⟩ :=
      rr_msg_multi_switch_execs hR1 w1.1 w1.2.1 w1.2.2.1 w1.2.2.2.1 w1.2.2.2.2.1 w1.2.2.2.2.2.1 w1.2.2.2.2.2.2.1 w1.2.2.2.2.2.2.2 r0 hS1
    obtain ⟨NA2, sA2, _, _, jB2, _, hNA2, hIA2, _, hLt2a, hLt2b, _, hLe2, hRunB2, _, _, _, _, _, _, _, hPost2, _⟩ :=
      rr_msg_multi_switch_execs hR2 w2.1 w2.2.1 w2.2.2.1 w2.2.2.2.1 w2.2.2.2.2.1 w2.2.2.2.2.2.1 w2.2.2.2.2.2.2.1 w2.2.2.2.2.2.2.2 r0' hS2
    have hNA1Le : NA1 ≤ 27000 := Nat.le_trans (hIA1.le_self NA1 (Nat.le_refl _)) hLe1
    have hNA2Le : NA2 ≤ 27000 := Nat.le_trans (hIA2.le_self NA2 (Nat.le_refl _)) hLe2
    by_cases hCmp : NA1 ≤ NA2
    · obtain ⟨sA1', hIA1', _⟩ :=
        A_gets_equally_far hR2 hR1 (fun a ha => (hAgreeA a ha).symm) r0' r0 hS1 sA2 NA2 hIA2 (by unfold RR_BOOT_STEPS; omega)
      have hs0Eq : sA1' 0 = sA1 0 := (hIA1'.take hCmp).unique hIA1 0 (Nat.zero_le _)
      have hsNA1Eq : sA1' NA1 = sA1 NA1 := (hIA1'.take hCmp).unique hIA1 NA1 (Nat.le_refl _)
      have hMono : sA1 NA1 ≤ sA1' NA2 := by
        rw [← hsNA1Eq]
        rcases Nat.lt_or_eq_of_le hCmp with hlt | rfl
        · exact Nat.le_of_lt (hIA1'.strictMono hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hP1 := hPost1 (sA1' NA2) .A hMono (hIA1'.exec NA2 (Nat.le_refl _)).1
      have hP2 := hPost2 (sA2 NA2) .A (Nat.le_refl _) (hIA2.exec NA2 (Nat.le_refl _)).1
      exact ⟨mem1, mem2, sA1', sA2, NA2, jB1, jB2, hR1, hR2, hDiffB, hNA2, hIA1', hIA2,
        by omega, by omega, hRunB1, hLt2a, hLt2b, hRunB2, hP1.1, hP2.1, hP1.2.1, hP2.2.1, hP1.2.2.1, hP2.2.2.1,
        A_learns_nothing_no_timer hR1 hR2 hAgreeA r0 r0' smps1 smps2 sA1' sA2 NA2 hIA1' hIA2⟩
    · have hCmp' : NA2 ≤ NA1 := by omega
      obtain ⟨sA2', hIA2', _⟩ :=
        A_gets_equally_far hR1 hR2 hAgreeA r0 r0' hS2 sA1 NA1 hIA1 (by unfold RR_BOOT_STEPS; omega)
      have hs0Eq : sA2' 0 = sA2 0 := (hIA2'.take hCmp').unique hIA2 0 (Nat.zero_le _)
      have hsNA2Eq : sA2' NA2 = sA2 NA2 := (hIA2'.take hCmp').unique hIA2 NA2 (Nat.le_refl _)
      have hMono : sA2 NA2 ≤ sA2' NA1 := by
        rw [← hsNA2Eq]
        rcases Nat.lt_or_eq_of_le hCmp' with hlt | rfl
        · exact Nat.le_of_lt (hIA2'.strictMono hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hP1 := hPost1 (sA1 NA1) .A (Nat.le_refl _) (hIA1.exec NA1 (Nat.le_refl _)).1
      have hP2 := hPost2 (sA2' NA1) .A hMono (hIA2'.exec NA1 (Nat.le_refl _)).1
      exact ⟨mem1, mem2, sA1, sA2', NA1, jB1, jB2, hR1, hR2, hDiffB, hNA1, hIA1, hIA2',
        hLt1a, hLt1b, hRunB1, by omega, by omega, hRunB2, hP1.1, hP2.1, hP1.2.1, hP2.2.1, hP1.2.2.1, hP2.2.2.1,
        A_learns_nothing_no_timer hR1 hR2 hAgreeA r0 r0' smps1 smps2 sA1 sA2' NA1 hIA1 hIA2'⟩
  · let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x33#8 else 0#8
    let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x44#8 else 0#8
    let mem1 := rrOverlayPrograms rrMsgDomA rrMsgDomB bg1
    let mem2 := rrOverlayPrograms rrMsgDomA rrMsgDomB bg2
    have hR1 : RRRomLoaded mem1 := rrOverlayPrograms_romLoaded rrMsgDomA rrMsgDomB bg1
    have hR2 : RRRomLoaded mem2 := rrOverlayPrograms_romLoaded rrMsgDomA rrMsgDomB bg2
    have hAgreeB : ∀ a, Dom.B.own a = true → mem1 a = mem2 a := by
      intro a ha; apply hOvEq
      have hNe : a ≠ 0x80003000#64 := fun e => by
        subst e; unfold Dom.own Dom.code Dom.data inDomBCode inDomBData at ha; exact absurd ha (by decide)
      simp [bg1, bg2, hNe]
    have hDiffA : mem1 0x80003000#64 ≠ mem2 0x80003000#64 := by
      change rrOverlayPrograms rrMsgDomA rrMsgDomB bg1 0x80003000#64 ≠ rrOverlayPrograms rrMsgDomA rrMsgDomB bg2 0x80003000#64
      rw [hOvKeep bg1 _ (.inl rfl), hOvKeep bg2 _ (.inl rfl)]; decide
    have w1 := hWords bg1; have w2 := hWords bg2
    obtain ⟨NA1, sA1, NB1, sB1, jB1, jA1, _, _, _, _, _, hEqA1, _, _, hNB1, hIB1, hLeB1, hLtBA1, hLtB1, hLeBEnd1, hRunA1, hPost1, hAllB1⟩ :=
      rr_msg_multi_switch_execs hR1 w1.1 w1.2.1 w1.2.2.1 w1.2.2.2.1 w1.2.2.2.2.1 w1.2.2.2.2.2.1 w1.2.2.2.2.2.2.1 w1.2.2.2.2.2.2.2 r0 hS1
    obtain ⟨NA2, sA2, NB2, sB2, jB2, jA2, _, _, _, _, _, hEqA2, _, _, hNB2, hIB2, hLeB2, hLtBA2, hLtB2, hLeBEnd2, hRunA2, hPost2, hAllB2⟩ :=
      rr_msg_multi_switch_execs hR2 w2.1 w2.2.1 w2.2.2.1 w2.2.2.2.1 w2.2.2.2.2.1 w2.2.2.2.2.2.1 w2.2.2.2.2.2.2.1 w2.2.2.2.2.2.2.2 r0' hS2
    have hNB1Le : NB1 ≤ 36000 := Nat.le_trans (hIB1.le_self NB1 (Nat.le_refl _)) hLeBEnd1
    have hNB2Le : NB2 ≤ 36000 := Nat.le_trans (hIB2.le_self NB2 (Nat.le_refl _)) hLeBEnd2
    have hMbPair : ∀ k1 k2, RRRunning .B (afterClint k1 mem1 r0 smps1) → RRRunning .B (afterClint k2 mem2 r0' smps2) →
        ∀ a, inMailbox a = true →
          (afterClint k1 mem1 r0 smps1).irq.base.mem a = (afterClint k2 mem2 r0' smps2).irq.base.mem a :=
      fun k1 k2 h1 h2 => msg_mailbox_bytes_eq
        (hAllB1 k1 (running_ge_boot hR1 r0 smps1 h1) h1)
        (hAllB2 k2 (running_ge_boot hR2 r0' smps2 h2) h2)
    by_cases hCmp : NB1 ≤ NB2
    · obtain ⟨sB1', hIB1', _⟩ :=
        B_gets_equally_far hR2 hR1 (fun a ha => (hAgreeB a ha).symm) r0' r0 hS1 sB2 NB2 hIB2 (by omega)
          (fun i s1' hi hI1' a ha => (hMbPair (s1' i) (sB2 i) (hI1'.exec i (Nat.le_refl _)).1 (hIB2.exec i (by omega)).1 a ha).symm)
      have hs0Eq : sB1' 0 = sB1 0 := (hIB1'.take hCmp).unique hIB1 0 (Nat.zero_le _)
      have hsNB1Eq : sB1' NB1 = sB1 NB1 := (hIB1'.take hCmp).unique hIB1 NB1 (Nat.le_refl _)
      have hMono : sB1 NB1 ≤ sB1' NB2 := by
        rw [← hsNB1Eq]
        rcases Nat.lt_or_eq_of_le hCmp with hlt | rfl
        · exact Nat.le_of_lt (hIB1'.strictMono hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hP1 := hPost1 (sB1' NB2) .B (by omega) (hIB1'.exec NB2 (Nat.le_refl _)).1
      have hP2 := hPost2 (sB2 NB2) .B (by omega) (hIB2.exec NB2 (Nat.le_refl _)).1
      exact ⟨mem1, mem2, sB1', sB2, NB2, jA1, jA2, hR1, hR2, hDiffA, hNB2, hIB1', hIB2,
        by omega, by omega, hRunA1, by omega, hLtB2, hRunA2,
        hP1.2.2.2 rfl, hP2.2.2.2 rfl, hP1.1, hP2.1, hP1.2.1, hP2.2.1, hP1.2.2.1, hP2.2.2.1,
        B_learns_only_the_mailbox_no_timer hR1 hR2 hAgreeB r0 r0' smps1 smps2 sB1' sB2 NB2 hIB1' hIB2
          (fun i hi => hMbPair (sB1' i) (sB2 i) (hIB1'.exec i hi).1 (hIB2.exec i hi).1)⟩
    · have hCmp' : NB2 ≤ NB1 := by omega
      obtain ⟨sB2', hIB2', _⟩ :=
        B_gets_equally_far hR1 hR2 hAgreeB r0 r0' hS2 sB1 NB1 hIB1 (by omega)
          (fun i s2' hi hI2' a ha => hMbPair (sB1 i) (s2' i) (hIB1.exec i (by omega)).1 (hI2'.exec i (Nat.le_refl _)).1 a ha)
      have hs0Eq : sB2' 0 = sB2 0 := (hIB2'.take hCmp').unique hIB2 0 (Nat.zero_le _)
      have hsNB2Eq : sB2' NB2 = sB2 NB2 := (hIB2'.take hCmp').unique hIB2 NB2 (Nat.le_refl _)
      have hMono : sB2 NB2 ≤ sB2' NB1 := by
        rw [← hsNB2Eq]
        rcases Nat.lt_or_eq_of_le hCmp' with hlt | rfl
        · exact Nat.le_of_lt (hIB2'.strictMono hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hP1 := hPost1 (sB1 NB1) .B (by omega) (hIB1.exec NB1 (Nat.le_refl _)).1
      have hP2 := hPost2 (sB2' NB1) .B (by omega) (hIB2'.exec NB1 (Nat.le_refl _)).1
      exact ⟨mem1, mem2, sB1, sB2', NB1, jA1, jA2, hR1, hR2, hDiffA, hNB1, hIB1, hIB2',
        by omega, hLtB1, hRunA1, by omega, by omega, hRunA2,
        hP1.2.2.2 rfl, hP2.2.2.2 rfl, hP1.1, hP2.1, hP1.2.1, hP2.2.1, hP1.2.2.1, hP2.2.2.1,
        B_learns_only_the_mailbox_no_timer hR1 hR2 hAgreeB r0 r0' smps1 smps2 sB1 sB2' NB1 hIB1 hIB2'
          (fun i hi => hMbPair (sB1 i) (sB2' i) (hIB1.exec i hi).1 (hIB2'.exec i hi).1)⟩

end PhysProofOS.RoundRobin
