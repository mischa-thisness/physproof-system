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
* **Concrete non-vacuity witnesses (`roundRobin_no_timer_instructions_witness`,
  `rr_jal0_multi_switch_execs`):** prove that `Instructions .A` and `Instructions .B` are realized
  with `N ≥ 1` across real `A → B → A` and `B → A → B` preemptive context switches on both the
  3-switch IPC+MAC witness (`roundRobin_multi_switch_witness`) and on a universal looping workload
  under every `ValidSchedule` (powering the circuit-level witness in `CoreRoundRobinNoTimer`).

What this does not say:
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
  inMailbox cleanPtMem CAUSE_MTI SENTINEL_TAG)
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

end PhysProofOS.RoundRobin
