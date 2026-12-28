import PhysProofOS.PreemptStrictRom
import PhysProofOS.IsolationMmu
import PhysProofOS.IsolationLimits
import PhysProofOS.StrictMac
import PhysProofISA.Stage3Spec

/-!
# PhysProofOS.PreemptStrictIsolation — reset-clean, strict-MAC, CLINT-preempted isolation

End-to-end ISA-level security and liveness theorems for `bootStage3PreemptStrictRom` running on
`PhysProofISA.Stage3Clint.stepClint`, starting from arbitrary reset memory (`RomLoaded mem`,
no zero-RAM assumption on unused DRAM or page-table pages) and arbitrary reset registers `r0`:

* **Integrity (`preempt_integrity`):** ROM bytes, both domains' code pages, and ALL unused DRAM
  bytes never change; Domain B is untouched until it starts; Domain A and the mailbox are untouched
  once Domain B starts; all 6 Sv39 page-table pages equal `cleanPtMem` and Vault canary/keys/mailbox
  invariants hold from `PREEMPT_BOOT_STEPS = 9340` onwards.
* **Confidentiality (`preempt_A_learns_nothing`, `preempt_B_learns_only_the_message`):** Domain A
  learns nothing about Domain B, unused RAM, or initial reset state; Domain B learns ONLY whether
  Domain A sent a valid message `< 2^61 - 1` and, if so, that message — independent of Domain A's
  program/data/history, unused RAM, initial GPRs, external interrupts, and timer ticks.
* **Strict Message Authenticity (`preempt_strict_authenticity`, `preempt_tampered_rejected`):**
  `SYS_IPC_VERIFY_MAC` confirms (`a0 = 1`, `"MAC_"`) if and only if Domain A sent `msg < 2^61 - 1`
  and Domain B passes mask `a0 = 0`; closes `IsolationLimits.tampered_message_accepted`.
* **Bounded-Time Anti-Starvation (`preempt_B_always_starts`, `preempt_a_loops_B_prints_ok`,
  `preempt_a_stops_b_B_prints_ok`, `preempt_forged_text_eliminated`, `preempt_demo_prints_stage3`):**
  for EVERY Domain A program (including infinite loops and faulting programs) under any bounded-step
  tick schedule, CLINT timer preemption or fault containment switches to Domain B within at most
  `13,520` steps, closing `IsolationLimits.a_loops`, `a_stops_b`, and `forged_text`.
-/

namespace PhysProofOS.PreemptStrict

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.Stage3Irq
open PhysProofISA.Stage3Clint
open PhysProofISA.Stage3Spec
open PhysProofOS.Stage3Sv39Ipc
open PhysProofOS.Isolation (Dom userCauses)

/-! ### Core predicates & run definitions -/

/-- State `k` steps after reset from memory `mem`, initial GPRs `r0`, and sample stream `smps`. -/
def afterClint (k : Nat) (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    (smps : Nat → Sample) : ClintState :=
  runClint k smps (startClint mem r0)

theorem afterClint_add (i k : Nat) (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    (smps : Nat → Sample) :
    afterClint (i + k) mem r0 smps = runClint k (fun j => smps (i + j)) (afterClint i mem r0 smps) :=
  runClint_add i k smps (startClint mem r0)

/-- Program `d` is running in U-mode with its own Sv39 address space. -/
def PreemptRunning (d : Dom) (m : ClintState) : Prop :=
  m.irq.base.privMode = PRIV_U ∧ m.irq.base.satp = d.satp

/-- Domain B executes its first instruction at step `j`. -/
def PreemptBStarts (j : Nat) (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    (smps : Nat → Sample) : Prop :=
  PreemptRunning .B (afterClint j mem r0 smps) ∧
  ∀ i, i < j → ¬ PreemptRunning .B (afterClint i mem r0 smps)

/-- A sample stream whose ticks come from a strictly-increasing schedule advancing `1..75` cycles/step
    (the exact contract provided by `Core64ClintCorrect.core64_clint_correct`). -/
def ValidSchedule (smps : Nat → Sample) : Prop :=
  ∃ t : Nat → Nat, t 0 = 0 ∧ (∀ k, t k < t (k + 1) ∧ t (k + 1) ≤ t k + 75) ∧
    ∀ k, (smps k).tick = BitVec.ofNat 64 (t k)

/-- Unused DRAM: bytes belonging neither to Domain A, Domain B, ROM, Sv39 page tables, Vault fixed
    canary/keys, nor the 16-byte IPC mailbox. Completely unconstrained at reset. -/
def inUnusedDram (a : BitVec 64) : Bool :=
  inDram a && !(Dom.A.own a || Dom.B.own a || visibleToKernel a)

/-- Mailbox invariant maintained from `PREEMPT_BOOT_STEPS` onwards: either unsent `(0, SENTINEL_TAG)`
    or a strict `< 2^61 - 1` message paired with its Wegman–Carter MAC tag. -/
def MailboxOk (mem : BitVec 64 → BitVec 8) : Prop :=
  (readU64 mem STAGE3_IPC_MSG_ADDR = 0#64 ∧ readU64 mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG) ∨
  (∃ msg, BitVec.ult msg P61_BV = true ∧
    readU64 mem STAGE3_IPC_MSG_ADDR = msg ∧ readU64 mem STAGE3_IPC_TAG_ADDR = tagOf msg)

/-- Kernel invariant maintained from `PREEMPT_BOOT_STEPS` onwards, with ZERO assumption on unused RAM. -/
structure PreemptKernelOk (d : Dom) (m : ClintState) : Prop where
  satp    : m.irq.base.satp = d.satp
  pmp     : stage3PmpActive m.irq.base
  mtvec   : m.irq.base.mtvec = TRAP_HANDLER_PC
  x0      : m.irq.base.regs 0#5 = 0#64
  running : m.irq.base.halted = false ∧ m.irq.base.trapped = false
  rom     : RomLoaded m.irq.base.mem
  pt      : ∀ a, inPtPages a = true → m.irq.base.mem a = cleanPtMem a
  canary  : m.irq.base.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8
  k1      : readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1
  k2      : readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2
  mb      : MailboxOk m.irq.base.mem
  mie     : m.irq.mie = if d = .A then 0x80#64 else 0#64
  soft    : m.irq.soft = 0#64
  msip    : m.msip = 0#1
  offset  : m.offset = 0#64

/-- Machine is about to execute a user instruction of domain `d`. -/
structure PreemptUserState (d : Dom) (m : ClintState) : Prop extends PreemptKernelOk d m where
  priv    : m.irq.base.privMode = PRIV_U
  mstatus : m.irq.base.mstatus = 0x0000000A00000080#64

/-- Machine has just entered `TRAP_HANDLER_PC` from domain `d` (either timer IRQ in A or user exception). -/
structure PreemptTrapState (d : Dom) (m : ClintState) : Prop extends PreemptKernelOk d m where
  pc      : m.irq.base.pc = TRAP_HANDLER_PC
  priv    : m.irq.base.privMode = PRIV_M
  mstatus : m.irq.base.mstatus = 0x0000000A00000000#64
  cause   : (d = .A ∧ m.irq.base.mcause = CAUSE_MTI) ∨ m.irq.base.mcause ∈ userCauses
  tval    : m.irq.base.mcause = CAUSE_ECALL_U → m.irq.base.mtval = 0#64

/-! ### Address & tag helpers -/

theorem tagOf_lt_P61 (x : BitVec 64) : BitVec.ult (tagOf x) P61_BV = true := by
  have hEx := PhysProofOS.Isolation.mac_exact x
  unfold tagOf
  simp only [BitVec.ult, P61_BV]
  rw [hEx]
  exact decide_eq_true (Nat.mod_lt _ (by decide))

theorem tagOf_ne_sentinel (x : BitVec 64) : tagOf x ≠ SENTINEL_TAG := by
  intro e
  have h := tagOf_lt_P61 x
  rw [e] at h; revert h; decide

private theorem inPtPages_iff (a : BitVec 64) :
    inPtPages a = true ↔ 0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000DFFF := by
  unfold inPtPages; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]

private theorem inMailbox_iff (a : BitVec 64) :
    inMailbox a = true ↔ 0x80001040 ≤ a.toNat ∧ a.toNat ≤ 0x8000104F := by
  unfold inMailbox; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]

private theorem inRomBytes_iff (a : BitVec 64) :
    inRomBytes a = true ↔ 0x80000000 ≤ a.toNat ∧ a.toNat < 0x8000044C := by
  unfold inRomBytes; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]

private theorem own_nat (d : Dom) (a : BitVec 64) : d.own a = true ↔
    match d with
    | .A => 0x80002000 ≤ a.toNat ∧ a.toNat ≤ 0x80003FFF
    | .B => 0x80004000 ≤ a.toNat ∧ a.toNat ≤ 0x80005FFF := by
  cases d <;>
    simp only [Dom.own, Dom.code, Dom.data, inDomACode, inDomAData, inDomBCode, inDomBData,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] <;> omega

private theorem data_nat (d : Dom) (a : BitVec 64) : d.data a = true ↔
    match d with
    | .A => 0x80003000 ≤ a.toNat ∧ a.toNat ≤ 0x80003FFF
    | .B => 0x80005000 ≤ a.toNat ∧ a.toNat ≤ 0x80005FFF := by
  cases d <;>
    simp only [Dom.data, inDomAData, inDomBData, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] <;> omega

private theorem code_nat (d : Dom) (a : BitVec 64) : d.code a = true ↔
    match d with
    | .A => 0x80002000 ≤ a.toNat ∧ a.toNat ≤ 0x80002FFF
    | .B => 0x80004000 ≤ a.toNat ∧ a.toNat ≤ 0x80004FFF := by
  cases d <;>
    simp only [Dom.code, inDomACode, inDomBCode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] <;> omega

private theorem inVaultFixed_iff (a : BitVec 64) :
    inVaultFixed a = true ↔
      a.toNat = 0x80001000 ∨ (0x80001020 ≤ a.toNat ∧ a.toNat < 0x80001030) := by
  unfold inVaultFixed STAGE3_VAULT_CANARY_ADDR STAGE3_VAULT_K1_ADDR STAGE3_VAULT_K2_ADDR
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat, ← BitVec.toNat_inj]
  omega

private theorem data_disjoint_visible (d : Dom) {a : BitVec 64} (h : visibleToKernel a = true) : d.data a = false := by
  unfold visibleToKernel at h
  simp only [Bool.or_eq_true, inRomBytes_iff, inPtPages_iff, inVaultFixed_iff, inMailbox_iff] at h
  rw [← Bool.not_eq_true, data_nat]
  cases d <;> dsimp only <;> omega

private theorem data_disjoint_other (d : Dom) {a : BitVec 64} (h : d.other.own a = true) : d.data a = false := by
  rw [← Bool.not_eq_true, data_nat]; rw [own_nat] at h
  cases d <;> dsimp only [Dom.other] at h ⊢ <;> omega

private theorem data_disjoint_code (d e : Dom) {a : BitVec 64} (h : e.code a = true) : d.data a = false := by
  rw [← Bool.not_eq_true, data_nat]; rw [code_nat] at h
  cases d <;> cases e <;> dsimp only at h ⊢ <;> omega

private theorem data_disjoint_unused (d : Dom) {a : BitVec 64} (h : inUnusedDram a = true) : d.data a = false := by
  unfold inUnusedDram at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Dom.own] at h
  cases d
  · exact h.2.1.1.2
  · exact h.2.1.2.2

private theorem mailbox_disjoint_nonMb {a : BitVec 64}
    (h : Dom.A.own a = true ∨ Dom.B.own a = true ∨ inRomBytes a = true ∨ inPtPages a = true ∨
         inVaultFixed a = true ∨ inUnusedDram a = true) : inMailbox a = false := by
  rw [← Bool.not_eq_true, inMailbox_iff]
  rcases h with h | h | h | h | h | h
  · rw [own_nat] at h; dsimp only at h; omega
  · rw [own_nat] at h; dsimp only at h; omega
  · rw [inRomBytes_iff] at h; omega
  · rw [inPtPages_iff] at h; omega
  · rw [inVaultFixed_iff] at h; omega
  · unfold inUnusedDram visibleToKernel at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
    intro hm; have := (inMailbox_iff a).mpr hm; rw [h.2.2.2] at this; cases this

private theorem own_not_hidden (d : Dom) {a : BitVec 64} (h : d.own a = true) : hiddenFor d a = false := by
  unfold hiddenFor; rw [h]; rfl

private theorem visible_not_hidden (d : Dom) {a : BitVec 64} (h : visibleToKernel a = true) : hiddenFor d a = false := by
  unfold hiddenFor; rw [h, Bool.or_true]; rfl

private theorem own_inDram (d : Dom) {a : BitVec 64} (h : d.own a = true) : inDram a = true := by
  rw [own_nat] at h
  show (0x80000000#64 ≤ a && a < 0x80010000#64) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
  cases d <;> dsimp only at h <;> omega

private theorem readU64_congr {m n : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : ∀ j, j < 8 → m (a + BitVec.ofNat 64 j) = n (a + BitVec.ofNat 64 j)) :
    readU64 m a = readU64 n a := by
  have h0 := h 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU64
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem readU32_congr {m n : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : ∀ j, j < 4 → m (a + BitVec.ofNat 64 j) = n (a + BitVec.ofNat 64 j)) :
    readU32 m a = readU32 n a := by
  have h0 := h 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU32; rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem readU16_congr {m n : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : ∀ j, j < 2 → m (a + BitVec.ofNat 64 j) = n (a + BitVec.ofNat 64 j)) :
    readU16 m a = readU16 n a := by
  have h0 := h 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU16; rw [h0, h 1 (by decide)]

/-! ### `bootInitMem` exact properties (zero unused-RAM assumption) -/

private theorem writeByte_other {m : BitVec 64 → BitVec 8} {x a : BitVec 64} (hne : a ≠ x) (v : BitVec 8) :
    writeByte m x v a = m a := by
  unfold writeByte; rw [beq_false_of_ne hne]; rfl

private theorem writeU64_disj {m : BitVec 64 → BitVec 8} {x a : BitVec 64}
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

theorem bootInitMem_pt (mem : BitVec 64 → BitVec 8) {a : BitVec 64} (ha : inPtPages a = true) :
    bootInitMem mem a = cleanPtMem a := by
  have hPt := (inPtPages_iff a).mp ha
  have hOut : ∀ (m : BitVec 64 → BitVec 8) (x : BitVec 64) (v : BitVec 64),
      x.toNat + 8 ≤ 0x80008000 → writeU64 m x v a = m a := fun m x v hx =>
    writeU64_disj (.inr (by omega)) (by omega) v
  unfold bootInitMem bootVaultMem bootPtBMem bootPtAMem cleanPtMem
  rw [hOut _ STAGE3_IPC_TAG_ADDR _ (by decide), hOut _ STAGE3_IPC_MSG_ADDR _ (by decide),
      hOut _ STAGE3_VAULT_K2_ADDR _ (by decide), hOut _ STAGE3_VAULT_K1_ADDR _ (by decide),
      writeByte_other (fun e => by subst e; unfold STAGE3_VAULT_CANARY_ADDR at hPt; simp only [BitVec.toNat_ofNat] at hPt; omega)]
  have hBase : ∀ b, inPtPages b = true → zeroPtRange mem b = (fun _ => 0#8) b := fun b hb => by
    unfold zeroPtRange; rw [hb]; rfl
  have hWr : ∀ (m1 m2 : BitVec 64 → BitVec 8) (x v : BitVec 64),
      (∀ b, inPtPages b = true → m1 b = m2 b) →
      ∀ b, inPtPages b = true → writeU64 m1 x v b = writeU64 m2 x v b := fun m1 m2 x v hm b hb => by
    unfold writeU64 writeByte
    repeat' (split; · rfl)
    exact hm b hb
  exact hWr _ _ _ _ (hWr _ _ _ _ (hWr _ _ _ _ (hWr _ _ _ _ (hWr _ _ _ _ (hWr _ _ _ _
    (hWr _ _ _ _ (hWr _ _ _ _ (hWr _ _ _ _ hBase)))))))) a ha

theorem bootInitMem_rom (mem : BitVec 64 → BitVec 8) (hRom : RomLoaded mem) :
    RomLoaded (bootInitMem mem) := by
  intro i hi
  have hb : ∀ j, j < 4 → 0x80000000 ≤ (pcOf i + BitVec.ofNat 64 j).toNat ∧
      (pcOf i + BitVec.ofNat 64 j).toNat < 0x8000044C := fun j hj => by
    unfold pcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hEq : ∀ j, j < 4 → bootInitMem mem (pcOf i + BitVec.ofNat 64 j) = mem (pcOf i + BitVec.ofNat 64 j) := by
    intro j hj
    have h := hb j hj
    generalize (pcOf i + BitVec.ofNat 64 j) = a at h ⊢
    have h1 : inPtPages a = false := by rw [← Bool.not_eq_true, inPtPages_iff]; omega
    unfold bootInitMem bootVaultMem bootPtBMem bootPtAMem; dsimp only
    have hD : ∀ (m : BitVec 64 → BitVec 8) (x v : BitVec 64),
        a.toNat < x.toNat → x.toNat + 8 < 2 ^ 64 → writeU64 m x v a = m a :=
      fun m x v hlt hlt2 => writeU64_disj (.inl hlt) hlt2 v
    have hLt : ∀ x : BitVec 64,
        (x = STAGE3_IPC_TAG_ADDR ∨ x = STAGE3_IPC_MSG_ADDR ∨ x = STAGE3_VAULT_K2_ADDR ∨ x = STAGE3_VAULT_K1_ADDR ∨
         x = DOMB_L0_ADDR + 8#64 ∨ x = DOMB_L0_ADDR + 40#64 ∨ x = DOMB_L0_ADDR + 32#64 ∨ x = DOMB_L1_ADDR ∨ x = DOMB_L2_ADDR ∨
         x = 0x8000A018#64 ∨ x = 0x8000A010#64 ∨ x = 0x80009000#64 ∨ x = 0x80008000#64) →
        a.toNat < x.toNat ∧ x.toNat + 8 < 2 ^ 64 := by
      intro x hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [STAGE3_IPC_TAG_ADDR, STAGE3_IPC_MSG_ADDR, STAGE3_VAULT_K2_ADDR, STAGE3_VAULT_K1_ADDR,
          DOMB_L0_ADDR, DOMB_L1_ADDR, DOMB_L2_ADDR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    rw [hD _ _ _ (hLt _ (by simp)).1 (hLt _ (by simp)).2,
        hD _ _ _ (hLt _ (by simp)).1 (hLt _ (by simp)).2,
        hD _ _ _ (hLt _ (by simp)).1 (hLt _ (by simp)).2,
        hD _ _ _ (hLt _ (by simp)).1 (hLt _ (by simp)).2,
        writeByte_other (fun e => by subst e; unfold STAGE3_VAULT_CANARY_ADDR at h; simp only [BitVec.toNat_ofNat] at h; omega),
        hD _ _ _ (hLt _ (by simp)).1 (hLt _ (by simp)).2,
        hD _ _ _ (hLt _ (by simp)).1 (hLt _ (by simp)).2,
        hD _ _ _ (hLt _ (by simp)).1 (hLt _ (by simp)).2,
        hD _ _ _ (hLt _ (by simp)).1 (hLt _ (by simp)).2,
        hD _ _ _ (hLt _ (by simp)).1 (hLt _ (by simp)).2,
        hD _ _ _ (hLt _ (by simp)).1 (hLt _ (by simp)).2,
        hD _ _ _ (hLt _ (by simp)).1 (hLt _ (by simp)).2,
        hD _ _ _ (hLt _ (by simp)).1 (hLt _ (by simp)).2,
        hD _ _ _ (hLt _ (by simp)).1 (hLt _ (by simp)).2]
    unfold zeroPtRange; rw [h1]; rfl
  exact (readU32_congr hEq).trans (hRom i hi)

theorem bootInitMem_vault (mem : BitVec 64 → BitVec 8) :
    bootInitMem mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
    readU64 (bootInitMem mem) STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1 ∧
    readU64 (bootInitMem mem) STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2 ∧
    readU64 (bootInitMem mem) STAGE3_IPC_MSG_ADDR = 0#64 ∧
    readU64 (bootInitMem mem) STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
  unfold bootInitMem bootVaultMem bootPtBMem bootPtAMem
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [writeU64_disj (.inl (by decide)) (by decide), writeU64_disj (.inl (by decide)) (by decide),
        writeU64_disj (.inl (by decide)) (by decide), writeU64_disj (.inl (by decide)) (by decide)]
    unfold writeByte; simp
  · rw [Isolation.readU64_off (by decide) (by decide) (by decide),
        Isolation.readU64_off (by decide) (by decide) (by decide),
        Isolation.readU64_off (by decide) (by decide) (by decide), Isolation.readU64_on]
  · rw [Isolation.readU64_off (by decide) (by decide) (by decide),
        Isolation.readU64_off (by decide) (by decide) (by decide), Isolation.readU64_on]
  · rw [Isolation.readU64_off (by decide) (by decide) (by decide), Isolation.readU64_on]
  · exact Isolation.readU64_on _ _ _

theorem bootInitMem_outside (mem : BitVec 64 → BitVec 8) {a : BitVec 64}
    (h1 : inPtPages a = false) (h2 : inVaultFixed a = false) (h3 : inMailbox a = false) :
    bootInitMem mem a = mem a := by
  have hp : ¬ (0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000DFFF) := by rw [← inPtPages_iff, h1]; decide
  have hv : ¬ (a.toNat = 0x80001000 ∨ (0x80001020 ≤ a.toNat ∧ a.toNat < 0x80001030)) := by
    rw [← inVaultFixed_iff, h2]; decide
  have hm : ¬ (0x80001040 ≤ a.toNat ∧ a.toNat ≤ 0x8000104F) := by rw [← inMailbox_iff, h3]; decide
  unfold bootInitMem bootVaultMem bootPtBMem bootPtAMem; dsimp only
  have hD : ∀ (m : BitVec 64 → BitVec 8) (x v : BitVec 64),
      (a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat) → x.toNat + 8 < 2 ^ 64 → writeU64 m x v a = m a :=
    fun m x v h1 h2 => writeU64_disj h1 h2 v
  have hNo : ∀ x : BitVec 64,
      (x = STAGE3_IPC_TAG_ADDR ∨ x = STAGE3_IPC_MSG_ADDR ∨ x = STAGE3_VAULT_K2_ADDR ∨ x = STAGE3_VAULT_K1_ADDR ∨
       x = DOMB_L0_ADDR + 8#64 ∨ x = DOMB_L0_ADDR + 40#64 ∨ x = DOMB_L0_ADDR + 32#64 ∨ x = DOMB_L1_ADDR ∨ x = DOMB_L2_ADDR ∨
       x = 0x8000A018#64 ∨ x = 0x8000A010#64 ∨ x = 0x80009000#64 ∨ x = 0x80008000#64) →
      (a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat) ∧ x.toNat + 8 < 2 ^ 64 := by
    intro x hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [STAGE3_IPC_TAG_ADDR, STAGE3_IPC_MSG_ADDR, STAGE3_VAULT_K2_ADDR, STAGE3_VAULT_K1_ADDR,
        DOMB_L0_ADDR, DOMB_L1_ADDR, DOMB_L2_ADDR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  rw [hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      writeByte_other (fun e => by subst e; exact hv (.inl rfl)),
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2]
  unfold zeroPtRange; rw [h1]; rfl

/-! ### Shadow-state MMU bridge (reuses `IsolationMmu` with zero unused-RAM assumption) -/

private def rawWalkName : Lean.Name :=
  .num (`_private ++ `PhysProofISA.Stage3Isa) 0 ++ `PhysProofISA.Stage3Isa.sv39RawWalk3
local macro "rawWalk" : term => return Lean.mkIdent rawWalkName
local macro "unfold_rawWalk" : tactic => do `(tactic| unfold $(Lean.mkIdent rawWalkName))

private def shadowState (st : Stage3State) : Stage3State :=
  { st with
      mtvec := 0x80000148#64
      regs := fun r => if r == 0#5 then 0#64 else st.regs r
      halted := false
      trapped := false
      mem := fun a => if inDram a && !Dom.A.own a && !Dom.B.own a && !Isolation.inMailbox a then
        Isolation.bootMem a else st.mem a }

private theorem cleanPtMem_readU64_eq_bootMem {a : BitVec 64}
    (ha : a.toNat % 8 = 0) (h1 : 0x80008000 ≤ a.toNat) (h2 : a.toNat ≤ 0x8000DFF8) :
    readU64 cleanPtMem a = readU64 Isolation.bootMem a := by
  have hNe : ∀ x : BitVec 64, x.toNat < 0x80008000 → a ≠ x := fun x hx e => by subst e; omega
  have hResetZero : readU64 Isolation.resetMem a = 0#64 := by
    have hByte : ∀ j, j < 8 → Isolation.resetMem (a + BitVec.ofNat 64 j) = 0#8 := fun j hj => by
      have hNat : 0x80008000 ≤ (a + BitVec.ofNat 64 j).toNat := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hNone : ∀ (b : BitVec 64) (l : List (BitVec 32)), b.toNat ≤ 0x80004000 → l.length ≤ 214 →
          loadWordListByte b l (a + BitVec.ofNat 64 j) = none := fun b l hb hl => by
        unfold loadWordListByte; split; · rfl
        have hd : (a + BitVec.ofNat 64 j - b).toNat = (a + BitVec.ofNat 64 j).toNat - b.toNat :=
          BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
        dsimp only; rw [hd, List.getElem?_eq_none (by omega)]
      unfold Isolation.resetMem initStage3Mem
      rw [hNone MROM_BASE _ (by decide) (by rw [show bootStage3SuperoptRom.length = 214 from rfl]; exact Nat.le_refl _),
          hNone DOMA_CODE_BASE [] (by decide) (by decide), hNone DOMB_CODE_BASE [] (by decide) (by decide)]
    exact (readU64_congr (n := fun _ => 0#8) hByte).trans (by unfold readU64; exact show (0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ 0#8 : BitVec 64) = 0#64 by decide)
  have hCan : readU64 (writeByte Isolation.resetMem STAGE3_VAULT_CANARY_ADDR 0xA5#8) a = 0#64 := by
    have hByte : ∀ j, j < 8 → writeByte Isolation.resetMem STAGE3_VAULT_CANARY_ADDR 0xA5#8 (a + BitVec.ofNat 64 j) =
        Isolation.resetMem (a + BitVec.ofNat 64 j) := fun j hj =>
      writeByte_other (fun e => by have := congrArg BitVec.toNat e; unfold STAGE3_VAULT_CANARY_ADDR at this; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; simp only [BitVec.toNat_ofNat] at this; omega) _
    exact (readU64_congr hByte).trans hResetZero
  have hRd : ∀ (m : BitVec 64 → BitVec 8) (x v : BitVec 64), x.toNat % 8 = 0 →
      readU64 (writeU64 m x v) a = if a = x then v else readU64 m a := fun m x v hx => by
    split
    · next e => subst e; exact Isolation.readU64_on m a v
    · next e => exact Isolation.readU64_off ha hx e m v
  unfold cleanPtMem Isolation.bootMem
  repeat rw [hRd _ _ _ (by decide)]
  rw [hCan]; simp only [hNe STAGE3_VAULT_K2_ADDR (by decide), hNe STAGE3_VAULT_K1_ADDR (by decide), ↓reduceIte]
  show (if a = DOMB_L0_ADDR + 8#64 then PTE_DOMB_ADV_VAULT
        else if a = DOMB_L0_ADDR + 40#64 then PTE_DOMB_DATA
        else if a = DOMB_L0_ADDR + 32#64 then PTE_DOMB_CODE else _) =
       (if a = DOMB_L0_ADDR + 40#64 then PTE_DOMB_DATA
        else if a = DOMB_L0_ADDR + 32#64 then PTE_DOMB_CODE
        else if a = DOMB_L0_ADDR + 8#64 then PTE_DOMB_ADV_VAULT else _)
  by_cases h8 : a = DOMB_L0_ADDR + 8#64
  · subst h8; decide
  · by_cases h32 : a = DOMB_L0_ADDR + 32#64
    · subst h32; decide
    · by_cases h40 : a = DOMB_L0_ADDR + 40#64
      · subst h40; decide
      · simp only [h8, h32, h40, ↓reduceIte]; rw [show readU64 (fun _ => 0#8) a = 0#64 by unfold readU64; exact show (0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ 0#8 : BitVec 64) = 0#64 by decide]

private theorem shadow_userState {d : Dom} {st : Stage3State} (hSatp : st.satp = d.satp)
    (hPmp : stage3PmpActive st) (hPriv : st.privMode = PRIV_U) (hMs : st.mstatus = 0x0000000A00000080#64) :
    Isolation.UserState d (shadowState st) :=
  { satp := hSatp, pmp := hPmp, mtvec := rfl, x0 := rfl, running := ⟨rfl, rfl⟩
    mem := fun a h1 h2 h3 h4 => by unfold shadowState; dsimp only; rw [h1, h2, h3, h4]; rfl
    priv := hPriv, mstatus := hMs }

private theorem cleanPtMem_l2 (d : Dom) (v : BitVec 9) :
    readU64 cleanPtMem ((if d = .A then 0x80008000#64 else 0x8000B000#64) + (v.zeroExtend 64 <<< 3)) =
      if v == 0#9 then (if d = .A then PTE_DOMA_L2 else PTE_DOMB_L2) else 0#64 := by
  have hKey : ∀ d : Dom, ∀ i : Fin 512,
      readU64 cleanPtMem ((if d = .A then 0x80008000#64 else 0x8000B000#64) + (((BitVec.ofFin i : BitVec 9).zeroExtend 64) <<< 3)) =
        if (BitVec.ofFin i : BitVec 9) == 0#9 then (if d = .A then PTE_DOMA_L2 else PTE_DOMB_L2) else 0#64 := by
    intro d; cases d <;> decide +kernel
  have hOf : BitVec.ofFin v.toFin = v := BitVec.ofFin_toFin v
  have hk := hKey d v.toFin; rw [hOf] at hk; exact hk

private theorem cleanPtMem_l1 (d : Dom) (v : BitVec 9) :
    readU64 cleanPtMem ((if d = .A then 0x80009000#64 else 0x8000C000#64) + (v.zeroExtend 64 <<< 3)) =
      if v == 0#9 then (if d = .A then PTE_DOMA_L1 else PTE_DOMB_L1) else 0#64 := by
  have hKey : ∀ d : Dom, ∀ i : Fin 512,
      readU64 cleanPtMem ((if d = .A then 0x80009000#64 else 0x8000C000#64) + (((BitVec.ofFin i : BitVec 9).zeroExtend 64) <<< 3)) =
        if (BitVec.ofFin i : BitVec 9) == 0#9 then (if d = .A then PTE_DOMA_L1 else PTE_DOMB_L1) else 0#64 := by
    intro d; cases d <;> decide +kernel
  have hOf : BitVec.ofFin v.toFin = v := BitVec.ofFin_toFin v
  have hk := hKey d v.toFin; rw [hOf] at hk; exact hk

private theorem translate_shadow {d : Dom} {st : Stage3State} (hSatp : st.satp = d.satp)
    (_hPmp : stage3PmpActive st) (hPriv : st.privMode = PRIV_U) (hMs : st.mstatus = 0x0000000A00000080#64)
    (hPt : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a)
    (va : BitVec 64) (w : Nat) (acc : MemAccess) :
    translateStage3 st va w acc = translateStage3 (shadowState st) va w acc := by
  have hRdPt : ∀ (base : BitVec 64) (v : BitVec 9),
      (base = 0x80008000#64 ∨ base = 0x80009000#64 ∨ base = 0x8000A000#64 ∨
       base = 0x8000B000#64 ∨ base = 0x8000C000#64 ∨ base = 0x8000D000#64) →
      readU64 st.mem (base + (v.zeroExtend 64 <<< 3)) =
        readU64 (shadowState st).mem (base + (v.zeroExtend 64 <<< 3)) := by
    intro base v hb
    have hSlot : 0x80008000 ≤ (base + (v.zeroExtend 64 <<< 3)).toNat ∧
        (base + (v.zeroExtend 64 <<< 3)).toNat ≤ 0x8000DFF8 ∧
        (base + (v.zeroExtend 64 <<< 3)).toNat % 8 = 0 := by
      have hv := v.isLt
      have hB : 0x80008000 ≤ base.toNat ∧ base.toNat ≤ 0x8000D000 ∧ base.toNat % 8 = 0 := by
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft,
          show (v.zeroExtend 64).toNat = v.toNat % 2 ^ 64 from BitVec.toNat_setWidth 64 v, Nat.shiftLeft_eq]
      omega
    have hBytePt : ∀ j, j < 8 → inPtPages (base + (v.zeroExtend 64 <<< 3) + BitVec.ofNat 64 j) = true := fun j hj => by
      rw [inPtPages_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hS1 : readU64 st.mem (base + (v.zeroExtend 64 <<< 3)) = readU64 cleanPtMem (base + (v.zeroExtend 64 <<< 3)) :=
      readU64_congr fun j hj => hPt _ (hBytePt j hj)
    have hS2 : readU64 (shadowState st).mem (base + (v.zeroExtend 64 <<< 3)) =
        readU64 Isolation.bootMem (base + (v.zeroExtend 64 <<< 3)) :=
      readU64_congr fun j hj => by
        have hP := (inPtPages_iff _).mp (hBytePt j hj)
        unfold shadowState; dsimp only
        have hCond : (inDram (base + (v.zeroExtend 64 <<< 3) + BitVec.ofNat 64 j) &&
            !Dom.A.own (base + (v.zeroExtend 64 <<< 3) + BitVec.ofNat 64 j) &&
            !Dom.B.own (base + (v.zeroExtend 64 <<< 3) + BitVec.ofNat 64 j) &&
            !Isolation.inMailbox (base + (v.zeroExtend 64 <<< 3) + BitVec.ofNat 64 j)) = true := by
          generalize (base + (v.zeroExtend 64 <<< 3) + BitVec.ofNat 64 j) = x at hP ⊢
          simp only [inDram, DRAM_BASE, DRAM_SIZE, RESET_PC, Dom.own, Dom.code, Dom.data,
            inDomACode, inDomAData, inDomBCode, inDomBData, Isolation.inMailbox,
            Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
            decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [hCond]; rfl
    rw [hS1, hS2]
    exact cleanPtMem_readU64_eq_bootMem hSlot.2.2 hSlot.1 hSlot.2.1
  have hWalk : rawWalk st va acc = rawWalk (shadowState st) va acc := by
    have hPmpEq : ∀ p a w m, pmpAllow8Range st p a w m = pmpAllow8Range (shadowState st) p a w m :=
      fun _ _ _ _ => rfl
    unfold_rawWalk
    have hS_priv : (shadowState st).privMode = PRIV_U := hPriv
    have hS_satp : (shadowState st).satp = d.satp := hSatp
    have hS_ms : (shadowState st).mstatus = 0x0000000A00000080#64 := hMs
    have hMode : satpMode d.satp = SATP_MODE_SV39 := by cases d <;> decide
    have hL2 : (satpPpn d.satp).zeroExtend 64 <<< 12 = if d = .A then 0x80008000#64 else 0x8000B000#64 := by
      cases d <;> decide
    rw [hPriv, hSatp, hS_priv, hS_satp, hMode, hL2]
    have hIfF : ∀ {α : Type} (a b : α), (if false = true then a else b) = b := fun _ _ => rfl
    rw [show (PRIV_U == PRIV_M || SATP_MODE_SV39 == SATP_MODE_BARE) = false by decide,
        show (SATP_MODE_SV39 != SATP_MODE_SV39) = false by decide,
        hIfF, hIfF, hIfF, hIfF]
    by_cases hCan : (!isCanonicalSv39 va) = true
    · simp only [hCan, ↓reduceIte]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hCan), ite_eq_right_iff.mpr (fun h => absurd h hCan)]
    have hR2 : readU64 st.mem ((if d = .A then 0x80008000#64 else 0x8000B000#64) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)) =
        readU64 (shadowState st).mem ((if d = .A then 0x80008000#64 else 0x8000B000#64) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)) := by
      cases d
      · exact hRdPt _ _ (.inl rfl)
      · exact hRdPt _ _ (.inr (.inr (.inr (.inl rfl))))
    dsimp only
    rw [hPmpEq]
    by_cases hP2 : (!(pmpAllow8Range (shadowState st) PRIV_S ((if d = .A then 0x80008000#64 else 0x8000B000#64) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)) 8 PMP_R && inDramRange ((if d = .A then 0x80008000#64 else 0x8000B000#64) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)) 8)) = true
    · simp only [hP2, ↓reduceIte]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hP2), ite_eq_right_iff.mpr (fun h => absurd h hP2)]
    rw [hR2]
    -- Check L2 PTE value
    have hPte2 := cleanPtMem_l2 d (va.extractLsb' 30 9)
    have hPte2S : readU64 (shadowState st).mem ((if d = .A then 0x80008000#64 else 0x8000B000#64) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)) =
        if va.extractLsb' 30 9 == 0#9 then (if d = .A then PTE_DOMA_L2 else PTE_DOMB_L2) else 0#64 := by
      rw [← hR2]
      have hB : ∀ j, j < 8 → inPtPages ((if d = .A then 0x80008000#64 else 0x8000B000#64) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3) + BitVec.ofNat 64 j) = true := fun j hj => by
        rw [inPtPages_iff, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
            show ((va.extractLsb' 30 9).zeroExtend 64).toNat = (va.extractLsb' 30 9).toNat % 2 ^ 64 from BitVec.toNat_setWidth 64 _, Nat.shiftLeft_eq]
        have := (va.extractLsb' 30 9).isLt; cases d <;> simp only [↓reduceIte, show (Dom.B = Dom.A) = False by decide, BitVec.toNat_ofNat] <;> omega
      exact (readU64_congr fun j hj => hPt _ (hB j hj)).trans hPte2
    rw [hPte2S]
    cases va.extractLsb' 30 9 == 0#9
    · have hV0 : (!pteValid 0#64 || pteReserved 0#64) = true := by decide
      simp only [Bool.false_eq_true, ↓reduceIte, hV0]
    · have hL1 : (ptePpn (if d = .A then PTE_DOMA_L2 else PTE_DOMB_L2)).zeroExtend 64 <<< 12 =
          if d = .A then 0x80009000#64 else 0x8000C000#64 := by cases d <;> decide
      have hV2 : (!pteValid (if d = .A then PTE_DOMA_L2 else PTE_DOMB_L2) || pteReserved (if d = .A then PTE_DOMA_L2 else PTE_DOMB_L2)) = false := by cases d <;> decide
      have hLf2 : pteIsLeaf (if d = .A then PTE_DOMA_L2 else PTE_DOMB_L2) = false := by cases d <;> decide
      simp only [↓reduceIte, hV2, hLf2, Bool.false_eq_true, hL1]
      rw [hPmpEq]
      refine (fun {c : Bool} {a b1 b2 : TransResult} (h : b1 = b2) => by rw [h] : ∀ {c : Bool} {a b1 b2 : TransResult}, b1 = b2 → (if c = true then a else b1) = (if c = true then a else b2)) ?_
      have hR1 : readU64 st.mem ((if d = .A then 0x80009000#64 else 0x8000C000#64) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3)) =
          readU64 (shadowState st).mem ((if d = .A then 0x80009000#64 else 0x8000C000#64) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3)) := by
        cases d
        · exact hRdPt _ _ (.inr (.inl rfl))
        · exact hRdPt _ _ (.inr (.inr (.inr (.inr (.inl rfl)))))
      rw [hR1]
      have hPte1 := cleanPtMem_l1 d (va.extractLsb' 21 9)
      have hPte1S : readU64 (shadowState st).mem ((if d = .A then 0x80009000#64 else 0x8000C000#64) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3)) =
          if va.extractLsb' 21 9 == 0#9 then (if d = .A then PTE_DOMA_L1 else PTE_DOMB_L1) else 0#64 := by
        rw [← hR1]
        have hB : ∀ j, j < 8 → inPtPages ((if d = .A then 0x80009000#64 else 0x8000C000#64) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3) + BitVec.ofNat 64 j) = true := fun j hj => by
          rw [inPtPages_iff, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
              show ((va.extractLsb' 21 9).zeroExtend 64).toNat = (va.extractLsb' 21 9).toNat % 2 ^ 64 from BitVec.toNat_setWidth 64 _, Nat.shiftLeft_eq]
          have := (va.extractLsb' 21 9).isLt; cases d <;> simp only [↓reduceIte, show (Dom.B = Dom.A) = False by decide, BitVec.toNat_ofNat] <;> omega
        exact (readU64_congr fun j hj => hPt _ (hB j hj)).trans hPte1
      rw [hPte1S]
      cases va.extractLsb' 21 9 == 0#9
      · have hV0 : (!pteValid 0#64 || pteReserved 0#64) = true := by decide
        simp only [Bool.false_eq_true, ↓reduceIte, hV0]
      · have hL0 : (ptePpn (if d = .A then PTE_DOMA_L1 else PTE_DOMB_L1)).zeroExtend 64 <<< 12 =
            if d = .A then 0x8000A000#64 else 0x8000D000#64 := by cases d <;> decide
        have hV1 : (!pteValid (if d = .A then PTE_DOMA_L1 else PTE_DOMB_L1) || pteReserved (if d = .A then PTE_DOMA_L1 else PTE_DOMB_L1)) = false := by cases d <;> decide
        have hLf1 : pteIsLeaf (if d = .A then PTE_DOMA_L1 else PTE_DOMB_L1) = false := by cases d <;> decide
        simp only [↓reduceIte, hV1, hLf1, Bool.false_eq_true, hL0]
        rw [hPmpEq]
        refine (fun {c : Bool} {a b1 b2 : TransResult} (h : b1 = b2) => by rw [h] : ∀ {c : Bool} {a b1 b2 : TransResult}, b1 = b2 → (if c = true then a else b1) = (if c = true then a else b2)) ?_
        have hR0 : readU64 st.mem ((if d = .A then 0x8000A000#64 else 0x8000D000#64) + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3)) =
            readU64 (shadowState st).mem ((if d = .A then 0x8000A000#64 else 0x8000D000#64) + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3)) := by
          cases d
          · exact hRdPt _ _ (.inr (.inr (.inl rfl)))
          · exact hRdPt _ _ (.inr (.inr (.inr (.inr (.inr rfl)))))
        rw [hR0, hMs, hS_ms]
  show (match rawWalk st va acc with | .ok pa => _ | .pageFault => _ | .accessFault => _ | .misaligned => _) =
       (match rawWalk (shadowState st) va acc with | .ok pa => _ | .pageFault => _ | .accessFault => _ | .misaligned => _)
  rw [hWalk]; rfl

/-- Reset-clean Sv39 translation containment: holds for arbitrary unused RAM. -/
theorem preempt_translate_user {d : Dom} {st : Stage3State} (hSatp : st.satp = d.satp)
    (hPmp : stage3PmpActive st) (hPriv : st.privMode = PRIV_U) (hMs : st.mstatus = 0x0000000A00000080#64)
    (hPt : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a)
    (va : BitVec 64) (w : Nat) (acc : MemAccess) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) {pa : BitVec 64}
    (e : translateStage3 st va w acc = .ok pa) :
    (∀ i, i < w → d.own (pa + BitVec.ofNat 64 i) = true) ∧
    (acc = .write → ∀ i, i < w → d.data (pa + BitVec.ofNat 64 i) = true) ∧
    inDramRange pa w = true := by
  rw [translate_shadow hSatp hPmp hPriv hMs hPt] at e
  exact Isolation.translate_user d (shadowState st) (shadow_userState hSatp hPmp hPriv hMs) va w acc hw e

/-- Reset-clean Sv39 translation determinism: depends ONLY on `cleanPtMem` and PMP. -/
theorem preempt_translate_same {d : Dom} {s t : Stage3State}
    (hs1 : s.satp = d.satp) (hs2 : stage3PmpActive s) (hs3 : s.privMode = PRIV_U) (hs4 : s.mstatus = 0x0000000A00000080#64)
    (hs5 : ∀ a, inPtPages a = true → s.mem a = cleanPtMem a)
    (ht1 : t.satp = d.satp) (ht2 : stage3PmpActive t) (ht3 : t.privMode = PRIV_U) (ht4 : t.mstatus = 0x0000000A00000080#64)
    (ht5 : ∀ a, inPtPages a = true → t.mem a = cleanPtMem a)
    (va : BitVec 64) (w : Nat) (acc : MemAccess) :
    translateStage3 s va w acc = translateStage3 t va w acc := by
  rw [translate_shadow hs1 hs2 hs3 hs4 hs5, translate_shadow ht1 ht2 ht3 ht4 ht5]
  exact Isolation.translate_same d _ _ (shadow_userState hs1 hs2 hs3 hs4) (shadow_userState ht1 ht2 ht3 ht4) va w acc

/-! ### User-mode `stepClint` containment and non-interference -/

private theorem umode_clintAccess_none {d : Dom} {m : ClintState} (h : PreemptUserState d m) :
    clintAccess m.irq.base = none := by
  unfold clintAccess
  cases fetchWord m.irq.base with
  | none => rfl
  | some w =>
    dsimp only
    cases hda : dataAccessOf m.irq.base (decodeStage3 w) with
    | none => rfl
    | some a =>
      have hw : a.width = 1 ∨ a.width = 2 ∨ a.width = 4 ∨ a.width = 8 := by
        cases hdec : decodeStage3 w with
        | base b => rw [hdec] at hda; cases b <;> simp only [dataAccessOf, Option.some.injEq, reduceCtorEq] at hda <;> (subst hda; simp)
        | _ => rw [hdec] at hda; simp only [dataAccessOf, reduceCtorEq] at hda
      have hDv : (bumpDataWalk (PhysProofISA.Stage3Clint.running m.irq.base)).dataView =
          bumpDataWalk (PhysProofISA.Stage3Clint.running m.irq.base) := by
        unfold Stage3State.dataView PhysProofISA.Stage3Clint.running bumpWalk bumpDataWalk
        split <;> split <;> rw [effectivePriv_of_mprv (by rw [h.mstatus]; decide)]
      have hB : ∃ c k, bumpDataWalk (PhysProofISA.Stage3Clint.running m.irq.base) =
          { m.irq.base with mcycle := c, mmuWalks := k } := by
        unfold PhysProofISA.Stage3Clint.running bumpWalk bumpDataWalk
        split <;> split <;> exact ⟨_, _, rfl⟩
      obtain ⟨c, k, hck⟩ := hB
      dsimp only
      rw [hDv, hck]
      cases ht : translateStage3 { m.irq.base with mcycle := c, mmuWalks := k } a.va a.width a.acc with
      | ok pa =>
        have hOwn := (preempt_translate_user h.satp h.pmp h.priv h.mstatus h.pt a.va a.width a.acc hw ht).1 0 (by omega)
        rw [BitVec.add_zero, own_nat] at hOwn
        have hGe : 0x80000000 ≤ pa.toNat := by cases d <;> dsimp only at hOwn <;> omega
        have hNc : clintAt pa a.width = none := by
          unfold clintAt
          have hne : ∀ x : BitVec 64, x.toNat < 0x80000000 → pa ≠ x := fun x hx e => by subst e; omega
          repeat' (first | split | rfl | exact absurd ‹_› (hne _ (by decide)))
        simp [hNc]
      | _ => rfl

private theorem umode_irqAccess_none {d : Dom} {m : ClintState} (h : PreemptUserState d m) :
    irqAccess m.irq.base = none := by
  unfold irqAccess
  cases fetchWord m.irq.base with
  | none => rfl
  | some w =>
    dsimp only
    cases csrAccessOf m.irq.base (decodeStage3 w) with
    | none => rfl
    | some a =>
      have hp : (m.irq.base.privMode == PRIV_M) = false := by rw [h.priv]; decide
      simp [hp]

private theorem umode_taken_B {m : ClintState} (h : PreemptUserState .B m) (i : Sample) :
    m.irq.taken (m.lines i) = none := by
  unfold IrqState.taken IrqState.pending
  rw [h.mie]; simp

private theorem umode_taken_A {m : ClintState} (h : PreemptUserState .A m) (i : Sample) :
    m.irq.taken (m.lines i) = if BitVec.ult i.tick m.mtimecmp then none else some 7#4 := by
  have hMtime : m.mtime i = i.tick := by unfold ClintState.mtime; rw [h.offset, BitVec.add_zero]
  have hLines : m.lines i = i.ext ++ BitVec.ofBool (!BitVec.ult i.tick m.mtimecmp) ++ 0#1 := by
    unfold ClintState.lines; rw [hMtime, h.msip]
  have hPend : m.irq.pending (m.lines i) = if BitVec.ult i.tick m.mtimecmp then 0#64 else 0x80#64 := by
    unfold IrqState.pending IrqState.mip
    rw [h.soft, BitVec.zero_or, h.mie, hLines]
    have hKey : ∀ (e : BitVec 1) (b : Bool),
        lineBits (e ++ BitVec.ofBool (!b) ++ 0#1) &&& 0x80#64 = if b then 0#64 else 0x80#64 := by
      decide
    exact hKey i.ext (BitVec.ult i.tick m.mtimecmp)
  unfold IrqState.taken irqOn
  rw [h.priv, h.mstatus, hPend]
  cases BitVec.ult i.tick m.mtimecmp <;> decide

private theorem enterIrq_mti_trap {m : ClintState} (h : PreemptUserState .A m) :
    PreemptTrapState .A { m with irq := { m.irq with base := enterIrq m.irq.base 7#4 } } := by
  unfold enterIrq
  have hMs : mstatusTrap m.irq.base.mstatus m.irq.base.privMode = 0x0000000A00000000#64 := by
    rw [h.mstatus, h.priv]; decide
  have hPc : irqHandler m.irq.base.mtvec 7#4 = TRAP_HANDLER_PC := by rw [h.mtvec]; decide
  have hCause : (1#1 ++ 0#59 ++ 7#4 : BitVec 64) = CAUSE_MTI := by decide
  exact {
    satp := h.satp, pmp := h.pmp, mtvec := h.mtvec, x0 := h.x0, running := h.running
    rom := h.rom, pt := h.pt, canary := h.canary, k1 := h.k1, k2 := h.k2, mb := h.mb
    mie := h.mie, soft := h.soft, msip := h.msip, offset := h.offset
    pc := hPc, priv := rfl, mstatus := hMs, cause := .inl ⟨rfl, hCause⟩
    tval := fun e => absurd (hCause.symm.trans e) (by decide) }

/-- One U-mode `stepStage3` preserves `PreemptKernelOk` and only writes inside `d.data`. -/
private theorem preempt_stepStage3_user {d : Dom} {m : ClintState} (h : PreemptUserState d m) :
    let st' := stepStage3 m.irq.base
    let m' := { m with irq := { m.irq with base := st' } }
    (PreemptUserState d m' ∨ PreemptTrapState d m') ∧
    (∀ a, d.data a = false → st'.mem a = m.irq.base.mem a) ∧
    st'.uartTx = m.irq.base.uartTx := by
  have mkMem : ∀ {st : Stage3State} (h0 : PreemptUserState d { m with irq := { m.irq with base := st } })
      {mem' : BitVec 64 → BitVec 8} (e : ∀ a, d.data a = false → mem' a = st.mem a) (p : BitVec 64),
      PreemptUserState d { m with irq := { m.irq with base := { st with mem := mem', pc := p } } } := by
    intro st h0 mem' e p
    have hEqVis : ∀ a, visibleToKernel a = true → mem' a = st.mem a := fun a ha => e a (data_disjoint_visible d ha)
    refine {
      satp := h0.satp, pmp := h0.pmp, mtvec := h0.mtvec, x0 := h0.x0, running := h0.running
      rom := fun i hi => (readU32_congr fun j hj => hEqVis _ (by
        unfold visibleToKernel; simp only [Bool.or_eq_true, inRomBytes_iff]; left; left; left
        unfold pcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans (h0.rom i hi)
      pt := fun a ha => (hEqVis a (by unfold visibleToKernel; simp [ha])).trans (h0.pt a ha)
      canary := (hEqVis _ (by decide)).trans h0.canary
      k1 := (readU64_congr fun j hj => hEqVis _ (by
        unfold visibleToKernel; rw [show inVaultFixed _ = true by
          rw [inVaultFixed_iff]; right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_VAULT_K1_ADDR; simp only [BitVec.toNat_ofNat]; omega]; simp)).trans h0.k1
      k2 := (readU64_congr fun j hj => hEqVis _ (by
        unfold visibleToKernel; rw [show inVaultFixed _ = true by
          rw [inVaultFixed_iff]; right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_VAULT_K2_ADDR; simp only [BitVec.toNat_ofNat]; omega]; simp)).trans h0.k2
      mb := by
        have hM : readU64 mem' STAGE3_IPC_MSG_ADDR = readU64 st.mem STAGE3_IPC_MSG_ADDR :=
          readU64_congr fun j hj => hEqVis _ (by
            unfold visibleToKernel; rw [show inMailbox _ = true by
              rw [inMailbox_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_ofNat]; omega]; simp)
        have hT : readU64 mem' STAGE3_IPC_TAG_ADDR = readU64 st.mem STAGE3_IPC_TAG_ADDR :=
          readU64_congr fun j hj => hEqVis _ (by
            unfold visibleToKernel; rw [show inMailbox _ = true by
              rw [inMailbox_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_ofNat]; omega]; simp)
        unfold MailboxOk; rw [hM, hT]; exact h0.mb
      mie := h0.mie, soft := h0.soft, msip := h0.msip, offset := h0.offset
      priv := h0.priv, mstatus := h0.mstatus }
  let Good (x y : Stage3State) : Prop :=
    (PreemptUserState d { m with irq := { m.irq with base := y } } ∨
     PreemptTrapState d { m with irq := { m.irq with base := y } }) ∧
    (∀ a, d.data a = false → y.mem a = x.mem a) ∧ y.uartTx = x.uartTx
  have good_ite : ∀ {c : Prop} [Decidable c] {x a b : Stage3State}, Good x a → Good x b → Good x (if c then a else b) := by
    intro _ _ _ _ _ h1 h2; split <;> assumption
  have good_trap : ∀ {x : Stage3State} (hx : PreemptUserState d { m with irq := { m.irq with base := x } })
      {c t : BitVec 64} (hc : c ∈ userCauses) (ht : c = CAUSE_ECALL_U → t = 0#64), Good x (trap3 x c t) := by
    intro x hx c t hc ht
    have e : trap3 x c t = { x with mepc := x.pc, mcause := c, mtval := t, aux := { x.aux with instretOff := x.aux.instretOff - 1#64 }, privMode := PRIV_M, mstatus := 0x0000000A00000000#64, pc := TRAP_HANDLER_PC } := by
      unfold trap3; rw [hx.mtvec, hx.mstatus, hx.priv]; rfl
    rw [e]
    exact ⟨.inr { satp := hx.satp, pmp := hx.pmp, mtvec := hx.mtvec, x0 := hx.x0, running := hx.running,
                  rom := hx.rom, pt := hx.pt, canary := hx.canary, k1 := hx.k1, k2 := hx.k2, mb := hx.mb,
                  mie := hx.mie, soft := hx.soft, msip := hx.msip, offset := hx.offset,
                  pc := rfl, priv := rfl, mstatus := rfl, cause := .inr hc, tval := ht }, fun _ _ => rfl, rfl⟩
  have good_pc : ∀ {x : Stage3State} (hx : PreemptUserState d { m with irq := { m.irq with base := x } }) (p : BitVec 64),
      Good x { x with pc := p } := fun hx p =>
    ⟨.inl { hx with }, fun _ _ => rfl, rfl⟩
  have good_write : ∀ {x : Stage3State} (hx : PreemptUserState d { m with irq := { m.irq with base := x } })
      (r : BitVec 5) (v p : BitVec 64), Good x { writeReg3 x r v with pc := p } := by
    intro x hx r v p
    unfold writeReg3; split
    · exact good_pc hx p
    · rename_i hr
      have hn : (0#5 == r) = false := beq_false_of_ne fun e => hr (by rw [← e]; rfl)
      exact ⟨.inl { hx with x0 := by simp only [hn, Bool.false_eq_true, ↓reduceIte]; exact hx.x0 }, fun _ _ => rfl, rfl⟩
  have writeByte_off : ∀ {mm nn : BitVec 64 → BitVec 8}, (∀ a, d.data a = false → mm a = nn a) →
      ∀ {q : BitVec 64}, d.data q = true → ∀ w a, d.data a = false → writeByte mm q w a = nn a := by
    intro mm nn e q hq w a ha
    have hn : (a == q) = false := beq_false_of_ne fun z => by rw [z, hq] at ha; cases ha
    unfold writeByte; rw [hn]; exact e a ha
  have data_ram : ∀ {q : BitVec 64}, d.data q = true →
      (q == UART0_BASE) = false ∧ (decide (UART0_BASE < q) && decide (q < UART0_BASE + 8#64)) = false := by
    intro q hq
    have hl : 0x80000000 ≤ q.toNat := by rw [data_nat] at hq; cases d <;> dsimp only at hq <;> omega
    refine ⟨beq_false_of_ne fun e => by rw [e] at hl; exact absurd hl (by decide), ?_⟩
    have hu : ¬ q < UART0_BASE + 8#64 := fun z => by have : q.toNat < 0x10000008 := z; omega
    rw [decide_eq_false hu, Bool.and_false]
  have csr_illegal : ∀ (ms : BitVec 64) (c : BitVec 12) (b : Bool),
      (decide (PRIV_U < csrPriv ms c) || b || !csrExists c) = true := by
    intro ms c b; cases he : csrExists c
    · simp
    · have hc : PRIV_U < csrPriv ms c := by
        unfold csrPriv
        split
        · decide
        · exact csrExists_not_umode c he
      simp [hc]
  have good_load : ∀ {x : Stage3State} (hx : PreemptUserState d { m with irq := { m.irq with base := x } })
      (p va : BitVec 64) (rd : BitVec 5) (w : Nat) (sg : Bool) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8),
      Good x (doLoad3 x p rd va w sg) := by
    intro x hx p va rd w sg hw
    unfold doLoad3
    obtain ⟨k, hk⟩ := Isolation.bumpDataWalk_eq x
    rw [hk]
    have hx' : PreemptUserState d { m with irq := { m.irq with base := { x with mmuWalks := k } } } := { hx with }
    have hDv : ({ x with mmuWalks := k } : Stage3State).dataView = { x with mmuWalks := k } := by
      unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hx.mstatus]; decide)]
    show Good { x with mmuWalks := k } _
    generalize ({ x with mmuWalks := k } : Stage3State) = z at hx' hDv ⊢
    dsimp only; rw [hDv]
    cases translateStage3 z va w .read with
    | ok pa =>
      dsimp only
      rcases hw with rfl | rfl | rfl | rfl
      · cases loadBytePhys3 z pa with
        | some b => exact good_write hx' _ _ _
        | none => exact good_trap hx' (by decide) (fun e => absurd e (by decide))
      all_goals exact good_ite (good_write hx' _ _ _) (good_trap hx' (by decide) (fun e => absurd e (by decide)))
    | _ => exact good_trap hx' (by decide) (fun e => absurd e (by decide))
  have good_store : ∀ {x : Stage3State} (hx : PreemptUserState d { m with irq := { m.irq with base := x } })
      (p va v : BitVec 64) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8),
      Good x (doStore3 x p va v w) := by
    intro x hx p va v w hw
    unfold doStore3
    obtain ⟨k, hk⟩ := Isolation.bumpDataWalk_eq x
    rw [hk]
    have hx' : PreemptUserState d { m with irq := { m.irq with base := { x with mmuWalks := k } } } := { hx with }
    have hDv : ({ x with mmuWalks := k } : Stage3State).dataView = { x with mmuWalks := k } := by
      unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hx.mstatus]; decide)]
    show Good { x with mmuWalks := k } _
    generalize ({ x with mmuWalks := k } : Stage3State) = z at hx' hDv ⊢
    dsimp only; rw [hDv]
    cases e : translateStage3 z va w .write with
    | ok pa =>
      have hd := (preempt_translate_user hx'.satp hx'.pmp hx'.priv hx'.mstatus hx'.pt va w .write hw e).2.1 rfl
      have hd0 : d.data pa = true := by have := hd 0 (by omega); rwa [BitVec.add_zero] at this
      have ht : ∀ t, Good z (trap3 z CAUSE_STORE_FAULT t) := fun t => good_trap hx' (by decide) (fun e => absurd e (by decide))
      have m0 := fun b => writeByte_off (fun a _ => rfl : ∀ a, d.data a = false → z.mem a = z.mem a) hd0 b
      have gMem : ∀ {mem' : BitVec 64 → BitVec 8}, (∀ a, d.data a = false → mem' a = z.mem a) →
          Good z { z with mem := mem', pc := p } := fun em => ⟨.inl (mkMem hx' em p), em, rfl⟩
      dsimp only
      rcases hw with rfl | rfl | rfl | rfl
      · unfold storeBytePhys3; rw [(data_ram hd0).1, (data_ram hd0).2]
        cases inDram pa
        · exact ht va
        · exact gMem (m0 _)
      · exact good_ite (gMem (writeByte_off (m0 _) (hd 1 (by decide)) _)) (ht va)
      · exact good_ite (gMem (writeByte_off (writeByte_off (writeByte_off (m0 _) (hd 1 (by decide)) _)
          (hd 2 (by decide)) _) (hd 3 (by decide)) _)) (ht va)
      · exact good_ite (gMem (writeByte_off (writeByte_off (writeByte_off (writeByte_off (writeByte_off (writeByte_off
          (writeByte_off (m0 _) (hd 1 (by decide)) _) (hd 2 (by decide)) _) (hd 3 (by decide)) _)
          (hd 4 (by decide)) _) (hd 5 (by decide)) _) (hd 6 (by decide)) _) (hd 7 (by decide)) _)) (ht va)
    | _ => exact good_trap hx' (by decide) (fun e => absurd e (by decide))
  obtain ⟨k, hk⟩ := Isolation.bumpWalk_eq { m.irq.base with mcycle := m.irq.base.mcycle + 1 }
  have hx : PreemptUserState d { m with irq := { m.irq with base := bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } } } := by
    rw [hk]; exact { h with }
  suffices g : Good (bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) (stepStage3 m.irq.base) by
    rw [hk] at g; exact g
  have hs : m.irq.base.stopped = false := h.running.1
  generalize hxEq : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = x at hx ⊢
  cases e : translateStage3 x m.irq.base.pc 4 .exec with
  | ok pa =>
    rw [stepStage3_eq_execBody m.irq.base x pa _ hs hxEq e
      (preempt_translate_user hx.satp hx.pmp hx.priv hx.mstatus hx.pt m.irq.base.pc 4 .exec (by decide) e).2.2 rfl]
    generalize decodeStage3 (readU32 x.mem pa) = ins
    have px := hx.priv
    have il : ∀ t, Good x (trap3 x CAUSE_ILLEGAL_INSN t) := fun t => good_trap hx (by decide) (fun e => absurd e (by decide))
    have mis : ∀ t, Good x (trap3 x CAUSE_FETCH_MISALIGNED t) := fun t => good_trap hx (by decide) (fun e => absurd e (by decide))
    cases ins with
    | base i =>
      cases i with
      | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
        dsimp only [s3ExecBody]; exact good_load hx _ _ _ _ _ (by decide)
      | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ => exact good_store hx _ _ _ _ (by decide)
      | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ => exact good_ite (mis _) (good_pc hx _)
      | jal _ _ | jalr _ _ _ => exact good_ite (mis _) (good_write hx _ _ _)
      | csrrw _ _ _ | csrrs _ _ _ | csrrc _ _ _ | csrrwi _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
        dsimp only [s3ExecBody]; rw [px]; simp only [csr_illegal, ↓reduceIte]; exact il _
      | wfi | mret => dsimp only [s3ExecBody]; rw [px]; exact il _
      | ecall => dsimp only [s3ExecBody]; rw [px]; exact good_trap hx (c := CAUSE_ECALL_U) (by decide) (fun _ => rfl)
      | ebreak => exact good_trap hx (by decide) (fun e => absurd e (by decide))
      | illegal _ => exact il _
      | _ => exact good_write hx _ _ _
    | fence => exact good_pc hx _
    | sfenceVma _ _ | sret => dsimp only [s3ExecBody]; rw [px]; exact il _
    | _ => exact good_write hx _ _ _
  | _ =>
    unfold stepStage3; rw [hs, ite_false_view, hxEq]; dsimp only; rw [e]
    exact good_trap hx (by decide) (fun e => absurd e (by decide))

/-- **User step on `stepClint`:** U-mode can never touch CLINT or `mie`/`mip`, never changes bytes
    outside `d.data`, never writes UART, and either runs `stepStage3` or (in Domain A when
    `i.tick ≥ m.mtimecmp`) traps with `CAUSE_MTI`. -/
theorem preempt_stepUser {d : Dom} {m : ClintState} (h : PreemptUserState d m) (i : Sample) :
    (PreemptUserState d (stepClint i m) ∨ PreemptTrapState d (stepClint i m)) ∧
    (∀ a, d.data a = false → (stepClint i m).irq.base.mem a = m.irq.base.mem a) ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp ∧
    (d = .A → BitVec.ult i.tick m.mtimecmp = false →
      PreemptTrapState .A (stepClint i m) ∧ (stepClint i m).irq.base.mcause = CAUSE_MTI) := by
  rw [stepClint_of_none (umode_clintAccess_none h)]
  unfold stepIrq
  rw [h.running.1]
  cases d with
  | B =>
    rw [umode_taken_B h i, umode_irqAccess_none h]
    obtain ⟨h1, h2, h3⟩ := preempt_stepStage3_user h
    exact ⟨h1, h2, h3, rfl, fun e => nomatch e⟩
  | A =>
    rw [umode_taken_A h i]
    cases hUlt : BitVec.ult i.tick m.mtimecmp with
    | true =>
      dsimp only
      rw [umode_irqAccess_none h]
      obtain ⟨h1, h2, h3⟩ := preempt_stepStage3_user h
      exact ⟨h1, h2, h3, rfl, fun _ hf => by cases hf⟩
    | false =>
      dsimp only
      have hTr := enterIrq_mti_trap h
      have hC : (enterIrq m.irq.base 7#4).mcause = CAUSE_MTI := rfl
      exact ⟨.inr hTr, fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨hTr, hC⟩⟩

/-- **User-mode non-interference for arbitrary hidden region `hid` disjoint from `d.own`:**
    covers BOTH `Dom.other.own` AND ALL unused DRAM simultaneously! -/
theorem preempt_stepUserSame {d : Dom} {hid : BitVec 64 → Bool} {u v : List (BitVec 8)}
    {s t : ClintState} (hHid : ∀ a, d.own a = true → hid a = false)
    (hs : PreemptUserState d s) (ht : PreemptUserState d t)
    (hSame : PreemptSame hid u v s t) (i j : Sample)
    (hTick : d = .B ∨ BitVec.ult i.tick s.mtimecmp = BitVec.ult j.tick t.mtimecmp) :
    PreemptSame hid u v (stepClint i s) (stepClint j t) := by
  have stepStage3_same : Isolation.Same hid u v (stepStage3 s.irq.base) (stepStage3 t.irq.base) := by
    have hAllow : ∀ {x y : Stage3State}, Isolation.Same hid u v x y → ∀ p a m, pmpAllow8 x p a m = pmpAllow8 y p a m := by
      intro x y h p a m; unfold pmpAllow8
      rw [h.pmpcfg0, h.pmpaddr0, h.pmpaddr1, h.pmpaddr2, h.pmpaddr3, h.pmpaddr4, h.pmpaddr5, h.pmpaddr6, h.pmpaddr7]
    have hWriteByte : ∀ {mm nn : BitVec 64 → BitVec 8},
        (∀ a, inDram a = true → hid a = false → mm a = nn a) → ∀ p w a,
        inDram a = true → hid a = false → writeByte mm p w a = writeByte nn p w a := by
      intro mm nn e p w a h1 h2; unfold writeByte
      split
      · rfl
      · exact e a h1 h2
    have hSameTrap : ∀ {x y : Stage3State}, Isolation.Same hid u v x y → ∀ c {a b}, a = b →
        Isolation.Same hid u v (trap3 x c a) (trap3 y c b) := by
      intro x y h c a b e; subst e; unfold trap3; dsimp only; rw [h.mtvec]
      split
      · exact { h with pc := rfl, mtvec := rfl, mepc := h.pc, mcause := rfl, mtval := rfl, priv := rfl,
                       mstatus := by simp only [h.mstatus, h.priv] }
      · exact { h with pc := rfl, mtvec := rfl, mepc := h.pc, mcause := rfl, mtval := rfl, priv := rfl, trapped := rfl,
                       mstatus := by simp only [h.mstatus, h.priv] }
    have hSameWrite : ∀ {x y : Stage3State}, Isolation.Same hid u v x y → ∀ rd val,
        Isolation.Same hid u v (writeReg3 x rd val) (writeReg3 y rd val) := by
      intro x y h rd val; unfold writeReg3
      split
      · exact h
      · exact { h with regs := by simp only [h.regs] }
    have hSameIte : ∀ {c : Prop} [Decidable c] {a b a' b' : Stage3State},
        Isolation.Same hid u v a a' → Isolation.Same hid u v b b' →
        Isolation.Same hid u v (if c then a else b) (if c then a' else b') := by
      intro _ _ _ _ _ _ h1 h2; split <;> assumption
    have hCsrRef : ∀ (ms : BitVec 64) (c : BitVec 12) (b : Bool),
        (decide (PRIV_U < csrPriv ms c) || b || !csrExists c) = true := by
      intro ms c b; cases he : csrExists c
      · simp
      · have hc : PRIV_U < csrPriv ms c := by
          unfold csrPriv
          split
          · decide
          · exact csrExists_not_umode c he
        simp [hc]
    have hLoad : ∀ {x y : Stage3State} (hx : PreemptUserState d { s with irq := { s.irq with base := x } })
        (hy : PreemptUserState d { t with irq := { t.irq with base := y } })
        (h : Isolation.Same hid u v x y) (p : BitVec 64) (rd : BitVec 5) (va : BitVec 64) (w : Nat) (sg : Bool)
        (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8),
        Isolation.Same hid u v (doLoad3 x p rd va w sg) (doLoad3 y p rd va w sg) := by
      intro x y hx hy h p rd va w sg hw
      unfold doLoad3
      obtain ⟨kx, hkx⟩ := Isolation.bumpDataWalk_eq x
      obtain ⟨ky, hky⟩ := Isolation.bumpDataWalk_eq y
      rw [hkx, hky]
      have hx' : PreemptUserState d { s with irq := { s.irq with base := { x with mmuWalks := kx } } } := { hx with }
      have hy' : PreemptUserState d { t with irq := { t.irq with base := { y with mmuWalks := ky } } } := { hy with }
      have h' : Isolation.Same hid u v { x with mmuWalks := kx } { y with mmuWalks := ky } := { h with }
      generalize ({ x with mmuWalks := kx } : Stage3State) = x1 at hx' h' ⊢
      generalize ({ y with mmuWalks := ky } : Stage3State) = y1 at hy' h' ⊢
      have hDvX : x1.dataView = x1 := by unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hx'.mstatus]; decide)]
      have hDvY : y1.dataView = y1 := by unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hy'.mstatus]; decide)]
      have hTrEq : translateStage3 x1 va w .read = translateStage3 y1 va w .read :=
        preempt_translate_same hx'.satp hx'.pmp hx'.priv hx'.mstatus hx'.pt hy'.satp hy'.pmp hy'.priv hy'.mstatus hy'.pt va w .read
      have hTrEq1 : translateStage3 x1 va 1 .read = translateStage3 y1 va 1 .read :=
        preempt_translate_same hx'.satp hx'.pmp hx'.priv hx'.mstatus hx'.pt hy'.satp hy'.pmp hy'.priv hy'.mstatus hy'.pt va 1 .read
      have hFaEq : accessFaultAddr3 x1 va w .read = accessFaultAddr3 y1 va w .read := by
        unfold accessFaultAddr3; rw [hTrEq1, h'.priv]; simp only [hAllow h']
      dsimp only; rw [hDvX, hDvY, ← hTrEq, hFaEq]
      cases e : translateStage3 x1 va w .read with
      | ok pa =>
        have hOwn := (preempt_translate_user hx'.satp hx'.pmp hx'.priv hx'.mstatus hx'.pt va w .read hw e).1
        have hb : ∀ k, k < w → x1.mem (pa + BitVec.ofNat 64 k) = y1.mem (pa + BitVec.ofNat 64 k) := fun k hk =>
          h'.mem _ (own_inDram d (hOwn k hk)) (hHid _ (hOwn k hk))
        dsimp only
        rcases hw with rfl | rfl | rfl | rfl
        · have hl : loadBytePhys3 x1 pa = loadBytePhys3 y1 pa := by
            have h0 := hb 0 (by decide); rw [BitVec.add_zero] at h0; unfold loadBytePhys3; rw [h0]
          rw [hl]; cases loadBytePhys3 y1 pa with
          | some _ => exact { hSameWrite h' _ _ with pc := rfl }
          | none => exact hSameTrap h' _ rfl
        · rw [readU16_congr hb]; exact hSameIte { hSameWrite h' _ _ with pc := rfl } (hSameTrap h' _ rfl)
        · rw [readU32_congr hb]; exact hSameIte { hSameWrite h' _ _ with pc := rfl } (hSameTrap h' _ rfl)
        · rw [readU64_congr hb]; exact hSameIte { hSameWrite h' _ _ with pc := rfl } (hSameTrap h' _ rfl)
      | _ => exact hSameTrap h' _ rfl
    have hStore : ∀ {x y : Stage3State} (hx : PreemptUserState d { s with irq := { s.irq with base := x } })
        (hy : PreemptUserState d { t with irq := { t.irq with base := y } })
        (h : Isolation.Same hid u v x y) (p va val : BitVec 64) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8),
        Isolation.Same hid u v (doStore3 x p va val w) (doStore3 y p va val w) := by
      intro x y hx hy h p va val w hw
      unfold doStore3
      obtain ⟨kx, hkx⟩ := Isolation.bumpDataWalk_eq x
      obtain ⟨ky, hky⟩ := Isolation.bumpDataWalk_eq y
      rw [hkx, hky]
      have hx' : PreemptUserState d { s with irq := { s.irq with base := { x with mmuWalks := kx } } } := { hx with }
      have hy' : PreemptUserState d { t with irq := { t.irq with base := { y with mmuWalks := ky } } } := { hy with }
      have h' : Isolation.Same hid u v { x with mmuWalks := kx } { y with mmuWalks := ky } := { h with }
      generalize ({ x with mmuWalks := kx } : Stage3State) = x1 at hx' h' ⊢
      generalize ({ y with mmuWalks := ky } : Stage3State) = y1 at hy' h' ⊢
      have hDvX : x1.dataView = x1 := by unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hx'.mstatus]; decide)]
      have hDvY : y1.dataView = y1 := by unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hy'.mstatus]; decide)]
      have hTrEq : translateStage3 x1 va w .write = translateStage3 y1 va w .write :=
        preempt_translate_same hx'.satp hx'.pmp hx'.priv hx'.mstatus hx'.pt hy'.satp hy'.pmp hy'.priv hy'.mstatus hy'.pt va w .write
      have hTrEq1 : translateStage3 x1 va 1 .write = translateStage3 y1 va 1 .write :=
        preempt_translate_same hx'.satp hx'.pmp hx'.priv hx'.mstatus hx'.pt hy'.satp hy'.pmp hy'.priv hy'.mstatus hy'.pt va 1 .write
      have hFaEq : accessFaultAddr3 x1 va w .write = accessFaultAddr3 y1 va w .write := by
        unfold accessFaultAddr3; rw [hTrEq1, h'.priv]; simp only [hAllow h']
      dsimp only; rw [hDvX, hDvY, ← hTrEq, hFaEq]
      cases translateStage3 x1 va w .write with
      | ok pa =>
        dsimp only
        rcases hw with rfl | rfl | rfl | rfl
        · unfold storeBytePhys3
          by_cases hc1 : (pa == UART0_BASE) = true
          · simp only [hc1, ↓reduceIte]
            obtain ⟨z, hz1, hz2⟩ := h'.uart
            exact { h' with pc := rfl, uart := ⟨z ++ [_], by rw [hz1, List.append_assoc], by rw [hz2, List.append_assoc]⟩ }
          · have hc1' : (pa == UART0_BASE) = false := Bool.eq_false_iff.mpr hc1
            simp only [hc1', Bool.false_eq_true, ↓reduceIte]
            by_cases hc2 : (UART0_BASE < pa && pa < UART0_BASE + 8#64) = true
            · simp only [hc2, ↓reduceIte]; exact { h' with pc := rfl }
            · have hc2' : (UART0_BASE < pa && pa < UART0_BASE + 8#64) = false := Bool.eq_false_iff.mpr hc2
              simp only [hc2', Bool.false_eq_true, ↓reduceIte]
              by_cases hc3 : inDram pa = true
              · simp only [hc3, ↓reduceIte]; exact { h' with pc := rfl, mem := hWriteByte h'.mem _ _ }
              · have hc3' : inDram pa = false := Bool.eq_false_iff.mpr hc3
                simp only [hc3', Bool.false_eq_true, ↓reduceIte]; exact hSameTrap h' _ rfl
        · exact hSameIte { h' with pc := rfl, mem := hWriteByte (hWriteByte h'.mem _ _) _ _ } (hSameTrap h' _ rfl)
        · exact hSameIte { h' with pc := rfl, mem := hWriteByte (hWriteByte (hWriteByte (hWriteByte h'.mem _ _) _ _) _ _) _ _ } (hSameTrap h' _ rfl)
        · exact hSameIte { h' with pc := rfl, mem := hWriteByte (hWriteByte (hWriteByte (hWriteByte
            (hWriteByte (hWriteByte (hWriteByte (hWriteByte h'.mem _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _ } (hSameTrap h' _ rfl)
      | _ => exact hSameTrap h' _ rfl
    obtain ⟨kx, hkx⟩ := Isolation.bumpWalk_eq { s.irq.base with mcycle := s.irq.base.mcycle + 1 }
    obtain ⟨ky, hky⟩ := Isolation.bumpWalk_eq { t.irq.base with mcycle := t.irq.base.mcycle + 1 }
    have hx' : PreemptUserState d { s with irq := { s.irq with base := { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } } } := { hs with }
    have hy' : PreemptUserState d { t with irq := { t.irq with base := { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } } } := { ht with }
    have h' : Isolation.Same hid u v { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx }
        { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } := { hSame.base with }
    have hTrEq : translateStage3 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } s.irq.base.pc 4 .exec =
        translateStage3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } t.irq.base.pc 4 .exec := by
      rw [hSame.base.pc]
      exact preempt_translate_same hx'.satp hx'.pmp hx'.priv hx'.mstatus hx'.pt hy'.satp hy'.pmp hy'.priv hy'.mstatus hy'.pt _ 4 .exec
    have hStopS : s.irq.base.stopped = false := hs.running.1
    have hStopT : t.irq.base.stopped = false := ht.running.1
    cases e : translateStage3 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } s.irq.base.pc 4 .exec with
    | pageFault =>
      have eT : translateStage3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } t.irq.base.pc 4 .exec = .pageFault := hTrEq.symm.trans e
      rw [show stepStage3 s.irq.base = trap3 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } CAUSE_FETCH_PAGE_FAULT s.irq.base.pc by unfold stepStage3; rw [hStopS]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hkx, e],
          show stepStage3 t.irq.base = trap3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } CAUSE_FETCH_PAGE_FAULT t.irq.base.pc by unfold stepStage3; rw [hStopT]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hky, eT]]
      exact hSameTrap h' _ hSame.base.pc
    | accessFault =>
      have eT : translateStage3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } t.irq.base.pc 4 .exec = .accessFault := hTrEq.symm.trans e
      rw [show stepStage3 s.irq.base = trap3 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } CAUSE_FETCH_FAULT s.irq.base.pc by unfold stepStage3; rw [hStopS]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hkx, e],
          show stepStage3 t.irq.base = trap3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } CAUSE_FETCH_FAULT t.irq.base.pc by unfold stepStage3; rw [hStopT]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hky, eT]]
      exact hSameTrap h' _ hSame.base.pc
    | misaligned =>
      have eT : translateStage3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } t.irq.base.pc 4 .exec = .misaligned := hTrEq.symm.trans e
      rw [show stepStage3 s.irq.base = trap3 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } CAUSE_FETCH_MISALIGNED s.irq.base.pc by unfold stepStage3; rw [hStopS]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hkx, e],
          show stepStage3 t.irq.base = trap3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } CAUSE_FETCH_MISALIGNED t.irq.base.pc by unfold stepStage3; rw [hStopT]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hky, eT]]
      exact hSameTrap h' _ hSame.base.pc
    | ok pa =>
      have eT : translateStage3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } t.irq.base.pc 4 .exec = .ok pa := hTrEq.symm.trans e
      by_cases hDr : inDramRange pa 4 = true
      · rw [stepStage3_eq_execBody s.irq.base _ pa _ hStopS hkx e hDr rfl,
            stepStage3_eq_execBody t.irq.base _ pa _ hStopT hky eT hDr rfl]
        have hOwn := (preempt_translate_user hx'.satp hx'.pmp hx'.priv hx'.mstatus hx'.pt _ 4 .exec (by decide) e).1
        have hW : readU32 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx }.mem pa =
            readU32 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky }.mem pa :=
          readU32_congr fun k hk => h'.mem _ (own_inDram d (hOwn k hk)) (hHid _ (hOwn k hk))
        rw [← hW]
        generalize readU32 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx }.mem pa = w
        generalize decodeStage3 w = ins
        have hpc := hSame.base.pc
        generalize ({ s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } : Stage3State) = sx at hx' h' ⊢
        generalize ({ t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } : Stage3State) = ty at hy' h' ⊢
        have hr : ∀ r, readReg3 sx r = readReg3 ty r := fun r => by unfold readReg3; rw [h'.regs]
        cases ins with
        | base bi =>
          cases bi with
          | lb _ _ _ | lbu _ _ _ => unfold s3ExecBody; dsimp only; rw [← hr, hpc]; exact hLoad hx' hy' h' _ _ _ 1 _ (.inl rfl)
          | lh _ _ _ | lhu _ _ _ => unfold s3ExecBody; dsimp only; rw [← hr, hpc]; exact hLoad hx' hy' h' _ _ _ 2 _ (.inr (.inl rfl))
          | lw _ _ _ | lwu _ _ _ => unfold s3ExecBody; dsimp only; rw [← hr, hpc]; exact hLoad hx' hy' h' _ _ _ 4 _ (.inr (.inr (.inl rfl)))
          | ld _ _ _ => unfold s3ExecBody; dsimp only; rw [← hr, hpc]; exact hLoad hx' hy' h' _ _ _ 8 _ (.inr (.inr (.inr rfl)))
          | sb _ _ _ => unfold s3ExecBody; dsimp only; simp only [← hr, hpc]; exact hStore hx' hy' h' _ _ _ 1 (.inl rfl)
          | sh _ _ _ => unfold s3ExecBody; dsimp only; simp only [← hr, hpc]; exact hStore hx' hy' h' _ _ _ 2 (.inr (.inl rfl))
          | sw _ _ _ => unfold s3ExecBody; dsimp only; simp only [← hr, hpc]; exact hStore hx' hy' h' _ _ _ 4 (.inr (.inr (.inl rfl)))
          | sd _ _ _ => unfold s3ExecBody; dsimp only; simp only [← hr, hpc]; exact hStore hx' hy' h' _ _ _ 8 (.inr (.inr (.inr rfl)))
          | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
            unfold s3ExecBody; dsimp only; simp only [← hr, hpc]; exact hSameIte (hSameTrap h' _ rfl) { h' with pc := rfl }
          | jal _ _ | jalr _ _ _ =>
            unfold s3ExecBody; dsimp only; simp only [← hr, hpc]
            exact hSameIte (hSameTrap h' _ rfl) { hSameWrite h' _ _ with pc := rfl }
          | csrrw _ _ _ | csrrs _ _ _ | csrrc _ _ _ | csrrwi _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
            unfold s3ExecBody; dsimp only; rw [hx'.priv, hy'.priv]; simp only [hCsrRef, ↓reduceIte]; exact hSameTrap h' _ rfl
          | wfi | mret | ecall => unfold s3ExecBody; dsimp only; rw [hx'.priv, hy'.priv]; exact hSameTrap h' _ rfl
          | ebreak | illegal _ => unfold s3ExecBody; dsimp only; exact hSameTrap h' _ rfl
          | _ => unfold s3ExecBody; dsimp only; simp only [← hr, hpc]; exact { hSameWrite h' _ _ with pc := rfl }
        | fence => unfold s3ExecBody; dsimp only; exact { h' with pc := by rw [hpc] }
        | sfenceVma _ _ | sret => dsimp only [s3ExecBody]; rw [hx'.priv, hy'.priv]; exact hSameTrap h' _ rfl
        | _ => dsimp only [s3ExecBody]; simp only [← hr, hpc]; exact { hSameWrite h' _ _ with pc := rfl }
      · have hDrF : (!inDramRange pa 4) = true := by rw [Bool.eq_false_iff.mpr hDr]; rfl
        rw [show stepStage3 s.irq.base = trap3 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } CAUSE_FETCH_FAULT s.irq.base.pc by unfold stepStage3; rw [hStopS]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hkx, e]; dsimp only; rw [hDrF]; rfl,
            show stepStage3 t.irq.base = trap3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } CAUSE_FETCH_FAULT t.irq.base.pc by unfold stepStage3; rw [hStopT]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hky, eT]; dsimp only; rw [hDrF]; rfl]
        exact hSameTrap h' _ hSame.base.pc
  rw [stepClint_of_none (umode_clintAccess_none hs), stepClint_of_none (umode_clintAccess_none ht)]
  unfold stepIrq; rw [hs.running.1, ht.running.1]
  cases d with
  | B =>
    rw [umode_taken_B hs i, umode_taken_B ht j, umode_irqAccess_none hs, umode_irqAccess_none ht]
    exact { base := stepStage3_same, mie := hSame.mie, soft := hSame.soft, msip := hSame.msip, offset := hSame.offset }
  | A =>
    have hT := hTick.resolve_left (by decide)
    rw [umode_taken_A hs i, umode_taken_A ht j, ← hT]
    cases BitVec.ult i.tick s.mtimecmp with
    | true =>
      dsimp only; rw [umode_irqAccess_none hs, umode_irqAccess_none ht]
      exact { base := stepStage3_same, mie := hSame.mie, soft := hSame.soft, msip := hSame.msip, offset := hSame.offset }
    | false =>
      dsimp only
      refine { base := ?_, mie := hSame.mie, soft := hSame.soft, msip := hSame.msip, offset := hSame.offset }
      unfold enterIrq
      exact { hSame.base with
        pc := by rw [hSame.base.mtvec]; rfl
        mepc := hSame.base.pc, mcause := rfl, mtval := rfl, priv := rfl
        mstatus := by rw [hSame.base.mstatus, hSame.base.priv]; rfl }

/-! ### Halted machine with `mie = 0` stays halted forever -/

theorem halted_mie0_stays {m : ClintState} (hH : m.irq.base.halted = true) (hMie : m.irq.mie = 0#64)
    (smps : Nat → Sample) (k : Nat) : runClint k smps m = m := by
  induction k generalizing smps with
  | zero => rfl
  | succ k ih =>
    have hStep : stepClint (smps 0) m = m := by
      unfold stepClint ClintState.starts
      rw [hH]
      unfold stepIrq IrqState.pending
      rw [hH, hMie, BitVec.and_zero]; rfl
    show runClint k (fun j => smps (j + 1)) (stepClint (smps 0) m) = m
    rw [hStep]; exact ih _

/-! ### Reset-clean boot lifted to `PreemptUserState .A` -/

theorem preempt_boot_userA (mem : BitVec 64 → BitVec 8) (hRom : RomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) :
    let mEnd := afterClint PREEMPT_BOOT_STEPS mem r0 smps
    PreemptUserState .A mEnd ∧
    mEnd.irq.base.pc = DOMA_VA_CODE ∧
    mEnd.irq.base.regs = (fun _ => 0#64) ∧
    mEnd.irq.base.mem = bootInitMem mem ∧
    mEnd.irq.base.uartTx = [] ∧
    mEnd.irq.base.mepc = DOMA_VA_CODE ∧
    mEnd.irq.base.mcause = 0#64 ∧
    mEnd.irq.base.mtval = 0#64 ∧
    mEnd.mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM ∧
    (∀ k, k < PREEMPT_BOOT_STEPS → (afterClint k mem r0 smps).irq.base.privMode = PRIV_M ∧
      (afterClint k mem r0 smps).irq.base.halted = false ∧ (afterClint k mem r0 smps).irq.base.satp ≠ SATP_DOMB) ∧
    (∀ k, k ≤ PREEMPT_BOOT_STEPS → ∀ a, inPtPages a = false → inVaultFixed a = false → inMailbox a = false →
      (afterClint k mem r0 smps).irq.base.mem a = mem a) := by
  dsimp only
  have hB := preempt_boot_runs mem hRom r0 smps
  dsimp only at hB
  have hEqEnd : afterClint PREEMPT_BOOT_STEPS mem r0 smps = runClint PREEMPT_BOOT_STEPS smps (startClint mem r0) := rfl
  rw [hEqEnd]
  generalize runClint PREEMPT_BOOT_STEPS smps (startClint mem r0) = mEnd at hB ⊢
  obtain ⟨hPriv, hPc, hRegs, hMem, hUart, hMs, hMtvec, hMepc, hMcause, hMtval, hSatp, hPmp, hHalt, hTrap,
    hMie, hSoft, hMsip, hOff, hCmp, hPreMode, hPreMem⟩ := hB
  have hV := bootInitMem_vault mem
  have hU : PreemptUserState .A mEnd :=
    { satp := hSatp, pmp := hPmp, mtvec := hMtvec, x0 := by rw [hRegs], running := ⟨hHalt, hTrap⟩
      rom := by rw [hMem]; exact bootInitMem_rom mem hRom
      pt := fun a ha => by rw [hMem]; exact bootInitMem_pt mem ha
      canary := by rw [hMem]; exact hV.1
      k1 := by rw [hMem]; exact hV.2.1
      k2 := by rw [hMem]; exact hV.2.2.1
      mb := .inl ⟨by rw [hMem]; exact hV.2.2.2.1, by rw [hMem]; exact hV.2.2.2.2⟩
      mie := hMie, soft := hSoft, msip := hMsip, offset := hOff
      priv := hPriv, mstatus := hMs }
  exact ⟨hU, hPc, hRegs, hMem, hUart, hMepc, hMcause, hMtval, hCmp, hPreMode, hPreMem⟩

/-! ### Trap handler lifted to `PreemptHandles` -/

/-- Structured outcome of a trap handler invocation starting from `PreemptTrapState d m`. -/
structure PreemptHandles (d : Dom) (m : ClintState) (n : Nat) (smps : Nat → Sample) : Prop where
  pos  : 0 < n
  le93 : n ≤ 93
  mode : ∀ k, k < n → (runClint k smps m).irq.base.privMode = PRIV_M
  live : ∀ k, k < n → (runClint k smps m).irq.base.halted = false
  mem  : ∀ k, k ≤ n → ∀ a, inMailbox a = false → (runClint k smps m).irq.base.mem a = m.irq.base.mem a
  memB : d = .B → ∀ k, k ≤ n → (runClint k smps m).irq.base.mem = m.irq.base.mem
  same : ∀ (hid : BitVec 64 → Bool) (u v : List (BitVec 8)) (t : ClintState) (smps' : Nat → Sample),
    (∀ a, visibleToKernel a = true → hid a = false) → PreemptTrapState d t →
    PreemptSame hid u v m t → ∀ k, k ≤ n → PreemptSame hid u v (runClint k smps m) (runClint k smps' t)
  done :
    (d = .B ∧ (runClint n smps m).irq.base.halted = true ∧ (runClint n smps m).irq.mie = 0#64 ∧
      (runClint n smps m).irq.base.mem = m.irq.base.mem ∧
      ∀ k, k ≤ n → (runClint k smps m).irq.base.satp = SATP_DOMB) ∨
    (PreemptUserState d (runClint n smps m) ∧ (runClint n smps m).irq.base.mem = m.irq.base.mem ∧
      (runClint n smps m).mtimecmp = m.mtimecmp ∧ (d = .A → n ≤ 32) ∧
      ∀ k, k ≤ n → (runClint k smps m).irq.base.satp = d.satp) ∨
    (d = .A ∧ PreemptUserState .B (runClint n smps m) ∧
      (runClint n smps m).irq.base.pc = DOMB_VA_CODE ∧
      (runClint n smps m).irq.base.regs = (fun _ => 0#64) ∧
      (runClint n smps m).irq.base.mepc = DOMB_VA_CODE ∧
      (runClint n smps m).irq.base.mcause = 0#64 ∧
      (runClint n smps m).irq.base.mtval = 0#64 ∧
      (runClint n smps m).mtimecmp = m.mtimecmp)

private theorem kernelOk_of_mem_eq {d : Dom} {m m' : ClintState} (h : PreemptKernelOk d m)
    (hMem : m'.irq.base.mem = m.irq.base.mem)
    (hSatp : m'.irq.base.satp = d.satp) (hPmp : stage3PmpActive m'.irq.base)
    (hMtvec : m'.irq.base.mtvec = TRAP_HANDLER_PC) (hX0 : m'.irq.base.regs 0#5 = 0#64)
    (hH : m'.irq.base.halted = false) (hT : m'.irq.base.trapped = false)
    (hMie : m'.irq.mie = if d = .A then 0x80#64 else 0#64)
    (hSoft : m'.irq.soft = 0#64) (hMsip : m'.msip = 0#1) (hOff : m'.offset = 0#64) :
    PreemptKernelOk d m' :=
  { satp := hSatp, pmp := hPmp, mtvec := hMtvec, x0 := hX0, running := ⟨hH, hT⟩
    rom := by rw [hMem]; exact h.rom
    pt := fun a ha => by rw [hMem]; exact h.pt a ha
    canary := by rw [hMem]; exact h.canary
    k1 := by rw [hMem]; exact h.k1
    k2 := by rw [hMem]; exact h.k2
    mb := by rw [hMem]; exact h.mb
    mie := hMie, soft := hSoft, msip := hMsip, offset := hOff }

private theorem trap_matches {d : Dom} {m : ClintState} (h : PreemptTrapState d m) :
    (handlerEntrySym d (m.irq.base.regs 10#5) (m.irq.base.regs 17#5)
      (readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR) (readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR)
      (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
      m.irq.base.mepc m.irq.base.mcause m.irq.base.mtval m.irq.mie).Matches
        m.irq.base.regs m.irq.base.mem m.irq.base.uartTx m :=
  handlerEntrySym_matches d h.priv h.pc h.mstatus h.mtvec h.satp h.pmp h.x0 h.rom h.running.1 h.running.2 h.soft h.msip

theorem preempt_handlerRuns (d : Dom) (m : ClintState) (smps : Nat → Sample) (h : PreemptTrapState d m) :
    ∃ n, PreemptHandles d m n smps := by
  obtain ⟨n, hnPos, hnLe, ⟨_, hOut⟩, hMode, hBoundA, hExec⟩ :=
    preempt_handler_runs d smps h.priv h.pc h.mstatus h.mtvec h.satp h.pmp h.x0 h.rom h.k1 h.k2
      h.running.1 h.running.2 h.mie h.soft h.msip h.cause
  have hSame : ∀ (hid : BitVec 64 → Bool) (u v : List (BitVec 8)) (t : ClintState) (smps' : Nat → Sample),
      (∀ a, visibleToKernel a = true → hid a = false) → PreemptTrapState d t →
      PreemptSame hid u v m t → ∀ k, k ≤ n → PreemptSame hid u v (runClint k smps m) (runClint k smps' t) := by
    intro hid u v t smps' hHid ht hS k hk
    obtain ⟨w, hwu, hwv⟩ := hS.base.uart
    have hMatch1' : (handlerEntrySym d (m.irq.base.regs 10#5) (m.irq.base.regs 17#5)
        (readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR) (readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR)
        (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
        m.irq.base.mepc m.irq.base.mcause m.irq.base.mtval m.irq.mie).Matches
          m.irq.base.regs m.irq.base.mem (u ++ w) m :=
      { trap_matches h with uart := by dsimp only [handlerEntrySym, lockedSym]; rw [hwu, List.append_nil] }
    have hSymEq : handlerEntrySym d (t.irq.base.regs 10#5) (t.irq.base.regs 17#5)
        (readU64 t.irq.base.mem STAGE3_VAULT_K1_ADDR) (readU64 t.irq.base.mem STAGE3_VAULT_K2_ADDR)
        (readU64 t.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 t.irq.base.mem STAGE3_IPC_TAG_ADDR)
        t.irq.base.mepc t.irq.base.mcause t.irq.base.mtval t.irq.mie =
      handlerEntrySym d (m.irq.base.regs 10#5) (m.irq.base.regs 17#5)
        (readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR) (readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR)
        (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
        m.irq.base.mepc m.irq.base.mcause m.irq.base.mtval m.irq.mie := by
      rw [← hS.base.regs, ← readU64_eq_of_visible hHid hS.base.mem (.inl rfl),
          ← readU64_eq_of_visible hHid hS.base.mem (.inr (.inl rfl)),
          ← readU64_eq_of_visible hHid hS.base.mem (.inr (.inr (.inl rfl))),
          ← readU64_eq_of_visible hHid hS.base.mem (.inr (.inr (.inr rfl))),
          ← hS.base.mepc, ← hS.base.mcause, ← hS.base.mtval, ← hS.mie]
    have hMatch2' : (handlerEntrySym d (m.irq.base.regs 10#5) (m.irq.base.regs 17#5)
        (readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR) (readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR)
        (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
        m.irq.base.mepc m.irq.base.mcause m.irq.base.mtval m.irq.mie).Matches
          m.irq.base.regs t.irq.base.mem (v ++ w) t := by
      rw [← hSymEq, hS.base.regs]
      exact { trap_matches ht with uart := by dsimp only [handlerEntrySym, lockedSym]; rw [hwv, List.append_nil] }
    have hOutSame := HandlerExec.same smps smps' hExec hMatch1' hMatch2' hS.base.mem (h.offset.trans ht.offset.symm) k hk
    have hUartOut : ∃ w'', (runClint k smps m).irq.base.uartTx = u ++ w'' ∧ (runClint k smps' t).irq.base.uartTx = v ++ w'' := by
      obtain ⟨w', h1, h2⟩ := hOutSame.base.uart
      exact ⟨w ++ w', by rw [h1, List.append_assoc], by rw [h2, List.append_assoc]⟩
    exact { hOutSame with base := { hOutSame.base with uart := hUartOut } }
  cases hOut with
  | ret pc' regs' uart' hX0 hPriv hPc hRegs hMem hSatp hUart hMs hMtvec hPmp hHalt hTrap hMie hSoft hMsip hCmp hOff =>
    have hK := kernelOk_of_mem_eq h.toPreemptKernelOk (hMem n (Nat.le_refl _)) (hSatp n (Nat.le_refl _))
      hPmp hMtvec ((hRegs 0#5).trans hX0) hHalt hTrap (hMie.trans h.mie) hSoft hMsip (hOff.trans h.offset)
    refine ⟨n, {
      pos := hnPos, le93 := hnLe, mode := fun k hk => (hMode k hk).1, live := fun k hk => (hMode k hk).2,
      mem := fun k hk a _ => by rw [hMem k hk]
      memB := fun _ => hMem
      same := hSame
      done := .inr (.inl ⟨{ hK with priv := hPriv, mstatus := hMs }, hMem n (Nat.le_refl _), hCmp,
        fun hd => hBoundA (by rw [hSatp n (Nat.le_refl _), hd]; rfl), hSatp⟩) }⟩
  | switchB hd sent hSent hPriv hPc hRegs hMs hMtvec hMepc hMcause hMtval hSatp hPmp hHalt hTrap hMie hSoft hMsip hCmp hOff =>
    subst hd
    have hMemOut : ∀ k, k ≤ n → ∀ a, inMailbox a = false → (runClint k smps m).irq.base.mem a = m.irq.base.mem a := by
      cases sent with
      | none => intro k hk a _; rw [hSent.1 k hk]
      | some msg => exact hSent.2.2.1
    have hMbEnd : MailboxOk (runClint n smps m).irq.base.mem := by
      cases sent with
      | none => rw [hSent.1 n (Nat.le_refl _)]; exact h.mb
      | some msg =>
        obtain ⟨hLt, hEqM, _, _⟩ := hSent
        refine .inr ⟨msg, hLt, ?_, ?_⟩
        · rw [hEqM, Isolation.readU64_off (by decide) (by decide) (by decide), Isolation.readU64_on]
        · rw [hEqM, Isolation.readU64_on]
    have hKB : PreemptKernelOk .B (runClint n smps m) :=
      { satp := hSatp, pmp := hPmp, mtvec := hMtvec, x0 := by rw [hRegs], running := ⟨hHalt, hTrap⟩
        rom := fun i hi => (readU32_congr fun j hj => hMemOut n (Nat.le_refl _) _ (mailbox_disjoint_nonMb (.inr (.inr (.inl (by
          rw [inRomBytes_iff]; unfold pcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))))).trans (h.rom i hi)
        pt := fun a ha => (hMemOut n (Nat.le_refl _) a (mailbox_disjoint_nonMb (.inr (.inr (.inr (.inl ha)))))).trans (h.pt a ha)
        canary := (hMemOut n (Nat.le_refl _) _ (mailbox_disjoint_nonMb (.inr (.inr (.inr (.inr (.inl (by decide)))))))).trans h.canary
        k1 := (readU64_congr fun j hj => hMemOut n (Nat.le_refl _) _ (mailbox_disjoint_nonMb (.inr (.inr (.inr (.inr (.inl (by
          rw [inVaultFixed_iff]; right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_VAULT_K1_ADDR; simp only [BitVec.toNat_ofNat]; omega)))))))).trans h.k1
        k2 := (readU64_congr fun j hj => hMemOut n (Nat.le_refl _) _ (mailbox_disjoint_nonMb (.inr (.inr (.inr (.inr (.inl (by
          rw [inVaultFixed_iff]; right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_VAULT_K2_ADDR; simp only [BitVec.toNat_ofNat]; omega)))))))).trans h.k2
        mb := hMbEnd, mie := hMie, soft := hSoft, msip := hMsip, offset := hOff.trans h.offset }
    refine ⟨n, {
      pos := hnPos, le93 := hnLe, mode := fun k hk => (hMode k hk).1, live := fun k hk => (hMode k hk).2,
      mem := hMemOut, memB := (fun hd' => nomatch hd'), same := hSame,
      done := .inr (.inr ⟨rfl, { hKB with priv := hPriv, mstatus := hMs }, hPc, hRegs, hMepc, hMcause, hMtval, hCmp⟩) }⟩
  | haltB hd uart' hHalt hMem hSatp hUart hMie hSoft hMsip hCmp hOff =>
    subst hd
    refine ⟨n, {
      pos := hnPos, le93 := hnLe, mode := fun k hk => (hMode k hk).1, live := fun k hk => (hMode k hk).2,
      mem := fun k hk a _ => by rw [hMem k hk], memB := fun _ => hMem, same := hSame,
      done := .inl ⟨rfl, hHalt, hMie, hMem n (Nat.le_refl _), hSatp⟩ }⟩

/-! ### The course of every run -/

/-- Domain `d`'s turn at step `k`: executing U-mode, inside a trap handler for `d`, or halted in B. -/
inductive PreemptTurn (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample)
    (d : Dom) (k : Nat) : Prop where
  | user (h : PreemptUserState d (afterClint k mem r0 smps))
      (hCmp : d = .A → (afterClint k mem r0 smps).mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM)
  | kernel (j n : Nat) (ht : PreemptTrapState d (afterClint j mem r0 smps))
      (hh : PreemptHandles d (afterClint j mem r0 smps) n (fun i => smps (j + i)))
      (h1 : j ≤ k) (h2 : k < j + n)
      (hCmp : d = .A → (afterClint j mem r0 smps).mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM)
  | halted (hd : d = .B) (h : (afterClint k mem r0 smps).irq.base.halted = true)
      (hmie : (afterClint k mem r0 smps).irq.mie = 0#64)
      (hs : (afterClint k mem r0 smps).irq.base.satp = SATP_DOMB)
      (hPt : ∀ a, inPtPages a = true → (afterClint k mem r0 smps).irq.base.mem a = cleanPtMem a)
      (hCan : (afterClint k mem r0 smps).irq.base.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8)
      (hK1 : readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1)
      (hK2 : readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2)
      (hMb : MailboxOk (afterClint k mem r0 smps).irq.base.mem)

/-- Domain B enters at step `j` right after Domain A's `switch_to_B` epilogue. -/
def PreemptEntry (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (j : Nat) : Prop :=
  ∃ i n, PreemptTrapState .A (afterClint i mem r0 smps) ∧
    PreemptHandles .A (afterClint i mem r0 smps) n (fun e => smps (i + e)) ∧
    PREEMPT_BOOT_STEPS ≤ i ∧ j = i + n ∧
    PreemptUserState .B (afterClint j mem r0 smps) ∧
    (afterClint j mem r0 smps).irq.base.pc = DOMB_VA_CODE ∧
    (afterClint j mem r0 smps).irq.base.regs = (fun _ => 0#64) ∧
    (afterClint j mem r0 smps).irq.base.mepc = DOMB_VA_CODE ∧
    (afterClint j mem r0 smps).irq.base.mcause = 0#64 ∧
    (afterClint j mem r0 smps).irq.base.mtval = 0#64

private theorem trap_after_preempt_boot {mem : BitVec 64 → BitVec 8} (hRom : RomLoaded mem)
    {r0 : BitVec 5 → BitVec 64} {smps : Nat → Sample} {d : Dom} {j n k : Nat}
    (hh : PreemptHandles d (afterClint j mem r0 smps) n (fun e => smps (j + e)))
    (hk : PREEMPT_BOOT_STEPS ≤ k) (h2 : k < j + n) : PREEMPT_BOOT_STEPS ≤ j := by
  by_cases hj : PREEMPT_BOOT_STEPS ≤ j
  · exact hj
  · exfalso
    have hp := hh.mode (PREEMPT_BOOT_STEPS - j) (by omega)
    rw [← afterClint_add, show j + (PREEMPT_BOOT_STEPS - j) = PREEMPT_BOOT_STEPS by omega,
        (preempt_boot_userA mem hRom r0 smps).1.priv] at hp
    revert hp; decide

theorem PreemptTurn.step {mem : BitVec 64 → BitVec 8} (hRom : RomLoaded mem)
    {r0 : BitVec 5 → BitVec 64} {smps : Nat → Sample} {d : Dom} {k : Nat}
    (h : PreemptTurn mem r0 smps d k) (hk : PREEMPT_BOOT_STEPS ≤ k) :
    (PreemptTurn mem r0 smps d (k + 1) ∨ (d = .A ∧ PreemptEntry mem r0 smps (k + 1))) ∧
    ∀ a, inMailbox a = false → d.data a = false →
      (afterClint (k + 1) mem r0 smps).irq.base.mem a = (afterClint k mem r0 smps).irq.base.mem a := by
  have e1 : afterClint (k + 1) mem r0 smps = stepClint (smps k) (afterClint k mem r0 smps) := afterClint_add k 1 mem r0 smps
  cases h with
  | user hu hCmp =>
    obtain ⟨s1, s2, _, sCmp, _⟩ := preempt_stepUser hu (smps k)
    rw [← e1] at s1 s2 sCmp
    refine ⟨?_, fun a _ hd => s2 a hd⟩
    rcases s1 with s | s
    · exact .inl (.user s fun hd => sCmp.trans (hCmp hd))
    · obtain ⟨n, hn⟩ := preempt_handlerRuns d _ (fun e => smps (k + 1 + e)) s
      exact .inl (.kernel (k + 1) n s hn (Nat.le_refl _) (Nat.lt_add_of_pos_right hn.pos) fun hd => sCmp.trans (hCmp hd))
  | kernel j n ht hh h1 h2 hCmp =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hi : i + 1 ≤ n := by omega
    refine ⟨?_, fun a ha _ => ?_⟩
    · rcases Nat.lt_or_ge (i + 1) n with hlt | hge
      · exact .inl (.kernel j n ht hh (by omega) (by omega) hCmp)
      · have hn : n = i + 1 := by omega
        have e : afterClint (j + i + 1) mem r0 smps = runClint n (fun e => smps (j + e)) (afterClint j mem r0 smps) := by
          rw [Nat.add_assoc, afterClint_add, hn]
        rcases hh.done with x | x | x
        · obtain ⟨rfl, hH, hM, hEqM, hS⟩ := x
          exact .inl (.halted rfl (by rw [e]; exact hH) (by rw [e]; exact hM) (by rw [e]; exact hS n (Nat.le_refl _))
            (fun a ha => by rw [e, hEqM]; exact ht.pt a ha) (by rw [e, hEqM]; exact ht.canary)
            (by rw [e, hEqM]; exact ht.k1) (by rw [e, hEqM]; exact ht.k2) (by rw [e, hEqM]; exact ht.mb))
        · obtain ⟨hU, _, hC', _, _⟩ := x
          exact .inl (.user (by rw [e]; exact hU) fun hd => by rw [e]; exact hC'.trans (hCmp hd))
        · obtain ⟨rfl, hB, hPc, hRegs, hMepc, hMcause, hMtval, _⟩ := x
          exact .inr ⟨rfl, j, n, ht, hh, trap_after_preempt_boot hRom hh hk h2, by omega,
            by rw [e]; exact hB, by rw [e]; exact hPc, by rw [e]; exact hRegs,
            by rw [e]; exact hMepc, by rw [e]; exact hMcause, by rw [e]; exact hMtval⟩
    · rw [Nat.add_assoc, afterClint_add, afterClint_add, hh.mem _ hi a ha, hh.mem _ (by omega) a ha]
  | halted hd hH hMie hS hPt hCan hK1 hK2 hMb =>
    have e : afterClint (k + 1) mem r0 smps = afterClint k mem r0 smps := by
      rw [afterClint_add]; exact halted_mie0_stays hH hMie _ 1
    exact ⟨.inl (.halted hd (by rw [e]; exact hH) (by rw [e]; exact hMie) (by rw [e]; exact hS)
      (by rw [e]; exact hPt) (by rw [e]; exact hCan) (by rw [e]; exact hK1) (by rw [e]; exact hK2)
      (by rw [e]; exact hMb)), fun a _ _ => by rw [e]⟩

theorem PreemptTurn.forever_B {mem : BitVec 64 → BitVec 8} (hRom : RomLoaded mem)
    {r0 : BitVec 5 → BitVec 64} {smps : Nat → Sample} {j : Nat}
    (h : PreemptTurn mem r0 smps .B j) (hj : PREEMPT_BOOT_STEPS ≤ j) (i : Nat) :
    PreemptTurn mem r0 smps .B (j + i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rcases (ih.step hRom (by omega)).1 with x | x
    · exact x
    · cases x.1

theorem PreemptTurn.A_not_B {mem : BitVec 64 → BitVec 8} {r0 : BitVec 5 → BitVec 64}
    {smps : Nat → Sample} {k : Nat} (h : PreemptTurn mem r0 smps .A k) :
    ¬ PreemptRunning .B (afterClint k mem r0 smps) := by
  rintro ⟨h1, h2⟩
  cases h with
  | user hu _ => exact absurd (hu.satp.symm.trans h2) (by decide)
  | kernel j n _ hh h3 h4 _ =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h3
    have hm := hh.mode i (by omega)
    rw [← afterClint_add, h1] at hm; revert hm; decide
  | halted hd _ _ _ _ _ _ _ _ => cases hd

theorem PreemptTurn.kernel_invs {mem : BitVec 64 → BitVec 8} {r0 : BitVec 5 → BitVec 64}
    {smps : Nat → Sample} {d : Dom} {k : Nat} (h : PreemptTurn mem r0 smps d k) :
    (∀ a, inPtPages a = true → (afterClint k mem r0 smps).irq.base.mem a = cleanPtMem a) ∧
    (afterClint k mem r0 smps).irq.base.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
    readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1 ∧
    readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2 := by
  cases h with
  | user hu _ => exact ⟨hu.pt, hu.canary, hu.k1, hu.k2⟩
  | kernel j n ht hh h1 h2 _ =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hEq : ∀ a, inMailbox a = false → (afterClint (j + i) mem r0 smps).irq.base.mem a =
        (afterClint j mem r0 smps).irq.base.mem a := fun a ha => by
      rw [afterClint_add]; exact hh.mem i (by omega) a ha
    refine ⟨fun a ha => (hEq a (mailbox_disjoint_nonMb (.inr (.inr (.inr (.inl ha)))))).trans (ht.pt a ha),
      (hEq _ (mailbox_disjoint_nonMb (.inr (.inr (.inr (.inr (.inl (by decide)))))))).trans ht.canary,
      (readU64_congr fun b hb => hEq _ (mailbox_disjoint_nonMb (.inr (.inr (.inr (.inr (.inl (by
        rw [inVaultFixed_iff]; right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_VAULT_K1_ADDR; simp only [BitVec.toNat_ofNat]; omega)))))))).trans ht.k1,
      (readU64_congr fun b hb => hEq _ (mailbox_disjoint_nonMb (.inr (.inr (.inr (.inr (.inl (by
        rw [inVaultFixed_iff]; right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_VAULT_K2_ADDR; simp only [BitVec.toNat_ofNat]; omega)))))))).trans ht.k2⟩
  | halted _ _ _ _ hPt hCan hK1 hK2 _ => exact ⟨hPt, hCan, hK1, hK2⟩

/-- **The course of every run from reset:** after boot (`9340` steps), either it is still Domain A's
    turn, or Domain A transitioned once to Domain B at step `j` and it is Domain B's turn forever. -/
theorem preempt_course {mem : BitVec 64 → BitVec 8} (hRom : RomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (k : Nat) (hk : PREEMPT_BOOT_STEPS ≤ k) :
    (∀ i, PREEMPT_BOOT_STEPS ≤ i → i ≤ k → PreemptTurn mem r0 smps .A i) ∨
    ∃ j, PREEMPT_BOOT_STEPS < j ∧ j ≤ k ∧ PreemptEntry mem r0 smps j ∧
      (∀ i, PREEMPT_BOOT_STEPS ≤ i → i < j → PreemptTurn mem r0 smps .A i) ∧
      ∀ i, j ≤ i → PreemptTurn mem r0 smps .B i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction n with
  | zero =>
    refine .inl fun i h1 h2 => ?_
    obtain rfl : i = PREEMPT_BOOT_STEPS := by omega
    have hB := preempt_boot_userA mem hRom r0 smps
    exact .user hB.1 (fun _ => hB.2.2.2.2.2.2.2.2.1)
  | succ n ih =>
    rcases ih (by omega) with h | ⟨j, h0, h1, h2⟩
    · rcases ((h _ (by omega) (Nat.le_refl _)).step hRom (by omega)).1 with x | ⟨_, x⟩
      · refine .inl fun i h1 h2 => ?_
        rcases Nat.lt_or_ge (PREEMPT_BOOT_STEPS + n) i with hi | hi
        · obtain rfl : i = PREEMPT_BOOT_STEPS + n + 1 := by omega
          exact x
        · exact h i h1 hi
      · refine .inr ⟨_, by omega, Nat.le_refl _, x, fun i h1 h2 => h i h1 (by omega), fun i hi => ?_⟩
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi
        obtain ⟨_, _, _, _, _, _, hB, _, _, _, _, _⟩ := x
        exact (PreemptTurn.user hB (fun e => nomatch e)).forever_B hRom (by omega) e
    · exact .inr ⟨j, h0, by omega, h2⟩

theorem entry_iff_BStarts {mem : BitVec 64 → BitVec 8} (hRom : RomLoaded mem)
    {r0 : BitVec 5 → BitVec 64} {smps : Nat → Sample} {j : Nat} :
    PreemptEntry mem r0 smps j ↔ PreemptBStarts j mem r0 smps := by
  constructor
  · intro hE
    obtain ⟨i, n, ht, hh, hi, rfl, hB, _, _, _, _, _⟩ := hE
    refine ⟨⟨hB.priv, hB.satp⟩, fun k hk => ?_⟩
    rcases Nat.lt_or_ge k PREEMPT_BOOT_STEPS with hlt | hge
    · intro hR; have hp := ((preempt_boot_userA mem hRom r0 smps).2.2.2.2.2.2.2.2.2.1 k hlt).1
      rw [hR.1] at hp; exact absurd hp (by decide)
    · rcases preempt_course hRom r0 smps (i + n) (by omega) with hA | ⟨j', _, hj', hE', hPre, hPost⟩
      · exact (hA k hge (by omega)).A_not_B
      · rcases Nat.lt_or_ge k j' with h1 | h1
        · exact (hPre k hge h1).A_not_B
        · exfalso
          obtain ⟨i', n', _, _, _, hj'eq, hB', _, _, _, _, _⟩ := hE'
          rcases Nat.lt_or_ge j' i with hlt' | hge'
          · have hBi := hPost i (by omega)
            cases hBi with
            | user hu _ => exact absurd (hu.satp.symm.trans ht.satp) (by decide)
            | kernel j1 n1 ht1 hh1 h1 h2 _ =>
                have hSatpI : (afterClint i mem r0 smps).irq.base.satp = SATP_DOMB := by
                  rcases hh1.done with ⟨_, _, _, _, hS⟩ | ⟨_, _, _, _, hS⟩ | ⟨hba, _⟩
                  · have := hS (i - j1) (by omega); rw [← afterClint_add, show j1 + (i - j1) = i by omega] at this; exact this
                  · have := hS (i - j1) (by omega); rw [← afterClint_add, show j1 + (i - j1) = i by omega] at this; exact this
                  · cases hba
                exact absurd (hSatpI.symm.trans ht.satp) (by decide)
            | halted _ _ _ hs _ _ _ _ _ => exact absurd (hs.symm.trans ht.satp) (by decide)
          · by_cases hEq : j' = i + n
            · omega
            · have hm := hh.mode (j' - i) (by omega)
              rw [← afterClint_add, show i + (j' - i) = j' by omega, hB'.priv] at hm
              exact absurd hm (by decide)
  · intro ⟨hR, hFirst⟩
    have hj : PREEMPT_BOOT_STEPS ≤ j := Classical.byContradiction fun hlt => by
      have hp := ((preempt_boot_userA mem hRom r0 smps).2.2.2.2.2.2.2.2.2.1 j (by omega)).1
      rw [hR.1] at hp; exact absurd hp (by decide)
    rcases preempt_course hRom r0 smps j hj with hA | ⟨j', _, hj', hE', _, _⟩
    · exact absurd hR (hA j hj (Nat.le_refl _)).A_not_B
    · rcases Nat.eq_or_lt_of_le hj' with rfl | hlt
      · exact hE'
      · obtain ⟨_, _, _, _, _, _, hB', _, _, _, _, _⟩ := hE'
        exact absurd ⟨hB'.priv, hB'.satp⟩ (hFirst j' hlt)

/-! ### (a) Reset-clean integrity -/

private theorem mem_stays_turn {mem : BitVec 64 → BitVec 8} (hRom : RomLoaded mem)
    {r0 : BitVec 5 → BitVec 64} {smps : Nat → Sample} {d : Dom} {a : BitVec 64}
    (h1 : inMailbox a = false) (h2 : d.data a = false) {j : Nat} (hj : PREEMPT_BOOT_STEPS ≤ j)
    (i : Nat) (h : ∀ e, e < i → PreemptTurn mem r0 smps d (j + e)) :
    (afterClint (j + i) mem r0 smps).irq.base.mem a = (afterClint j mem r0 smps).irq.base.mem a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih fun e he => h e (by omega)]
    exact ((h i (by omega)).step hRom (by omega)).2 a h1 h2

private theorem boot_non_pt_vault_stays {mem : BitVec 64 → BitVec 8} (hRom : RomLoaded mem)
    {r0 : BitVec 5 → BitVec 64} {smps : Nat → Sample} {k : Nat} (hk : k ≤ PREEMPT_BOOT_STEPS)
    {a : BitVec 64} (h : Dom.A.own a = true ∨ Dom.B.own a = true ∨ inRomBytes a = true ∨ inUnusedDram a = true) :
    (afterClint k mem r0 smps).irq.base.mem a = mem a := by
  have hDisj : inPtPages a = false ∧ inVaultFixed a = false ∧ inMailbox a = false := by
    refine ⟨?_, ?_, mailbox_disjoint_nonMb ?_⟩
    · rw [← Bool.not_eq_true, inPtPages_iff]
      rcases h with h | h | h | h
      · rw [own_nat] at h; dsimp only at h; omega
      · rw [own_nat] at h; dsimp only at h; omega
      · rw [inRomBytes_iff] at h; omega
      · unfold inUnusedDram visibleToKernel at h; simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
        intro hp; have := (inPtPages_iff a).mpr hp; rw [this] at h; exact absurd h.2.2.1.1.2 (by decide)
    · rw [← Bool.not_eq_true, inVaultFixed_iff]
      rcases h with h | h | h | h
      · rw [own_nat] at h; dsimp only at h; omega
      · rw [own_nat] at h; dsimp only at h; omega
      · rw [inRomBytes_iff] at h; omega
      · unfold inUnusedDram visibleToKernel at h; simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
        intro hv; have := (inVaultFixed_iff a).mpr hv; rw [this] at h; exact absurd h.2.2.1.2 (by decide)
    · rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr (.inr h))))
  exact (preempt_boot_userA mem hRom r0 smps).2.2.2.2.2.2.2.2.2.2 k hk a hDisj.1 hDisj.2.1 hDisj.2.2

/-- **Reset-clean integrity (Roadmap #2a):** for ANY initial RAM `mem` with `RomLoaded mem`, ANY
    initial GPRs `r0`, ANY sample stream `smps`, and EVERY step `k`:
    1. ROM bytes, both domains' code pages, and ALL unused DRAM bytes NEVER change (`= mem a`).
    2. Domain B's memory stays `= mem a` up to and including the step before Domain B starts.
    3. Once Domain B starts at step `j`, Domain A's memory AND the mailbox stay as at step `j` forever.
    4. From `PREEMPT_BOOT_STEPS` onwards, all 6 Sv39 page-table pages equal `cleanPtMem` and Vault
       canary (`0xA5`), `K1`, and `K2` are intact. -/
theorem preempt_integrity (mem : BitVec 64 → BitVec 8) (hRom : RomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (k : Nat) :
    (∀ a, Dom.A.code a = true ∨ Dom.B.code a = true ∨ inRomBytes a = true ∨ inUnusedDram a = true →
      (afterClint k mem r0 smps).irq.base.mem a = mem a) ∧
    ((∀ i, i < k → ¬ PreemptRunning .B (afterClint i mem r0 smps)) →
      ∀ a, Dom.B.own a = true → (afterClint k mem r0 smps).irq.base.mem a = mem a) ∧
    (∀ j, j ≤ k → PreemptRunning .B (afterClint j mem r0 smps) →
      ∀ a, Dom.B.data a = false → (afterClint k mem r0 smps).irq.base.mem a = (afterClint j mem r0 smps).irq.base.mem a) ∧
    (PREEMPT_BOOT_STEPS ≤ k →
      (∀ a, inPtPages a = true → (afterClint k mem r0 smps).irq.base.mem a = cleanPtMem a) ∧
      (afterClint k mem r0 smps).irq.base.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
      readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1 ∧
      readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2) := by
  have hFixedBoot : ∀ a, Dom.A.code a = true ∨ Dom.B.code a = true ∨ inRomBytes a = true ∨ inUnusedDram a = true →
      (afterClint PREEMPT_BOOT_STEPS mem r0 smps).irq.base.mem a = mem a := fun a ha =>
    boot_non_pt_vault_stays hRom (Nat.le_refl _) (by
      rcases ha with h | h | h | h
      · exact .inl (by unfold Dom.own; rw [h]; rfl)
      · exact .inr (.inl (by unfold Dom.own; rw [h]; rfl))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h)))
  have hFixedDisj : ∀ a, Dom.A.code a = true ∨ Dom.B.code a = true ∨ inRomBytes a = true ∨ inUnusedDram a = true →
      inMailbox a = false ∧ ∀ (d : Dom), d.data a = false := fun a ha => by
    refine ⟨mailbox_disjoint_nonMb ?_, fun d => ?_⟩
    · rcases ha with h | h | h | h
      · exact .inl (by unfold Dom.own; rw [h]; rfl)
      · exact .inr (.inl (by unfold Dom.own; rw [h]; rfl))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr (.inr h))))
    · rcases ha with h | h | h | h
      · exact data_disjoint_code d .A h
      · exact data_disjoint_code d .B h
      · exact data_disjoint_visible d (by unfold visibleToKernel; simp [h])
      · exact data_disjoint_unused d h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    by_cases hle : k ≤ PREEMPT_BOOT_STEPS
    · exact boot_non_pt_vault_stays hRom hle (by
        rcases ha with h | h | h | h
        · exact .inl (by unfold Dom.own; rw [h]; rfl)
        · exact .inr (.inl (by unfold Dom.own; rw [h]; rfl))
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h)))
    · have hlt : PREEMPT_BOOT_STEPS < k := Nat.lt_of_not_ge hle
      obtain ⟨hMb, hData⟩ := hFixedDisj a ha
      rcases preempt_course hRom r0 smps k (Nat.le_of_lt hlt) with hA | ⟨j, hj0, hjk, _, hPre, hPost⟩
      · rw [show k = PREEMPT_BOOT_STEPS + (k - PREEMPT_BOOT_STEPS) by omega]
        exact (mem_stays_turn hRom hMb (hData .A) (Nat.le_refl _) _ fun e he => hA _ (by omega) (by omega)).trans (hFixedBoot a ha)
      · rw [show k = j + (k - j) by omega]
        have hB := mem_stays_turn hRom hMb (hData .B) (Nat.le_of_lt hj0) (k - j) fun e _ => hPost _ (by omega)
        have hA' : (afterClint j mem r0 smps).irq.base.mem a = (afterClint PREEMPT_BOOT_STEPS mem r0 smps).irq.base.mem a := by
          rw [show j = PREEMPT_BOOT_STEPS + (j - PREEMPT_BOOT_STEPS) by omega]
          exact mem_stays_turn hRom hMb (hData .A) (Nat.le_refl _) _ fun e he => hPre _ (by omega) (by omega)
        exact hB.trans (hA'.trans (hFixedBoot a ha))
  · intro hNoB a ha
    by_cases hle : k ≤ PREEMPT_BOOT_STEPS
    · exact boot_non_pt_vault_stays hRom hle (.inr (.inl ha))
    · have hlt : PREEMPT_BOOT_STEPS < k := Nat.lt_of_not_ge hle
      have hMb := mailbox_disjoint_nonMb (.inr (.inl ha))
      have hDa := data_disjoint_other .A ha
      rcases preempt_course hRom r0 smps k (Nat.le_of_lt hlt) with hA | ⟨j, hj0, hjk, hE, hPre, _⟩
      · rw [show k = PREEMPT_BOOT_STEPS + (k - PREEMPT_BOOT_STEPS) by omega]
        exact (mem_stays_turn hRom hMb hDa (Nat.le_refl _) _ fun e he => hA _ (by omega) (by omega)).trans
          (boot_non_pt_vault_stays hRom (Nat.le_refl _) (.inr (.inl ha)))
      · rcases Nat.eq_or_lt_of_le hjk with rfl | hlt'
        · rw [show j = PREEMPT_BOOT_STEPS + (j - PREEMPT_BOOT_STEPS) by omega]
          exact (mem_stays_turn hRom hMb hDa (Nat.le_refl _) _ fun e he => hPre _ (by omega) (by omega)).trans
            (boot_non_pt_vault_stays hRom (Nat.le_refl _) (.inr (.inl ha)))
        · obtain ⟨_, _, _, _, _, _, hB, _, _, _, _, _⟩ := hE
          exact absurd ⟨hB.priv, hB.satp⟩ (hNoB j hlt')
  · intro j hjk hBj a ha
    have hj : PREEMPT_BOOT_STEPS ≤ j := Classical.byContradiction fun hlt => by
      have hp := ((preempt_boot_userA mem hRom r0 smps).2.2.2.2.2.2.2.2.2.1 j (by omega)).1
      rw [hBj.1] at hp; exact absurd hp (by decide)
    rcases preempt_course hRom r0 smps j hj with hA | ⟨j0, hj0, hj0j, _, _, hPost⟩
    · exact absurd hBj (hA j hj (Nat.le_refl _)).A_not_B
    · -- During B's turn, mailbox NEVER changes either!
      have hBStep : ∀ e, (afterClint (j + e + 1) mem r0 smps).irq.base.mem a =
          (afterClint (j + e) mem r0 smps).irq.base.mem a := by
        intro e
        have hT := hPost (j + e) (by omega)
        have e1 : afterClint (j + e + 1) mem r0 smps = stepClint (smps (j + e)) (afterClint (j + e) mem r0 smps) :=
          afterClint_add (j + e) 1 mem r0 smps
        cases hT with
        | user hu _ => rw [e1]; exact (preempt_stepUser hu (smps (j + e))).2.1 a ha
        | kernel j1 n1 ht1 hh1 h1 h2 _ =>
          obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h1
          rw [hi, Nat.add_assoc, afterClint_add, afterClint_add, hh1.memB rfl (i + 1) (by omega), hh1.memB rfl i (by omega)]
        | halted _ hH hMie _ _ _ _ _ _ =>
          rw [e1]; rw [show stepClint (smps (j + e)) (afterClint (j + e) mem r0 smps) =
            runClint 1 (fun _ => smps (j + e)) (afterClint (j + e) mem r0 smps) from rfl,
            halted_mie0_stays hH hMie _ 1]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
      induction d with
      | zero => rfl
      | succ d ih => rw [← Nat.add_assoc, hBStep d, ih (by omega)]
  · intro hk
    rcases preempt_course hRom r0 smps k hk with hA | ⟨j, _, hjk, _, _, hPost⟩
    · exact (hA k hk (Nat.le_refl _)).kernel_invs
    · exact (hPost k hjk).kernel_invs

/-! ### Byte-extraction helpers for memory-region equality -/

private theorem byte_of_readU32_eq {m1 m2 : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : readU32 m1 a = readU32 m2 a) (j : Nat) (hj : j < 4) :
    m1 (a + BitVec.ofNat 64 j) = m2 (a + BitVec.ofNat 64 j) := by
  have hExt := congrArg (fun w : BitVec 32 => (w >>> (8 * j)).extractLsb' 0 8) h
  have hProj : ∀ (b3 b2 b1 b0 : BitVec 8) (i : Nat), i < 4 →
      (((b3 ++ b2 ++ b1 ++ b0) : BitVec 32) >>> (8 * i)).extractLsb' 0 8 =
        match i with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3 := by
    intro b3 b2 b1 b0 i hi
    have h8 : ∀ {n : Nat} (x : BitVec 8) (y : BitVec n) (m : Nat), m < 8 → (y ++ x).getLsbD m = x.getLsbD m := by
      intro n x y m hm; simp [BitVec.getLsbD_append, hm]
    have hHi : ∀ {n : Nat} (x : BitVec 8) (y : BitVec n) (m : Nat), 8 ≤ m → (y ++ x).getLsbD m = y.getLsbD (m - 8) := by
      intro n x y m hm; simp [BitVec.getLsbD_append, show ¬(m < 8) by omega]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]
    match i, hi with
    | 0, _ => rw [h8 _ _ _ (by omega)]; congr 1; omega
    | 1, _ => rw [hHi _ _ _ (by omega), h8 _ _ _ (by omega)]; congr 1; omega
    | 2, _ => rw [hHi _ _ _ (by omega), hHi _ _ _ (by omega), h8 _ _ _ (by omega)]; congr 1; omega
    | 3, _ => rw [hHi _ _ _ (by omega), hHi _ _ _ (by omega), hHi _ _ _ (by omega)]; congr 1; omega
    | n + 4, h => omega
  unfold readU32 at hExt
  rw [hProj _ _ _ _ j hj, hProj _ _ _ _ j hj] at hExt
  match j, hj with
  | 0, _ => simpa [BitVec.add_zero] using hExt
  | 1, _ | 2, _ | 3, _ => exact hExt
  | n + 4, h => omega

private theorem bv_append_lo {n : Nat} (y : BitVec n) (x : BitVec 8) {m : Nat} (hm : m < 8) :
    (y ++ x).getLsbD m = x.getLsbD m := by simp [BitVec.getLsbD_append, hm]

private theorem bv_append_hi {n : Nat} (y : BitVec n) (x : BitVec 8) {m : Nat} (hm : 8 ≤ m) :
    (y ++ x).getLsbD m = y.getLsbD (m - 8) := by simp [BitVec.getLsbD_append, show ¬(m < 8) by omega]

private theorem bv8_append_eq {w : Nat} {a1 a2 : BitVec w} {b1 b2 : BitVec 8}
    (h : a1 ++ b1 = a2 ++ b2) : a1 = a2 ∧ b1 = b2 := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun x => x.getLsbD (k + 8)) h
    simpa [BitVec.getLsbD_append, show ¬(k + 8 < 8) by omega, show k + 8 - 8 = k by omega] using h1
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun x => x.getLsbD k) h
    simpa [BitVec.getLsbD_append, hk] using h1

private theorem byte_of_readU64_eq {m1 m2 : BitVec 64 → BitVec 8} {a1 a2 : BitVec 64}
    (h : readU64 m1 a1 = readU64 m2 a2) (j : Nat) (hj : j < 8) :
    m1 (a1 + BitVec.ofNat 64 j) = m2 (a2 + BitVec.ofNat 64 j) := by
  unfold readU64 at h
  obtain ⟨h, h0⟩ := bv8_append_eq h
  obtain ⟨h, h1⟩ := bv8_append_eq h
  obtain ⟨h, h2⟩ := bv8_append_eq h
  obtain ⟨h, h3⟩ := bv8_append_eq h
  obtain ⟨h, h4⟩ := bv8_append_eq h
  obtain ⟨h, h5⟩ := bv8_append_eq h
  obtain ⟨h7, h6⟩ := bv8_append_eq h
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

private theorem romLoaded_bytes_eq {m1 m2 : BitVec 64 → BitVec 8}
    (h1 : RomLoaded m1) (h2 : RomLoaded m2) {a : BitVec 64} (ha : inRomBytes a = true) :
    m1 a = m2 a := by
  have hb := (inRomBytes_iff a).mp ha
  obtain ⟨i, hiEq⟩ : ∃ i, i = (a.toNat - 0x80000000) / 4 := ⟨_, rfl⟩
  obtain ⟨j, hjEq⟩ : ∃ j, j = (a.toNat - 0x80000000) % 4 := ⟨_, rfl⟩
  have hi : i < 275 := by omega
  have hj : j < 4 := by omega
  have hEqA : a = pcOf i + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    unfold pcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hEqA]
  exact byte_of_readU32_eq (Eq.trans (h1 i hi) (h2 i hi).symm) j hj

/-! ### Confidentiality (`preempt_A_learns_nothing`, `preempt_B_learns_only_the_message`) -/

/-- Unified synchronized strong-induction non-interference lemma for both domains. -/
private theorem preempt_sync_step {d : Dom} {u v : List (BitVec 8)} :
    ∀ (N : Nat) (m1 m2 : ClintState) (smps1 smps2 : Nat → Sample),
      PreemptUserState d m1 → PreemptUserState d m2 →
      PreemptSame (hiddenFor d) u v m1 m2 →
      (d = .B ∨ ∀ i, i < N →
        BitVec.ult (smps1 i).tick m1.mtimecmp = BitVec.ult (smps2 i).tick m2.mtimecmp) →
      (d = .B ∨ ∀ i, i ≤ N → ¬ PreemptRunning .B (runClint i smps1 m1)) →
      PreemptSame (hiddenFor d) u v (runClint N smps1 m1) (runClint N smps2 m2) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro m1 m2 smps1 smps2 h1 h2 hSame hTicks hNoB
    cases N with
    | zero => exact hSame
    | succ M =>
      have hTick0 : d = .B ∨ BitVec.ult (smps1 0).tick m1.mtimecmp = BitVec.ult (smps2 0).tick m2.mtimecmp := by
        rcases hTicks with rfl | ht
        · exact .inl rfl
        · exact .inr (ht 0 (Nat.zero_lt_succ M))
      have hSame1 := preempt_stepUserSame (fun _ => own_not_hidden d) h1 h2 hSame (smps1 0) (smps2 0) hTick0
      obtain ⟨hSt1, _, _, hCmp1, _⟩ := preempt_stepUser h1 (smps1 0)
      obtain ⟨hSt2, _, _, hCmp2, _⟩ := preempt_stepUser h2 (smps2 0)
      show PreemptSame (hiddenFor d) u v
        (runClint M (fun j => smps1 (j + 1)) (stepClint (smps1 0) m1))
        (runClint M (fun j => smps2 (j + 1)) (stepClint (smps2 0) m2))
      rcases hSt1 with hu1 | ht1
      · rcases hSt2 with hu2 | ht2
        · refine ih M (Nat.lt_succ_self M) _ _ _ _ hu1 hu2 hSame1 ?_ ?_
          · rcases hTicks with rfl | ht
            · exact .inl rfl
            · exact .inr fun i hi => by rw [hCmp1, hCmp2]; exact ht (i + 1) (Nat.succ_lt_succ hi)
          · rcases hNoB with rfl | hnb
            · exact .inl rfl
            · exact .inr fun i hi => hnb (i + 1) (Nat.succ_le_succ hi)
        · exfalso; have hp := hSame1.base.priv; rw [hu1.priv, ht2.priv] at hp; revert hp; decide
      · rcases hSt2 with hu2 | ht2
        · exfalso; have hp := hSame1.base.priv; rw [ht1.priv, hu2.priv] at hp; revert hp; decide
        · obtain ⟨n1, hh1⟩ := preempt_handlerRuns d (stepClint (smps1 0) m1) (fun j => smps1 (j + 1)) ht1
          by_cases hle : M ≤ n1
          · exact hh1.same (hiddenFor d) u v (stepClint (smps2 0) m2) (fun j => smps2 (j + 1))
              (fun _ => visible_not_hidden d) ht2 hSame1 M hle
          · have hlt : n1 < M := Nat.lt_of_not_ge hle
            have hSameN := hh1.same (hiddenFor d) u v (stepClint (smps2 0) m2) (fun j => smps2 (j + 1))
              (fun _ => visible_not_hidden d) ht2 hSame1 n1 (Nat.le_refl _)
            rw [show M = n1 + (M - n1) by omega, runClint_add, runClint_add]
            rcases hh1.done with ⟨hd, hH1, hMie1, _, _⟩ | ⟨hu1', _, hCmp1', _, _⟩ | ⟨hd, hB1, _, _, _, _, _, _⟩
            · have hH2 : (runClint n1 (fun j => smps2 (j + 1)) (stepClint (smps2 0) m2)).irq.base.halted = true :=
                hSameN.base.halted.symm.trans hH1
              have hMie2 : (runClint n1 (fun j => smps2 (j + 1)) (stepClint (smps2 0) m2)).irq.mie = 0#64 :=
                hSameN.mie.symm.trans hMie1
              rw [halted_mie0_stays hH1 hMie1, halted_mie0_stays hH2 hMie2]
              exact hSameN
            · obtain ⟨n2, hh2⟩ := preempt_handlerRuns d (stepClint (smps2 0) m2) (fun j => smps2 (j + 1)) ht2
              have hnEq : n2 = n1 := Classical.byContradiction fun hne => by
                rcases Nat.lt_or_gt_of_ne hne with hlt2 | hgt2
                · have hm1 := hh1.mode n2 hlt2
                  have hl1 := hh1.live n2 hlt2
                  have hs := hh1.same (hiddenFor d) u v (stepClint (smps2 0) m2) (fun j => smps2 (j + 1))
                    (fun _ => visible_not_hidden d) ht2 hSame1 n2 (Nat.le_of_lt hlt2)
                  rcases hh2.done with ⟨_, hH2, _, _, _⟩ | ⟨hu2', _, _, _, _⟩ | ⟨_, hB2, _, _, _, _, _, _⟩
                  · have := hs.base.halted; rw [hl1, hH2] at this; cases this
                  · have := hs.base.priv; rw [hm1, hu2'.priv] at this; revert this; decide
                  · have := hs.base.priv; rw [hm1, hB2.priv] at this; revert this; decide
                · have hm2 := hh2.mode n1 hgt2
                  have := hSameN.base.priv; rw [hu1'.priv, hm2] at this; revert this; decide
              subst hnEq
              rcases hh2.done with ⟨_, hH2, _, _, _⟩ | ⟨hu2', _, hCmp2', _, _⟩ | ⟨hd, hB2, _, _, _, _, _, _⟩
              · exfalso; have := hSameN.base.halted; rw [hu1'.running.1, hH2] at this; cases this
              · refine ih (M - n2) (by have := hh2.pos; omega) _ _ _ _ hu1' hu2' hSameN ?_ ?_
                · rcases hTicks with rfl | ht
                  · exact .inl rfl
                  · exact .inr fun i hi => by
                      rw [hCmp1', hCmp1, hCmp2', hCmp2]
                      rw [show n2 + i + 1 = 1 + n2 + i by omega]; exact ht (1 + n2 + i) (by omega)
                · rcases hNoB with rfl | hnb
                  · exact .inl rfl
                  · exact .inr fun i hi => by
                      have := hnb (1 + n2 + i) (by omega)
                      rw [show 1 + n2 + i = 1 + (n2 + i) by omega, runClint_add 1 (n2 + i), runClint_add n2 i] at this
                      have hS1 : (fun k => smps1 (1 + k)) = (fun j => smps1 (j + 1)) := funext fun _ => by congr 1; omega
                      have hS2 : (fun k => smps1 (1 + (n2 + k))) = (fun k => smps1 (n2 + k + 1)) := funext fun _ => by congr 1; omega
                      rwa [hS1, hS2] at this
              · exfalso; subst hd
                have := hSameN.base.satp; rw [hu1'.satp, hB2.satp] at this; revert this; decide
            · exfalso
              rcases hNoB with hba | hnb
              · rw [hd] at hba; cases hba
              · have := hnb (1 + n1) (by omega)
                apply this
                rw [runClint_add 1 n1]
                have hS1 : (fun k => smps1 (1 + k)) = (fun j => smps1 (j + 1)) := funext fun _ => by congr 1; omega
                rw [hS1]
                exact ⟨hB1.priv, hB1.satp⟩

private theorem preempt_boot_same {mem1 mem2 : BitVec 64 → BitVec 8}
    (hRom1 : RomLoaded mem1) (hRom2 : RomLoaded mem2)
    (hA : ∀ a, Dom.A.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) (smps1 smps2 : Nat → Sample) :
    PreemptSame (hiddenFor .A) [] []
      (afterClint PREEMPT_BOOT_STEPS mem1 r0 smps1) (afterClint PREEMPT_BOOT_STEPS mem2 r0' smps2) := by
  have hb1 := preempt_boot_userA mem1 hRom1 r0 smps1
  have hb2 := preempt_boot_userA mem2 hRom2 r0' smps2
  have hu1 := hb1.1; have hu2 := hb2.1
  have hMemEq : ∀ a, inDram a = true → hiddenFor .A a = false →
      (afterClint PREEMPT_BOOT_STEPS mem1 r0 smps1).irq.base.mem a =
      (afterClint PREEMPT_BOOT_STEPS mem2 r0' smps2).irq.base.mem a := by
    intro a _ hVis
    unfold hiddenFor visibleToKernel at hVis
    simp only [Bool.not_eq_false', Bool.or_eq_true] at hVis
    rcases hVis with hOwn | ((hRom | hPt) | hVf) | hMb
    · rw [hb1.2.2.2.1, hb2.2.2.2.1]
      have h1 : inPtPages a = false := by rw [← Bool.not_eq_true, inPtPages_iff]; rw [own_nat] at hOwn; dsimp only at hOwn; omega
      have h2 : inVaultFixed a = false := by rw [← Bool.not_eq_true, inVaultFixed_iff]; rw [own_nat] at hOwn; dsimp only at hOwn; omega
      have h3 : inMailbox a = false := mailbox_disjoint_nonMb (.inl hOwn)
      rw [bootInitMem_outside mem1 h1 h2 h3, bootInitMem_outside mem2 h1 h2 h3]
      exact hA a hOwn
    · exact romLoaded_bytes_eq hu1.rom hu2.rom hRom
    · rw [hu1.pt a hPt, hu2.pt a hPt]
    · rw [inVaultFixed_iff] at hVf
      rcases hVf with hCan | ⟨hLo, hHi⟩
      · have he : a = STAGE3_VAULT_CANARY_ADDR := BitVec.eq_of_toNat_eq hCan
        rw [he, hu1.canary, hu2.canary]
      · by_cases hK1 : a.toNat < 0x80001028
        · have he : a = STAGE3_VAULT_K1_ADDR + BitVec.ofNat 64 (a.toNat - 0x80001020) := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_VAULT_K1_ADDR; simp only [BitVec.toNat_ofNat]; omega
          rw [he]; exact byte_of_readU64_eq (hu1.k1.trans hu2.k1.symm) _ (by omega)
        · have he : a = STAGE3_VAULT_K2_ADDR + BitVec.ofNat 64 (a.toNat - 0x80001028) := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_VAULT_K2_ADDR; simp only [BitVec.toNat_ofNat]; omega
          rw [he]; exact byte_of_readU64_eq (hu1.k2.trans hu2.k2.symm) _ (by omega)
    · rw [inMailbox_iff] at hMb
      have hV1 := bootInitMem_vault mem1; have hV2 := bootInitMem_vault mem2
      rw [hb1.2.2.2.1, hb2.2.2.2.1]
      by_cases hM : a.toNat < 0x80001048
      · have he : a = STAGE3_IPC_MSG_ADDR + BitVec.ofNat 64 (a.toNat - 0x80001040) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_ofNat]; omega
        rw [he]; exact byte_of_readU64_eq (hV1.2.2.2.1.trans hV2.2.2.2.1.symm) _ (by omega)
      · have he : a = STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 (a.toNat - 0x80001048) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_ofNat]; omega
        rw [he]; exact byte_of_readU64_eq (hV1.2.2.2.2.trans hV2.2.2.2.2.symm) _ (by omega)
  exact {
    base := {
      pc := hb1.2.1.trans hb2.2.1.symm
      regs := hb1.2.2.1.trans hb2.2.2.1.symm
      mem := hMemEq
      pmpcfg0 := hu1.pmp.1.trans hu2.pmp.1.symm
      pmpaddr0 := hu1.pmp.2.1.trans hu2.pmp.2.1.symm
      pmpaddr1 := hu1.pmp.2.2.1.trans hu2.pmp.2.2.1.symm
      pmpaddr2 := hu1.pmp.2.2.2.1.trans hu2.pmp.2.2.2.1.symm
      pmpaddr3 := hu1.pmp.2.2.2.2.1.trans hu2.pmp.2.2.2.2.1.symm
      pmpaddr4 := hu1.pmp.2.2.2.2.2.1.trans hu2.pmp.2.2.2.2.2.1.symm
      pmpaddr5 := hu1.pmp.2.2.2.2.2.2.1.trans hu2.pmp.2.2.2.2.2.2.1.symm
      pmpaddr6 := hu1.pmp.2.2.2.2.2.2.2.1.trans hu2.pmp.2.2.2.2.2.2.2.1.symm
      pmpaddr7 := hu1.pmp.2.2.2.2.2.2.2.2.trans hu2.pmp.2.2.2.2.2.2.2.2.symm
      mstatus := hu1.mstatus.trans hu2.mstatus.symm
      mtvec := hu1.mtvec.trans hu2.mtvec.symm
      mepc := hb1.2.2.2.2.2.1.trans hb2.2.2.2.2.2.1.symm
      mcause := hb1.2.2.2.2.2.2.1.trans hb2.2.2.2.2.2.2.1.symm
      mtval := hb1.2.2.2.2.2.2.2.1.trans hb2.2.2.2.2.2.2.2.1.symm
      satp := hu1.satp.trans hu2.satp.symm
      priv := hu1.priv.trans hu2.priv.symm
      halted := hu1.running.1.trans hu2.running.1.symm
      trapped := hu1.running.2.trans hu2.running.2.symm
      uart := ⟨[], by simp [hb1.2.2.2.2.1], by simp [hb2.2.2.2.2.1]⟩ }
    mie := hu1.mie.trans hu2.mie.symm
    soft := hu1.soft.trans hu2.soft.symm
    msip := hu1.msip.trans hu2.msip.symm
    offset := hu1.offset.trans hu2.offset.symm }

/-- **Confidentiality for Domain A (zero unused-RAM assumption, arbitrary initial GPRs):**
    while Domain B has not started, Domain A's entire architectural state, own memory, kernel state,
    and UART output are completely independent of Domain B, all unused RAM, initial GPRs `r0`, and
    external interrupts (for any pair of schedules with matching timer-expiry steps up to `k`). -/
theorem preempt_A_learns_nothing {mem1 mem2 : BitVec 64 → BitVec 8}
    (hRom1 : RomLoaded mem1) (hRom2 : RomLoaded mem2)
    (hA : ∀ a, Dom.A.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) (smps1 smps2 : Nat → Sample)
    (k : Nat) (hk : PREEMPT_BOOT_STEPS ≤ k)
    (hNoB : ∀ i, i ≤ k → ¬ PreemptRunning .B (afterClint i mem1 r0 smps1))
    (hTicks : ∀ i, PREEMPT_BOOT_STEPS ≤ i → i < k →
      BitVec.ult (smps1 i).tick ((smps1 9331).tick + PREEMPT_QUANTUM) =
      BitVec.ult (smps2 i).tick ((smps2 9331).tick + PREEMPT_QUANTUM)) :
    PreemptSame (hiddenFor .A) [] [] (afterClint k mem1 r0 smps1) (afterClint k mem2 r0' smps2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [afterClint_add, afterClint_add]
  have hb1 := preempt_boot_userA mem1 hRom1 r0 smps1
  have hb2 := preempt_boot_userA mem2 hRom2 r0' smps2
  refine preempt_sync_step n _ _ _ _ hb1.1 hb2.1 (preempt_boot_same hRom1 hRom2 hA r0 r0' smps1 smps2)
    (.inr fun i hi => ?_) (.inr fun i hi => ?_)
  · rw [hb1.2.2.2.2.2.2.2.2.1, hb2.2.2.2.2.2.2.2.2.1]
    exact hTicks (PREEMPT_BOOT_STEPS + i) (by omega) (by omega)
  · rw [← afterClint_add]
    exact hNoB (PREEMPT_BOOT_STEPS + i) (by omega)

/-- **Confidentiality for Domain B (zero unused-RAM assumption, arbitrary initial GPRs & schedules):**
    from its first instruction onwards, Domain B's entire run (all registers, own memory, CSRs, and
    UART suffix after entry) depends ONLY on Domain B's own initial memory and the delivered mailbox
    `(msg, tag)` — completely independent of Domain A's program/data/runtime, unused RAM, initial
    GPRs `r0`, external interrupts, and timer ticks. -/
theorem preempt_B_learns_only_the_message {mem1 mem2 : BitVec 64 → BitVec 8}
    (hRom1 : RomLoaded mem1) (hRom2 : RomLoaded mem2)
    (hB : ∀ a, Dom.B.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) (smps1 smps2 : Nat → Sample)
    {j1 j2 : Nat}
    (hStart1 : PreemptBStarts j1 mem1 r0 smps1) (hStart2 : PreemptBStarts j2 mem2 r0' smps2)
    (hMsg : readU64 (afterClint j1 mem1 r0 smps1).irq.base.mem STAGE3_IPC_MSG_ADDR =
            readU64 (afterClint j2 mem2 r0' smps2).irq.base.mem STAGE3_IPC_MSG_ADDR)
    (hTag : readU64 (afterClint j1 mem1 r0 smps1).irq.base.mem STAGE3_IPC_TAG_ADDR =
            readU64 (afterClint j2 mem2 r0' smps2).irq.base.mem STAGE3_IPC_TAG_ADDR) :
    let u := (afterClint j1 mem1 r0 smps1).irq.base.uartTx
    let v := (afterClint j2 mem2 r0' smps2).irq.base.uartTx
    ∀ i, PreemptSame (hiddenFor .B) u v
      (afterClint (j1 + i) mem1 r0 smps1) (afterClint (j2 + i) mem2 r0' smps2) := by
  obtain ⟨_, _, _, _, _, _, hU1, hPc1, hRegs1, hMepc1, hMcause1, hMtval1⟩ :=
    (entry_iff_BStarts hRom1).mpr hStart1
  obtain ⟨_, _, _, _, _, _, hU2, hPc2, hRegs2, hMepc2, hMcause2, hMtval2⟩ :=
    (entry_iff_BStarts hRom2).mpr hStart2
  have hBInt1 := (preempt_integrity mem1 hRom1 r0 smps1 j1).2.1 hStart1.2
  have hBInt2 := (preempt_integrity mem2 hRom2 r0' smps2 j2).2.1 hStart2.2
  have hMemEq : ∀ a, inDram a = true → hiddenFor .B a = false →
      (afterClint j1 mem1 r0 smps1).irq.base.mem a =
      (afterClint j2 mem2 r0' smps2).irq.base.mem a := by
    intro a _ hVis
    unfold hiddenFor visibleToKernel at hVis
    simp only [Bool.not_eq_false', Bool.or_eq_true] at hVis
    rcases hVis with hOwn | ((hRom | hPt) | hVf) | hMb
    · rw [hBInt1 a hOwn, hBInt2 a hOwn]; exact hB a hOwn
    · exact romLoaded_bytes_eq hU1.rom hU2.rom hRom
    · rw [hU1.pt a hPt, hU2.pt a hPt]
    · rw [inVaultFixed_iff] at hVf
      rcases hVf with hCan | ⟨hLo, hHi⟩
      · have he : a = STAGE3_VAULT_CANARY_ADDR := BitVec.eq_of_toNat_eq hCan
        rw [he, hU1.canary, hU2.canary]
      · by_cases hK1 : a.toNat < 0x80001028
        · have he : a = STAGE3_VAULT_K1_ADDR + BitVec.ofNat 64 (a.toNat - 0x80001020) := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_VAULT_K1_ADDR; simp only [BitVec.toNat_ofNat]; omega
          rw [he]; exact byte_of_readU64_eq (hU1.k1.trans hU2.k1.symm) _ (by omega)
        · have he : a = STAGE3_VAULT_K2_ADDR + BitVec.ofNat 64 (a.toNat - 0x80001028) := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_VAULT_K2_ADDR; simp only [BitVec.toNat_ofNat]; omega
          rw [he]; exact byte_of_readU64_eq (hU1.k2.trans hU2.k2.symm) _ (by omega)
    · rw [inMailbox_iff] at hMb
      by_cases hM : a.toNat < 0x80001048
      · have he : a = STAGE3_IPC_MSG_ADDR + BitVec.ofNat 64 (a.toNat - 0x80001040) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_ofNat]; omega
        rw [he]; exact byte_of_readU64_eq hMsg _ (by omega)
      · have he : a = STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 (a.toNat - 0x80001048) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_ofNat]; omega
        rw [he]; exact byte_of_readU64_eq hTag _ (by omega)
  have hSame0 : PreemptSame (hiddenFor .B)
      (afterClint j1 mem1 r0 smps1).irq.base.uartTx (afterClint j2 mem2 r0' smps2).irq.base.uartTx
      (afterClint j1 mem1 r0 smps1) (afterClint j2 mem2 r0' smps2) :=
    { base := {
        pc := hPc1.trans hPc2.symm
        regs := hRegs1.trans hRegs2.symm
        mem := hMemEq
        pmpcfg0 := hU1.pmp.1.trans hU2.pmp.1.symm
        pmpaddr0 := hU1.pmp.2.1.trans hU2.pmp.2.1.symm
        pmpaddr1 := hU1.pmp.2.2.1.trans hU2.pmp.2.2.1.symm
        pmpaddr2 := hU1.pmp.2.2.2.1.trans hU2.pmp.2.2.2.1.symm
        pmpaddr3 := hU1.pmp.2.2.2.2.1.trans hU2.pmp.2.2.2.2.1.symm
        pmpaddr4 := hU1.pmp.2.2.2.2.2.1.trans hU2.pmp.2.2.2.2.2.1.symm
        pmpaddr5 := hU1.pmp.2.2.2.2.2.2.1.trans hU2.pmp.2.2.2.2.2.2.1.symm
        pmpaddr6 := hU1.pmp.2.2.2.2.2.2.2.1.trans hU2.pmp.2.2.2.2.2.2.2.1.symm
        pmpaddr7 := hU1.pmp.2.2.2.2.2.2.2.2.trans hU2.pmp.2.2.2.2.2.2.2.2.symm
        mstatus := hU1.mstatus.trans hU2.mstatus.symm
        mtvec := hU1.mtvec.trans hU2.mtvec.symm
        mepc := hMepc1.trans hMepc2.symm
        mcause := hMcause1.trans hMcause2.symm
        mtval := hMtval1.trans hMtval2.symm
        satp := hU1.satp.trans hU2.satp.symm
        priv := hU1.priv.trans hU2.priv.symm
        halted := hU1.running.1.trans hU2.running.1.symm
        trapped := hU1.running.2.trans hU2.running.2.symm
        uart := ⟨[], by simp, by simp⟩ }
      mie := hU1.mie.trans hU2.mie.symm
      soft := hU1.soft.trans hU2.soft.symm
      msip := hU1.msip.trans hU2.msip.symm
      offset := hU1.offset.trans hU2.offset.symm }
  dsimp only; intro i
  rw [afterClint_add, afterClint_add]
  exact preempt_sync_step i _ _ _ _ hU1 hU2 hSame0 (.inl rfl) (.inl rfl)

/-! ### Strict Message Authenticity (universal over all Domain A & B programs, arbitrary reset RAM) -/

/-- **Strict message authenticity:** whenever Domain B invokes `SYS_IPC_VERIFY_MAC` (`a7 = 4`)
    with mask `a0` after reset-clean boot, the kernel:
    - refuses (`a0 = -1`, silent UART) in 34 steps whenever `(msg ^^^ mask) ≥ 2^61 - 1`;
    - confirms (`a0 = 1`, `"MAC_"`) in 59..61 steps **if and only if** Domain A sent a valid
      message `< 2^61 - 1` (`tag ≠ SENTINEL_TAG`) AND `mask = 0`;
    - rejects (`a0 = 0`, `"REJ_"`) in 59..61 steps for every other candidate `< 2^61 - 1`
      (including when Domain A never sent a message!). -/
theorem preempt_strict_authenticity {m : ClintState} (smps : Nat → Sample)
    (h : PreemptTrapState .B m) (hEc : m.irq.base.mcause = CAUSE_ECALL_U)
    (hA7 : m.irq.base.regs 17#5 = SYS_IPC_VERIFY_MAC) :
    let msg := readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR
    let tag := readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR
    let mask := m.irq.base.regs 10#5
    let cand := msg ^^^ mask
    (BitVec.ult cand P61_BV = false →
      (runClint 34 smps m).irq.base.privMode = PRIV_U ∧
      (runClint 34 smps m).irq.base.satp = SATP_DOMB ∧
      (runClint 34 smps m).irq.base.regs 10#5 = -1#64 ∧
      (runClint 34 smps m).irq.base.uartTx = m.irq.base.uartTx ∧
      (runClint 34 smps m).irq.base.mem = m.irq.base.mem) ∧
    (BitVec.ult cand P61_BV = true →
      ∃ n, 59 ≤ n ∧ n ≤ 61 ∧
        let authentic := decide (tag ≠ SENTINEL_TAG ∧ mask = 0#64)
        (runClint n smps m).irq.base.privMode = PRIV_U ∧
        (runClint n smps m).irq.base.satp = SATP_DOMB ∧
        (runClint n smps m).irq.base.regs 10#5 = (if authentic then 1#64 else 0#64) ∧
        (runClint n smps m).irq.base.uartTx = m.irq.base.uartTx ++ (if authentic then textMac else textRej) ∧
        (runClint n smps m).irq.base.mem = m.irq.base.mem) := by
  have hm := trap_matches h
  unfold handlerEntrySym at hm
  rw [hEc, hA7, h.k1, h.k2] at hm
  obtain ⟨hGe, hLt⟩ := handler_verify_mac_runs (m.irq.base.regs 10#5)
    (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
    m.irq.base.regs m.irq.base.mem m.irq.base.uartTx m.irq.base.mepc m.irq.base.mtval m.irq.mie smps hm
  dsimp only at hGe hLt ⊢
  constructor
  · intro hF
    obtain ⟨hOut, _, hRegs, hUart, _, _⟩ := hGe hF
    cases hOut with
    | ret _ _ _ _ hPriv _ _ hMem hSatp =>
      refine ⟨hPriv, hSatp 34 (Nat.le_refl _), ?_, hUart, hMem 34 (Nat.le_refl _)⟩
      rw [hRegs 10#5, scrubRetRegs_eval]; rfl
  · intro hT
    obtain ⟨n, hLo, hHi, hOut, _, hRegs, hUart, _, _⟩ := hLt hT
    have hAuthEq : (tagOf (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR ^^^ m.irq.base.regs 10#5) ==
        readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR) =
        decide (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR ≠ SENTINEL_TAG ∧ m.irq.base.regs 10#5 = 0#64) := by
      rcases h.mb with ⟨_, hSent⟩ | ⟨msg0, hMsgLt, hEqM, hEqT⟩
      · rw [hSent]
        simp only [ne_eq, not_true_eq_false, false_and, decide_false]
        exact beq_false_of_ne (tagOf_ne_sentinel _)
      · rw [hEqM, hEqT]
        have hNeS : tagOf msg0 ≠ SENTINEL_TAG := tagOf_ne_sentinel msg0
        by_cases hm0 : m.irq.base.regs 10#5 = 0#64
        · rw [hm0, BitVec.xor_zero, beq_self_eq_true]
          simp [hNeS]
        · have hNeT : tagOf (msg0 ^^^ m.irq.base.regs 10#5) ≠ tagOf msg0 := by
            have h1 : BitVec.ult msg0 Isolation.P61 = true := hMsgLt
            have h2 : BitVec.ult (msg0 ^^^ m.irq.base.regs 10#5) Isolation.P61 = true := by rwa [← hEqM]
            exact Isolation.other_tag h1 h2 hm0
          rw [beq_false_of_ne hNeT]
          simp [hm0]
    rw [hAuthEq] at hRegs hUart
    cases hOut with
    | ret _ _ _ _ hPriv _ _ hMem hSatp =>
      refine ⟨n, hLo, hHi, hPriv, hSatp n (Nat.le_refl _), ?_, hUart, hMem n (Nat.le_refl _)⟩
      rw [hRegs 10#5, scrubRetRegs_eval]; rfl

/-- **Universal strict message authenticity from reset:** whenever Domain B is running at step `k`
    of ANY reset-clean execution and traps on `SYS_IPC_VERIFY_MAC` (`a7 = 4`) at step `k + 1`,
    the kernel refuses candidates `≥ 2^61 - 1` (`a0 = -1`, silent UART), confirms (`a0 = 1`, `"MAC_"`)
    iff Domain A sent a valid message `< 2^61 - 1` (`tag ≠ SENTINEL_TAG`) and `mask = 0`, and
    rejects (`a0 = 0`, `"REJ_"`) every other candidate `< 2^61 - 1`, leaving memory untouched. -/
theorem preempt_strict_authenticity_at {mem : BitVec 64 → BitVec 8} (hRom : RomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (k : Nat)
    (hB : PreemptRunning .B (afterClint k mem r0 smps))
    (hTrap : (afterClint (k + 1) mem r0 smps).irq.base.privMode = PRIV_M)
    (hEc : (afterClint (k + 1) mem r0 smps).irq.base.mcause = CAUSE_ECALL_U)
    (hA7 : (afterClint (k + 1) mem r0 smps).irq.base.regs 17#5 = SYS_IPC_VERIFY_MAC) :
    let m1 := afterClint (k + 1) mem r0 smps
    let msg := readU64 m1.irq.base.mem STAGE3_IPC_MSG_ADDR
    let tag := readU64 m1.irq.base.mem STAGE3_IPC_TAG_ADDR
    let mask := m1.irq.base.regs 10#5
    let cand := msg ^^^ mask
    (BitVec.ult cand P61_BV = false →
      PreemptRunning .B (afterClint (k + 1 + 34) mem r0 smps) ∧
      (afterClint (k + 1 + 34) mem r0 smps).irq.base.regs 10#5 = -1#64 ∧
      (afterClint (k + 1 + 34) mem r0 smps).irq.base.uartTx = m1.irq.base.uartTx ∧
      (afterClint (k + 1 + 34) mem r0 smps).irq.base.mem = m1.irq.base.mem) ∧
    (BitVec.ult cand P61_BV = true →
      ∃ n, 59 ≤ n ∧ n ≤ 61 ∧
        let authentic := decide (tag ≠ SENTINEL_TAG ∧ mask = 0#64)
        PreemptRunning .B (afterClint (k + 1 + n) mem r0 smps) ∧
        (afterClint (k + 1 + n) mem r0 smps).irq.base.regs 10#5 = (if authentic then 1#64 else 0#64) ∧
        (afterClint (k + 1 + n) mem r0 smps).irq.base.uartTx = m1.irq.base.uartTx ++ (if authentic then textMac else textRej) ∧
        (afterClint (k + 1 + n) mem r0 smps).irq.base.mem = m1.irq.base.mem) := by
  have hk : PREEMPT_BOOT_STEPS ≤ k := Classical.byContradiction fun hlt => by
    have hp := ((preempt_boot_userA mem hRom r0 smps).2.2.2.2.2.2.2.2.2.1 k (by omega)).1
    rw [hB.1] at hp; exact absurd hp (by decide)
  have hU : PreemptUserState .B (afterClint k mem r0 smps) := by
    rcases preempt_course hRom r0 smps k hk with hA | ⟨j, _, hjk, _, _, hPost⟩
    · exact absurd hB (hA k hk (Nat.le_refl _)).A_not_B
    · cases hT : hPost k hjk with
      | user hu _ => exact hu
      | kernel j1 n1 ht1 hh1 h1 h2 _ =>
        have hm := hh1.mode (k - j1) (by omega)
        rw [← afterClint_add, show j1 + (k - j1) = k by omega, hB.1] at hm
        exact absurd hm (by decide)
      | halted _ hH hMie _ _ _ _ _ _ =>
        have hEq1 : afterClint (k + 1) mem r0 smps = runClint 1 (fun i => smps (k + i)) (afterClint k mem r0 smps) :=
          afterClint_add k 1 mem r0 smps
        rw [hEq1, halted_mie0_stays hH hMie _ 1, hB.1] at hTrap
        exact absurd hTrap (by decide)
  have hEq1 : afterClint (k + 1) mem r0 smps = stepClint (smps k) (afterClint k mem r0 smps) :=
    afterClint_add k 1 mem r0 smps
  have hTr : PreemptTrapState .B (afterClint (k + 1) mem r0 smps) := by
    rw [hEq1]
    exact (preempt_stepUser hU (smps k)).1.resolve_left fun hu => by
      have := hu.priv; rw [← hEq1, hTrap] at this; revert this; decide
  have hAuth := preempt_strict_authenticity (fun i => smps (k + 1 + i)) hTr hEc hA7
  dsimp only at hAuth ⊢
  simp only [← afterClint_add] at hAuth
  exact ⟨fun hF => let ⟨h1, h2, h3, h4, h5⟩ := hAuth.1 hF; ⟨⟨h1, h2⟩, h3, h4, h5⟩,
    fun hT => let ⟨n, h1, h2, h3, h4, h5, h6, h7⟩ := hAuth.2 hT; ⟨n, h1, h2, ⟨h3, h4⟩, h5, h6, h7⟩⟩

/-! ### Schedule arithmetic & Bounded-Time Anti-Starvation (`preempt_B_always_starts`) -/

private theorem sched_le_75 {t : Nat → Nat} (h0 : t 0 = 0) (hstep : ∀ i, t i < t (i + 1) ∧ t (i + 1) ≤ t i + 75) :
    ∀ k, t k ≤ 75 * k
  | 0 => by omega
  | k + 1 => by have := (hstep k).2; have := sched_le_75 h0 hstep k; omega

private theorem sched_ge_add {t : Nat → Nat} (hstep : ∀ i, t i < t (i + 1) ∧ t (i + 1) ≤ t i + 75) (a : Nat) :
    ∀ d, t a + d ≤ t (a + d)
  | 0 => by simp
  | d + 1 => by have := (hstep (a + d)).1; have := sched_ge_add hstep a d; rw [show a + (d + 1) = (a + d) + 1 by omega]; omega

private theorem sched_le_add {t : Nat → Nat} (hstep : ∀ i, t i < t (i + 1) ∧ t (i + 1) ≤ t i + 75) (a : Nat) :
    ∀ d, t (a + d) ≤ t a + 75 * d
  | 0 => by simp
  | d + 1 => by have := (hstep (a + d)).2; have := sched_le_add hstep a d; rw [show a + (d + 1) = (a + d) + 1 by omega]; omega

/-- Under any `ValidSchedule`, once `k ∈ [13427, 13520]`, the CLINT timer armed at step `9331` has expired. -/
theorem validSchedule_expired {smps : Nat → Sample} (hS : ValidSchedule smps) {k : Nat}
    (h1 : 13427 ≤ k) (h2 : k ≤ 13520) :
    BitVec.ult (smps k).tick ((smps 9331).tick + PREEMPT_QUANTUM) = false := by
  obtain ⟨t, ht0, hstep, htick⟩ := hS
  have hLeK := sched_le_75 ht0 hstep k
  have hLe9 := sched_le_75 ht0 hstep 9331
  have hGe : t 9331 + 4096 ≤ t k := by
    have := sched_ge_add hstep 9331 (k - 9331)
    rw [show 9331 + (k - 9331) = k by omega] at this; omega
  rw [htick k, htick 9331]
  unfold BitVec.ult PREEMPT_QUANTUM
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]
  have h264 : 75 * 13520 + 4096 < 2 ^ 64 := by decide
  have hMod1 : t k % 2 ^ 64 = t k := Nat.mod_eq_of_lt (by omega)
  have hMod2 : t 9331 % 2 ^ 64 = t 9331 := Nat.mod_eq_of_lt (by omega)
  rw [hMod1, hMod2, Nat.mod_eq_of_lt (by omega)]; omega

/-- Under any `ValidSchedule`, for `k ∈ [9331, 9380]` (first 40 user steps of Domain A), the timer has not expired. -/
theorem validSchedule_fresh {smps : Nat → Sample} (hS : ValidSchedule smps) {k : Nat}
    (h1 : 9331 ≤ k) (h2 : k ≤ 9380) :
    BitVec.ult (smps k).tick ((smps 9331).tick + PREEMPT_QUANTUM) = true := by
  obtain ⟨t, ht0, hstep, htick⟩ := hS
  have hLeK := sched_le_75 ht0 hstep k
  have hLe9 := sched_le_75 ht0 hstep 9331
  have hDiff : t k ≤ t 9331 + 75 * (k - 9331) := by
    have := sched_le_add hstep 9331 (k - 9331)
    rwa [show 9331 + (k - 9331) = k by omega] at this
  rw [htick k, htick 9331]
  unfold BitVec.ult PREEMPT_QUANTUM
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_true_eq]
  have h264 : 75 * 13520 + 4096 < 2 ^ 64 := by decide
  have hMod1 : t k % 2 ^ 64 = t k := Nat.mod_eq_of_lt (by omega)
  have hMod2 : t 9331 % 2 ^ 64 = t 9331 := Nat.mod_eq_of_lt (by omega)
  rw [hMod1, hMod2, Nat.mod_eq_of_lt (by omega)]; omega

/-- **Bounded-time anti-starvation (universal liveness for Domain B):**
    for EVERY memory with `RomLoaded mem` (completely arbitrary Domain A code/data, Domain B, and
    unused RAM), EVERY initial register file `r0`, and EVERY `ValidSchedule smps` (including arbitrary
    external interrupts), Domain B is GUARANTEED to begin executing at some step `j` with
    `9340 < j ≤ 13520`. Closes `IsolationLimits.a_loops` and `IsolationLimits.a_stops_b` universally! -/
theorem preempt_B_always_starts {mem : BitVec 64 → BitVec 8} (hRom : RomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) {smps : Nat → Sample} (hS : ValidSchedule smps) :
    ∃ j, PREEMPT_BOOT_STEPS < j ∧ j ≤ 13520 ∧ PreemptBStarts j mem r0 smps := by
  have hC := preempt_course hRom r0 smps 13427 (by decide)
  rcases hC with hA | ⟨j, hj0, hjLe, hE, _, _⟩
  · have hTurn := hA 13427 (by decide) (Nat.le_refl _)
    have hPreNoB : ∀ i, i ≤ 13427 → ¬ PreemptRunning .B (afterClint i mem r0 smps) := fun i hi => by
      by_cases hb : i < PREEMPT_BOOT_STEPS
      · intro hB
        have hp := ((preempt_boot_userA mem hRom r0 smps).2.2.2.2.2.2.2.2.2.1 i hb).1
        rw [hB.1] at hp; exact absurd hp (by decide)
      · exact (hA i (by omega) hi).A_not_B
    cases hTurn with
    | user hu hCmp =>
      have hExp := validSchedule_expired hS (Nat.le_refl 13427) (by decide)
      rw [← hCmp rfl] at hExp
      have hStep := (preempt_stepUser hu (smps 13427)).2.2.2.2 rfl hExp
      have hE1 : afterClint 13428 mem r0 smps = stepClint (smps 13427) (afterClint 13427 mem r0 smps) :=
        afterClint_add 13427 1 mem r0 smps
      rw [← hE1] at hStep
      obtain ⟨hTr, hMti⟩ := hStep
      have hm := trap_matches hTr
      unfold handlerEntrySym at hm
      rw [hMti] at hm
      obtain ⟨hOut, hMem47, hUart47, hMode, _⟩ := handler_mti_runs _ rfl _ _ _ _ _ _ _ _ _ _ (fun k => smps (13428 + k)) hm
      refine ⟨13475, by decide, by decide, ?_, ?_⟩
      · cases hOut with
        | switchB _ _ _ hPriv _ _ _ _ _ _ _ hSatp =>
          rw [show (13475 : Nat) = 13428 + 47 by decide, afterClint_add]
          exact ⟨hPriv, hSatp⟩
      · intro i hi
        by_cases h1 : i ≤ 13427
        · exact hPreNoB i h1
        · intro hB
          have hM := (hMode (i - 13428) (by omega)).1
          rw [← afterClint_add, show 13428 + (i - 13428) = i by omega, hB.1] at hM; revert hM; decide
    | kernel j1 n1 ht1 hh1 h1 h2 hCmp =>
      rcases hh1.done with ⟨hba, _⟩ | ⟨hu1, _, hCmp1, hLe32, _⟩ | ⟨_, hB1, _, _, _, _, _, _⟩
      · cases hba
      · let k1 := j1 + n1
        have hk1Lo : 13427 ≤ k1 := by omega
        have hk1Hi : k1 ≤ 13459 := by have := hLe32 rfl; omega
        have hu1' : PreemptUserState .A (afterClint k1 mem r0 smps) := by rw [afterClint_add]; exact hu1
        have hCmp1' : (afterClint k1 mem r0 smps).mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM := by
          rw [afterClint_add]; exact hCmp1.trans (hCmp rfl)
        have hExp := validSchedule_expired hS hk1Lo (by omega)
        rw [← hCmp1'] at hExp
        have hStep := (preempt_stepUser hu1' (smps k1)).2.2.2.2 rfl hExp
        have hE1 : afterClint (k1 + 1) mem r0 smps = stepClint (smps k1) (afterClint k1 mem r0 smps) :=
          afterClint_add k1 1 mem r0 smps
        rw [← hE1] at hStep
        obtain ⟨hTr, hMti⟩ := hStep
        have hm := trap_matches hTr
        unfold handlerEntrySym at hm
        rw [hMti] at hm
        obtain ⟨hOut, hMem47, hUart47, hMode, _⟩ := handler_mti_runs _ rfl _ _ _ _ _ _ _ _ _ _ (fun k => smps (k1 + 1 + k)) hm
        refine ⟨k1 + 48, by unfold PREEMPT_BOOT_STEPS; omega, by omega, ?_, ?_⟩
        · cases hOut with
          | switchB _ _ _ hPriv _ _ _ _ _ _ _ hSatp =>
            rw [show k1 + 48 = (k1 + 1) + 47 by omega, afterClint_add]
            exact ⟨hPriv, hSatp⟩
        · intro i hi
          by_cases ha : i ≤ 13427
          · exact hPreNoB i ha
          · by_cases hb : i < k1
            · intro hB
              have hM := hh1.mode (i - j1) (by omega)
              rw [← afterClint_add, show j1 + (i - j1) = i by omega, hB.1] at hM; revert hM; decide
            · by_cases hc : i = k1
              · subst hc; intro hB; exact absurd (hu1'.satp.symm.trans hB.2) (by decide)
              · intro hB
                have hM := (hMode (i - (k1 + 1)) (by omega)).1
                rw [← afterClint_add, show k1 + 1 + (i - (k1 + 1)) = i by omega, hB.1] at hM; revert hM; decide
      · refine ⟨j1 + n1, by unfold PREEMPT_BOOT_STEPS; omega, by have := hh1.le93; omega, ?_, ?_⟩
        · rw [afterClint_add]; exact ⟨hB1.priv, hB1.satp⟩
        · intro i hi
          by_cases ha : i ≤ 13427
          · exact hPreNoB i ha
          · intro hB
            have hM := hh1.mode (i - j1) (by omega)
            rw [← afterClint_add, show j1 + (i - j1) = i by omega, hB.1] at hM; revert hM; decide
    | halted hd _ _ _ _ _ _ _ _ => cases hd
  · exact ⟨j, hj0, by omega, (entry_iff_BStarts hRom).mp hE⟩

/-! ### Concrete U-mode Execution Helpers & 5 Concrete Closures (arbitrary unused RAM, `r0`, `ValidSchedule`) -/

/-- Overlay `bootStage3PreemptStrictRom` at `0x8000_0000`, program `a` at `0x8000_2000`, program `b`
    at `0x8000_4000`, and arbitrary reset RAM `bg` everywhere else (page tables, Vault, data pages,
    and all unused spare DRAM pages 6, 7, 14, 15). -/
def overlayPrograms (a b : List (BitVec 32)) (bg : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  fun addr =>
    match loadWordListByte MROM_BASE bootStage3PreemptStrictRom addr with
    | some v => v
    | none =>
      match loadWordListByte DOMA_CODE_BASE a addr with
      | some v => v
      | none =>
        match loadWordListByte DOMB_CODE_BASE b addr with
        | some v => v
        | none => bg addr

theorem overlayPrograms_romLoaded (a b : List (BitVec 32)) (bg : BitVec 64 → BitVec 8) :
    RomLoaded (overlayPrograms a b bg) := by
  intro i hi
  have hEq : ∀ j, j < 4 → overlayPrograms a b bg (pcOf i + BitVec.ofNat 64 j) =
      overlayRom bg (pcOf i + BitVec.ofNat 64 j) := fun j hj => by
    have hRomB : ∀ idx : Fin 275, ∀ bIdx : Fin 4,
        (loadWordListByte MROM_BASE bootStage3PreemptStrictRom (pcOf idx.val + BitVec.ofNat 64 bIdx.val)).isSome = true := by
      decide +kernel
    have hs := hRomB ⟨i, hi⟩ ⟨j, hj⟩
    unfold overlayPrograms overlayRom
    cases h : loadWordListByte MROM_BASE bootStage3PreemptStrictRom (pcOf i + BitVec.ofNat 64 j) with
    | none => rw [h] at hs; cases hs
    | some v => rfl
  exact (readU32_congr hEq).trans (overlayRom_loaded bg i hi)

private theorem loadWordListByte_none_of_ge' {base addr : BitVec 64} {ws : List (BitVec 32)}
    (h1 : base.toNat + 4 * ws.length ≤ addr.toNat) (h2 : base.toNat ≤ addr.toNat) :
    loadWordListByte base ws addr = none := by
  unfold loadWordListByte
  split
  · rfl
  · have hsub : (addr - base).toNat = addr.toNat - base.toNat :=
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h2)
    dsimp only; rw [hsub, List.getElem?_eq_none (by omega)]

private theorem loadWordListByte_none_of_lt' {base addr : BitVec 64} {ws : List (BitVec 32)}
    (h : addr.toNat < base.toNat) : loadWordListByte base ws addr = none := by
  unfold loadWordListByte
  have hlt : addr < base := by rw [BitVec.lt_def]; exact h
  simp [hlt]

private theorem loadWordListByte_at {base : BitVec 64} {ws : List (BitVec 32)} {i j : Nat}
    (hi : i < ws.length) (hj : j < 4) (hB : base.toNat + 4 * ws.length < 2 ^ 64) :
    loadWordListByte base ws (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      some (((ws[i]'hi) >>> (8 * j)).extractLsb' 0 8) := by
  have hAddrNat : (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j).toNat = base.toNat + 4 * i + j := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  unfold loadWordListByte
  have hNotLt : ¬ (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j < base) := by
    rw [BitVec.lt_def, hAddrNat]; omega
  simp only [hNotLt, ↓reduceIte]
  have hSub : (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j - base).toNat = 4 * i + j := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hAddrNat]; omega), hAddrNat]; omega
  rw [hSub, show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega, List.getElem?_eq_getElem hi]; simp only [Option.some.injEq]; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]; congr 1; omega

private theorem readU32_of_bytes {m : BitVec 64 → BitVec 8} {a : BitVec 64} {w : BitVec 32}
    (hb : ∀ j, j < 4 → m (a + BitVec.ofNat 64 j) = ((w >>> (8 * j)).extractLsb' 0 8)) :
    readU32 m a = w := by
  have h0 := hb 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU32; rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
  repeat' split
  all_goals (try rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

theorem overlayPrograms_domA_word {a b : List (BitVec 32)} {bg : BitVec 64 → BitVec 8}
    {i : Nat} (hi : i < a.length) (hLen : a.length ≤ 1024) :
    readU32 (overlayPrograms a b bg) (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i)) = a[i]'hi := by
  refine readU32_of_bytes fun j hj => ?_
  have hAddr : (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j).toNat = 0x80002000 + 4 * i + j := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold DOMA_CODE_BASE; simp only [BitVec.toNat_ofNat]; omega
  unfold overlayPrograms
  rw [loadWordListByte_none_of_ge' (by rw [rom_length, hAddr]; unfold MROM_BASE; simp only [BitVec.toNat_ofNat]; omega) (by rw [hAddr]; unfold MROM_BASE; simp only [BitVec.toNat_ofNat]; omega)]
  rw [loadWordListByte_at hi hj (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_ofNat]; omega)]

theorem overlayPrograms_domB_word {a b : List (BitVec 32)} {bg : BitVec 64 → BitVec 8}
    {i : Nat} (hi : i < b.length) (hLenA : a.length ≤ 1024) (hLenB : b.length ≤ 1024) :
    readU32 (overlayPrograms a b bg) (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = b[i]'hi := by
  refine readU32_of_bytes fun j hj => ?_
  have hAddr : (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j).toNat = 0x80004000 + 4 * i + j := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold DOMB_CODE_BASE; simp only [BitVec.toNat_ofNat]; omega
  unfold overlayPrograms
  rw [loadWordListByte_none_of_ge' (by rw [rom_length, hAddr]; unfold MROM_BASE; simp only [BitVec.toNat_ofNat]; omega) (by rw [hAddr]; unfold MROM_BASE; simp only [BitVec.toNat_ofNat]; omega)]
  rw [loadWordListByte_none_of_ge' (by rw [hAddr]; unfold DOMA_CODE_BASE; simp only [BitVec.toNat_ofNat]; omega) (by rw [hAddr]; unfold DOMA_CODE_BASE; simp only [BitVec.toNat_ofNat]; omega)]
  rw [loadWordListByte_at hi hj (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_ofNat]; omega)]

/-! #### Exact Sv39 translations under `PreemptUserState` (arbitrary unused RAM) -/

private def canonUserState (d : Dom) : Stage3State :=
  { mem := Isolation.bootMem, satp := d.satp, privMode := PRIV_U, mstatus := 0x0000000A00000080#64
    mtvec := 0x80000148#64, pmpcfg0 := STAGE3_PMPCFG0, pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1
    pmpaddr2 := STAGE3_PMPADDR2, pmpaddr3 := STAGE3_PMPADDR3, pmpaddr4 := STAGE3_PMPADDR4
    pmpaddr5 := STAGE3_PMPADDR5, pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7 }

private theorem canonUserState_pt (d : Dom) (a : BitVec 64) (ha : inPtPages a = true) :
    (canonUserState d).mem a = cleanPtMem a := by
  have hPt := (inPtPages_iff a).mp ha
  let base : BitVec 64 := BitVec.ofNat 64 (a.toNat - a.toNat % 8)
  have hBaseNat : base.toNat = a.toNat - a.toNat % 8 := by rw [BitVec.toNat_ofNat]; omega
  have hA : a = base + BitVec.ofNat 64 (a.toNat % 8) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hBaseNat, BitVec.toNat_ofNat]; omega
  rw [hA]
  exact byte_of_readU64_eq (cleanPtMem_readU64_eq_bootMem (by omega) (by omega) (by omega)).symm _ (by omega)

private theorem preempt_trans_eq_canon {d : Dom} {st : Stage3State} (hSatp : st.satp = d.satp)
    (hPmp : stage3PmpActive st) (hPriv : st.privMode = PRIV_U) (hMs : st.mstatus = 0x0000000A00000080#64)
    (hPt : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a) (va : BitVec 64) (w : Nat) (acc : MemAccess) :
    translateStage3 st va w acc = translateStage3 (canonUserState d) va w acc :=
  preempt_translate_same hSatp hPmp hPriv hMs hPt rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl (canonUserState_pt d) va w acc

private theorem trans_domA_exec {st : Stage3State} (h1 : st.satp = SATP_DOMA) (h2 : stage3PmpActive st)
    (h3 : st.privMode = PRIV_U) (h4 : st.mstatus = 0x0000000A00000080#64)
    (h5 : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a) {k : Nat} (hk : k < 16) :
    translateStage3 st (DOMA_VA_CODE + BitVec.ofNat 64 (4 * k)) 4 .exec = .ok (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * k)) := by
  rw [preempt_trans_eq_canon (d := .A) h1 h2 h3 h4 h5]
  have key : ∀ i : Fin 16, translateStage3 (canonUserState .A) (DOMA_VA_CODE + BitVec.ofNat 64 (4 * i.val)) 4 .exec =
      .ok (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i.val)) := by decide +kernel
  exact key ⟨k, hk⟩

private theorem trans_domB_exec {st : Stage3State} (h1 : st.satp = SATP_DOMB) (h2 : stage3PmpActive st)
    (h3 : st.privMode = PRIV_U) (h4 : st.mstatus = 0x0000000A00000080#64)
    (h5 : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a) {k : Nat} (hk : k < 16) :
    translateStage3 st (DOMB_VA_CODE + BitVec.ofNat 64 (4 * k)) 4 .exec = .ok (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * k)) := by
  rw [preempt_trans_eq_canon (d := .B) h1 h2 h3 h4 h5]
  have key : ∀ i : Fin 16, translateStage3 (canonUserState .B) (DOMB_VA_CODE + BitVec.ofNat 64 (4 * i.val)) 4 .exec =
      .ok (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i.val)) := by decide +kernel
  exact key ⟨k, hk⟩

private theorem trans_domA_data_w {st : Stage3State} (h1 : st.satp = SATP_DOMA) (h2 : stage3PmpActive st)
    (h3 : st.privMode = PRIV_U) (h4 : st.mstatus = 0x0000000A00000080#64)
    (h5 : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a) :
    translateStage3 st 0x3000#64 8 .write = .ok 0x80003000#64 := by
  rw [preempt_trans_eq_canon (d := .A) h1 h2 h3 h4 h5]; decide +kernel

private theorem trans_domA_data_r {st : Stage3State} (h1 : st.satp = SATP_DOMA) (h2 : stage3PmpActive st)
    (h3 : st.privMode = PRIV_U) (h4 : st.mstatus = 0x0000000A00000080#64)
    (h5 : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a) :
    translateStage3 st 0x3000#64 8 .read = .ok 0x80003000#64 := by
  rw [preempt_trans_eq_canon (d := .A) h1 h2 h3 h4 h5]; decide +kernel

private theorem trans_domA_null_pf {st : Stage3State} (h1 : st.satp = SATP_DOMA) (h2 : stage3PmpActive st)
    (h3 : st.privMode = PRIV_U) (h4 : st.mstatus = 0x0000000A00000080#64)
    (h5 : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a) :
    translateStage3 st 0#64 8 .read = .pageFault := by
  rw [preempt_trans_eq_canon (d := .A) h1 h2 h3 h4 h5]; decide +kernel

private theorem trans_domB_data_w {st : Stage3State} (h1 : st.satp = SATP_DOMB) (h2 : stage3PmpActive st)
    (h3 : st.privMode = PRIV_U) (h4 : st.mstatus = 0x0000000A00000080#64)
    (h5 : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a) :
    translateStage3 st 0x5000#64 8 .write = .ok 0x80005000#64 := by
  rw [preempt_trans_eq_canon (d := .B) h1 h2 h3 h4 h5]; decide +kernel

private theorem trans_domB_va3000_pf {st : Stage3State} (h1 : st.satp = SATP_DOMB) (h2 : stage3PmpActive st)
    (h3 : st.privMode = PRIV_U) (h4 : st.mstatus = 0x0000000A00000080#64)
    (h5 : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a) :
    translateStage3 st 0x3000#64 8 .read = .pageFault := by
  rw [preempt_trans_eq_canon (d := .B) h1 h2 h3 h4 h5]; decide +kernel

private theorem trans_domB_va1000_af {st : Stage3State} (h1 : st.satp = SATP_DOMB) (h2 : stage3PmpActive st)
    (h3 : st.privMode = PRIV_U) (h4 : st.mstatus = 0x0000000A00000080#64)
    (h5 : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a) :
    translateStage3 st 0x1000#64 8 .read = .accessFault := by
  rw [preempt_trans_eq_canon (d := .B) h1 h2 h3 h4 h5]; decide +kernel

/-- Single U-mode instruction fetch-and-execute step when no timer interrupt fires. -/
private theorem umode_exec_step {d : Dom} {m : ClintState} (h : PreemptUserState d m) (i : Sample)
    (hNoIrq : d = .B ∨ BitVec.ult i.tick m.mtimecmp = true) {k : Nat} (hk : k < 16)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * k))
    {w : BitVec 32} (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * k)) = w) :
    ∃ mc mw,
      let stf := { m.irq.base with mcycle := mc, mmuWalks := mw }
      stepClint i m = { m with irq := { m.irq with base := s3ExecBody m.irq.base stf w (decodeStage3 w) } } := by
  obtain ⟨mw, hbw⟩ := Isolation.bumpWalk_eq { m.irq.base with mcycle := m.irq.base.mcycle + 1 }
  refine ⟨m.irq.base.mcycle + 1, mw, ?_⟩
  rw [stepClint_of_none (umode_clintAccess_none h)]
  unfold stepIrq; rw [h.running.1]
  have hTak : m.irq.taken (m.lines i) = none := by
    cases d with
    | B => exact umode_taken_B h i
    | A => rw [umode_taken_A h i, hNoIrq.resolve_left (by decide)]; rfl
  rw [hTak, umode_irqAccess_none h]
  have hTr : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw } m.irq.base.pc 4 .exec =
      .ok ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * k)) := by
    rw [hPc]
    cases d with
    | A => exact trans_domA_exec h.satp h.pmp h.priv h.mstatus h.pt hk
    | B => exact trans_domB_exec h.satp h.pmp h.priv h.mstatus h.pt hk
  have hDr : inDramRange ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * k)) 4 = true := by
    have key : ∀ d : Dom, ∀ i : Fin 16, inDramRange ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * i.val)) 4 = true := by
      intro d; cases d <;> decide +kernel
    exact key d ⟨k, hk⟩
  have hStop : m.irq.base.stopped = false := h.running.1
  rw [stepStage3_eq_execBody m.irq.base _ _ w hStop hbw hTr hDr hW]; rfl

private theorem domCode_word_preserved {d : Dom} {mem : BitVec 64 → BitVec 8} (hRom : RomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (k : Nat) {i : Nat} (hi : i < 16) :
    readU32 (afterClint k mem r0 smps).irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * i)) =
    readU32 mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * i)) := by
  refine readU32_congr fun j hj => (preempt_integrity mem hRom r0 smps k).1 _ ?_
  have hCode : d.code ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) = true := by
    rw [code_nat, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    cases d
    · simp only [↓reduceIte, DOMA_CODE_BASE, BitVec.toNat_ofNat]; omega
    · simp only [show (Dom.B = Dom.A) = False by decide, ↓reduceIte, DOMB_CODE_BASE, BitVec.toNat_ofNat]; omega
  cases d
  · exact .inl hCode
  · exact .inr (.inl hCode)

private theorem writeReg3_0 (st : Stage3State) (v : BitVec 64) :
    writeReg3 st 0#5 v = st := rfl

private theorem writeReg3_ne0 {st : Stage3State} {rd : BitVec 5} (h : (rd == 0#5) = false) (v : BitVec 64) :
    writeReg3 st rd v = { st with regs := fun r => if r == rd then v else st.regs r } := by
  unfold writeReg3; rw [h]; rfl

private theorem trap3_mtvec {st : Stage3State} (h : st.mtvec = TRAP_HANDLER_PC) (c t : BitVec 64) :
    trap3 st c t = { st with mepc := st.pc, mcause := c, mtval := t, aux := { st.aux with instretOff := st.aux.instretOff - 1#64 }, privMode := PRIV_M, mstatus := mstatusTrap st.mstatus st.privMode, pc := TRAP_HANDLER_PC } := by
  unfold trap3; rw [h]; rfl

private theorem trap3_mtvec_upd {st : Stage3State} {mc mw : Nat} (h : st.mtvec = TRAP_HANDLER_PC) (c t : BitVec 64) :
    trap3 { st with mcycle := mc, mmuWalks := mw } c t =
    { ({ st with mcycle := mc, mmuWalks := mw } : Stage3State) with mepc := st.pc, mcause := c, mtval := t, aux := { st.aux with instretOff := st.aux.instretOff - 1#64 }, privMode := PRIV_M, mstatus := mstatusTrap st.mstatus st.privMode, pc := TRAP_HANDLER_PC } := by
  unfold trap3; dsimp only; rw [h]; rfl

private theorem trans_stage3_mcycle (st : Stage3State) (mc mw : Nat) (va : BitVec 64) (w : Nat) (acc : MemAccess) :
    translateStage3 { st with mcycle := mc, mmuWalks := mw } va w acc = translateStage3 st va w acc := rfl

/-- Domain B executing `domBPayload` from entry (`pc = 0x4000`, `regs = 0`) halts within `≤ 180` steps
    with `"REJ_REJ_MMU_OK\n"` (if unsent) or `"MAC_REJ_MMU_OK\n"` (if `STAGE3_IPC_MSG` was sent). -/
theorem preempt_domB_runs_to_ok {m : ClintState} (smps : Nat → Sample)
    (hU : PreemptUserState .B m) (hPc : m.irq.base.pc = DOMB_VA_CODE)
    (hCode : ∀ i (hi : i < domBPayload.length),
      readU32 m.irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = domBPayload[i]'hi)
    (hMb : (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
            readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG) ∨
           (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR = STAGE3_IPC_MSG ∧
            readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf STAGE3_IPC_MSG)) :
    let sent := decide (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR ≠ SENTINEL_TAG)
    ∃ n, n ≤ 180 ∧
      (runClint n smps m).irq.base.halted = true ∧
      (runClint n smps m).irq.mie = 0#64 ∧
      (runClint n smps m).irq.base.satp = SATP_DOMB ∧
      (runClint n smps m).irq.base.uartTx =
        m.irq.base.uartTx ++ (if sent then textMac else textRej) ++ textRej ++ textMmu ++ textOk ∧
      readU64 (runClint n smps m).irq.base.mem 0x80005000#64 = (if sent then 1#64 else 0#64) := by
  have hStepReg : ∀ {m0 : ClintState} (hu : PreemptUserState .B m0) (s0 : Sample) (idx : Nat) (hi : idx < domBPayload.length)
      (hpc : m0.irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * idx))
      (hw : readU32 m0.irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * idx)) = domBPayload[idx]'hi),
      ∃ mc mw, stepClint s0 m0 = { m0 with irq := { m0.irq with base := s3ExecBody m0.irq.base { m0.irq.base with mcycle := mc, mmuWalks := mw } (domBPayload[idx]'hi) (decodeStage3 (domBPayload[idx]'hi)) } } :=
    fun hu s0 idx hi hpc hw => umode_exec_step hu s0 (.inl rfl) (by have : domBPayload.length = 12 := rfl; omega) hpc hw
  -- Step 0: addi a7, x0, 4 (4000 -> 4004)
  have hU0 := hU
  obtain ⟨mc0, mw0, hs0⟩ := hStepReg hU0 (smps 0) 0 (by decide) (by rw [hPc]; exact show DOMB_VA_CODE = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 0) by decide) (hCode 0 (by decide))
  have hDec0 : decodeStage3 (domBPayload[0]'(by decide)) = .base (.addi 17#5 0#5 4#12) := by decide
  rw [hDec0] at hs0; dsimp only [s3ExecBody] at hs0; rw [writeReg3_ne0 (by decide)] at hs0
  have hU1 : PreemptUserState .B (stepClint (smps 0) m) := (preempt_stepUser hU0 (smps 0)).1.resolve_right fun ht => by
    have := ht.priv; rw [hs0] at this; dsimp only at this; rw [hU0.priv] at this; exact absurd this (by decide)
  have hPc1 : (stepClint (smps 0) m).irq.base.pc = DOMB_VA_CODE + 4#64 := by rw [hs0]; dsimp only; rw [hPc]
  have hA7_1 : (stepClint (smps 0) m).irq.base.regs 17#5 = 4#64 := by rw [hs0]; dsimp only [readReg3]; simp
  have hMem1 : (stepClint (smps 0) m).irq.base.mem = m.irq.base.mem := by rw [hs0]
  have hUart1 : (stepClint (smps 0) m).irq.base.uartTx = m.irq.base.uartTx := by rw [hs0]
  -- Step 1: addi a0, x0, 0 (4004 -> 4008)
  let m1 := stepClint (smps 0) m
  obtain ⟨mc1, mw1, hs1⟩ := hStepReg hU1 (smps 1) 1 (by decide) hPc1 (by rw [hMem1]; exact hCode 1 (by decide))
  have hDec1 : decodeStage3 (domBPayload[1]'(by decide)) = .base (.addi 10#5 0#5 0#12) := by decide
  rw [hDec1] at hs1; dsimp only [s3ExecBody] at hs1; rw [writeReg3_ne0 (by decide)] at hs1
  let m2 := stepClint (smps 1) m1
  have hU2 : PreemptUserState .B m2 := (preempt_stepUser hU1 (smps 1)).1.resolve_right fun ht => by
    have := ht.priv; rw [hs1] at this; dsimp only at this; rw [hU1.priv] at this; exact absurd this (by decide)
  have hPc2 : m2.irq.base.pc = DOMB_VA_CODE + 8#64 := by dsimp only [m2]; rw [hs1]; dsimp only; rw [hPc1]; exact show DOMB_VA_CODE + 4#64 + 4#64 = DOMB_VA_CODE + 8#64 by decide
  have hA7_2 : m2.irq.base.regs 17#5 = 4#64 := by dsimp only [m2]; rw [hs1]; dsimp only; simp only [show (17#5 == 10#5) = false by decide, Bool.false_eq_true, ↓reduceIte]; exact hA7_1
  have hA0_2 : m2.irq.base.regs 10#5 = 0#64 := by dsimp only [m2]; rw [hs1]; dsimp only [readReg3]; simp
  have hMem2 : m2.irq.base.mem = m.irq.base.mem := by dsimp only [m2]; rw [hs1]; exact hMem1
  have hUart2 : m2.irq.base.uartTx = m.irq.base.uartTx := by dsimp only [m2]; rw [hs1]; exact hUart1
  -- Step 2: ecall (4008 -> trap CAUSE_ECALL_U)
  obtain ⟨mc2, mw2, hs2⟩ := hStepReg hU2 (smps 2) 2 (by decide) hPc2 (by rw [hMem2]; exact hCode 2 (by decide))
  have hDec2 : decodeStage3 (domBPayload[2]'(by decide)) = .base .ecall := by decide
  rw [hDec2] at hs2; dsimp only [s3ExecBody] at hs2
  rw [trap3_mtvec (st := { m2.irq.base with mcycle := mc2, mmuWalks := mw2 }) hU2.mtvec, hU2.priv] at hs2
  simp only [beq_self_eq_true, ↓reduceIte] at hs2
  let m3 := stepClint (smps 2) m2
  have hTr3 : PreemptTrapState .B m3 := (preempt_stepUser hU2 (smps 2)).1.resolve_left fun hu => by
    have := hu.priv; rw [hs2] at this; dsimp only at this; exact absurd this (by decide)
  have hEc3 : m3.irq.base.mcause = CAUSE_ECALL_U := by dsimp only [m3]; rw [hs2]
  have hMepc3 : m3.irq.base.mepc = DOMB_VA_CODE + 8#64 := by dsimp only [m3]; rw [hs2]; exact hPc2
  have hA7_3 : m3.irq.base.regs 17#5 = 4#64 := by dsimp only [m3]; rw [hs2]; exact hA7_2
  have hA0_3 : m3.irq.base.regs 10#5 = 0#64 := by dsimp only [m3]; rw [hs2]; exact hA0_2
  have hMem3 : m3.irq.base.mem = m.irq.base.mem := by dsimp only [m3]; rw [hs2]; exact hMem2
  have hUart3 : m3.irq.base.uartTx = m.irq.base.uartTx := by dsimp only [m3]; rw [hs2]; exact hUart2
  -- First SYS_IPC_VERIFY_MAC (mask = 0)
  have hCand1Lt : BitVec.ult (readU64 m3.irq.base.mem STAGE3_IPC_MSG_ADDR ^^^ m3.irq.base.regs 10#5) P61_BV = true := by
    rw [hMem3, hA0_3, BitVec.xor_zero]
    rcases hMb with ⟨h0, _⟩ | ⟨hM, _⟩
    · rw [h0]; decide
    · rw [hM]; decide
  -- Invoke handler_verify_mac_runs directly to get pc = 0x400C and a7 = 4
  have hm3 := trap_matches hTr3
  unfold handlerEntrySym at hm3
  rw [hEc3, hA7_3, hA0_3, hTr3.k1, hTr3.k2] at hm3
  obtain ⟨n1, hn1Lo, hn1Hi, hOut1, hPc4, hRegs4, hUart4, _, _⟩ :=
    (handler_verify_mac_runs 0#64 (readU64 m3.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m3.irq.base.mem STAGE3_IPC_TAG_ADDR)
      m3.irq.base.regs m3.irq.base.mem m3.irq.base.uartTx m3.irq.base.mepc m3.irq.base.mtval m3.irq.mie
      (fun k => smps (3 + k)) hm3).2 (by rw [← hA0_3]; exact hCand1Lt)
  have hSentEq : (tagOf (readU64 m3.irq.base.mem STAGE3_IPC_MSG_ADDR ^^^ 0#64) ==
      readU64 m3.irq.base.mem STAGE3_IPC_TAG_ADDR) =
      decide (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR ≠ SENTINEL_TAG) := by
    rw [hMem3, BitVec.xor_zero]
    rcases hMb with ⟨h0, hS⟩ | ⟨hM, hT⟩
    · rw [h0, hS, beq_false_of_ne (tagOf_ne_sentinel _)]; decide
    · rw [hM, hT, beq_self_eq_true]; simp [tagOf_ne_sentinel]
  rw [hSentEq] at hRegs4 hUart4
  let m4 := runClint n1 (fun k => smps (3 + k)) m3
  have hMem4 : m4.irq.base.mem = m.irq.base.mem := by
    cases hOut1 with | ret _ _ _ _ _ _ _ hm' => exact (hm' n1 (Nat.le_refl _)).trans hMem3
  have hU4 : PreemptUserState .B m4 := by
    cases hOut1 with
    | ret _ _ _ hX0 hp _ hr hm' hs' _ hms hmtv hpmp hh ht hmie hsoft hmsip _ hoff =>
      exact { kernelOk_of_mem_eq hTr3.toPreemptKernelOk (hm' n1 (Nat.le_refl _)) (hs' n1 (Nat.le_refl _))
        hpmp hmtv ((hr 0#5).trans hX0) hh ht (hmie.trans hTr3.mie) hsoft hmsip (hoff.trans hTr3.offset) with
        priv := hp, mstatus := hms }
  have hPc4' : m4.irq.base.pc = DOMB_VA_CODE + 12#64 := by rw [show m4 = _ from rfl, hPc4, hMepc3]; decide
  have hA7_4 : m4.irq.base.regs 17#5 = 4#64 := by
    rw [show m4 = _ from rfl, hRegs4 17#5, scrubRetRegs_eval]; rfl
  have hA0_4 : m4.irq.base.regs 10#5 = (if decide (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR ≠ SENTINEL_TAG) then 1#64 else 0#64) := by
    rw [show m4 = _ from rfl, hRegs4 10#5, scrubRetRegs_eval]; rfl
  -- Step 3+n1: lui a1, 5 (400C -> 4010)
  obtain ⟨mc4, mw4, hs4⟩ := hStepReg hU4 (smps (3 + n1)) 3 (by decide) hPc4' (by rw [hMem4]; exact hCode 3 (by decide))
  have hDec3 : decodeStage3 (domBPayload[3]'(by decide)) = .base (.lui 11#5 5#20) := by decide
  rw [hDec3] at hs4; dsimp only [s3ExecBody] at hs4; rw [writeReg3_ne0 (by decide)] at hs4
  let m5 := stepClint (smps (3 + n1)) m4
  have hU5 : PreemptUserState .B m5 := (preempt_stepUser hU4 _).1.resolve_right fun ht => by
    have := ht.priv; rw [hs4] at this; dsimp only at this; rw [hU4.priv] at this; exact absurd this (by decide)
  have hPc5 : m5.irq.base.pc = DOMB_VA_CODE + 16#64 := by dsimp only [m5]; rw [hs4]; dsimp only; rw [hPc4']; decide
  have hA1_5 : m5.irq.base.regs 11#5 = 0x5000#64 := by dsimp only [m5]; rw [hs4]; simp
  have hA0_5 : m5.irq.base.regs 10#5 = m4.irq.base.regs 10#5 := by dsimp only [m5]; rw [hs4]; rfl
  have hA7_5 : m5.irq.base.regs 17#5 = 4#64 := by dsimp only [m5]; rw [hs4]; exact hA7_4
  have hMem5 : m5.irq.base.mem = m.irq.base.mem := by dsimp only [m5]; rw [hs4]; exact hMem4
  have hUart5 : m5.irq.base.uartTx = m4.irq.base.uartTx := by dsimp only [m5]; rw [hs4]
  -- Step 4+n1: sd a0, 0(a1) (4010 -> 4014, writes to 0x80005000)
  obtain ⟨mc5, mw5, hs5⟩ := hStepReg hU5 (smps (4 + n1)) 4 (by decide) hPc5 (by rw [hMem5]; exact hCode 4 (by decide))
  have hDec4 : decodeStage3 (domBPayload[4]'(by decide)) = .base (.sd 11#5 10#5 0#12) := by decide
  rw [hDec4] at hs5; dsimp only [s3ExecBody, doStore3] at hs5
  obtain ⟨mw5', hbd5⟩ := Isolation.bumpDataWalk_eq { m5.irq.base with mcycle := mc5, mmuWalks := mw5 }
  rw [hbd5] at hs5
  have hdv5 : ({ m5.irq.base with mcycle := mc5, mmuWalks := mw5' } : Stage3State).dataView =
      { m5.irq.base with mcycle := mc5, mmuWalks := mw5' } := by
    unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hU5.mstatus]; decide)]
  have hVa5 : readReg3 { m5.irq.base with mcycle := mc5, mmuWalks := mw5 } 11#5 + (0#12).signExtend 64 = 0x5000#64 := by
    unfold readReg3; rw [hA1_5]; decide
  have hVal5 : readReg3 { m5.irq.base with mcycle := mc5, mmuWalks := mw5 } 10#5 = m4.irq.base.regs 10#5 := by
    unfold readReg3; rw [hA0_5]; rfl
  rw [hVa5, hVal5, hdv5, trans_domB_data_w (st := { m5.irq.base with mcycle := mc5, mmuWalks := mw5' }) hU5.satp hU5.pmp hU5.priv hU5.mstatus hU5.pt] at hs5
  simp only [show inDramRange 0x80005000#64 8 = true by decide, ↓reduceIte] at hs5
  let m6 := stepClint (smps (4 + n1)) m5
  have hU6 : PreemptUserState .B m6 := (preempt_stepUser hU5 _).1.resolve_right fun ht => by
    have := ht.priv; rw [hs5] at this; dsimp only at this; rw [hU5.priv] at this; exact absurd this (by decide)
  have hPc6 : m6.irq.base.pc = DOMB_VA_CODE + 20#64 := by dsimp only [m6]; rw [hs5]; dsimp only; rw [hPc5]; decide
  have hA7_6 : m6.irq.base.regs 17#5 = 4#64 := by dsimp only [m6]; rw [hs5]; exact hA7_5
  have hMem6 : m6.irq.base.mem = writeU64 m.irq.base.mem 0x80005000#64 (m4.irq.base.regs 10#5) := by
    dsimp only [m6]; rw [hs5]; dsimp only; rw [hMem5]
  have hUart6 : m6.irq.base.uartTx = m4.irq.base.uartTx := by dsimp only [m6]; rw [hs5]; exact hUart5
  have hCode6 : ∀ i (hi : i < domBPayload.length),
      readU32 m6.irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = domBPayload[i]'hi := fun i hi => by
    have hEq : ∀ j, j < 4 → m6.irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
        m.irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) := fun j hj => by
      rw [hMem6]; refine writeU64_disj (.inl ?_) (by decide) _
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : domBPayload.length = 12 := rfl; unfold DOMB_CODE_BASE; simp only [BitVec.toNat_ofNat]; omega
    exact (readU32_congr hEq).trans (hCode i hi)
  have hMb6M : readU64 m6.irq.base.mem STAGE3_IPC_MSG_ADDR = readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR := by
    rw [hMem6]; exact Isolation.readU64_off (by decide) (by decide) (by decide) _ _
  have hMb6T : readU64 m6.irq.base.mem STAGE3_IPC_TAG_ADDR = readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR := by
    rw [hMem6]; exact Isolation.readU64_off (by decide) (by decide) (by decide) _ _
  have hData6 : readU64 m6.irq.base.mem 0x80005000#64 = m4.irq.base.regs 10#5 := by
    rw [hMem6]; exact Isolation.readU64_on _ _ _
  -- Step 5+n1: addi a0, x0, 1 (4014 -> 4018)
  obtain ⟨mc6, mw6, hs6⟩ := hStepReg hU6 (smps (5 + n1)) 5 (by decide) hPc6 (hCode6 5 (by decide))
  have hDec5 : decodeStage3 (domBPayload[5]'(by decide)) = .base (.addi 10#5 0#5 1#12) := by decide
  rw [hDec5] at hs6; dsimp only [s3ExecBody] at hs6
  let m7 := stepClint (smps (5 + n1)) m6
  have hU7 : PreemptUserState .B m7 := (preempt_stepUser hU6 _).1.resolve_right fun ht => by
    have := ht.priv; rw [hs6, writeReg3_ne0 (by decide)] at this; dsimp only at this; rw [hU6.priv] at this; exact absurd this (by decide)
  have hPc7 : m7.irq.base.pc = DOMB_VA_CODE + 24#64 := by dsimp only [m7]; rw [hs6]; dsimp only; rw [hPc6]; decide
  have hA7_7 : m7.irq.base.regs 17#5 = 4#64 := by dsimp only [m7]; rw [hs6]; exact hA7_6
  have hA0_7 : m7.irq.base.regs 10#5 = 1#64 := by dsimp only [m7]; rw [hs6]; rw [writeReg3_ne0 (by decide)]; dsimp only [readReg3]; simp
  have hMem7 : m7.irq.base.mem = m6.irq.base.mem := by dsimp only [m7]; rw [hs6]; rfl
  have hUart7 : m7.irq.base.uartTx = m4.irq.base.uartTx := by dsimp only [m7]; rw [hs6]; exact hUart6
  -- Step 6+n1: ecall (4018 -> trap CAUSE_ECALL_U)
  obtain ⟨mc7, mw7, hs7⟩ := hStepReg hU7 (smps (6 + n1)) 6 (by decide) hPc7 (by rw [hMem7]; exact hCode6 6 (by decide))
  have hDec6 : decodeStage3 (domBPayload[6]'(by decide)) = .base .ecall := by decide
  rw [hDec6] at hs7; dsimp only [s3ExecBody] at hs7
  rw [trap3_mtvec_upd hU7.mtvec, hU7.priv] at hs7
  simp only [beq_self_eq_true, ↓reduceIte] at hs7
  let m8 := stepClint (smps (6 + n1)) m7
  have hTr8 : PreemptTrapState .B m8 := (preempt_stepUser hU7 _).1.resolve_left fun hu => by
    have := hu.priv; rw [hs7] at this; dsimp only at this; exact absurd this (by decide)
  have hEc8 : m8.irq.base.mcause = CAUSE_ECALL_U := by dsimp only [m8]; rw [hs7]
  have hMepc8 : m8.irq.base.mepc = DOMB_VA_CODE + 24#64 := by dsimp only [m8]; rw [hs7]; exact hPc7
  have hA7_8 : m8.irq.base.regs 17#5 = 4#64 := by dsimp only [m8]; rw [hs7]; exact hA7_7
  have hA0_8 : m8.irq.base.regs 10#5 = 1#64 := by dsimp only [m8]; rw [hs7]; exact hA0_7
  have hMem8 : m8.irq.base.mem = m6.irq.base.mem := by dsimp only [m8]; rw [hs7]; exact hMem7
  have hUart8 : m8.irq.base.uartTx = m4.irq.base.uartTx := by dsimp only [m8]; rw [hs7]; exact hUart7
  -- Second SYS_IPC_VERIFY_MAC (mask = 1 -> ALWAYS REJ_!)
  have hm8 := trap_matches hTr8
  unfold handlerEntrySym at hm8
  rw [hEc8, hA7_8, hA0_8, hTr8.k1, hTr8.k2] at hm8
  have hCand2Lt : BitVec.ult (readU64 m8.irq.base.mem STAGE3_IPC_MSG_ADDR ^^^ 1#64) P61_BV = true := by
    rw [hMem8, hMb6M]
    rcases hMb with ⟨h0, _⟩ | ⟨hM, _⟩
    · rw [h0]; decide
    · rw [hM]; decide
  obtain ⟨n2, hn2Lo, hn2Hi, hOut2, hPc9, _, hUart9, _, _⟩ :=
    (handler_verify_mac_runs 1#64 (readU64 m8.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m8.irq.base.mem STAGE3_IPC_TAG_ADDR)
      m8.irq.base.regs m8.irq.base.mem m8.irq.base.uartTx m8.irq.base.mepc m8.irq.base.mtval m8.irq.mie
      (fun k => smps (7 + n1 + k)) hm8).2 hCand2Lt
  have hRej2 : (tagOf (readU64 m8.irq.base.mem STAGE3_IPC_MSG_ADDR ^^^ 1#64) ==
      readU64 m8.irq.base.mem STAGE3_IPC_TAG_ADDR) = false := by
    rw [hMem8, hMb6M, hMb6T]
    rcases hMb with ⟨h0, hS⟩ | ⟨hM, hT⟩
    · rw [h0, hS]; exact beq_false_of_ne (tagOf_ne_sentinel _)
    · rw [hM, hT]; exact beq_false_of_ne (Isolation.other_tag (by decide) (by decide) (by decide))
  rw [hRej2] at hUart9
  let m9 := runClint n2 (fun k => smps (7 + n1 + k)) m8
  have hMem9 : m9.irq.base.mem = m6.irq.base.mem := by
    cases hOut2 with | ret _ _ _ _ _ _ _ hm' => exact (hm' n2 (Nat.le_refl _)).trans hMem8
  have hU9 : PreemptUserState .B m9 := by
    cases hOut2 with
    | ret _ _ _ hX0 hp _ hr hm' hs' _ hms hmtv hpmp hh ht hmie hsoft hmsip _ hoff =>
      exact { kernelOk_of_mem_eq hTr8.toPreemptKernelOk (hm' n2 (Nat.le_refl _)) (hs' n2 (Nat.le_refl _))
        hpmp hmtv ((hr 0#5).trans hX0) hh ht (hmie.trans hTr8.mie) hsoft hmsip (hoff.trans hTr8.offset) with
        priv := hp, mstatus := hms }
  have hPc9' : m9.irq.base.pc = DOMB_VA_CODE + 28#64 := by rw [show m9 = _ from rfl, hPc9, hMepc8]; decide
  -- Step 7+n1+n2: lui a0, 3 (401C -> 4020)
  obtain ⟨mc9, mw9, hs9⟩ := hStepReg hU9 (smps (7 + n1 + n2)) 7 (by decide) hPc9' (by rw [hMem9]; exact hCode6 7 (by decide))
  have hDec7 : decodeStage3 (domBPayload[7]'(by decide)) = .base (.lui 10#5 3#20) := by decide
  rw [hDec7] at hs9; dsimp only [s3ExecBody] at hs9
  let m10 := stepClint (smps (7 + n1 + n2)) m9
  have hU10 : PreemptUserState .B m10 := (preempt_stepUser hU9 _).1.resolve_right fun ht => by
    have := ht.priv; rw [hs9, writeReg3_ne0 (by decide)] at this; dsimp only at this; rw [hU9.priv] at this; exact absurd this (by decide)
  have hPc10 : m10.irq.base.pc = DOMB_VA_CODE + 32#64 := by dsimp only [m10]; rw [hs9]; dsimp only; rw [hPc9']; decide
  have hA0_10 : m10.irq.base.regs 10#5 = 0x3000#64 := by dsimp only [m10]; rw [hs9]; rw [writeReg3_ne0 (by decide)]; simp
  have hMem10 : m10.irq.base.mem = m6.irq.base.mem := by dsimp only [m10]; rw [hs9]; exact hMem9
  have hUart10 : m10.irq.base.uartTx = m9.irq.base.uartTx := by dsimp only [m10]; rw [hs9]; rfl
  -- Step 8+n1+n2: ld a1, 0(a0) (4020 -> LOAD_PAGE_FAULT)
  obtain ⟨mc10, mw10, hs10⟩ := hStepReg hU10 (smps (8 + n1 + n2)) 8 (by decide) hPc10 (by rw [hMem10]; exact hCode6 8 (by decide))
  have hDec8 : decodeStage3 (domBPayload[8]'(by decide)) = .base (.ld 11#5 10#5 0#12) := by decide
  rw [hDec8] at hs10; dsimp only [s3ExecBody, doLoad3] at hs10
  obtain ⟨mw10', hbd10⟩ := Isolation.bumpDataWalk_eq { m10.irq.base with mcycle := mc10, mmuWalks := mw10 }
  rw [hbd10] at hs10
  have hdv10 : ({ m10.irq.base with mcycle := mc10, mmuWalks := mw10' } : Stage3State).dataView =
      { m10.irq.base with mcycle := mc10, mmuWalks := mw10' } := by
    unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hU10.mstatus]; decide)]
  have hVa10 : readReg3 { m10.irq.base with mcycle := mc10, mmuWalks := mw10 } 10#5 + (0#12).signExtend 64 = 0x3000#64 := by
    unfold readReg3; rw [hA0_10]; decide
  rw [hVa10, hdv10, trans_stage3_mcycle, trans_domB_va3000_pf hU10.satp hU10.pmp hU10.priv hU10.mstatus hU10.pt] at hs10; dsimp only at hs10; rw [trap3_mtvec_upd hU10.mtvec] at hs10
  let m11 := stepClint (smps (8 + n1 + n2)) m10
  have hTr11 : PreemptTrapState .B m11 := (preempt_stepUser hU10 _).1.resolve_left fun hu => by
    have := hu.priv; rw [hs10] at this; dsimp only at this; exact absurd this (by decide)
  have hPf11 : m11.irq.base.mcause = CAUSE_LOAD_PAGE_FAULT := by dsimp only [m11]; rw [hs10]
  have hMepc11 : m11.irq.base.mepc = DOMB_VA_CODE + 32#64 := by dsimp only [m11]; rw [hs10]; exact hPc10
  have hMem11 : m11.irq.base.mem = m6.irq.base.mem := by dsimp only [m11]; rw [hs10]; exact hMem10
  have hUart11 : m11.irq.base.uartTx = m9.irq.base.uartTx := by dsimp only [m11]; rw [hs10]; exact hUart10
  -- handler_domB_pf_runs (26 steps -> "MMU_", pc = 4024)
  have hm11 := trap_matches hTr11
  unfold handlerEntrySym at hm11
  rw [hPf11, hTr11.mie] at hm11
  obtain ⟨hOutPf, hPc12, _, hUart12, _, _⟩ :=
    handler_domB_pf_runs _ _ _ _ _ _ _ _ _ _ (fun k => smps (9 + n1 + n2 + k)) hm11
  obtain ⟨m12, hm12Eq⟩ : ∃ m12, m12 = runClint 26 (fun k => smps (9 + n1 + n2 + k)) m11 := ⟨_, rfl⟩
  have hMem12 : m12.irq.base.mem = m6.irq.base.mem := by
    rw [hm12Eq]; cases hOutPf with | ret _ _ _ _ _ _ _ hm' => exact (hm' 26 (Nat.le_refl _)).trans hMem11
  have hU12 : PreemptUserState .B m12 := by
    rw [hm12Eq]
    cases hOutPf with
    | ret _ _ _ hX0 hp _ hr hm' hs' _ hms hmtv hpmp hh ht hmie hsoft hmsip _ hoff =>
      exact { kernelOk_of_mem_eq hTr11.toPreemptKernelOk (hm' 26 (Nat.le_refl _)) (hs' 26 (Nat.le_refl _))
        hpmp hmtv ((hr 0#5).trans hX0) hh ht (hmie.trans hTr11.mie) hsoft hmsip (hoff.trans hTr11.offset) with
        priv := hp, mstatus := hms }
  have hPc12' : m12.irq.base.pc = DOMB_VA_CODE + 36#64 := by rw [hm12Eq, hPc12, hMepc11]; decide
  have hUart12' : m12.irq.base.uartTx = m11.irq.base.uartTx ++ textMmu := by rw [hm12Eq, hUart12]
  -- Step 35+n1+n2: lui a0, 1 (4024 -> 4028)
  obtain ⟨mc12, mw12, hs12⟩ := hStepReg hU12 (smps (35 + n1 + n2)) 9 (by decide) hPc12' (by rw [hMem12]; exact hCode6 9 (by decide))
  have hDec9 : decodeStage3 (domBPayload[9]'(by decide)) = .base (.lui 10#5 1#20) := by decide
  rw [hDec9] at hs12; dsimp only [s3ExecBody] at hs12
  let m13 := stepClint (smps (35 + n1 + n2)) m12
  have hU13 : PreemptUserState .B m13 := (preempt_stepUser hU12 _).1.resolve_right fun ht => by
    have := ht.priv; rw [hs12, writeReg3_ne0 (by decide)] at this; dsimp only at this; rw [hU12.priv] at this; exact absurd this (by decide)
  have hPc13 : m13.irq.base.pc = DOMB_VA_CODE + 40#64 := by dsimp only [m13]; rw [hs12]; dsimp only; rw [hPc12']; decide
  have hA0_13 : m13.irq.base.regs 10#5 = 0x1000#64 := by dsimp only [m13]; rw [hs12]; rw [writeReg3_ne0 (by decide)]; simp
  have hMem13 : m13.irq.base.mem = m6.irq.base.mem := by dsimp only [m13]; rw [hs12]; exact hMem12
  have hUart13 : m13.irq.base.uartTx = m12.irq.base.uartTx := by dsimp only [m13]; rw [hs12]; rfl
  -- Step 36+n1+n2: ld a1, 0(a0) (4028 -> LOAD_ACCESS_FAULT)
  obtain ⟨mc13, mw13, hs13⟩ := hStepReg hU13 (smps (36 + n1 + n2)) 10 (by decide) hPc13 (by rw [hMem13]; exact hCode6 10 (by decide))
  have hDec10 : decodeStage3 (domBPayload[10]'(by decide)) = .base (.ld 11#5 10#5 0#12) := by decide
  rw [hDec10] at hs13; dsimp only [s3ExecBody, doLoad3] at hs13
  obtain ⟨mw13', hbd13⟩ := Isolation.bumpDataWalk_eq { m13.irq.base with mcycle := mc13, mmuWalks := mw13 }
  rw [hbd13] at hs13
  have hdv13 : ({ m13.irq.base with mcycle := mc13, mmuWalks := mw13' } : Stage3State).dataView =
      { m13.irq.base with mcycle := mc13, mmuWalks := mw13' } := by
    unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hU13.mstatus]; decide)]
  have hVa13 : readReg3 { m13.irq.base with mcycle := mc13, mmuWalks := mw13 } 10#5 + (0#12).signExtend 64 = 0x1000#64 := by
    unfold readReg3; rw [hA0_13]; decide
  rw [hVa13, hdv13, trans_stage3_mcycle, trans_domB_va1000_af hU13.satp hU13.pmp hU13.priv hU13.mstatus hU13.pt] at hs13; dsimp only at hs13; rw [trap3_mtvec_upd hU13.mtvec] at hs13
  let m14 := stepClint (smps (36 + n1 + n2)) m13
  have hTr14 : PreemptTrapState .B m14 := (preempt_stepUser hU13 _).1.resolve_left fun hu => by
    have := hu.priv; rw [hs13] at this; dsimp only at this; exact absurd this (by decide)
  have hAf14 : m14.irq.base.mcause = CAUSE_LOAD_ACCESS_FAULT := by dsimp only [m14]; rw [hs13]; rfl
  have hMem14 : m14.irq.base.mem = m6.irq.base.mem := by dsimp only [m14]; rw [hs13]; exact hMem13
  have hUart14 : m14.irq.base.uartTx = m12.irq.base.uartTx := by dsimp only [m14]; rw [hs13]; exact hUart13
  -- handler_domB_af_runs (19 steps -> "OK\n", wfi)
  have hm14 := trap_matches hTr14
  unfold handlerEntrySym at hm14
  rw [hAf14, hTr14.mie] at hm14
  obtain ⟨hOutAf, hUart15, _, _⟩ :=
    handler_domB_af_runs _ _ _ _ _ _ _ _ _ _ (fun k => smps (37 + n1 + n2 + k)) hm14
  let N := 56 + n1 + n2
  have hRunN : runClint N smps m = runClint 19 (fun k => smps (37 + n1 + n2 + k)) m14 := by
    have h1 : runClint 3 smps m = m3 := rfl
    have h2 : runClint (3 + n1) smps m = m4 := by rw [runClint_add 3 n1, h1]
    have h3 : runClint (7 + n1) smps m = m8 := by
      rw [show 7 + n1 = (3 + n1) + 4 by omega, runClint_add, h2]
      dsimp only [runClint, m8, m7, m6, m5]
      simp only [Nat.add_zero, show 3 + n1 + 1 = 4 + n1 by omega, show 3 + n1 + 2 = 5 + n1 by omega, show 3 + n1 + 3 = 6 + n1 by omega]
    have h4 : runClint (7 + n1 + n2) smps m = m9 := by rw [runClint_add (7 + n1) n2, h3]
    have h5 : runClint (9 + n1 + n2) smps m = m11 := by
      rw [show 9 + n1 + n2 = (7 + n1 + n2) + 2 by omega, runClint_add, h4]
      dsimp only [runClint, m11, m10]
      simp only [Nat.add_zero, show 7 + n1 + n2 + 1 = 8 + n1 + n2 by omega]
    have h6 : runClint (35 + n1 + n2) smps m = m12 := by
      rw [show 35 + n1 + n2 = (9 + n1 + n2) + 26 by omega, runClint_add, h5, ← hm12Eq]
    have h7 : runClint (37 + n1 + n2) smps m = m14 := by
      rw [show 37 + n1 + n2 = (35 + n1 + n2) + 2 by omega, runClint_add, h6]
      dsimp only [runClint, m14, m13]
      simp only [Nat.add_zero, show 35 + n1 + n2 + 1 = 36 + n1 + n2 by omega]
    rw [show N = (37 + n1 + n2) + 19 by omega, runClint_add, h7]
  cases hOutAf with
  | haltB _ _ hHalt hMemF hSatpF _ hMieF =>
    refine ⟨N, by omega, by rw [hRunN]; exact hHalt, by rw [hRunN]; exact hMieF,
      by rw [hRunN]; exact hSatpF 19 (Nat.le_refl _), ?_, ?_⟩
    · rw [hRunN, hUart15, hUart14, hUart12', hUart11, hUart9, hUart8, hUart4, hUart3]; rfl
    · rw [hRunN, hMemF 19 (Nat.le_refl _), hMem14, hData6, hA0_4]

/-- **Closure 1 (`IsolationLimits.a_loops` eliminated):** even when Domain A runs an infinite loop
    `jal x0, 0` (`encJal 0#5 0#21`), CLINT timer preemption switches to Domain B at some step `j ≤ 13520`,
    and Domain B runs `domBPayload` to completion and prints `"REJ_REJ_MMU_OK\n"`, for arbitrary
    unused RAM `bg`, arbitrary initial GPRs `r0`, and arbitrary `ValidSchedule smps`. -/
theorem preempt_a_loops_B_prints_ok (bg : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    {smps : Nat → Sample} (hS : ValidSchedule smps) :
    let mem := overlayPrograms [encJal 0#5 0#21] domBPayload bg
    ∃ j N, PREEMPT_BOOT_STEPS < j ∧ j ≤ 13520 ∧ j < N ∧ N ≤ 13720 ∧
      PreemptBStarts j mem r0 smps ∧
      (afterClint N mem r0 smps).irq.base.halted = true ∧
      (afterClint N mem r0 smps).irq.mie = 0#64 ∧
      (afterClint N mem r0 smps).irq.base.satp = SATP_DOMB ∧
      (afterClint N mem r0 smps).irq.base.uartTx = textRej ++ textRej ++ textMmu ++ textOk := by
  let mem := overlayPrograms [encJal 0#5 0#21] domBPayload bg
  have hRom : RomLoaded mem := overlayPrograms_romLoaded _ _ _
  have hB0 := preempt_boot_userA mem hRom r0 smps
  -- Find the exact first step d0 ≥ 0 where the CLINT timer expires (constructive, zero-Mathlib)
  have hExFirst : ∀ (f : Nat → Bool) (B : Nat), f B = false →
      ∃ d0, d0 ≤ B ∧ f d0 = false ∧ ∀ d, d < d0 → f d = true := by
    intro f B
    induction B using Nat.strongRecOn with
    | ind B ih =>
      intro hB
      by_cases hPrev : ∃ d, d < B ∧ f d = false
      · obtain ⟨d, hd, hfd⟩ := hPrev
        obtain ⟨d0, hd0, hfd0, hmin⟩ := ih d hd hfd
        exact ⟨d0, by omega, hfd0, hmin⟩
      · exact ⟨B, Nat.le_refl _, hB, fun d hd => by
          cases hf : f d
          · exact absurd ⟨d, hd, hf⟩ hPrev
          · rfl⟩
  obtain ⟨d0, hd0LeB, hd0Exp, hd0Min⟩ := hExFirst
    (fun d => BitVec.ult (smps (PREEMPT_BOOT_STEPS + d)).tick ((smps 9331).tick + PREEMPT_QUANTUM))
    (13427 - PREEMPT_BOOT_STEPS) (validSchedule_expired hS (by decide) (by decide))
  have hd0Le : PREEMPT_BOOT_STEPS + d0 ≤ 13427 := by unfold PREEMPT_BOOT_STEPS at hd0LeB ⊢; omega
  -- While d ≤ d0, Domain A loops at PC = 0x2000 with empty UART and unsent mailbox
  have hLoop : ∀ d, d ≤ d0 →
      let m := afterClint (PREEMPT_BOOT_STEPS + d) mem r0 smps
      PreemptUserState .A m ∧ m.irq.base.pc = DOMA_VA_CODE ∧ m.irq.base.uartTx = [] ∧
      m.mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM ∧
      readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
      readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.add_zero]
      have hV := bootInitMem_vault mem
      exact ⟨hB0.1, hB0.2.1, hB0.2.2.2.2.1, hB0.2.2.2.2.2.2.2.2.1,
        by rw [hB0.2.2.2.1]; exact hV.2.2.2.1, by rw [hB0.2.2.2.1]; exact hV.2.2.2.2⟩
    | succ d ih =>
      intro hle
      obtain ⟨hu, hpc, huart, hcmp, hmsg, htag⟩ := ih (Nat.le_of_succ_le hle)
      have hFresh : BitVec.ult (smps (PREEMPT_BOOT_STEPS + d)).tick (afterClint (PREEMPT_BOOT_STEPS + d) mem r0 smps).mtimecmp = true := by
        rw [hcmp]; exact hd0Min d (Nat.lt_of_succ_le hle)
      have hW : readU32 (afterClint (PREEMPT_BOOT_STEPS + d) mem r0 smps).irq.base.mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 0)) = encJal 0#5 0#21 :=
        (domCode_word_preserved (d := .A) hRom r0 smps _ (by decide)).trans
          (overlayPrograms_domA_word (i := 0) (by decide) (by decide))
      obtain ⟨mc, mw, hStep⟩ := umode_exec_step hu (smps (PREEMPT_BOOT_STEPS + d)) (.inr hFresh) (k := 0) (by decide)
        (by rw [hpc]; decide) hW
      have hDec : decodeStage3 (encJal 0#5 0#21) = .base (.jal 0#5 0#21) := by decide
      rw [hDec] at hStep; dsimp only [s3ExecBody] at hStep
      have hE : afterClint (PREEMPT_BOOT_STEPS + (d + 1)) mem r0 smps =
          stepClint (smps (PREEMPT_BOOT_STEPS + d)) (afterClint (PREEMPT_BOOT_STEPS + d) mem r0 smps) := by
        rw [← Nat.add_assoc, afterClint_add]; dsimp only [runClint]; rw [Nat.add_zero]
      have hTgt : (afterClint (PREEMPT_BOOT_STEPS + d) mem r0 smps).irq.base.pc + (0#21).signExtend 64 = DOMA_VA_CODE := by
        rw [hpc]; decide
      rw [hTgt, show jumpMisaligned DOMA_VA_CODE = false by decide] at hStep
      simp only [Bool.false_eq_true, ↓reduceIte] at hStep
      rw [hE]
      refine ⟨(preempt_stepUser hu _).1.resolve_right fun ht => by
          have := ht.priv; rw [hStep, writeReg3_0] at this; dsimp only at this; rw [hu.priv] at this; exact absurd this (by decide),
        by rw [hStep, writeReg3_0], by rw [hStep, writeReg3_0]; dsimp only; exact huart, by rw [hStep, writeReg3_0]; dsimp only; exact hcmp,
        by rw [hStep, writeReg3_0]; dsimp only; exact hmsg, by rw [hStep, writeReg3_0]; dsimp only; exact htag⟩
  obtain ⟨huD, _, huartD, hcmpD, hmsgD, htagD⟩ := hLoop d0 (Nat.le_refl _)
  -- At step PREEMPT_BOOT_STEPS + d0, timer IRQ fires!
  have hStepMti := (preempt_stepUser huD (smps (PREEMPT_BOOT_STEPS + d0))).2.2.2.2 rfl (by rw [hcmpD]; exact hd0Exp)
  let kT := PREEMPT_BOOT_STEPS + d0 + 1
  have hET : afterClint kT mem r0 smps = stepClint (smps (PREEMPT_BOOT_STEPS + d0)) (afterClint (PREEMPT_BOOT_STEPS + d0) mem r0 smps) :=
    afterClint_add _ 1 mem r0 smps
  rw [← hET] at hStepMti
  obtain ⟨hTr, hMti⟩ := hStepMti
  have hMemT : (afterClint kT mem r0 smps).irq.base.mem = (afterClint (PREEMPT_BOOT_STEPS + d0) mem r0 smps).irq.base.mem := by
    rw [hET, stepClint_of_none (umode_clintAccess_none huD)]; unfold stepIrq
    rw [huD.running.1, umode_taken_A huD, hcmpD, hd0Exp]; rfl
  have hUartT : (afterClint kT mem r0 smps).irq.base.uartTx = [] := by
    rw [hET, stepClint_of_none (umode_clintAccess_none huD)]; unfold stepIrq
    rw [huD.running.1, umode_taken_A huD, hcmpD, hd0Exp]; exact huartD
  -- handler_mti_runs switches to Domain B in 47 steps
  have hmT := trap_matches hTr
  unfold handlerEntrySym at hmT
  rw [hMti, hUartT] at hmT
  obtain ⟨hOut, hMem47, hUart47, hMode, _⟩ := handler_mti_runs _ rfl _ _ _ _ _ _ _ _ _ _ (fun k => smps (kT + k)) hmT
  let j := kT + 47
  cases hOut with
  | switchB _ _ hSnt hPriv hPcB hRegsB hMsB hMtvecB _ _ _ hSatpB hPmpB hHaltB hTrapB hMieB hSoftB hMsipB _ hOffB =>
    have hMemB : (afterClint j mem r0 smps).irq.base.mem = (afterClint kT mem r0 smps).irq.base.mem := by
      rw [show j = kT + 47 from rfl, afterClint_add]; exact hMem47
    have hUartB : (afterClint j mem r0 smps).irq.base.uartTx = [] := by
      rw [show j = kT + 47 from rfl, afterClint_add]; exact hUart47.trans hUartT
    have hUB : PreemptUserState .B (afterClint j mem r0 smps) :=
      { satp := by rw [show j = kT + 47 from rfl, afterClint_add]; exact hSatpB
        pmp := by rw [show j = kT + 47 from rfl, afterClint_add]; exact hPmpB
        mtvec := by rw [show j = kT + 47 from rfl, afterClint_add]; exact hMtvecB
        x0 := by rw [show j = kT + 47 from rfl, afterClint_add, hRegsB]
        running := ⟨by rw [show j = kT + 47 from rfl, afterClint_add]; exact hHaltB,
                    by rw [show j = kT + 47 from rfl, afterClint_add]; exact hTrapB⟩
        rom := by rw [hMemB]; exact hTr.rom
        pt := fun a ha => by rw [hMemB]; exact hTr.pt a ha
        canary := by rw [hMemB]; exact hTr.canary
        k1 := by rw [hMemB]; exact hTr.k1
        k2 := by rw [hMemB]; exact hTr.k2
        mb := by rw [hMemB]; exact hTr.mb
        mie := by rw [show j = kT + 47 from rfl, afterClint_add]; exact hMieB
        soft := by rw [show j = kT + 47 from rfl, afterClint_add]; exact hSoftB
        msip := by rw [show j = kT + 47 from rfl, afterClint_add]; exact hMsipB
        offset := by rw [show j = kT + 47 from rfl, afterClint_add]; exact hOffB.trans hTr.offset
        priv := by rw [show j = kT + 47 from rfl, afterClint_add]; exact hPriv
        mstatus := by rw [show j = kT + 47 from rfl, afterClint_add]; exact hMsB }
    have hCodeB : ∀ i (hi : i < domBPayload.length),
        readU32 (afterClint j mem r0 smps).irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = domBPayload[i]'hi := fun i hi =>
      (domCode_word_preserved (d := .B) hRom r0 smps j (by have : domBPayload.length = 12 := rfl; omega)).trans
        (overlayPrograms_domB_word hi (by decide) (by decide))
    obtain ⟨nB, hnBLe, hHaltF, hMieF, hSatpF, hUartF, _⟩ :=
      preempt_domB_runs_to_ok (fun k => smps (j + k)) hUB
        (by rw [show j = kT + 47 from rfl, afterClint_add]; exact hPcB) hCodeB
        (.inl ⟨by rw [hMemB, hMemT]; exact hmsgD, by rw [hMemB, hMemT]; exact htagD⟩)
    have hTagS : readU64 (afterClint j mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
      rw [hMemB, hMemT]; exact htagD
    rw [hTagS] at hUartF; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, hUartB, List.nil_append] at hUartF
    have hPbs : PREEMPT_BOOT_STEPS = 9340 := rfl
    have hnBPos : 0 < nB := by
      cases hn : nB with
      | zero => simp only [hn, runClint] at hHaltF; rw [hUB.running.1] at hHaltF; exact absurd hHaltF (by decide)
      | succ _ => omega
    refine ⟨j, j + nB, by unfold j kT; omega, by unfold j kT; omega, by unfold j kT; omega, by unfold j kT; omega, ⟨⟨hUB.priv, hUB.satp⟩, ?_⟩,
      by rw [afterClint_add]; exact hHaltF, by rw [afterClint_add]; exact hMieF,
      by rw [afterClint_add]; exact hSatpF, by rw [afterClint_add]; exact hUartF⟩
    intro i hi
    by_cases h1 : i < PREEMPT_BOOT_STEPS
    · intro hB; have hp := (hB0.2.2.2.2.2.2.2.2.2.1 i h1).1; rw [hB.1] at hp; exact absurd hp (by decide)
    · by_cases h2 : i ≤ PREEMPT_BOOT_STEPS + d0
      · intro hB
        have hs := (hLoop (i - PREEMPT_BOOT_STEPS) (by omega)).1.satp
        rw [show PREEMPT_BOOT_STEPS + (i - PREEMPT_BOOT_STEPS) = i by omega, hB.2] at hs; revert hs; decide
      · intro hB
        have hm := (hMode (i - kT) (by unfold j at hi; omega)).1
        rw [← afterClint_add, show kT + (i - kT) = i by omega, hB.1] at hm; revert hm; decide

/-- Shared helper for any Domain A program that causes a non-`ecall` exception on its first instruction
    (covers both `ebreak` / `a_stops_b` and `loads0` / `forged_text`). -/
private theorem preempt_domA_first_fault_B_ok {a : List (BitVec 32)} (haLen : a.length ≤ 1024)
    (bg : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample)
    (hFault : let mem := overlayPrograms a domBPayload bg
      PreemptTrapState .A (afterClint 9341 mem r0 smps) ∧
      (afterClint 9341 mem r0 smps).irq.base.mcause ≠ CAUSE_ECALL_U ∧
      (afterClint 9341 mem r0 smps).irq.base.mcause ∈ userCauses ∧
      (afterClint 9341 mem r0 smps).irq.base.mem = bootInitMem mem ∧
      (afterClint 9341 mem r0 smps).irq.base.uartTx = []) :
    let mem := overlayPrograms a domBPayload bg
    PreemptBStarts 9393 mem r0 smps ∧
    (afterClint 9393 mem r0 smps).irq.base.uartTx = [] ∧
    ∃ N, N ≤ 9600 ∧
      (afterClint N mem r0 smps).irq.base.halted = true ∧
      (afterClint N mem r0 smps).irq.mie = 0#64 ∧
      (afterClint N mem r0 smps).irq.base.satp = SATP_DOMB ∧
      (afterClint N mem r0 smps).irq.base.uartTx = textRej ++ textRej ++ textMmu ++ textOk := by
  let mem := overlayPrograms a domBPayload bg
  have hRom : RomLoaded mem := overlayPrograms_romLoaded _ _ _
  have hPbs : PREEMPT_BOOT_STEPS = 9340 := rfl
  have hB0 := preempt_boot_userA mem hRom r0 smps; dsimp only at hB0
  obtain ⟨m9340, hm9340⟩ : ∃ m9340, m9340 = afterClint PREEMPT_BOOT_STEPS mem r0 smps := ⟨_, rfl⟩
  rw [← hm9340] at hB0
  obtain ⟨hTr, hNeEc, hUc, hMemT, hUartT⟩ := hFault
  obtain ⟨m9341, hm9341⟩ : ∃ m9341, m9341 = afterClint 9341 mem r0 smps := ⟨_, rfl⟩
  rw [← hm9341] at hTr hNeEc hUc hMemT hUartT
  have hNonNeg : BitVec.slt m9341.irq.base.mcause 0#64 = false := by
    have h : userCauses.all (fun x => !BitVec.slt x 0#64) = true := by decide
    have h1 := List.all_eq_true.mp h _ hUc
    cases hb : BitVec.slt m9341.irq.base.mcause 0#64
    · rfl
    · rw [hb] at h1; exact absurd h1 (by decide)
  have hmT := trap_matches hTr
  unfold handlerEntrySym at hmT
  rw [hUartT, hTr.mie] at hmT
  obtain ⟨hOut, hMem52, hUart52, hMode, _⟩ := handler_domA_fault_runs _ rfl _ _ _ _ _ _ _ _ _ _ _ hNonNeg hNeEc (fun k => smps (9341 + k)) hmT
  obtain ⟨m9393, hm9393⟩ : ∃ m9393, m9393 = afterClint 9393 mem r0 smps := ⟨_, rfl⟩
  have hEq9393 : m9393 = runClint 52 (fun k => smps (9341 + k)) m9341 := by
    rw [hm9393, show (9393 : Nat) = 9341 + 52 by decide, afterClint_add, ← hm9341]
  cases hOut with
  | switchB _ _ hSnt hPriv hPcB hRegsB hMsB hMtvecB _ _ _ hSatpB hPmpB hHaltB hTrapB hMieB hSoftB hMsipB _ hOffB =>
    have hMemB : m9393.irq.base.mem = bootInitMem mem := by
      rw [hEq9393]; exact hMem52.trans hMemT
    have hUartB : m9393.irq.base.uartTx = [] := by
      rw [hEq9393]; exact hUart52.trans hUartT
    have hUB : PreemptUserState .B m9393 :=
      { satp := by rw [hEq9393]; exact hSatpB
        pmp := by rw [hEq9393]; exact hPmpB
        mtvec := by rw [hEq9393]; exact hMtvecB
        x0 := by rw [hEq9393, hRegsB]
        running := ⟨by rw [hEq9393]; exact hHaltB,
                    by rw [hEq9393]; exact hTrapB⟩
        rom := by rw [hMemB]; exact bootInitMem_rom mem hRom
        pt := fun a ha => by rw [hMemB]; exact bootInitMem_pt mem ha
        canary := by rw [hMemB]; exact (bootInitMem_vault mem).1
        k1 := by rw [hMemB]; exact (bootInitMem_vault mem).2.1
        k2 := by rw [hMemB]; exact (bootInitMem_vault mem).2.2.1
        mb := .inl ⟨by rw [hMemB]; exact (bootInitMem_vault mem).2.2.2.1,
                    by rw [hMemB]; exact (bootInitMem_vault mem).2.2.2.2⟩
        mie := by rw [hEq9393]; exact hMieB
        soft := by rw [hEq9393]; exact hSoftB
        msip := by rw [hEq9393]; exact hMsipB
        offset := by rw [hEq9393]; exact hOffB.trans hTr.offset
        priv := by rw [hEq9393]; exact hPriv
        mstatus := by rw [hEq9393]; exact hMsB }
    have hCodeB : ∀ i (hi : i < domBPayload.length),
        readU32 m9393.irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = domBPayload[i]'hi := fun i hi => by
      rw [hm9393]; exact (domCode_word_preserved (d := .B) hRom r0 smps 9393 (by have : domBPayload.length = 12 := rfl; omega)).trans
        (overlayPrograms_domB_word hi haLen (by decide))
    obtain ⟨nB, hnBLe, hHaltF, hMieF, hSatpF, hUartF, _⟩ :=
      preempt_domB_runs_to_ok (fun k => smps (9393 + k)) hUB
        (by rw [hEq9393]; exact hPcB) hCodeB
        (.inl ⟨by rw [hMemB]; exact (bootInitMem_vault mem).2.2.2.1,
               by rw [hMemB]; exact (bootInitMem_vault mem).2.2.2.2⟩)
    have hTagS : readU64 m9393.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
      rw [hMemB]; exact (bootInitMem_vault mem).2.2.2.2
    rw [hTagS] at hUartF; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, hUartB, List.nil_append] at hUartF
    refine ⟨⟨⟨by rw [← hm9393]; exact hUB.priv, by rw [← hm9393]; exact hUB.satp⟩, fun i hi => ?_⟩,
      by rw [← hm9393]; exact hUartB, 9393 + nB, by omega,
      by rw [afterClint_add, ← hm9393]; exact hHaltF, by rw [afterClint_add, ← hm9393]; exact hMieF,
      by rw [afterClint_add, ← hm9393]; exact hSatpF, by rw [afterClint_add, ← hm9393]; exact hUartF⟩
    by_cases h1 : i < PREEMPT_BOOT_STEPS
    · intro hB; have hp := (hB0.2.2.2.2.2.2.2.2.2.1 i h1).1; rw [hB.1] at hp; exact absurd hp (by decide)
    · by_cases h2 : i = PREEMPT_BOOT_STEPS
      · subst h2; intro hB; have hs := hB.2; rw [← hm9340, hB0.1.satp] at hs; exact absurd hs (by decide)
      · intro hB
        have hm := (hMode (i - 9341) (by omega)).1
        rw [hm9341, ← afterClint_add, show 9341 + (i - 9341) = i by omega, hB.1] at hm; exact absurd hm (by decide)

/-- **Closure 2 (`IsolationLimits.a_stops_b` eliminated):** even when Domain A immediately traps with
    `ebreak`, the kernel contains the fault, switches to Domain B at step `9393`, and Domain B runs
    `domBPayload` and prints `"REJ_REJ_MMU_OK\n"`, for arbitrary unused RAM, `r0`, and `ValidSchedule`. -/
theorem preempt_a_stops_b_B_prints_ok (bg : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    {smps : Nat → Sample} (hS : ValidSchedule smps) :
    let mem := overlayPrograms [encEbreak] domBPayload bg
    PreemptBStarts 9393 mem r0 smps ∧
    ∃ N, N ≤ 9600 ∧
      (afterClint N mem r0 smps).irq.base.halted = true ∧
      (afterClint N mem r0 smps).irq.mie = 0#64 ∧
      (afterClint N mem r0 smps).irq.base.satp = SATP_DOMB ∧
      (afterClint N mem r0 smps).irq.base.uartTx = textRej ++ textRej ++ textMmu ++ textOk := by
  let mem := overlayPrograms [encEbreak] domBPayload bg
  have hRom : RomLoaded mem := overlayPrograms_romLoaded _ _ _
  have hB0 := preempt_boot_userA mem hRom r0 smps; dsimp only at hB0; rw [show PREEMPT_BOOT_STEPS = 9340 from rfl] at hB0
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = afterClint 9340 mem r0 smps := ⟨_, rfl⟩
  rw [← hm0] at hB0
  have hFresh : BitVec.ult (smps 9340).tick m0.mtimecmp = true := by
    rw [hB0.2.2.2.2.2.2.2.2.1]; exact validSchedule_fresh hS (by decide) (by decide)
  have hW : readU32 m0.irq.base.mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 0)) = encEbreak := by
    rw [hm0]; exact (domCode_word_preserved (d := .A) hRom r0 smps 9340 (by decide)).trans
      (overlayPrograms_domA_word (i := 0) (by decide) (by decide))
  obtain ⟨mc, mw, hStep⟩ := umode_exec_step hB0.1 (smps 9340) (.inr hFresh) (k := 0) (by decide)
    (by rw [hB0.2.1]; decide) hW
  have hDec : decodeStage3 encEbreak = .base .ebreak := by decide
  rw [hDec] at hStep; dsimp only [s3ExecBody] at hStep
  have hE1 : afterClint 9341 mem r0 smps = stepClint (smps 9340) m0 := by
    rw [hm0]; exact afterClint_add 9340 1 mem r0 smps
  rw [trap3_mtvec_upd hB0.1.mtvec] at hStep
  have hTr : PreemptTrapState .A (afterClint 9341 mem r0 smps) := by
    rw [hE1]; exact (preempt_stepUser hB0.1 _).1.resolve_left fun hu => by
      have := hu.priv; rw [hStep] at this; dsimp only at this; exact absurd this (by decide)
  have hC : (afterClint 9341 mem r0 smps).irq.base.mcause = CAUSE_BREAKPOINT := by
    rw [hE1, hStep]
  have hRes := preempt_domA_first_fault_B_ok (by decide) bg r0 smps
    ⟨hTr, by rw [hC]; decide, by rw [hC]; decide, by rw [hE1, hStep]; dsimp only; exact hB0.2.2.2.1,
      by rw [hE1, hStep]; dsimp only; exact hB0.2.2.2.2.1⟩
  exact ⟨hRes.1, hRes.2.2⟩

/-- **Closure 3 (`IsolationLimits.forged_text` eliminated):** when Domain A runs `loads0` (a load
    from unmapped VA `0`), Domain A does NOT forge `"MMU_"` (`uartTx = []` at Domain B entry),
    the kernel switches cleanly to Domain B at step `9393`, and Domain B prints `"REJ_REJ_MMU_OK\n"`. -/
theorem preempt_forged_text_eliminated (bg : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    {smps : Nat → Sample} (hS : ValidSchedule smps) :
    let mem := overlayPrograms Isolation.loads0 domBPayload bg
    PreemptBStarts 9393 mem r0 smps ∧
    (afterClint 9393 mem r0 smps).irq.base.uartTx = [] ∧
    ∃ N, N ≤ 9600 ∧
      (afterClint N mem r0 smps).irq.base.halted = true ∧
      (afterClint N mem r0 smps).irq.mie = 0#64 ∧
      (afterClint N mem r0 smps).irq.base.satp = SATP_DOMB ∧
      (afterClint N mem r0 smps).irq.base.uartTx = textRej ++ textRej ++ textMmu ++ textOk := by
  let mem := overlayPrograms Isolation.loads0 domBPayload bg
  have hRom : RomLoaded mem := overlayPrograms_romLoaded _ _ _
  have hB0 := preempt_boot_userA mem hRom r0 smps; dsimp only at hB0; rw [show PREEMPT_BOOT_STEPS = 9340 from rfl] at hB0
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = afterClint 9340 mem r0 smps := ⟨_, rfl⟩
  rw [← hm0] at hB0
  have hFresh : BitVec.ult (smps 9340).tick m0.mtimecmp = true := by
    rw [hB0.2.2.2.2.2.2.2.2.1]; exact validSchedule_fresh hS (by decide) (by decide)
  have hW : readU32 m0.irq.base.mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 0)) = encLd 11#5 0#5 0#12 := by
    rw [hm0]; exact (domCode_word_preserved (d := .A) hRom r0 smps 9340 (by decide)).trans
      (overlayPrograms_domA_word (i := 0) (by decide) (by decide))
  obtain ⟨mc, mw, hStep⟩ := umode_exec_step hB0.1 (smps 9340) (.inr hFresh) (k := 0) (by decide)
    (by rw [hB0.2.1]; decide) hW
  have hDec : decodeStage3 (encLd 11#5 0#5 0#12) = .base (.ld 11#5 0#5 0#12) := by decide
  rw [hDec] at hStep; dsimp only [s3ExecBody, doLoad3] at hStep
  obtain ⟨mw', hbd⟩ := Isolation.bumpDataWalk_eq { m0.irq.base with mcycle := mc, mmuWalks := mw }
  rw [hbd] at hStep
  have hdv : ({ m0.irq.base with mcycle := mc, mmuWalks := mw' } : Stage3State).dataView =
      { m0.irq.base with mcycle := mc, mmuWalks := mw' } := by
    unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hB0.1.mstatus]; decide)]
  have hVa : readReg3 { m0.irq.base with mcycle := mc, mmuWalks := mw } 0#5 + (0#12).signExtend 64 = 0#64 := by
    unfold readReg3; simp only [beq_self_eq_true, ↓reduceIte]; decide
  rw [hVa, hdv, trans_stage3_mcycle, trans_domA_null_pf hB0.1.satp hB0.1.pmp hB0.1.priv hB0.1.mstatus hB0.1.pt] at hStep
  dsimp only at hStep
  have hE1 : afterClint 9341 mem r0 smps = stepClint (smps 9340) m0 := by
    rw [hm0]; exact afterClint_add 9340 1 mem r0 smps
  rw [trap3_mtvec_upd hB0.1.mtvec] at hStep
  have hTr : PreemptTrapState .A (afterClint 9341 mem r0 smps) := by
    rw [hE1]; exact (preempt_stepUser hB0.1 _).1.resolve_left fun hu => by
      have := hu.priv; rw [hStep] at this; dsimp only at this; exact absurd this (by decide)
  have hC : (afterClint 9341 mem r0 smps).irq.base.mcause = CAUSE_LOAD_PAGE_FAULT := by
    rw [hE1, hStep]
  exact preempt_domA_first_fault_B_ok (by decide) bg r0 smps
    ⟨hTr, by rw [hC]; decide, by rw [hC]; decide, by rw [hE1, hStep]; dsimp only; exact hB0.2.2.2.1,
      by rw [hE1, hStep]; dsimp only; exact hB0.2.2.2.2.1⟩

/-- **Closure 4 (`IsolationLimits.tampered_message_accepted` eliminated):** when Domain A runs `sends1`
    (sending `1`) and Domain B runs `flips` (asking about bits 0 and 61 flipped, i.e., `2^61`),
    `bootStage3PreemptStrictRom` refuses with `a0 = -1#64` (NOT `1#64`!) and silent UART after `"IPC_"`,
    and Domain B halts on `ebreak` with `a0 = -1#64`, for arbitrary unused RAM, `r0`, and `ValidSchedule`. -/
theorem preempt_tampered_rejected (bg : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    {smps : Nat → Sample} (hS : ValidSchedule smps) :
    let mem := overlayPrograms Isolation.sends1 Isolation.flips bg
    ∃ j N, j ≤ 9440 ∧ N ≤ 9500 ∧
      PreemptBStarts j mem r0 smps ∧
      (afterClint N mem r0 smps).irq.base.halted = true ∧
      (afterClint N mem r0 smps).irq.mie = 0#64 ∧
      (afterClint N mem r0 smps).irq.base.satp = SATP_DOMB ∧
      (afterClint N mem r0 smps).irq.base.regs 10#5 = -1#64 ∧
      (afterClint N mem r0 smps).irq.base.uartTx = textIpc := by
  let mem := overlayPrograms Isolation.sends1 Isolation.flips bg
  have hRom : RomLoaded mem := overlayPrograms_romLoaded _ _ _
  have hB0 := preempt_boot_userA mem hRom r0 smps; dsimp only at hB0; rw [show PREEMPT_BOOT_STEPS = 9340 from rfl] at hB0
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = afterClint 9340 mem r0 smps := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = afterClint 9341 mem r0 smps := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = afterClint 9342 mem r0 smps := ⟨_, rfl⟩
  obtain ⟨m3, hm3Eq⟩ : ∃ m3, m3 = afterClint 9343 mem r0 smps := ⟨_, rfl⟩
  rw [← hm0] at hB0
  -- Step 9340: addi a0, x0, 1
  have hFresh0 : BitVec.ult (smps 9340).tick m0.mtimecmp = true := by
    rw [hB0.2.2.2.2.2.2.2.2.1]; exact validSchedule_fresh hS (by decide) (by decide)
  obtain ⟨mc0, mw0, hs0⟩ := umode_exec_step hB0.1 (smps 9340) (.inr hFresh0) (k := 0) (by decide)
    (by rw [hB0.2.1]; decide) (w := Isolation.sends1[0]'(by decide)) (by rw [hm0]; exact (domCode_word_preserved (d := .A) hRom r0 smps 9340 (by decide)).trans (overlayPrograms_domA_word (i := 0) (by decide) (by decide)))
  have hDec0 : decodeStage3 (Isolation.sends1[0]'(by decide)) = .base (.addi 10#5 0#5 1#12) := by decide
  rw [hDec0] at hs0; dsimp only [s3ExecBody] at hs0; rw [writeReg3_ne0 (by decide)] at hs0
  have hE1 : m1 = stepClint (smps 9340) m0 := by rw [hm1, hm0]; exact afterClint_add 9340 1 mem r0 smps
  have hU1 : PreemptUserState .A m1 := by
    rw [hE1]; exact (preempt_stepUser hB0.1 _).1.resolve_right fun ht => by
      have := ht.priv; rw [hs0] at this; dsimp only at this; rw [hB0.1.priv] at this; exact absurd this (by decide)
  have hPc1 : m1.irq.base.pc = DOMA_VA_CODE + 4#64 := by rw [hE1, hs0]; dsimp only; rw [hB0.2.1]
  have hA0_1 : m1.irq.base.regs 10#5 = 1#64 := by rw [hE1, hs0]; dsimp only [readReg3]; simp
  have hCmp1 : m1.mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM := by rw [hE1, hs0]; dsimp only; exact hB0.2.2.2.2.2.2.2.2.1
  have hUart1 : m1.irq.base.uartTx = [] := by rw [hE1, hs0]; dsimp only; exact hB0.2.2.2.2.1
  -- Step 9341: addi a7, x0, 3
  have hFresh1 : BitVec.ult (smps 9341).tick m1.mtimecmp = true := by
    rw [hCmp1]; exact validSchedule_fresh hS (by decide) (by decide)
  obtain ⟨mc1, mw1, hs1⟩ := umode_exec_step hU1 (smps 9341) (.inr hFresh1) (k := 1) (by decide)
    hPc1 (w := Isolation.sends1[1]'(by decide)) (by rw [hm1]; exact (domCode_word_preserved (d := .A) hRom r0 smps 9341 (by decide)).trans (overlayPrograms_domA_word (i := 1) (by decide) (by decide)))
  have hDec1 : decodeStage3 (Isolation.sends1[1]'(by decide)) = .base (.addi 17#5 0#5 3#12) := by decide
  rw [hDec1] at hs1; dsimp only [s3ExecBody] at hs1; rw [writeReg3_ne0 (by decide)] at hs1
  have hE2 : m2 = stepClint (smps 9341) m1 := by rw [hm2, hm1]; exact afterClint_add 9341 1 mem r0 smps
  have hU2 : PreemptUserState .A m2 := by
    rw [hE2]; exact (preempt_stepUser hU1 _).1.resolve_right fun ht => by
      have := ht.priv; rw [hs1] at this; dsimp only at this; rw [hU1.priv] at this; exact absurd this (by decide)
  have hPc2 : m2.irq.base.pc = DOMA_VA_CODE + 8#64 := by rw [hE2, hs1]; dsimp only; rw [hPc1]; decide
  have hA0_2 : m2.irq.base.regs 10#5 = 1#64 := by rw [hE2, hs1]; dsimp only; simp only [show (10#5 == 17#5) = false by decide, Bool.false_eq_true, ↓reduceIte]; exact hA0_1
  have hA7_2 : m2.irq.base.regs 17#5 = 3#64 := by rw [hE2, hs1]; dsimp only [readReg3]; simp
  have hCmp2 : m2.mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM := by rw [hE2, hs1]; dsimp only; exact hCmp1
  have hUart2 : m2.irq.base.uartTx = [] := by rw [hE2, hs1]; dsimp only; exact hUart1
  -- Step 9342: ecall
  have hFresh2 : BitVec.ult (smps 9342).tick m2.mtimecmp = true := by
    rw [hCmp2]; exact validSchedule_fresh hS (by decide) (by decide)
  obtain ⟨mc2, mw2, hs2⟩ := umode_exec_step hU2 (smps 9342) (.inr hFresh2) (k := 2) (by decide)
    hPc2 (w := Isolation.sends1[2]'(by decide)) (by rw [hm2]; exact (domCode_word_preserved (d := .A) hRom r0 smps 9342 (by decide)).trans (overlayPrograms_domA_word (i := 2) (by decide) (by decide)))
  have hDec2 : decodeStage3 (Isolation.sends1[2]'(by decide)) = .base .ecall := by decide
  rw [hDec2] at hs2; dsimp only [s3ExecBody] at hs2
  rw [trap3_mtvec_upd hU2.mtvec, hU2.priv] at hs2
  simp only [beq_self_eq_true, ↓reduceIte] at hs2
  have hE3 : m3 = stepClint (smps 9342) m2 := by rw [hm3Eq, hm2]; exact afterClint_add 9342 1 mem r0 smps
  have hTr3 : PreemptTrapState .A m3 := by
    rw [hE3]; exact (preempt_stepUser hU2 _).1.resolve_left fun hu => by
      have := hu.priv; rw [hs2] at this; dsimp only at this; exact absurd this (by decide)
  have hEc3 : m3.irq.base.mcause = CAUSE_ECALL_U := by rw [hE3, hs2]
  have hA0_3 : m3.irq.base.regs 10#5 = 1#64 := by rw [hE3, hs2]; dsimp only; exact hA0_2
  have hA7_3 : m3.irq.base.regs 17#5 = 3#64 := by rw [hE3, hs2]; dsimp only; exact hA7_2
  have hUart3 : m3.irq.base.uartTx = [] := by rw [hE3, hs2]; dsimp only; exact hUart2
  -- handler_send_mac_runs (a0 = 1 < P61 -> switches to B in nS ∈ {92, 93} steps)
  have hm3 := trap_matches hTr3
  unfold handlerEntrySym at hm3
  rw [hEc3, hA7_3, hA0_3, hTr3.k1, hTr3.k2, hUart3] at hm3
  obtain ⟨nS, hnS, hOutS, hMemS, hUartS, hModeS, _⟩ :=
    (handler_send_mac_runs 1#64 _ _ _ _ _ _ _ _ (fun k => smps (9343 + k)) hm3).2 (by decide)
  let j := 9343 + nS
  have hjLe : j ≤ 9440 := by rcases hnS with rfl | rfl <;> omega
  cases hOutS with
  | switchB _ _ hSnt hPrivB hPcB hRegsB hMsB hMtvecB _ _ _ hSatpB hPmpB hHaltB hTrapB hMieB hSoftB hMsipB _ hOffB =>
    have hMemB : (afterClint j mem r0 smps).irq.base.mem =
        writeU64 (writeU64 m3.irq.base.mem STAGE3_IPC_MSG_ADDR 1#64) STAGE3_IPC_TAG_ADDR (tagOf 1#64) := by
      rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq, hMemS]
    have hUartB : (afterClint j mem r0 smps).irq.base.uartTx = textIpc := by
      rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq, hUartS]; rfl
    have hMsgB : readU64 (afterClint j mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 1#64 := by
      rw [hMemB, Isolation.readU64_off (by decide) (by decide) (by decide), Isolation.readU64_on]
    have hTagB : readU64 (afterClint j mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 1#64 := by
      rw [hMemB, Isolation.readU64_on]
    have hUB : PreemptUserState .B (afterClint j mem r0 smps) :=
      { satp := by rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq]; exact hSatpB
        pmp := by rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq]; exact hPmpB
        mtvec := by rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq]; exact hMtvecB
        x0 := by rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq, hRegsB]
        running := ⟨by rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq]; exact hHaltB,
                    by rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq]; exact hTrapB⟩
        rom := fun i hi => (readU32_congr fun b hb => by
          rw [hMemB, writeU64_disj (.inl (by unfold pcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
              writeU64_disj (.inl (by unfold pcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]).trans (hTr3.rom i hi)
        pt := fun a ha => by
          have hp := (inPtPages_iff a).mp ha
          rw [hMemB, writeU64_disj (.inr (by unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
              writeU64_disj (.inr (by unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
          exact hTr3.pt a ha
        canary := by rw [hMemB, writeU64_disj (.inl (by decide)) (by decide), writeU64_disj (.inl (by decide)) (by decide)]; exact hTr3.canary
        k1 := by rw [hMemB, Isolation.readU64_off (by decide) (by decide) (by decide), Isolation.readU64_off (by decide) (by decide) (by decide)]; exact hTr3.k1
        k2 := by rw [hMemB, Isolation.readU64_off (by decide) (by decide) (by decide), Isolation.readU64_off (by decide) (by decide) (by decide)]; exact hTr3.k2
        mb := .inr ⟨1#64, by decide, hMsgB, hTagB⟩
        mie := by rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq]; exact hMieB
        soft := by rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq]; exact hSoftB
        msip := by rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq]; exact hMsipB
        offset := by rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq]; exact hOffB.trans hTr3.offset
        priv := by rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq]; exact hPrivB
        mstatus := by rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq]; exact hMsB }
    -- Run Isolation.flips (6 instructions: addi, slli, ori, addi, ecall -> 34 steps (-1), ebreak -> 12 steps halt)
    have hFlipsW : ∀ stepIdx i (hi : i < Isolation.flips.length),
        readU32 (afterClint stepIdx mem r0 smps).irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = Isolation.flips[i]'hi := fun stepIdx i hi =>
      (domCode_word_preserved (d := .B) hRom r0 smps stepIdx (by have : Isolation.flips.length = 6 := rfl; omega)).trans
        (overlayPrograms_domB_word hi (by decide) (by decide))
    -- j+0: addi a0, x0, 1
    obtain ⟨_, _, hfb0⟩ := umode_exec_step hUB (smps j) (.inl rfl) (k := 0) (by decide)
      (by rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq, hPcB]; decide) (hFlipsW j 0 (by decide))
    have hfd0 : decodeStage3 (Isolation.flips[0]'(by decide)) = .base (.addi 10#5 0#5 1#12) := by decide
    rw [hfd0] at hfb0; dsimp only [s3ExecBody] at hfb0; rw [writeReg3_ne0 (by decide)] at hfb0
    have heB1 : afterClint (j + 1) mem r0 smps = stepClint (smps j) (afterClint j mem r0 smps) := afterClint_add j 1 mem r0 smps
    have hUB1 : PreemptUserState .B (afterClint (j + 1) mem r0 smps) := by
      rw [heB1]; exact (preempt_stepUser hUB _).1.resolve_right fun ht => by
        have := ht.priv; rw [hfb0] at this; dsimp only at this; rw [hUB.priv] at this; exact absurd this (by decide)
    have hPcB1 : (afterClint (j + 1) mem r0 smps).irq.base.pc = DOMB_VA_CODE + 4#64 := by
      rw [heB1, hfb0]; dsimp only; rw [show j = 9343 + nS from rfl, afterClint_add, ← hm3Eq, hPcB]
    have hA0B1 : (afterClint (j + 1) mem r0 smps).irq.base.regs 10#5 = 1#64 := by rw [heB1, hfb0]; dsimp only [readReg3]; simp
    have hMemB1 : (afterClint (j + 1) mem r0 smps).irq.base.mem = (afterClint j mem r0 smps).irq.base.mem := by rw [heB1, hfb0]
    have hUartB1 : (afterClint (j + 1) mem r0 smps).irq.base.uartTx = textIpc := by rw [heB1, hfb0]; dsimp only; exact hUartB
    -- j+1: slli a0, a0, 61
    obtain ⟨_, _, hfb1⟩ := umode_exec_step hUB1 (smps (j + 1)) (.inl rfl) (k := 1) (by decide) hPcB1 (hFlipsW (j + 1) 1 (by decide))
    have hfd1 : decodeStage3 (Isolation.flips[1]'(by decide)) = .base (.slli 10#5 10#5 61#6) := by decide
    rw [hfd1] at hfb1; dsimp only [s3ExecBody] at hfb1; rw [writeReg3_ne0 (by decide)] at hfb1
    have heB2 : afterClint (j + 2) mem r0 smps = stepClint (smps (j + 1)) (afterClint (j + 1) mem r0 smps) := afterClint_add (j + 1) 1 mem r0 smps
    have hUB2 : PreemptUserState .B (afterClint (j + 2) mem r0 smps) := by
      rw [heB2]; exact (preempt_stepUser hUB1 _).1.resolve_right fun ht => by
        have := ht.priv; rw [hfb1] at this; dsimp only at this; rw [hUB1.priv] at this; exact absurd this (by decide)
    have hPcB2 : (afterClint (j + 2) mem r0 smps).irq.base.pc = DOMB_VA_CODE + 8#64 := by rw [heB2, hfb1]; dsimp only; rw [hPcB1]; decide
    have hA0B2 : (afterClint (j + 2) mem r0 smps).irq.base.regs 10#5 = 0x2000000000000000#64 := by
      rw [heB2, hfb1]; dsimp only [readReg3]; rw [hA0B1]; decide
    have hMemB2 : (afterClint (j + 2) mem r0 smps).irq.base.mem = (afterClint j mem r0 smps).irq.base.mem := by rw [heB2, hfb1]; dsimp only; exact hMemB1
    have hUartB2 : (afterClint (j + 2) mem r0 smps).irq.base.uartTx = textIpc := by rw [heB2, hfb1]; dsimp only; exact hUartB1
    -- j+2: ori a0, a0, 1
    obtain ⟨_, _, hfb2⟩ := umode_exec_step hUB2 (smps (j + 2)) (.inl rfl) (k := 2) (by decide) hPcB2 (hFlipsW (j + 2) 2 (by decide))
    have hfd2 : decodeStage3 (Isolation.flips[2]'(by decide)) = .base (.ori 10#5 10#5 1#12) := by decide
    rw [hfd2] at hfb2; dsimp only [s3ExecBody] at hfb2; rw [writeReg3_ne0 (by decide)] at hfb2
    have heB3 : afterClint (j + 3) mem r0 smps = stepClint (smps (j + 2)) (afterClint (j + 2) mem r0 smps) := afterClint_add (j + 2) 1 mem r0 smps
    have hUB3 : PreemptUserState .B (afterClint (j + 3) mem r0 smps) := by
      rw [heB3]; exact (preempt_stepUser hUB2 _).1.resolve_right fun ht => by
        have := ht.priv; rw [hfb2] at this; dsimp only at this; rw [hUB2.priv] at this; exact absurd this (by decide)
    have hPcB3 : (afterClint (j + 3) mem r0 smps).irq.base.pc = DOMB_VA_CODE + 12#64 := by rw [heB3, hfb2]; dsimp only; rw [hPcB2]; decide
    have hA0B3 : (afterClint (j + 3) mem r0 smps).irq.base.regs 10#5 = 0x2000000000000001#64 := by
      rw [heB3, hfb2]; dsimp only [readReg3]; rw [hA0B2]; decide
    have hMemB3 : (afterClint (j + 3) mem r0 smps).irq.base.mem = (afterClint j mem r0 smps).irq.base.mem := by rw [heB3, hfb2]; dsimp only; exact hMemB2
    have hUartB3 : (afterClint (j + 3) mem r0 smps).irq.base.uartTx = textIpc := by rw [heB3, hfb2]; dsimp only; exact hUartB2
    -- j+3: addi a7, x0, 4
    obtain ⟨_, _, hfb3⟩ := umode_exec_step hUB3 (smps (j + 3)) (.inl rfl) (k := 3) (by decide) hPcB3 (hFlipsW (j + 3) 3 (by decide))
    have hfd3 : decodeStage3 (Isolation.flips[3]'(by decide)) = .base (.addi 17#5 0#5 4#12) := by decide
    rw [hfd3] at hfb3; dsimp only [s3ExecBody] at hfb3; rw [writeReg3_ne0 (by decide)] at hfb3
    have heB4 : afterClint (j + 4) mem r0 smps = stepClint (smps (j + 3)) (afterClint (j + 3) mem r0 smps) := afterClint_add (j + 3) 1 mem r0 smps
    have hUB4 : PreemptUserState .B (afterClint (j + 4) mem r0 smps) := by
      rw [heB4]; exact (preempt_stepUser hUB3 _).1.resolve_right fun ht => by
        have := ht.priv; rw [hfb3] at this; dsimp only at this; rw [hUB3.priv] at this; exact absurd this (by decide)
    have hPcB4 : (afterClint (j + 4) mem r0 smps).irq.base.pc = DOMB_VA_CODE + 16#64 := by rw [heB4, hfb3]; dsimp only; rw [hPcB3]; decide
    have hA0B4 : (afterClint (j + 4) mem r0 smps).irq.base.regs 10#5 = 0x2000000000000001#64 := by rw [heB4, hfb3]; dsimp only; simp only [show (10#5 == 17#5) = false by decide, Bool.false_eq_true, ↓reduceIte]; exact hA0B3
    have hA7B4 : (afterClint (j + 4) mem r0 smps).irq.base.regs 17#5 = 4#64 := by rw [heB4, hfb3]; dsimp only [readReg3]; simp
    have hMemB4 : (afterClint (j + 4) mem r0 smps).irq.base.mem = (afterClint j mem r0 smps).irq.base.mem := by rw [heB4, hfb3]; dsimp only; exact hMemB3
    have hUartB4 : (afterClint (j + 4) mem r0 smps).irq.base.uartTx = textIpc := by rw [heB4, hfb3]; dsimp only; exact hUartB3
    -- j+4: ecall -> trap CAUSE_ECALL_U
    obtain ⟨mcB4, mwB4, hfb4⟩ := umode_exec_step hUB4 (smps (j + 4)) (.inl rfl) (k := 4) (by decide) hPcB4 (hFlipsW (j + 4) 4 (by decide))
    have hfd4 : decodeStage3 (Isolation.flips[4]'(by decide)) = .base .ecall := by decide
    rw [hfd4] at hfb4; dsimp only [s3ExecBody] at hfb4
    rw [trap3_mtvec_upd hUB4.mtvec, hUB4.priv] at hfb4
    simp only [beq_self_eq_true, ↓reduceIte] at hfb4
    have heB5 : afterClint (j + 5) mem r0 smps = stepClint (smps (j + 4)) (afterClint (j + 4) mem r0 smps) := afterClint_add (j + 4) 1 mem r0 smps
    have hTrB5 : PreemptTrapState .B (afterClint (j + 5) mem r0 smps) := by
      rw [heB5]; exact (preempt_stepUser hUB4 _).1.resolve_left fun hu => by
        have := hu.priv; rw [hfb4] at this; dsimp only at this; exact absurd this (by decide)
    have hEcB5 : (afterClint (j + 5) mem r0 smps).irq.base.mcause = CAUSE_ECALL_U := by rw [heB5, hfb4]
    have hMepcB5 : (afterClint (j + 5) mem r0 smps).irq.base.mepc = DOMB_VA_CODE + 16#64 := by rw [heB5, hfb4]; dsimp only; exact hPcB4
    have hA0B5 : (afterClint (j + 5) mem r0 smps).irq.base.regs 10#5 = 0x2000000000000001#64 := by rw [heB5, hfb4]; dsimp only; exact hA0B4
    have hA7B5 : (afterClint (j + 5) mem r0 smps).irq.base.regs 17#5 = 4#64 := by rw [heB5, hfb4]; dsimp only; exact hA7B4
    have hMemB5 : (afterClint (j + 5) mem r0 smps).irq.base.mem = (afterClint j mem r0 smps).irq.base.mem := by rw [heB5, hfb4]; dsimp only; exact hMemB4
    have hUartB5 : (afterClint (j + 5) mem r0 smps).irq.base.uartTx = textIpc := by rw [heB5, hfb4]; dsimp only; exact hUartB4
    -- handler_verify_mac_runs refuses cand = 2^61 ≥ P61 in 34 steps with a0 = -1#64 and unchanged UART
    have hmB5 := trap_matches hTrB5
    unfold handlerEntrySym at hmB5
    rw [hEcB5, hA7B5, hA0B5, hTrB5.k1, hTrB5.k2, hUartB5] at hmB5
    have hCandGe : BitVec.ult (readU64 (afterClint (j + 5) mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR ^^^ 0x2000000000000001#64) P61_BV = false := by
      rw [hMemB5, hMsgB]; decide
    obtain ⟨hOutV, hPcV, hRegsV, hUartV, _, _⟩ :=
      (handler_verify_mac_runs 0x2000000000000001#64
        (readU64 (afterClint (j + 5) mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR)
        (readU64 (afterClint (j + 5) mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR)
        _ _ _ _ _ _ (fun k => smps (j + 5 + k)) hmB5).1 hCandGe
    have hUB39 : PreemptUserState .B (afterClint (j + 39) mem r0 smps) := by
      rw [show j + 39 = (j + 5) + 34 by omega, afterClint_add]
      cases hOutV with
      | ret _ _ _ hX0 hp _ hr hm' hs' _ hms hmtv hpmp hh ht hmie hsoft hmsip _ hoff =>
        exact { kernelOk_of_mem_eq hTrB5.toPreemptKernelOk (hm' 34 (Nat.le_refl _)) (hs' 34 (Nat.le_refl _))
          hpmp hmtv ((hr 0#5).trans hX0) hh ht (hmie.trans hTrB5.mie) hsoft hmsip (hoff.trans hTrB5.offset) with
          priv := hp, mstatus := hms }
    have hPc39 : (afterClint (j + 39) mem r0 smps).irq.base.pc = DOMB_VA_CODE + 20#64 := by
      rw [show j + 39 = (j + 5) + 34 by omega, afterClint_add, hPcV, hMepcB5]; decide
    have hA0_39 : (afterClint (j + 39) mem r0 smps).irq.base.regs 10#5 = -1#64 := by
      rw [show j + 39 = (j + 5) + 34 by omega, afterClint_add, hRegsV 10#5, scrubRetRegs_eval]; rfl
    have hUart39 : (afterClint (j + 39) mem r0 smps).irq.base.uartTx = textIpc := by
      rw [show j + 39 = (j + 5) + 34 by omega, afterClint_add, hUartV]
    -- j+39: ebreak -> CAUSE_BREAKPOINT -> halts in 12 steps keeping a0 = -1#64!
    obtain ⟨mcB5, mwB5, hfb5⟩ := umode_exec_step hUB39 (smps (j + 39)) (.inl rfl) (k := 5) (by decide) hPc39 (hFlipsW (j + 39) 5 (by decide))
    have hfd5 : decodeStage3 (Isolation.flips[5]'(by decide)) = .base .ebreak := by decide
    rw [hfd5] at hfb5; dsimp only [s3ExecBody] at hfb5; rw [trap3_mtvec_upd hUB39.mtvec] at hfb5
    have heB40 : afterClint (j + 40) mem r0 smps = stepClint (smps (j + 39)) (afterClint (j + 39) mem r0 smps) := afterClint_add (j + 39) 1 mem r0 smps
    have hTr40 : PreemptTrapState .B (afterClint (j + 40) mem r0 smps) := by
      rw [heB40]; exact (preempt_stepUser hUB39 _).1.resolve_left fun hu => by
        have := hu.priv; rw [hfb5] at this; dsimp only at this; exact absurd this (by decide)
    have hBrk40 : (afterClint (j + 40) mem r0 smps).irq.base.mcause = CAUSE_BREAKPOINT := by rw [heB40, hfb5]
    have hA0_40 : (afterClint (j + 40) mem r0 smps).irq.base.regs 10#5 = -1#64 := by rw [heB40, hfb5]; dsimp only; exact hA0_39
    have hUart40 : (afterClint (j + 40) mem r0 smps).irq.base.uartTx = textIpc := by rw [heB40, hfb5]; dsimp only; exact hUart39
    have hm40 := trap_matches hTr40
    unfold handlerEntrySym at hm40
    rw [hBrk40, hA0_40, hTr40.mie, hUart40] at hm40
    -- Run 12 steps via mRun_sound to also preserve a0 = -1#64!
    obtain ⟨hOutH, hUartH, _, hExH⟩ := handler_domB_other_runs _ _ _ _ _ _ _ _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (fun k => smps (j + 40 + k)) hm40
    have hA0H : (runClint 12 (fun k => smps (j + 40 + k)) (afterClint (j + 40) mem r0 smps)).irq.base.regs 10#5 = -1#64 := by
      have hStep12 : ∀ (r17v k1v k2v mv tv mepcv mtvalv : BitVec 64),
          let r40 : Regs32 := { Regs32.empty with r10 := some (-1#64), r17 := some r17v }
          let s12 : MSym := lockedSym 258 { r40 with r5 := some (-2#64), r7 := some 1#64 } [] []
              (some k1v) (some k2v) (some mv) (some tv) mepcv CAUSE_BREAKPOINT mtvalv SATP_DOMB 0#64 true
          mRun 12 (lockedSym 127 r40 [] [] (some k1v) (some k2v) (some mv) (some tv)
              mepcv CAUSE_BREAKPOINT mtvalv SATP_DOMB 0#64) = some s12 := by
        intro r17v k1v k2v mv tv mepcv mtvalv
        let r40 : Regs32 := { Regs32.empty with r10 := some (-1#64), r17 := some r17v }
        let mk := fun (pc : Nat) (r : Regs32) (h : Bool) =>
          lockedSym pc r [] [] (some k1v) (some k2v) (some mv) (some tv) mepcv CAUSE_BREAKPOINT mtvalv SATP_DOMB 0#64 h
        have hStep : ∀ {n : Nat} {s s' s'' : MSym}, mStep s = some s' → mRun n s' = some s'' → mRun (n + 1) s = some s'' :=
          fun h1 h2 => by simp [mRun, h1, h2]
        exact hStep (s' := mk 128 { r40 with r5 := some 3#64 } false) rfl <|
          hStep (s' := mk 129 { r40 with r5 := some 3#64 } false) rfl <|
          hStep (s' := mk 130 { r40 with r5 := some (-5#64) } false) rfl <|
          hStep (s' := mk 231 { r40 with r5 := some (-5#64) } false) rfl <|
          hStep (s' := mk 232 { r40 with r5 := some (-5#64), r7 := some SATP_DOMB } false) rfl <|
          hStep (s' := mk 233 { r40 with r5 := some (-5#64), r7 := some 1#64 } false) rfl <|
          hStep (s' := mk 234 { r40 with r5 := some (-5#64), r7 := some 1#64 } false) rfl <|
          hStep (s' := mk 235 { r40 with r5 := some (-10#64), r7 := some 1#64 } false) rfl <|
          hStep (s' := mk 248 { r40 with r5 := some (-10#64), r7 := some 1#64 } false) rfl <|
          hStep (s' := mk 249 { r40 with r5 := some (-2#64), r7 := some 1#64 } false) rfl <|
          hStep (s' := mk 257 { r40 with r5 := some (-2#64), r7 := some 1#64 } false) rfl <|
          hStep (s' := mk 258 { r40 with r5 := some (-2#64), r7 := some 1#64 } true) rfl rfl
      have hr := hStep12 ((afterClint (j + 40) mem r0 smps).irq.base.regs 17#5)
          (readU64 (afterClint (j + 40) mem r0 smps).irq.base.mem STAGE3_VAULT_K1_ADDR)
          (readU64 (afterClint (j + 40) mem r0 smps).irq.base.mem STAGE3_VAULT_K2_ADDR)
          (readU64 (afterClint (j + 40) mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR)
          (readU64 (afterClint (j + 40) mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR)
          (afterClint (j + 40) mem r0 smps).irq.base.mepc
          (afterClint (j + 40) mem r0 smps).irq.base.mtval
      exact (mRun_sound 12 _ _ _ _ _ _ (fun k => smps (j + 40 + k)) hm40 hr).1.regs 10#5
    cases hOutH with
    | haltB _ _ hHaltF _ hSatpF _ hMieF =>
      refine ⟨j, j + 52, hjLe, by omega, ⟨⟨hUB.priv, hUB.satp⟩, fun i hi => ?_⟩,
        by rw [show j + 52 = (j + 40) + 12 by omega, afterClint_add]; exact hHaltF,
        by rw [show j + 52 = (j + 40) + 12 by omega, afterClint_add]; exact hMieF,
        by rw [show j + 52 = (j + 40) + 12 by omega, afterClint_add]; exact hSatpF 12 (Nat.le_refl _),
        by rw [show j + 52 = (j + 40) + 12 by omega, afterClint_add]; exact hA0H,
        by rw [show j + 52 = (j + 40) + 12 by omega, afterClint_add]; exact hUartH⟩
      have hPbs : PREEMPT_BOOT_STEPS = 9340 := rfl
      by_cases h1 : i < PREEMPT_BOOT_STEPS
      · intro hB; have hp := (hB0.2.2.2.2.2.2.2.2.2.1 i h1).1; rw [hB.1] at hp; exact absurd hp (by decide)
      · by_cases h2 : i = 9340
        · subst h2; intro hB; have hs := hB.2; rw [← hm0, hB0.1.satp] at hs; exact absurd hs (by decide)
        · by_cases h3 : i = 9341
          · subst h3; intro hB; have hs := hB.2; rw [← hm1, hU1.satp] at hs; exact absurd hs (by decide)
          · by_cases h4 : i = 9342
            · subst h4; intro hB; have hs := hB.2; rw [← hm2, hU2.satp] at hs; exact absurd hs (by decide)
            · intro hB
              have hm := (hModeS (i - 9343) (by unfold j at hi; omega)).1
              rw [hm3Eq, ← afterClint_add, show 9343 + (i - 9343) = i by omega, hB.1] at hm; exact absurd hm (by decide)

/-- **Closure 5 (Full Stage-3 Demo from Arbitrary Reset RAM & GPRs):**
    with `domAPayload` and `domBPayload` overlaid onto completely arbitrary reset RAM `bg`, arbitrary
    initial GPRs `r0`, and any `ValidSchedule smps`, `bootStage3PreemptStrictRom` boots cleanly,
    Domain A writes `0x5EED_CAFE` (`byte 0 = 0xFE`) and sends `STAGE3_IPC_MSG`, and Domain B halts
    within `≤ 9650` steps emitting the full Stage-3 UART banner `"IPC_MAC_REJ_MMU_OK\n"`, with
    `mem 0x80003000 = 0xFE` and `readU64 mem 0x80005000 = 1`. -/
theorem preempt_demo_prints_stage3 (bg : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    {smps : Nat → Sample} (hS : ValidSchedule smps) :
    let mem := overlayPrograms domAPayload domBPayload bg
    ∃ N, N ≤ 9650 ∧
      (afterClint N mem r0 smps).irq.base.halted = true ∧
      (afterClint N mem r0 smps).irq.mie = 0#64 ∧
      (afterClint N mem r0 smps).irq.base.satp = SATP_DOMB ∧
      (afterClint N mem r0 smps).irq.base.uartTx = expectedUartStage3 ∧
      (afterClint N mem r0 smps).irq.base.mem 0x80003000#64 = 0xFE#8 ∧
      readU64 (afterClint N mem r0 smps).irq.base.mem 0x80005000#64 = 1#64 := by
  let mem := overlayPrograms domAPayload domBPayload bg
  have hRom : RomLoaded mem := overlayPrograms_romLoaded _ _ _
  have hB0 := preempt_boot_userA mem hRom r0 smps; dsimp only at hB0; rw [show PREEMPT_BOOT_STEPS = 9340 from rfl] at hB0
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = afterClint 9340 mem r0 smps := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = afterClint 9341 mem r0 smps := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = afterClint 9342 mem r0 smps := ⟨_, rfl⟩
  obtain ⟨m3, hm3⟩ : ∃ m3, m3 = afterClint 9343 mem r0 smps := ⟨_, rfl⟩
  obtain ⟨m4, hm4⟩ : ∃ m4, m4 = afterClint 9344 mem r0 smps := ⟨_, rfl⟩
  obtain ⟨m5, hm5⟩ : ∃ m5, m5 = afterClint 9345 mem r0 smps := ⟨_, rfl⟩
  obtain ⟨m6, hm6⟩ : ∃ m6, m6 = afterClint 9346 mem r0 smps := ⟨_, rfl⟩
  obtain ⟨m7, hm7Eq⟩ : ∃ m7, m7 = afterClint 9347 mem r0 smps := ⟨_, rfl⟩
  rw [← hm0] at hB0
  have hDomAW : ∀ stepIdx i (hi : i < domAPayload.length),
      readU32 (afterClint stepIdx mem r0 smps).irq.base.mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i)) = domAPayload[i]'hi := fun stepIdx i hi =>
    (domCode_word_preserved (d := .A) hRom r0 smps stepIdx (by have : domAPayload.length = 8 := rfl; omega)).trans
      (overlayPrograms_domA_word hi (by decide))
  -- 9340: lui a0, 0x5EEDD
  have hF0 : BitVec.ult (smps 9340).tick m0.mtimecmp = true := by
    rw [hB0.2.2.2.2.2.2.2.2.1]; exact validSchedule_fresh hS (by decide) (by decide)
  obtain ⟨_, _, hs0⟩ := umode_exec_step hB0.1 (smps 9340) (.inr hF0) (k := 0) (by decide) (by rw [hB0.2.1]; decide) (w := domAPayload[0]'(by decide)) (by rw [hm0]; exact hDomAW 9340 0 (by decide))
  have hd0 : decodeStage3 (domAPayload[0]'(by decide)) = .base (.lui 10#5 0x5EEDD#20) := by decide
  rw [hd0] at hs0; dsimp only [s3ExecBody] at hs0; rw [writeReg3_ne0 (by decide)] at hs0
  have he1 : m1 = stepClint (smps 9340) m0 := by rw [hm1, hm0]; exact afterClint_add 9340 1 mem r0 smps
  have hU1 : PreemptUserState .A m1 := by
    rw [he1]; exact (preempt_stepUser hB0.1 _).1.resolve_right fun ht => by
      have := ht.priv; rw [hs0] at this; dsimp only at this; rw [hB0.1.priv] at this; exact absurd this (by decide)
  have hPc1 : m1.irq.base.pc = DOMA_VA_CODE + 4#64 := by rw [he1, hs0]; dsimp only; rw [hB0.2.1]
  have hA0_1 : m1.irq.base.regs 10#5 = 0x000000005EEDD000#64 := by rw [he1, hs0]; simp
  have hCmp1 : m1.mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM := by rw [he1, hs0]; dsimp only; exact hB0.2.2.2.2.2.2.2.2.1
  have hUart1 : m1.irq.base.uartTx = [] := by rw [he1, hs0]; dsimp only; exact hB0.2.2.2.2.1
  -- 9341: addi a0, a0, 0xAFE (-> 0x5EED_CAFE = STAGE3_IPC_MSG)
  have hF1 : BitVec.ult (smps 9341).tick m1.mtimecmp = true := by
    rw [hCmp1]; exact validSchedule_fresh hS (by decide) (by decide)
  obtain ⟨_, _, hs1⟩ := umode_exec_step hU1 (smps 9341) (.inr hF1) (k := 1) (by decide) hPc1 (w := domAPayload[1]'(by decide)) (by rw [hm1]; exact hDomAW 9341 1 (by decide))
  have hd1 : decodeStage3 (domAPayload[1]'(by decide)) = .base (.addi 10#5 10#5 0xAFE#12) := by decide
  rw [hd1] at hs1; dsimp only [s3ExecBody] at hs1; rw [writeReg3_ne0 (by decide)] at hs1
  have he2 : m2 = stepClint (smps 9341) m1 := by rw [hm2, hm1]; exact afterClint_add 9341 1 mem r0 smps
  have hU2 : PreemptUserState .A m2 := by
    rw [he2]; exact (preempt_stepUser hU1 _).1.resolve_right fun ht => by
      have := ht.priv; rw [hs1] at this; dsimp only at this; rw [hU1.priv] at this; exact absurd this (by decide)
  have hPc2 : m2.irq.base.pc = DOMA_VA_CODE + 8#64 := by rw [he2, hs1]; dsimp only; rw [hPc1]; decide
  have hA0_2 : m2.irq.base.regs 10#5 = STAGE3_IPC_MSG := by
    rw [he2, hs1]; dsimp only [readReg3]; rw [hA0_1]; decide
  have hCmp2 : m2.mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM := by rw [he2, hs1]; dsimp only; exact hCmp1
  have hUart2 : m2.irq.base.uartTx = [] := by rw [he2, hs1]; dsimp only; exact hUart1
  -- 9342: lui a1, 3
  have hF2 : BitVec.ult (smps 9342).tick m2.mtimecmp = true := by
    rw [hCmp2]; exact validSchedule_fresh hS (by decide) (by decide)
  obtain ⟨_, _, hs2⟩ := umode_exec_step hU2 (smps 9342) (.inr hF2) (k := 2) (by decide) hPc2 (w := domAPayload[2]'(by decide)) (by rw [hm2]; exact hDomAW 9342 2 (by decide))
  have hd2 : decodeStage3 (domAPayload[2]'(by decide)) = .base (.lui 11#5 3#20) := by decide
  rw [hd2] at hs2; dsimp only [s3ExecBody] at hs2; rw [writeReg3_ne0 (by decide)] at hs2
  have he3 : m3 = stepClint (smps 9342) m2 := by rw [hm3, hm2]; exact afterClint_add 9342 1 mem r0 smps
  have hU3 : PreemptUserState .A m3 := by
    rw [he3]; exact (preempt_stepUser hU2 _).1.resolve_right fun ht => by
      have := ht.priv; rw [hs2] at this; dsimp only at this; rw [hU2.priv] at this; exact absurd this (by decide)
  have hPc3 : m3.irq.base.pc = DOMA_VA_CODE + 12#64 := by rw [he3, hs2]; dsimp only; rw [hPc2]; decide
  have hA0_3 : m3.irq.base.regs 10#5 = STAGE3_IPC_MSG := by rw [he3, hs2]; dsimp only; simp only [show (10#5 == 11#5) = false by decide, Bool.false_eq_true, ↓reduceIte]; exact hA0_2
  have hA1_3 : m3.irq.base.regs 11#5 = 0x3000#64 := by rw [he3, hs2]; simp
  have hCmp3 : m3.mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM := by rw [he3, hs2]; dsimp only; exact hCmp2
  have hUart3 : m3.irq.base.uartTx = [] := by rw [he3, hs2]; dsimp only; exact hUart2
  -- 9343: sd a0, 0(a1) (-> PA 0x80003000 := STAGE3_IPC_MSG)
  have hF3 : BitVec.ult (smps 9343).tick m3.mtimecmp = true := by
    rw [hCmp3]; exact validSchedule_fresh hS (by decide) (by decide)
  obtain ⟨mc3, mw3, hs3⟩ := umode_exec_step hU3 (smps 9343) (.inr hF3) (k := 3) (by decide) hPc3 (w := domAPayload[3]'(by decide)) (by rw [hm3]; exact hDomAW 9343 3 (by decide))
  have hd3 : decodeStage3 (domAPayload[3]'(by decide)) = .base (.sd 11#5 10#5 0#12) := by decide
  rw [hd3] at hs3; dsimp only [s3ExecBody, doStore3] at hs3
  obtain ⟨mw3', hbd3⟩ := Isolation.bumpDataWalk_eq { m3.irq.base with mcycle := mc3, mmuWalks := mw3 }
  rw [hbd3] at hs3
  have hdv3 : ({ m3.irq.base with mcycle := mc3, mmuWalks := mw3' } : Stage3State).dataView =
      { m3.irq.base with mcycle := mc3, mmuWalks := mw3' } := by
    unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hU3.mstatus]; decide)]
  have hVa3 : readReg3 { m3.irq.base with mcycle := mc3, mmuWalks := mw3 } 11#5 + (0#12).signExtend 64 = 0x3000#64 := by
    unfold readReg3; rw [hA1_3]; decide
  have hVal3 : readReg3 { m3.irq.base with mcycle := mc3, mmuWalks := mw3 } 10#5 = STAGE3_IPC_MSG := by
    unfold readReg3; rw [hA0_3]; rfl
  rw [hVa3, hVal3, hdv3, trans_stage3_mcycle, trans_domA_data_w hU3.satp hU3.pmp hU3.priv hU3.mstatus hU3.pt] at hs3
  simp only [show inDramRange 0x80003000#64 8 = true by decide, ↓reduceIte] at hs3
  have he4 : m4 = stepClint (smps 9343) m3 := by rw [hm4, hm3]; exact afterClint_add 9343 1 mem r0 smps
  have hU4 : PreemptUserState .A m4 := by
    rw [he4]; exact (preempt_stepUser hU3 _).1.resolve_right fun ht => by
      have := ht.priv; rw [hs3] at this; dsimp only at this; rw [hU3.priv] at this; exact absurd this (by decide)
  have hPc4 : m4.irq.base.pc = DOMA_VA_CODE + 16#64 := by rw [he4, hs3]; dsimp only; rw [hPc3]; decide
  have hA1_4 : m4.irq.base.regs 11#5 = 0x3000#64 := by rw [he4, hs3]; dsimp only; exact hA1_3
  have hData4 : readU64 m4.irq.base.mem 0x80003000#64 = STAGE3_IPC_MSG := by
    rw [he4, hs3]; dsimp only; exact Isolation.readU64_on _ _ _
  have hByte4 : m4.irq.base.mem 0x80003000#64 = 0xFE#8 := by
    -- Compute byte 0 directly from writeU64!
    rw [he4, hs3]; dsimp only [writeU64, writeByte]
    simp only [show (0x80003000#64 == 0x80003000#64 + 7#64) = false by decide,
      show (0x80003000#64 == 0x80003000#64 + 6#64) = false by decide,
      show (0x80003000#64 == 0x80003000#64 + 5#64) = false by decide,
      show (0x80003000#64 == 0x80003000#64 + 4#64) = false by decide,
      show (0x80003000#64 == 0x80003000#64 + 3#64) = false by decide,
      show (0x80003000#64 == 0x80003000#64 + 2#64) = false by decide,
      show (0x80003000#64 == 0x80003000#64 + 1#64) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; decide
  have hCmp4 : m4.mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM := by rw [he4, hs3]; dsimp only; exact hCmp3
  have hUart4 : m4.irq.base.uartTx = [] := by rw [he4, hs3]; dsimp only; exact hUart3
  -- 9344: ld a0, 0(a1)
  have hF4 : BitVec.ult (smps 9344).tick m4.mtimecmp = true := by
    rw [hCmp4]; exact validSchedule_fresh hS (by decide) (by decide)
  obtain ⟨mc4, mw4, hs4⟩ := umode_exec_step hU4 (smps 9344) (.inr hF4) (k := 4) (by decide) hPc4 (w := domAPayload[4]'(by decide)) (by rw [hm4]; exact hDomAW 9344 4 (by decide))
  have hd4 : decodeStage3 (domAPayload[4]'(by decide)) = .base (.ld 10#5 11#5 0#12) := by decide
  rw [hd4] at hs4; dsimp only [s3ExecBody, doLoad3] at hs4
  obtain ⟨mw4', hbd4⟩ := Isolation.bumpDataWalk_eq { m4.irq.base with mcycle := mc4, mmuWalks := mw4 }
  rw [hbd4] at hs4
  have hdv4 : ({ m4.irq.base with mcycle := mc4, mmuWalks := mw4' } : Stage3State).dataView =
      { m4.irq.base with mcycle := mc4, mmuWalks := mw4' } := by
    unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hU4.mstatus]; decide)]
  have hVa4 : readReg3 { m4.irq.base with mcycle := mc4, mmuWalks := mw4 } 11#5 + (0#12).signExtend 64 = 0x3000#64 := by
    unfold readReg3; rw [hA1_4]; decide
  rw [hVa4, hdv4, trans_stage3_mcycle, trans_domA_data_r hU4.satp hU4.pmp hU4.priv hU4.mstatus hU4.pt] at hs4
  simp only [show inDramRange 0x80003000#64 8 = true by decide, ↓reduceIte, hData4] at hs4; rw [writeReg3_ne0 (by decide)] at hs4
  have he5 : m5 = stepClint (smps 9344) m4 := by rw [hm5, hm4]; exact afterClint_add 9344 1 mem r0 smps
  have hU5 : PreemptUserState .A m5 := by
    rw [he5]; exact (preempt_stepUser hU4 _).1.resolve_right fun ht => by
      have := ht.priv; rw [hs4] at this; dsimp only at this; rw [hU4.priv] at this; exact absurd this (by decide)
  have hPc5 : m5.irq.base.pc = DOMA_VA_CODE + 20#64 := by rw [he5, hs4]; dsimp only; rw [hPc4]; decide
  have hA0_5 : m5.irq.base.regs 10#5 = STAGE3_IPC_MSG := by rw [he5, hs4]; simp
  have hByte5 : m5.irq.base.mem 0x80003000#64 = 0xFE#8 := by rw [he5, hs4]; dsimp only; exact hByte4
  have hCmp5 : m5.mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM := by rw [he5, hs4]; dsimp only; exact hCmp4
  have hUart5 : m5.irq.base.uartTx = [] := by rw [he5, hs4]; dsimp only; exact hUart4
  -- 9345: addi a7, x0, 3
  have hF5 : BitVec.ult (smps 9345).tick m5.mtimecmp = true := by
    rw [hCmp5]; exact validSchedule_fresh hS (by decide) (by decide)
  obtain ⟨_, _, hs5⟩ := umode_exec_step hU5 (smps 9345) (.inr hF5) (k := 5) (by decide) hPc5 (w := domAPayload[5]'(by decide)) (by rw [hm5]; exact hDomAW 9345 5 (by decide))
  have hd5 : decodeStage3 (domAPayload[5]'(by decide)) = .base (.addi 17#5 0#5 3#12) := by decide
  rw [hd5] at hs5; dsimp only [s3ExecBody] at hs5; rw [writeReg3_ne0 (by decide)] at hs5
  have he6 : m6 = stepClint (smps 9345) m5 := by rw [hm6, hm5]; exact afterClint_add 9345 1 mem r0 smps
  have hU6 : PreemptUserState .A m6 := by
    rw [he6]; exact (preempt_stepUser hU5 _).1.resolve_right fun ht => by
      have := ht.priv; rw [hs5] at this; dsimp only at this; rw [hU5.priv] at this; exact absurd this (by decide)
  have hPc6 : m6.irq.base.pc = DOMA_VA_CODE + 24#64 := by rw [he6, hs5]; dsimp only; rw [hPc5]; decide
  have hA0_6 : m6.irq.base.regs 10#5 = STAGE3_IPC_MSG := by rw [he6, hs5]; dsimp only; simp only [show (10#5 == 17#5) = false by decide, Bool.false_eq_true, ↓reduceIte]; exact hA0_5
  have hA7_6 : m6.irq.base.regs 17#5 = 3#64 := by rw [he6, hs5]; dsimp only [readReg3]; simp
  have hByte6 : m6.irq.base.mem 0x80003000#64 = 0xFE#8 := by rw [he6, hs5]; dsimp only; exact hByte5
  have hCmp6 : m6.mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM := by rw [he6, hs5]; dsimp only; exact hCmp5
  have hUart6 : m6.irq.base.uartTx = [] := by rw [he6, hs5]; dsimp only; exact hUart5
  -- 9346: ecall
  have hF6 : BitVec.ult (smps 9346).tick m6.mtimecmp = true := by
    rw [hCmp6]; exact validSchedule_fresh hS (by decide) (by decide)
  obtain ⟨mc6, mw6, hs6⟩ := umode_exec_step hU6 (smps 9346) (.inr hF6) (k := 6) (by decide) hPc6 (w := domAPayload[6]'(by decide)) (by rw [hm6]; exact hDomAW 9346 6 (by decide))
  have hd6 : decodeStage3 (domAPayload[6]'(by decide)) = .base .ecall := by decide
  rw [hd6] at hs6; dsimp only [s3ExecBody] at hs6
  rw [trap3_mtvec_upd hU6.mtvec, hU6.priv] at hs6
  simp only [beq_self_eq_true, ↓reduceIte] at hs6
  have he7 : m7 = stepClint (smps 9346) m6 := by rw [hm7Eq, hm6]; exact afterClint_add 9346 1 mem r0 smps
  have hTr7 : PreemptTrapState .A m7 := by
    rw [he7]; exact (preempt_stepUser hU6 _).1.resolve_left fun hu => by
      have := hu.priv; rw [hs6] at this; dsimp only at this; exact absurd this (by decide)
  have hEc7 : m7.irq.base.mcause = CAUSE_ECALL_U := by rw [he7, hs6]
  have hA0_7 : m7.irq.base.regs 10#5 = STAGE3_IPC_MSG := by rw [he7, hs6]; dsimp only; exact hA0_6
  have hA7_7 : m7.irq.base.regs 17#5 = 3#64 := by rw [he7, hs6]; dsimp only; exact hA7_6
  have hByte7 : m7.irq.base.mem 0x80003000#64 = 0xFE#8 := by rw [he7, hs6]; dsimp only; exact hByte6
  have hUart7 : m7.irq.base.uartTx = [] := by rw [he7, hs6]; dsimp only; exact hUart6
  -- handler_send_mac_runs switches to Domain B in nS ∈ {92, 93} steps
  have hm7 := trap_matches hTr7
  unfold handlerEntrySym at hm7
  rw [hEc7, hA7_7, hA0_7, hTr7.k1, hTr7.k2, hUart7] at hm7
  obtain ⟨nS, hnS, hOutS, hMemS, hUartS, _, _⟩ :=
    (handler_send_mac_runs STAGE3_IPC_MSG _ _ _ _ _ _ _ _ (fun k => smps (9347 + k)) hm7).2 (by decide)
  let j := 9347 + nS
  cases hOutS with
  | switchB _ _ _ hPrivB hPcB hRegsB hMsB hMtvecB _ _ _ hSatpB hPmpB hHaltB hTrapB hMieB hSoftB hMsipB _ hOffB =>
    have hMemB : (afterClint j mem r0 smps).irq.base.mem =
        writeU64 (writeU64 m7.irq.base.mem STAGE3_IPC_MSG_ADDR STAGE3_IPC_MSG)
          STAGE3_IPC_TAG_ADDR (tagOf STAGE3_IPC_MSG) := by
      rw [show j = 9347 + nS from rfl, afterClint_add, ← hm7Eq, hMemS]
    have hUartB : (afterClint j mem r0 smps).irq.base.uartTx = textIpc := by
      rw [show j = 9347 + nS from rfl, afterClint_add, ← hm7Eq, hUartS]; rfl
    have hMsgB : readU64 (afterClint j mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = STAGE3_IPC_MSG := by
      rw [hMemB, Isolation.readU64_off (by decide) (by decide) (by decide), Isolation.readU64_on]
    have hTagB : readU64 (afterClint j mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf STAGE3_IPC_MSG := by
      rw [hMemB, Isolation.readU64_on]
    have hByteB : (afterClint j mem r0 smps).irq.base.mem 0x80003000#64 = 0xFE#8 := by
      rw [hMemB, writeU64_disj (.inr (by decide)) (by decide), writeU64_disj (.inr (by decide)) (by decide)]
      exact hByte7
    have hUB : PreemptUserState .B (afterClint j mem r0 smps) :=
      { satp := by rw [show j = 9347 + nS from rfl, afterClint_add, ← hm7Eq]; exact hSatpB
        pmp := by rw [show j = 9347 + nS from rfl, afterClint_add, ← hm7Eq]; exact hPmpB
        mtvec := by rw [show j = 9347 + nS from rfl, afterClint_add, ← hm7Eq]; exact hMtvecB
        x0 := by rw [show j = 9347 + nS from rfl, afterClint_add, ← hm7Eq, hRegsB]
        running := ⟨by rw [show j = 9347 + nS from rfl, afterClint_add, ← hm7Eq]; exact hHaltB,
                    by rw [show j = 9347 + nS from rfl, afterClint_add, ← hm7Eq]; exact hTrapB⟩
        rom := fun i hi => (readU32_congr fun b hb => by
          rw [hMemB, writeU64_disj (.inl (by unfold pcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
              writeU64_disj (.inl (by unfold pcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]).trans (hTr7.rom i hi)
        pt := fun a ha => by
          have hp := (inPtPages_iff a).mp ha
          rw [hMemB, writeU64_disj (.inr (by unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
              writeU64_disj (.inr (by unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
          exact hTr7.pt a ha
        canary := by rw [hMemB, writeU64_disj (.inl (by decide)) (by decide), writeU64_disj (.inl (by decide)) (by decide)]; exact hTr7.canary
        k1 := by rw [hMemB, Isolation.readU64_off (by decide) (by decide) (by decide), Isolation.readU64_off (by decide) (by decide) (by decide)]; exact hTr7.k1
        k2 := by rw [hMemB, Isolation.readU64_off (by decide) (by decide) (by decide), Isolation.readU64_off (by decide) (by decide) (by decide)]; exact hTr7.k2
        mb := .inr ⟨STAGE3_IPC_MSG, by decide, hMsgB, hTagB⟩
        mie := by rw [show j = 9347 + nS from rfl, afterClint_add, ← hm7Eq]; exact hMieB
        soft := by rw [show j = 9347 + nS from rfl, afterClint_add, ← hm7Eq]; exact hSoftB
        msip := by rw [show j = 9347 + nS from rfl, afterClint_add, ← hm7Eq]; exact hMsipB
        offset := by rw [show j = 9347 + nS from rfl, afterClint_add, ← hm7Eq]; exact hOffB.trans hTr7.offset
        priv := by rw [show j = 9347 + nS from rfl, afterClint_add, ← hm7Eq]; exact hPrivB
        mstatus := by rw [show j = 9347 + nS from rfl, afterClint_add, ← hm7Eq]; exact hMsB }
    have hCodeB : ∀ i (hi : i < domBPayload.length),
        readU32 (afterClint j mem r0 smps).irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = domBPayload[i]'hi := fun i hi =>
      (domCode_word_preserved (d := .B) hRom r0 smps j (by have : domBPayload.length = 12 := rfl; omega)).trans
        (overlayPrograms_domB_word hi (by decide) (by decide))
    obtain ⟨nB, hnBLe, hHaltF, hMieF, hSatpF, hUartF, hDataB⟩ :=
      preempt_domB_runs_to_ok (fun k => smps (j + k)) hUB
        (by rw [show j = 9347 + nS from rfl, afterClint_add, ← hm7Eq]; exact hPcB) hCodeB (.inr ⟨hMsgB, hTagB⟩)
    have hSentT : decide (readU64 (afterClint j mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR ≠ SENTINEL_TAG) = true := by
      rw [hTagB]; simp [tagOf_ne_sentinel]
    rw [hSentT] at hUartF hDataB; simp only [↓reduceIte, hUartB] at hUartF hDataB
    have hBanner : textIpc ++ textMac ++ textRej ++ textMmu ++ textOk = expectedUartStage3 := by decide
    rw [hBanner] at hUartF
    have hKeepA : (afterClint (j + nB) mem r0 smps).irq.base.mem 0x80003000#64 = 0xFE#8 := by
      have hInt := (preempt_integrity mem hRom r0 smps (j + nB)).2.2.1 j (by omega) ⟨hUB.priv, hUB.satp⟩ 0x80003000#64 (by decide)
      exact hInt.trans hByteB
    refine ⟨j + nB, by unfold j; rcases hnS with rfl | rfl <;> omega,
      by rw [afterClint_add]; exact hHaltF, by rw [afterClint_add]; exact hMieF,
      by rw [afterClint_add]; exact hSatpF, by rw [afterClint_add]; exact hUartF,
      hKeepA, by rw [afterClint_add]; exact hDataB⟩

end PhysProofOS.PreemptStrict
