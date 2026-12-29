import PhysProofOS.RoundRobinRom
import PhysProofOS.PreemptStrictIsolation
import PhysProofOS.IsolationMmu
import PhysProofOS.IsolationLimits
import PhysProofOS.StrictMac
import PhysProofISA.Stage3Spec

/-!
# PhysProofOS.RoundRobinIsolation — multi-switch preemptive round-robin isolation, context preservation, and bidirectional liveness

End-to-end ISA-level security, context-switch soundness, and bidirectional anti-starvation theorems
for `bootStage3RoundRobinRom` running on `PhysProofISA.Stage3Clint.stepClint`, starting from
arbitrary reset DRAM (`RRRomLoaded mem`, no zero-RAM assumption on unused DRAM, page tables, Vault,
or context slots) and arbitrary reset GPRs `r0`:

* **Multi-Switch Invariant (`roundRobin_inv`):** for all untrusted `mem` (`RRRomLoaded mem`), all
  initial GPRs `r0`, all sample streams `smps`, and every step `k : Nat` (across arbitrarily many
  `A → B → A → B ...` switches), the machine is either booting in M-mode (`k < 9546`), executing
  Domain `A` or `B` in U-mode (`RRUserState d`), inside a bounded (`≤ 132`-step) M-mode trap handler
  (`RROutcome`), or cleanly halted (`RRHalted`, `mie = 0`) after both domains exited or faulted.
* **Memory, Page-Table, Context-Slot & Vault Integrity (`roundRobin_integrity`):** ROM, both code
  pages, and all unused DRAM (`inUnusedDramRR`) equal their reset contents forever; from
  `RR_BOOT_STEPS = 9546` onwards, all 6 Sv39 page-table pages equal `cleanPtMem`, Vault canary/keys
  and strict `< 2^61 - 1` `MailboxOk` hold at every step; while Domain `d` is active across an
  interval (never entering `d.other`), `d.other.own` and `CTX_{d.other}` stay untouched; and while
  Domain `B` is active, the IPC mailbox stays untouched.
* **Bit-for-Bit Context Save/Restore Soundness (`roundRobin_context_preserved`):** whenever Domain `d`
  is preempted by a CLINT timer tick (`CAUSE_MTI`) at step `k` and next resumes in U-mode in `d` at
  step `k' > k` (after `d.other` runs an arbitrary untrusted program), all 31 GPRs `x1..x31`,
  `pc = legalEpc pc_k`, `mscratch = 0`, and all bytes of `d.own` are restored bit-for-bit identically.
* **Multi-Switch Confidentiality (`roundRobin_A_learns_nothing`, `roundRobin_B_learns_only_the_message`):**
  across arbitrarily many `A ↔ B` context switches (with arbitrary, possibly unequal slice lengths for
  the other domain and arbitrary reset RAM/GPRs outside the observed domain), under explicit
  lockstep timer-expiry alignment (`hTicks`) within the observed domain's own slices (and matching
  mailbox `(msg, tag)` for Domain B on first entry `hMb0` and on each resume `hMbResume`), Domain A
  learns nothing of Domain B's private memory or registers, and Domain B learns only the message
  and when it arrives (Domain B can query the mailbox repeatedly across switches, so mailbox arrival
  timing is part of its observable input).
* **Strict Message Authenticity (`roundRobin_strict_authenticity`, `roundRobin_strict_authenticity_at`):**
  `SYS_IPC_VERIFY_MAC` confirms (`a0 = 1`, `"MAC_"`) if and only if Domain A sent `msg < 2^61 - 1`
  and Domain B passes mask `a0 = 0`, rejecting `cand ≥ 2^61 - 1` with `a0 = -1`.
* **Bidirectional Starvation Defense & Concrete Multi-Switch Witness (`roundRobin_a_loops_b_still_runs`,
  `roundRobin_b_loops_a_still_runs`, `roundRobin_multi_switch_witness`):** under every `ValidSchedule`,
  neither domain can starve the other by looping (bounded switch `A → B` when A loops and bounded
  switch `B → A` when B loops), and a concrete positive trace executes at least 3 back-and-forth
  switches (`A → B → A → B`) preserving Domain A's live sentinel registers across Domain B clobbering
  all 31 GPRs `x1..x31`, completing strict-MAC IPC and halting with `"IPC_MAC_OK\n"`.

What this does not say:
* **Fixed public MAC keys:** the two Wegman–Carter message keys (`STAGE3_WC_K1`, `STAGE3_WC_K2`) are
  fixed constants in the public ROM image, so "confirms iff A sent" says nothing against someone who
  knows them.
* **Serial (UART) output:** the secrecy theorems (`roundRobin_A_learns_nothing`,
  `roundRobin_B_learns_only_the_message`) do not compare the serial (UART) output — neither user
  program can read it, but an observer of the serial line sees when messages are sent and checked.
* **Timer alignment & timing side channels:** confidentiality compares instruction boundaries rather
  than wall-clock cycles, assumes lockstep timer-expiry alignment (`hTicks`) on the observed domain's
  own steps, and for Domain B assumes equal mailbox arrival (`hMb0`, `hMbResume`) so Domain B learns
  only the message and when it arrives.
* **TLB:** `stepClint` is TLB-free.
-/

namespace PhysProofOS.RoundRobin

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.Stage3Irq
open PhysProofISA.Stage3Clint
open PhysProofISA.Stage3Spec
open PhysProofOS.Stage3Sv39Ipc
open PhysProofOS.PreemptStrict (afterClint afterClint_add startClint ValidSchedule MailboxOk
  tagOf_lt_P61 tagOf_ne_sentinel preempt_translate_user preempt_translate_same halted_mie0_stays
  PreemptSame inPtPages inVaultFixed inMailbox cleanPtMem CAUSE_MTI bootVaultMem bootPtBMem bootPtAMem
  textOk textIpc textMac textRej P61_BV SENTINEL_TAG)
open PhysProofOS.Isolation (Dom userCauses)

private abbrev x0 : BitVec 5 := 0#5
private abbrev t0 : BitVec 5 := 5#5
private abbrev t1 : BitVec 5 := 6#5
private abbrev a0 : BitVec 5 := 10#5
private abbrev a7 : BitVec 5 := 17#5

/-! ### Core predicates & invariants -/

/-- Domain `d` is currently executing in U-mode with its own Sv39 address space. -/
def RRRunning (d : Dom) (m : ClintState) : Prop :=
  m.irq.base.privMode = PRIV_U ∧ m.irq.base.satp = d.satp

/-- Kernel fixed regions (ROM, Sv39 page tables, Vault canary/K1/K2). -/
def inRRKernelFixed (a : BitVec 64) : Bool :=
  inRRRomBytes a || inPtPages a || inVaultFixed a

/-- Scheduler control slots (`CUR_DOM`, `EXITED_A`, `EXITED_B`; excludes `SWITCH_COUNT`). -/
def inSchedCtrl (a : BitVec 64) : Bool :=
  0x80001080#64 <= a && a <= 0x80001097#64

/-- Region hidden from domain `d` (other domain's RAM, other domain's context slot, `SWITCH_COUNT`,
    and all unused DRAM). -/
def rrHiddenFor (d : Dom) (a : BitVec 64) : Bool :=
  !(d.own a || inRRKernelFixed a || inMailbox a || inSchedCtrl a || inCtx d a)

/-- Kernel invariant maintained from `RR_BOOT_STEPS = 9546` onwards whenever domain `d` is active. -/
structure RRKernelOk (d : Dom) (m : ClintState) : Prop where
  satp     : m.irq.base.satp = d.satp
  pmp      : stage3PmpActive m.irq.base
  mtvec    : m.irq.base.mtvec = RR_TRAP_HANDLER_PC
  mscratch : m.irq.base.aux.mscratch = 0#64
  x0       : m.irq.base.regs 0#5 = 0#64
  running  : m.irq.base.halted = false ∧ m.irq.base.trapped = false
  rom      : RRRomLoaded m.irq.base.mem
  pt       : ∀ a, inPtPages a = true → m.irq.base.mem a = cleanPtMem a
  canary   : m.irq.base.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8
  k1       : readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1
  k2       : readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2
  mb       : MailboxOk m.irq.base.mem
  curDom   : readU64 m.irq.base.mem RR_CUR_DOM_ADDR = domCode d
  exSelf   : readU64 m.irq.base.mem (exitedAddr d) = 0#64
  exOther  : readU64 m.irq.base.mem (exitedAddr d.other) = 0#64 ∨
             readU64 m.irq.base.mem (exitedAddr d.other) = 1#64
  mie      : m.irq.mie = 0x80#64
  soft     : m.irq.soft = 0#64
  msip     : m.msip = 0#1
  offset   : m.offset = 0#64

/-- Machine is about to execute a user instruction of domain `d`. -/
structure RRUserState (d : Dom) (m : ClintState) : Prop extends RRKernelOk d m where
  priv    : m.irq.base.privMode = PRIV_U
  mstatus : m.irq.base.mstatus = 0x0000000A00000080#64

/-- Machine has just entered `RR_TRAP_HANDLER_PC` from domain `d` (either timer IRQ or user exception). -/
structure RRTrapState (d : Dom) (m : ClintState) : Prop extends RRKernelOk d m where
  pc      : m.irq.base.pc = RR_TRAP_HANDLER_PC
  priv    : m.irq.base.privMode = PRIV_M
  mstatus : m.irq.base.mstatus = 0x0000000A00000000#64
  cause   : m.irq.base.mcause = CAUSE_MTI ∨ m.irq.base.mcause ∈ userCauses
  tval    : m.irq.base.mcause = CAUSE_ECALL_U → m.irq.base.mtval = 0#64

/-- Machine has cleanly halted in M-mode with `mie = 0` after both domains exited or faulted. -/
structure RRHalted (m : ClintState) : Prop where
  priv   : m.irq.base.privMode = PRIV_M
  halted : m.irq.base.halted = true
  mie    : m.irq.mie = 0#64
  rom    : RRRomLoaded m.irq.base.mem
  pt     : ∀ a, inPtPages a = true → m.irq.base.mem a = cleanPtMem a
  canary : m.irq.base.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8
  k1     : readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1
  k2     : readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2
  mb     : MailboxOk m.irq.base.mem
  exA    : readU64 m.irq.base.mem RR_EXITED_A_ADDR = 1#64
  exB    : readU64 m.irq.base.mem RR_EXITED_B_ADDR = 1#64

/-- Two `ClintState`s agree on all U-mode observable state outside `hid` (including `mscratch`,
    and agreeing on trap CSRs `mepc`/`mcause`/`mtval` whenever in M-mode). -/
structure RRSame (hid : BitVec 64 → Bool) (u v : List (BitVec 8)) (m1 m2 : ClintState) : Prop where
  pc       : m1.irq.base.pc = m2.irq.base.pc
  regs     : m1.irq.base.regs = m2.irq.base.regs
  mem      : ∀ a, inDram a = true → hid a = false → m1.irq.base.mem a = m2.irq.base.mem a
  uart     : ∃ z, m1.irq.base.uartTx = u ++ z ∧ m2.irq.base.uartTx = v ++ z
  satp     : m1.irq.base.satp = m2.irq.base.satp
  mstatus  : m1.irq.base.mstatus = m2.irq.base.mstatus
  mtvec    : m1.irq.base.mtvec = m2.irq.base.mtvec
  trapCsrs : m1.irq.base.privMode = PRIV_M →
    m1.irq.base.mepc = m2.irq.base.mepc ∧ m1.irq.base.mcause = m2.irq.base.mcause ∧ m1.irq.base.mtval = m2.irq.base.mtval
  priv     : m1.irq.base.privMode = m2.irq.base.privMode
  halted   : m1.irq.base.halted = m2.irq.base.halted
  trapped  : m1.irq.base.trapped = m2.irq.base.trapped
  pmpcfg0  : m1.irq.base.pmpcfg0 = m2.irq.base.pmpcfg0
  pmpaddr0 : m1.irq.base.pmpaddr0 = m2.irq.base.pmpaddr0
  pmpaddr1 : m1.irq.base.pmpaddr1 = m2.irq.base.pmpaddr1
  pmpaddr2 : m1.irq.base.pmpaddr2 = m2.irq.base.pmpaddr2
  pmpaddr3 : m1.irq.base.pmpaddr3 = m2.irq.base.pmpaddr3
  pmpaddr4 : m1.irq.base.pmpaddr4 = m2.irq.base.pmpaddr4
  pmpaddr5 : m1.irq.base.pmpaddr5 = m2.irq.base.pmpaddr5
  pmpaddr6 : m1.irq.base.pmpaddr6 = m2.irq.base.pmpaddr6
  pmpaddr7 : m1.irq.base.pmpaddr7 = m2.irq.base.pmpaddr7
  mie      : m1.irq.mie = m2.irq.mie
  soft     : m1.irq.soft = m2.irq.soft
  msip     : m1.msip = m2.msip
  offset   : m1.offset = m2.offset
  mscratch : m1.irq.base.aux.mscratch = m2.irq.base.aux.mscratch

/-! ### Address disjointness & memory helper lemmas -/

private theorem inPtPages_iff (a : BitVec 64) :
    inPtPages a = true ↔ 0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000DFFF := by
  unfold inPtPages; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]

private theorem inMailbox_iff (a : BitVec 64) :
    inMailbox a = true ↔ 0x80001040 ≤ a.toNat ∧ a.toNat ≤ 0x8000104F := by
  unfold inMailbox; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]

private theorem inVaultFixed_iff (a : BitVec 64) :
    inVaultFixed a = true ↔
      a.toNat = 0x80001000 ∨ (0x80001020 ≤ a.toNat ∧ a.toNat < 0x80001030) := by
  unfold inVaultFixed STAGE3_VAULT_CANARY_ADDR STAGE3_VAULT_K1_ADDR STAGE3_VAULT_K2_ADDR
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat, ← BitVec.toNat_inj]
  omega

private theorem inSchedCtrl_iff (a : BitVec 64) :
    inSchedCtrl a = true ↔ 0x80001080 ≤ a.toNat ∧ a.toNat ≤ 0x80001097 := by
  unfold inSchedCtrl; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]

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

private theorem own_inDram (d : Dom) {a : BitVec 64} (h : d.own a = true) : inDram a = true := by
  rw [own_nat] at h
  show (0x80000000#64 ≤ a && a < 0x80010000#64) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
  cases d <;> dsimp only at h <;> omega

private theorem data_disjoint_visible (d : Dom) {a : BitVec 64} (h : visibleToRRKernel a = true) :
    d.data a = false := by
  unfold visibleToRRKernel at h
  simp only [Bool.or_eq_true, inRRRomBytes_iff, inPtPages_iff, inVaultFixed_iff, inMailbox_iff,
    inSchedMeta_iff, inCtxAll_iff] at h
  rw [← Bool.not_eq_true, data_nat]
  cases d <;> dsimp only <;> omega

private theorem data_disjoint_other (d : Dom) {a : BitVec 64} (h : d.other.own a = true) :
    d.data a = false := by
  rw [← Bool.not_eq_true, data_nat]; rw [own_nat] at h
  cases d <;> dsimp only [Dom.other] at h ⊢ <;> omega

private theorem data_disjoint_code (d e : Dom) {a : BitVec 64} (h : e.code a = true) :
    d.data a = false := by
  rw [← Bool.not_eq_true, data_nat]; rw [code_nat] at h
  cases d <;> cases e <;> dsimp only at h ⊢ <;> omega

private theorem data_disjoint_unused (d : Dom) {a : BitVec 64} (h : inUnusedDramRR a = true) :
    d.data a = false := by
  unfold inUnusedDramRR at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Dom.own] at h
  cases d
  · exact h.2.1.1.2
  · exact h.2.1.2.2

private theorem data_disjoint_ctx (d e : Dom) {a : BitVec 64} (h : inCtx e a = true) :
    d.data a = false := by
  rw [← Bool.not_eq_true, data_nat]; rw [inCtx_iff] at h
  cases d <;> cases e <;> dsimp only at h ⊢ <;> omega

private theorem runWritable_disjoint_fixed (d : Dom) {a : BitVec 64}
    (h : Dom.A.own a = true ∨ Dom.B.own a = true ∨ inRRRomBytes a = true ∨ inPtPages a = true ∨
         inVaultFixed a = true ∨ inUnusedDramRR a = true ∨ inCtx d.other a = true) :
    inRRRunWritable d a = false := by
  unfold inRRRunWritable
  simp only [Bool.or_eq_false_iff]
  have hn : ¬ (0x80001040 ≤ a.toNat ∧ a.toNat ≤ 0x8000104F) ∧
            ¬ (0x80001080 ≤ a.toNat ∧ a.toNat ≤ 0x8000109F) ∧
            ¬ (match d with | .A => 0x80001100 ≤ a.toNat ∧ a.toNat < 0x80001200
                            | .B => 0x80001200 ≤ a.toNat ∧ a.toNat < 0x80001300) := by
    rcases h with h | h | h | h | h | h | h
    · rw [own_nat] at h; dsimp only at h; cases d <;> omega
    · rw [own_nat] at h; dsimp only at h; cases d <;> omega
    · rw [inRRRomBytes_iff] at h; cases d <;> omega
    · rw [inPtPages_iff] at h; cases d <;> omega
    · rw [inVaultFixed_iff] at h; cases d <;> omega
    · unfold inUnusedDramRR visibleToRRKernel at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
      refine ⟨fun x => (by have := (inMailbox_iff a).mpr x; rw [h.2.2.1.1.2] at this; cases this),
              fun x => (by have := (inSchedMeta_iff a).mpr x; rw [h.2.2.1.2] at this; cases this),
              fun x => (by
                have hc : inCtxAll a = true := by rw [inCtxAll_iff]; cases d <;> omega
                rw [h.2.2.2] at hc; cases hc)⟩
    · rw [inCtx_iff] at h; cases d <;> dsimp only [Dom.other] at h <;> omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← Bool.not_eq_true, inMailbox_iff]; exact hn.1
  · rw [← Bool.not_eq_true, inSchedMeta_iff]; exact hn.2.1
  · rw [← Bool.not_eq_true, inCtx_iff]; cases d <;> exact hn.2.2

private theorem bootWritable_disjoint_fixed {a : BitVec 64}
    (h : Dom.A.own a = true ∨ Dom.B.own a = true ∨ inRRRomBytes a = true ∨ inUnusedDramRR a = true) :
    inRRBootWritable a = false := by
  unfold inRRBootWritable
  simp only [Bool.or_eq_false_iff]
  rcases h with h | h | h | h
  · rw [own_nat] at h; dsimp only at h
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [← Bool.not_eq_true, inPtPages_iff]; omega
    · rw [← Bool.not_eq_true, inVaultFixed_iff]; omega
    · rw [← Bool.not_eq_true, inMailbox_iff]; omega
    · rw [← Bool.not_eq_true, inSchedMeta_iff]; omega
    · rw [← Bool.not_eq_true, inCtxAll_iff]; omega
  · rw [own_nat] at h; dsimp only at h
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [← Bool.not_eq_true, inPtPages_iff]; omega
    · rw [← Bool.not_eq_true, inVaultFixed_iff]; omega
    · rw [← Bool.not_eq_true, inMailbox_iff]; omega
    · rw [← Bool.not_eq_true, inSchedMeta_iff]; omega
    · rw [← Bool.not_eq_true, inCtxAll_iff]; omega
  · rw [inRRRomBytes_iff] at h
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [← Bool.not_eq_true, inPtPages_iff]; omega
    · rw [← Bool.not_eq_true, inVaultFixed_iff]; omega
    · rw [← Bool.not_eq_true, inMailbox_iff]; omega
    · rw [← Bool.not_eq_true, inSchedMeta_iff]; omega
    · rw [← Bool.not_eq_true, inCtxAll_iff]; omega
  · unfold inUnusedDramRR visibleToRRKernel at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
    exact ⟨⟨⟨⟨h.2.2.1.1.1.1.2, h.2.2.1.1.1.2⟩, h.2.2.1.1.2⟩, h.2.2.1.2⟩, h.2.2.2⟩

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

private theorem bv8_append_eq {w : Nat} {a1 a2 : BitVec w} {b1 b2 : BitVec 8}
    (h : a1 ++ b1 = a2 ++ b2) : a1 = a2 ∧ b1 = b2 := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun x => x.getLsbD (k + 8)) h
    simpa [BitVec.getLsbD_append, show ¬(k + 8 < 8) by omega, show k + 8 - 8 = k by omega] using h1
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun x => x.getLsbD k) h
    simpa [BitVec.getLsbD_append, hk] using h1

private theorem byte_of_readU32_eq {m1 m2 : BitVec 64 → BitVec 8} {a1 a2 : BitVec 64}
    (h : readU32 m1 a1 = readU32 m2 a2) (j : Nat) (hj : j < 4) :
    m1 (a1 + BitVec.ofNat 64 j) = m2 (a2 + BitVec.ofNat 64 j) := by
  unfold readU32 at h
  obtain ⟨h, h0⟩ := bv8_append_eq h
  obtain ⟨h, h1⟩ := bv8_append_eq h
  obtain ⟨h3, h2⟩ := bv8_append_eq h
  match j, hj with
  | 0, _ => simpa [BitVec.add_zero] using h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | _ + 4, h => omega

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

private theorem dom_other_other (d : Dom) : d.other.other = d := by cases d <;> rfl

private theorem halted_step_stays {m : ClintState} (hH : m.irq.base.halted = true)
    (hMie : m.irq.mie = 0#64) (i : Sample) : stepClint i m = m :=
  halted_mie0_stays hH hMie (fun _ => i) 1

private theorem rrRomLoaded_bytes_eq {m1 m2 : BitVec 64 → BitVec 8}
    (h1 : RRRomLoaded m1) (h2 : RRRomLoaded m2) {a : BitVec 64} (ha : inRRRomBytes a = true) :
    m1 a = m2 a := by
  have hb := (inRRRomBytes_iff a).mp ha
  obtain ⟨i, hiEq⟩ : ∃ i, i = (a.toNat - 0x80000000) / 4 := ⟨_, rfl⟩
  obtain ⟨j, hjEq⟩ : ∃ j, j = (a.toNat - 0x80000000) % 4 := ⟨_, rfl⟩
  have hi : i < 322 := by omega
  have hj : j < 4 := by omega
  have hEqA : a = rrPcOf i + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    unfold rrPcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hEqA]
  exact byte_of_readU32_eq (Eq.trans (h1 i hi) (h2 i hi).symm) j hj

/-! ### `rrBootInitMem` exact properties & `rr_boot_userA` -/

theorem rrBootInitMem_pt (mem : BitVec 64 → BitVec 8) {a : BitVec 64} (ha : inPtPages a = true) :
    rrBootInitMem mem a = cleanPtMem a := by
  have hPt := (inPtPages_iff a).mp ha
  have hOut : ∀ (m : BitVec 64 → BitVec 8) (x v : BitVec 64),
      x.toNat + 8 ≤ 0x80008000 → writeU64 m x v a = m a := fun m x v hx =>
    writeU64_disj (.inr (by omega)) (by omega) v
  unfold rrBootInitMem bootVaultMem bootPtBMem bootPtAMem cleanPtMem
  rw [hOut _ RR_CTX_B_BASE _ (by decide), hOut _ RR_CTX_A_BASE _ (by decide),
      hOut _ RR_SWITCH_COUNT_ADDR _ (by decide), hOut _ RR_EXITED_B_ADDR _ (by decide),
      hOut _ RR_EXITED_A_ADDR _ (by decide), hOut _ RR_CUR_DOM_ADDR _ (by decide),
      hOut _ STAGE3_IPC_TAG_ADDR _ (by decide), hOut _ STAGE3_IPC_MSG_ADDR _ (by decide),
      hOut _ STAGE3_VAULT_K2_ADDR _ (by decide), hOut _ STAGE3_VAULT_K1_ADDR _ (by decide),
      writeByte_other (fun e => by subst e; unfold STAGE3_VAULT_CANARY_ADDR at hPt; simp only [BitVec.toNat_ofNat] at hPt; omega)]
  have hBase : ∀ b, inPtPages b = true → rrZeroPtAndCtx mem b = (fun _ => 0#8) b := fun b hb => by
    unfold rrZeroPtAndCtx; rw [hb]; rfl
  have hWr : ∀ (m1 m2 : BitVec 64 → BitVec 8) (x v : BitVec 64),
      (∀ b, inPtPages b = true → m1 b = m2 b) →
      ∀ b, inPtPages b = true → writeU64 m1 x v b = writeU64 m2 x v b := fun m1 m2 x v hm b hb => by
    unfold writeU64 writeByte
    repeat' (split; · rfl)
    exact hm b hb
  exact hWr _ _ _ _ (hWr _ _ _ _ (hWr _ _ _ _ (hWr _ _ _ _ (hWr _ _ _ _ (hWr _ _ _ _
    (hWr _ _ _ _ (hWr _ _ _ _ (hWr _ _ _ _ hBase)))))))) a ha

theorem rrBootInitMem_outside (mem : BitVec 64 → BitVec 8) {a : BitVec 64}
    (h : inRRBootWritable a = false) : rrBootInitMem mem a = mem a := by
  unfold inRRBootWritable at h
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hp : ¬ (0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000DFFF) := by rw [← inPtPages_iff, h1]; decide
  have hv : ¬ (a.toNat = 0x80001000 ∨ (0x80001020 ≤ a.toNat ∧ a.toNat < 0x80001030)) := by
    rw [← inVaultFixed_iff, h2]; decide
  have hm : ¬ (0x80001040 ≤ a.toNat ∧ a.toNat ≤ 0x8000104F) := by rw [← inMailbox_iff, h3]; decide
  have hs : ¬ (0x80001080 ≤ a.toNat ∧ a.toNat ≤ 0x8000109F) := by rw [← inSchedMeta_iff, h4]; decide
  have hc : ¬ (0x80001100 ≤ a.toNat ∧ a.toNat ≤ 0x800012FF) := by rw [← inCtxAll_iff, h5]; decide
  have hD : ∀ (m : BitVec 64 → BitVec 8) (x v : BitVec 64),
      (a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat) → x.toNat + 8 < 2 ^ 64 → writeU64 m x v a = m a :=
    fun m x v h1 h2 => writeU64_disj h1 h2 v
  have hNo : ∀ x : BitVec 64,
      (x = RR_CTX_B_BASE ∨ x = RR_CTX_A_BASE ∨ x = RR_SWITCH_COUNT_ADDR ∨ x = RR_EXITED_B_ADDR ∨
       x = RR_EXITED_A_ADDR ∨ x = RR_CUR_DOM_ADDR ∨
       x = STAGE3_IPC_TAG_ADDR ∨ x = STAGE3_IPC_MSG_ADDR ∨ x = STAGE3_VAULT_K2_ADDR ∨ x = STAGE3_VAULT_K1_ADDR ∨
       x = DOMB_L0_ADDR + 8#64 ∨ x = DOMB_L0_ADDR + 40#64 ∨ x = DOMB_L0_ADDR + 32#64 ∨ x = DOMB_L1_ADDR ∨ x = DOMB_L2_ADDR ∨
       x = 0x8000A018#64 ∨ x = 0x8000A010#64 ∨ x = 0x80009000#64 ∨ x = 0x80008000#64) →
      (a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat) ∧ x.toNat + 8 < 2 ^ 64 := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [RR_CTX_B_BASE, RR_CTX_A_BASE, RR_SWITCH_COUNT_ADDR, RR_EXITED_B_ADDR, RR_EXITED_A_ADDR, RR_CUR_DOM_ADDR,
        STAGE3_IPC_TAG_ADDR, STAGE3_IPC_MSG_ADDR, STAGE3_VAULT_K2_ADDR, STAGE3_VAULT_K1_ADDR,
        DOMB_L0_ADDR, DOMB_L1_ADDR, DOMB_L2_ADDR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  unfold rrBootInitMem bootVaultMem bootPtBMem bootPtAMem; dsimp only
  rw [hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
      hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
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
  unfold rrZeroPtAndCtx; rw [h1, h5]; rfl

theorem rrBootInitMem_rom (mem : BitVec 64 → BitVec 8) (hRom : RRRomLoaded mem) :
    RRRomLoaded (rrBootInitMem mem) := fun i hi => by
  have hEq : ∀ j, j < 4 → rrBootInitMem mem (rrPcOf i + BitVec.ofNat 64 j) = mem (rrPcOf i + BitVec.ofNat 64 j) := fun j hj =>
    rrBootInitMem_outside mem (bootWritable_disjoint_fixed (.inr (.inr (.inl (by
      rw [inRRRomBytes_iff]; unfold rrPcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))))
  exact (readU32_congr hEq).trans (hRom i hi)

theorem rrBootInitMem_vault_sched_ctx (mem : BitVec 64 → BitVec 8) :
    rrBootInitMem mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
    readU64 (rrBootInitMem mem) STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1 ∧
    readU64 (rrBootInitMem mem) STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2 ∧
    readU64 (rrBootInitMem mem) STAGE3_IPC_MSG_ADDR = 0#64 ∧
    readU64 (rrBootInitMem mem) STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧
    readU64 (rrBootInitMem mem) RR_CUR_DOM_ADDR = 0#64 ∧
    readU64 (rrBootInitMem mem) RR_EXITED_A_ADDR = 0#64 ∧
    readU64 (rrBootInitMem mem) RR_EXITED_B_ADDR = 0#64 ∧
    readU64 (rrBootInitMem mem) RR_SWITCH_COUNT_ADDR = 0#64 ∧
    ctxPc (rrBootInitMem mem) .A = DOMA_VA_CODE ∧
    ctxPc (rrBootInitMem mem) .B = DOMB_VA_CODE ∧
    (∀ d r, ctxReg (rrBootInitMem mem) d r = 0#64) := by
  unfold rrBootInitMem bootVaultMem bootPtBMem bootPtAMem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat (rw [writeU64_disj (.inl (by decide)) (by decide)])
    unfold writeByte; simp
  · repeat (rw [Isolation.readU64_off (by decide) (by decide) (by decide)])
    exact Isolation.readU64_on _ _ _
  · repeat (rw [Isolation.readU64_off (by decide) (by decide) (by decide)])
    exact Isolation.readU64_on _ _ _
  · repeat (rw [Isolation.readU64_off (by decide) (by decide) (by decide)])
    exact Isolation.readU64_on _ _ _
  · repeat (rw [Isolation.readU64_off (by decide) (by decide) (by decide)])
    exact Isolation.readU64_on _ _ _
  · repeat (rw [Isolation.readU64_off (by decide) (by decide) (by decide)])
    exact Isolation.readU64_on _ _ _
  · repeat (rw [Isolation.readU64_off (by decide) (by decide) (by decide)])
    exact Isolation.readU64_on _ _ _
  · repeat (rw [Isolation.readU64_off (by decide) (by decide) (by decide)])
    exact Isolation.readU64_on _ _ _
  · repeat (rw [Isolation.readU64_off (by decide) (by decide) (by decide)])
    exact Isolation.readU64_on _ _ _
  · unfold ctxPc ctxBase
    rw [Isolation.readU64_off (by decide) (by decide) (by decide), Isolation.readU64_on]
  · unfold ctxPc ctxBase
    exact Isolation.readU64_on _ _ _
  · intro d r
    unfold ctxReg
    split
    · rfl
    · next hr =>
      have hr0 : r.toNat ≠ 0 := fun e => hr (by apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq; exact e)
      have hrLt := r.isLt
      have hByte : ∀ j, j < 8 →
          (writeU64 (writeU64 (writeU64 (writeU64 (writeU64 (writeU64
            (writeU64 (writeU64 (writeU64 (writeU64 (writeByte
              (writeU64 (writeU64 (writeU64 (writeU64 (writeU64
                (writeU64 (writeU64 (writeU64 (writeU64 (rrZeroPtAndCtx mem)
                  0x80008000#64 PTE_DOMA_L2) 0x80009000#64 PTE_DOMA_L1)
                  0x8000A010#64 PTE_DOMA_CODE) 0x8000A018#64 PTE_DOMA_DATA)
                DOMB_L2_ADDR PTE_DOMB_L2) DOMB_L1_ADDR PTE_DOMB_L1)
                (DOMB_L0_ADDR + 32#64) PTE_DOMB_CODE) (DOMB_L0_ADDR + 40#64) PTE_DOMB_DATA)
                (DOMB_L0_ADDR + 8#64) PTE_DOMB_ADV_VAULT)
              STAGE3_VAULT_CANARY_ADDR 0xA5#8)
            STAGE3_VAULT_K1_ADDR STAGE3_WC_K1) STAGE3_VAULT_K2_ADDR STAGE3_WC_K2)
            STAGE3_IPC_MSG_ADDR 0#64) STAGE3_IPC_TAG_ADDR SENTINEL_TAG)
            RR_CUR_DOM_ADDR 0#64) RR_EXITED_A_ADDR 0#64) RR_EXITED_B_ADDR 0#64)
            RR_SWITCH_COUNT_ADDR 0#64) RR_CTX_A_BASE DOMA_VA_CODE) RR_CTX_B_BASE DOMB_VA_CODE)
            (ctxBase d + (r.zeroExtend 64 <<< 3) + BitVec.ofNat 64 j) = 0#8 := by
        intro j hj
        have hANat : (ctxBase d + (r.zeroExtend 64 <<< 3) + BitVec.ofNat 64 j).toNat =
            (ctxBase d).toNat + 8 * r.toNat + j := by
          cases d <;> (simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_shiftLeft,
            BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega)
        have hRange : (0x80001108 ≤ (ctxBase d + (r.zeroExtend 64 <<< 3) + BitVec.ofNat 64 j).toNat ∧
            (ctxBase d + (r.zeroExtend 64 <<< 3) + BitVec.ofNat 64 j).toNat < 0x80001200) ∨
            (0x80001208 ≤ (ctxBase d + (r.zeroExtend 64 <<< 3) + BitVec.ofNat 64 j).toNat ∧
            (ctxBase d + (r.zeroExtend 64 <<< 3) + BitVec.ofNat 64 j).toNat < 0x80001300) := by
          cases d <;> (simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_ofNat] at hANat ⊢; omega)
        generalize (ctxBase d + (r.zeroExtend 64 <<< 3) + BitVec.ofNat 64 j) = a at hRange ⊢
        have hD : ∀ (m : BitVec 64 → BitVec 8) (x v : BitVec 64),
            (a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat) → x.toNat + 8 < 2 ^ 64 → writeU64 m x v a = m a :=
          fun m x v h1 h2 => writeU64_disj h1 h2 v
        have hNo : ∀ x : BitVec 64,
            (x = RR_CTX_B_BASE ∨ x = RR_CTX_A_BASE ∨ x = RR_SWITCH_COUNT_ADDR ∨ x = RR_EXITED_B_ADDR ∨
             x = RR_EXITED_A_ADDR ∨ x = RR_CUR_DOM_ADDR ∨
             x = STAGE3_IPC_TAG_ADDR ∨ x = STAGE3_IPC_MSG_ADDR ∨ x = STAGE3_VAULT_K2_ADDR ∨ x = STAGE3_VAULT_K1_ADDR ∨
             x = DOMB_L0_ADDR + 8#64 ∨ x = DOMB_L0_ADDR + 40#64 ∨ x = DOMB_L0_ADDR + 32#64 ∨ x = DOMB_L1_ADDR ∨ x = DOMB_L2_ADDR ∨
             x = 0x8000A018#64 ∨ x = 0x8000A010#64 ∨ x = 0x80009000#64 ∨ x = 0x80008000#64) →
            (a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat) ∧ x.toNat + 8 < 2 ^ 64 := by
          intro x hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [RR_CTX_B_BASE, RR_CTX_A_BASE, RR_SWITCH_COUNT_ADDR, RR_EXITED_B_ADDR, RR_EXITED_A_ADDR, RR_CUR_DOM_ADDR,
              STAGE3_IPC_TAG_ADDR, STAGE3_IPC_MSG_ADDR, STAGE3_VAULT_K2_ADDR, STAGE3_VAULT_K1_ADDR,
              DOMB_L0_ADDR, DOMB_L1_ADDR, DOMB_L2_ADDR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        rw [hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            writeByte_other (fun e => by subst e; unfold STAGE3_VAULT_CANARY_ADDR at hRange; simp only [BitVec.toNat_ofNat] at hRange; omega),
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2,
            hD _ _ _ (hNo _ (by simp)).1 (hNo _ (by simp)).2]
        unfold rrZeroPtAndCtx
        have hCAll : inCtxAll a = true := by rw [inCtxAll_iff]; omega
        rw [hCAll, Bool.or_true]; rfl
      exact (readU64_congr (n := fun _ => 0#8) hByte).trans (by unfold readU64; exact show (0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ 0#8 : BitVec 64) = 0#64 by decide)

/-- Reset-clean boot lifted to `RRUserState .A` (with zero unused-RAM and zero initial-GPR assumption). -/
theorem rr_boot_userA (mem : BitVec 64 → BitVec 8) (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) :
    let mEnd := afterClint RR_BOOT_STEPS mem r0 smps
    RRUserState .A mEnd ∧
    mEnd.irq.base.pc = DOMA_VA_CODE ∧
    (∀ r, mEnd.irq.base.regs r = 0#64) ∧
    mEnd.irq.base.mem = rrBootInitMem mem ∧
    mEnd.irq.base.uartTx = [] ∧
    mEnd.irq.base.mepc = DOMA_VA_CODE ∧
    mEnd.irq.base.mcause = 0#64 ∧
    mEnd.irq.base.mtval = 0#64 ∧
    mEnd.mtimecmp = (smps RR_BOOT_ARM_STEP).tick + RR_QUANTUM ∧
    (∀ k, k < RR_BOOT_STEPS → (afterClint k mem r0 smps).irq.base.privMode = PRIV_M ∧
      (afterClint k mem r0 smps).irq.base.halted = false) ∧
    (∀ k, k ≤ RR_BOOT_STEPS → ∀ a, inRRBootWritable a = false →
      (afterClint k mem r0 smps).irq.base.mem a = mem a) := by
  dsimp only
  have hB := rr_boot_runs mem hRom r0 smps
  dsimp only at hB
  have hEqEnd : afterClint RR_BOOT_STEPS mem r0 smps = runClint RR_BOOT_STEPS smps (startClint mem r0) := rfl
  rw [hEqEnd]
  generalize runClint RR_BOOT_STEPS smps (startClint mem r0) = mEnd at hB ⊢
  obtain ⟨hPriv, hPc, hRegs, hMem, hUart, hMs, hMtvec, hMepc, hMcause, hMtval, hMsc, hSatp, hPmp, hHalt, hTrap,
    hMie, hSoft, hMsip, hOff, hCmp, hPreMode, hPreMem⟩ := hB
  obtain ⟨hCan, hK1, hK2, hMsg, hTag, hCur, hExA, hExB, _, _, _, _⟩ := rrBootInitMem_vault_sched_ctx mem
  have hU : RRUserState .A mEnd :=
    { satp := hSatp, pmp := hPmp, mtvec := hMtvec, mscratch := hMsc, x0 := congrFun hRegs 0#5,
      running := ⟨hHalt, hTrap⟩
      rom := by rw [hMem]; exact rrBootInitMem_rom mem hRom
      pt := fun a ha => by rw [hMem]; exact rrBootInitMem_pt mem ha
      canary := by rw [hMem]; exact hCan
      k1 := by rw [hMem]; exact hK1
      k2 := by rw [hMem]; exact hK2
      mb := .inl ⟨by rw [hMem]; exact hMsg, by rw [hMem]; exact hTag⟩
      curDom := by rw [hMem]; exact hCur
      exSelf := by rw [hMem]; exact hExA
      exOther := .inl (by rw [hMem]; exact hExB)
      mie := hMie, soft := hSoft, msip := hMsip, offset := hOff
      priv := hPriv, mstatus := hMs }
  exact ⟨hU, hPc, fun r => congrFun hRegs r, hMem, hUart, hMepc, hMcause, hMtval, hCmp, hPreMode, hPreMem⟩

/-! ### User-mode `stepClint` containment and non-interference (symmetric for both domains) -/

private theorem rr_umode_clintAccess_none {d : Dom} {m : ClintState} (h : RRUserState d m) :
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
      dsimp only; rw [hDv, hck]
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

private theorem rr_umode_irqAccess_none {d : Dom} {m : ClintState} (h : RRUserState d m) :
    irqAccess m.irq.base = none := by
  unfold irqAccess
  cases fetchWord m.irq.base with
  | none => rfl
  | some w =>
    dsimp only
    cases csrAccessOf m.irq.base (decodeStage3 w) with
    | none => rfl
    | some _ =>
      have hp : (m.irq.base.privMode == PRIV_M) = false := by rw [h.priv]; decide
      simp [hp]

private theorem rr_umode_taken {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample) :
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

private theorem rr_enterIrq_mti_trap {d : Dom} {m : ClintState} (h : RRUserState d m) :
    RRTrapState d { m with irq := { m.irq with base := enterIrq m.irq.base 7#4 } } := by
  unfold enterIrq
  have hMs : mstatusTrap m.irq.base.mstatus m.irq.base.privMode = 0x0000000A00000000#64 := by
    rw [h.mstatus, h.priv]; decide
  have hPc : irqHandler m.irq.base.mtvec 7#4 = RR_TRAP_HANDLER_PC := by rw [h.mtvec]; decide
  have hCause : (1#1 ++ 0#59 ++ 7#4 : BitVec 64) = CAUSE_MTI := by decide
  exact {
    satp := h.satp, pmp := h.pmp, mtvec := h.mtvec, mscratch := h.mscratch, x0 := h.x0,
    running := h.running, rom := h.rom, pt := h.pt, canary := h.canary, k1 := h.k1, k2 := h.k2,
    mb := h.mb, curDom := h.curDom, exSelf := h.exSelf, exOther := h.exOther,
    mie := h.mie, soft := h.soft, msip := h.msip, offset := h.offset,
    pc := hPc, priv := rfl, mstatus := hMs, cause := .inl hCause,
    tval := fun e => absurd (hCause.symm.trans e) (by decide) }

private theorem rr_stepStage3_user {d : Dom} {m : ClintState} (h : RRUserState d m) :
    let st' := stepStage3 m.irq.base
    let m' := { m with irq := { m.irq with base := st' } }
    (RRUserState d m' ∨ (RRTrapState d m' ∧ st'.mcause ∈ userCauses)) ∧
    (∀ a, d.data a = false → st'.mem a = m.irq.base.mem a) ∧
    st'.uartTx = m.irq.base.uartTx := by
  have mkMem : ∀ {st : Stage3State} (h0 : RRUserState d { m with irq := { m.irq with base := st } })
      {mem' : BitVec 64 → BitVec 8} (e : ∀ a, d.data a = false → mem' a = st.mem a) (p : BitVec 64),
      RRUserState d { m with irq := { m.irq with base := { st with mem := mem', pc := p } } } := by
    intro st h0 mem' e p
    have hEqVis : ∀ a, visibleToRRKernel a = true → mem' a = st.mem a := fun a ha => e a (data_disjoint_visible d ha)
    have hEqSlot : ∀ slot : BitVec 64, (∀ j, j < 8 → visibleToRRKernel (slot + BitVec.ofNat 64 j) = true) →
        readU64 mem' slot = readU64 st.mem slot := fun slot hs => readU64_congr fun j hj => hEqVis _ (hs j hj)
    have hMetaVis : ∀ slot : BitVec 64, 0x80001080 ≤ slot.toNat → slot.toNat + 8 ≤ 0x800010A0 →
        ∀ j, j < 8 → visibleToRRKernel (slot + BitVec.ofNat 64 j) = true := fun slot h1 h2 j hj => by
      unfold visibleToRRKernel
      rw [show inSchedMeta (slot + BitVec.ofNat 64 j) = true by
        rw [inSchedMeta_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
      simp
    refine {
      satp := h0.satp, pmp := h0.pmp, mtvec := h0.mtvec, mscratch := h0.mscratch, x0 := h0.x0, running := h0.running
      rom := fun i hi => (readU32_congr fun j hj => hEqVis _ (by
        unfold visibleToRRKernel
        rw [show inRRRomBytes (rrPcOf i + BitVec.ofNat 64 j) = true by
          rw [inRRRomBytes_iff]; unfold rrPcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
        simp)).trans (h0.rom i hi)
      pt := fun a ha => (hEqVis a (by unfold visibleToRRKernel; simp [ha])).trans (h0.pt a ha)
      canary := (hEqVis _ (by decide)).trans h0.canary
      k1 := (hEqSlot _ fun j hj => by
        unfold visibleToRRKernel; rw [show inVaultFixed _ = true by
          rw [inVaultFixed_iff]; right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_VAULT_K1_ADDR; simp only [BitVec.toNat_ofNat]; omega]; simp).trans h0.k1
      k2 := (hEqSlot _ fun j hj => by
        unfold visibleToRRKernel; rw [show inVaultFixed _ = true by
          rw [inVaultFixed_iff]; right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_VAULT_K2_ADDR; simp only [BitVec.toNat_ofNat]; omega]; simp).trans h0.k2
      mb := by
        have hM := hEqSlot STAGE3_IPC_MSG_ADDR fun j hj => by
          unfold visibleToRRKernel; rw [show inMailbox _ = true by
            rw [inMailbox_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_ofNat]; omega]; simp
        have hT := hEqSlot STAGE3_IPC_TAG_ADDR fun j hj => by
          unfold visibleToRRKernel; rw [show inMailbox _ = true by
            rw [inMailbox_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_ofNat]; omega]; simp
        unfold MailboxOk; rw [hM, hT]; exact h0.mb
      curDom := (hEqSlot _ (hMetaVis _ (by decide) (by decide))).trans h0.curDom
      exSelf := (hEqSlot _ (hMetaVis _ (by cases d <;> decide) (by cases d <;> decide))).trans h0.exSelf
      exOther := by
        rw [hEqSlot _ (hMetaVis _ (by cases d <;> decide) (by cases d <;> decide))]; exact h0.exOther
      mie := h0.mie, soft := h0.soft, msip := h0.msip, offset := h0.offset
      priv := h0.priv, mstatus := h0.mstatus }
  let Good (x y : Stage3State) : Prop :=
    (RRUserState d { m with irq := { m.irq with base := y } } ∨
     (RRTrapState d { m with irq := { m.irq with base := y } } ∧ y.mcause ∈ userCauses)) ∧
    (∀ a, d.data a = false → y.mem a = x.mem a) ∧ y.uartTx = x.uartTx
  have good_ite : ∀ {c : Prop} [Decidable c] {x a b : Stage3State}, Good x a → Good x b → Good x (if c then a else b) := by
    intro _ _ _ _ _ h1 h2; split <;> assumption
  have good_trap : ∀ {x : Stage3State} (hx : RRUserState d { m with irq := { m.irq with base := x } })
      {c t : BitVec 64} (hc : c ∈ userCauses) (ht : c = CAUSE_ECALL_U → t = 0#64), Good x (trap3 x c t) := by
    intro x hx c t hc ht
    have e : trap3 x c t = { x with mepc := x.pc, mcause := c, mtval := t, aux := { x.aux with instretOff := x.aux.instretOff - 1#64 }, privMode := PRIV_M, mstatus := 0x0000000A00000000#64, pc := RR_TRAP_HANDLER_PC } := by
      unfold trap3; rw [hx.mtvec, hx.mstatus, hx.priv]; rfl
    rw [e]
    have hTr : RRTrapState d { m with irq := { m.irq with base := { x with mepc := x.pc, mcause := c, mtval := t, aux := { x.aux with instretOff := x.aux.instretOff - 1#64 }, privMode := PRIV_M, mstatus := 0x0000000A00000000#64, pc := RR_TRAP_HANDLER_PC } } } :=
      { satp := hx.satp, pmp := hx.pmp, mtvec := hx.mtvec, mscratch := hx.mscratch, x0 := hx.x0,
        running := hx.running, rom := hx.rom, pt := hx.pt, canary := hx.canary, k1 := hx.k1, k2 := hx.k2,
        mb := hx.mb, curDom := hx.curDom, exSelf := hx.exSelf, exOther := hx.exOther,
        mie := hx.mie, soft := hx.soft, msip := hx.msip, offset := hx.offset,
        pc := rfl, priv := rfl, mstatus := rfl, cause := .inr hc, tval := ht }
    exact ⟨.inr ⟨hTr, hc⟩, fun _ _ => rfl, rfl⟩
  have good_pc : ∀ {x : Stage3State} (hx : RRUserState d { m with irq := { m.irq with base := x } }) (p : BitVec 64),
      Good x { x with pc := p } := fun hx p => ⟨.inl { hx with }, fun _ _ => rfl, rfl⟩
  have good_write : ∀ {x : Stage3State} (hx : RRUserState d { m with irq := { m.irq with base := x } })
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
        unfold csrPriv; split
        · decide
        · exact csrExists_not_umode c he
      simp [hc]
  have good_load : ∀ {x : Stage3State} (hx : RRUserState d { m with irq := { m.irq with base := x } })
      (p va : BitVec 64) (rd : BitVec 5) (w : Nat) (sg : Bool) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8),
      Good x (doLoad3 x p rd va w sg) := by
    intro x hx p va rd w sg hw
    unfold doLoad3
    obtain ⟨k, hk⟩ := Isolation.bumpDataWalk_eq x
    rw [hk]
    have hx' : RRUserState d { m with irq := { m.irq with base := { x with mmuWalks := k } } } := { hx with }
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
        | some _ => exact good_write hx' _ _ _
        | none => exact good_trap hx' (by decide) (fun e => absurd e (by decide))
      all_goals exact good_ite (good_write hx' _ _ _) (good_trap hx' (by decide) (fun e => absurd e (by decide)))
    | _ => exact good_trap hx' (by decide) (fun e => absurd e (by decide))
  have good_store : ∀ {x : Stage3State} (hx : RRUserState d { m with irq := { m.irq with base := x } })
      (p va v : BitVec 64) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8),
      Good x (doStore3 x p va v w) := by
    intro x hx p va v w hw
    unfold doStore3
    obtain ⟨k, hk⟩ := Isolation.bumpDataWalk_eq x
    rw [hk]
    have hx' : RRUserState d { m with irq := { m.irq with base := { x with mmuWalks := k } } } := { hx with }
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
  have hx : RRUserState d { m with irq := { m.irq with base := bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } } } := by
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
    | sfenceVma _ _ | sret => unfold s3ExecBody; rw [px]; exact il _
    | _ => exact good_write hx _ _ _
  | _ =>
    unfold stepStage3; rw [hs]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hxEq]; rw [e]
    exact good_trap hx (by decide) (fun e => absurd e (by decide))

/-- **Symmetric U-mode step on `stepClint`:** neither domain can touch CLINT or `mie`/`mip`, neither
    can write outside `d.data`, neither emits UART, `mtimecmp` stays unchanged, and whenever
    `i.tick ≥ m.mtimecmp`, `stepClint` preempts with `CAUSE_MTI`, preserving `mepc = m.pc`, all
    GPRs, and all memory verbatim! -/
theorem rr_stepUser {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample) :
    (RRUserState d (stepClint i m) ∨ RRTrapState d (stepClint i m)) ∧
    (∀ a, d.data a = false → (stepClint i m).irq.base.mem a = m.irq.base.mem a) ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp ∧
    (BitVec.ult i.tick m.mtimecmp = false →
      RRTrapState d (stepClint i m) ∧ (stepClint i m).irq.base.mcause = CAUSE_MTI ∧
      (stepClint i m).irq.base.mepc = m.irq.base.pc ∧
      (stepClint i m).irq.base.regs = m.irq.base.regs ∧
      (stepClint i m).irq.base.mem = m.irq.base.mem) := by
  rw [stepClint_of_none (rr_umode_clintAccess_none h)]
  unfold stepIrq; rw [h.running.1, rr_umode_taken h i]
  cases hUlt : BitVec.ult i.tick m.mtimecmp with
  | true =>
    dsimp only; rw [rr_umode_irqAccess_none h]
    obtain ⟨h1, h2, h3⟩ := rr_stepStage3_user h
    exact ⟨h1.elim .inl (fun x => .inr x.1), h2, h3, rfl, fun hf => by cases hf⟩
  | false =>
    dsimp only
    have hTr := rr_enterIrq_mti_trap h
    exact ⟨.inr hTr, fun _ _ => rfl, rfl, rfl, fun _ => ⟨hTr, rfl, rfl, rfl, rfl⟩⟩

/-- **Symmetric U-mode non-interference for any hidden region `hid` disjoint from `d.own`:**
    when timer-expiry matches (`BitVec.ult i.tick s.mtimecmp = BitVec.ult j.tick t.mtimecmp`),
    `stepClint` preserves `RRSame hid u v`. -/
theorem rr_stepUserSame {d : Dom} {hid : BitVec 64 → Bool} {u v : List (BitVec 8)}
    {s t : ClintState} (hHid : ∀ a, d.own a = true → hid a = false)
    (hs : RRUserState d s) (ht : RRUserState d t)
    (hSame : RRSame hid u v s t) (i j : Sample)
    (hTick : BitVec.ult i.tick s.mtimecmp = BitVec.ult j.tick t.mtimecmp) :
    RRSame hid u v (stepClint i s) (stepClint j t) := by
  let S3Eq (x y : Stage3State) : Prop :=
    x.pc = y.pc ∧ x.regs = y.regs ∧
    (∀ a, inDram a = true → hid a = false → x.mem a = y.mem a) ∧
    (∃ z, x.uartTx = u ++ z ∧ y.uartTx = v ++ z) ∧
    x.satp = y.satp ∧ x.mstatus = y.mstatus ∧ x.mtvec = y.mtvec ∧
    (x.privMode = PRIV_M → x.mepc = y.mepc ∧ x.mcause = y.mcause ∧ x.mtval = y.mtval) ∧
    x.privMode = y.privMode ∧ x.halted = y.halted ∧ x.trapped = y.trapped ∧
    x.pmpcfg0 = y.pmpcfg0 ∧ x.pmpaddr0 = y.pmpaddr0 ∧ x.pmpaddr1 = y.pmpaddr1 ∧
    x.pmpaddr2 = y.pmpaddr2 ∧ x.pmpaddr3 = y.pmpaddr3 ∧ x.pmpaddr4 = y.pmpaddr4 ∧
    x.pmpaddr5 = y.pmpaddr5 ∧ x.pmpaddr6 = y.pmpaddr6 ∧ x.pmpaddr7 = y.pmpaddr7 ∧
    x.aux.mscratch = y.aux.mscratch
  have hS3_0 : S3Eq s.irq.base t.irq.base :=
    ⟨hSame.pc, hSame.regs, hSame.mem, hSame.uart, hSame.satp, hSame.mstatus, hSame.mtvec,
     hSame.trapCsrs, hSame.priv, hSame.halted, hSame.trapped, hSame.pmpcfg0, hSame.pmpaddr0,
     hSame.pmpaddr1, hSame.pmpaddr2, hSame.pmpaddr3, hSame.pmpaddr4, hSame.pmpaddr5,
     hSame.pmpaddr6, hSame.pmpaddr7, hSame.mscratch⟩
  -- Use `Isolation.Same` on trap-CSR-zeroed copies (stepStage3 in U-mode never reads mepc/mcause/mtval)
  have hS3_to_iso : ∀ {x y : Stage3State} (hx : x.privMode = PRIV_U) (hy : y.privMode = PRIV_U),
      S3Eq x y →
      Isolation.Same hid u v { x with mepc := 0#64, mcause := 0#64, mtval := 0#64 }
                             { y with mepc := 0#64, mcause := 0#64, mtval := 0#64 } ∧
      x.aux.mscratch = y.aux.mscratch := by
    intro x y _ _ h
    exact ⟨{ pc := h.1, regs := h.2.1, mem := h.2.2.1, uart := h.2.2.2.1, satp := h.2.2.2.2.1,
             mstatus := h.2.2.2.2.2.1, mtvec := h.2.2.2.2.2.2.1, mepc := rfl, mcause := rfl, mtval := rfl,
             priv := h.2.2.2.2.2.2.2.2.1, halted := h.2.2.2.2.2.2.2.2.2.1, trapped := h.2.2.2.2.2.2.2.2.2.2.1,
             pmpcfg0 := h.2.2.2.2.2.2.2.2.2.2.2.1, pmpaddr0 := h.2.2.2.2.2.2.2.2.2.2.2.2.1,
             pmpaddr1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, pmpaddr2 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             pmpaddr3 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, pmpaddr4 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             pmpaddr5 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, pmpaddr6 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
             pmpaddr7 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have stepStage3_same : S3Eq (stepStage3 s.irq.base) (stepStage3 t.irq.base) := by
    have hAllow : ∀ {x y : Stage3State}, S3Eq x y → ∀ p a m, pmpAllow8 x p a m = pmpAllow8 y p a m := by
      intro x y h p a m; unfold pmpAllow8
      rw [h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hWriteByte : ∀ {mm nn : BitVec 64 → BitVec 8},
        (∀ a, inDram a = true → hid a = false → mm a = nn a) → ∀ p w a,
        inDram a = true → hid a = false → writeByte mm p w a = writeByte nn p w a := by
      intro mm nn e p w a h1 h2; unfold writeByte
      split
      · rfl
      · exact e a h1 h2
    have hSameTrap : ∀ {x y : Stage3State}, S3Eq x y → ∀ c {a b}, a = b → S3Eq (trap3 x c a) (trap3 y c b) := by
      intro x y h c a b e; subst e; unfold trap3; dsimp only; rw [h.2.2.2.2.2.2.1]
      split
      · exact ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by simp only [h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1], rfl,
               fun _ => ⟨h.1, rfl, rfl⟩, rfl, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
               h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
               h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
               h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
               h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · exact ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by simp only [h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1], rfl,
               fun _ => ⟨h.1, rfl, rfl⟩, rfl, h.2.2.2.2.2.2.2.2.2.1, rfl,
               h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
               h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
               h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
               h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have hSameWrite : ∀ {x y : Stage3State}, S3Eq x y → ∀ rd val p, S3Eq { writeReg3 x rd val with pc := p } { writeReg3 y rd val with pc := p } := by
      intro x y h rd val p; unfold writeReg3; split
      · exact ⟨rfl, h.2⟩
      · exact ⟨rfl, by simp only [h.2.1], h.2.2⟩
    have hSamePc : ∀ {x y : Stage3State}, S3Eq x y → ∀ p, S3Eq { x with pc := p } { y with pc := p } := fun h _ => ⟨rfl, h.2⟩
    have hSameIte : ∀ {c : Prop} [Decidable c] {a b a' b' : Stage3State}, S3Eq a a' → S3Eq b b' → S3Eq (if c then a else b) (if c then a' else b') := by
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
    have hLoad : ∀ {x y : Stage3State} (hx : RRUserState d { s with irq := { s.irq with base := x } })
        (hy : RRUserState d { t with irq := { t.irq with base := y } })
        (h : S3Eq x y) (p : BitVec 64) (rd : BitVec 5) (va : BitVec 64) (w : Nat) (sg : Bool)
        (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8), S3Eq (doLoad3 x p rd va w sg) (doLoad3 y p rd va w sg) := by
      intro x y hx hy h p rd va w sg hw
      unfold doLoad3
      obtain ⟨kx, hkx⟩ := Isolation.bumpDataWalk_eq x
      obtain ⟨ky, hky⟩ := Isolation.bumpDataWalk_eq y
      rw [hkx, hky]
      have hx' : RRUserState d { s with irq := { s.irq with base := { x with mmuWalks := kx } } } := { hx with }
      have hy' : RRUserState d { t with irq := { t.irq with base := { y with mmuWalks := ky } } } := { hy with }
      have h' : S3Eq { x with mmuWalks := kx } { y with mmuWalks := ky } := h
      generalize ({ x with mmuWalks := kx } : Stage3State) = x1 at hx' h' ⊢
      generalize ({ y with mmuWalks := ky } : Stage3State) = y1 at hy' h' ⊢
      have hDvX : x1.dataView = x1 := by unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hx'.mstatus]; decide)]
      have hDvY : y1.dataView = y1 := by unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hy'.mstatus]; decide)]
      have hTrEq : translateStage3 x1 va w .read = translateStage3 y1 va w .read :=
        preempt_translate_same hx'.satp hx'.pmp hx'.priv hx'.mstatus hx'.pt hy'.satp hy'.pmp hy'.priv hy'.mstatus hy'.pt va w .read
      have hTrEq1 : translateStage3 x1 va 1 .read = translateStage3 y1 va 1 .read :=
        preempt_translate_same hx'.satp hx'.pmp hx'.priv hx'.mstatus hx'.pt hy'.satp hy'.pmp hy'.priv hy'.mstatus hy'.pt va 1 .read
      have hFaEq : accessFaultAddr3 x1 va w .read = accessFaultAddr3 y1 va w .read := by
        unfold accessFaultAddr3; rw [hTrEq1, h'.2.2.2.2.2.2.2.2.1]; simp only [hAllow h']
      dsimp only; rw [hDvX, hDvY, ← hTrEq, hFaEq]
      cases e : translateStage3 x1 va w .read with
      | ok pa =>
        have hOwn := (preempt_translate_user hx'.satp hx'.pmp hx'.priv hx'.mstatus hx'.pt va w .read hw e).1
        have hb : ∀ k, k < w → x1.mem (pa + BitVec.ofNat 64 k) = y1.mem (pa + BitVec.ofNat 64 k) := fun k hk =>
          h'.2.2.1 _ (own_inDram d (hOwn k hk)) (hHid _ (hOwn k hk))
        dsimp only
        rcases hw with rfl | rfl | rfl | rfl
        · have hl : loadBytePhys3 x1 pa = loadBytePhys3 y1 pa := by
            have h0 := hb 0 (by decide); rw [BitVec.add_zero] at h0; unfold loadBytePhys3; rw [h0]
          rw [hl]; cases loadBytePhys3 y1 pa with
          | some _ => exact hSameWrite h' _ _ p
          | none => exact hSameTrap h' _ rfl
        · rw [readU16_congr hb]; exact hSameIte (hSameWrite h' _ _ p) (hSameTrap h' _ rfl)
        · rw [readU32_congr hb]; exact hSameIte (hSameWrite h' _ _ p) (hSameTrap h' _ rfl)
        · rw [readU64_congr hb]; exact hSameIte (hSameWrite h' _ _ p) (hSameTrap h' _ rfl)
      | _ => exact hSameTrap h' _ rfl
    have hStore : ∀ {x y : Stage3State} (hx : RRUserState d { s with irq := { s.irq with base := x } })
        (hy : RRUserState d { t with irq := { t.irq with base := y } })
        (h : S3Eq x y) (p va val : BitVec 64) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8),
        S3Eq (doStore3 x p va val w) (doStore3 y p va val w) := by
      intro x y hx hy h p va val w hw
      unfold doStore3
      obtain ⟨kx, hkx⟩ := Isolation.bumpDataWalk_eq x
      obtain ⟨ky, hky⟩ := Isolation.bumpDataWalk_eq y
      rw [hkx, hky]
      have hx' : RRUserState d { s with irq := { s.irq with base := { x with mmuWalks := kx } } } := { hx with }
      have hy' : RRUserState d { t with irq := { t.irq with base := { y with mmuWalks := ky } } } := { hy with }
      have h' : S3Eq { x with mmuWalks := kx } { y with mmuWalks := ky } := h
      generalize ({ x with mmuWalks := kx } : Stage3State) = x1 at hx' h' ⊢
      generalize ({ y with mmuWalks := ky } : Stage3State) = y1 at hy' h' ⊢
      have hDvX : x1.dataView = x1 := by unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hx'.mstatus]; decide)]
      have hDvY : y1.dataView = y1 := by unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [hy'.mstatus]; decide)]
      have hTrEq : translateStage3 x1 va w .write = translateStage3 y1 va w .write :=
        preempt_translate_same hx'.satp hx'.pmp hx'.priv hx'.mstatus hx'.pt hy'.satp hy'.pmp hy'.priv hy'.mstatus hy'.pt va w .write
      have hTrEq1 : translateStage3 x1 va 1 .write = translateStage3 y1 va 1 .write :=
        preempt_translate_same hx'.satp hx'.pmp hx'.priv hx'.mstatus hx'.pt hy'.satp hy'.pmp hy'.priv hy'.mstatus hy'.pt va 1 .write
      have hFaEq : accessFaultAddr3 x1 va w .write = accessFaultAddr3 y1 va w .write := by
        unfold accessFaultAddr3; rw [hTrEq1, h'.2.2.2.2.2.2.2.2.1]; simp only [hAllow h']
      dsimp only; rw [hDvX, hDvY, ← hTrEq, hFaEq]
      cases translateStage3 x1 va w .write with
      | ok pa =>
        dsimp only
        rcases hw with rfl | rfl | rfl | rfl
        · unfold storeBytePhys3
          by_cases hc1 : (pa == UART0_BASE) = true
          · simp only [hc1, ↓reduceIte]
            obtain ⟨z, hz1, hz2⟩ := h'.2.2.2.1
            exact ⟨rfl, h'.2.1, h'.2.2.1, ⟨z ++ [_], by rw [hz1, List.append_assoc], by rw [hz2, List.append_assoc]⟩, h'.2.2.2.2⟩
          · have hc1' : (pa == UART0_BASE) = false := Bool.eq_false_iff.mpr hc1
            simp only [hc1', Bool.false_eq_true, ↓reduceIte]
            by_cases hc2 : (UART0_BASE < pa && pa < UART0_BASE + 8#64) = true
            · simp only [hc2, ↓reduceIte]; exact hSamePc h' p
            · have hc2' : (UART0_BASE < pa && pa < UART0_BASE + 8#64) = false := Bool.eq_false_iff.mpr hc2
              simp only [hc2', Bool.false_eq_true, ↓reduceIte]
              by_cases hc3 : inDram pa = true
              · simp only [hc3, ↓reduceIte]; exact ⟨rfl, h'.2.1, hWriteByte h'.2.2.1 _ _, h'.2.2.2⟩
              · have hc3' : inDram pa = false := Bool.eq_false_iff.mpr hc3
                simp only [hc3', Bool.false_eq_true, ↓reduceIte]; exact hSameTrap h' _ rfl
        · exact hSameIte ⟨rfl, h'.2.1, hWriteByte (hWriteByte h'.2.2.1 _ _) _ _, h'.2.2.2⟩ (hSameTrap h' _ rfl)
        · exact hSameIte ⟨rfl, h'.2.1, hWriteByte (hWriteByte (hWriteByte (hWriteByte h'.2.2.1 _ _) _ _) _ _) _ _, h'.2.2.2⟩ (hSameTrap h' _ rfl)
        · exact hSameIte ⟨rfl, h'.2.1, hWriteByte (hWriteByte (hWriteByte (hWriteByte
            (hWriteByte (hWriteByte (hWriteByte (hWriteByte h'.2.2.1 _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _, h'.2.2.2⟩ (hSameTrap h' _ rfl)
      | _ => exact hSameTrap h' _ rfl
    obtain ⟨kx, hkx⟩ := Isolation.bumpWalk_eq { s.irq.base with mcycle := s.irq.base.mcycle + 1 }
    obtain ⟨ky, hky⟩ := Isolation.bumpWalk_eq { t.irq.base with mcycle := t.irq.base.mcycle + 1 }
    have hx' : RRUserState d { s with irq := { s.irq with base := { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } } } := { hs with }
    have hy' : RRUserState d { t with irq := { t.irq with base := { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } } } := { ht with }
    have h' : S3Eq { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx }
                   { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } := hS3_0
    have hTrEq : translateStage3 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } s.irq.base.pc 4 .exec =
        translateStage3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } t.irq.base.pc 4 .exec := by
      rw [hSame.pc]
      exact preempt_translate_same hx'.satp hx'.pmp hx'.priv hx'.mstatus hx'.pt hy'.satp hy'.pmp hy'.priv hy'.mstatus hy'.pt _ 4 .exec
    have hStopS : s.irq.base.stopped = false := hs.running.1
    have hStopT : t.irq.base.stopped = false := ht.running.1
    cases e : translateStage3 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } s.irq.base.pc 4 .exec with
    | pageFault =>
      have eT : translateStage3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } t.irq.base.pc 4 .exec = .pageFault := hTrEq.symm.trans e
      rw [show stepStage3 s.irq.base = trap3 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } CAUSE_FETCH_PAGE_FAULT s.irq.base.pc by unfold stepStage3; rw [hStopS]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hkx, e],
          show stepStage3 t.irq.base = trap3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } CAUSE_FETCH_PAGE_FAULT t.irq.base.pc by unfold stepStage3; rw [hStopT]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hky, eT]]
      exact hSameTrap h' _ hSame.pc
    | accessFault =>
      have eT : translateStage3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } t.irq.base.pc 4 .exec = .accessFault := hTrEq.symm.trans e
      rw [show stepStage3 s.irq.base = trap3 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } CAUSE_FETCH_FAULT s.irq.base.pc by unfold stepStage3; rw [hStopS]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hkx, e],
          show stepStage3 t.irq.base = trap3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } CAUSE_FETCH_FAULT t.irq.base.pc by unfold stepStage3; rw [hStopT]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hky, eT]]
      exact hSameTrap h' _ hSame.pc
    | misaligned =>
      have eT : translateStage3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } t.irq.base.pc 4 .exec = .misaligned := hTrEq.symm.trans e
      rw [show stepStage3 s.irq.base = trap3 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } CAUSE_FETCH_MISALIGNED s.irq.base.pc by unfold stepStage3; rw [hStopS]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hkx, e],
          show stepStage3 t.irq.base = trap3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } CAUSE_FETCH_MISALIGNED t.irq.base.pc by unfold stepStage3; rw [hStopT]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hky, eT]]
      exact hSameTrap h' _ hSame.pc
    | ok pa =>
      have eT : translateStage3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } t.irq.base.pc 4 .exec = .ok pa := hTrEq.symm.trans e
      by_cases hDr : inDramRange pa 4 = true
      · rw [stepStage3_eq_execBody s.irq.base _ pa _ hStopS hkx e hDr rfl,
            stepStage3_eq_execBody t.irq.base _ pa _ hStopT hky eT hDr rfl]
        have hOwn := (preempt_translate_user hx'.satp hx'.pmp hx'.priv hx'.mstatus hx'.pt _ 4 .exec (by decide) e).1
        have hW : readU32 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx }.mem pa =
            readU32 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky }.mem pa :=
          readU32_congr fun k hk => h'.2.2.1 _ (own_inDram d (hOwn k hk)) (hHid _ (hOwn k hk))
        rw [← hW]
        generalize readU32 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx }.mem pa = w
        generalize decodeStage3 w = ins
        have hpc := hSame.pc
        generalize ({ s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } : Stage3State) = sx at hx' h' ⊢
        generalize ({ t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } : Stage3State) = ty at hy' h' ⊢
        have hr : ∀ r, readReg3 sx r = readReg3 ty r := fun r => by unfold readReg3; rw [h'.2.1]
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
            unfold s3ExecBody; dsimp only; simp only [← hr, hpc]; exact hSameIte (hSameTrap h' _ rfl) (hSamePc h' _)
          | jal _ _ | jalr _ _ _ =>
            unfold s3ExecBody; dsimp only; simp only [← hr, hpc]; exact hSameIte (hSameTrap h' _ rfl) (hSameWrite h' _ _ _)
          | csrrw _ _ _ | csrrs _ _ _ | csrrc _ _ _ | csrrwi _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
            unfold s3ExecBody; dsimp only; rw [hx'.priv, hy'.priv]; simp only [hCsrRef, ↓reduceIte]; exact hSameTrap h' _ rfl
          | wfi | mret | ecall => unfold s3ExecBody; dsimp only; rw [hx'.priv, hy'.priv]; exact hSameTrap h' _ rfl
          | ebreak | illegal _ => unfold s3ExecBody; dsimp only; exact hSameTrap h' _ rfl
          | _ => unfold s3ExecBody; dsimp only; simp only [← hr, hpc]; exact hSameWrite h' _ _ _
        | fence => unfold s3ExecBody; dsimp only; rw [hpc]; exact hSamePc h' _
        | sfenceVma _ _ | sret => unfold s3ExecBody; rw [hx'.priv, hy'.priv]; exact hSameTrap h' _ rfl
        | _ => dsimp only [s3ExecBody]; simp only [← hr, hpc]; exact hSameWrite h' _ _ _
      · have hDrF : (!inDramRange pa 4) = true := by rw [Bool.eq_false_iff.mpr hDr]; rfl
        rw [show stepStage3 s.irq.base = trap3 { s.irq.base with mcycle := s.irq.base.mcycle + 1, mmuWalks := kx } CAUSE_FETCH_FAULT s.irq.base.pc by unfold stepStage3; rw [hStopS]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hkx, e]; dsimp only; rw [hDrF]; rfl,
            show stepStage3 t.irq.base = trap3 { t.irq.base with mcycle := t.irq.base.mcycle + 1, mmuWalks := ky } CAUSE_FETCH_FAULT t.irq.base.pc by unfold stepStage3; rw [hStopT]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hky, eT]; dsimp only; rw [hDrF]; rfl]
        exact hSameTrap h' _ hSame.pc
  rw [stepClint_of_none (rr_umode_clintAccess_none hs), stepClint_of_none (rr_umode_clintAccess_none ht)]
  unfold stepIrq; rw [hs.running.1, ht.running.1, rr_umode_taken hs i, rr_umode_taken ht j, ← hTick]
  cases BitVec.ult i.tick s.mtimecmp with
  | true =>
    dsimp only; rw [rr_umode_irqAccess_none hs, rr_umode_irqAccess_none ht]
    have h := stepStage3_same
    exact { pc := h.1, regs := h.2.1, mem := h.2.2.1, uart := h.2.2.2.1, satp := h.2.2.2.2.1,
            mstatus := h.2.2.2.2.2.1, mtvec := h.2.2.2.2.2.2.1, trapCsrs := h.2.2.2.2.2.2.2.1,
            priv := h.2.2.2.2.2.2.2.2.1, halted := h.2.2.2.2.2.2.2.2.2.1, trapped := h.2.2.2.2.2.2.2.2.2.2.1,
            pmpcfg0 := h.2.2.2.2.2.2.2.2.2.2.2.1, pmpaddr0 := h.2.2.2.2.2.2.2.2.2.2.2.2.1,
            pmpaddr1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, pmpaddr2 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            pmpaddr3 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, pmpaddr4 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            pmpaddr5 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, pmpaddr6 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            pmpaddr7 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            mie := hSame.mie, soft := hSame.soft, msip := hSame.msip, offset := hSame.offset,
            mscratch := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
  | false =>
    dsimp only; unfold enterIrq
    exact { hSame with
      pc := by rw [hSame.mtvec]; rfl
      trapCsrs := fun _ => ⟨hSame.pc, rfl, rfl⟩
      priv := rfl, mstatus := by rw [hSame.mstatus, hSame.priv]; rfl }

/-! ### Trap-handler lifting (`rr_trap_handles`), multi-switch course, `roundRobin_inv`, and `roundRobin_integrity` -/

private theorem exitedAddr_eq_ite (d : Dom) :
    exitedAddr d = if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR := by
  cases d <;> rfl

private theorem exitedAddr_other_eq_ite (d : Dom) :
    exitedAddr d.other = if d = .A then RR_EXITED_B_ADDR else RR_EXITED_A_ADDR := by
  cases d <;> rfl

private theorem inMailbox_disj_ctx (d : Dom) {a : BitVec 64} (h : inMailbox a = true) :
    inCtx d a = false := by
  rw [inMailbox_iff] at h; rw [← Bool.not_eq_true, inCtx_iff]; cases d <;> omega

private theorem inSchedMeta_disj_ctx (d : Dom) {a : BitVec 64} (h : inSchedMeta a = true) :
    inCtx d a = false := by
  rw [inSchedMeta_iff] at h; rw [← Bool.not_eq_true, inCtx_iff]; cases d <;> omega

private theorem inSchedMeta_disj_mb {a : BitVec 64} (h : inSchedMeta a = true) :
    inMailbox a = false := by
  rw [inSchedMeta_iff] at h; rw [← Bool.not_eq_true, inMailbox_iff]; omega

private theorem readU64_eq_of_bytes {m1 m2 : BitVec 64 → BitVec 8} {slot : BitVec 64}
    (h : ∀ j, j < 8 → m1 (slot + BitVec.ofNat 64 j) = m2 (slot + BitVec.ofNat 64 j)) :
    readU64 m1 slot = readU64 m2 slot := readU64_congr h

private theorem readU64_slot_meta_eq {m1 m2 : BitVec 64 → BitVec 8} {slot : BitVec 64}
    (hSlot : 0x80001080 ≤ slot.toNat ∧ slot.toNat + 8 ≤ 0x800010A0)
    (hEq : ∀ a, inSchedMeta a = true → m1 a = m2 a) :
    readU64 m1 slot = readU64 m2 slot :=
  readU64_congr fun j hj => hEq _ (by rw [inSchedMeta_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem readU64_slot_mb_eq {m1 m2 : BitVec 64 → BitVec 8} {slot : BitVec 64}
    (hSlot : 0x80001040 ≤ slot.toNat ∧ slot.toNat + 8 ≤ 0x80001050)
    (hEq : ∀ a, inMailbox a = true → m1 a = m2 a) :
    readU64 m1 slot = readU64 m2 slot :=
  readU64_congr fun j hj => hEq _ (by rw [inMailbox_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem readU64_slot_vault_eq {m1 m2 : BitVec 64 → BitVec 8} {slot : BitVec 64}
    (hSlot : 0x80001020 ≤ slot.toNat ∧ slot.toNat + 8 ≤ 0x80001030)
    (hEq : ∀ a, inVaultFixed a = true → m1 a = m2 a) :
    readU64 m1 slot = readU64 m2 slot :=
  readU64_congr fun j hj => hEq _ (by rw [inVaultFixed_iff]; right; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem writeU64_disj_ctx (d : Dom) {m : BitVec 64 → BitVec 8} {slot v : BitVec 64}
    (hSlot : slot.toNat + 8 ≤ 0x80001100) {a : BitVec 64} (ha : inCtx d a = true) :
    writeU64 m slot v a = m a := by
  rw [inCtx_iff] at ha
  exact writeU64_disj (.inr (by cases d <;> omega)) (by omega) v

private theorem ctx_eq_of_bytes {m1 m2 : BitVec 64 → BitVec 8} {d : Dom}
    (h : ∀ a, inCtx d a = true → m1 a = m2 a) :
    ctxPc m1 d = ctxPc m2 d ∧ ∀ r, ctxReg m1 d r = ctxReg m2 d r := by
  have hRd : ∀ off : BitVec 64, off.toNat ≤ 248 → readU64 m1 (ctxBase d + off) = readU64 m2 (ctxBase d + off) :=
    fun off hoff => readU64_congr fun j hj => h _ (by
      rw [inCtx_iff]; cases d <;> (simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  refine ⟨by have := hRd 0#64 (by decide); rwa [BitVec.add_zero] at this, fun r => ?_⟩
  unfold ctxReg; split
  · rfl
  · exact hRd (r.zeroExtend 64 <<< 3) (by have := r.isLt; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]; omega)

private theorem rr_trap_MModeBase {d : Dom} {m : ClintState} (ht : RRTrapState d m) : MModeBase m :=
  { rom := ht.rom, pmp := ht.pmp, priv := ht.priv, halted := ht.running.1, trapped := ht.running.2,
    mieOff := by rw [ht.mstatus]; decide, mprvOff := by rw [ht.mstatus]; decide,
    x0 := ht.x0, soft := ht.soft, msip := ht.msip }

/-- Lift `rr_handler_runs` from `RRTrapState d` into exact post-state invariants (`RRUserState d`,
    `RRUserState d.other`, or `RRHalted`) plus all 6 dispatch characterizations. -/
theorem rr_trap_handles {d : Dom} {m : ClintState} (ht : RRTrapState d m) (smps : Nat → Sample) :
    ∃ n kind, RROutcome d m n smps kind ∧
      (match kind with
       | .retSame _ _ => RRUserState d (runClint n smps m)
       | .switchOther parked =>
         let m' := runClint n smps m
         RRUserState d.other m' ∧
         readU64 m'.irq.base.mem (exitedAddr d) = (if parked then 1#64 else 0#64) ∧
         ctxPc m'.irq.base.mem d = m.irq.base.mepc ∧
         (∀ r, ctxReg m'.irq.base.mem d r = m.irq.base.regs r) ∧
         readU64 m'.irq.base.mem RR_SWITCH_COUNT_ADDR = readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR + 1#64
       | .haltBoth _ => RRHalted (runClint n smps m)) ∧
      (m.irq.base.mcause = CAUSE_MTI →
        if readU64 m.irq.base.mem (exitedAddr d.other) = 0#64
        then kind = .switchOther false
        else kind = .retSame true []) ∧
      (m.irq.base.mcause = CAUSE_ECALL_U → m.irq.base.regs a7 = SYS_EXIT →
        if readU64 m.irq.base.mem (exitedAddr d.other) = 0#64
        then kind = .switchOther true
        else kind = .haltBoth true) ∧
      (m.irq.base.mcause ∈ userCauses → m.irq.base.mcause ≠ CAUSE_ECALL_U →
        if readU64 m.irq.base.mem (exitedAddr d.other) = 0#64
        then kind = .switchOther true
        else kind = .haltBoth false) ∧
      (d = .A → m.irq.base.mcause = CAUSE_ECALL_U → m.irq.base.regs a7 = SYS_IPC_SEND_MAC →
        if readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧ BitVec.ult (m.irq.base.regs a0) P61_BV = true
        then kind = .retSame false textIpc ∧
             (runClint n smps m).irq.base.regs a0 = 0#64 ∧
             readU64 (runClint n smps m).irq.base.mem STAGE3_IPC_MSG_ADDR = m.irq.base.regs a0 ∧
             readU64 (runClint n smps m).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf (m.irq.base.regs a0)
        else kind = .retSame false [] ∧
             (runClint n smps m).irq.base.regs a0 = -1#64 ∧
             (∀ a, inMailbox a = true → (runClint n smps m).irq.base.mem a = m.irq.base.mem a)) ∧
      (d = .B → m.irq.base.mcause = CAUSE_ECALL_U → m.irq.base.regs a7 = SYS_IPC_VERIFY_MAC →
        let cand := readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR ^^^ m.irq.base.regs a0
        if BitVec.ult cand P61_BV = false
        then kind = .retSame false [] ∧ (runClint n smps m).irq.base.regs a0 = -1#64
        else let ok := tagOf cand == readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR
             kind = .retSame false (if ok then textMac else textRej) ∧
             (runClint n smps m).irq.base.regs a0 = (if ok then 1#64 else 0#64)) ∧
      (m.irq.base.mcause = CAUSE_ECALL_U → m.irq.base.regs a7 ≠ SYS_EXIT →
        m.irq.base.regs a7 ≠ (if d = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC) →
        kind = .retSame false [] ∧ (runClint n smps m).irq.base.regs a0 = -1#64 ∧
        (∀ a, inMailbox a = true → (runClint n smps m).irq.base.mem a = m.irq.base.mem a)) := by
  obtain ⟨n, kind, ho, hMti, hExit, hFault, hSend, hVer, hOther⟩ :=
    rr_handler_runs d smps (rr_trap_MModeBase ht) ht.pc ht.satp ht.mstatus ht.mtvec ht.mscratch
      ht.k1 ht.k2 ht.curDom ht.cause
  rw [← exitedAddr_other_eq_ite d] at hMti hExit hFault
  have hPt : ∀ a, inPtPages a = true → (runClint n smps m).irq.base.mem a = cleanPtMem a := fun a ha =>
    (ho.outMem n (Nat.le_refl _) a (runWritable_disjoint_fixed d (.inr (.inr (.inr (.inl ha)))))).trans (ht.pt a ha)
  have hVaultEq : ∀ a, inVaultFixed a = true → (runClint n smps m).irq.base.mem a = m.irq.base.mem a := fun a ha =>
    ho.outMem n (Nat.le_refl _) a (runWritable_disjoint_fixed d (.inr (.inr (.inr (.inr (.inl ha))))))
  have hCan : (runClint n smps m).irq.base.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 :=
    (hVaultEq _ (by decide)).trans ht.canary
  have hK1 : readU64 (runClint n smps m).irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1 :=
    (readU64_slot_vault_eq (by decide) hVaultEq).trans ht.k1
  have hK2 : readU64 (runClint n smps m).irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2 :=
    (readU64_slot_vault_eq (by decide) hVaultEq).trans ht.k2
  refine ⟨n, kind, ho, ?_, hMti, hExit, hFault, hSend, hVer, hOther⟩
  have hPost := ho.post
  cases kind with
  | retSame rearmed txt =>
    dsimp only at hPost ⊢
    obtain ⟨hPriv, hHalt, hSatp, hMs, _, hMie, _, hRearm, hNoRearm⟩ := hPost
    have hMetaEq : ∀ a, inSchedMeta a = true → (runClint n smps m).irq.base.mem a = m.irq.base.mem a := by
      intro a ha
      cases rearmed
      · exact (hNoRearm rfl).2.2.1 a (inSchedMeta_disj_mb ha) (inSchedMeta_disj_ctx d ha)
      · rw [(hRearm rfl).1]; exact writeCtx_outside _ d _ _ (inSchedMeta_disj_ctx d ha)
    have hMb : MailboxOk (runClint n smps m).irq.base.mem := by
      cases rearmed with
      | true =>
        have hEq : ∀ a, inMailbox a = true → (runClint n smps m).irq.base.mem a = m.irq.base.mem a := fun a ha => by
          rw [(hRearm rfl).1]; exact writeCtx_outside _ d _ _ (inMailbox_disj_ctx d ha)
        unfold MailboxOk
        rw [readU64_slot_mb_eq (by decide) hEq, readU64_slot_mb_eq (by decide) hEq]
        exact ht.mb
      | false =>
        cases d with
        | B =>
          have hEq := (hNoRearm rfl).2.2.2 rfl
          unfold MailboxOk
          rw [readU64_slot_mb_eq (by decide) hEq, readU64_slot_mb_eq (by decide) hEq]
          exact ht.mb
        | A =>
          rcases ht.cause with hC | hC
          · have := hMti hC; split at this <;> cases this
          · by_cases hEc : m.irq.base.mcause = CAUSE_ECALL_U
            · by_cases hEx : m.irq.base.regs a7 = SYS_EXIT
              · have := hExit hEc hEx; split at this <;> cases this
              · by_cases hSn : m.irq.base.regs a7 = SYS_IPC_SEND_MAC
                · have hS := hSend rfl hEc hSn
                  split at hS
                  · rename_i hCond
                    exact .inr ⟨m.irq.base.regs a0, hCond.2, hS.2.2.1, hS.2.2.2⟩
                  · unfold MailboxOk
                    rw [readU64_slot_mb_eq (by decide) hS.2.2, readU64_slot_mb_eq (by decide) hS.2.2]
                    exact ht.mb
                · have hO := hOther hEc hEx hSn
                  unfold MailboxOk
                  rw [readU64_slot_mb_eq (by decide) hO.2.2, readU64_slot_mb_eq (by decide) hO.2.2]
                  exact ht.mb
            · have := hFault hC hEc; split at this <;> cases this
    exact {
      satp := hSatp, pmp := ho.pmp, mtvec := ho.mtvec, mscratch := ho.mscratch, x0 := ho.x0,
      running := ⟨hHalt, ho.trapped⟩, rom := ho.rom, pt := hPt, canary := hCan, k1 := hK1, k2 := hK2,
      mb := hMb
      curDom := (readU64_slot_meta_eq (by decide) hMetaEq).trans ht.curDom
      exSelf := (readU64_slot_meta_eq (by cases d <;> decide) hMetaEq).trans ht.exSelf
      exOther := by rw [readU64_slot_meta_eq (by cases d <;> decide) hMetaEq]; exact ht.exOther
      mie := by rw [hMie]; cases rearmed <;> simp [ht.mie]
      soft := ho.soft, msip := ho.msip, offset := ho.offset.trans ht.offset
      priv := hPriv, mstatus := hMs }
  | switchOther parked =>
    dsimp only at hPost ⊢
    obtain ⟨hPriv, hHalt, hSatp, hMs, hMem, _, _, _, _, _, hMie, _⟩ := hPost
    have hExOther0 : readU64 m.irq.base.mem (exitedAddr d.other) = 0#64 := by
      rcases ht.cause with hC | hC
      · have h := hMti hC; by_cases hx : readU64 m.irq.base.mem (exitedAddr d.other) = 0#64
        · exact hx
        · simp only [hx, ↓reduceIte] at h; cases h
      · by_cases hEc : m.irq.base.mcause = CAUSE_ECALL_U
        · by_cases hEx : m.irq.base.regs a7 = SYS_EXIT
          · have h := hExit hEc hEx; by_cases hx : readU64 m.irq.base.mem (exitedAddr d.other) = 0#64
            · exact hx
            · simp only [hx, ↓reduceIte] at h; cases h
          · by_cases hOwn : m.irq.base.regs a7 = (if d = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC)
            · cases d with
              | A => have h := hSend rfl hEc hOwn; split at h <;> cases h.1
              | B => have h := hVer rfl hEc hOwn; dsimp only at h; split at h <;> cases h.1
            · cases (hOther hEc hEx hOwn).1
        · have h := hFault hC hEc; by_cases hx : readU64 m.irq.base.mem (exitedAddr d.other) = 0#64
          · exact hx
          · simp only [hx, ↓reduceIte] at h; cases h
    have hMbEq : ∀ a, inMailbox a = true → (runClint n smps m).irq.base.mem a = m.irq.base.mem a := by
      intro a ha; rw [hMem]
      have hMb := (inMailbox_iff a).mp ha
      rw [writeU64_disj (.inl (by unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          writeU64_disj (.inl (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
      cases parked
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact writeCtx_outside _ d _ _ (inMailbox_disj_ctx d ha)
      · simp only [↓reduceIte]
        rw [writeU64_disj (.inl (by cases d <;> (simp only [RR_EXITED_A_ADDR, RR_EXITED_B_ADDR, ↓reduceIte, show (Dom.B = Dom.A) = False by decide, BitVec.toNat_ofNat]; omega))) (by cases d <;> decide)]
        exact writeCtx_outside _ d _ _ (inMailbox_disj_ctx d ha)
    have hMb : MailboxOk (runClint n smps m).irq.base.mem := by
      unfold MailboxOk
      rw [readU64_slot_mb_eq (by decide) hMbEq, readU64_slot_mb_eq (by decide) hMbEq]; exact ht.mb
    have hCur : readU64 (runClint n smps m).irq.base.mem RR_CUR_DOM_ADDR = domCode d.other := by
      rw [hMem, Isolation.readU64_off (by decide) (by decide) (by decide), Isolation.readU64_on]
    have hSw : readU64 (runClint n smps m).irq.base.mem RR_SWITCH_COUNT_ADDR =
        readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR + 1#64 := by
      rw [hMem, Isolation.readU64_on]
    have hExSelfOther : readU64 (runClint n smps m).irq.base.mem (exitedAddr d.other) = 0#64 := by
      rw [hMem, Isolation.readU64_off (by cases d <;> decide) (by decide) (by cases d <;> decide),
          Isolation.readU64_off (by cases d <;> decide) (by decide) (by cases d <;> decide)]
      have hCtxEq : readU64 (writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs) (exitedAddr d.other) =
          readU64 m.irq.base.mem (exitedAddr d.other) :=
        readU64_slot_meta_eq (by cases d <;> decide) fun a ha => writeCtx_outside _ d _ _ (inSchedMeta_disj_ctx d ha)
      cases parked
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hCtxEq.trans hExOther0
      · simp only [↓reduceIte]
        rw [Isolation.readU64_off (by cases d <;> decide) (by cases d <;> decide) (by cases d <;> decide)]
        exact hCtxEq.trans hExOther0
    have hExD : readU64 (runClint n smps m).irq.base.mem (exitedAddr d) = if parked then 1#64 else 0#64 := by
      rw [hMem, Isolation.readU64_off (by cases d <;> decide) (by decide) (by cases d <;> decide),
          Isolation.readU64_off (by cases d <;> decide) (by decide) (by cases d <;> decide)]
      cases parked
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (readU64_slot_meta_eq (by cases d <;> decide) fun a ha => writeCtx_outside _ d _ _ (inSchedMeta_disj_ctx d ha)).trans ht.exSelf
      · simp only [↓reduceIte]; rw [exitedAddr_eq_ite d, Isolation.readU64_on]
    have hCtxDEq : ∀ a, inCtx d a = true →
        (runClint n smps m).irq.base.mem a = writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs a := by
      intro a ha; rw [hMem]
      rw [writeU64_disj_ctx d (by decide) ha, writeU64_disj_ctx d (by decide) ha]
      cases parked
      · rfl
      · simp only [↓reduceIte]; exact writeU64_disj_ctx d (by cases d <;> decide) ha
    have hCtxD := ctx_eq_of_bytes hCtxDEq
    have hExOtherD : readU64 (runClint n smps m).irq.base.mem (exitedAddr d.other.other) = 0#64 ∨
        readU64 (runClint n smps m).irq.base.mem (exitedAddr d.other.other) = 1#64 := by
      rw [dom_other_other, hExD]; cases parked <;> simp
    exact ⟨{
      satp := hSatp, pmp := ho.pmp, mtvec := ho.mtvec, mscratch := ho.mscratch, x0 := ho.x0,
      running := ⟨hHalt, ho.trapped⟩, rom := ho.rom, pt := hPt, canary := hCan, k1 := hK1, k2 := hK2,
      mb := hMb, curDom := hCur, exSelf := hExSelfOther, exOther := hExOtherD,
      mie := hMie, soft := ho.soft, msip := ho.msip, offset := ho.offset.trans ht.offset,
      priv := hPriv, mstatus := hMs },
      hExD, hCtxD.1.trans (ctxPc_writeCtx _ d _ _),
      fun r => (hCtxD.2 r).trans (ctxReg_writeCtx _ d _ _ ht.x0 r), hSw⟩
  | haltBoth cleanExit =>
    dsimp only at hPost ⊢
    obtain ⟨hPriv, hHalt, _, hMem, _, hMie, _⟩ := hPost
    have hExOtherNe0 : readU64 m.irq.base.mem (exitedAddr d.other) ≠ 0#64 := by
      rcases ht.cause with hC | hC
      · have h := hMti hC; split at h <;> cases h
      · by_cases hEc : m.irq.base.mcause = CAUSE_ECALL_U
        · by_cases hEx : m.irq.base.regs a7 = SYS_EXIT
          · have h := hExit hEc hEx; intro h0; simp only [h0, ↓reduceIte] at h; cases h
          · by_cases hOwn : m.irq.base.regs a7 = (if d = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC)
            · cases d with
              | A => have h := hSend rfl hEc hOwn; split at h <;> cases h.1
              | B => have h := hVer rfl hEc hOwn; dsimp only at h; split at h <;> cases h.1
            · cases (hOther hEc hEx hOwn).1
        · have h := hFault hC hEc; intro h0; simp only [h0, ↓reduceIte] at h; cases h
    have hExOther1 : readU64 m.irq.base.mem (exitedAddr d.other) = 1#64 :=
      ht.exOther.resolve_left hExOtherNe0
    have hMbEq : ∀ a, inMailbox a = true → (runClint n smps m).irq.base.mem a = m.irq.base.mem a := fun a ha => by
      rw [hMem]
      have hMb := (inMailbox_iff a).mp ha
      rw [writeU64_disj (.inl (by cases d <;> (simp only [RR_EXITED_A_ADDR, RR_EXITED_B_ADDR, ↓reduceIte, show (Dom.B = Dom.A) = False by decide, BitVec.toNat_ofNat]; omega))) (by cases d <;> decide)]
      exact writeCtx_outside _ d _ _ (inMailbox_disj_ctx d ha)
    have hMb : MailboxOk (runClint n smps m).irq.base.mem := by
      unfold MailboxOk
      rw [readU64_slot_mb_eq (by decide) hMbEq, readU64_slot_mb_eq (by decide) hMbEq]; exact ht.mb
    have hExD : readU64 (runClint n smps m).irq.base.mem (exitedAddr d) = 1#64 := by
      rw [hMem, exitedAddr_eq_ite d, Isolation.readU64_on]
    have hExO : readU64 (runClint n smps m).irq.base.mem (exitedAddr d.other) = 1#64 := by
      rw [hMem, Isolation.readU64_off (by cases d <;> decide) (by cases d <;> decide) (by cases d <;> decide)]
      exact (readU64_slot_meta_eq (by cases d <;> decide) fun a ha => writeCtx_outside _ d _ _ (inSchedMeta_disj_ctx d ha)).trans hExOther1
    have hExAB : readU64 (runClint n smps m).irq.base.mem RR_EXITED_A_ADDR = 1#64 ∧
        readU64 (runClint n smps m).irq.base.mem RR_EXITED_B_ADDR = 1#64 := by
      cases d
      · exact ⟨hExD, hExO⟩
      · exact ⟨hExO, hExD⟩
    exact { priv := hPriv, halted := hHalt, mie := hMie, rom := ho.rom, pt := hPt,
            canary := hCan, k1 := hK1, k2 := hK2, mb := hMb, exA := hExAB.1, exB := hExAB.2 }

/-- Exact post-boot execution phase of the round-robin kernel at step `k ≥ RR_BOOT_STEPS`. -/
inductive RRPhase (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    (smps : Nat → Sample) (k : Nat) : Prop where
  | user (d : Dom) (h : RRUserState d (afterClint k mem r0 smps))
  | kernel (d : Dom) (j n : Nat) (kind : RROutcomeKind)
      (ht : RRTrapState d (afterClint j mem r0 smps))
      (ho : RROutcome d (afterClint j mem r0 smps) n (fun i => smps (j + i)) kind)
      (h1 : j ≤ k) (h2 : k < j + n)
      (hEnd : match kind with
        | .retSame _ _ => RRUserState d (afterClint (j + n) mem r0 smps)
        | .switchOther _ => RRUserState d.other (afterClint (j + n) mem r0 smps)
        | .haltBoth _ => RRHalted (afterClint (j + n) mem r0 smps))
  | halted (h : RRHalted (afterClint k mem r0 smps))

/-- Single-step closure of `RRPhase` across arbitrary user steps, traps, switches, and halt. -/
theorem RRPhase.step {mem : BitVec 64 → BitVec 8} {r0 : BitVec 5 → BitVec 64}
    {smps : Nat → Sample} {k : Nat} (hp : RRPhase mem r0 smps k) :
    RRPhase mem r0 smps (k + 1) := by
  cases hp with
  | user d hu =>
    have hNext : afterClint (k + 1) mem r0 smps = stepClint (smps k) (afterClint k mem r0 smps) := by
      rw [afterClint_add]; rfl
    rcases (rr_stepUser hu (smps k)).1 with hu' | ht'
    · rw [← hNext] at hu'; exact .user d hu'
    · rw [← hNext] at ht'
      obtain ⟨n, kind, ho, hPost, _⟩ := rr_trap_handles ht' (fun i => smps (k + 1 + i))
      exact .kernel d (k + 1) n kind ht' ho (Nat.le_refl _) (Nat.lt_add_of_pos_right ho.pos) (by
        cases kind with
        | retSame _ _ => rw [afterClint_add (k + 1) n]; exact hPost
        | switchOther _ => rw [afterClint_add (k + 1) n]; exact hPost.1
        | haltBoth _ => rw [afterClint_add (k + 1) n]; exact hPost)
  | kernel d j n kind ht ho h1 h2 hEnd =>
    by_cases hlt : k + 1 < j + n
    · exact .kernel d j n kind ht ho (Nat.le_succ_of_le h1) hlt hEnd
    · have heq : k + 1 = j + n := by omega
      rw [heq]; cases kind with
      | retSame _ _ => exact .user d hEnd
      | switchOther _ => exact .user d.other hEnd
      | haltBoth _ => exact .halted hEnd
  | halted hh =>
    have hStay : afterClint (k + 1) mem r0 smps = afterClint k mem r0 smps := by
      rw [afterClint_add]; exact halted_step_stays hh.halted hh.mie (smps k)
    exact .halted (by rw [hStay]; exact hh)

/-- Every step `k ≥ RR_BOOT_STEPS` satisfies `RRPhase` (arbitrary reset RAM with `RRRomLoaded`,
    arbitrary reset GPRs `r0`, arbitrary schedule `smps`, across arbitrarily many switches). -/
theorem rr_course {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (k : Nat) (hk : RR_BOOT_STEPS ≤ k) :
    RRPhase mem r0 smps k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => exact .user .A (rr_boot_userA mem hRom r0 smps).1
  | succ m ih => exact ih.step

/-- **Flagship Reset-Clean Multi-Switch Invariant (`roundRobin_inv`):**
    for ALL untrusted `mem` (`RRRomLoaded mem`, zero unused-RAM assumption), ALL initial GPRs `r0`,
    ALL sample streams `smps`, and EVERY step `k : Nat`, the machine is in one of two regimes:
    1. Boot (`k < RR_BOOT_STEPS = 9546`): executing in M-mode with `halted = false`, touching only
       `inRRBootWritable` (Sv39 page tables, Vault, mailbox, scheduler metadata, and context slots).
    2. Post-boot (`RR_BOOT_STEPS ≤ k`): in an exact `RRPhase` (`RRUserState d`, a bounded `≤ 132`-step
       M-mode trap handler `RROutcome`, or cleanly halted `RRHalted` with `mie = 0`). -/
theorem roundRobin_inv (mem : BitVec 64 → BitVec 8) (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (k : Nat) :
    (k < RR_BOOT_STEPS ∧ (afterClint k mem r0 smps).irq.base.privMode = PRIV_M ∧
      (afterClint k mem r0 smps).irq.base.halted = false) ∨
    (RR_BOOT_STEPS ≤ k ∧ RRPhase mem r0 smps k) := by
  by_cases h : k < RR_BOOT_STEPS
  · have hb := (rr_boot_userA mem hRom r0 smps).2.2.2.2.2.2.2.2.2.1 k h
    exact .inl ⟨h, hb.1, hb.2⟩
  · have hle : RR_BOOT_STEPS ≤ k := Nat.le_of_not_lt h
    exact .inr ⟨hle, rr_course hRom r0 smps k hle⟩

private theorem rr_phase_step_mem {mem : BitVec 64 → BitVec 8} {r0 : BitVec 5 → BitVec 64}
    {smps : Nat → Sample} {k : Nat} (hp : RRPhase mem r0 smps k) (a : BitVec 64)
    (hNoA : Dom.A.data a = false) (hNoB : Dom.B.data a = false)
    (hNoWrA : inRRRunWritable .A a = false) (hNoWrB : inRRRunWritable .B a = false) :
    (afterClint (k + 1) mem r0 smps).irq.base.mem a = (afterClint k mem r0 smps).irq.base.mem a := by
  cases hp with
  | user d hu =>
    rw [afterClint_add]
    exact (rr_stepUser hu (smps k)).2.1 a (by cases d <;> assumption)
  | kernel d j n kind ht ho h1 h2 _ =>
    have hWr : inRRRunWritable d a = false := by cases d <;> assumption
    have hEq1 : (afterClint (k + 1) mem r0 smps).irq.base.mem a = (afterClint j mem r0 smps).irq.base.mem a := by
      rw [show k + 1 = j + (k + 1 - j) by omega, afterClint_add]
      exact ho.outMem (k + 1 - j) (by omega) a hWr
    have hEq0 : (afterClint k mem r0 smps).irq.base.mem a = (afterClint j mem r0 smps).irq.base.mem a := by
      rw [show k = j + (k - j) by omega, afterClint_add]
      exact ho.outMem (k - j) (by omega) a hWr
    exact hEq1.trans hEq0.symm
  | halted hh =>
    have hNext : afterClint (k + 1) mem r0 smps = stepClint (smps k) (afterClint k mem r0 smps) := by
      rw [afterClint_add k 1]; rfl
    rw [hNext, halted_step_stays hh.halted hh.mie (smps k)]

private theorem rr_phase_kernel_invs {mem : BitVec 64 → BitVec 8} {r0 : BitVec 5 → BitVec 64}
    {smps : Nat → Sample} {k : Nat} (hp : RRPhase mem r0 smps k) :
    (∀ a, inPtPages a = true → (afterClint k mem r0 smps).irq.base.mem a = cleanPtMem a) ∧
    (afterClint k mem r0 smps).irq.base.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
    readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1 ∧
    readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2 := by
  cases hp with
  | user _ hu => exact ⟨hu.pt, hu.canary, hu.k1, hu.k2⟩
  | halted hh => exact ⟨hh.pt, hh.canary, hh.k1, hh.k2⟩
  | kernel d j n kind ht ho h1 h2 _ =>
    have hPt : ∀ a, inPtPages a = true → (afterClint k mem r0 smps).irq.base.mem a = cleanPtMem a := fun a ha => by
      rw [show k = j + (k - j) by omega, afterClint_add]
      exact (ho.outMem (k - j) (by omega) a (runWritable_disjoint_fixed d (.inr (.inr (.inr (.inl ha)))))).trans (ht.pt a ha)
    have hVf : ∀ a, inVaultFixed a = true → (afterClint k mem r0 smps).irq.base.mem a = (afterClint j mem r0 smps).irq.base.mem a := fun a ha => by
      rw [show k = j + (k - j) by omega, afterClint_add]
      exact ho.outMem (k - j) (by omega) a (runWritable_disjoint_fixed d (.inr (.inr (.inr (.inr (.inl ha))))))
    exact ⟨hPt, (hVf _ (by decide)).trans ht.canary,
           (readU64_slot_vault_eq (by decide) hVf).trans ht.k1,
           (readU64_slot_vault_eq (by decide) hVf).trans ht.k2⟩

/-- Helper: whenever `RRPhase` holds at `k` and `RRRunning d` holds, the phase MUST be `.user d`. -/
theorem rr_phase_of_running {mem : BitVec 64 → BitVec 8} {r0 : BitVec 5 → BitVec 64}
    {smps : Nat → Sample} {k : Nat} {d : Dom}
    (hp : RRPhase mem r0 smps k) (hr : RRRunning d (afterClint k mem r0 smps)) :
    RRUserState d (afterClint k mem r0 smps) := by
  cases hp with
  | user d' hu =>
    have hd : d' = d := by
      have hEq : d'.satp = d.satp := hu.satp.symm.trans hr.2
      cases d' <;> cases d <;> first | rfl | exact absurd hEq (by decide)
    subst hd; exact hu
  | kernel d' j n kind ht ho h1 h2 _ =>
    have hm := (ho.mode (k - j) (by omega)).1
    rw [← afterClint_add, show j + (k - j) = k by omega] at hm
    exact absurd (hm.symm.trans hr.1) (by decide)
  | halted hh => exact absurd (hh.priv.symm.trans hr.1) (by decide)

/-- Helper: every `RROutcome` from Domain B leaves the IPC mailbox unchanged at step `n`. -/
private theorem rr_outcome_domB_mb {m : ClintState} {n : Nat} {smps : Nat → Sample} {kind : RROutcomeKind}
    (ho : RROutcome .B m n smps kind) :
    ∀ a, inMailbox a = true → (runClint n smps m).irq.base.mem a = m.irq.base.mem a := by
  intro a ha
  have hPost := ho.post
  cases kind with
  | retSame rearmed _ =>
    dsimp only at hPost
    cases rearmed with
    | true => rw [(hPost.2.2.2.2.2.2.2.1 rfl).1]; exact writeCtx_outside _ .B _ _ (inMailbox_disj_ctx .B ha)
    | false => exact (hPost.2.2.2.2.2.2.2.2 rfl).2.2.2 rfl a ha
  | switchOther parked =>
    dsimp only at hPost
    have hMb := (inMailbox_iff a).mp ha
    rw [hPost.2.2.2.2.1,
        writeU64_disj (.inl (by unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
        writeU64_disj (.inl (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
    cases parked
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact writeCtx_outside _ .B _ _ (inMailbox_disj_ctx .B ha)
    · simp only [↓reduceIte, show (Dom.B = Dom.A) = False by decide]
      rw [writeU64_disj (.inl (by unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
      exact writeCtx_outside _ .B _ _ (inMailbox_disj_ctx .B ha)
  | haltBoth _ =>
    dsimp only at hPost
    have hMb := (inMailbox_iff a).mp ha
    rw [hPost.2.2.2.1]; simp only [show (Dom.B = Dom.A) = False by decide, ↓reduceIte]
    rw [writeU64_disj (.inl (by unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
    exact writeCtx_outside _ .B _ _ (inMailbox_disj_ctx .B ha)

/-- Helper: starting from `RRUserState d` at `j0`, as long as `d.other` never enters U-mode in
    `[j0, t)`, every step `i ∈ [j0, t]` stays owned by `d` (either `.user d`, `.kernel d ...`,
    or `.halted`, or at `i = t` entering `RRUserState d.other` via `.switchOther`), and across
    `[j0, t]`:
    1. `d.other.own` and `inCtx d.other` NEVER change (`= mem_{j0}`).
    2. At every user/trap/halted boundary (and at `t` when `RRUserState d`, `RRHalted`, or
       `RRUserState d.other` holds), if `d = .B`, the IPC mailbox `inMailbox` NEVER changes (`= mem_{j0}`).
    3. Whenever `RRRunning d.other` holds at `t`, the step `t` is the exact exit of a `.switchOther`
       handler from `d`, so `pc_t = legalEpc (ctxPc mem_{j0} d.other)`,
       `∀ r, regs_t r = ctxReg mem_{j0} d.other r`, and `mscratch_t = 0#64`. -/
theorem rr_while_not_other {mem : BitVec 64 → BitVec 8}
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (d : Dom) {j0 t : Nat}
    (hU0 : RRUserState d (afterClint j0 mem r0 smps))
    (hle : j0 ≤ t)
    (hNoOther : ∀ i, j0 ≤ i → i < t → ¬ RRRunning d.other (afterClint i mem r0 smps)) :
    (∀ a, d.other.own a = true ∨ inCtx d.other a = true →
      (afterClint t mem r0 smps).irq.base.mem a = (afterClint j0 mem r0 smps).irq.base.mem a) ∧
    ((RRUserState d (afterClint t mem r0 smps) ∧
        (d = .B → ∀ a, inMailbox a = true → (afterClint t mem r0 smps).irq.base.mem a = (afterClint j0 mem r0 smps).irq.base.mem a)) ∨
     (∃ j n kind, RRTrapState d (afterClint j mem r0 smps) ∧
       RROutcome d (afterClint j mem r0 smps) n (fun i => smps (j + i)) kind ∧
       (match kind with
        | .retSame _ _ => RRUserState d (afterClint (j + n) mem r0 smps)
        | .switchOther _ => RRUserState d.other (afterClint (j + n) mem r0 smps)
        | .haltBoth _ => RRHalted (afterClint (j + n) mem r0 smps)) ∧
       (d = .B → ∀ a, inMailbox a = true → (afterClint j mem r0 smps).irq.base.mem a = (afterClint j0 mem r0 smps).irq.base.mem a) ∧
       j0 ≤ j ∧ j ≤ t ∧ t < j + n) ∨
     (RRHalted (afterClint t mem r0 smps) ∧
        (d = .B → ∀ a, inMailbox a = true → (afterClint t mem r0 smps).irq.base.mem a = (afterClint j0 mem r0 smps).irq.base.mem a)) ∨
     (RRUserState d.other (afterClint t mem r0 smps) ∧
      (afterClint t mem r0 smps).irq.base.pc = legalEpc (ctxPc (afterClint j0 mem r0 smps).irq.base.mem d.other) ∧
      (∀ r, (afterClint t mem r0 smps).irq.base.regs r = ctxReg (afterClint j0 mem r0 smps).irq.base.mem d.other r) ∧
      (afterClint t mem r0 smps).irq.base.aux.mscratch = 0#64 ∧
      (d = .B → ∀ a, inMailbox a = true → (afterClint t mem r0 smps).irq.base.mem a = (afterClint j0 mem r0 smps).irq.base.mem a))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction m with
  | zero =>
    rw [Nat.add_zero]
    exact ⟨fun _ _ => rfl, .inl ⟨hU0, fun _ _ _ => rfl⟩⟩
  | succ m ih =>
    obtain ⟨hMemM, hStM⟩ := ih (fun i h1 h2 => hNoOther i h1 (by omega))
    have hNext : afterClint (j0 + m + 1) mem r0 smps = stepClint (smps (j0 + m)) (afterClint (j0 + m) mem r0 smps) := by
      rw [afterClint_add]; rfl
    rcases hStM with ⟨hUm, hMbM⟩ | ⟨j, n, kind, ht, ho, hEnd, hMbJ, hj1, hj2, hlt⟩ | ⟨hHm, hMbM⟩ | ⟨hUo, _⟩
    · have hStep := rr_stepUser hUm (smps (j0 + m))
      have hMem' : ∀ a, d.other.own a = true ∨ inCtx d.other a = true →
          (afterClint (j0 + m + 1) mem r0 smps).irq.base.mem a = (afterClint j0 mem r0 smps).irq.base.mem a := by
        intro a ha; rw [hNext]
        exact (hStep.2.1 a (ha.elim (data_disjoint_other d) (data_disjoint_ctx d d.other))).trans (hMemM a ha)
      have hMb' : d = .B → ∀ a, inMailbox a = true →
          (afterClint (j0 + m + 1) mem r0 smps).irq.base.mem a = (afterClint j0 mem r0 smps).irq.base.mem a := by
        intro hB a ha; rw [hNext]
        exact (hStep.2.1 a (data_disjoint_visible d (by unfold visibleToRRKernel; simp [ha]))).trans (hMbM hB a ha)
      refine ⟨hMem', ?_⟩
      rcases hStep.1 with hu' | ht'
      · rw [← hNext] at hu'; exact .inl ⟨hu', hMb'⟩
      · rw [← hNext] at ht'
        obtain ⟨n, kind, ho, hPost, _⟩ := rr_trap_handles ht' (fun i => smps (j0 + m + 1 + i))
        refine .inr (.inl ⟨j0 + m + 1, n, kind, ht', ho, ?_, hMb', by omega, Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩)
        cases kind with
        | retSame _ _ => rw [afterClint_add (j0 + m + 1) n]; exact hPost
        | switchOther _ => rw [afterClint_add (j0 + m + 1) n]; exact hPost.1
        | haltBoth _ => rw [afterClint_add (j0 + m + 1) n]; exact hPost
    · have hDisjWr : ∀ a, d.other.own a = true ∨ inCtx d.other a = true → inRRRunWritable d a = false := fun a ha =>
        runWritable_disjoint_fixed d (ha.elim (fun h => by cases d <;> (dsimp only [Dom.other] at h; first | exact .inl h | exact .inr (.inl h)))
          (fun h => .inr (.inr (.inr (.inr (.inr (.inr h)))))))
      have hMemAtJ : ∀ a, d.other.own a = true ∨ inCtx d.other a = true →
          (afterClint j mem r0 smps).irq.base.mem a = (afterClint j0 mem r0 smps).irq.base.mem a := fun a ha => by
        have hOutM : (afterClint (j0 + m) mem r0 smps).irq.base.mem a = (afterClint j mem r0 smps).irq.base.mem a := by
          rw [show j0 + m = j + (j0 + m - j) by omega, afterClint_add]
          exact ho.outMem (j0 + m - j) (by omega) a (hDisjWr a ha)
        exact hOutM.symm.trans (hMemM a ha)
      have hMem' : ∀ a, d.other.own a = true ∨ inCtx d.other a = true →
          (afterClint (j0 + m + 1) mem r0 smps).irq.base.mem a = (afterClint j0 mem r0 smps).irq.base.mem a := fun a ha => by
        have hOut' : (afterClint (j0 + m + 1) mem r0 smps).irq.base.mem a = (afterClint j mem r0 smps).irq.base.mem a := by
          rw [show j0 + m + 1 = j + (j0 + m + 1 - j) by omega, afterClint_add]
          exact ho.outMem (j0 + m + 1 - j) (by omega) a (hDisjWr a ha)
        exact hOut'.trans (hMemAtJ a ha)
      refine ⟨hMem', ?_⟩
      by_cases hlt' : j0 + m + 1 < j + n
      · exact .inr (.inl ⟨j, n, kind, ht, ho, hEnd, hMbJ, hj1, by omega, hlt'⟩)
      · have heq : j0 + m + 1 = j + n := by omega
        have hMbEnd : d = .B → ∀ a, inMailbox a = true →
            (afterClint (j0 + m + 1) mem r0 smps).irq.base.mem a = (afterClint j0 mem r0 smps).irq.base.mem a := by
          intro hB a ha; subst hB; rw [heq, afterClint_add]
          exact (rr_outcome_domB_mb ho a ha).trans (hMbJ rfl a ha)
        rw [show j0 + (m + 1) = j + n by omega]
        cases kind with
        | retSame _ _ => exact .inl ⟨hEnd, by rw [← heq]; exact hMbEnd⟩
        | haltBoth _ => exact .inr (.inr (.inl ⟨hEnd, by rw [← heq]; exact hMbEnd⟩))
        | switchOther _ =>
          have hPost := ho.post
          dsimp only at hPost
          have hCtxEq := ctx_eq_of_bytes fun a ha => hMemAtJ a (.inr ha)
          refine .inr (.inr (.inr ⟨hEnd, ?_, ?_, ?_, by rw [← heq]; exact hMbEnd⟩))
          · rw [afterClint_add j n, hPost.2.2.2.2.2.1, hCtxEq.1]
          · intro r; rw [afterClint_add j n, hPost.2.2.2.2.2.2.1 r, hCtxEq.2 r]
          · rw [afterClint_add j n]; exact ho.mscratch
    · have hStay : afterClint (j0 + (m + 1)) mem r0 smps = afterClint (j0 + m) mem r0 smps := by
        rw [show j0 + (m + 1) = j0 + m + 1 by omega, hNext]; exact halted_step_stays hHm.halted hHm.mie (smps (j0 + m))
      exact ⟨by rw [hStay]; exact hMemM, .inr (.inr (.inl ⟨by rw [hStay]; exact hHm, by rw [hStay]; exact hMbM⟩))⟩
    · exact absurd ⟨hUo.priv, hUo.satp⟩ (hNoOther (j0 + m) (Nat.le_add_right j0 m) (by omega))

/-- **Flagship Reset-Clean Memory, Page-Table, Context-Slot & Vault Integrity (`roundRobin_integrity`):**
    for ALL untrusted `mem` with `RRRomLoaded mem`, ALL initial GPRs `r0`, ALL sample streams `smps`,
    and EVERY step `k : Nat`:
    1. ROM bytes, both domains' code pages, and all unused DRAM bytes NEVER change (`= mem a`).
    2. From `RR_BOOT_STEPS = 9546` onwards, all 6 Sv39 page-table pages equal `cleanPtMem` and Vault
       canary (`0xA5`), `K1`, and `K2` are intact at EVERY step.
    3. Across any interval `[j0, t]` starting in `RRUserState d` during which `d.other` does not enter
       U-mode, neither `d.other.own` nor `CTX_{d.other}` changes; and when `d = .B`, the IPC mailbox
       stays unchanged at every user/halted boundary. -/
theorem roundRobin_integrity (mem : BitVec 64 → BitVec 8) (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (k : Nat) :
    (∀ a, Dom.A.code a = true ∨ Dom.B.code a = true ∨ inRRRomBytes a = true ∨ inUnusedDramRR a = true →
      (afterClint k mem r0 smps).irq.base.mem a = mem a) ∧
    (RR_BOOT_STEPS ≤ k →
      (∀ a, inPtPages a = true → (afterClint k mem r0 smps).irq.base.mem a = cleanPtMem a) ∧
      (afterClint k mem r0 smps).irq.base.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
      readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1 ∧
      readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2) ∧
    (∀ d j0, j0 ≤ k → RRUserState d (afterClint j0 mem r0 smps) →
      (∀ i, j0 ≤ i → i < k → ¬ RRRunning d.other (afterClint i mem r0 smps)) →
      (∀ a, d.other.own a = true ∨ inCtx d.other a = true →
        (afterClint k mem r0 smps).irq.base.mem a = (afterClint j0 mem r0 smps).irq.base.mem a) ∧
      (d = .B →
        ((afterClint k mem r0 smps).irq.base.privMode = PRIV_U ∨
         (afterClint k mem r0 smps).irq.base.halted = true) →
        ∀ a, inMailbox a = true →
          (afterClint k mem r0 smps).irq.base.mem a = (afterClint j0 mem r0 smps).irq.base.mem a)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have hNotBoot : inRRBootWritable a = false := bootWritable_disjoint_fixed (by
      rcases ha with h | h | h | h
      · exact .inl (by unfold Dom.own; rw [h]; rfl)
      · exact .inr (.inl (by unfold Dom.own; rw [h]; rfl))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h)))
    by_cases hle : k ≤ RR_BOOT_STEPS
    · exact (rr_boot_userA mem hRom r0 smps).2.2.2.2.2.2.2.2.2.2 k hle a hNotBoot
    · have hNoData : ∀ d : Dom, d.data a = false := fun d => by
        rcases ha with h | h | h | h
        · exact data_disjoint_code d .A h
        · exact data_disjoint_code d .B h
        · exact data_disjoint_visible d (by unfold visibleToRRKernel; simp [h])
        · exact data_disjoint_unused d h
      have hNoWr : ∀ d : Dom, inRRRunWritable d a = false := fun d =>
        runWritable_disjoint_fixed d (by
          rcases ha with h | h | h | h
          · exact .inl (by unfold Dom.own; rw [h]; rfl)
          · exact .inr (.inl (by unfold Dom.own; rw [h]; rfl))
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr (.inr (.inr (.inl h))))))
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hle)
      clear hle
      induction m with
      | zero => rw [Nat.add_zero]; exact (rr_boot_userA mem hRom r0 smps).2.2.2.2.2.2.2.2.2.2 RR_BOOT_STEPS (Nat.le_refl _) a hNotBoot
      | succ m ih =>
        have hSt := rr_phase_step_mem (rr_course hRom r0 smps (RR_BOOT_STEPS + m) (Nat.le_add_right _ _))
          a (hNoData .A) (hNoData .B) (hNoWr .A) (hNoWr .B)
        exact hSt.trans ih
  · intro hk; exact rr_phase_kernel_invs (rr_course hRom r0 smps k hk)
  · intro d j0 hle hU0 hNo
    obtain ⟨hMem, hSt⟩ := rr_while_not_other r0 smps d hU0 hle hNo
    refine ⟨hMem, fun hdB hBdy => ?_⟩
    rcases hSt with ⟨_, hMb⟩ | ⟨j, n, kind, _, ho, _, _, _, hle', hlt⟩ | ⟨_, hMb⟩ | ⟨_, _, _, _, hMb⟩
    · exact hMb hdB
    · have hm := ho.mode (k - j) (by omega)
      have hEq : afterClint k mem r0 smps = runClint (k - j) (fun i => smps (j + i)) (afterClint j mem r0 smps) := by
        rw [← afterClint_add j (k - j), Nat.add_sub_of_le hle']
      rw [hEq] at hBdy
      rcases hBdy with hp | hh
      · rw [hm.1] at hp; exact absurd hp (by decide)
      · rw [hm.2] at hh; exact absurd hh (by decide)
    · exact hMb hdB
    · exact hMb hdB

/-! ### Bit-for-bit context save/restore soundness (`roundRobin_context_preserved`) -/

/-- **Flagship Context Save/Restore Soundness (`roundRobin_context_preserved`):**
    whenever Domain `d` is running in U-mode at step `k ≥ RR_BOOT_STEPS`, gets preempted by the
    CLINT timer (`BitVec.ult (smps k).tick (afterClint k ...).mtimecmp = false`), and next resumes
    in U-mode in Domain `d` at step `k' > k` (after Domain `d.other` executes an arbitrary untrusted
    program for arbitrarily many instructions, or immediately if `d.other` had already exited):
    1. `pc` is restored to `legalEpc pc_k`,
    2. ALL 32 GPRs (`x0..x31`) are restored bit-for-bit identically (`regs_{k'} r = regs_k r`),
    3. `mscratch = 0` (zero kernel/register residue leaked),
    4. ALL bytes of `d.own` are bit-for-bit identical (`mem_{k'} a = mem_k a`),
    5. If `d = .A`, ALL bytes of the IPC mailbox are ALSO bit-for-bit identical (Domain B can never
       modify the mailbox). -/
theorem roundRobin_context_preserved {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (d : Dom) {k k' : Nat}
    (hk : RR_BOOT_STEPS ≤ k)
    (hRun : RRRunning d (afterClint k mem r0 smps))
    (hTick : BitVec.ult (smps k).tick (afterClint k mem r0 smps).mtimecmp = false)
    (hlt : k < k')
    (hNext : RRRunning d (afterClint k' mem r0 smps))
    (hFirst : ∀ i, k < i → i < k' → ¬ RRRunning d (afterClint i mem r0 smps)) :
    RRUserState d (afterClint k' mem r0 smps) ∧
    (afterClint k' mem r0 smps).irq.base.pc = legalEpc (afterClint k mem r0 smps).irq.base.pc ∧
    (∀ r, (afterClint k' mem r0 smps).irq.base.regs r = (afterClint k mem r0 smps).irq.base.regs r) ∧
    (afterClint k' mem r0 smps).irq.base.aux.mscratch = 0#64 ∧
    (∀ a, d.own a = true → (afterClint k' mem r0 smps).irq.base.mem a = (afterClint k mem r0 smps).irq.base.mem a) ∧
    (d = .A → ∀ a, inMailbox a = true → (afterClint k' mem r0 smps).irq.base.mem a = (afterClint k mem r0 smps).irq.base.mem a) := by
  have hUk := rr_phase_of_running (rr_course hRom r0 smps k hk) hRun
  have hStep := (rr_stepUser hUk (smps k)).2.2.2.2 hTick
  have hNext1 : afterClint (k + 1) mem r0 smps = stepClint (smps k) (afterClint k mem r0 smps) := by
    rw [afterClint_add]; rfl
  obtain ⟨ht1, hCause1, hMepc1, hRegs1, hMem1⟩ := hStep
  rw [← hNext1] at ht1 hCause1 hMepc1 hRegs1 hMem1
  obtain ⟨n, kind, ho, hPost, hMti, _⟩ := rr_trap_handles ht1 (fun i => smps (k + 1 + i))
  have hKind := hMti hCause1
  have hNoRunMid : ∀ i, i < n → ¬ RRRunning d (afterClint (k + 1 + i) mem r0 smps) := fun i hi hr => by
    have hm := (ho.mode i hi).1
    rw [← afterClint_add] at hm
    exact absurd (hm.symm.trans hr.1) (by decide)
  have hLeEnd : k + 1 + n ≤ k' :=
    Classical.byContradiction fun hgt =>
      hNoRunMid (k' - (k + 1)) (by omega) (by rwa [show k + 1 + (k' - (k + 1)) = k' by omega])
  by_cases hEx0 : readU64 (afterClint (k + 1) mem r0 smps).irq.base.mem (exitedAddr d.other) = 0#64
  · simp only [hEx0, ↓reduceIte] at hKind; subst hKind
    obtain ⟨hUo, _, hCtxPc, hCtxReg, _⟩ := hPost
    rw [← afterClint_add] at hUo hCtxPc hCtxReg
    have hNotRunAtJ0 : ¬ RRRunning d (afterClint (k + 1 + n) mem r0 smps) := fun hr => by
      have hEq : d.other.satp = d.satp := hUo.satp.symm.trans hr.2
      cases d <;> exact absurd hEq (by decide)
    have hNoD : ∀ i, k + 1 + n ≤ i → i < k' → ¬ RRRunning d.other.other (afterClint i mem r0 smps) := fun i h1 h2 => by
      rw [dom_other_other]; exact hFirst i (by omega) h2
    obtain ⟨hMemW, hStW⟩ := rr_while_not_other r0 smps d.other hUo hLeEnd hNoD
    rw [dom_other_other] at hMemW hStW
    have hMemJ0 : ∀ a, d.own a = true →
        (afterClint (k + 1 + n) mem r0 smps).irq.base.mem a = (afterClint k mem r0 smps).irq.base.mem a := fun a ha => by
      rw [afterClint_add]
      have hDisj : inRRRunWritable d a = false := runWritable_disjoint_fixed d (by cases d <;> (first | exact .inl ha | exact .inr (.inl ha)))
      exact (ho.outMem n (Nat.le_refl _) a hDisj).trans (congrFun hMem1 a)
    have hMbJ0 : d = .A → ∀ a, inMailbox a = true →
        (afterClint (k + 1 + n) mem r0 smps).irq.base.mem a = (afterClint k mem r0 smps).irq.base.mem a := fun hA a ha => by
      rw [afterClint_add]
      have hPost' := ho.post; dsimp only at hPost'
      have hMb := (inMailbox_iff a).mp ha
      rw [hPost'.2.2.2.2.1,
          writeU64_disj (.inl (by unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          writeU64_disj (.inl (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [writeCtx_outside _ d _ _ (inMailbox_disj_ctx d ha), hMem1]
    rcases hStW with ⟨hUother, _⟩ | ⟨j, n2, kind2, _, ho2, _, _, _, h1, h2⟩ | ⟨hH, _⟩ | ⟨hUd, hPc', hRegs', hMsc', hMbW⟩
    · exact absurd (hUother.satp.symm.trans hNext.2) (by cases d <;> decide)
    · have hm := (ho2.mode (k' - j) (by omega)).1
      rw [← afterClint_add, show j + (k' - j) = k' by omega] at hm
      exact absurd (hm.symm.trans hNext.1) (by decide)
    · exact absurd (hH.priv.symm.trans hNext.1) (by decide)
    · refine ⟨hUd, by rw [hPc', hCtxPc, hMepc1], fun r => by rw [hRegs' r, hCtxReg r, hRegs1], hMsc',
        fun a ha => (hMemW a (.inl ha)).trans (hMemJ0 a ha),
        fun hA a ha => (hMbW (by subst hA; rfl) a ha).trans (hMbJ0 hA a ha)⟩
  · simp only [hEx0, ↓reduceIte] at hKind; subst hKind
    rw [← afterClint_add] at hPost
    have hEqK' : k' = k + 1 + n :=
      Classical.byContradiction fun hne =>
        hFirst (k + 1 + n) (by omega) (by omega) ⟨hPost.priv, hPost.satp⟩
    subst hEqK'
    have hP := ho.post; dsimp only at hP
    obtain ⟨hMemS, hPcS, hRegsS, _, _⟩ := hP.2.2.2.2.2.2.2.1 rfl
    rw [← afterClint_add] at hMemS hPcS hRegsS
    refine ⟨hPost, by rw [hPcS, hMepc1], fun r => by rw [hRegsS r, hRegs1], hPost.mscratch, ?_, ?_⟩
    · intro a ha; rw [hMemS, writeCtx_outside _ d _ _ (by rw [← Bool.not_eq_true, inCtx_iff]; rw [own_nat] at ha; cases d <;> dsimp only at ha <;> omega), hMem1]
    · intro _ a ha; rw [hMemS, writeCtx_outside _ d _ _ (inMailbox_disj_ctx d ha), hMem1]

/-! ### Universal strict `< 2^61 - 1` message authenticity (`roundRobin_strict_authenticity(_at)`) -/

/-- **Strict Wegman–Carter MAC authenticity at trap entry (`roundRobin_strict_authenticity`):**
    at any Domain B `SYS_IPC_VERIFY_MAC` trap, candidates `≥ 2^61 - 1` are refused (`a0 = -1`, silent
    UART); candidates `< 2^61 - 1` confirm (`a0 = 1`, `"MAC_"`) if and only if Domain A sent a valid
    message `< 2^61 - 1` (`tag ≠ SENTINEL_TAG`) and `mask = 0`, and reject (`a0 = 0`, `"REJ_"`)
    otherwise — leaving all Domain A/B memory and the mailbox untouched. -/
theorem roundRobin_strict_authenticity {m : ClintState} (smps : Nat → Sample)
    (ht : RRTrapState .B m) (hEc : m.irq.base.mcause = CAUSE_ECALL_U)
    (hA7 : m.irq.base.regs a7 = SYS_IPC_VERIFY_MAC) :
    let msg := readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR
    let tag := readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR
    let mask := m.irq.base.regs a0
    let cand := msg ^^^ mask
    ∃ n kind, RROutcome .B m n smps kind ∧
      RRUserState .B (runClint n smps m) ∧
      (∀ a, inMailbox a = true → (runClint n smps m).irq.base.mem a = m.irq.base.mem a) ∧
      (BitVec.ult cand P61_BV = false →
        kind = .retSame false [] ∧
        (runClint n smps m).irq.base.regs a0 = -1#64 ∧
        (runClint n smps m).irq.base.uartTx = m.irq.base.uartTx) ∧
      (BitVec.ult cand P61_BV = true →
        let authentic := decide (tag ≠ SENTINEL_TAG ∧ mask = 0#64)
        kind = .retSame false (if authentic then textMac else textRej) ∧
        (runClint n smps m).irq.base.regs a0 = (if authentic then 1#64 else 0#64) ∧
        (runClint n smps m).irq.base.uartTx = m.irq.base.uartTx ++ (if authentic then textMac else textRej)) := by
  obtain ⟨n, kind, ho, hPost, _, _, _, _, hVer, _⟩ := rr_trap_handles ht smps
  have hV := hVer rfl hEc hA7
  dsimp only at hV ⊢
  have hMb := rr_outcome_domB_mb ho
  cases hUlt : BitVec.ult (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR ^^^ m.irq.base.regs a0) P61_BV with
  | false =>
    simp only [hUlt, ↓reduceIte] at hV
    obtain ⟨hKind, hA0⟩ := hV
    subst hKind
    exact ⟨n, .retSame false [], ho, hPost, hMb,
      fun _ => ⟨rfl, hA0, by simpa using ho.post.2.2.2.2.1⟩, fun h => by cases h⟩
  | true =>
    simp only [hUlt, Bool.true_eq_false, ↓reduceIte] at hV
    obtain ⟨hKind, hA0⟩ := hV
    have hAuthEq : (tagOf (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR ^^^ m.irq.base.regs a0) ==
        readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR) =
        decide (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR ≠ SENTINEL_TAG ∧ m.irq.base.regs a0 = 0#64) := by
      rcases ht.mb with ⟨_, hSent⟩ | ⟨msg0, hMsgLt, hEqM, hEqT⟩
      · rw [hSent]; simp only [ne_eq, not_true_eq_false, false_and, decide_false]
        exact beq_false_of_ne (tagOf_ne_sentinel _)
      · rw [hEqM, hEqT]
        have hNeS : tagOf msg0 ≠ SENTINEL_TAG := tagOf_ne_sentinel msg0
        by_cases hm0 : m.irq.base.regs a0 = 0#64
        · rw [hm0, BitVec.xor_zero, beq_self_eq_true]; simp [hNeS]
        · have hNeT : tagOf (msg0 ^^^ m.irq.base.regs a0) ≠ tagOf msg0 := by
            have h1 : BitVec.ult msg0 Isolation.P61 = true := hMsgLt
            have h2 : BitVec.ult (msg0 ^^^ m.irq.base.regs a0) Isolation.P61 = true := by rwa [← hEqM]
            exact Isolation.other_tag h1 h2 hm0
          rw [beq_false_of_ne hNeT]; simp [hm0]
    rw [hAuthEq] at hKind hA0
    subst hKind
    exact ⟨n, _, ho, hPost, hMb, (fun h => by cases h),
      fun _ => ⟨rfl, hA0, ho.post.2.2.2.2.1⟩⟩

/-- **Universal strict message authenticity from reset (`roundRobin_strict_authenticity_at`):**
    at ANY step `k` of ANY reset-clean round-robin run where Domain B traps on `SYS_IPC_VERIFY_MAC`,
    `roundRobin_strict_authenticity` holds with exact return step `k + 1 + n` (`0 < n ≤ 132`). -/
theorem roundRobin_strict_authenticity_at {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (k : Nat)
    (hB : RRRunning .B (afterClint k mem r0 smps))
    (hTrap : (afterClint (k + 1) mem r0 smps).irq.base.privMode = PRIV_M)
    (hEc : (afterClint (k + 1) mem r0 smps).irq.base.mcause = CAUSE_ECALL_U)
    (hA7 : (afterClint (k + 1) mem r0 smps).irq.base.regs a7 = SYS_IPC_VERIFY_MAC) :
    let m1 := afterClint (k + 1) mem r0 smps
    let msg := readU64 m1.irq.base.mem STAGE3_IPC_MSG_ADDR
    let tag := readU64 m1.irq.base.mem STAGE3_IPC_TAG_ADDR
    let mask := m1.irq.base.regs a0
    let cand := msg ^^^ mask
    ∃ n, 0 < n ∧ n ≤ 132 ∧
      RRRunning .B (afterClint (k + 1 + n) mem r0 smps) ∧
      (∀ a, inMailbox a = true → (afterClint (k + 1 + n) mem r0 smps).irq.base.mem a = m1.irq.base.mem a) ∧
      (BitVec.ult cand P61_BV = false →
        (afterClint (k + 1 + n) mem r0 smps).irq.base.regs a0 = -1#64 ∧
        (afterClint (k + 1 + n) mem r0 smps).irq.base.uartTx = m1.irq.base.uartTx) ∧
      (BitVec.ult cand P61_BV = true →
        let authentic := decide (tag ≠ SENTINEL_TAG ∧ mask = 0#64)
        (afterClint (k + 1 + n) mem r0 smps).irq.base.regs a0 = (if authentic then 1#64 else 0#64) ∧
        (afterClint (k + 1 + n) mem r0 smps).irq.base.uartTx = m1.irq.base.uartTx ++ (if authentic then textMac else textRej)) := by
  have hk : RR_BOOT_STEPS ≤ k :=
    Classical.byContradiction fun hlt =>
      absurd ((rr_boot_userA mem hRom r0 smps).2.2.2.2.2.2.2.2.2.1 k (Nat.lt_of_not_ge hlt) |>.1.symm.trans hB.1) (by decide)
  have hUb := rr_phase_of_running (rr_course hRom r0 smps k hk) hB
  have hNext : afterClint (k + 1) mem r0 smps = stepClint (smps k) (afterClint k mem r0 smps) := by
    rw [afterClint_add]; rfl
  have hTr1 : RRTrapState .B (afterClint (k + 1) mem r0 smps) := by
    rcases (rr_stepUser hUb (smps k)).1 with hu' | ht'
    · rw [← hNext] at hu'; exact absurd (hu'.priv.symm.trans hTrap) (by decide)
    · rwa [← hNext] at ht'
  obtain ⟨n, kind, ho, hUb', hMb, hGe, hLt⟩ := roundRobin_strict_authenticity (fun i => smps (k + 1 + i)) hTr1 hEc hA7
  rw [← afterClint_add] at hUb' hMb hGe hLt
  exact ⟨n, ho.pos, ho.bound, ⟨hUb'.priv, hUb'.satp⟩, hMb,
    fun h => ⟨(hGe h).2.1, (hGe h).2.2⟩, fun h => ⟨(hLt h).2.1, (hLt h).2.2⟩⟩

/-! ### Multi-switch confidentiality (`roundRobin_A_learns_nothing`, `roundRobin_B_learns_only_the_message`) -/

/-- Domain-`d` observable U-mode state equivalence across arbitrarily many interleaved `A ↔ B`
    switches: `pc`, all 32 GPRs (`x0..x31`), all bytes of `d.own`, all bytes of the IPC mailbox,
    and full `RRUserState d` (`satp`, PMP, `mstatus`, `mscratch = 0`, `mie = 0x80`, `privMode = PRIV_U`). -/
structure RRDomViewEq (d : Dom) (m1 m2 : ClintState) : Prop where
  user1 : RRUserState d m1
  user2 : RRUserState d m2
  pc    : m1.irq.base.pc = m2.irq.base.pc
  regs  : m1.irq.base.regs = m2.irq.base.regs
  own   : ∀ a, d.own a = true → m1.irq.base.mem a = m2.irq.base.mem a
  mb    : ∀ a, inMailbox a = true → m1.irq.base.mem a = m2.irq.base.mem a

/-- Minimal hidden region for a single U-mode step of domain `d`: hides everything outside
    `d.own`, `inRRKernelFixed`, and `inMailbox`. -/
private def rrStepHidden (d : Dom) (a : BitVec 64) : Bool :=
  !(d.own a || inRRKernelFixed a || inMailbox a)

private theorem rrDomViewEq_to_rrSame {d : Dom} {m1 m2 : ClintState} (h : RRDomViewEq d m1 m2) :
    RRSame (rrStepHidden d) m1.irq.base.uartTx m2.irq.base.uartTx m1 m2 := by
  have hMem : ∀ a, inDram a = true → rrStepHidden d a = false → m1.irq.base.mem a = m2.irq.base.mem a := by
    intro a _ hVis
    unfold rrStepHidden inRRKernelFixed at hVis
    simp only [Bool.not_eq_false', Bool.or_eq_true] at hVis
    rcases hVis with ((hOwn | ((hRom | hPt) | hVf)) | hMb)
    · exact h.own a hOwn
    · exact rrRomLoaded_bytes_eq h.user1.rom h.user2.rom hRom
    · rw [h.user1.pt a hPt, h.user2.pt a hPt]
    · rw [inVaultFixed_iff] at hVf
      rcases hVf with hCan | ⟨hLo, hHi⟩
      · have he : a = STAGE3_VAULT_CANARY_ADDR := BitVec.eq_of_toNat_eq hCan
        rw [he, h.user1.canary, h.user2.canary]
      · by_cases hK1 : a.toNat < 0x80001028
        · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001020 := ⟨_, rfl⟩
          have he : a = STAGE3_VAULT_K1_ADDR + BitVec.ofNat 64 j := by
            apply BitVec.eq_of_toNat_eq; unfold STAGE3_VAULT_K1_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [he]; exact byte_of_readU64_eq (h.user1.k1.trans h.user2.k1.symm) j (by omega)
        · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001028 := ⟨_, rfl⟩
          have he : a = STAGE3_VAULT_K2_ADDR + BitVec.ofNat 64 j := by
            apply BitVec.eq_of_toNat_eq; unfold STAGE3_VAULT_K2_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [he]; exact byte_of_readU64_eq (h.user1.k2.trans h.user2.k2.symm) j (by omega)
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

/-- Helper: once a domain `d` is parked (`EXITED_d = 1`), `d` NEVER runs in U-mode again! -/
private theorem rr_parked_never_runs {mem : BitVec 64 → BitVec 8}
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (d : Dom) {j0 : Nat}
    (hU0 : RRUserState d.other (afterClint j0 mem r0 smps))
    (hEx : readU64 (afterClint j0 mem r0 smps).irq.base.mem (exitedAddr d) = 1#64) :
    ∀ m, ¬ RRRunning d (afterClint (j0 + m) mem r0 smps) := by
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
    intro m; induction m with
    | zero => exact .inl ⟨hU0, hEx⟩
    | succ m ih =>
      have hNext : afterClint (j0 + (m + 1)) mem r0 smps = stepClint (smps (j0 + m)) (afterClint (j0 + m) mem r0 smps) := by
        rw [show j0 + (m + 1) = (j0 + m) + 1 by omega, afterClint_add]; rfl
      rcases ih with ⟨hUm, hExm⟩ | ⟨j, n, kind, ht, ho, hEnd, h1, h2⟩ | hHm
      · have hStep := rr_stepUser hUm (smps (j0 + m))
        have hEx' : readU64 (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.mem (exitedAddr d) = 1#64 := by
          rw [hNext]
          exact (readU64_slot_meta_eq (by cases d <;> decide) fun a ha =>
            hStep.2.1 a (data_disjoint_visible d.other (by unfold visibleToRRKernel; simp [ha]))).trans hExm
        rcases hStep.1 with hu' | ht'
        · rw [← hNext] at hu'; exact .inl ⟨hu', hEx'⟩
        · rw [← hNext] at ht'
          obtain ⟨n, kind, ho, hPost, hMti, hExit, hFault, hSend, hVer, hOther⟩ :=
            rr_trap_handles ht' (fun i => smps (j0 + (m + 1) + i))
          have hExNe0 : readU64 (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.mem (exitedAddr d.other.other) ≠ 0#64 := by
            rw [dom_other_other, hEx']; decide
          refine .inr (.inl ⟨j0 + (m + 1), n, kind, ht', ho, ?_, Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩)
          cases kind with
          | retSame rearmed _ =>
            rw [afterClint_add (j0 + (m + 1)) n]; refine ⟨hPost, ?_⟩
            have hP := ho.post; dsimp only at hP
            refine (readU64_slot_meta_eq (by cases d <;> decide) fun a ha => ?_).trans hEx'
            cases rearmed
            · exact (hP.2.2.2.2.2.2.2.2 rfl).2.2.1 a (inSchedMeta_disj_mb ha) (inSchedMeta_disj_ctx d.other ha)
            · rw [(hP.2.2.2.2.2.2.2.1 rfl).1]; exact writeCtx_outside _ d.other _ _ (inSchedMeta_disj_ctx d.other ha)
          | haltBoth _ => rw [afterClint_add (j0 + (m + 1)) n]; exact hPost
          | switchOther _ =>
            rcases ht'.cause with hC | hC
            · have h := hMti hC; simp only [hExNe0, ↓reduceIte] at h; cases h
            · by_cases hEc : (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.mcause = CAUSE_ECALL_U
              · by_cases hEx7 : (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.regs a7 = SYS_EXIT
                · have h := hExit hEc hEx7; simp only [hExNe0, ↓reduceIte] at h; cases h
                · by_cases hOwn : (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.regs a7 =
                    (if d.other = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC)
                  · cases d with
                    | B => have h := hSend rfl hEc hOwn; split at h <;> cases h.1
                    | A => have h := hVer rfl hEc hOwn; dsimp only at h; split at h <;> cases h.1
                  · cases (hOther hEc hEx7 hOwn).1
              · have h := hFault hC hEc; simp only [hExNe0, ↓reduceIte] at h; cases h
      · by_cases hlt : j0 + (m + 1) < j + n
        · exact .inr (.inl ⟨j, n, kind, ht, ho, hEnd, by omega, hlt⟩)
        · have heq : j0 + (m + 1) = j + n := by omega
          rw [heq]; cases kind with
          | retSame _ _ => exact .inl hEnd
          | switchOther _ => exact hEnd.elim
          | haltBoth _ => exact .inr (.inr hEnd)
      · have hStay : afterClint (j0 + (m + 1)) mem r0 smps = afterClint (j0 + m) mem r0 smps := by
          rw [hNext]; exact halted_step_stays hHm.halted hHm.mie (smps (j0 + m))
        rw [hStay]; exact .inr (.inr hHm)
  intro m hr
  rcases hInv m with ⟨hUo, _⟩ | ⟨j, n, _, _, ho, _, h1, h2⟩ | hHm
  · exact absurd (hUo.satp.symm.trans hr.2) (by cases d <;> decide)
  · have hm := (ho.mode (j0 + m - j) (by omega)).1
    rw [← afterClint_add, show j + (j0 + m - j) = j0 + m by omega] at hm
    exact absurd (hm.symm.trans hr.1) (by decide)
  · exact absurd (hHm.priv.symm.trans hr.1) (by decide)

/-- Helper: single-step lockstep advance of `RRDomViewEq d` from `(k1, k2)` to the next `RRRunning d`
    steps `(k1', k2')`, spanning either a single U-mode instruction, a returning ecall, or a full
    preemptive context switch `d → d.other → d` (with arbitrary, possibly unequal step counts for
    `d.other` in the two runs!). -/
private theorem rr_domViewEq_advance {mem1 mem2 : BitVec 64 → BitVec 8}
    (hRom1 : RRRomLoaded mem1) (hRom2 : RRRomLoaded mem2)
    (r0 r0' : BitVec 5 → BitVec 64) (smps1 smps2 : Nat → Sample) (d : Dom)
    {k1 k2 k1' k2' : Nat}
    (hk1 : RR_BOOT_STEPS ≤ k1) (hk2 : RR_BOOT_STEPS ≤ k2)
    (hEq : RRDomViewEq d (afterClint k1 mem1 r0 smps1) (afterClint k2 mem2 r0' smps2))
    (hTick : BitVec.ult (smps1 k1).tick (afterClint k1 mem1 r0 smps1).mtimecmp =
             BitVec.ult (smps2 k2).tick (afterClint k2 mem2 r0' smps2).mtimecmp)
    (hlt1 : k1 < k1') (hRun1 : RRRunning d (afterClint k1' mem1 r0 smps1))
    (hFirst1 : ∀ i, k1 < i → i < k1' → ¬ RRRunning d (afterClint i mem1 r0 smps1))
    (hlt2 : k2 < k2') (hRun2 : RRRunning d (afterClint k2' mem2 r0' smps2))
    (hFirst2 : ∀ i, k2 < i → i < k2' → ¬ RRRunning d (afterClint i mem2 r0' smps2))
    (hMbOnSwitch : d = .B → BitVec.ult (smps1 k1).tick (afterClint k1 mem1 r0 smps1).mtimecmp = false →
      ∀ a, inMailbox a = true →
        (afterClint k1' mem1 r0 smps1).irq.base.mem a = (afterClint k2' mem2 r0' smps2).irq.base.mem a) :
    RRDomViewEq d (afterClint k1' mem1 r0 smps1) (afterClint k2' mem2 r0' smps2) := by
  cases hT1 : BitVec.ult (smps1 k1).tick (afterClint k1 mem1 r0 smps1).mtimecmp with
  | false =>
    have hT2 : BitVec.ult (smps2 k2).tick (afterClint k2 mem2 r0' smps2).mtimecmp = false := hTick.symm.trans hT1
    obtain ⟨hU1', hPc1', hRegs1', _, hOwn1', hMb1'⟩ :=
      roundRobin_context_preserved hRom1 r0 smps1 d hk1 ⟨hEq.user1.priv, hEq.user1.satp⟩ hT1 hlt1 hRun1 hFirst1
    obtain ⟨hU2', hPc2', hRegs2', _, hOwn2', hMb2'⟩ :=
      roundRobin_context_preserved hRom2 r0' smps2 d hk2 ⟨hEq.user2.priv, hEq.user2.satp⟩ hT2 hlt2 hRun2 hFirst2
    exact {
      user1 := hU1', user2 := hU2'
      pc := by rw [hPc1', hPc2', hEq.pc]
      regs := funext fun r => by rw [hRegs1' r, hRegs2' r, hEq.regs]
      own := fun a ha => (hOwn1' a ha).trans ((hEq.own a ha).trans (hOwn2' a ha).symm)
      mb := fun a ha => by
        cases d with
        | A => exact (hMb1' rfl a ha).trans ((hEq.mb a ha).trans (hMb2' rfl a ha).symm)
        | B => exact hMbOnSwitch rfl hT1 a ha }
  | true =>
    have hSame0 := rrDomViewEq_to_rrSame hEq
    have hHid : ∀ a, d.own a = true → rrStepHidden d a = false := fun a ha => by
      unfold rrStepHidden; simp [ha]
    have hSame1 := rr_stepUserSame hHid hEq.user1 hEq.user2 hSame0 (smps1 k1) (smps2 k2) hTick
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
      have hEq1 : k1' = k1 + 1 :=
        Classical.byContradiction fun hne => hFirst1 (k1 + 1) (by omega) (by omega) ⟨hU1.priv, hU1.satp⟩
      have hEq2 : k2' = k2 + 1 :=
        Classical.byContradiction fun hne => hFirst2 (k2 + 1) (by omega) (by omega) ⟨hU2.priv, hU2.satp⟩
      subst hEq1; subst hEq2
      exact {
        user1 := hU1, user2 := hU2, pc := hSame1.pc, regs := hSame1.regs
        own := fun a ha => hSame1.mem a (own_inDram d ha) (hHid a ha)
        mb := fun a ha => hSame1.mem a (by
          rw [inMailbox_iff] at ha; show (0x80000000#64 ≤ a && a < 0x80010000#64) = true
          simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]; omega)
          (by unfold rrStepHidden; simp [ha]) }
    · have hTr2 : RRTrapState d (afterClint (k2 + 1) mem2 r0' smps2) := by
        rcases hSt2 with hu2 | htr2
        · exact absurd (hTr1.priv.symm.trans (hSame1.priv.trans hu2.priv)) (by decide)
        · exact htr2
      have hTrCsrs := hSame1.trapCsrs hTr1.priv
      obtain ⟨n1, kind1, ho1, hPost1, hMti1, hExit1, hFault1, hSend1, hVer1, hOther1⟩ :=
        rr_trap_handles hTr1 (fun i => smps1 (k1 + 1 + i))
      obtain ⟨n2, kind2, ho2, hPost2, hMti2, hExit2, hFault2, hSend2, hVer2, hOther2⟩ :=
        rr_trap_handles hTr2 (fun i => smps2 (k2 + 1 + i))
      have hNoRunMid1 : ∀ i, i < n1 → ¬ RRRunning d (afterClint (k1 + 1 + i) mem1 r0 smps1) := fun i hi hr => by
        have hm := (ho1.mode i hi).1; rw [← afterClint_add] at hm; exact absurd (hm.symm.trans hr.1) (by decide)
      have hNoRunMid2 : ∀ i, i < n2 → ¬ RRRunning d (afterClint (k2 + 1 + i) mem2 r0' smps2) := fun i hi hr => by
        have hm := (ho2.mode i hi).1; rw [← afterClint_add] at hm; exact absurd (hm.symm.trans hr.1) (by decide)
      have hLe1 : k1 + 1 + n1 ≤ k1' :=
        Classical.byContradiction fun hgt => hNoRunMid1 (k1' - (k1 + 1)) (by omega) (by rwa [show k1 + 1 + (k1' - (k1 + 1)) = k1' by omega])
      have hLe2 : k2 + 1 + n2 ≤ k2' :=
        Classical.byContradiction fun hgt => hNoRunMid2 (k2' - (k2 + 1)) (by omega) (by rwa [show k2 + 1 + (k2' - (k2 + 1)) = k2' by omega])
      have hNeMti1 : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.mcause ≠ CAUSE_MTI := by
        intro hC
        have hStep1 : (afterClint (k1 + 1) mem1 r0 smps1).irq.base =
            stepStage3 (afterClint k1 mem1 r0 smps1).irq.base := by
          rw [hN1, stepClint_of_none (rr_umode_clintAccess_none hEq.user1)]
          unfold stepIrq; rw [hEq.user1.running.1, rr_umode_taken hEq.user1, hT1]
          dsimp only; rw [rr_umode_irqAccess_none hEq.user1]; rfl
        have hUc : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.mcause ∈ userCauses := by
          rcases (rr_stepStage3_user hEq.user1).1 with hu | ⟨_, hUc⟩
          · exact absurd (hu.priv.symm.trans (hStep1.symm ▸ hTr1.priv)) (by decide)
          · rw [hStep1]; exact hUc
        rw [hC] at hUc; exact absurd hUc (by decide)
      -- Wait: if `kind1` is `.switchOther true` or `.haltBoth _`, `d` is parked and NEVER runs again -> contradicts `hRun1`!
      have hNotParked1 : ∀ parked, kind1 ≠ .switchOther parked := fun parked hK => by
        subst hK
        have hParkedTrue : parked = true := by
          rcases hTr1.cause with hC | hC
          · exact absurd hC hNeMti1
          · by_cases hEc : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.mcause = CAUSE_ECALL_U
            · by_cases hEx : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.regs a7 = SYS_EXIT
              · have h := hExit1 hEc hEx; split at h <;> cases h; rfl
              · by_cases hOwn : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.regs a7 = (if d = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC)
                · cases d with
                  | A => have h := hSend1 rfl hEc hOwn; split at h <;> cases h.1
                  | B => have h := hVer1 rfl hEc hOwn; dsimp only at h; split at h <;> cases h.1
                · cases (hOther1 hEc hEx hOwn).1
            · have h := hFault1 hC hEc; split at h <;> cases h; rfl
        subst hParkedTrue
        obtain ⟨hUo, hExD, _⟩ := hPost1
        rw [← afterClint_add] at hUo hExD
        have hNever := rr_parked_never_runs r0 smps1 d hUo hExD (k1' - (k1 + 1 + n1))
        rw [show k1 + 1 + n1 + (k1' - (k1 + 1 + n1)) = k1' by omega] at hNever
        exact hNever hRun1
      have hNotHalt1 : ∀ ce, kind1 ≠ .haltBoth ce := fun ce hK => by
        subst hK; rw [← afterClint_add] at hPost1
        have hStay : ∀ m, afterClint (k1 + 1 + n1 + m) mem1 r0 smps1 = afterClint (k1 + 1 + n1) mem1 r0 smps1 := fun m => by
          induction m with
          | zero => rfl
          | succ m ih => rw [show k1 + 1 + n1 + (m + 1) = (k1 + 1 + n1 + m) + 1 by omega, afterClint_add, ih]
                         exact halted_step_stays hPost1.halted hPost1.mie _
        have hEqH := hStay (k1' - (k1 + 1 + n1))
        rw [show k1 + 1 + n1 + (k1' - (k1 + 1 + n1)) = k1' by omega] at hEqH
        rw [hEqH] at hRun1; exact absurd (hPost1.priv.symm.trans hRun1.1) (by decide)
      have hEc1 : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.mcause = CAUSE_ECALL_U := by
        rcases hTr1.cause with hC | hC
        · exact absurd hC hNeMti1
        · exact Classical.byContradiction fun hNe => by
            have h := hFault1 hC hNe; split at h
            · exact hNotParked1 true h
            · exact hNotHalt1 false h
      have hNoExit1 : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.regs a7 ≠ SYS_EXIT := by
        intro hEx; have h := hExit1 hEc1 hEx; split at h
        · exact hNotParked1 true h
        · exact hNotHalt1 true h
      have hEc2 : (afterClint (k2 + 1) mem2 r0' smps2).irq.base.mcause = CAUSE_ECALL_U :=
        hTrCsrs.2.1.symm.trans hEc1
      have hNoExit2 : (afterClint (k2 + 1) mem2 r0' smps2).irq.base.regs a7 ≠ SYS_EXIT := by
        rw [← hSame1.regs]; exact hNoExit1
      have hOwn1 : ∀ a, d.own a = true → (afterClint (k1 + 1) mem1 r0 smps1).irq.base.mem a = (afterClint (k2 + 1) mem2 r0' smps2).irq.base.mem a :=
        fun a ha => hSame1.mem a (own_inDram d ha) (hHid a ha)
      have hMb1 : ∀ a, inMailbox a = true → (afterClint (k1 + 1) mem1 r0 smps1).irq.base.mem a = (afterClint (k2 + 1) mem2 r0' smps2).irq.base.mem a :=
        fun a ha => hSame1.mem a (by
          rw [inMailbox_iff] at ha; show (0x80000000#64 ≤ a && a < 0x80010000#64) = true
          simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]; omega)
          (by unfold rrStepHidden; simp [ha])
      have finishRet : ∀ (txt1 txt2 : List (BitVec 8)),
          kind1 = .retSame false txt1 → kind2 = .retSame false txt2 →
          (afterClint (k1 + 1 + n1) mem1 r0 smps1).irq.base.regs a0 =
          (afterClint (k2 + 1 + n2) mem2 r0' smps2).irq.base.regs a0 →
          (∀ a, inMailbox a = true →
            (afterClint (k1 + 1 + n1) mem1 r0 smps1).irq.base.mem a =
            (afterClint (k2 + 1 + n2) mem2 r0' smps2).irq.base.mem a) →
          RRDomViewEq d (afterClint k1' mem1 r0 smps1) (afterClint k2' mem2 r0' smps2) := by
        intro txt1 txt2 hk1Eq hk2Eq hA0Eq hMbEq
        subst hk1Eq; subst hk2Eq
        rw [← afterClint_add] at hPost1 hPost2
        have hEqK1 : k1' = k1 + 1 + n1 :=
          Classical.byContradiction fun hne => hFirst1 (k1 + 1 + n1) (by omega) (by omega) ⟨hPost1.priv, hPost1.satp⟩
        have hEqK2 : k2' = k2 + 1 + n2 :=
          Classical.byContradiction fun hne => hFirst2 (k2 + 1 + n2) (by omega) (by omega) ⟨hPost2.priv, hPost2.satp⟩
        subst hEqK1; subst hEqK2
        have hP1 := (ho1.post).2.2.2.2.2.2.2.2 rfl
        have hP2 := (ho2.post).2.2.2.2.2.2.2.2 rfl
        rw [← afterClint_add] at hP1 hP2
        exact {
          user1 := hPost1, user2 := hPost2
          pc := by rw [hP1.1, hP2.1, hTrCsrs.1]
          regs := funext fun r => by
            by_cases hr : r = a0
            · subst hr; exact hA0Eq
            · rw [hP1.2.1 r hr, hP2.2.1 r hr, hSame1.regs]
          own := fun a ha => by
            have hOut1 : (afterClint (k1 + 1 + n1) mem1 r0 smps1).irq.base.mem a = (afterClint (k1 + 1) mem1 r0 smps1).irq.base.mem a := by
              rw [afterClint_add (k1 + 1) n1]; exact ho1.outMem n1 (Nat.le_refl _) a (runWritable_disjoint_fixed d (by cases d <;> (first | exact .inl ha | exact .inr (.inl ha))))
            have hOut2 : (afterClint (k2 + 1 + n2) mem2 r0' smps2).irq.base.mem a = (afterClint (k2 + 1) mem2 r0' smps2).irq.base.mem a := by
              rw [afterClint_add (k2 + 1) n2]; exact ho2.outMem n2 (Nat.le_refl _) a (runWritable_disjoint_fixed d (by cases d <;> (first | exact .inl ha | exact .inr (.inl ha))))
            exact hOut1.trans ((hOwn1 a ha).trans hOut2.symm)
          mb := hMbEq }
      by_cases hOwn7 : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.regs a7 =
          (if d = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC)
      · have hOwn7' : (afterClint (k2 + 1) mem2 r0' smps2).irq.base.regs a7 =
            (if d = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC) := by
          rw [← hSame1.regs]; exact hOwn7
        cases d with
        | A =>
          have hS1 := hSend1 rfl hEc1 hOwn7
          have hS2 := hSend2 rfl hEc2 hOwn7'
          have hTagEq : readU64 (afterClint (k1 + 1) mem1 r0 smps1).irq.base.mem STAGE3_IPC_TAG_ADDR =
              readU64 (afterClint (k2 + 1) mem2 r0' smps2).irq.base.mem STAGE3_IPC_TAG_ADDR :=
            readU64_slot_mb_eq (by decide) hMb1
          have hA0In : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.regs a0 =
              (afterClint (k2 + 1) mem2 r0' smps2).irq.base.regs a0 := congrFun hSame1.regs a0
          rw [← hTagEq, ← hA0In] at hS2
          split at hS1
          · rename_i hCond
            split at hS2
            · rw [← afterClint_add] at hS1 hS2
              refine finishRet textIpc textIpc hS1.1 hS2.1 (hS1.2.1.trans hS2.2.1.symm) fun a ha => ?_
              have hMb := (inMailbox_iff a).mp ha
              by_cases hLo : a.toNat < 0x80001048
              · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001040 := ⟨_, rfl⟩
                have he : a = STAGE3_IPC_MSG_ADDR + BitVec.ofNat 64 j := by
                  apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                rw [he]; exact byte_of_readU64_eq (hS1.2.2.1.trans hS2.2.2.1.symm) j (by omega)
              · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001048 := ⟨_, rfl⟩
                have he : a = STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j := by
                  apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                rw [he]; exact byte_of_readU64_eq (hS1.2.2.2.trans hS2.2.2.2.symm) j (by omega)
            · exact absurd hCond ‹_›
          · rename_i hCond
            simp only [hCond, ↓reduceIte] at hS2
            rw [← afterClint_add] at hS1 hS2
            exact finishRet [] [] hS1.1 hS2.1 (hS1.2.1.trans hS2.2.1.symm) fun a ha =>
              (hS1.2.2 a ha).trans ((hMb1 a ha).trans (hS2.2.2 a ha).symm)
        | B =>
          have hV1 := hVer1 rfl hEc1 hOwn7
          have hV2 := hVer2 rfl hEc2 hOwn7'
          have hMsgEq : readU64 (afterClint (k1 + 1) mem1 r0 smps1).irq.base.mem STAGE3_IPC_MSG_ADDR =
              readU64 (afterClint (k2 + 1) mem2 r0' smps2).irq.base.mem STAGE3_IPC_MSG_ADDR :=
            readU64_slot_mb_eq (by decide) hMb1
          have hTagEq : readU64 (afterClint (k1 + 1) mem1 r0 smps1).irq.base.mem STAGE3_IPC_TAG_ADDR =
              readU64 (afterClint (k2 + 1) mem2 r0' smps2).irq.base.mem STAGE3_IPC_TAG_ADDR :=
            readU64_slot_mb_eq (by decide) hMb1
          have hA0In : (afterClint (k1 + 1) mem1 r0 smps1).irq.base.regs a0 =
              (afterClint (k2 + 1) mem2 r0' smps2).irq.base.regs a0 := congrFun hSame1.regs a0
          have hMbEnd : ∀ a, inMailbox a = true →
              (afterClint (k1 + 1 + n1) mem1 r0 smps1).irq.base.mem a =
              (afterClint (k2 + 1 + n2) mem2 r0' smps2).irq.base.mem a := fun a ha => by
            rw [afterClint_add (k1 + 1) n1, afterClint_add (k2 + 1) n2]
            exact (rr_outcome_domB_mb ho1 a ha).trans ((hMb1 a ha).trans (rr_outcome_domB_mb ho2 a ha).symm)
          dsimp only at hV1 hV2
          rw [← hMsgEq, ← hTagEq, ← hA0In] at hV2
          split at hV1
          · rename_i hCond
            simp only [hCond] at hV2; rw [← afterClint_add] at hV1 hV2
            exact finishRet [] [] hV1.1 hV2.1 (hV1.2.trans hV2.2.symm) hMbEnd
          · rename_i hCond
            simp only [hCond] at hV2; rw [← afterClint_add] at hV1 hV2
            exact finishRet _ _ hV1.1 hV2.1 (hV1.2.trans hV2.2.symm) hMbEnd
      · have hOwn7' : (afterClint (k2 + 1) mem2 r0' smps2).irq.base.regs a7 ≠
            (if d = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC) := by
          rw [← hSame1.regs]; exact hOwn7
        have hO1 := hOther1 hEc1 hNoExit1 hOwn7
        have hO2 := hOther2 hEc2 hNoExit2 hOwn7'
        rw [← afterClint_add] at hO1 hO2
        exact finishRet [] [] hO1.1 hO2.1 (hO1.2.1.trans hO2.2.1.symm) fun a ha =>
          (hO1.2.2 a ha).trans ((hMb1 a ha).trans (hO2.2.2 a ha).symm)

/-- **Flagship Multi-Switch Confidentiality for Domain A (`roundRobin_A_learns_nothing`):**
    for ANY two reset memories `mem1, mem2` (`RRRomLoaded`) agreeing ONLY on `Dom.A.own` (Domain B's
    RAM, unused DRAM, page tables, Vault, context slots, and initial GPRs `r0, r0'` are completely
    arbitrary!), and ANY sequence `s1, s2 : Nat → Nat` indexing Domain A's U-mode steps across
    ARBITRARILY MANY `A ↔ B` preemptive context switches (with arbitrary, possibly unequal Domain B
    run lengths between switches, and even if Domain B exits in one run and not the other!),
    provided timer-expiry alignment holds on Domain A's own user steps `i < N`:
    Domain A's entire observable state (`pc`, all 32 GPRs `x0..x31`, all bytes of `Dom.A.own`, and
    the IPC mailbox) is **bit-for-bit identical** at `(s1 N, s2 N)`. -/
theorem roundRobin_A_learns_nothing {mem1 mem2 : BitVec 64 → BitVec 8}
    (hRom1 : RRRomLoaded mem1) (hRom2 : RRRomLoaded mem2)
    (hA : ∀ a, Dom.A.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) (smps1 smps2 : Nat → Sample)
    (s1 s2 : Nat → Nat) (N : Nat)
    (h01 : s1 0 = RR_BOOT_STEPS) (h02 : s2 0 = RR_BOOT_STEPS)
    (hSeq1 : ∀ i, i < N → s1 i < s1 (i + 1) ∧ RRRunning .A (afterClint (s1 (i + 1)) mem1 r0 smps1) ∧
      (∀ t, s1 i < t → t < s1 (i + 1) → ¬ RRRunning .A (afterClint t mem1 r0 smps1)))
    (hSeq2 : ∀ i, i < N → s2 i < s2 (i + 1) ∧ RRRunning .A (afterClint (s2 (i + 1)) mem2 r0' smps2) ∧
      (∀ t, s2 i < t → t < s2 (i + 1) → ¬ RRRunning .A (afterClint t mem2 r0' smps2)))
    (hTicks : ∀ i, i < N →
      BitVec.ult (smps1 (s1 i)).tick (afterClint (s1 i) mem1 r0 smps1).mtimecmp =
      BitVec.ult (smps2 (s2 i)).tick (afterClint (s2 i) mem2 r0' smps2).mtimecmp) :
    RRDomViewEq .A (afterClint (s1 N) mem1 r0 smps1) (afterClint (s2 N) mem2 r0' smps2) := by
  have hGe : ∀ (M : Nat) (s : Nat → Nat), s 0 = RR_BOOT_STEPS → (∀ i, i < M → s i < s (i + 1)) →
      ∀ i, i ≤ M → RR_BOOT_STEPS ≤ s i := fun M s hs0 hInc i hi => by
    induction i with
    | zero => rw [hs0]; exact Nat.le_refl _
    | succ i ih => have := hInc i (by omega); have := ih (by omega); omega
  induction N with
  | zero =>
    rw [h01, h02]
    have hb1 := rr_boot_userA mem1 hRom1 r0 smps1
    have hb2 := rr_boot_userA mem2 hRom2 r0' smps2
    have hV1 := rrBootInitMem_vault_sched_ctx mem1
    have hV2 := rrBootInitMem_vault_sched_ctx mem2
    exact {
      user1 := hb1.1, user2 := hb2.1
      pc := hb1.2.1.trans hb2.2.1.symm
      regs := funext fun r => (hb1.2.2.1 r).trans (hb2.2.2.1 r).symm
      own := fun a ha => by
        rw [hb1.2.2.2.1, hb2.2.2.2.1, rrBootInitMem_outside mem1 (bootWritable_disjoint_fixed (.inl ha)),
            rrBootInitMem_outside mem2 (bootWritable_disjoint_fixed (.inl ha))]
        exact hA a ha
      mb := fun a ha => by
        rw [hb1.2.2.2.1, hb2.2.2.2.1]
        have hMb := (inMailbox_iff a).mp ha
        by_cases hLo : a.toNat < 0x80001048
        · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001040 := ⟨_, rfl⟩
          have he : a = STAGE3_IPC_MSG_ADDR + BitVec.ofNat 64 j := by
            apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [he]; exact byte_of_readU64_eq (hV1.2.2.2.1.trans hV2.2.2.2.1.symm) j (by omega)
        · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001048 := ⟨_, rfl⟩
          have he : a = STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j := by
            apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [he]; exact byte_of_readU64_eq (hV1.2.2.2.2.1.trans hV2.2.2.2.2.1.symm) j (by omega) }
  | succ N ih =>
    have hPrev := ih (fun i hi => hSeq1 i (by omega)) (fun i hi => hSeq2 i (by omega)) (fun i hi => hTicks i (by omega))
    have hS1 := hSeq1 N (Nat.lt_succ_self N)
    have hS2 := hSeq2 N (Nat.lt_succ_self N)
    have hGe1 := hGe (N + 1) s1 h01 (fun i hi => (hSeq1 i hi).1) N (Nat.le_succ N)
    have hGe2 := hGe (N + 1) s2 h02 (fun i hi => (hSeq2 i hi).1) N (Nat.le_succ N)
    exact rr_domViewEq_advance hRom1 hRom2 r0 r0' smps1 smps2 .A hGe1 hGe2 hPrev (hTicks N (Nat.lt_succ_self N))
      hS1.1 hS1.2.1 hS1.2.2 hS2.1 hS2.2.1 hS2.2.2 (fun h => by cases h)

/-- **Flagship Multi-Switch Confidentiality for Domain B (`roundRobin_B_learns_only_the_message`):**
    for ANY two reset memories `mem1, mem2` (`RRRomLoaded`) agreeing ONLY on `Dom.B.own` (Domain A's
    code/data, unused DRAM, page tables, Vault, context slots, and initial GPRs `r0, r0'` are
    completely arbitrary!), and ANY sequence `s1, s2 : Nat → Nat` indexing Domain B's U-mode steps
    from Domain B's first entry across ARBITRARILY MANY `B ↔ A` context switches, provided:
    1. timer-expiry alignment holds on Domain B's own user steps `i < N`, and
    2. the delivered mailbox `(msg, tag)` agrees at Domain B's first entry (`i = 0`) and on each
       resume after a timer switch-out (when Domain A could have performed its single write-once send),
    Domain B's entire observable state (`pc`, all 32 GPRs `x0..x31`, all bytes of `Dom.B.own`, and
    the IPC mailbox) is **bit-for-bit identical** at `(s1 N, s2 N)`. -/
theorem roundRobin_B_learns_only_the_message {mem1 mem2 : BitVec 64 → BitVec 8}
    (hRom1 : RRRomLoaded mem1) (hRom2 : RRRomLoaded mem2)
    (hB : ∀ a, Dom.B.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) (smps1 smps2 : Nat → Sample)
    (s1 s2 : Nat → Nat) (N : Nat)
    (hStart1 : RRRunning .B (afterClint (s1 0) mem1 r0 smps1) ∧
      ∀ t, t < s1 0 → ¬ RRRunning .B (afterClint t mem1 r0 smps1))
    (hStart2 : RRRunning .B (afterClint (s2 0) mem2 r0' smps2) ∧
      ∀ t, t < s2 0 → ¬ RRRunning .B (afterClint t mem2 r0' smps2))
    (hSeq1 : ∀ i, i < N → s1 i < s1 (i + 1) ∧ RRRunning .B (afterClint (s1 (i + 1)) mem1 r0 smps1) ∧
      (∀ t, s1 i < t → t < s1 (i + 1) → ¬ RRRunning .B (afterClint t mem1 r0 smps1)))
    (hSeq2 : ∀ i, i < N → s2 i < s2 (i + 1) ∧ RRRunning .B (afterClint (s2 (i + 1)) mem2 r0' smps2) ∧
      (∀ t, s2 i < t → t < s2 (i + 1) → ¬ RRRunning .B (afterClint t mem2 r0' smps2)))
    (hTicks : ∀ i, i < N →
      BitVec.ult (smps1 (s1 i)).tick (afterClint (s1 i) mem1 r0 smps1).mtimecmp =
      BitVec.ult (smps2 (s2 i)).tick (afterClint (s2 i) mem2 r0' smps2).mtimecmp)
    (hMb0 : readU64 (afterClint (s1 0) mem1 r0 smps1).irq.base.mem STAGE3_IPC_MSG_ADDR =
            readU64 (afterClint (s2 0) mem2 r0' smps2).irq.base.mem STAGE3_IPC_MSG_ADDR ∧
            readU64 (afterClint (s1 0) mem1 r0 smps1).irq.base.mem STAGE3_IPC_TAG_ADDR =
            readU64 (afterClint (s2 0) mem2 r0' smps2).irq.base.mem STAGE3_IPC_TAG_ADDR)
    (hMbResume : ∀ i, i < N →
      BitVec.ult (smps1 (s1 i)).tick (afterClint (s1 i) mem1 r0 smps1).mtimecmp = false →
      readU64 (afterClint (s1 (i + 1)) mem1 r0 smps1).irq.base.mem STAGE3_IPC_MSG_ADDR =
      readU64 (afterClint (s2 (i + 1)) mem2 r0' smps2).irq.base.mem STAGE3_IPC_MSG_ADDR ∧
      readU64 (afterClint (s1 (i + 1)) mem1 r0 smps1).irq.base.mem STAGE3_IPC_TAG_ADDR =
      readU64 (afterClint (s2 (i + 1)) mem2 r0' smps2).irq.base.mem STAGE3_IPC_TAG_ADDR) :
    RRDomViewEq .B (afterClint (s1 N) mem1 r0 smps1) (afterClint (s2 N) mem2 r0' smps2) := by
  have hMbOfSlots : ∀ {m1 m2 : BitVec 64 → BitVec 8},
      readU64 m1 STAGE3_IPC_MSG_ADDR = readU64 m2 STAGE3_IPC_MSG_ADDR →
      readU64 m1 STAGE3_IPC_TAG_ADDR = readU64 m2 STAGE3_IPC_TAG_ADDR →
      ∀ a, inMailbox a = true → m1 a = m2 a := fun hM hT a ha => by
    have hMb := (inMailbox_iff a).mp ha
    by_cases hLo : a.toNat < 0x80001048
    · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001040 := ⟨_, rfl⟩
      have he : a = STAGE3_IPC_MSG_ADDR + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [he]; exact byte_of_readU64_eq hM j (by omega)
    · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001048 := ⟨_, rfl⟩
      have he : a = STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [he]; exact byte_of_readU64_eq hT j (by omega)
  have hBootGe : ∀ {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem) (r : BitVec 5 → BitVec 64) (sm : Nat → Sample) {t : Nat},
      RRRunning .B (afterClint t mem r sm) → RR_BOOT_STEPS ≤ t := fun {mem} hRom r sm {_t} hr =>
    Classical.byContradiction fun hlt =>
      absurd ((rr_boot_userA mem hRom r sm).2.2.2.2.2.2.2.2.2.1 _ (Nat.lt_of_not_ge hlt) |>.1.symm.trans hr.1) (by decide)
  have hGe1_0 := hBootGe hRom1 r0 smps1 hStart1.1
  have hGe2_0 := hBootGe hRom2 r0' smps2 hStart2.1
  have hGe : ∀ (M : Nat) (s : Nat → Nat), RR_BOOT_STEPS ≤ s 0 → (∀ i, i < M → s i < s (i + 1)) →
      ∀ i, i ≤ M → RR_BOOT_STEPS ≤ s i := fun M s hs0 hInc i hi => by
    induction i with
    | zero => exact hs0
    | succ i ih => have := hInc i (by omega); have := ih (by omega); omega
  induction N with
  | zero =>
    have hb1 := rr_boot_userA mem1 hRom1 r0 smps1
    have hb2 := rr_boot_userA mem2 hRom2 r0' smps2
    have hV1 := rrBootInitMem_vault_sched_ctx mem1
    have hV2 := rrBootInitMem_vault_sched_ctx mem2
    obtain ⟨hMemW1, hStW1⟩ := rr_while_not_other r0 smps1 .A hb1.1 hGe1_0 (fun i _ h2 => hStart1.2 i h2)
    obtain ⟨hMemW2, hStW2⟩ := rr_while_not_other r0' smps2 .A hb2.1 hGe2_0 (fun i _ h2 => hStart2.2 i h2)
    obtain ⟨hUb1, hPc1, hReg1⟩ :
        RRUserState .B (afterClint (s1 0) mem1 r0 smps1) ∧
        (afterClint (s1 0) mem1 r0 smps1).irq.base.pc = legalEpc (ctxPc (afterClint RR_BOOT_STEPS mem1 r0 smps1).irq.base.mem .B) ∧
        (∀ reg, (afterClint (s1 0) mem1 r0 smps1).irq.base.regs reg = ctxReg (afterClint RR_BOOT_STEPS mem1 r0 smps1).irq.base.mem .B reg) := by
      rcases hStW1 with ⟨hu, _⟩ | ⟨j, n, _, _, ho, _, _, _, h1, h2⟩ | ⟨hh, _⟩ | ⟨hb, hpc, hreg, _⟩
      · exact absurd (hu.satp.symm.trans hStart1.1.2) (by decide)
      · have hm := (ho.mode (s1 0 - j) (by omega)).1; rw [← afterClint_add, show j + (s1 0 - j) = s1 0 by omega] at hm
        exact absurd (hm.symm.trans hStart1.1.1) (by decide)
      · exact absurd (hh.priv.symm.trans hStart1.1.1) (by decide)
      · exact ⟨hb, hpc, hreg⟩
    obtain ⟨hUb2, hPc2, hReg2⟩ :
        RRUserState .B (afterClint (s2 0) mem2 r0' smps2) ∧
        (afterClint (s2 0) mem2 r0' smps2).irq.base.pc = legalEpc (ctxPc (afterClint RR_BOOT_STEPS mem2 r0' smps2).irq.base.mem .B) ∧
        (∀ reg, (afterClint (s2 0) mem2 r0' smps2).irq.base.regs reg = ctxReg (afterClint RR_BOOT_STEPS mem2 r0' smps2).irq.base.mem .B reg) := by
      rcases hStW2 with ⟨hu, _⟩ | ⟨j, n, _, _, ho, _, _, _, h1, h2⟩ | ⟨hh, _⟩ | ⟨hb, hpc, hreg, _⟩
      · exact absurd (hu.satp.symm.trans hStart2.1.2) (by decide)
      · have hm := (ho.mode (s2 0 - j) (by omega)).1; rw [← afterClint_add, show j + (s2 0 - j) = s2 0 by omega] at hm
        exact absurd (hm.symm.trans hStart2.1.1) (by decide)
      · exact absurd (hh.priv.symm.trans hStart2.1.1) (by decide)
      · exact ⟨hb, hpc, hreg⟩
    exact {
      user1 := hUb1, user2 := hUb2
      pc := by rw [hPc1, hPc2, hb1.2.2.2.1, hb2.2.2.2.1, hV1.2.2.2.2.2.2.2.2.2.2.1, hV2.2.2.2.2.2.2.2.2.2.2.1]
      regs := funext fun r => by rw [hReg1 r, hReg2 r, hb1.2.2.2.1, hb2.2.2.2.1, hV1.2.2.2.2.2.2.2.2.2.2.2 .B r, hV2.2.2.2.2.2.2.2.2.2.2.2 .B r]
      own := fun a ha => by
        rw [hMemW1 a (.inl ha), hMemW2 a (.inl ha), hb1.2.2.2.1, hb2.2.2.2.1,
            rrBootInitMem_outside mem1 (bootWritable_disjoint_fixed (.inr (.inl ha))),
            rrBootInitMem_outside mem2 (bootWritable_disjoint_fixed (.inr (.inl ha)))]
        exact hB a ha
      mb := hMbOfSlots hMb0.1 hMb0.2 }
  | succ N ih =>
    have hPrev := ih (fun i hi => hSeq1 i (by omega)) (fun i hi => hSeq2 i (by omega))
      (fun i hi => hTicks i (by omega)) (fun i hi => hMbResume i (by omega))
    have hS1 := hSeq1 N (Nat.lt_succ_self N)
    have hS2 := hSeq2 N (Nat.lt_succ_self N)
    have hGe1 := hGe (N + 1) s1 hGe1_0 (fun i hi => (hSeq1 i hi).1) N (Nat.le_succ N)
    have hGe2 := hGe (N + 1) s2 hGe2_0 (fun i hi => (hSeq2 i hi).1) N (Nat.le_succ N)
    exact rr_domViewEq_advance hRom1 hRom2 r0 r0' smps1 smps2 .B hGe1 hGe2 hPrev (hTicks N (Nat.lt_succ_self N))
      hS1.1 hS1.2.1 hS1.2.2 hS2.1 hS2.2.1 hS2.2.2 (fun _ hT => hMbOfSlots (hMbResume N (Nat.lt_succ_self N) hT).1 (hMbResume N (Nat.lt_succ_self N) hT).2)

/-! ### Bidirectional starvation defense (`roundRobin_a_loops_b_still_runs` & `roundRobin_b_loops_a_still_runs`) -/

private theorem rr_sched_le_75 {t : Nat → Nat} (ht0 : t 0 = 0)
    (hstep : ∀ k, t k < t (k + 1) ∧ t (k + 1) ≤ t k + 75) (k : Nat) : t k ≤ 75 * k := by
  induction k with
  | zero => simp [ht0]
  | succ k ih => have := (hstep k).2; omega

private theorem rr_sched_ge_add {t : Nat → Nat}
    (hstep : ∀ k, t k < t (k + 1) ∧ t (k + 1) ≤ t k + 75) (a d : Nat) : t a + d ≤ t (a + d) := by
  induction d with
  | zero => simp
  | succ d ih => have := (hstep (a + d)).1; rw [show a + (d + 1) = (a + d) + 1 by omega]; omega

private theorem rr_sched_le_add {t : Nat → Nat}
    (hstep : ∀ k, t k < t (k + 1) ∧ t (k + 1) ≤ t k + 75) (a d : Nat) : t (a + d) ≤ t a + 75 * d := by
  induction d with
  | zero => simp
  | succ d ih => have := (hstep (a + d)).2; rw [show a + (d + 1) = (a + d) + 1 by omega]; omega

/-- Under any `ValidSchedule`, once `k ≥ a + 8192` (with `75 * k + 8192 < 2^64`), the CLINT timer
    armed at step `a` with `RR_QUANTUM = 8192` has expired. -/
theorem rr_validSchedule_expired {smps : Nat → Sample} (hS : ValidSchedule smps) {a k : Nat}
    (h1 : a + 8192 ≤ k) (h2 : 75 * k + 8192 < 2 ^ 64) :
    BitVec.ult (smps k).tick ((smps a).tick + RR_QUANTUM) = false := by
  obtain ⟨t, ht0, hstep, htick⟩ := hS
  have hLeK := rr_sched_le_75 ht0 hstep k
  have hLeA := rr_sched_le_75 ht0 hstep a
  have hGe : t a + 8192 ≤ t k := by
    have := rr_sched_ge_add hstep a (k - a)
    rw [show a + (k - a) = k by omega] at this; omega
  rw [htick k, htick a]
  unfold BitVec.ult RR_QUANTUM
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]
  have hMod1 : t k % 2 ^ 64 = t k := Nat.mod_eq_of_lt (by omega)
  have hMod2 : t a % 2 ^ 64 = t a := Nat.mod_eq_of_lt (by omega)
  rw [hMod1, hMod2, Nat.mod_eq_of_lt (by omega)]; omega

/-- Under any `ValidSchedule`, while `a ≤ k` and `75 * (k - a) < 8192`, the CLINT timer armed at
    step `a` with `RR_QUANTUM = 8192` has NOT expired yet. -/
theorem rr_validSchedule_fresh {smps : Nat → Sample} (hS : ValidSchedule smps) {a k : Nat}
    (h1 : a ≤ k) (h2 : 75 * (k - a) < 8192) (h3 : 75 * k + 8192 < 2 ^ 64) :
    BitVec.ult (smps k).tick ((smps a).tick + RR_QUANTUM) = true := by
  obtain ⟨t, ht0, hstep, htick⟩ := hS
  have hLeK := rr_sched_le_75 ht0 hstep k
  have hLeA := rr_sched_le_75 ht0 hstep a
  have hDiff : t k ≤ t a + 75 * (k - a) := by
    have := rr_sched_le_add hstep a (k - a)
    rwa [show a + (k - a) = k by omega] at this
  rw [htick k, htick a]
  unfold BitVec.ult RR_QUANTUM
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_true_eq]
  have hMod1 : t k % 2 ^ 64 = t k := Nat.mod_eq_of_lt (by omega)
  have hMod2 : t a % 2 ^ 64 = t a := Nat.mod_eq_of_lt (by omega)
  rw [hMod1, hMod2, Nat.mod_eq_of_lt (by omega)]; omega

/-- **Universal bidirectional bounded-time anti-starvation (`roundRobin_other_always_runs`):**
    whenever Domain `d` is running at step `j0` with `mtimecmp = (smps arm).tick + RR_QUANTUM`
    (`arm ≤ j0`) and `EXITED_{d.other} = 0`, under EVERY `ValidSchedule smps` and ANY untrusted code
    in Domain `d` (including an infinite loop, ecall flood, or fault), Domain `d.other` is
    GUARANTEED to enter U-mode (`RRUserState d.other`) at some step `j` with
    `j0 < j ≤ max j0 (arm + 8192) + 265`! -/
theorem roundRobin_other_always_runs {mem : BitVec 64 → BitVec 8}
    (r0 : BitVec 5 → BitVec 64) {smps : Nat → Sample} (hS : ValidSchedule smps)
    (d : Dom) {j0 arm : Nat}
    (hU0 : RRUserState d (afterClint j0 mem r0 smps))
    (hCmp0 : (afterClint j0 mem r0 smps).mtimecmp = (smps arm).tick + RR_QUANTUM)
    (hExO0 : readU64 (afterClint j0 mem r0 smps).irq.base.mem (exitedAddr d.other) = 0#64)
    (hBound : 75 * (max j0 (arm + 8192) + 265) + 8192 < 2 ^ 64) :
    ∃ j, j0 < j ∧ j ≤ max j0 (arm + 8192) + 265 ∧
      RRUserState d.other (afterClint j mem r0 smps) ∧
      (∃ arm', arm' < j ∧ (afterClint j mem r0 smps).mtimecmp = (smps arm').tick + RR_QUANTUM) := by
  -- Track `mtimecmp` and `exOther = 0` while `d` stays running without switching to `d.other`
  let cmp0 := (smps arm).tick + RR_QUANTUM
  have hTrack : ∀ m,
      (∃ j, j0 < j ∧ j ≤ j0 + m ∧ RRUserState d.other (afterClint j mem r0 smps) ∧
        (∃ arm', arm' < j ∧ (afterClint j mem r0 smps).mtimecmp = (smps arm').tick + RR_QUANTUM)) ∨
      (RRUserState d (afterClint (j0 + m) mem r0 smps) ∧
        (afterClint (j0 + m) mem r0 smps).mtimecmp = cmp0 ∧
        readU64 (afterClint (j0 + m) mem r0 smps).irq.base.mem (exitedAddr d.other) = 0#64) ∨
      (∃ j n kind, RRTrapState d (afterClint j mem r0 smps) ∧
        RROutcome d (afterClint j mem r0 smps) n (fun i => smps (j + i)) kind ∧
        (match kind with
         | .retSame false _ => RRUserState d (afterClint (j + n) mem r0 smps) ∧
             (afterClint (j + n) mem r0 smps).mtimecmp = cmp0 ∧
             readU64 (afterClint (j + n) mem r0 smps).irq.base.mem (exitedAddr d.other) = 0#64
         | .retSame true _ => False
         | .switchOther _ => RRUserState d.other (afterClint (j + n) mem r0 smps) ∧
             (∃ arm', arm' < j + n ∧ (afterClint (j + n) mem r0 smps).mtimecmp = (smps arm').tick + RR_QUANTUM)
         | .haltBoth _ => False) ∧
        j0 < j ∧ j ≤ j0 + m ∧ j0 + m < j + n) := by
    intro m; induction m with
    | zero => exact .inr (.inl ⟨hU0, hCmp0, hExO0⟩)
    | succ m ih =>
      rcases ih with ⟨j, h1, h2, hUo, hA⟩ | ⟨hUm, hCm, hExm⟩ | ⟨j, n, kind, ht, ho, hEnd, hj0, h1, h2⟩
      · exact .inl ⟨j, h1, by omega, hUo, hA⟩
      · have hNext : afterClint (j0 + (m + 1)) mem r0 smps = stepClint (smps (j0 + m)) (afterClint (j0 + m) mem r0 smps) := by
          rw [show j0 + (m + 1) = (j0 + m) + 1 by omega, afterClint_add]; rfl
        have hStep := rr_stepUser hUm (smps (j0 + m))
        have hCmp' : (afterClint (j0 + (m + 1)) mem r0 smps).mtimecmp = cmp0 := by
          rw [hNext]; exact hStep.2.2.2.1.trans hCm
        have hEx' : readU64 (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.mem (exitedAddr d.other) = 0#64 := by
          rw [hNext]
          exact (readU64_slot_meta_eq (by cases d <;> decide) fun a ha =>
            hStep.2.1 a (data_disjoint_visible d (by unfold visibleToRRKernel; simp [ha]))).trans hExm
        rcases hStep.1 with hu' | ht'
        · rw [← hNext] at hu'; exact .inr (.inl ⟨hu', hCmp', hEx'⟩)
        · rw [← hNext] at ht'
          obtain ⟨n, kind, ho, hPost, hMti, hExit, hFault, hSend, hVer, hOther⟩ :=
            rr_trap_handles ht' (fun i => smps (j0 + (m + 1) + i))
          refine .inr (.inr ⟨j0 + (m + 1), n, kind, ht', ho, ?_, by omega, Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩)
          cases kind with
          | retSame rearmed _ =>
            cases rearmed with
            | false =>
              rw [afterClint_add (j0 + (m + 1)) n]
              have hP := ho.post; dsimp only at hP
              refine ⟨hPost, hP.2.2.2.2.2.2.1.trans hCmp', ?_⟩
              exact (readU64_slot_meta_eq (by cases d <;> decide) fun a ha =>
                (hP.2.2.2.2.2.2.2.2 rfl).2.2.1 a (inSchedMeta_disj_mb ha) (inSchedMeta_disj_ctx d ha)).trans hEx'
            | true =>
              rcases ht'.cause with hC | hC
              · have h := hMti hC; simp only [hEx', ↓reduceIte] at h; cases h
              · by_cases hEc : (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.mcause = CAUSE_ECALL_U
                · by_cases hEx7 : (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.regs a7 = SYS_EXIT
                  · have h := hExit hEc hEx7; simp only [hEx', ↓reduceIte] at h; cases h
                  · by_cases hOwn : (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.regs a7 =
                      (if d = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC)
                    · cases d with
                      | A => have h := hSend rfl hEc hOwn; split at h <;> cases h.1
                      | B => have h := hVer rfl hEc hOwn; dsimp only at h; split at h <;> cases h.1
                    · cases (hOther hEc hEx7 hOwn).1
                · have h := hFault hC hEc; simp only [hEx', ↓reduceIte] at h; cases h
          | switchOther _ =>
            rw [afterClint_add (j0 + (m + 1)) n]
            have hP := ho.post; dsimp only at hP
            refine ⟨hPost.1, j0 + (m + 1) + (n - 39), by have := ho.pos; omega, ?_⟩
            rw [hP.2.2.2.2.2.2.2.2.2.2.2, ht'.offset, BitVec.add_zero]
          | haltBoth _ =>
            rcases ht'.cause with hC | hC
            · have h := hMti hC; simp only [hEx', ↓reduceIte] at h; cases h
            · by_cases hEc : (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.mcause = CAUSE_ECALL_U
              · by_cases hEx7 : (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.regs a7 = SYS_EXIT
                · have h := hExit hEc hEx7; simp only [hEx', ↓reduceIte] at h; cases h
                · by_cases hOwn : (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.regs a7 =
                    (if d = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC)
                  · cases d with
                    | A => have h := hSend rfl hEc hOwn; split at h <;> cases h.1
                    | B => have h := hVer rfl hEc hOwn; dsimp only at h; split at h <;> cases h.1
                  · cases (hOther hEc hEx7 hOwn).1
              · have h := hFault hC hEc; simp only [hEx', ↓reduceIte] at h; cases h
      · by_cases hlt : j0 + (m + 1) < j + n
        · exact .inr (.inr ⟨j, n, kind, ht, ho, hEnd, hj0, by omega, hlt⟩)
        · have heq : j0 + (m + 1) = j + n := by omega
          rw [heq]; cases kind with
          | retSame rearmed _ => cases rearmed with
            | false => exact .inr (.inl hEnd)
            | true => exact hEnd.elim
          | switchOther _ => exact .inl ⟨j + n, by omega, by omega, hEnd.1, hEnd.2⟩
          | haltBoth _ => exact hEnd.elim
  let kExp := max j0 (arm + 8192)
  have hFire : ∀ t, kExp ≤ t → t ≤ kExp + 132 →
      RRUserState d (afterClint t mem r0 smps) →
      (afterClint t mem r0 smps).mtimecmp = cmp0 →
      readU64 (afterClint t mem r0 smps).irq.base.mem (exitedAddr d.other) = 0#64 →
      ∃ j, j0 < j ∧ j ≤ kExp + 265 ∧ RRUserState d.other (afterClint j mem r0 smps) ∧
        (∃ arm', arm' < j ∧ (afterClint j mem r0 smps).mtimecmp = (smps arm').tick + RR_QUANTUM) := by
    intro t ht1 ht2 hUt hCt hExt
    have hExp : BitVec.ult (smps t).tick (afterClint t mem r0 smps).mtimecmp = false := by
      rw [hCt]; exact rr_validSchedule_expired hS (by omega) (by omega)
    have hStep := (rr_stepUser hUt (smps t)).2.2.2.2 hExp
    have hN : afterClint (t + 1) mem r0 smps = stepClint (smps t) (afterClint t mem r0 smps) := by
      rw [afterClint_add]; rfl
    obtain ⟨ht1', hCause1, _, _, hMem1⟩ := hStep
    rw [← hN] at ht1' hCause1 hMem1
    obtain ⟨n, kind, ho, hPost, hMti, _⟩ := rr_trap_handles ht1' (fun i => smps (t + 1 + i))
    have hEx1 : readU64 (afterClint (t + 1) mem r0 smps).irq.base.mem (exitedAddr d.other) = 0#64 := by
      rw [hMem1]; exact hExt
    have hK := hMti hCause1; simp only [hEx1, ↓reduceIte] at hK; subst hK
    have hP := ho.post; dsimp only at hP
    rw [← afterClint_add] at hPost
    refine ⟨t + 1 + n, by omega, by have := ho.bound; omega, hPost.1, t + 1 + (n - 39), by have := ho.pos; omega, ?_⟩
    rw [afterClint_add, hP.2.2.2.2.2.2.2.2.2.2.2, ht1'.offset, BitVec.add_zero]
  rcases hTrack (kExp - j0) with ⟨j, h1, h2, hUo, hA⟩ | ⟨hUk, hCk, hExk⟩ | ⟨j, n, kind, ht, ho, hEnd, hj0, h1, h2⟩
  · exact ⟨j, h1, by omega, hUo, hA⟩
  · rw [show j0 + (kExp - j0) = kExp by omega] at hUk hCk hExk
    exact hFire kExp (Nat.le_refl _) (by omega) hUk hCk hExk
  · rw [show j0 + (kExp - j0) = kExp by omega] at h1 h2
    cases kind with
    | switchOther _ => exact ⟨j + n, by omega, by have := ho.bound; omega, hEnd.1, hEnd.2⟩
    | haltBoth _ => exact hEnd.elim
    | retSame rearmed _ => cases rearmed with
      | true => exact hEnd.elim
      | false => exact hFire (j + n) (by omega) (by have := ho.bound; omega) hEnd.1 hEnd.2.1 hEnd.2.2

/-- **Flagship Starvation Defense A → B (`roundRobin_a_loops_b_still_runs`):**
    for EVERY reset memory (`RRRomLoaded mem`, including ANY infinite loop or fault in Domain A!),
    EVERY initial GPRs `r0`, and EVERY `ValidSchedule smps`, Domain B is GUARANTEED to begin
    executing in U-mode at some step `jB` with `RR_BOOT_STEPS < jB ≤ 17964`. -/
theorem roundRobin_a_loops_b_still_runs {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) {smps : Nat → Sample} (hS : ValidSchedule smps) :
    ∃ jB, RR_BOOT_STEPS < jB ∧ jB ≤ 17964 ∧
      RRUserState .B (afterClint jB mem r0 smps) ∧
      (∃ armB, armB < jB ∧ (afterClint jB mem r0 smps).mtimecmp = (smps armB).tick + RR_QUANTUM) := by
  have hb := rr_boot_userA mem hRom r0 smps
  have hExB0 : readU64 (afterClint RR_BOOT_STEPS mem r0 smps).irq.base.mem (exitedAddr Dom.A.other) = 0#64 := by
    rw [hb.2.2.2.1]; exact (rrBootInitMem_vault_sched_ctx mem).2.2.2.2.2.2.2.1
  obtain ⟨jB, h1, h2, hUb, hArm⟩ := roundRobin_other_always_runs r0 hS .A hb.1 hb.2.2.2.2.2.2.2.2.1 hExB0 (by decide)
  exact ⟨jB, h1, by unfold RR_BOOT_STEPS RR_BOOT_ARM_STEP at h2; omega, hUb, hArm⟩

/-- **Flagship Starvation Defense B → A (`roundRobin_b_loops_a_still_runs`):**
    whenever Domain B is running at step `jB` with a freshly armed quantum (`armB ≤ jB`,
    `mtimecmp = (smps armB).tick + RR_QUANTUM`) while Domain A has not exited (`EXITED_A = 0`),
    for EVERY untrusted Domain B program (including ANY infinite loop, ecall flood, or fault!) and
    EVERY `ValidSchedule smps`, Domain A is GUARANTEED to resume executing in U-mode at some step
    `jA` with `jB < jA ≤ max jB (armB + 8192) + 265`. -/
theorem roundRobin_b_loops_a_still_runs {mem : BitVec 64 → BitVec 8}
    (r0 : BitVec 5 → BitVec 64) {smps : Nat → Sample} (hS : ValidSchedule smps)
    {jB armB : Nat}
    (hUb : RRUserState .B (afterClint jB mem r0 smps))
    (hCmp : (afterClint jB mem r0 smps).mtimecmp = (smps armB).tick + RR_QUANTUM)
    (hExA0 : readU64 (afterClint jB mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64)
    (hBound : 75 * (max jB (armB + 8192) + 265) + 8192 < 2 ^ 64) :
    ∃ jA, jB < jA ∧ jA ≤ max jB (armB + 8192) + 265 ∧
      RRUserState .A (afterClint jA mem r0 smps) ∧
      (∃ armA, armA < jA ∧ (afterClint jA mem r0 smps).mtimecmp = (smps armA).tick + RR_QUANTUM) :=
  roundRobin_other_always_runs r0 hS .B hUb hCmp hExA0 hBound

/-! ### Concrete multi-switch witness (`A → B → A → B → halt` with full 31-GPR clobber & strict-MAC IPC) -/

/-- Minimal clean-exit user payload (`SYS_EXIT = 5`). -/
def rrCleanExitPayload : List (BitVec 32) :=
  [encAddi a7 x0 5#12, encEcall]

/-- Concrete Domain A multi-switch witness payload (21 instructions at `VA 0x2000`):
    1. Loads 6 live sentinel registers (`x1 = 0x100`, `x2 = 0x200`, `x8 = 0x300`, `x9 = 0x400`,
       `x18 = 0x500`, `x19 = 0x655`, sum = `0x1555`).
    2. Spins in a 4,150-iteration loop (`8,300` insns > `RR_QUANTUM = 8192`), guaranteeing at least
       one CLINT preemption to Domain B mid-loop before computing the sum.
    3. After resuming with the 6 sentinel registers (and loop counter `t0`) intact, sums the 6
       sentinels into `a0 = 0x1555`, stores `0x1555` to `VA 0x3000` (`PA 0x80003000`), calls
       `SYS_IPC_SEND_MAC` (`"IPC_"`), and exits cleanly via `SYS_EXIT = 5`. (Full 31-GPR
       preservation across preemption is proved universally in `roundRobin_context_preserved`.) -/
def rrWitnessDomA : List (BitVec 32) :=
  [ encAddi 1#5  x0 0x100#12,  -- 0:  x1  = 0x100
    encAddi 2#5  x0 0x200#12,  -- 1:  x2  = 0x200
    encAddi 8#5  x0 0x300#12,  -- 2:  x8  = 0x300
    encAddi 9#5  x0 0x400#12,  -- 3:  x9  = 0x400
    encAddi 18#5 x0 0x500#12,  -- 4:  x18 = 0x500
    encAddi 19#5 x0 0x655#12,  -- 5:  x19 = 0x655
    encLui  t0 1#20,           -- 6:  t0  = 4096
    encAddi t0 t0 54#12,       -- 7:  t0  = 4150
    encAddi t0 t0 (-1#12),     -- 8:  loop: t0 -= 1
    encBne  t0 x0 (-4#13),     -- 9:  if t0 ≠ 0 goto 8
    encAdd  a0 1#5  2#5,       -- 10: a0 = x1 + x2
    encAdd  a0 a0   8#5,       -- 11: a0 += x8
    encAdd  a0 a0   9#5,       -- 12: a0 += x9
    encAdd  a0 a0   18#5,      -- 13: a0 += x18
    encAdd  a0 a0   19#5,      -- 14: a0 += x19 (= 0x1555)
    encLui  t1 3#20,           -- 15: t1 = 0x3000
    encSd   t1 a0 0#12,        -- 16: mem[VA 0x3000] = 0x1555
    encAddi a7 x0 3#12,        -- 17: a7 = SYS_IPC_SEND_MAC
    encEcall,                  -- 18: ecall ("IPC_")
    encAddi a7 x0 5#12,        -- 19: a7 = SYS_EXIT
    encEcall ]                 -- 20: ecall (park A, switch to B)

/-- Concrete Domain B multi-switch witness payload (42 instructions at `VA 0x4000`):
    1. Explicitly overwrites ALL 31 GPRs `x1..x31` with `0x401..0x41F`.
    2. Spins in a 5,000-iteration loop (`10,000` insns > `RR_QUANTUM = 8192`), guaranteeing preemption
       back to Domain A mid-loop (so Domain A resumes with all 6 sentinels intact, sends IPC, exits).
    3. After resuming in Domain B, calls `SYS_IPC_VERIFY_MAC` with `mask = 0` (`"MAC_"`, `a0 = 1`),
       stores `a0 = 1` to `VA 0x5000` (`PA 0x80005000`), and exits cleanly via `SYS_EXIT = 5`
       (`"OK\n"`, halting with `mie = 0`). -/
def rrWitnessDomB : List (BitVec 32) :=
  ((List.range 31).map fun i => encAddi (BitVec.ofNat 5 (i + 1)) x0 (BitVec.ofNat 12 (0x401 + i))) ++
  [ encLui  t0 1#20,           -- 31: t0 = 4096
    encAddi t0 t0 904#12,      -- 32: t0 = 5000
    encAddi t0 t0 (-1#12),     -- 33: loop: t0 -= 1
    encBne  t0 x0 (-4#13),     -- 34: if t0 ≠ 0 goto 33
    encAddi a0 x0 0#12,        -- 35: a0 = 0 (mask)
    encAddi a7 x0 4#12,        -- 36: a7 = SYS_IPC_VERIFY_MAC
    encEcall,                  -- 37: ecall ("MAC_", a0 = 1)
    encLui  t1 5#20,           -- 38: t1 = 0x5000
    encSd   t1 a0 0#12,        -- 39: mem[VA 0x5000] = 1
    encAddi a7 x0 5#12,        -- 40: a7 = SYS_EXIT
    encEcall ]                 -- 41: ecall (haltBoth, "OK\n")

/-- Overlay `bootStage3RoundRobinRom`, Domain A code `a`, and Domain B code `b` atop arbitrary `bg`. -/
def rrOverlayPrograms (a b : List (BitVec 32)) (bg : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  fun addr =>
    match loadWordListByte MROM_BASE bootStage3RoundRobinRom addr with
    | some v => v
    | none =>
      match loadWordListByte DOMA_CODE_BASE a addr with
      | some v => v
      | none =>
        match loadWordListByte DOMB_CODE_BASE b addr with
        | some v => v
        | none => bg addr

theorem rrOverlayPrograms_romLoaded (a b : List (BitVec 32)) (bg : BitVec 64 → BitVec 8) :
    RRRomLoaded (rrOverlayPrograms a b bg) := by
  intro i hi
  have hEq : ∀ j, j < 4 → rrOverlayPrograms a b bg (rrPcOf i + BitVec.ofNat 64 j) =
      rrOverlayRom bg (rrPcOf i + BitVec.ofNat 64 j) := fun j hj => by
    have hRomB : ∀ idx : Fin 322, ∀ bIdx : Fin 4,
        (loadWordListByte MROM_BASE bootStage3RoundRobinRom (rrPcOf idx.val + BitVec.ofNat 64 bIdx.val)).isSome = true := by
      decide +kernel
    have hs := hRomB ⟨i, hi⟩ ⟨j, hj⟩
    unfold rrOverlayPrograms rrOverlayRom
    cases h : loadWordListByte MROM_BASE bootStage3RoundRobinRom (rrPcOf i + BitVec.ofNat 64 j) with
    | none => rw [h] at hs; cases hs
    | some v => rfl
  exact (readU32_congr hEq).trans (rrOverlayRom_loaded bg i hi)

private theorem rr_loadWordListByte_none_of_ge {base addr : BitVec 64} {ws : List (BitVec 32)}
    (h1 : base.toNat + 4 * ws.length ≤ addr.toNat) (h2 : base.toNat ≤ addr.toNat) :
    loadWordListByte base ws addr = none := by
  unfold loadWordListByte; split
  · rfl
  · have hsub : (addr - base).toNat = addr.toNat - base.toNat :=
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h2)
    dsimp only; rw [hsub, List.getElem?_eq_none (by omega)]

private theorem rr_loadWordListByte_at {base : BitVec 64} {ws : List (BitVec 32)} {i j : Nat}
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
  rw [hSub, show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega, List.getElem?_eq_getElem hi]
  simp only [Option.some.injEq]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hk, decide_true, Bool.true_and]; congr 1; omega

private theorem rr_readU32_of_bytes {m : BitVec 64 → BitVec 8} {a : BitVec 64} {w : BitVec 32}
    (hb : ∀ j, j < 4 → m (a + BitVec.ofNat 64 j) = ((w >>> (8 * j)).extractLsb' 0 8)) :
    readU32 m a = w := by
  have h0 := hb 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU32; rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
  repeat' split
  all_goals (try rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

theorem rrOverlayPrograms_domA_word {a b : List (BitVec 32)} {bg : BitVec 64 → BitVec 8}
    {i : Nat} (hi : i < a.length) (hLen : a.length ≤ 1024) :
    readU32 (rrOverlayPrograms a b bg) (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i)) = a[i]'hi := by
  refine rr_readU32_of_bytes fun j hj => ?_
  have hAddr : (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j).toNat = 0x80002000 + 4 * i + j := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp only [DOMA_CODE_BASE, BitVec.toNat_ofNat]; omega
  unfold rrOverlayPrograms
  rw [rr_loadWordListByte_none_of_ge (by rw [rrRom_length, hAddr]; simp only [MROM_BASE, BitVec.toNat_ofNat]; omega)
      (by rw [hAddr]; simp only [MROM_BASE, BitVec.toNat_ofNat]; omega)]
  rw [rr_loadWordListByte_at (base := DOMA_CODE_BASE) hi hj (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_ofNat]; omega)]

theorem rrOverlayPrograms_domB_word {a b : List (BitVec 32)} {bg : BitVec 64 → BitVec 8}
    {i : Nat} (hi : i < b.length) (hLenA : a.length ≤ 1024) (hLenB : b.length ≤ 1024) :
    readU32 (rrOverlayPrograms a b bg) (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = b[i]'hi := by
  refine rr_readU32_of_bytes fun j hj => ?_
  have hAddr : (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j).toNat = 0x80004000 + 4 * i + j := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp only [DOMB_CODE_BASE, BitVec.toNat_ofNat]; omega
  unfold rrOverlayPrograms
  rw [rr_loadWordListByte_none_of_ge (by rw [rrRom_length, hAddr]; simp only [MROM_BASE, BitVec.toNat_ofNat]; omega)
      (by rw [hAddr]; simp only [MROM_BASE, BitVec.toNat_ofNat]; omega)]
  rw [rr_loadWordListByte_none_of_ge (by rw [hAddr]; simp only [DOMA_CODE_BASE, BitVec.toNat_ofNat]; omega)
      (by rw [hAddr]; simp only [DOMA_CODE_BASE, BitVec.toNat_ofNat]; omega)]
  rw [rr_loadWordListByte_at (base := DOMB_CODE_BASE) hi hj (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_ofNat]; omega)]

/-- 1-cycle-per-step `ValidSchedule` with arbitrary external interrupts `ext`. -/
def rrWitnessSchedule (ext : Nat → BitVec 1) : Nat → Sample :=
  fun k => { tick := BitVec.ofNat 64 k, ext := ext k }

theorem rrWitnessSchedule_valid (ext : Nat → BitVec 1) : ValidSchedule (rrWitnessSchedule ext) :=
  ⟨fun k => k, rfl, fun k => ⟨Nat.lt_succ_self k, by dsimp only; omega⟩, fun _ => rfl⟩

private def rrCanonUser (d : Dom) : Stage3State :=
  { mem := cleanPtMem, satp := d.satp, privMode := PRIV_U, mstatus := 0x0000000A00000080#64
    mtvec := RR_TRAP_HANDLER_PC, pmpcfg0 := STAGE3_PMPCFG0, pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1
    pmpaddr2 := STAGE3_PMPADDR2, pmpaddr3 := STAGE3_PMPADDR3, pmpaddr4 := STAGE3_PMPADDR4
    pmpaddr5 := STAGE3_PMPADDR5, pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7 }

private theorem rrCanonUser_pt (d : Dom) (a : BitVec 64) (_ha : inPtPages a = true) :
    (rrCanonUser d).mem a = cleanPtMem a := rfl

private theorem rr_trans_eq_canon {d : Dom} {st : Stage3State} (hSatp : st.satp = d.satp)
    (hPmp : stage3PmpActive st) (hPriv : st.privMode = PRIV_U) (hMs : st.mstatus = 0x0000000A00000080#64)
    (hPt : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a) (va : BitVec 64) (w : Nat) (acc : MemAccess) :
    translateStage3 st va w acc = translateStage3 (rrCanonUser d) va w acc :=
  preempt_translate_same hSatp hPmp hPriv hMs hPt rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl (rrCanonUser_pt d) va w acc

private theorem rr_trans_domA_exec {st : Stage3State} (h1 : st.satp = SATP_DOMA) (h2 : stage3PmpActive st)
    (h3 : st.privMode = PRIV_U) (h4 : st.mstatus = 0x0000000A00000080#64)
    (h5 : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a) {k : Nat} (hk : k < 24) :
    translateStage3 st (DOMA_VA_CODE + BitVec.ofNat 64 (4 * k)) 4 .exec = .ok (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * k)) := by
  rw [rr_trans_eq_canon (d := .A) h1 h2 h3 h4 h5]
  have key : ∀ i : Fin 24, translateStage3 (rrCanonUser .A) (DOMA_VA_CODE + BitVec.ofNat 64 (4 * i.val)) 4 .exec =
      .ok (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i.val)) := by decide +kernel
  exact key ⟨k, hk⟩

private theorem rr_trans_domB_exec {st : Stage3State} (h1 : st.satp = SATP_DOMB) (h2 : stage3PmpActive st)
    (h3 : st.privMode = PRIV_U) (h4 : st.mstatus = 0x0000000A00000080#64)
    (h5 : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a) {k : Nat} (hk : k < 44) :
    translateStage3 st (DOMB_VA_CODE + BitVec.ofNat 64 (4 * k)) 4 .exec = .ok (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * k)) := by
  rw [rr_trans_eq_canon (d := .B) h1 h2 h3 h4 h5]
  have key : ∀ i : Fin 44, translateStage3 (rrCanonUser .B) (DOMB_VA_CODE + BitVec.ofNat 64 (4 * i.val)) 4 .exec =
      .ok (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i.val)) := by decide +kernel
  exact key ⟨k, hk⟩

private theorem rr_trans_domA_data_w {st : Stage3State} (h1 : st.satp = SATP_DOMA) (h2 : stage3PmpActive st)
    (h3 : st.privMode = PRIV_U) (h4 : st.mstatus = 0x0000000A00000080#64)
    (h5 : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a) :
    translateStage3 st 0x3000#64 8 .write = .ok 0x80003000#64 := by
  rw [rr_trans_eq_canon (d := .A) h1 h2 h3 h4 h5]; decide +kernel

private theorem rr_trans_domB_data_w {st : Stage3State} (h1 : st.satp = SATP_DOMB) (h2 : stage3PmpActive st)
    (h3 : st.privMode = PRIV_U) (h4 : st.mstatus = 0x0000000A00000080#64)
    (h5 : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a) :
    translateStage3 st 0x5000#64 8 .write = .ok 0x80005000#64 := by
  rw [rr_trans_eq_canon (d := .B) h1 h2 h3 h4 h5]; decide +kernel

private theorem rr_umode_exec_step {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {k : Nat} (hk : k < if d = .A then 24 else 44)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * k))
    {w : BitVec 32} (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * k)) = w) :
    ∃ mc mw,
      let stf := { m.irq.base with mcycle := mc, mmuWalks := mw }
      stepClint i m = { m with irq := { m.irq with base := s3ExecBody m.irq.base stf w (decodeStage3 w) } } := by
  obtain ⟨mw, hbw⟩ := Isolation.bumpWalk_eq { m.irq.base with mcycle := m.irq.base.mcycle + 1 }
  refine ⟨m.irq.base.mcycle + 1, mw, ?_⟩
  rw [stepClint_of_none (rr_umode_clintAccess_none h)]
  unfold stepIrq; rw [h.running.1, rr_umode_taken h i, hNoIrq]
  dsimp only; rw [rr_umode_irqAccess_none h]
  have hTr : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw } m.irq.base.pc 4 .exec =
      .ok ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * k)) := by
    rw [hPc]; cases d with
    | A => exact rr_trans_domA_exec h.satp h.pmp h.priv h.mstatus h.pt hk
    | B => exact rr_trans_domB_exec h.satp h.pmp h.priv h.mstatus h.pt hk
  have hDr : inDramRange ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * k)) 4 = true := by
    cases d with
    | A =>
      have key : ∀ idx : Fin 24, inDramRange (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * idx.val)) 4 = true := by decide +kernel
      exact key ⟨k, hk⟩
    | B =>
      have key : ∀ idx : Fin 44, inDramRange (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * idx.val)) 4 = true := by decide +kernel
      exact key ⟨k, hk⟩
  have hStop : m.irq.base.stopped = false := h.running.1
  rw [stepStage3_eq_execBody m.irq.base _ _ w hStop hbw hTr hDr hW]; rfl

private theorem rr_domCode_word_preserved {d : Dom} {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (k : Nat) {i : Nat} (hi : i < 64) :
    readU32 (afterClint k mem r0 smps).irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * i)) =
    readU32 mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * i)) := by
  refine readU32_congr fun j hj => (roundRobin_integrity mem hRom r0 smps k).1 _ ?_
  have hCode : d.code ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) = true := by
    rw [code_nat, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    cases d
    · simp only [↓reduceIte, DOMA_CODE_BASE, BitVec.toNat_ofNat]; omega
    · simp only [show (Dom.B = Dom.A) = False by decide, ↓reduceIte, DOMB_CODE_BASE, BitVec.toNat_ofNat]; omega
  cases d
  · exact .inl hCode
  · exact .inr (.inl hCode)

private abbrev signExtend12 (imm : BitVec 12) : BitVec 64 := imm.signExtend 64
private abbrev signExtend13 (imm : BitVec 13) : BitVec 64 := imm.signExtend 64
private abbrev signExtendU20 (imm : BitVec 20) : BitVec 64 := (imm ++ 0#12).signExtend 64

private theorem rr_step_addi {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {k : Nat} (hk : k < if d = .A then 24 else 44)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * k))
    (rd rs1 : BitVec 5) (imm : BitVec 12) (hRd : rd ≠ 0#5)
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * k)) = encAddi rd rs1 imm)
    (hDec : decodeStage3 (encAddi rd rs1 imm) = .base (.addi rd rs1 imm)) :
    RRUserState d (stepClint i m) ∧
    (stepClint i m).irq.base.pc = m.irq.base.pc + 4#64 ∧
    (stepClint i m).irq.base.regs = (fun r => if r == rd then m.irq.base.regs rs1 + signExtend12 imm else m.irq.base.regs r) ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mc, mw, hEq⟩ := rr_umode_exec_step h i hNoIrq hk hPc hW
  have hNe0 : (rd == 0#5) = false := beq_false_of_ne hRd
  have hRdReg : readReg3 { m.irq.base with mcycle := mc, mmuWalks := mw } rs1 = m.irq.base.regs rs1 := by
    unfold readReg3; split
    · rename_i hs; rw [eq_of_beq hs, h.x0]
    · rfl
  have hBody : s3ExecBody m.irq.base { m.irq.base with mcycle := mc, mmuWalks := mw } (encAddi rd rs1 imm)
      (decodeStage3 (encAddi rd rs1 imm)) =
      { m.irq.base with mcycle := mc, mmuWalks := mw, regs := fun r => if r == rd then m.irq.base.regs rs1 + signExtend12 imm else m.irq.base.regs r, pc := m.irq.base.pc + 4#64 } := by
    rw [hDec]; unfold s3ExecBody; dsimp only; rw [hRdReg]; unfold writeReg3; rw [hNe0]; rfl
  rw [hEq, hBody]
  have hU : RRUserState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | ht
    · exact hu
    · rw [hEq, hBody] at ht; exact absurd (h.priv.symm.trans ht.priv) (by decide)
  rw [hEq, hBody] at hU
  exact ⟨hU, rfl, rfl, rfl, rfl, rfl⟩

private theorem rr_step_lui {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {k : Nat} (hk : k < if d = .A then 24 else 44)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * k))
    (rd : BitVec 5) (imm : BitVec 20) (hRd : rd ≠ 0#5)
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * k)) = encLui rd imm)
    (hDec : decodeStage3 (encLui rd imm) = .base (.lui rd imm)) :
    RRUserState d (stepClint i m) ∧
    (stepClint i m).irq.base.pc = m.irq.base.pc + 4#64 ∧
    (stepClint i m).irq.base.regs = (fun r => if r == rd then signExtendU20 imm else m.irq.base.regs r) ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mc, mw, hEq⟩ := rr_umode_exec_step h i hNoIrq hk hPc hW
  have hNe0 : (rd == 0#5) = false := beq_false_of_ne hRd
  have hBody : s3ExecBody m.irq.base { m.irq.base with mcycle := mc, mmuWalks := mw } (encLui rd imm)
      (decodeStage3 (encLui rd imm)) =
      { m.irq.base with mcycle := mc, mmuWalks := mw, regs := fun r => if r == rd then signExtendU20 imm else m.irq.base.regs r, pc := m.irq.base.pc + 4#64 } := by
    rw [hDec]; unfold s3ExecBody; dsimp only; unfold writeReg3; rw [hNe0]; rfl
  rw [hEq, hBody]
  have hU : RRUserState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | ht
    · exact hu
    · rw [hEq, hBody] at ht; exact absurd (h.priv.symm.trans ht.priv) (by decide)
  rw [hEq, hBody] at hU
  exact ⟨hU, rfl, rfl, rfl, rfl, rfl⟩

private theorem rr_step_add {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {k : Nat} (hk : k < if d = .A then 24 else 44)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * k))
    (rd rs1 rs2 : BitVec 5) (hRd : rd ≠ 0#5)
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * k)) = encAdd rd rs1 rs2)
    (hDec : decodeStage3 (encAdd rd rs1 rs2) = .base (.add rd rs1 rs2)) :
    RRUserState d (stepClint i m) ∧
    (stepClint i m).irq.base.pc = m.irq.base.pc + 4#64 ∧
    (stepClint i m).irq.base.regs = (fun r => if r == rd then m.irq.base.regs rs1 + m.irq.base.regs rs2 else m.irq.base.regs r) ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mc, mw, hEq⟩ := rr_umode_exec_step h i hNoIrq hk hPc hW
  have hNe0 : (rd == 0#5) = false := beq_false_of_ne hRd
  have hRdReg : ∀ r, readReg3 { m.irq.base with mcycle := mc, mmuWalks := mw } r = m.irq.base.regs r := fun r => by
    unfold readReg3; split
    · rename_i hs; rw [eq_of_beq hs, h.x0]
    · rfl
  have hBody : s3ExecBody m.irq.base { m.irq.base with mcycle := mc, mmuWalks := mw } (encAdd rd rs1 rs2)
      (decodeStage3 (encAdd rd rs1 rs2)) =
      { m.irq.base with mcycle := mc, mmuWalks := mw, regs := fun r => if r == rd then m.irq.base.regs rs1 + m.irq.base.regs rs2 else m.irq.base.regs r, pc := m.irq.base.pc + 4#64 } := by
    rw [hDec]; unfold s3ExecBody; dsimp only; rw [hRdReg, hRdReg]; unfold writeReg3; rw [hNe0]; rfl
  rw [hEq, hBody]
  have hU : RRUserState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | ht
    · exact hu
    · rw [hEq, hBody] at ht; exact absurd (h.priv.symm.trans ht.priv) (by decide)
  rw [hEq, hBody] at hU
  exact ⟨hU, rfl, rfl, rfl, rfl, rfl⟩

private theorem rr_step_bne_m4 {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {k : Nat} (hk : k < if d = .A then 24 else 44)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * k))
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * k)) = encBne t0 x0 (-4#13)) :
    RRUserState d (stepClint i m) ∧
    (stepClint i m).irq.base.pc = (if m.irq.base.regs t0 != 0#64 then m.irq.base.pc + signExtend13 (-4#13) else m.irq.base.pc + 4#64) ∧
    (stepClint i m).irq.base.regs = m.irq.base.regs ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mc, mw, hEq⟩ := rr_umode_exec_step h i hNoIrq hk hPc hW
  have hDec : decodeStage3 (encBne t0 x0 (-4#13)) = .base (.bne t0 x0 (-4#13)) := by decide +kernel
  have hRdT0 : readReg3 { m.irq.base with mcycle := mc, mmuWalks := mw } t0 = m.irq.base.regs t0 := rfl
  have hRdX0 : readReg3 { m.irq.base with mcycle := mc, mmuWalks := mw } x0 = 0#64 := rfl
  have hAligned : jumpMisaligned (m.irq.base.pc + signExtend13 (-4#13)) = false := by
    rw [hPc]
    cases d with
    | A =>
      have key : ∀ idx : Fin 24, jumpMisaligned (DOMA_VA_CODE + BitVec.ofNat 64 (4 * idx.val) + signExtend13 (-4#13)) = false := by decide +kernel
      exact key ⟨k, hk⟩
    | B =>
      have key : ∀ idx : Fin 44, jumpMisaligned (DOMB_VA_CODE + BitVec.ofNat 64 (4 * idx.val) + signExtend13 (-4#13)) = false := by decide +kernel
      exact key ⟨k, hk⟩
  have hBody : s3ExecBody m.irq.base { m.irq.base with mcycle := mc, mmuWalks := mw } (encBne t0 x0 (-4#13))
      (decodeStage3 (encBne t0 x0 (-4#13))) =
      { m.irq.base with mcycle := mc, mmuWalks := mw, pc := if m.irq.base.regs t0 != 0#64 then m.irq.base.pc + signExtend13 (-4#13) else m.irq.base.pc + 4#64 } := by
    rw [hDec]; unfold s3ExecBody; dsimp only; rw [hRdT0, hRdX0]
    rw [hAligned, Bool.and_false]; rfl
  rw [hEq, hBody]
  have hU : RRUserState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | ht
    · exact hu
    · rw [hEq, hBody] at ht; exact absurd (h.priv.symm.trans ht.priv) (by decide)
  rw [hEq, hBody] at hU
  exact ⟨hU, rfl, rfl, rfl, rfl, rfl⟩

private theorem rr_step_sd0 {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {k : Nat} (hk : k < if d = .A then 24 else 44)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * k))
    (hT1 : m.irq.base.regs t1 = if d = .A then 0x3000#64 else 0x5000#64)
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * k)) = encSd t1 a0 0#12) :
    RRUserState d (stepClint i m) ∧
    (stepClint i m).irq.base.pc = m.irq.base.pc + 4#64 ∧
    (stepClint i m).irq.base.regs = m.irq.base.regs ∧
    (stepClint i m).irq.base.mem = writeU64 m.irq.base.mem (if d = .A then 0x80003000#64 else 0x80005000#64) (m.irq.base.regs a0) ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mc, mw, hEq⟩ := rr_umode_exec_step h i hNoIrq hk hPc hW
  have hDec : decodeStage3 (encSd t1 a0 0#12) = .base (.sd t1 a0 0#12) := by decide
  obtain ⟨mw2, hbw2⟩ := Isolation.bumpDataWalk_eq { m.irq.base with mcycle := mc, mmuWalks := mw }
  have hDv : ({ m.irq.base with mcycle := mc, mmuWalks := mw2 } : Stage3State).dataView =
      { m.irq.base with mcycle := mc, mmuWalks := mw2 } := by
    unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [h.mstatus]; decide)]
  have hTr : translateStage3 { m.irq.base with mcycle := mc, mmuWalks := mw2 }
      (m.irq.base.regs t1 + signExtend12 0#12) 8 .write =
      .ok (if d = .A then 0x80003000#64 else 0x80005000#64) := by
    rw [hT1, show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
    cases d with
    | A => exact rr_trans_domA_data_w h.satp h.pmp h.priv h.mstatus h.pt
    | B => exact rr_trans_domB_data_w h.satp h.pmp h.priv h.mstatus h.pt
  have hDr : inDramRange (if d = .A then 0x80003000#64 else 0x80005000#64) 8 = true := by cases d <;> decide
  have hBody : s3ExecBody m.irq.base { m.irq.base with mcycle := mc, mmuWalks := mw } (encSd t1 a0 0#12)
      (decodeStage3 (encSd t1 a0 0#12)) =
      { m.irq.base with mcycle := mc, mmuWalks := mw2, mem := writeU64 m.irq.base.mem (if d = .A then 0x80003000#64 else 0x80005000#64) (m.irq.base.regs a0), pc := m.irq.base.pc + 4#64 } := by
    rw [hDec]; unfold s3ExecBody doStore3
    have hRt1 : readReg3 { m.irq.base with mcycle := mc, mmuWalks := mw } t1 = m.irq.base.regs t1 := rfl
    have hRa0 : readReg3 { m.irq.base with mcycle := mc, mmuWalks := mw } a0 = m.irq.base.regs a0 := rfl
    dsimp only; rw [hRt1, hRa0, hbw2]; dsimp only; rw [hDv, hTr]; dsimp only; rw [hDr]; rfl
  rw [hEq, hBody]
  have hU : RRUserState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | ht
    · exact hu
    · rw [hEq, hBody] at ht; exact absurd (h.priv.symm.trans ht.priv) (by decide)
  rw [hEq, hBody] at hU
  exact ⟨hU, rfl, rfl, rfl, rfl, rfl⟩

private theorem rr_step_ecall {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {k : Nat} (hk : k < if d = .A then 24 else 44)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * k))
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * k)) = encEcall) :
    RRTrapState d (stepClint i m) ∧
    (stepClint i m).irq.base.mcause = CAUSE_ECALL_U ∧
    (stepClint i m).irq.base.mepc = m.irq.base.pc ∧
    (stepClint i m).irq.base.regs = m.irq.base.regs ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mc, mw, hEq⟩ := rr_umode_exec_step h i hNoIrq hk hPc hW
  have hDec : decodeStage3 encEcall = .base .ecall := by decide
  have hBody : s3ExecBody m.irq.base { m.irq.base with mcycle := mc, mmuWalks := mw } encEcall (decodeStage3 encEcall) =
      { m.irq.base with mcycle := mc, mmuWalks := mw, mepc := m.irq.base.pc, mcause := CAUSE_ECALL_U, mtval := 0#64, aux := { m.irq.base.aux with instretOff := m.irq.base.aux.instretOff - 1#64 }, privMode := PRIV_M, mstatus := 0x0000000A00000000#64, pc := RR_TRAP_HANDLER_PC } := by
    rw [hDec]; unfold s3ExecBody; dsimp only; rw [h.priv]; unfold trap3; dsimp only; rw [h.mtvec, h.mstatus]
    simp only [show (RR_TRAP_HANDLER_PC != 0#64) = true by decide,
               show (RR_TRAP_HANDLER_PC &&& ~~~3#64) = RR_TRAP_HANDLER_PC by decide,
               show mstatusTrap 0x0000000A00000080#64 PRIV_U = 0x0000000A00000000#64 by decide,
               beq_self_eq_true, ↓reduceIte]
  have hTr : RRTrapState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | ht
    · have hp := hu.priv; rw [hEq, hBody] at hp; dsimp only at hp; exact absurd hp (by decide)
    · exact ht
  rw [hEq, hBody] at hTr ⊢
  exact ⟨hTr, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Inductive proof of `n` loop iterations (`2 * n` steps) of `addi t0, t0, -1; bne t0, x0, -4`
    for either Domain A (`idx = 8`) or Domain B (`idx = 33`), keeping all registers other than `t0`,
    all memory, UART, and `mtimecmp` bit-for-bit unchanged. -/
private theorem rr_loop_run {d : Dom} {mem : BitVec 64 → BitVec 8} {r0 : BitVec 5 → BitVec 64}
    {smps : Nat → Sample} {ext : Nat → BitVec 1}
    (hRom : RRRomLoaded mem) (n : Nat)
    (idx : Nat) (hIdx : idx + 1 < if d = .A then 24 else 44)
    (hW0 : readU32 mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) = encAddi t0 t0 (-1#12))
    (hW1 : readU32 mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * (idx + 1))) = encBne t0 x0 (-4#13))
    {k0 m0 cmp : Nat}
    (hU0 : RRUserState d (afterClint k0 mem r0 smps))
    (hPc0 : (afterClint k0 mem r0 smps).irq.base.pc =
      (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx))
    (hT0 : (afterClint k0 mem r0 smps).irq.base.regs t0 = BitVec.ofNat 64 (m0 + n))
    (hM0 : 0 < m0) (hMn : m0 + n < 2 ^ 64)
    (hCmp : (afterClint k0 mem r0 smps).mtimecmp = BitVec.ofNat 64 cmp)
    (hBudget : k0 + 2 * n ≤ cmp) (hCmpLt : cmp < 2 ^ 64)
    (hSmps : smps = rrWitnessSchedule ext) :
    let st := afterClint (k0 + 2 * n) mem r0 smps
    RRUserState d st ∧
    st.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx) ∧
    st.irq.base.regs t0 = BitVec.ofNat 64 m0 ∧
    (∀ r, r ≠ t0 → st.irq.base.regs r = (afterClint k0 mem r0 smps).irq.base.regs r) ∧
    st.irq.base.mem = (afterClint k0 mem r0 smps).irq.base.mem ∧
    st.irq.base.uartTx = (afterClint k0 mem r0 smps).irq.base.uartTx ∧
    st.mtimecmp = BitVec.ofNat 64 cmp := by
  subst hSmps
  induction n generalizing k0 m0 with
  | zero =>
    rw [Nat.add_zero] at hT0
    rw [Nat.mul_zero, Nat.add_zero]
    exact ⟨hU0, hPc0, hT0, fun _ _ => rfl, rfl, rfl, hCmp⟩
  | succ n ih =>
    have hUlt0 : BitVec.ult ((rrWitnessSchedule ext) k0).tick (afterClint k0 mem r0 (rrWitnessSchedule ext)).mtimecmp = true := by
      rw [hCmp]; unfold rrWitnessSchedule BitVec.ult; simp only [BitVec.toNat_ofNat, decide_eq_true_eq]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hIdx64 : idx < 64 := by cases d <;> (simp only [↓reduceIte, show (Dom.B = Dom.A) = False by decide] at hIdx; omega)
    have hW0' : readU32 (afterClint k0 mem r0 (rrWitnessSchedule ext)).irq.base.mem
        ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) = encAddi t0 t0 (-1#12) :=
      (rr_domCode_word_preserved (d := d) hRom r0 _ k0 hIdx64).trans hW0
    obtain ⟨hU1, hPc1, hReg1, hMem1, hUart1, hCmp1⟩ :=
      rr_step_addi hU0 _ hUlt0 (by omega) hPc0 t0 t0 (-1#12) (by decide) hW0' (by decide)
    have hN1 : afterClint (k0 + 1) mem r0 (rrWitnessSchedule ext) =
        stepClint ((rrWitnessSchedule ext) k0) (afterClint k0 mem r0 (rrWitnessSchedule ext)) := by
      rw [afterClint_add]; rfl
    rw [← hN1] at hU1 hPc1 hReg1 hMem1 hUart1 hCmp1
    have hPc1' : (afterClint (k0 + 1) mem r0 (rrWitnessSchedule ext)).irq.base.pc =
        (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * (idx + 1)) := by
      rw [hPc1, hPc0, BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
          show 4 * idx + 4 = 4 * (idx + 1) by omega]
    have hT01 : (afterClint (k0 + 1) mem r0 (rrWitnessSchedule ext)).irq.base.regs t0 = BitVec.ofNat 64 (m0 + n) := by
      rw [hReg1]; simp only [beq_self_eq_true, ↓reduceIte, hT0, show signExtend12 (-1#12) = (-1#64 : BitVec 64) by decide]
      rw [show m0 + (n + 1) = (m0 + n) + 1 by omega, BitVec.ofNat_add, BitVec.add_assoc,
          show BitVec.ofNat 64 1 + (-1#64 : BitVec 64) = 0#64 by decide, BitVec.add_zero]
    have hUlt1 : BitVec.ult ((rrWitnessSchedule ext) (k0 + 1)).tick (afterClint (k0 + 1) mem r0 (rrWitnessSchedule ext)).mtimecmp = true := by
      rw [hCmp1, hCmp]; unfold rrWitnessSchedule BitVec.ult; simp only [BitVec.toNat_ofNat, decide_eq_true_eq]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hW1' : readU32 (afterClint (k0 + 1) mem r0 (rrWitnessSchedule ext)).irq.base.mem
        ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * (idx + 1))) = encBne t0 x0 (-4#13) :=
      (rr_domCode_word_preserved (d := d) hRom r0 _ (k0 + 1)
        (by cases d <;> (simp only [↓reduceIte, show (Dom.B = Dom.A) = False by decide] at hIdx; omega))).trans hW1
    obtain ⟨hU2, hPc2, hReg2, hMem2, hUart2, hCmp2⟩ := rr_step_bne_m4 hU1 _ hUlt1 hIdx hPc1' hW1'
    have hN2 : afterClint (k0 + 2) mem r0 (rrWitnessSchedule ext) =
        stepClint ((rrWitnessSchedule ext) (k0 + 1)) (afterClint (k0 + 1) mem r0 (rrWitnessSchedule ext)) := by
      rw [show k0 + 2 = (k0 + 1) + 1 by omega, afterClint_add]; rfl
    rw [← hN2] at hU2 hPc2 hReg2 hMem2 hUart2 hCmp2
    have hNe0 : ((afterClint (k0 + 1) mem r0 (rrWitnessSchedule ext)).irq.base.regs t0 != 0#64) = true := by
      rw [hT01, bne_iff_ne]; intro e
      have hNat := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at hNat; rw [Nat.mod_eq_of_lt (by omega)] at hNat; omega
    have hPc2' : (afterClint (k0 + 2) mem r0 (rrWitnessSchedule ext)).irq.base.pc =
        (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx) := by
      rw [hPc2, hNe0]; simp only [↓reduceIte, hPc1', show signExtend13 (-4#13) = (-4#64 : BitVec 64) by decide]
      rw [BitVec.add_assoc, show 4 * (idx + 1) = 4 * idx + 4 by omega, BitVec.ofNat_add, BitVec.add_assoc,
          show BitVec.ofNat 64 4 + (-4#64 : BitVec 64) = 0#64 by decide, BitVec.add_zero]
    have hRes := ih (k0 := k0 + 2) (m0 := m0) (hM0 := hM0) (hMn := by omega) (hBudget := by omega)
      (hU0 := hU2) (hPc0 := hPc2') (hT0 := by rw [hReg2]; exact hT01) (hCmp := hCmp2.trans (hCmp1.trans hCmp))
    rw [show k0 + 2 + 2 * n = k0 + 2 * (n + 1) by omega] at hRes
    refine ⟨hRes.1, hRes.2.1, hRes.2.2.1, fun r hr => ?_,
      hRes.2.2.2.2.1.trans (hMem2.trans hMem1),
      hRes.2.2.2.2.2.1.trans (hUart2.trans hUart1), hRes.2.2.2.2.2.2⟩
    rw [hRes.2.2.2.1 r hr, hReg2, hReg1]; simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]

/-- Inductive proof of Domain B's 31-register clobber loop (`x1 := 0x401, ..., x31 := 0x41F`),
    preserving memory, UART, and `mtimecmp`. -/
private theorem rr_domB_clobber31 {mem : BitVec 64 → BitVec 8} {r0 : BitVec 5 → BitVec 64}
    {smps : Nat → Sample} {ext : Nat → BitVec 1}
    (hRom : RRRomLoaded mem)
    (hWords : ∀ j, j < 31 → readU32 mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * j)) =
      encAddi (BitVec.ofNat 5 (j + 1)) x0 (BitVec.ofNat 12 (0x401 + j)))
    {k0 cmp : Nat}
    (hU0 : RRUserState .B (afterClint k0 mem r0 smps))
    (hPc0 : (afterClint k0 mem r0 smps).irq.base.pc = DOMB_VA_CODE)
    (hCmp : (afterClint k0 mem r0 smps).mtimecmp = BitVec.ofNat 64 cmp)
    (hBudget : k0 + 31 ≤ cmp) (hCmpLt : cmp < 2 ^ 64)
    (hSmps : smps = rrWitnessSchedule ext) :
    let st := afterClint (k0 + 31) mem r0 smps
    RRUserState .B st ∧
    st.irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 31) ∧
    (∀ r : BitVec 5, r ≠ 0#5 → st.irq.base.regs r = BitVec.ofNat 64 (0x400 + r.toNat)) ∧
    st.irq.base.mem = (afterClint k0 mem r0 smps).irq.base.mem ∧
    st.irq.base.uartTx = (afterClint k0 mem r0 smps).irq.base.uartTx ∧
    st.mtimecmp = BitVec.ofNat 64 cmp := by
  subst hSmps
  have hDecAll : ∀ j : Fin 31, decodeStage3 (encAddi (BitVec.ofNat 5 (j.val + 1)) x0 (BitVec.ofNat 12 (0x401 + j.val))) =
      .base (.addi (BitVec.ofNat 5 (j.val + 1)) x0 (BitVec.ofNat 12 (0x401 + j.val))) := by decide +kernel
  have hSextAll : ∀ j : Fin 31, signExtend12 (BitVec.ofNat 12 (0x401 + j.val)) = BitVec.ofNat 64 (0x401 + j.val) := by
    decide +kernel
  have hInd : ∀ m, m ≤ 31 →
      let st := afterClint (k0 + m) mem r0 (rrWitnessSchedule ext)
      RRUserState .B st ∧
      st.irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * m) ∧
      (∀ r : BitVec 5, 1 ≤ r.toNat → r.toNat ≤ m → st.irq.base.regs r = BitVec.ofNat 64 (0x400 + r.toNat)) ∧
      st.irq.base.mem = (afterClint k0 mem r0 (rrWitnessSchedule ext)).irq.base.mem ∧
      st.irq.base.uartTx = (afterClint k0 mem r0 (rrWitnessSchedule ext)).irq.base.uartTx ∧
      st.mtimecmp = BitVec.ofNat 64 cmp := by
    intro m hm; induction m with
    | zero =>
      rw [Nat.add_zero, Nat.mul_zero]
      exact ⟨hU0, by rw [hPc0, BitVec.add_zero], fun _ h1 h2 => by omega, rfl, rfl, hCmp⟩
    | succ m ih =>
      obtain ⟨hUm, hPcm, hRegm, hMemm, hUartm, hCmpm⟩ := ih (by omega)
      have hUlt : BitVec.ult ((rrWitnessSchedule ext) (k0 + m)).tick (afterClint (k0 + m) mem r0 (rrWitnessSchedule ext)).mtimecmp = true := by
        rw [hCmpm]; unfold rrWitnessSchedule BitVec.ult; simp only [BitVec.toNat_ofNat, decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hWm : readU32 (afterClint (k0 + m) mem r0 (rrWitnessSchedule ext)).irq.base.mem
          (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * m)) = encAddi (BitVec.ofNat 5 (m + 1)) x0 (BitVec.ofNat 12 (0x401 + m)) :=
        (rr_domCode_word_preserved (d := .B) hRom r0 _ (k0 + m) (by omega)).trans (hWords m (by omega))
      have hRdNe0 : BitVec.ofNat 5 (m + 1) ≠ 0#5 := fun e => by
        have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      obtain ⟨hU', hPc', hReg', hMem', hUart', hCmp'⟩ :=
        rr_step_addi hUm _ hUlt (by simp only [show (Dom.B = Dom.A) = False by decide, ↓reduceIte]; omega) hPcm (BitVec.ofNat 5 (m + 1)) x0 (BitVec.ofNat 12 (0x401 + m)) hRdNe0 hWm (hDecAll ⟨m, by omega⟩)
      have hN : afterClint (k0 + (m + 1)) mem r0 (rrWitnessSchedule ext) =
          stepClint ((rrWitnessSchedule ext) (k0 + m)) (afterClint (k0 + m) mem r0 (rrWitnessSchedule ext)) := by
        rw [show k0 + (m + 1) = (k0 + m) + 1 by omega, afterClint_add]; rfl
      rw [← hN] at hU' hPc' hReg' hMem' hUart' hCmp'
      refine ⟨hU', ?_, ?_, hMem'.trans hMemm, hUart'.trans hUartm, hCmp'.trans hCmpm⟩
      · rw [hPc', hPcm]; apply BitVec.eq_of_toNat_eq; simp only [DOMB_VA_CODE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · intro r hr1 hr2
        rw [hReg']; dsimp only
        by_cases he : r = BitVec.ofNat 5 (m + 1)
        · rw [he, beq_self_eq_true]; simp only [↓reduceIte, hUm.x0, BitVec.zero_add, hSextAll ⟨m, by omega⟩]
          congr 1; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [beq_false_of_ne he]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hLt : r.toNat ≤ m :=
            Classical.byContradiction fun hgt =>
              he (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega))
          exact hRegm r hr1 hLt
  obtain ⟨hU, hPc, hReg, hMem, hUart, hC⟩ := hInd 31 (Nat.le_refl _)
  exact ⟨hU, hPc, fun r hr => hReg r (by
    have h0 : (0#5 : BitVec 5).toNat = 0 := rfl
    exact Classical.byContradiction fun hlt => hr (BitVec.eq_of_toNat_eq (by omega))) (by have := r.isLt; omega),
    hMem, hUart, hC⟩

private def rrWitMem (bg : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  rrOverlayPrograms rrWitnessDomA rrWitnessDomB bg

private theorem rrWitnessDomA_length : rrWitnessDomA.length = 21 := rfl
private theorem rrWitnessDomB_length : rrWitnessDomB.length = 42 := rfl

private theorem rrWitMem_romLoaded (bg : BitVec 64 → BitVec 8) : RRRomLoaded (rrWitMem bg) :=
  rrOverlayPrograms_romLoaded rrWitnessDomA rrWitnessDomB bg

private theorem rrWitMem_domA (bg : BitVec 64 → BitVec 8) (i : Nat) (hi : i < 21) :
    readU32 (rrWitMem bg) (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrWitnessDomA[i]'(by rw [rrWitnessDomA_length]; omega) :=
  rrOverlayPrograms_domA_word (a := rrWitnessDomA) (b := rrWitnessDomB) (by rw [rrWitnessDomA_length]; omega) (by decide)

private theorem rrWitMem_domB (bg : BitVec 64 → BitVec 8) (i : Nat) (hi : i < 42) :
    readU32 (rrWitMem bg) (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrWitnessDomB[i]'(by rw [rrWitnessDomB_length]; omega) :=
  rrOverlayPrograms_domB_word (a := rrWitnessDomA) (b := rrWitnessDomB) (by rw [rrWitnessDomB_length]; omega) (by decide) (by decide)

private theorem rr_wit_ultLt {ext : Nat → BitVec 1} {k c : Nat} (h1 : k < c) (h2 : c < 2 ^ 64) :
    BitVec.ult (rrWitnessSchedule ext k).tick (BitVec.ofNat 64 c) = true := by
  unfold rrWitnessSchedule BitVec.ult; simp only [BitVec.toNat_ofNat, decide_eq_true_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact h1

private theorem rr_wit_ultGe {ext : Nat → BitVec 1} {k c : Nat} (h1 : c ≤ k) (h2 : k < 2 ^ 64) :
    BitVec.ult (rrWitnessSchedule ext k).tick (BitVec.ofNat 64 c) = false := by
  unfold rrWitnessSchedule BitVec.ult; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem rr_wit_stepA_addi {bg : BitVec 64 → BitVec 8} {r0 : BitVec 5 → BitVec 64}
    {ext : Nat → BitVec 1} {k cmp : Nat} (idx : Nat) (rd rs1 : BitVec 5) (imm : BitVec 12)
    (hIdx : idx < 21) (hk : k < cmp) (hcmp : cmp < 2 ^ 64) (hrd : rd ≠ 0#5)
    (hW : rrWitnessDomA[idx]'(by rw [rrWitnessDomA_length]; omega) = encAddi rd rs1 imm)
    (hDec : decodeStage3 (encAddi rd rs1 imm) = .base (.addi rd rs1 imm))
    (hU : RRUserState .A (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)))
    (hPc : (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc =
      DOMA_VA_CODE + BitVec.ofNat 64 (4 * idx))
    (hC : (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmp) :
    RRUserState .A (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)) ∧
    (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
    (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs =
      (fun r => if r == rd then (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs rs1 + signExtend12 imm else (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs r) ∧
    (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem = (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem ∧
    (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx ∧
    (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmp := by
  have hW' := (rr_domCode_word_preserved (d := .A) (rrWitMem_romLoaded bg) r0 (rrWitnessSchedule ext) k (by omega)).trans ((rrWitMem_domA bg idx hIdx).trans hW)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rr_step_addi hU (rrWitnessSchedule ext k) (by rw [hC]; exact rr_wit_ultLt hk hcmp) (by simp only [↓reduceIte]; omega) hPc rd rs1 imm hrd hW' hDec
  have hN : afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext) =
      stepClint (rrWitnessSchedule ext k) (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
    rw [afterClint_add k 1]; rfl
  rw [← hN] at h1 h2 h3 h4 h5 h6
  refine ⟨h1, ?_, h3, h4, h5, h6.trans hC⟩
  rw [h2, hPc, BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega]

private theorem rr_wit_stepA_add {bg : BitVec 64 → BitVec 8} {r0 : BitVec 5 → BitVec 64}
    {ext : Nat → BitVec 1} {k cmp : Nat} (idx : Nat) (rd rs1 rs2 : BitVec 5)
    (hIdx : idx < 21) (hk : k < cmp) (hcmp : cmp < 2 ^ 64) (hrd : rd ≠ 0#5)
    (hW : rrWitnessDomA[idx]'(by rw [rrWitnessDomA_length]; omega) = encAdd rd rs1 rs2)
    (hDec : decodeStage3 (encAdd rd rs1 rs2) = .base (.add rd rs1 rs2))
    (hU : RRUserState .A (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)))
    (hPc : (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc =
      DOMA_VA_CODE + BitVec.ofNat 64 (4 * idx))
    (hC : (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmp) :
    RRUserState .A (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)) ∧
    (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
    (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs =
      (fun r => if r == rd then (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs rs1 + (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs rs2 else (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs r) ∧
    (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem = (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem ∧
    (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx ∧
    (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmp := by
  have hW' := (rr_domCode_word_preserved (d := .A) (rrWitMem_romLoaded bg) r0 (rrWitnessSchedule ext) k (by omega)).trans ((rrWitMem_domA bg idx hIdx).trans hW)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rr_step_add hU (rrWitnessSchedule ext k) (by rw [hC]; exact rr_wit_ultLt hk hcmp) (by simp only [↓reduceIte]; omega) hPc rd rs1 rs2 hrd hW' hDec
  have hN : afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext) =
      stepClint (rrWitnessSchedule ext k) (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
    rw [afterClint_add k 1]; rfl
  rw [← hN] at h1 h2 h3 h4 h5 h6
  refine ⟨h1, ?_, h3, h4, h5, h6.trans hC⟩
  rw [h2, hPc, BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega]

private theorem rr_wit_stepB_addi {bg : BitVec 64 → BitVec 8} {r0 : BitVec 5 → BitVec 64}
    {ext : Nat → BitVec 1} {k cmp : Nat} (idx : Nat) (rd rs1 : BitVec 5) (imm : BitVec 12)
    (hIdx : idx < 42) (hk : k < cmp) (hcmp : cmp < 2 ^ 64) (hrd : rd ≠ 0#5)
    (hW : rrWitnessDomB[idx]'(by rw [rrWitnessDomB_length]; omega) = encAddi rd rs1 imm)
    (hDec : decodeStage3 (encAddi rd rs1 imm) = .base (.addi rd rs1 imm))
    (hU : RRUserState .B (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)))
    (hPc : (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc =
      DOMB_VA_CODE + BitVec.ofNat 64 (4 * idx))
    (hC : (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmp) :
    RRUserState .B (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)) ∧
    (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
    (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs =
      (fun r => if r == rd then (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs rs1 + signExtend12 imm else (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs r) ∧
    (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem = (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem ∧
    (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx ∧
    (afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmp := by
  have hW' := (rr_domCode_word_preserved (d := .B) (rrWitMem_romLoaded bg) r0 (rrWitnessSchedule ext) k (by omega)).trans ((rrWitMem_domB bg idx hIdx).trans hW)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rr_step_addi hU (rrWitnessSchedule ext k) (by rw [hC]; exact rr_wit_ultLt hk hcmp) (by simp only [show (Dom.B = Dom.A) = False by decide, ↓reduceIte]; omega) hPc rd rs1 imm hrd hW' hDec
  have hN : afterClint (k + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext) =
      stepClint (rrWitnessSchedule ext k) (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
    rw [afterClint_add k 1]; rfl
  rw [← hN] at h1 h2 h3 h4 h5 h6
  refine ⟨h1, ?_, h3, h4, h5, h6.trans hC⟩
  rw [h2, hPc, BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega]

/-- Phase 1 of witness: Reset-clean boot (`0 → 9546`), Domain A loads 6 sentinels & runs 4072.5
    loop iterations (`9546 → 17699`), then Switch 1 (`A → B`) enters Domain B at `kB1 ∈ (17700, 17832]`. -/
private theorem rr_witness_phase1 (bg : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) (ext : Nat → BitVec 1) :
    ∃ kB1 cmpB1,
      17700 < kB1 ∧ kB1 ≤ 17832 ∧ kB1 + 8153 ≤ cmpB1 ∧ cmpB1 ≤ kB1 + 8192 ∧
      RRUserState .B (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)) ∧
      (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE ∧
      (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = [] ∧
      (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmpB1 ∧
      readU64 (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
      readU64 (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_SWITCH_COUNT_ADDR = 1#64 ∧
      readU64 (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧
      ctxPc (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 9) ∧
      ctxReg (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A 1#5 = 0x100#64 ∧
      ctxReg (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A 2#5 = 0x200#64 ∧
      ctxReg (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A 8#5 = 0x300#64 ∧
      ctxReg (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A 9#5 = 0x400#64 ∧
      ctxReg (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A 18#5 = 0x500#64 ∧
      ctxReg (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A 19#5 = 0x655#64 ∧
      ctxReg (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A t0 = BitVec.ofNat 64 77 := by
  have hRom := rrWitMem_romLoaded bg
  obtain ⟨hUA0, hPcA0, hRegA0, hMemA0, hUartA0, _, _, _, hCmpA0, _, _⟩ := rr_boot_userA (rrWitMem bg) hRom r0 (rrWitnessSchedule ext)
  have hBootEq : RR_BOOT_STEPS = 9546 := rfl
  rw [hBootEq] at hUA0 hPcA0 hRegA0 hMemA0 hUartA0 hCmpA0
  have hV0 := rrBootInitMem_vault_sched_ctx (rrWitMem bg)
  have hCmp0 : (afterClint 9546 (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 17699 := by
    rw [hCmpA0]; unfold rrWitnessSchedule RR_BOOT_ARM_STEP RR_QUANTUM; dsimp only; decide
  have hSw0 : readU64 (afterClint 9546 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_SWITCH_COUNT_ADDR = 0#64 := by
    rw [hMemA0]; exact hV0.2.2.2.2.2.2.2.2.1
  have hExB0 : readU64 (afterClint 9546 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (exitedAddr Dom.A.other) = 0#64 := by
    rw [hMemA0]; exact hV0.2.2.2.2.2.2.2.1
  have hCtxB_pc0 : ctxPc (afterClint 9546 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .B = DOMB_VA_CODE := by
    rw [hMemA0]; exact hV0.2.2.2.2.2.2.2.2.2.2.1
  have hTag0 : readU64 (afterClint 9546 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
    rw [hMemA0]; exact hV0.2.2.2.2.1
  obtain ⟨hUA1, hPc1, hReg1, hMem1, hUart1, hCmp1⟩ := rr_wit_stepA_addi 0 1#5 x0 0x100#12 (by omega) (by omega) (by omega) (by decide) rfl (by decide) hUA0 (by rw [hPcA0]; decide) hCmp0
  obtain ⟨hUA2, hPc2, hReg2, hMem2, hUart2, hCmp2⟩ := rr_wit_stepA_addi 1 2#5 x0 0x200#12 (by omega) (by omega) (by omega) (by decide) rfl (by decide) hUA1 hPc1 hCmp1
  obtain ⟨hUA3, hPc3, hReg3, hMem3, hUart3, hCmp3⟩ := rr_wit_stepA_addi 2 8#5 x0 0x300#12 (by omega) (by omega) (by omega) (by decide) rfl (by decide) hUA2 hPc2 hCmp2
  obtain ⟨hUA4, hPc4, hReg4, hMem4, hUart4, hCmp4⟩ := rr_wit_stepA_addi 3 9#5 x0 0x400#12 (by omega) (by omega) (by omega) (by decide) rfl (by decide) hUA3 hPc3 hCmp3
  obtain ⟨hUA5, hPc5, hReg5, hMem5, hUart5, hCmp5⟩ := rr_wit_stepA_addi 4 18#5 x0 0x500#12 (by omega) (by omega) (by omega) (by decide) rfl (by decide) hUA4 hPc4 hCmp4
  obtain ⟨hUA6, hPc6, hReg6, hMem6, hUart6, hCmp6⟩ := rr_wit_stepA_addi 5 19#5 x0 0x655#12 (by omega) (by omega) (by omega) (by decide) rfl (by decide) hUA5 hPc5 hCmp5
  rw [show 9546 + 1 + 1 + 1 + 1 + 1 + 1 = 9552 by omega] at hUA6 hPc6 hReg6 hMem6 hUart6 hCmp6
  obtain ⟨hUA7, hPc7, hReg7, hMem7, hUart7, hCmp7⟩ := by
    have hW' : readU32 (afterClint 9552 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 6)) = encLui t0 1#20 :=
      (rr_domCode_word_preserved (d := .A) hRom r0 (rrWitnessSchedule ext) 9552 (by decide)).trans (rrWitMem_domA bg 6 (by decide))
    have h := rr_step_lui hUA6 (rrWitnessSchedule ext 9552) (by rw [hCmp6]; exact rr_wit_ultLt (by omega) (by omega)) (by decide) hPc6 t0 1#20 (by decide) hW' (by decide)
    have hN : afterClint 9553 (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext 9552) (afterClint 9552 (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
      rw [show (9553 : Nat) = 9552 + 1 by omega, afterClint_add 9552 1]; rfl
    rw [← hN] at h
    have hPc7' : (afterClint 9553 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 7) := by rw [h.2.1, hPc6]; decide
    exact And.intro h.1 (And.intro hPc7' (And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro h.2.2.2.2.1 (h.2.2.2.2.2.trans hCmp6)))))
  obtain ⟨hUA8, hPc8, hReg8, hMem8, hUart8, hCmp8⟩ := rr_wit_stepA_addi 7 t0 t0 54#12 (by omega) (by omega) (by omega) (by decide) rfl (by decide) hUA7 hPc7 hCmp7
  rw [show 9553 + 1 = 9554 by omega] at hUA8 hPc8 hReg8 hMem8 hUart8 hCmp8
  have hSents8 :
      (afterClint 9554 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 1#5 = 0x100#64 ∧
      (afterClint 9554 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 2#5 = 0x200#64 ∧
      (afterClint 9554 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 8#5 = 0x300#64 ∧
      (afterClint 9554 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 9#5 = 0x400#64 ∧
      (afterClint 9554 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 18#5 = 0x500#64 ∧
      (afterClint 9554 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 19#5 = 0x655#64 ∧
      (afterClint 9554 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 = BitVec.ofNat 64 (78 + 4072) := by
    simp only [hReg8, hReg7, hReg6, hReg5, hReg4, hReg3, hReg2, hReg1, hRegA0]
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hMem8Eq : (afterClint 9554 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem = (afterClint 9546 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem :=
    hMem8.trans (hMem7.trans (hMem6.trans (hMem5.trans (hMem4.trans (hMem3.trans (hMem2.trans hMem1))))))
  have hUart8Eq : (afterClint 9554 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = [] :=
    hUart8.trans (hUart7.trans (hUart6.trans (hUart5.trans (hUart4.trans (hUart3.trans (hUart2.trans (hUart1.trans hUartA0)))))))
  obtain ⟨hUA9, hPc9, hT09, hOth9, hMem9, hUart9, hCmp9⟩ :=
    rr_loop_run (d := .A) (m0 := 78) hRom 4072 8 (by decide) (rrWitMem_domA bg 8 (by decide)) (rrWitMem_domA bg 9 (by decide))
      hUA8 hPc8 hSents8.2.2.2.2.2.2 (by omega) (by omega) hCmp8 (by omega) (by omega) rfl
  rw [show 9554 + 2 * 4072 = 17698 by omega] at hUA9 hPc9 hT09 hOth9 hMem9 hUart9 hCmp9
  obtain ⟨hUA10, hPc10, hReg10, hMem10, hUart10, hCmp10⟩ := rr_wit_stepA_addi 8 t0 t0 (-1#12) (by omega) (by omega) (by omega) (by decide) rfl (by decide) hUA9 hPc9 hCmp9
  rw [show 17698 + 1 = 17699 by omega] at hUA10 hPc10 hReg10 hMem10 hUart10 hCmp10
  have hSents10 :
      (afterClint 17699 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 1#5 = 0x100#64 ∧
      (afterClint 17699 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 2#5 = 0x200#64 ∧
      (afterClint 17699 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 8#5 = 0x300#64 ∧
      (afterClint 17699 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 9#5 = 0x400#64 ∧
      (afterClint 17699 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 18#5 = 0x500#64 ∧
      (afterClint 17699 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 19#5 = 0x655#64 ∧
      (afterClint 17699 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 = BitVec.ofNat 64 77 := by
    refine ⟨by rw [hReg10]; simp [show (1#5 == t0) = false by decide, hOth9 1#5 (by decide), hSents8.1],
            by rw [hReg10]; simp [show (2#5 == t0) = false by decide, hOth9 2#5 (by decide), hSents8.2.1],
            by rw [hReg10]; simp [show (8#5 == t0) = false by decide, hOth9 8#5 (by decide), hSents8.2.2.1],
            by rw [hReg10]; simp [show (9#5 == t0) = false by decide, hOth9 9#5 (by decide), hSents8.2.2.2.1],
            by rw [hReg10]; simp [show (18#5 == t0) = false by decide, hOth9 18#5 (by decide), hSents8.2.2.2.2.1],
            by rw [hReg10]; simp [show (19#5 == t0) = false by decide, hOth9 19#5 (by decide), hSents8.2.2.2.2.2.1],
            by rw [hReg10]; simp only [beq_self_eq_true, ↓reduceIte, hT09]; decide⟩
  have hMem10Eq : (afterClint 17699 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem = (afterClint 9546 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem :=
    hMem10.trans (hMem9.trans hMem8Eq)
  have hUart10Eq : (afterClint 17699 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = [] :=
    hUart10.trans (hUart9.trans hUart8Eq)
  -- SWITCH 1 (`A → B`, at `k = 17699`)
  have hSw1Step := (rr_stepUser hUA10 (rrWitnessSchedule ext 17699)).2.2.2.2 (by rw [hCmp10]; exact rr_wit_ultGe (Nat.le_refl _) (by omega))
  have hN17700 : afterClint 17700 (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext 17699) (afterClint 17699 (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
    rw [show (17700 : Nat) = 17699 + 1 by omega, afterClint_add 17699 1]; rfl
  obtain ⟨hTr1, hCause1, hMepc1, hRegs1, hMemTr1⟩ := hSw1Step
  rw [← hN17700] at hTr1 hCause1 hMepc1 hRegs1 hMemTr1
  have hUartTr1 : (afterClint 17700 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = [] := by
    rw [hN17700, (rr_stepUser hUA10 (rrWitnessSchedule ext 17699)).2.2.1]; exact hUart10Eq
  obtain ⟨n1, kind1, ho1, hPost1, hMti1, _⟩ := rr_trap_handles hTr1 (fun i => rrWitnessSchedule ext (17700 + i))
  have hK1 : kind1 = .switchOther false := by
    have h := hMti1 hCause1; rw [hMemTr1, hMem10Eq] at h; simp only [hExB0, ↓reduceIte] at h; exact h
  subst hK1
  obtain ⟨hUB1, hExA_B1, hCtxA_pc1, hCtxA_reg1, hSw1⟩ := hPost1
  have hP1 := ho1.post; dsimp only at hP1
  let kB1 := 17700 + n1
  rw [← afterClint_add 17700 n1] at hUB1 hExA_B1 hCtxA_pc1 hCtxA_reg1 hSw1
  let cmpB1 := 17700 + (n1 - 39) + 8192
  have hPcB1 : (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE := by
    rw [show kB1 = 17700 + n1 from rfl, afterClint_add 17700 n1, hP1.2.2.2.2.2.1]; dsimp only [Dom.other]
    rw [hMemTr1, hMem10Eq, hCtxB_pc0]; decide
  have hUartB1 : (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = [] := by
    rw [show kB1 = 17700 + n1 from rfl, afterClint_add 17700 n1, hP1.2.2.2.2.2.2.2.2.2.1, hUartTr1]
  have hCmpB1 : (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmpB1 := by
    rw [show kB1 = 17700 + n1 from rfl, afterClint_add 17700 n1, hP1.2.2.2.2.2.2.2.2.2.2.2, hTr1.offset, BitVec.add_zero]
    exact (BitVec.ofNat_add (17700 + (n1 - 39)) 8192).symm
  have hSw1Val : readU64 (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_SWITCH_COUNT_ADDR = 1#64 := by
    rw [hSw1, hMemTr1, hMem10Eq, hSw0]; decide
  have hTagB1 : readU64 (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
    have hMbEq : ∀ a, inMailbox a = true → (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem a = (afterClint 9546 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem a := by
      intro a ha
      rw [show kB1 = 17700 + n1 from rfl, afterClint_add 17700 n1, hP1.2.2.2.2.1]
      have hMb := (inMailbox_iff a).mp ha
      rw [writeU64_disj (.inl (by unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          writeU64_disj (.inl (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [writeCtx_outside _ .A _ _ (inMailbox_disj_ctx .A ha), hMemTr1, hMem10Eq]
    exact (readU64_slot_mb_eq (by decide) hMbEq).trans hTag0
  exact ⟨kB1, cmpB1, Nat.lt_add_of_pos_right ho1.pos, by have := ho1.bound; omega,
    by have := ho1.bound; omega, by omega, hUB1, hPcB1, hUartB1, hCmpB1, hExA_B1, hSw1Val, hTagB1,
    by rw [hCtxA_pc1, hMepc1, hPc10],
    by rw [hCtxA_reg1 1#5, hRegs1]; exact hSents10.1,
    by rw [hCtxA_reg1 2#5, hRegs1]; exact hSents10.2.1,
    by rw [hCtxA_reg1 8#5, hRegs1]; exact hSents10.2.2.1,
    by rw [hCtxA_reg1 9#5, hRegs1]; exact hSents10.2.2.2.1,
    by rw [hCtxA_reg1 18#5, hRegs1]; exact hSents10.2.2.2.2.1,
    by rw [hCtxA_reg1 19#5, hRegs1]; exact hSents10.2.2.2.2.2.1,
    by rw [hCtxA_reg1 t0, hRegs1]; exact hSents10.2.2.2.2.2.2⟩

/-- Phase 2 of witness: Domain B clobbers ALL 31 GPRs (`x1..x31`), runs its loop until timer expiry
    `cmpB1`, and Switch 2 (`B → A`) resumes Domain A with ALL 6 sentinels intact! -/
private theorem rr_witness_phase2 {bg : BitVec 64 → BitVec 8}
    {r0 : BitVec 5 → BitVec 64} {ext : Nat → BitVec 1} {kB1 cmpB1 : Nat}
    (hKB1_lo : 17700 < kB1) (hKB1_hi : kB1 ≤ 17832)
    (hCmpB1_lo : kB1 + 8153 ≤ cmpB1) (hCmpB1_hi : cmpB1 ≤ kB1 + 8192)
    (hUB1 : RRUserState .B (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)))
    (hPcB1 : (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE)
    (hUartB1 : (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = [])
    (hCmpB1 : (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmpB1)
    (hExA_B1 : readU64 (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_EXITED_A_ADDR = 0#64)
    (hSw1Val : readU64 (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_SWITCH_COUNT_ADDR = 1#64)
    (hTagB1 : readU64 (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG)
    (hCtxA_pc : ctxPc (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 9))
    (hCtxA_1 : ctxReg (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A 1#5 = 0x100#64)
    (hCtxA_2 : ctxReg (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A 2#5 = 0x200#64)
    (hCtxA_8 : ctxReg (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A 8#5 = 0x300#64)
    (hCtxA_9 : ctxReg (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A 9#5 = 0x400#64)
    (hCtxA_18 : ctxReg (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A 18#5 = 0x500#64)
    (hCtxA_19 : ctxReg (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A 19#5 = 0x655#64)
    (hCtxA_t0 : ctxReg (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A t0 = BitVec.ofNat 64 77) :
    ∃ kA2 cmpA2 remB,
      kB1 < kA2 ∧ kA2 ≤ 26160 ∧ kA2 + 8153 ≤ cmpA2 ∧ cmpA2 ≤ kA2 + 8192 ∧ 920 ≤ remB ∧ remB ≤ 940 ∧
      (∀ r : BitVec 5, r ≠ 0#5 → (afterClint (kB1 + 31) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs r = BitVec.ofNat 64 (0x400 + r.toNat)) ∧
      RRUserState .A (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)) ∧
      (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 9) ∧
      (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = [] ∧
      (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmpA2 ∧
      (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 1#5 = 0x100#64 ∧
      (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 2#5 = 0x200#64 ∧
      (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 8#5 = 0x300#64 ∧
      (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 9#5 = 0x400#64 ∧
      (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 18#5 = 0x500#64 ∧
      (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 19#5 = 0x655#64 ∧
      (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 = BitVec.ofNat 64 77 ∧
      readU64 (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
      readU64 (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_SWITCH_COUNT_ADDR = 2#64 ∧
      readU64 (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧
      ((ctxPc (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .B = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 33) ∧
        ctxReg (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .B t0 = BitVec.ofNat 64 remB) ∨
       (ctxPc (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .B = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 34) ∧
        ctxReg (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .B t0 = BitVec.ofNat 64 (remB - 1))) := by
  have hRom := rrWitMem_romLoaded bg
  have hBClobWords : ∀ j, j < 31 → readU32 (rrWitMem bg) (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * j)) =
      encAddi (BitVec.ofNat 5 (j + 1)) x0 (BitVec.ofNat 12 (0x401 + j)) := fun j hj => by
    rw [rrWitMem_domB bg j (by omega)]; unfold rrWitnessDomB
    rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]
  obtain ⟨hUB_c, hPcB_c, hClob31, hMemB_c, hUartB_c, hCmpB_c⟩ :=
    rr_domB_clobber31 hRom hBClobWords hUB1 hPcB1 hCmpB1 (by omega) (by omega) rfl
  obtain ⟨hUB_s1, hPcB_s1, hRegB_s1, hMemB_s1, hUartB_s1, hCmpB_s1⟩ := by
    have hW' : readU32 (afterClint (kB1 + 31) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 31)) = encLui t0 1#20 :=
      (rr_domCode_word_preserved (d := .B) hRom r0 (rrWitnessSchedule ext) (kB1 + 31) (by decide)).trans (rrWitMem_domB bg 31 (by decide))
    have h := rr_step_lui hUB_c (rrWitnessSchedule ext (kB1 + 31)) (by rw [hCmpB_c]; exact rr_wit_ultLt (by omega) (by omega)) (by decide) hPcB_c t0 1#20 (by decide) hW' (by decide)
    have hN : afterClint (kB1 + 32) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext (kB1 + 31)) (afterClint (kB1 + 31) (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
      rw [show kB1 + 32 = (kB1 + 31) + 1 by omega, afterClint_add (kB1 + 31) 1]; rfl
    rw [← hN] at h
    have hPc' : (afterClint (kB1 + 32) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 32) := by rw [h.2.1, hPcB_c]; decide
    exact And.intro h.1 (And.intro hPc' (And.intro h.2.2.1 (And.intro (h.2.2.2.1.trans hMemB_c) (And.intro (h.2.2.2.2.1.trans hUartB_c) (h.2.2.2.2.2.trans hCmpB_c)))))
  obtain ⟨hUB_s2, hPcB_s2, hRegB_s2, hMemB_s2, hUartB_s2, hCmpB_s2⟩ := by
    have hW' : readU32 (afterClint (kB1 + 32) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 32)) = encAddi t0 t0 904#12 :=
      (rr_domCode_word_preserved (d := .B) hRom r0 (rrWitnessSchedule ext) (kB1 + 32) (by decide)).trans (rrWitMem_domB bg 32 (by decide))
    have h := rr_step_addi hUB_s1 (rrWitnessSchedule ext (kB1 + 32)) (by rw [hCmpB_s1]; exact rr_wit_ultLt (by omega) (by omega)) (by decide) hPcB_s1 t0 t0 904#12 (by decide) hW' (by decide)
    have hN : afterClint (kB1 + 33) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext (kB1 + 32)) (afterClint (kB1 + 32) (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
      rw [show kB1 + 33 = (kB1 + 32) + 1 by omega, afterClint_add (kB1 + 32) 1]; rfl
    rw [← hN] at h
    have hPc' : (afterClint (kB1 + 33) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 33) := by rw [h.2.1, hPcB_s1]; decide
    exact And.intro h.1 (And.intro hPc' (And.intro h.2.2.1 (And.intro (h.2.2.2.1.trans hMemB_s1) (And.intro (h.2.2.2.2.1.trans hUartB_s1) (h.2.2.2.2.2.trans hCmpB_s1)))))
  have hT0_B0 : (afterClint (kB1 + 33) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 = BitVec.ofNat 64 5000 := by
    rw [hRegB_s2, hRegB_s1]; simp only [beq_self_eq_true, ↓reduceIte]; decide
  let itersB1 := (cmpB1 - (kB1 + 33)) / 2
  let remB1 := 5000 - itersB1
  obtain ⟨hUB_l1, hPcB_l1, hT0_Bl1, _, hMemB_l1, hUartB_l1, hCmpB_l1⟩ :=
    rr_loop_run (d := .B) (m0 := remB1) hRom itersB1 33 (by decide) (rrWitMem_domB bg 33 (by decide)) (rrWitMem_domB bg 34 (by decide))
      hUB_s2 hPcB_s2 (by rw [hT0_B0]; congr 1; omega) (by omega) (by omega) hCmpB_s2 (by omega) (by omega) rfl
  have hAtCmpB1 :
      RRUserState .B (afterClint cmpB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)) ∧
      (afterClint cmpB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem = (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem ∧
      (afterClint cmpB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = [] ∧
      (afterClint cmpB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmpB1 ∧
      (((afterClint cmpB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 33) ∧
        (afterClint cmpB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 = BitVec.ofNat 64 remB1) ∨
       ((afterClint cmpB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 34) ∧
        (afterClint cmpB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 = BitVec.ofNat 64 (remB1 - 1))) := by
    by_cases hEven : kB1 + 33 + 2 * itersB1 = cmpB1
    · have hSt : afterClint cmpB1 (rrWitMem bg) r0 (rrWitnessSchedule ext) =
          afterClint (kB1 + 33 + 2 * itersB1) (rrWitMem bg) r0 (rrWitnessSchedule ext) := by rw [hEven]
      rw [hSt]
      exact ⟨hUB_l1, hMemB_l1.trans hMemB_s2, hUartB_l1.trans (hUartB_s2.trans hUartB1), hCmpB_l1, .inl ⟨hPcB_l1, hT0_Bl1⟩⟩
    · have hOdd : kB1 + 33 + 2 * itersB1 + 1 = cmpB1 := by omega
      have hW' : readU32 (afterClint (kB1 + 33 + 2 * itersB1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 33)) = encAddi t0 t0 (-1#12) :=
        (rr_domCode_word_preserved (d := .B) hRom r0 (rrWitnessSchedule ext) (kB1 + 33 + 2 * itersB1) (by decide)).trans (rrWitMem_domB bg 33 (by decide))
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rr_step_addi hUB_l1 (rrWitnessSchedule ext (kB1 + 33 + 2 * itersB1))
        (by rw [hCmpB_l1]; exact rr_wit_ultLt (by omega) (by omega)) (by decide) hPcB_l1 t0 t0 (-1#12) (by decide) hW' (by decide)
      have hN : afterClint cmpB1 (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext (kB1 + 33 + 2 * itersB1)) (afterClint (kB1 + 33 + 2 * itersB1) (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
        rw [← hOdd, afterClint_add (kB1 + 33 + 2 * itersB1) 1]; rfl
      rw [← hN] at h1 h2 h3 h4 h5 h6
      refine ⟨h1, h4.trans (hMemB_l1.trans hMemB_s2), h5.trans (hUartB_l1.trans (hUartB_s2.trans hUartB1)), h6.trans hCmpB_l1,
        .inr ⟨by rw [h2, hPcB_l1]; decide, ?_⟩⟩
      rw [h3]; simp only [beq_self_eq_true, ↓reduceIte, hT0_Bl1, show signExtend12 (-1#12) = (-1#64 : BitVec 64) by decide]
      rw [show remB1 = (remB1 - 1) + 1 by omega, BitVec.ofNat_add, BitVec.add_assoc,
          show BitVec.ofNat 64 1 + (-1#64 : BitVec 64) = 0#64 by decide, BitVec.add_zero]
      congr 1
  obtain ⟨hUB_e1, hMemB_e1, hUartB_e1, hCmpB_e1, hStateB_e1⟩ := hAtCmpB1
  -- SWITCH 2 (`B → A`, at `cmpB1`)
  have hSw2Step := (rr_stepUser hUB_e1 (rrWitnessSchedule ext cmpB1)).2.2.2.2 (by rw [hCmpB_e1]; exact rr_wit_ultGe (Nat.le_refl _) (by omega))
  have hNCmpB1 : afterClint (cmpB1 + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext cmpB1) (afterClint cmpB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
    rw [afterClint_add cmpB1 1]; rfl
  obtain ⟨hTr2, hCause2, hMepc2, hRegs2, hMemTr2⟩ := hSw2Step
  rw [← hNCmpB1] at hTr2 hCause2 hMepc2 hRegs2 hMemTr2
  have hUartTr2 : (afterClint (cmpB1 + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = [] := by
    rw [hNCmpB1, (rr_stepUser hUB_e1 (rrWitnessSchedule ext cmpB1)).2.2.1]; exact hUartB_e1
  obtain ⟨n2, kind2, ho2, hPost2, hMti2, _⟩ := rr_trap_handles hTr2 (fun i => rrWitnessSchedule ext (cmpB1 + 1 + i))
  have hK2 : kind2 = .switchOther false := by
    have h := hMti2 hCause2; dsimp only [Dom.other, exitedAddr] at h
    rw [hMemTr2, hMemB_e1] at h; simp only [hExA_B1, ↓reduceIte] at h; exact h
  subst hK2
  obtain ⟨hUA2, hExB_A2, hCtxB_pc2, hCtxB_reg2, hSw2⟩ := hPost2
  have hP2 := ho2.post; dsimp only at hP2
  let kA2 := cmpB1 + 1 + n2
  rw [← afterClint_add (cmpB1 + 1) n2] at hUA2 hExB_A2 hCtxB_pc2 hCtxB_reg2 hSw2
  let cmpA2 := cmpB1 + 1 + (n2 - 39) + 8192
  have hPcA2 : (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 9) := by
    rw [show kA2 = cmpB1 + 1 + n2 from rfl, afterClint_add (cmpB1 + 1) n2, hP2.2.2.2.2.2.1]; dsimp only [Dom.other]
    rw [hMemTr2, hMemB_e1, hCtxA_pc]; decide
  have hRegA2 : ∀ r, (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs r = ctxReg (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .A r := fun r => by
    rw [show kA2 = cmpB1 + 1 + n2 from rfl, afterClint_add (cmpB1 + 1) n2, hP2.2.2.2.2.2.2.1 r]; dsimp only [Dom.other]
    rw [hMemTr2, hMemB_e1]
  have hUartA2 : (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = [] := by
    rw [show kA2 = cmpB1 + 1 + n2 from rfl, afterClint_add (cmpB1 + 1) n2, hP2.2.2.2.2.2.2.2.2.2.1, hUartTr2]
  have hCmpA2 : (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmpA2 := by
    rw [show kA2 = cmpB1 + 1 + n2 from rfl, afterClint_add (cmpB1 + 1) n2, hP2.2.2.2.2.2.2.2.2.2.2.2, hTr2.offset, BitVec.add_zero]
    exact (BitVec.ofNat_add (cmpB1 + 1 + (n2 - 39)) 8192).symm
  have hSw2Val : readU64 (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_SWITCH_COUNT_ADDR = 2#64 := by
    rw [hSw2, hMemTr2, hMemB_e1, hSw1Val]; decide
  have hTagA2 : readU64 (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
    have hMbEq : ∀ a, inMailbox a = true → (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem a = (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem a := by
      intro a ha; rw [show kA2 = cmpB1 + 1 + n2 from rfl, afterClint_add (cmpB1 + 1) n2, hP2.2.2.2.2.1]
      have hMb := (inMailbox_iff a).mp ha
      rw [writeU64_disj (.inl (by unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          writeU64_disj (.inl (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [writeCtx_outside _ .B _ _ (inMailbox_disj_ctx .B ha), hMemTr2, hMemB_e1]
    exact (readU64_slot_mb_eq (by decide) hMbEq).trans hTagB1
  refine ⟨kA2, cmpA2, remB1, by have := ho2.pos; omega, by have := ho2.bound; omega,
    by have := ho2.bound; omega, by omega, by omega, by omega, hClob31, hUA2, hPcA2, hUartA2, hCmpA2,
    (hRegA2 1#5).trans hCtxA_1, (hRegA2 2#5).trans hCtxA_2, (hRegA2 8#5).trans hCtxA_8,
    (hRegA2 9#5).trans hCtxA_9, (hRegA2 18#5).trans hCtxA_18, (hRegA2 19#5).trans hCtxA_19,
    (hRegA2 t0).trans hCtxA_t0, hExB_A2, hSw2Val, hTagA2, ?_⟩
  rcases hStateB_e1 with ⟨hP, hT⟩ | ⟨hP, hT⟩
  · exact .inl ⟨hCtxB_pc2.trans (hMepc2.trans hP), (hCtxB_reg2 t0).trans ((congrFun hRegs2 t0).trans hT)⟩
  · exact .inr ⟨hCtxB_pc2.trans (hMepc2.trans hP), (hCtxB_reg2 t0).trans ((congrFun hRegs2 t0).trans hT)⟩

/-- Phase 3 of witness: Domain A finishes 77 loop iterations, sums its 6 preserved sentinel
    registers to `0x1555`, stores `0x1555` at `PA 0x80003000`, sends strict-MAC IPC (`"IPC_"`),
    and exits via `SYS_EXIT` → Switch 3 (`A → B`, `SWITCH_COUNT = 3`, `EXITED_A = 1`)! -/
private theorem rr_witness_phase3 {bg : BitVec 64 → BitVec 8}
    {r0 : BitVec 5 → BitVec 64} {ext : Nat → BitVec 1} {kA2 cmpA2 remB : Nat}
    (hKA2_hi : kA2 ≤ 26160) (hCmpA2_lo : kA2 + 8153 ≤ cmpA2) (hCmpA2_hi : cmpA2 ≤ kA2 + 8192)
    (hUA2 : RRUserState .A (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)))
    (hPcA2 : (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 9))
    (hUartA2 : (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = [])
    (hCmpA2 : (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmpA2)
    (hR1 : (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 1#5 = 0x100#64)
    (hR2 : (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 2#5 = 0x200#64)
    (hR8 : (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 8#5 = 0x300#64)
    (hR9 : (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 9#5 = 0x400#64)
    (hR18 : (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 18#5 = 0x500#64)
    (hR19 : (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 19#5 = 0x655#64)
    (hRt0 : (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 = BitVec.ofNat 64 77)
    (hExB_A2 : readU64 (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_EXITED_B_ADDR = 0#64)
    (hSw2Val : readU64 (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_SWITCH_COUNT_ADDR = 2#64)
    (hTagA2 : readU64 (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG)
    (hCtxB_A2 :
      (ctxPc (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .B = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 33) ∧
       ctxReg (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .B t0 = BitVec.ofNat 64 remB) ∨
      (ctxPc (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .B = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 34) ∧
       ctxReg (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .B t0 = BitVec.ofNat 64 (remB - 1))) :
    ∃ kB2 cmpB2,
      kA2 < kB2 ∧ kB2 ≤ 26600 ∧ kB2 + 8153 ≤ cmpB2 ∧ cmpB2 < 2 ^ 64 ∧
      RRUserState .B (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)) ∧
      (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = textIpc ∧
      (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmpB2 ∧
      readU64 (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_EXITED_A_ADDR = 1#64 ∧
      readU64 (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_SWITCH_COUNT_ADDR = 3#64 ∧
      readU64 (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem 0x80003000#64 = 0x1555#64 ∧
      readU64 (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem STAGE3_IPC_MSG_ADDR = 0x1555#64 ∧
      readU64 (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 0x1555#64 ∧
      (((afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 33) ∧
        (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 = BitVec.ofNat 64 remB) ∨
       ((afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 34) ∧
        (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 = BitVec.ofNat 64 (remB - 1))) := by
  have hRom := rrWitMem_romLoaded bg
  obtain ⟨hUA2_1, hPcA2_1, hRegA2_1, hMemA2_1, hUartA2_1, hCmpA2_1⟩ := by
    have hW' : readU32 (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 9)) = encBne t0 x0 (-4#13) :=
      (rr_domCode_word_preserved (d := .A) hRom r0 (rrWitnessSchedule ext) kA2 (by decide)).trans (rrWitMem_domA bg 9 (by decide))
    have h := rr_step_bne_m4 hUA2 (rrWitnessSchedule ext kA2) (by rw [hCmpA2]; exact rr_wit_ultLt (by omega) (by omega)) (by decide) hPcA2 hW'
    have hN : afterClint (kA2 + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext kA2) (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
      rw [afterClint_add kA2 1]; rfl
    rw [← hN] at h
    have hNe0 : ((afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 != 0#64) = true := by rw [hRt0]; decide
    have hPc' : (afterClint (kA2 + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 8) := by
      rw [h.2.1, hNe0]; simp only [↓reduceIte, hPcA2]; decide
    exact And.intro h.1 (And.intro hPc' (And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro (h.2.2.2.2.1.trans hUartA2) (h.2.2.2.2.2.trans hCmpA2)))))
  obtain ⟨hUA2_l, hPcA2_l, hT0A2_l, hOthA2_l, hMemA2_l, hUartA2_l, hCmpA2_l⟩ :=
    rr_loop_run (d := .A) (m0 := 1) hRom 76 8 (by decide) (rrWitMem_domA bg 8 (by decide)) (rrWitMem_domA bg 9 (by decide))
      hUA2_1 hPcA2_1 (by rw [hRegA2_1, hRt0]) (by decide) (by decide) hCmpA2_1 (by omega) (by omega) rfl
  rw [show kA2 + 1 + 2 * 76 = kA2 + 153 by omega] at hUA2_l hPcA2_l hT0A2_l hOthA2_l hMemA2_l hUartA2_l hCmpA2_l
  obtain ⟨hUA2_d, hPcA2_d, hRegA2_d, hMemA2_d, hUartA2_d, hCmpA2_d⟩ :=
    rr_wit_stepA_addi 8 t0 t0 (-1#12) (by decide) (by omega) (by omega) (by decide) rfl (by decide) hUA2_l hPcA2_l hCmpA2_l
  rw [show kA2 + 153 + 1 = kA2 + 154 by omega] at hUA2_d hPcA2_d hRegA2_d hMemA2_d hUartA2_d hCmpA2_d
  obtain ⟨hUA2_f, hPcA2_f, hRegA2_f, hMemA2_f, hUartA2_f, hCmpA2_f⟩ := by
    have hW' : readU32 (afterClint (kA2 + 154) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 9)) = encBne t0 x0 (-4#13) :=
      (rr_domCode_word_preserved (d := .A) hRom r0 (rrWitnessSchedule ext) (kA2 + 154) (by decide)).trans (rrWitMem_domA bg 9 (by decide))
    have h := rr_step_bne_m4 hUA2_d (rrWitnessSchedule ext (kA2 + 154)) (by rw [hCmpA2_d]; exact rr_wit_ultLt (by omega) (by omega)) (by decide) hPcA2_d hW'
    have hN : afterClint (kA2 + 155) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext (kA2 + 154)) (afterClint (kA2 + 154) (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
      rw [show kA2 + 155 = (kA2 + 154) + 1 by omega, afterClint_add (kA2 + 154) 1]; rfl
    rw [← hN] at h
    have hEq0 : ((afterClint (kA2 + 154) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 != 0#64) = false := by
      rw [hRegA2_d]; simp only [beq_self_eq_true, ↓reduceIte, hT0A2_l]; decide
    have hPc' : (afterClint (kA2 + 155) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 10) := by
      rw [h.2.1, hEq0]; simp only [Bool.false_eq_true, ↓reduceIte, hPcA2_d]; decide
    exact And.intro h.1 (And.intro hPc'
      (And.intro h.2.2.1 (And.intro (h.2.2.2.1.trans (hMemA2_d.trans (hMemA2_l.trans hMemA2_1)))
      (And.intro (h.2.2.2.2.1.trans (hUartA2_d.trans (hUartA2_l.trans hUartA2_1))) (h.2.2.2.2.2.trans hCmpA2_d)))))
  have hSentsA2_f : ∀ r, r ≠ t0 → (afterClint (kA2 + 155) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs r = (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs r := fun r hr => by
    rw [hRegA2_f, hRegA2_d]; simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]
    rw [hOthA2_l r hr, hRegA2_1]
  obtain ⟨hU_a1, hP_a1, hR_a1, hM_a1, hT_a1, hC_a1⟩ := rr_wit_stepA_add 10 a0 1#5 2#5 (by decide) (by omega) (by omega) (by decide) rfl (by decide) hUA2_f hPcA2_f hCmpA2_f
  obtain ⟨hU_a2, hP_a2, hR_a2, hM_a2, hT_a2, hC_a2⟩ := rr_wit_stepA_add 11 a0 a0 8#5 (by decide) (by omega) (by omega) (by decide) rfl (by decide) hU_a1 hP_a1 hC_a1
  obtain ⟨hU_a3, hP_a3, hR_a3, hM_a3, hT_a3, hC_a3⟩ := rr_wit_stepA_add 12 a0 a0 9#5 (by decide) (by omega) (by omega) (by decide) rfl (by decide) hU_a2 hP_a2 hC_a2
  obtain ⟨hU_a4, hP_a4, hR_a4, hM_a4, hT_a4, hC_a4⟩ := rr_wit_stepA_add 13 a0 a0 18#5 (by decide) (by omega) (by omega) (by decide) rfl (by decide) hU_a3 hP_a3 hC_a3
  obtain ⟨hU_a5, hP_a5, hR_a5, hM_a5, hT_a5, hC_a5⟩ := rr_wit_stepA_add 14 a0 a0 19#5 (by decide) (by omega) (by omega) (by decide) rfl (by decide) hU_a4 hP_a4 hC_a4
  rw [show kA2 + 155 + 1 + 1 + 1 + 1 + 1 = kA2 + 160 by omega] at hU_a5 hP_a5 hR_a5 hM_a5 hT_a5 hC_a5
  have hA0_1555 : (afterClint (kA2 + 160) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs a0 = 0x1555#64 := by
    simp only [hR_a5, hR_a4, hR_a3, hR_a2, hR_a1, beq_self_eq_true, ↓reduceIte,
      show (8#5 == a0) = false by decide, show (9#5 == a0) = false by decide,
      show (18#5 == a0) = false by decide, show (19#5 == a0) = false by decide, Bool.false_eq_true,
      hSentsA2_f 1#5 (by decide), hSentsA2_f 2#5 (by decide), hSentsA2_f 8#5 (by decide),
      hSentsA2_f 9#5 (by decide), hSentsA2_f 18#5 (by decide), hSentsA2_f 19#5 (by decide),
      hR1, hR2, hR8, hR9, hR18, hR19]
    decide
  obtain ⟨hU_l3, hP_l3, hR_l3, hM_l3, hT_l3, hC_l3⟩ := by
    have hW' : readU32 (afterClint (kA2 + 160) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 15)) = encLui t1 3#20 :=
      (rr_domCode_word_preserved (d := .A) hRom r0 (rrWitnessSchedule ext) (kA2 + 160) (by decide)).trans (rrWitMem_domA bg 15 (by decide))
    have h := rr_step_lui hU_a5 (rrWitnessSchedule ext (kA2 + 160)) (by rw [hC_a5]; exact rr_wit_ultLt (by omega) (by omega)) (by decide) hP_a5 t1 3#20 (by decide) hW' (by decide)
    have hN : afterClint (kA2 + 161) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext (kA2 + 160)) (afterClint (kA2 + 160) (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
      rw [show kA2 + 161 = (kA2 + 160) + 1 by omega, afterClint_add (kA2 + 160) 1]; rfl
    rw [← hN] at h
    have hPc' : (afterClint (kA2 + 161) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 16) := by rw [h.2.1, hP_a5]; decide
    exact And.intro h.1 (And.intro hPc' (And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro h.2.2.2.2.1 (h.2.2.2.2.2.trans hC_a5)))))
  obtain ⟨hU_sdA, hP_sdA, hR_sdA, hM_sdA, hT_sdA, hC_sdA⟩ := by
    have hW' : readU32 (afterClint (kA2 + 161) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 16)) = encSd t1 a0 0#12 :=
      (rr_domCode_word_preserved (d := .A) hRom r0 (rrWitnessSchedule ext) (kA2 + 161) (by decide)).trans (rrWitMem_domA bg 16 (by decide))
    have hT1v : (afterClint (kA2 + 161) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t1 = 0x3000#64 := by rw [hR_l3]; simp only [beq_self_eq_true, ↓reduceIte]; decide
    have h := rr_step_sd0 hU_l3 (rrWitnessSchedule ext (kA2 + 161)) (by rw [hC_l3]; exact rr_wit_ultLt (by omega) (by omega)) (by decide) hP_l3 hT1v hW'
    have hN : afterClint (kA2 + 162) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext (kA2 + 161)) (afterClint (kA2 + 161) (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
      rw [show kA2 + 162 = (kA2 + 161) + 1 by omega, afterClint_add (kA2 + 161) 1]; rfl
    rw [← hN] at h
    have hPc' : (afterClint (kA2 + 162) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 17) := by rw [h.2.1, hP_l3]; decide
    exact And.intro h.1 (And.intro hPc' (And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro h.2.2.2.2.1 (h.2.2.2.2.2.trans hC_l3)))))
  have hA0_sdA : (afterClint (kA2 + 162) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs a0 = 0x1555#64 := by
    rw [hR_sdA, hR_l3]; simp [show (a0 == t1) = false by decide, hA0_1555]
  have hMemPreSdA : (afterClint (kA2 + 161) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem = (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem :=
    hM_l3.trans (hM_a5.trans (hM_a4.trans (hM_a3.trans (hM_a2.trans (hM_a1.trans hMemA2_f)))))
  have hUartPreSend : (afterClint (kA2 + 162) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = [] :=
    hT_sdA.trans (hT_l3.trans (hT_a5.trans (hT_a4.trans (hT_a3.trans (hT_a2.trans (hT_a1.trans hUartA2_f))))))
  obtain ⟨hU_a7s, hP_a7s, hR_a7s, hM_a7s, hT_a7s, hC_a7s⟩ :=
    rr_wit_stepA_addi 17 a7 x0 3#12 (by decide) (by omega) (by omega) (by decide) rfl (by decide) hU_sdA hP_sdA hC_sdA
  rw [show kA2 + 162 + 1 = kA2 + 163 by omega] at hU_a7s hP_a7s hR_a7s hM_a7s hT_a7s hC_a7s
  obtain ⟨hTrS, hCauseS, hMepcS, hRegsS, hMemS, hUartS, hCmpS⟩ := by
    have hW' : readU32 (afterClint (kA2 + 163) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 18)) = encEcall :=
      (rr_domCode_word_preserved (d := .A) hRom r0 (rrWitnessSchedule ext) (kA2 + 163) (by decide)).trans (rrWitMem_domA bg 18 (by decide))
    have h := rr_step_ecall hU_a7s (rrWitnessSchedule ext (kA2 + 163)) (by rw [hC_a7s]; exact rr_wit_ultLt (by omega) (by omega)) (by decide) hP_a7s hW'
    have hN : afterClint (kA2 + 164) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext (kA2 + 163)) (afterClint (kA2 + 163) (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
      rw [show kA2 + 164 = (kA2 + 163) + 1 by omega, afterClint_add (kA2 + 163) 1]; rfl
    rw [← hN] at h; exact h
  obtain ⟨nS, kindS, hoS, hPostS, _, _, _, hSendS, _, _⟩ := rr_trap_handles hTrS (fun i => rrWitnessSchedule ext (kA2 + 164 + i))
  have hA7S : (afterClint (kA2 + 164) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs a7 = SYS_IPC_SEND_MAC := by
    rw [hRegsS, hR_a7s]; simp only [beq_self_eq_true, ↓reduceIte]; rw [show x0 = 0#5 from rfl, hU_sdA.x0]; decide
  have hA0S : (afterClint (kA2 + 164) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs a0 = 0x1555#64 := by
    rw [hRegsS, hR_a7s]; simp only [show (a0 == a7) = false by decide, Bool.false_eq_true, ↓reduceIte, hA0_sdA]
  have hTagS : readU64 (afterClint (kA2 + 164) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
    rw [hMemS, hM_a7s, hM_sdA, Isolation.readU64_off (by decide) (by decide) (by decide), hMemPreSdA]; exact hTagA2
  have hSendRes := hSendS rfl hCauseS hA7S
  rw [hTagS, hA0S] at hSendRes; simp only [show BitVec.ult 0x1555#64 P61_BV = true by decide, and_self, ↓reduceIte] at hSendRes
  obtain ⟨hKindS, _, hMsgSent, hTagSent⟩ := hSendRes
  subst hKindS
  let kAS := kA2 + 164 + nS
  rw [← afterClint_add (kA2 + 164) nS] at hPostS hMsgSent hTagSent
  have hPS := hoS.post; dsimp only at hPS
  have hPcAS : (afterClint kAS (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 19) := by
    rw [show kAS = kA2 + 164 + nS from rfl, afterClint_add (kA2 + 164) nS, (hPS.2.2.2.2.2.2.2.2 rfl).1, hMepcS, hP_a7s]; decide
  have hUartAS : (afterClint kAS (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = textIpc := by
    rw [show kAS = kA2 + 164 + nS from rfl, afterClint_add (kA2 + 164) nS, hPS.2.2.2.2.1, hUartS, hT_a7s, hUartPreSend]; rfl
  have hCmpAS : (afterClint kAS (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmpA2 := by
    rw [show kAS = kA2 + 164 + nS from rfl, afterClint_add (kA2 + 164) nS, hPS.2.2.2.2.2.2.1, hCmpS, hC_a7s]; rfl
  have hMem3000_AS : readU64 (afterClint kAS (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem 0x80003000#64 = 0x1555#64 := by
    have hOut : ∀ j, j < 8 →
        (runClint nS (fun i => rrWitnessSchedule ext (kA2 + 164 + i)) (afterClint (kA2 + 164) (rrWitMem bg) r0 (rrWitnessSchedule ext))).irq.base.mem (0x80003000#64 + BitVec.ofNat 64 j) =
        (afterClint (kA2 + 164) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (0x80003000#64 + BitVec.ofNat 64 j) := fun j hj =>
      hoS.outMem nS (Nat.le_refl _) (0x80003000#64 + BitVec.ofNat 64 j)
        (runWritable_disjoint_fixed .A (.inl (by rw [own_nat]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    rw [show kAS = kA2 + 164 + nS from rfl, afterClint_add (kA2 + 164) nS, readU64_congr hOut, hMemS, hM_a7s, hM_sdA]
    simp only [↓reduceIte]; rw [Isolation.readU64_on, hR_l3]; simp [show (a0 == t1) = false by decide, hA0_1555]
  have hSwAS : readU64 (afterClint kAS (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_SWITCH_COUNT_ADDR = 2#64 := by
    have hEq := readU64_slot_meta_eq (slot := RR_SWITCH_COUNT_ADDR) (by decide) fun a ha =>
      (hPS.2.2.2.2.2.2.2.2 rfl).2.2.1 a (inSchedMeta_disj_mb ha) (inSchedMeta_disj_ctx .A ha)
    rw [show kAS = kA2 + 164 + nS from rfl, afterClint_add (kA2 + 164) nS, hEq, hMemS, hM_a7s, hM_sdA,
        Isolation.readU64_off (by decide) (by decide) (by decide), hMemPreSdA]; exact hSw2Val
  have hExB_AS : readU64 (afterClint kAS (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_EXITED_B_ADDR = 0#64 := by
    have hEq := readU64_slot_meta_eq (slot := RR_EXITED_B_ADDR) (by decide) fun a ha =>
      (hPS.2.2.2.2.2.2.2.2 rfl).2.2.1 a (inSchedMeta_disj_mb ha) (inSchedMeta_disj_ctx .A ha)
    rw [show kAS = kA2 + 164 + nS from rfl, afterClint_add (kA2 + 164) nS, hEq, hMemS, hM_a7s, hM_sdA,
        Isolation.readU64_off (by decide) (by decide) (by decide), hMemPreSdA]; exact hExB_A2
  have hCtxB_AS : ctxPc (afterClint kAS (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .B = ctxPc (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .B ∧
      ctxReg (afterClint kAS (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .B t0 = ctxReg (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .B t0 := by
    have hEq := ctx_eq_of_bytes (d := .B)
      (m1 := (afterClint kAS (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem)
      (m2 := (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem) fun a ha => by
      rw [show kAS = kA2 + 164 + nS from rfl, afterClint_add (kA2 + 164) nS]
      have h1 := hoS.outMem nS (Nat.le_refl _) a (runWritable_disjoint_fixed .A (.inr (.inr (.inr (.inr (.inr (.inr ha)))))))
      rw [h1, hMemS, hM_a7s, hM_sdA]; simp only [↓reduceIte]
      rw [inCtx_iff] at ha; dsimp only [ctxBase, RR_CTX_B_BASE] at ha
      rw [writeU64_disj (.inl (by simp only [BitVec.toNat_ofNat] at ha ⊢; omega)) (by decide), hMemPreSdA]
    exact ⟨hEq.1, hEq.2 t0⟩
  -- `addi a7, x0, 5; ecall` (`SYS_EXIT`) → SWITCH 3 (`A → B`)
  obtain ⟨hU_a7e, hP_a7e, hR_a7e, hM_a7e, hT_a7e, hC_a7e⟩ :=
    rr_wit_stepA_addi 19 a7 x0 5#12 (by decide) (by have := hoS.bound; omega) (by omega) (by decide) rfl (by decide) hPostS hPcAS hCmpAS
  obtain ⟨hTrE, hCauseE, _, hRegsE, hMemE, hUartE, _⟩ := by
    have hW' : readU32 (afterClint (kAS + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 20)) = encEcall :=
      (rr_domCode_word_preserved (d := .A) hRom r0 (rrWitnessSchedule ext) (kAS + 1) (by decide)).trans (rrWitMem_domA bg 20 (by decide))
    have h := rr_step_ecall hU_a7e (rrWitnessSchedule ext (kAS + 1)) (by rw [hC_a7e]; exact rr_wit_ultLt (by have := hoS.bound; omega) (by omega)) (by decide) hP_a7e hW'
    have hN : afterClint (kAS + 2) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext (kAS + 1)) (afterClint (kAS + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
      rw [show kAS + 2 = (kAS + 1) + 1 by omega, afterClint_add (kAS + 1) 1]; rfl
    rw [← hN] at h; exact h
  obtain ⟨nE, kindE, hoE, hPostE, _, hExitE, _, _, _, _⟩ := rr_trap_handles hTrE (fun i => rrWitnessSchedule ext (kAS + 2 + i))
  have hA7E : (afterClint (kAS + 2) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs a7 = SYS_EXIT := by
    rw [hRegsE, hR_a7e]; simp only [beq_self_eq_true, ↓reduceIte]; rw [show x0 = 0#5 from rfl, hPostS.x0]; decide
  have hKindE : kindE = .switchOther true := by
    have h := hExitE hCauseE hA7E; dsimp only [Dom.other, exitedAddr] at h
    rw [hMemE, hM_a7e] at h; rw [show kA2 + 164 + nS = kAS from rfl] at h; simp only [hExB_AS, ↓reduceIte] at h; exact h
  subst hKindE
  obtain ⟨hUB2, hExA_B2, _, _, hSw3⟩ := hPostE
  have hPE := hoE.post; dsimp only at hPE
  let kB2 := kAS + 2 + nE
  rw [← afterClint_add (kAS + 2) nE] at hUB2 hExA_B2 hSw3
  let cmpB2 := kAS + 2 + (nE - 39) + 8192
  have hCmpB2 : (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmpB2 := by
    rw [show kB2 = kAS + 2 + nE from rfl, afterClint_add (kAS + 2) nE, hPE.2.2.2.2.2.2.2.2.2.2.2, hTrE.offset, BitVec.add_zero]
    exact (BitVec.ofNat_add (kAS + 2 + (nE - 39)) 8192).symm
  have hUartB2 : (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = textIpc := by
    rw [show kB2 = kAS + 2 + nE from rfl, afterClint_add (kAS + 2) nE, hPE.2.2.2.2.2.2.2.2.2.1, hUartE, hT_a7e, hUartAS]
  have hSw3Val : readU64 (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_SWITCH_COUNT_ADDR = 3#64 := by
    rw [hSw3, hMemE, hM_a7e, hSwAS]; decide
  have hMem3000_B2 : readU64 (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem 0x80003000#64 = 0x1555#64 := by
    have hOut : ∀ j, j < 8 →
        (runClint nE (fun i => rrWitnessSchedule ext (kAS + 2 + i)) (afterClint (kAS + 2) (rrWitMem bg) r0 (rrWitnessSchedule ext))).irq.base.mem (0x80003000#64 + BitVec.ofNat 64 j) =
        (afterClint (kAS + 2) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (0x80003000#64 + BitVec.ofNat 64 j) := fun j hj =>
      hoE.outMem nE (Nat.le_refl _) (0x80003000#64 + BitVec.ofNat 64 j)
        (runWritable_disjoint_fixed .A (.inl (by rw [own_nat]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    rw [show kB2 = kAS + 2 + nE from rfl, afterClint_add (kAS + 2) nE, readU64_congr hOut, hMemE, hM_a7e]; exact hMem3000_AS
  have hMbB2 : readU64 (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem STAGE3_IPC_MSG_ADDR = 0x1555#64 ∧
      readU64 (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 0x1555#64 := by
    have hMbEq : ∀ a, inMailbox a = true → (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem a = (afterClint kAS (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem a := by
      intro a ha; rw [show kB2 = kAS + 2 + nE from rfl, afterClint_add (kAS + 2) nE, hPE.2.2.2.2.1]
      have hMb := (inMailbox_iff a).mp ha
      rw [writeU64_disj (.inl (by unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          writeU64_disj (.inl (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
      simp only [↓reduceIte]
      rw [writeU64_disj (.inl (by unfold RR_EXITED_A_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          writeCtx_outside _ .A _ _ (inMailbox_disj_ctx .A ha), hMemE, hM_a7e]
    exact ⟨(readU64_slot_mb_eq (by decide) hMbEq).trans hMsgSent, (readU64_slot_mb_eq (by decide) hMbEq).trans hTagSent⟩
  have hPcB2Eq : (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = legalEpc (ctxPc (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .B) := by
    rw [show kB2 = kAS + 2 + nE from rfl, afterClint_add (kAS + 2) nE, hPE.2.2.2.2.2.1]; dsimp only [Dom.other]
    rw [hMemE, hM_a7e, show kA2 + 164 + nS = kAS from rfl, hCtxB_AS.1]
  have hT0B2Eq : (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 = ctxReg (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem .B t0 := by
    rw [show kB2 = kAS + 2 + nE from rfl, afterClint_add (kAS + 2) nE, hPE.2.2.2.2.2.2.1 t0]; dsimp only [Dom.other]
    rw [hMemE, hM_a7e, show kA2 + 164 + nS = kAS from rfl, hCtxB_AS.2]
  refine ⟨kB2, cmpB2, by have := hoS.pos; have := hoE.pos; omega, by have := hoS.bound; have := hoE.bound; omega,
    by have := hoE.bound; omega, by have := hoS.bound; have := hoE.bound; omega,
    hUB2, hUartB2, hCmpB2, hExA_B2, hSw3Val, hMem3000_B2, hMbB2.1, hMbB2.2, ?_⟩
  rcases hCtxB_A2 with ⟨hP, hT⟩ | ⟨hP, hT⟩
  · exact .inl ⟨by rw [hPcB2Eq, hP]; decide, hT0B2Eq.trans hT⟩
  · exact .inr ⟨by rw [hPcB2Eq, hP]; decide, hT0B2Eq.trans hT⟩

/-- Phase 4 of witness: Domain B finishes its remaining loop, verifies the MAC (`"MAC_"`, `a0 = 1`),
    stores `1` at `PA 0x80005000`, and exits cleanly (`"OK\n"`, halted forever with `mie = 0`). -/
private theorem rr_witness_phase4 {bg : BitVec 64 → BitVec 8}
    {r0 : BitVec 5 → BitVec 64} {ext : Nat → BitVec 1} {kB2 cmpB2 remB : Nat}
    (hKB2_hi : kB2 ≤ 26600) (hCmpB2_lo : kB2 + 8153 ≤ cmpB2) (hCmpB2_lt : cmpB2 < 2 ^ 64)
    (hRem_lo : 920 ≤ remB) (hRem_hi : remB ≤ 940)
    (hUB2 : RRUserState .B (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)))
    (hUartB2 : (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = textIpc)
    (hCmpB2 : (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmpB2)
    (hExA_B2 : readU64 (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_EXITED_A_ADDR = 1#64)
    (hSw3Val : readU64 (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_SWITCH_COUNT_ADDR = 3#64)
    (hMem3000_B2 : readU64 (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem 0x80003000#64 = 0x1555#64)
    (hMsg_B2 : readU64 (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem STAGE3_IPC_MSG_ADDR = 0x1555#64)
    (hTag_B2 : readU64 (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf 0x1555#64)
    (hStateB2 :
      ((afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 33) ∧
       (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 = BitVec.ofNat 64 remB) ∨
      ((afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 34) ∧
       (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 = BitVec.ofNat 64 (remB - 1))) :
    ∃ kEnd, kB2 < kEnd ∧ kEnd ≤ 32000 ∧
      ∀ k, kEnd ≤ k →
        (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.halted = true ∧
        (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.mie = 0#64 ∧
        (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = textIpc ++ textMac ++ textOk ∧
        readU64 (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem 0x80003000#64 = 0x1555#64 ∧
        readU64 (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem 0x80005000#64 = 1#64 ∧
        readU64 (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_SWITCH_COUNT_ADDR = 3#64 := by
  have hRom := rrWitMem_romLoaded bg
  have finishFromIdx33 : ∀ {kb0 m : Nat}, kB2 ≤ kb0 → kb0 ≤ kB2 + 1 → 1 ≤ m → m ≤ 940 →
      RRUserState .B (afterClint kb0 (rrWitMem bg) r0 (rrWitnessSchedule ext)) →
      (afterClint kb0 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 33) →
      (afterClint kb0 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 = BitVec.ofNat 64 m →
      (afterClint kb0 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem = (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem →
      (afterClint kb0 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = textIpc →
      (afterClint kb0 (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmpB2 →
      ∃ dLoop, dLoop ≤ 1885 ∧
        let st := afterClint (kB2 + dLoop) (rrWitMem bg) r0 (rrWitnessSchedule ext)
        RRUserState .B st ∧
        st.irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 35) ∧
        st.irq.base.mem = (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem ∧
        st.irq.base.uartTx = textIpc ∧
        st.mtimecmp = BitVec.ofNat 64 cmpB2 := by
    intro kb0 m hkbLo hkbHi hm1 hm2 hU0 hPc0 hT0 hMem0 hUart0 hCmp0
    obtain ⟨hUl, hPcl, hT0l, _, hMeml, hUartl, hCmpl⟩ :=
      rr_loop_run (d := .B) (m0 := 1) hRom (m - 1) 33 (by decide) (rrWitMem_domB bg 33 (by decide)) (rrWitMem_domB bg 34 (by decide))
        hU0 hPc0 (by rw [hT0]; congr 1; omega) (by decide) (by omega) hCmp0 (by omega) (by omega) rfl
    let k1 := kb0 + 2 * (m - 1)
    have hW33 : readU32 (afterClint k1 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 33)) = encAddi t0 t0 (-1#12) :=
      (rr_domCode_word_preserved (d := .B) hRom r0 (rrWitnessSchedule ext) k1 (by decide)).trans (rrWitMem_domB bg 33 (by decide))
    obtain ⟨hU1, hPc1, hReg1, hMem1, hUart1, hCmp1⟩ :=
      rr_step_addi hUl (rrWitnessSchedule ext k1) (by rw [hCmpl]; exact rr_wit_ultLt (by omega) (by omega)) (by decide) hPcl t0 t0 (-1#12) (by decide) hW33 (by decide)
    have hN1 : afterClint (k1 + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext k1) (afterClint k1 (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
      rw [afterClint_add k1 1]; rfl
    rw [← hN1] at hU1 hPc1 hReg1 hMem1 hUart1 hCmp1
    have hPc1' : (afterClint (k1 + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 34) := by rw [hPc1, hPcl]; decide
    have hW34 : readU32 (afterClint (k1 + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 34)) = encBne t0 x0 (-4#13) :=
      (rr_domCode_word_preserved (d := .B) hRom r0 (rrWitnessSchedule ext) (k1 + 1) (by decide)).trans (rrWitMem_domB bg 34 (by decide))
    obtain ⟨hU2, hPc2, _, hMem2, hUart2, hCmp2⟩ :=
      rr_step_bne_m4 hU1 (rrWitnessSchedule ext (k1 + 1)) (by rw [hCmp1, hCmpl]; exact rr_wit_ultLt (by omega) (by omega)) (by decide) hPc1' hW34
    have hN2 : afterClint (k1 + 2) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext (k1 + 1)) (afterClint (k1 + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
      rw [show k1 + 2 = (k1 + 1) + 1 by omega, afterClint_add (k1 + 1) 1]; rfl
    rw [← hN2] at hU2 hPc2 hMem2 hUart2 hCmp2
    have hEq0 : ((afterClint (k1 + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 != 0#64) = false := by
      rw [hReg1]; simp only [beq_self_eq_true, ↓reduceIte, hT0l]; decide
    have hPc2' : (afterClint (k1 + 2) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 35) := by
      rw [hPc2, hEq0]; simp only [Bool.false_eq_true, ↓reduceIte, hPc1']; decide
    refine ⟨(k1 + 2) - kB2, by omega, ?_⟩
    have hEqK : kB2 + ((k1 + 2) - kB2) = k1 + 2 := by omega
    rw [hEqK]
    exact ⟨hU2, hPc2', hMem2.trans (hMem1.trans (hMeml.trans hMem0)),
      hUart2.trans (hUart1.trans (hUartl.trans hUart0)), hCmp2.trans (hCmp1.trans hCmpl)⟩
  have hB2_loopDone : ∃ dLoop, dLoop ≤ 1885 ∧
      let st := afterClint (kB2 + dLoop) (rrWitMem bg) r0 (rrWitnessSchedule ext)
      RRUserState .B st ∧
      st.irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 35) ∧
      st.irq.base.mem = (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem ∧
      st.irq.base.uartTx = textIpc ∧
      st.mtimecmp = BitVec.ofNat 64 cmpB2 := by
    rcases hStateB2 with ⟨hP, hT⟩ | ⟨hP, hT⟩
    · exact finishFromIdx33 (m := remB) (Nat.le_refl _) (by omega) (by omega) (by omega) hUB2 hP hT rfl hUartB2 hCmpB2
    · have hW34 : readU32 (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 34)) = encBne t0 x0 (-4#13) :=
        (rr_domCode_word_preserved (d := .B) hRom r0 (rrWitnessSchedule ext) kB2 (by decide)).trans (rrWitMem_domB bg 34 (by decide))
      obtain ⟨hU1, hPc1, hReg1, hMem1, hUart1, hCmp1⟩ :=
        rr_step_bne_m4 hUB2 (rrWitnessSchedule ext kB2) (by rw [hCmpB2]; exact rr_wit_ultLt (by omega) (by omega)) (by decide) hP hW34
      have hN1 : afterClint (kB2 + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext kB2) (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
        rw [afterClint_add kB2 1]; rfl
      rw [← hN1] at hU1 hPc1 hReg1 hMem1 hUart1 hCmp1
      have hNe0 : ((afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t0 != 0#64) = true := by
        rw [hT, bne_iff_ne]; intro e
        have hNat := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at hNat; rw [Nat.mod_eq_of_lt (by omega)] at hNat; omega
      have hPc33 : (afterClint (kB2 + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 33) := by
        rw [hPc1, hNe0]; simp only [↓reduceIte, hP]; decide
      exact finishFromIdx33 (m := remB - 1) (by omega) (Nat.le_refl _) (by omega) (by omega) hU1 hPc33
        (by rw [hReg1, hT]) hMem1 (hUart1.trans hUartB2) (hCmp1.trans hCmpB2)
  obtain ⟨dLoop, hdLoop, hUB_v0, hPcB_v0, hMemB_v0, hUartB_v0, hCmpB_v0⟩ := hB2_loopDone
  let kBv := kB2 + dLoop
  obtain ⟨hU_v1, hP_v1, hR_v1, hM_v1, hT_v1, hC_v1⟩ := rr_wit_stepB_addi 35 a0 x0 0#12 (by decide) (by omega) (by omega) (by decide) rfl (by decide) hUB_v0 hPcB_v0 hCmpB_v0
  obtain ⟨hU_v2, hP_v2, hR_v2, hM_v2, hT_v2, hC_v2⟩ := rr_wit_stepB_addi 36 a7 x0 4#12 (by decide) (by omega) (by omega) (by decide) rfl (by decide) hU_v1 hP_v1 hC_v1
  rw [show kBv + 1 + 1 = kBv + 2 by omega] at hU_v2 hP_v2 hR_v2 hM_v2 hT_v2 hC_v2
  obtain ⟨hTrV, hCauseV, hMepcV, hRegsV, hMemV, hUartV, hCmpV⟩ := by
    have hW' : readU32 (afterClint (kBv + 2) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 37)) = encEcall :=
      (rr_domCode_word_preserved (d := .B) hRom r0 (rrWitnessSchedule ext) (kBv + 2) (by decide)).trans (rrWitMem_domB bg 37 (by decide))
    have h := rr_step_ecall hU_v2 (rrWitnessSchedule ext (kBv + 2)) (by rw [hC_v2]; exact rr_wit_ultLt (by omega) (by omega)) (by decide) hP_v2 hW'
    have hN : afterClint (kBv + 3) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext (kBv + 2)) (afterClint (kBv + 2) (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
      rw [show kBv + 3 = (kBv + 2) + 1 by omega, afterClint_add (kBv + 2) 1]; rfl
    rw [← hN] at h; exact h
  obtain ⟨nV, kindV, hoV, hPostV, _, _, _, _, hVerV, _⟩ := rr_trap_handles hTrV (fun i => rrWitnessSchedule ext (kBv + 3 + i))
  have hA0V : (afterClint (kBv + 3) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs a0 = 0#64 := by
    rw [hRegsV, hR_v2]; simp only [show (a0 == a7) = false by decide, Bool.false_eq_true, ↓reduceIte, hR_v1, beq_self_eq_true]
    rw [show x0 = 0#5 from rfl, hUB_v0.x0]; decide
  have hA7V : (afterClint (kBv + 3) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs a7 = SYS_IPC_VERIFY_MAC := by
    rw [hRegsV, hR_v2]; simp only [beq_self_eq_true, ↓reduceIte]; rw [show x0 = 0#5 from rfl, hU_v1.x0]; decide
  have hVerRes := hVerV rfl hCauseV hA7V
  dsimp only at hVerRes
  rw [hMemV, hM_v2, hM_v1, hMemB_v0, hMsg_B2, hTag_B2, hA0V, BitVec.xor_zero,
      show BitVec.ult 0x1555#64 P61_BV = true by decide, beq_self_eq_true] at hVerRes
  simp only [Bool.true_eq_false, ↓reduceIte] at hVerRes
  obtain ⟨hKindV, hA0_1⟩ := hVerRes
  subst hKindV
  let kBV := kBv + 3 + nV
  rw [← afterClint_add (kBv + 3) nV] at hPostV hA0_1
  have hPV := hoV.post; dsimp only at hPV
  have hPcBV : (afterClint kBV (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 38) := by
    rw [show kBV = kBv + 3 + nV from rfl, afterClint_add (kBv + 3) nV, (hPV.2.2.2.2.2.2.2.2 rfl).1, hMepcV, hP_v2]; decide
  have hUartBV : (afterClint kBV (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = textIpc ++ textMac := by
    rw [show kBV = kBv + 3 + nV from rfl, afterClint_add (kBv + 3) nV, hPV.2.2.2.2.1, hUartV, hT_v2, hT_v1, hUartB_v0]
  have hCmpBV : (afterClint kBV (rrWitMem bg) r0 (rrWitnessSchedule ext)).mtimecmp = BitVec.ofNat 64 cmpB2 := by
    rw [show kBV = kBv + 3 + nV from rfl, afterClint_add (kBv + 3) nV, hPV.2.2.2.2.2.2.1, hCmpV, hC_v2]; rfl
  have hMem3000_BV : readU64 (afterClint kBV (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem 0x80003000#64 = 0x1555#64 := by
    have hOut : ∀ j, j < 8 →
        (runClint nV (fun i => rrWitnessSchedule ext (kBv + 3 + i)) (afterClint (kBv + 3) (rrWitMem bg) r0 (rrWitnessSchedule ext))).irq.base.mem (0x80003000#64 + BitVec.ofNat 64 j) =
        (afterClint (kBv + 3) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (0x80003000#64 + BitVec.ofNat 64 j) := fun j hj =>
      hoV.outMem nV (Nat.le_refl _) (0x80003000#64 + BitVec.ofNat 64 j)
        (runWritable_disjoint_fixed .B (.inl (by rw [own_nat]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    rw [show kBV = kBv + 3 + nV from rfl, afterClint_add (kBv + 3) nV, readU64_congr hOut, hMemV, hM_v2, hM_v1, hMemB_v0]; exact hMem3000_B2
  have hSw_BV : readU64 (afterClint kBV (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_SWITCH_COUNT_ADDR = 3#64 := by
    have hEq := readU64_slot_meta_eq (slot := RR_SWITCH_COUNT_ADDR) (by decide) fun a ha =>
      (hPV.2.2.2.2.2.2.2.2 rfl).2.2.1 a (inSchedMeta_disj_mb ha) (inSchedMeta_disj_ctx .B ha)
    rw [show kBV = kBv + 3 + nV from rfl, afterClint_add (kBv + 3) nV, hEq, hMemV, hM_v2, hM_v1, hMemB_v0]; exact hSw3Val
  have hExA_BV : readU64 (afterClint kBV (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_EXITED_A_ADDR = 1#64 := by
    have hEq := readU64_slot_meta_eq (slot := RR_EXITED_A_ADDR) (by decide) fun a ha =>
      (hPV.2.2.2.2.2.2.2.2 rfl).2.2.1 a (inSchedMeta_disj_mb ha) (inSchedMeta_disj_ctx .B ha)
    rw [show kBV = kBv + 3 + nV from rfl, afterClint_add (kBv + 3) nV, hEq, hMemV, hM_v2, hM_v1, hMemB_v0]; exact hExA_B2
  obtain ⟨hU_l5, hP_l5, hR_l5, hM_l5, hT_l5, hC_l5⟩ := by
    have hW' : readU32 (afterClint kBV (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 38)) = encLui t1 5#20 :=
      (rr_domCode_word_preserved (d := .B) hRom r0 (rrWitnessSchedule ext) kBV (by decide)).trans (rrWitMem_domB bg 38 (by decide))
    have h := rr_step_lui hPostV (rrWitnessSchedule ext kBV) (by rw [hCmpBV]; exact rr_wit_ultLt (by have := hoV.bound; omega) (by omega)) (by decide) hPcBV t1 5#20 (by decide) hW' (by decide)
    have hN : afterClint (kBV + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext kBV) (afterClint kBV (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
      rw [afterClint_add kBV 1]; rfl
    rw [← hN] at h
    have hPc' : (afterClint (kBV + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 39) := by rw [h.2.1, hPcBV]; decide
    exact And.intro h.1 (And.intro hPc' (And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro (h.2.2.2.2.1.trans hUartBV) (h.2.2.2.2.2.trans hCmpBV)))))
  obtain ⟨hU_sdB, hP_sdB, hR_sdB, hM_sdB, hT_sdB, hC_sdB⟩ := by
    have hW' : readU32 (afterClint (kBV + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 39)) = encSd t1 a0 0#12 :=
      (rr_domCode_word_preserved (d := .B) hRom r0 (rrWitnessSchedule ext) (kBV + 1) (by decide)).trans (rrWitMem_domB bg 39 (by decide))
    have hT1v : (afterClint (kBV + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs t1 = 0x5000#64 := by rw [hR_l5]; simp only [beq_self_eq_true, ↓reduceIte]; decide
    have h := rr_step_sd0 hU_l5 (rrWitnessSchedule ext (kBV + 1)) (by rw [hC_l5]; exact rr_wit_ultLt (by have := hoV.bound; omega) (by omega)) (by decide) hP_l5 hT1v hW'
    have hN : afterClint (kBV + 2) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext (kBV + 1)) (afterClint (kBV + 1) (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
      rw [show kBV + 2 = (kBV + 1) + 1 by omega, afterClint_add (kBV + 1) 1]; rfl
    rw [← hN] at h
    have hPc' : (afterClint (kBV + 2) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 40) := by rw [h.2.1, hP_l5]; decide
    exact And.intro h.1 (And.intro hPc' (And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro (h.2.2.2.2.1.trans hT_l5) (h.2.2.2.2.2.trans hC_l5)))))
  obtain ⟨hU_b7e, hP_b7e, hR_b7e, hM_b7e, hT_b7e, hC_b7e⟩ :=
    rr_wit_stepB_addi 40 a7 x0 5#12 (by decide) (by have := hoV.bound; omega) (by omega) (by decide) rfl (by decide) hU_sdB hP_sdB hC_sdB
  rw [show kBV + 2 + 1 = kBV + 3 by omega] at hU_b7e hP_b7e hR_b7e hM_b7e hT_b7e hC_b7e
  obtain ⟨hTrH, hCauseH, _, hRegsH, hMemH, hUartH, _⟩ := by
    have hW' : readU32 (afterClint (kBV + 3) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 41)) = encEcall :=
      (rr_domCode_word_preserved (d := .B) hRom r0 (rrWitnessSchedule ext) (kBV + 3) (by decide)).trans (rrWitMem_domB bg 41 (by decide))
    have h := rr_step_ecall hU_b7e (rrWitnessSchedule ext (kBV + 3)) (by rw [hC_b7e]; exact rr_wit_ultLt (by have := hoV.bound; omega) (by omega)) (by decide) hP_b7e hW'
    have hN : afterClint (kBV + 4) (rrWitMem bg) r0 (rrWitnessSchedule ext) = stepClint (rrWitnessSchedule ext (kBV + 3)) (afterClint (kBV + 3) (rrWitMem bg) r0 (rrWitnessSchedule ext)) := by
      rw [show kBV + 4 = (kBV + 3) + 1 by omega, afterClint_add (kBV + 3) 1]; rfl
    rw [← hN] at h; exact h
  obtain ⟨nH, kindH, hoH, hPostH, _, hExitH, _, _, _, _⟩ := rr_trap_handles hTrH (fun i => rrWitnessSchedule ext (kBV + 4 + i))
  have hA7H : (afterClint (kBV + 4) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs a7 = SYS_EXIT := by
    rw [hRegsH, hR_b7e]; simp only [beq_self_eq_true, ↓reduceIte]; rw [show x0 = 0#5 from rfl, hU_sdB.x0]; decide
  have hExA_H : readU64 (afterClint (kBV + 4) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (exitedAddr Dom.B.other) = 1#64 := by
    rw [hMemH, hM_b7e, hM_sdB, Isolation.readU64_off (by decide) (by decide) (by decide), hM_l5]; exact hExA_BV
  have hKindH : kindH = .haltBoth true := by
    have h := hExitH hCauseH hA7H
    simp only [show readU64 (afterClint (kBV + 4) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (exitedAddr Dom.B.other) ≠ 0#64 by rw [hExA_H]; decide, ↓reduceIte] at h
    exact h
  subst hKindH
  let kEnd := kBV + 4 + nH
  rw [← afterClint_add (kBV + 4) nH] at hPostH
  have hPH := hoH.post; dsimp only at hPH
  have hStay : ∀ k, kEnd ≤ k → afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext) = afterClint kEnd (rrWitMem bg) r0 (rrWitnessSchedule ext) := fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show kEnd + (m + 1) = (kEnd + m) + 1 by omega, afterClint_add (kEnd + m) 1]
      change stepClint _ (afterClint (kEnd + m) (rrWitMem bg) r0 (rrWitnessSchedule ext)) = _
      rw [ih]; exact halted_step_stays hPostH.halted hPostH.mie _
  have hUartEnd : (afterClint kEnd (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = textIpc ++ textMac ++ textOk := by
    rw [show kEnd = kBV + 4 + nH from rfl, afterClint_add (kBV + 4) nH, hPH.2.2.2.2.1, hUartH, hT_b7e, hT_sdB]; rfl
  have hMem3000_End : readU64 (afterClint kEnd (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem 0x80003000#64 = 0x1555#64 := by
    have hOut : ∀ j, j < 8 →
        (runClint nH (fun i => rrWitnessSchedule ext (kBV + 4 + i)) (afterClint (kBV + 4) (rrWitMem bg) r0 (rrWitnessSchedule ext))).irq.base.mem (0x80003000#64 + BitVec.ofNat 64 j) =
        (afterClint (kBV + 4) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (0x80003000#64 + BitVec.ofNat 64 j) := fun j hj =>
      hoH.outMem nH (Nat.le_refl _) (0x80003000#64 + BitVec.ofNat 64 j)
        (runWritable_disjoint_fixed .B (.inl (by rw [own_nat]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    rw [show kEnd = kBV + 4 + nH from rfl, afterClint_add (kBV + 4) nH, readU64_congr hOut, hMemH, hM_b7e, hM_sdB,
        Isolation.readU64_off (by decide) (by decide) (by decide), hM_l5]; exact hMem3000_BV
  have hMem5000_End : readU64 (afterClint kEnd (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem 0x80005000#64 = 1#64 := by
    have hOut : ∀ j, j < 8 →
        (runClint nH (fun i => rrWitnessSchedule ext (kBV + 4 + i)) (afterClint (kBV + 4) (rrWitMem bg) r0 (rrWitnessSchedule ext))).irq.base.mem (0x80005000#64 + BitVec.ofNat 64 j) =
        (afterClint (kBV + 4) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem (0x80005000#64 + BitVec.ofNat 64 j) := fun j hj =>
      hoH.outMem nH (Nat.le_refl _) (0x80005000#64 + BitVec.ofNat 64 j)
        (runWritable_disjoint_fixed .B (.inr (.inl (by rw [own_nat]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))))
    rw [show kEnd = kBV + 4 + nH from rfl, afterClint_add (kBV + 4) nH, readU64_congr hOut, hMemH, hM_b7e, hM_sdB]
    simp only [show (Dom.B = Dom.A) = False by decide, ↓reduceIte]
    rw [Isolation.readU64_on, hR_l5]; simp [show (a0 == t1) = false by decide, hA0_1]
  have hSw_End : readU64 (afterClint kEnd (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_SWITCH_COUNT_ADDR = 3#64 := by
    rw [show kEnd = kBV + 4 + nH from rfl, afterClint_add (kBV + 4) nH, hPH.2.2.2.1]
    simp only [show (Dom.B = Dom.A) = False by decide, ↓reduceIte]
    rw [Isolation.readU64_off (by decide) (by decide) (by decide),
        readU64_slot_meta_eq (slot := RR_SWITCH_COUNT_ADDR) (by decide) (fun a ha => writeCtx_outside _ .B _ _ (inSchedMeta_disj_ctx .B ha)),
        hMemH, hM_b7e, hM_sdB, Isolation.readU64_off (by decide) (by decide) (by decide), hM_l5]; exact hSw_BV
  exact ⟨kEnd, by have := hoV.pos; have := hoH.pos; omega, by have := hoV.bound; have := hoH.bound; omega,
    fun k hk => by rw [hStay k hk]; exact ⟨hPostH.halted, hPostH.mie, hUartEnd, hMem3000_End, hMem5000_End, hSw_End⟩⟩

/-- **Flagship Concrete Multi-Switch Positive Witness (`roundRobin_multi_switch_witness`):**
    for ANY arbitrary dirty reset DRAM `bg`, ANY arbitrary reset GPRs `r0`, and ANY arbitrary
    external-interrupt stream `ext`, running `bootStage3RoundRobinRom` with `rrWitnessDomA` and
    `rrWitnessDomB` under `rrWitnessSchedule ext`:
    1. Executes at least **3 back-and-forth context switches (`A → B → A → B`)** (`SWITCH_COUNT = 3`),
    2. Domain B explicitly clobbers **all 31 GPRs `x1..x31`** (`0x401..0x41F`),
    3. Domain A resumes with all 6 live sentinel registers (`x1, x2, x8, x9, x18, x19`) intact, sums
       them to `0x1555`, stores `0x1555` at `PA 0x80003000`, sends strict-MAC IPC (`"IPC_"`), and exits,
    4. Domain B resumes, verifies the MAC (`"MAC_"`, `a0 = 1`), stores `1` at `PA 0x80005000`, and
       exits cleanly, halting forever from `kEnd` onwards with `mie = 0`, `uartTx = "IPC_MAC_OK\n"`,
       `mem[0x80003000] = 0x1555`, `mem[0x80005000] = 1`, and `SWITCH_COUNT = 3`! -/
theorem roundRobin_multi_switch_witness (bg : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) (ext : Nat → BitVec 1) :
    let mem := rrOverlayPrograms rrWitnessDomA rrWitnessDomB bg
    let smps := rrWitnessSchedule ext
    ∃ kB1 kA2 kB2 kEnd,
      RR_BOOT_STEPS < kB1 ∧ kB1 < kA2 ∧ kA2 < kB2 ∧ kB2 < kEnd ∧ kEnd ≤ 32000 ∧
      RRRunning .B (afterClint kB1 mem r0 smps) ∧
      (∀ r : BitVec 5, r ≠ 0#5 → (afterClint (kB1 + 31) mem r0 smps).irq.base.regs r = BitVec.ofNat 64 (0x400 + r.toNat)) ∧
      RRRunning .A (afterClint kA2 mem r0 smps) ∧
      (afterClint kA2 mem r0 smps).irq.base.regs 1#5 = 0x100#64 ∧
      (afterClint kA2 mem r0 smps).irq.base.regs 2#5 = 0x200#64 ∧
      (afterClint kA2 mem r0 smps).irq.base.regs 8#5 = 0x300#64 ∧
      (afterClint kA2 mem r0 smps).irq.base.regs 9#5 = 0x400#64 ∧
      (afterClint kA2 mem r0 smps).irq.base.regs 18#5 = 0x500#64 ∧
      (afterClint kA2 mem r0 smps).irq.base.regs 19#5 = 0x655#64 ∧
      RRRunning .B (afterClint kB2 mem r0 smps) ∧
      ∀ k, kEnd ≤ k →
        (afterClint k mem r0 smps).irq.base.halted = true ∧
        (afterClint k mem r0 smps).irq.mie = 0#64 ∧
        (afterClint k mem r0 smps).irq.base.uartTx = textIpc ++ textMac ++ textOk ∧
        readU64 (afterClint k mem r0 smps).irq.base.mem 0x80003000#64 = 0x1555#64 ∧
        readU64 (afterClint k mem r0 smps).irq.base.mem 0x80005000#64 = 1#64 ∧
        readU64 (afterClint k mem r0 smps).irq.base.mem RR_SWITCH_COUNT_ADDR = 3#64 := by
  dsimp only
  change ∃ kB1 kA2 kB2 kEnd,
    RR_BOOT_STEPS < kB1 ∧ kB1 < kA2 ∧ kA2 < kB2 ∧ kB2 < kEnd ∧ kEnd ≤ 32000 ∧
    RRRunning .B (afterClint kB1 (rrWitMem bg) r0 (rrWitnessSchedule ext)) ∧
    (∀ r : BitVec 5, r ≠ 0#5 → (afterClint (kB1 + 31) (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs r = BitVec.ofNat 64 (0x400 + r.toNat)) ∧
    RRRunning .A (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)) ∧
    (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 1#5 = 0x100#64 ∧
    (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 2#5 = 0x200#64 ∧
    (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 8#5 = 0x300#64 ∧
    (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 9#5 = 0x400#64 ∧
    (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 18#5 = 0x500#64 ∧
    (afterClint kA2 (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.regs 19#5 = 0x655#64 ∧
    RRRunning .B (afterClint kB2 (rrWitMem bg) r0 (rrWitnessSchedule ext)) ∧
    ∀ k, kEnd ≤ k →
      (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.halted = true ∧
      (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.mie = 0#64 ∧
      (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.uartTx = textIpc ++ textMac ++ textOk ∧
      readU64 (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem 0x80003000#64 = 0x1555#64 ∧
      readU64 (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem 0x80005000#64 = 1#64 ∧
      readU64 (afterClint k (rrWitMem bg) r0 (rrWitnessSchedule ext)).irq.base.mem RR_SWITCH_COUNT_ADDR = 3#64
  obtain ⟨kB1, cmpB1, h1, h2, h3, h4, hUB1, hPcB1, hUartB1, hCmpB1, hExA_B1, hSw1, hTagB1,
          hCtxPcA, hC1, hC2, hC8, hC9, hC18, hC19, hCt0⟩ := rr_witness_phase1 bg r0 ext
  obtain ⟨kA2, cmpA2, remB, hKA2_lo, hKA2_hi, hCmpA2_lo, hCmpA2_hi, hRem_lo, hRem_hi, hClob31,
          hUA2, hPcA2, hUartA2, hCmpA2, hR1, hR2, hR8, hR9, hR18, hR19, hRt0, hExB_A2, hSw2, hTagA2, hCtxB⟩ :=
    rr_witness_phase2 h1 h2 h3 h4 hUB1 hPcB1 hUartB1 hCmpB1 hExA_B1 hSw1 hTagB1 hCtxPcA hC1 hC2 hC8 hC9 hC18 hC19 hCt0
  obtain ⟨kB2, cmpB2, hKB2_lo, hKB2_hi, hCmpB2_lo, hCmpB2_lt, hUB2, hUartB2, hCmpB2, hExA_B2, hSw3,
          hMem3000_B2, hMsg_B2, hTag_B2, hStateB2⟩ :=
    rr_witness_phase3 hKA2_hi hCmpA2_lo hCmpA2_hi hUA2 hPcA2 hUartA2 hCmpA2 hR1 hR2 hR8 hR9 hR18 hR19 hRt0 hExB_A2 hSw2 hTagA2 hCtxB
  obtain ⟨kEnd, hEnd_lo, hEnd_hi, hForever⟩ :=
    rr_witness_phase4 hKB2_hi hCmpB2_lo hCmpB2_lt hRem_lo hRem_hi hUB2 hUartB2 hCmpB2 hExA_B2 hSw3 hMem3000_B2 hMsg_B2 hTag_B2 hStateB2
  exact ⟨kB1, kA2, kB2, kEnd, by unfold RR_BOOT_STEPS; omega, hKA2_lo, hKB2_lo, hEnd_lo, hEnd_hi,
    ⟨hUB1.priv, hUB1.satp⟩, hClob31, ⟨hUA2.priv, hUA2.satp⟩, hR1, hR2, hR8, hR9, hR18, hR19,
    ⟨hUB2.priv, hUB2.satp⟩, hForever⟩

end PhysProofOS.RoundRobin
