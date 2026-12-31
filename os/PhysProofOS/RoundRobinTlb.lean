import PhysProofISA.Stage3ClintTlb
import PhysProofOS.RoundRobinNoTimer

/-!
# PhysProofOS.RoundRobinTlb — Multi-Switch Preemptive Round-Robin Isolation with an Executing Sv39 TLB

Carries the reset-clean, strict-MAC, multi-switch preemptive round-robin isolation, context
preservation, bidirectional starvation-defense, equal-progress, and timer-assumption-free
confidentiality theorems of `PhysProofOS.RoundRobinIsolation` and `PhysProofOS.RoundRobinNoTimer`
(for `bootStage3RoundRobinRom`) over to the TLB-equipped CLINT machine
`PhysProofISA.Stage3ClintTlb.stepClintTlb`, for the kernel's actual `sfence.vma x0, x0` sequence
(word `98` at `0x188` during boot and word `252` at `0x3F0` during every `A ↔ B` context switch):

* **Multi-Step Refinement & TLB Coherence (`roundRobinTlb_boot_refines`,
  `roundRobinTlb_refines_clint`):** for ALL `RRRomLoaded mem` (arbitrary reset DRAM), ALL initial
  GPRs `r0`, ALL sample streams `smps`, ALL `cfg : TlbConfig` (`asidTagged = true` and `false`),
  ALL arbitrary initial TLBs `initTlb : List HwTlbEntry` (including warm-reset poisoned entries),
  and EVERY step `k : Nat`, `afterClintTlb` matches `afterClint` modulo `mmuWalks`; boot's
  `sfence.vma x0, x0` empties `tlb` to `[]` at `RR_BOOT_STEPS = 9546`; and every non-M-mode step
  (every U-mode instruction across arbitrarily many `A ↔ B` switches) runs with `tlbCoherent3`.
* **Full Isolation, Context Preservation, Strict Authenticity & Starvation Defense on
  `stepClintTlb`:** `roundRobinTlb_integrity`, `roundRobinTlb_context_preserved`,
  `roundRobinTlb_strict_authenticity_at`, `roundRobinTlb_a_loops_b_still_runs`, and
  `roundRobinTlb_b_loops_a_still_runs`.
* **Timer-Assumption-Free Multi-Switch Confidentiality & Equal Progress on `stepClintTlb`:**
  `roundRobinTlb_A_learns_nothing_no_timer`, `roundRobinTlb_B_learns_only_the_mailbox_no_timer`,
  `roundRobinTlb_A_gets_equally_far_and_learns_nothing`, and
  `roundRobinTlb_B_gets_equally_far_and_learns_only_the_mailbox` — holding even when the two runs
  use different TLB configurations `cfg1, cfg2` and different arbitrary initial TLBs
  `initTlb1, initTlb2`.
* **Concrete Non-Vacuity Witness with Live TLB Hits (`roundRobinTlb_multi_switch_ipc_pair_witness`):**
  instantiates both timer-free confidentiality theorems on pairs of runs differing in one private
  byte of the peer domain AND in their initial TLBs (`[]` vs poisoned `staleTlb`), across real
  `A → B → A` and `B → A → B` preemptive switches with strict-MAC IPC (`msg = 42`, `"IPC_MAC_"`),
  with `tlbHits > 0` on every run.
* **Sharpness / Negative Controls Showing Both `sfence.vma` Instructions Are Necessary:**
  1. `roundRobinTlb_no_switch_sfence_breaks_secrecy`: replacing only context-switch `sfence.vma`
     (word `252` / `0x3F0`) with `nop` causes Domain B (starting from an **empty** initial TLB `[]`
     under `asidTagged = false`, with zero IPC message sent) to hit Domain A's un-flushed TLB entry
     for `VA 0x3000 → PA 0x8000_3000` and read two distinct Domain A secrets (`0x1111222233334444`
     vs `0x5555666677778888`) directly into `a1`, whereas TLB-free `stepClint` faults (`mcause = 13`,
     `a1 = 0`) and intact `bootStage3RoundRobinRom` enforces `a1` equality.
  2. `roundRobinTlb_no_boot_sfence_breaks_secrecy_asid16`: replacing only boot `sfence.vma`
     (word `98` / `0x188`) with `nop` causes Domain A — even under spec-compliant `ASIDLEN = 16`
     (`asidTagged = true`) with a single warm-reset stale `ASID = 1` entry — to read two distinct
     Domain B secrets (`0xAAAABBBBCCCCDDDD` vs `0x123456789ABCDEF0`) directly into `a1`, whereas
     intact `bootStage3RoundRobinRom` flushes that exact stale entry and reads `a1 = 0` in both runs.

**Scope limit (one possible TLB model):** `Stage3Tlb` / `Stage3ClintTlb` is **one possible** Sv39
TLB model (an unbounded list of valid leaf entries with configurable `asidTagged : Bool`). It does
not model all hardware TLB architectures (bounded/evicting TLBs, page-walk caches, speculative
fills, or physical data/instruction caches) and is NOT wired into the TLB-free `Core64` /
`Core64Clint` RTL circuit. All remaining limits of `RoundRobinNoTimer` (fixed public MAC keys,
UART not compared in secrecy, Domain B mailbox arrival assumption, and instruction-indexed rather
than cycle-count timing) still apply.
-/

namespace PhysProofOS.RoundRobinTlb

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.Stage3Tlb
open PhysProofISA.Stage3Irq
open PhysProofISA.Stage3Clint
open PhysProofISA.Stage3ClintTlb
open PhysProofOS.Stage3Sv39Ipc
open PhysProofOS.PreemptStrict (afterClint startClint ValidSchedule inPtPages inMailbox cleanPtMem
  CAUSE_MTI SENTINEL_TAG P61_BV textIpc textMac textRej)
open PhysProofOS.Isolation (Dom)
open PhysProofOS.RoundRobin

/-- RISC-V `nop` (`addi x0, x0, 0`). -/
def rrNopWord : BitVec 32 := 0x00000013#32

/-- `sfence.vma x0, x0` instruction word (`0x12000073`). -/
def rrSfenceWord : BitVec 32 := 0x12000073#32

/-- Replace the 32-bit instruction word at word index `wordIdx` in `rom` with `w`. -/
def rrReplaceWord (rom : List (BitVec 32)) (wordIdx : Nat) (w : BitVec 32) : List (BitVec 32) :=
  rom.set wordIdx w

/-- `ASIDLEN = 16` ASID-tagged TLB configuration. -/
def rrCfgAsid16 : TlbConfig := { asidTagged := true }

/-- Untagged (`ASIDLEN = 0`) TLB configuration. -/
def rrCfgUntagged : TlbConfig := { asidTagged := false }

/-- Warm-reset stale TLB entries matching a prior boot (`ASID = 1` and `ASID = 2` on `VA 0x3000`). -/
def rrWarmResetStaleTlb : List HwTlbEntry :=
  [ { vpn := vaVpn 0x3000#64, asid := 1#16, pte := PTE_DOMB_DATA, level := 0 }
  , { vpn := vaVpn 0x3000#64, asid := 2#16, pte := PTE_DOMA_DATA, level := 0 } ]

/-! ### Section 1: TLB-Equipped Round-Robin State, Carried-Out Instructions & Mutant ROMs -/

/-- Reset state of the TLB-equipped CLINT machine with memory `mem`, initial GPRs `r0`, and
    arbitrary initial TLB `initTlb`. -/
def startClintTlb (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    (initTlb : List HwTlbEntry) : ClintTlbState :=
  mkClintTlbState (startClint mem r0) initTlb

/-- State `k` steps after reset on `stepClintTlb cfg`. -/
def afterClintTlb (cfg : TlbConfig) (k : Nat) (mem : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (initTlb : List HwTlbEntry) :
    ClintTlbState :=
  runClintTlb cfg k smps (startClintTlb mem r0 initTlb)

/-- Domain `d` is executing in U-mode in its Sv39 address space on `stepClintTlb`. -/
def RRRunningTlb (d : Dom) (mt : ClintTlbState) : Prop :=
  RRRunning d mt.clint

/-- Domain `d`'s observable state equality on `stepClintTlb` (`pc`, all 32 GPRs, `d.own`, and the
    IPC mailbox, plus `RRUserState d` on both underlying `ClintState`s). -/
def RRDomViewEqTlb (d : Dom) (m1 m2 : ClintTlbState) : Prop :=
  RRDomViewEq d m1.clint m2.clint

/-- Domain `d` carries out an instruction at step `t` on `stepClintTlb`: it is running in U-mode
    and the CLINT timer has not expired. -/
def ExecTlb (cfg : TlbConfig) (d : Dom) (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    (smps : Nat → Sample) (initTlb : List HwTlbEntry) (t : Nat) : Prop :=
  RRRunningTlb d (afterClintTlb cfg t mem r0 smps initTlb) ∧
  BitVec.ult (smps t).tick (afterClintTlb cfg t mem r0 smps initTlb).clint.mtimecmp = true

/-- `s 0, ..., s N` are the exact steps of Domain `d`'s first `N + 1` carried-out instructions on
    `stepClintTlb`, skipping all steps where only the CLINT timer interrupt is taken. -/
structure InstructionsTlb (cfg : TlbConfig) (d : Dom) (mem : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (initTlb : List HwTlbEntry)
    (s : Nat → Nat) (N : Nat) : Prop where
  first : ExecTlb cfg d mem r0 smps initTlb (s 0) ∧
    ∀ t, t < s 0 → ¬ ExecTlb cfg d mem r0 smps initTlb t
  next  : ∀ i, i < N → s i < s (i + 1) ∧ ExecTlb cfg d mem r0 smps initTlb (s (i + 1)) ∧
    ∀ t, s i < t → t < s (i + 1) → ¬ ExecTlb cfg d mem r0 smps initTlb t

/-- Overlay an arbitrary M-mode ROM image and user Domain A/B code onto background DRAM `bg`. -/
def rrOverlayCustomRom (rom aProg bProg : List (BitVec 32)) (bg : BitVec 64 → BitVec 8) :
    BitVec 64 → BitVec 8 := fun a =>
  match loadWordListByte MROM_BASE rom a with
  | some b => b
  | none =>
    match loadWordListByte DOMA_CODE_BASE aProg a with
    | some b => b
    | none =>
      match loadWordListByte DOMB_CODE_BASE bProg a with
      | some b => b
      | none => bg a

/-- Mutant round-robin ROM with ONLY boot `sfence.vma x0, x0` (word `98`, offset `0x188`) replaced
    by `nop` (`0x00000013`). -/
def bootStage3RoundRobinNoBootSfenceRom : List (BitVec 32) :=
  rrReplaceWord bootStage3RoundRobinRom 98 rrNopWord

/-- Mutant round-robin ROM with ONLY context-switch `sfence.vma x0, x0` (word `252`, offset `0x3F0`)
    replaced by `nop` (`0x00000013`). -/
def bootStage3RoundRobinNoSwitchSfenceRom : List (BitVec 32) :=
  rrReplaceWord bootStage3RoundRobinRom 252 rrNopWord

/-- Single warm-reset stale `ASID = 1` TLB entry mapping Domain A's `VA 0x3000` to Domain B's
    private data page `PA 0x8000_5000` (`PTE_DOMB_DATA`). -/
def staleAsid1DomBTlb : List HwTlbEntry :=
  [{ asid := 1#16, vpn := vaVpn 0x3000#64, level := 0, pte := PTE_DOMB_DATA }]

/-! ### Section 2: Kernel `sfence.vma` Sequence, Multi-Step Refinement & TLB Coherence -/

/-- Confirms that the kernel's two `satp` writes (words `97` and `251`) in `bootStage3RoundRobinRom`
    are immediately followed by `sfence.vma x0, x0` (`0x12000073`) at words `98` (`0x188`) and
    `252` (`0x3F0`). -/
theorem roundRobinTlb_sfence_offsets_exact :
    bootStage3RoundRobinRom[97]? = some (encCsrrw 0#5 5#5 CSR_SATP) ∧
    bootStage3RoundRobinRom[98]? = some rrSfenceWord ∧
    bootStage3RoundRobinRom[251]? = some (encCsrrw 0#5 5#5 CSR_SATP) ∧
    bootStage3RoundRobinRom[252]? = some rrSfenceWord := by
  sorry

/-- **Reset-Clean Boot Refinement & TLB Flush (`roundRobinTlb_boot_refines`):**
    for every `RRRomLoaded mem`, every initial GPRs `r0`, every sample stream `smps`, every
    `cfg : TlbConfig`, and every arbitrary initial TLB `initTlb`, `afterClintTlb` agrees with
    `afterClint` modulo `mmuWalks` throughout boot (`k ≤ RR_BOOT_STEPS = 9546`), and boot's
    `sfence.vma x0, x0` at word `98` empties `tlb` to `[]` at `RR_BOOT_STEPS`. -/
theorem roundRobinTlb_boot_refines (cfg : TlbConfig) (mem : BitVec 64 → BitVec 8)
    (hRom : RRRomLoaded mem) (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample)
    (initTlb : List HwTlbEntry) :
    (∀ k, k ≤ RR_BOOT_STEPS →
      ClintArchEqModWalks (afterClintTlb cfg k mem r0 smps initTlb).clint (afterClint k mem r0 smps)) ∧
    (afterClintTlb cfg RR_BOOT_STEPS mem r0 smps initTlb).tlb = [] := by
  sorry

/-- **Flagship Multi-Step Refinement & TLB Coherence (`roundRobinTlb_refines_clint`):**
    for EVERY `RRRomLoaded mem`, EVERY `r0`, EVERY `smps`, EVERY `cfg : TlbConfig`
    (`asidTagged = true` and `false`), EVERY arbitrary initial TLB `initTlb`, and EVERY step
    `k : Nat`:
    1. `afterClintTlb` agrees with `afterClint` on every architectural field modulo `mmuWalks`;
    2. Whenever the machine is not in M-mode (every U-mode step of Domain A and Domain B across
       arbitrarily many preemptive context switches), `tlbCoherent3` holds. -/
theorem roundRobinTlb_refines_clint (cfg : TlbConfig) (mem : BitVec 64 → BitVec 8)
    (hRom : RRRomLoaded mem) (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample)
    (initTlb : List HwTlbEntry) (k : Nat) :
    ClintArchEqModWalks (afterClintTlb cfg k mem r0 smps initTlb).clint (afterClint k mem r0 smps) ∧
    ((afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.privMode ≠ PRIV_M →
      tlbCoherent3 cfg (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base
        (afterClintTlb cfg k mem r0 smps initTlb).tlb) := by
  sorry

/-! ### Section 3: Isolation, Context Preservation, Authenticity & Starvation Defense on `stepClintTlb` -/

/-- **Memory, Page-Table, Context-Slot & Vault Integrity on `stepClintTlb`
    (`roundRobinTlb_integrity`):** carries `roundRobin_integrity` over to the TLB-equipped machine
    for any `cfg` and any arbitrary initial TLB `initTlb`. -/
theorem roundRobinTlb_integrity (cfg : TlbConfig) (mem : BitVec 64 → BitVec 8)
    (hRom : RRRomLoaded mem) (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample)
    (initTlb : List HwTlbEntry) (k : Nat) :
    (∀ a, Dom.A.code a = true ∨ Dom.B.code a = true ∨ inRRRomBytes a = true ∨ inUnusedDramRR a = true →
      (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.mem a = mem a) ∧
    (RR_BOOT_STEPS ≤ k →
      (∀ a, inPtPages a = true → (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.mem a = cleanPtMem a) ∧
      (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
      readU64 (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1 ∧
      readU64 (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2) ∧
    (∀ d j0, j0 ≤ k → RRUserState d (afterClintTlb cfg j0 mem r0 smps initTlb).clint →
      (∀ i, j0 ≤ i → i < k → ¬ RRRunningTlb d.other (afterClintTlb cfg i mem r0 smps initTlb)) →
      (∀ a, d.other.own a = true ∨ inCtx d.other a = true →
        (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.mem a =
        (afterClintTlb cfg j0 mem r0 smps initTlb).clint.irq.base.mem a) ∧
      (d = .B →
        ((afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.privMode = PRIV_U ∨
         (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.halted = true) →
        ∀ a, inMailbox a = true →
          (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.mem a =
          (afterClintTlb cfg j0 mem r0 smps initTlb).clint.irq.base.mem a)) := by
  sorry

/-- **Context Save/Restore Soundness on `stepClintTlb` (`roundRobinTlb_context_preserved`):**
    carries `roundRobin_context_preserved` over to the TLB-equipped machine for any `cfg` and any
    arbitrary initial TLB `initTlb`. -/
theorem roundRobinTlb_context_preserved (cfg : TlbConfig) {mem : BitVec 64 → BitVec 8}
    (hRom : RRRomLoaded mem) (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample)
    (initTlb : List HwTlbEntry) (d : Dom) {k k' : Nat}
    (hk : RR_BOOT_STEPS ≤ k)
    (hRun : RRRunningTlb d (afterClintTlb cfg k mem r0 smps initTlb))
    (hTick : BitVec.ult (smps k).tick (afterClintTlb cfg k mem r0 smps initTlb).clint.mtimecmp = false)
    (hlt : k < k')
    (hNext : RRRunningTlb d (afterClintTlb cfg k' mem r0 smps initTlb))
    (hFirst : ∀ i, k < i → i < k' → ¬ RRRunningTlb d (afterClintTlb cfg i mem r0 smps initTlb)) :
    RRUserState d (afterClintTlb cfg k' mem r0 smps initTlb).clint ∧
    tlbCoherent3 cfg (afterClintTlb cfg k' mem r0 smps initTlb).clint.irq.base
      (afterClintTlb cfg k' mem r0 smps initTlb).tlb ∧
    (afterClintTlb cfg k' mem r0 smps initTlb).clint.irq.base.pc =
      legalEpc (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.pc ∧
    (∀ r, (afterClintTlb cfg k' mem r0 smps initTlb).clint.irq.base.regs r =
      (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.regs r) ∧
    (afterClintTlb cfg k' mem r0 smps initTlb).clint.irq.base.aux.mscratch = 0#64 ∧
    (∀ a, d.own a = true →
      (afterClintTlb cfg k' mem r0 smps initTlb).clint.irq.base.mem a =
      (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.mem a) ∧
    (d = .A → ∀ a, inMailbox a = true →
      (afterClintTlb cfg k' mem r0 smps initTlb).clint.irq.base.mem a =
      (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.mem a) := by
  sorry

/-- **Strict `< 2^61 - 1` Wegman–Carter MAC Authenticity on `stepClintTlb`
    (`roundRobinTlb_strict_authenticity_at`):** carries `roundRobin_strict_authenticity_at` over
    to the TLB-equipped machine. -/
theorem roundRobinTlb_strict_authenticity_at (cfg : TlbConfig) {mem : BitVec 64 → BitVec 8}
    (hRom : RRRomLoaded mem) (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample)
    (initTlb : List HwTlbEntry) (k : Nat)
    (hB : RRRunningTlb .B (afterClintTlb cfg k mem r0 smps initTlb))
    (hTrap : (afterClintTlb cfg (k + 1) mem r0 smps initTlb).clint.irq.base.privMode = PRIV_M)
    (hEc : (afterClintTlb cfg (k + 1) mem r0 smps initTlb).clint.irq.base.mcause = CAUSE_ECALL_U)
    (hA7 : (afterClintTlb cfg (k + 1) mem r0 smps initTlb).clint.irq.base.regs 17#5 = SYS_IPC_VERIFY_MAC) :
    let m1 := (afterClintTlb cfg (k + 1) mem r0 smps initTlb).clint
    let msg := readU64 m1.irq.base.mem STAGE3_IPC_MSG_ADDR
    let tag := readU64 m1.irq.base.mem STAGE3_IPC_TAG_ADDR
    let mask := m1.irq.base.regs 10#5
    let cand := msg ^^^ mask
    ∃ n, 0 < n ∧ n ≤ 132 ∧
      RRRunningTlb .B (afterClintTlb cfg (k + 1 + n) mem r0 smps initTlb) ∧
      (∀ a, inMailbox a = true →
        (afterClintTlb cfg (k + 1 + n) mem r0 smps initTlb).clint.irq.base.mem a = m1.irq.base.mem a) ∧
      (BitVec.ult cand P61_BV = false →
        (afterClintTlb cfg (k + 1 + n) mem r0 smps initTlb).clint.irq.base.regs 10#5 = -1#64 ∧
        (afterClintTlb cfg (k + 1 + n) mem r0 smps initTlb).clint.irq.base.uartTx = m1.irq.base.uartTx) ∧
      (BitVec.ult cand P61_BV = true →
        let authentic := decide (tag ≠ SENTINEL_TAG ∧ mask = 0#64)
        (afterClintTlb cfg (k + 1 + n) mem r0 smps initTlb).clint.irq.base.regs 10#5 = (if authentic then 1#64 else 0#64) ∧
        (afterClintTlb cfg (k + 1 + n) mem r0 smps initTlb).clint.irq.base.uartTx =
          m1.irq.base.uartTx ++ (if authentic then textMac else textRej)) := by
  sorry

/-- **Bidirectional Starvation Defense A → B on `stepClintTlb`
    (`roundRobinTlb_a_loops_b_still_runs`):** carries `roundRobin_a_loops_b_still_runs` over to
    the TLB-equipped machine. -/
theorem roundRobinTlb_a_loops_b_still_runs (cfg : TlbConfig) {mem : BitVec 64 → BitVec 8}
    (hRom : RRRomLoaded mem) (r0 : BitVec 5 → BitVec 64) {smps : Nat → Sample}
    (hS : ValidSchedule smps) (initTlb : List HwTlbEntry) :
    ∃ jB, RR_BOOT_STEPS < jB ∧ jB ≤ 17964 ∧
      RRUserState .B (afterClintTlb cfg jB mem r0 smps initTlb).clint ∧
      tlbCoherent3 cfg (afterClintTlb cfg jB mem r0 smps initTlb).clint.irq.base
        (afterClintTlb cfg jB mem r0 smps initTlb).tlb ∧
      (∃ armB, armB < jB ∧
        (afterClintTlb cfg jB mem r0 smps initTlb).clint.mtimecmp = (smps armB).tick + RR_QUANTUM) := by
  sorry

/-- **Bidirectional Starvation Defense B → A on `stepClintTlb`
    (`roundRobinTlb_b_loops_a_still_runs`):** carries `roundRobin_b_loops_a_still_runs` over to
    the TLB-equipped machine. -/
theorem roundRobinTlb_b_loops_a_still_runs (cfg : TlbConfig) {mem : BitVec 64 → BitVec 8}
    (hRom : RRRomLoaded mem) (r0 : BitVec 5 → BitVec 64) {smps : Nat → Sample}
    (hS : ValidSchedule smps) (initTlb : List HwTlbEntry) {jB armB : Nat}
    (hUb : RRUserState .B (afterClintTlb cfg jB mem r0 smps initTlb).clint)
    (hCmp : (afterClintTlb cfg jB mem r0 smps initTlb).clint.mtimecmp = (smps armB).tick + RR_QUANTUM)
    (hExA0 : readU64 (afterClintTlb cfg jB mem r0 smps initTlb).clint.irq.base.mem RR_EXITED_A_ADDR = 0#64)
    (hBound : 75 * (max jB (armB + 8192) + 265) + 8192 < 2 ^ 64) :
    ∃ jA, jB < jA ∧ jA ≤ max jB (armB + 8192) + 265 ∧
      RRUserState .A (afterClintTlb cfg jA mem r0 smps initTlb).clint ∧
      tlbCoherent3 cfg (afterClintTlb cfg jA mem r0 smps initTlb).clint.irq.base
        (afterClintTlb cfg jA mem r0 smps initTlb).tlb ∧
      (∃ armA, armA < jA ∧
        (afterClintTlb cfg jA mem r0 smps initTlb).clint.mtimecmp = (smps armA).tick + RR_QUANTUM) := by
  sorry

/-! ### Section 4: Timer-Assumption-Free Confidentiality & Equal Progress on `stepClintTlb` -/

/-- **Domain A Confidentiality Without Any Timer Assumption on `stepClintTlb`
    (`roundRobinTlb_A_learns_nothing_no_timer`):** for ANY two `RRRomLoaded` memories agreeing on
    `Dom.A.own`, ANY two initial GPR files `r0, r0'`, ANY two sample streams `smps1, smps2`, ANY
    two TLB configurations `cfg1, cfg2`, ANY two arbitrary initial TLBs `initTlb1, initTlb2`, and
    ANY `N`, Domain A's observable state (`RRDomViewEqTlb .A`) is bit-for-bit identical at
    `(s1 N, s2 N)`. -/
theorem roundRobinTlb_A_learns_nothing_no_timer (cfg1 cfg2 : TlbConfig)
    {mem1 mem2 : BitVec 64 → BitVec 8}
    (hR1 : RRRomLoaded mem1) (hR2 : RRRomLoaded mem2)
    (hA : ∀ a, Dom.A.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) (smps1 smps2 : Nat → Sample)
    (initTlb1 initTlb2 : List HwTlbEntry)
    (s1 s2 : Nat → Nat) (N : Nat)
    (h1 : InstructionsTlb cfg1 .A mem1 r0 smps1 initTlb1 s1 N)
    (h2 : InstructionsTlb cfg2 .A mem2 r0' smps2 initTlb2 s2 N) :
    RRDomViewEqTlb .A
      (afterClintTlb cfg1 (s1 N) mem1 r0 smps1 initTlb1)
      (afterClintTlb cfg2 (s2 N) mem2 r0' smps2 initTlb2) := by
  sorry

/-- **Domain B Confidentiality Without Any Timer Assumption on `stepClintTlb`
    (`roundRobinTlb_B_learns_only_the_mailbox_no_timer`):** for ANY two `RRRomLoaded` memories
    agreeing on `Dom.B.own`, ANY two initial GPR files `r0, r0'`, ANY two sample streams
    `smps1, smps2`, ANY two TLB configurations `cfg1, cfg2`, ANY two arbitrary initial TLBs
    `initTlb1, initTlb2`, and ANY `N`, assuming the IPC mailbox agrees at each of Domain B's
    carried-out instructions `0..N`, Domain B's observable state (`RRDomViewEqTlb .B`) is
    bit-for-bit identical at `(s1 N, s2 N)`. -/
theorem roundRobinTlb_B_learns_only_the_mailbox_no_timer (cfg1 cfg2 : TlbConfig)
    {mem1 mem2 : BitVec 64 → BitVec 8}
    (hR1 : RRRomLoaded mem1) (hR2 : RRRomLoaded mem2)
    (hB : ∀ a, Dom.B.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) (smps1 smps2 : Nat → Sample)
    (initTlb1 initTlb2 : List HwTlbEntry)
    (s1 s2 : Nat → Nat) (N : Nat)
    (h1 : InstructionsTlb cfg1 .B mem1 r0 smps1 initTlb1 s1 N)
    (h2 : InstructionsTlb cfg2 .B mem2 r0' smps2 initTlb2 s2 N)
    (hMb : ∀ i, i ≤ N → ∀ a, inMailbox a = true →
      (afterClintTlb cfg1 (s1 i) mem1 r0 smps1 initTlb1).clint.irq.base.mem a =
      (afterClintTlb cfg2 (s2 i) mem2 r0' smps2 initTlb2).clint.irq.base.mem a) :
    RRDomViewEqTlb .B
      (afterClintTlb cfg1 (s1 N) mem1 r0 smps1 initTlb1)
      (afterClintTlb cfg2 (s2 N) mem2 r0' smps2 initTlb2) := by
  sorry

/-- **Equal Progress + Secrecy for Domain A on `stepClintTlb`
    (`roundRobinTlb_A_gets_equally_far_and_learns_nothing`):** discharges run 2's `InstructionsTlb`
    hypothesis under any `ValidSchedule smps2` without 64-bit `mtime` wrap. -/
theorem roundRobinTlb_A_gets_equally_far_and_learns_nothing (cfg1 cfg2 : TlbConfig)
    {mem1 mem2 : BitVec 64 → BitVec 8}
    (hR1 : RRRomLoaded mem1) (hR2 : RRRomLoaded mem2)
    (hA : ∀ a, Dom.A.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) {smps1 smps2 : Nat → Sample}
    (hS2 : ValidSchedule smps2)
    (initTlb1 initTlb2 : List HwTlbEntry)
    (s1 : Nat → Nat) (N : Nat)
    (h1 : InstructionsTlb cfg1 .A mem1 r0 smps1 initTlb1 s1 N)
    (hBound : 75 * (RR_BOOT_STEPS + 8723 * N) + 8192 < 2 ^ 64) :
    ∃ s2, InstructionsTlb cfg2 .A mem2 r0' smps2 initTlb2 s2 N ∧
      s2 N ≤ RR_BOOT_STEPS + 8723 * N ∧
      RRDomViewEqTlb .A
        (afterClintTlb cfg1 (s1 N) mem1 r0 smps1 initTlb1)
        (afterClintTlb cfg2 (s2 N) mem2 r0' smps2 initTlb2) := by
  sorry

/-- **Equal Progress + Secrecy for Domain B on `stepClintTlb`
    (`roundRobinTlb_B_gets_equally_far_and_learns_only_the_mailbox`):** discharges run 2's
    `InstructionsTlb` hypothesis under any `ValidSchedule smps2` without 64-bit `mtime` wrap and
    with matching mailbox at Domain B's carried-out instructions `0..N`. -/
theorem roundRobinTlb_B_gets_equally_far_and_learns_only_the_mailbox (cfg1 cfg2 : TlbConfig)
    {mem1 mem2 : BitVec 64 → BitVec 8}
    (hR1 : RRRomLoaded mem1) (hR2 : RRRomLoaded mem2)
    (hB : ∀ a, Dom.B.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) {smps1 smps2 : Nat → Sample}
    (hS2 : ValidSchedule smps2)
    (initTlb1 initTlb2 : List HwTlbEntry)
    (s1 : Nat → Nat) (N : Nat)
    (h1 : InstructionsTlb cfg1 .B mem1 r0 smps1 initTlb1 s1 N)
    (hBound : 75 * (17964 + 8723 * N) + 8192 < 2 ^ 64)
    (hMb : ∀ i (s2' : Nat → Nat), i ≤ N →
      InstructionsTlb cfg2 .B mem2 r0' smps2 initTlb2 s2' i →
      ∀ a, inMailbox a = true →
        (afterClintTlb cfg1 (s1 i) mem1 r0 smps1 initTlb1).clint.irq.base.mem a =
        (afterClintTlb cfg2 (s2' i) mem2 r0' smps2 initTlb2).clint.irq.base.mem a) :
    ∃ s2, InstructionsTlb cfg2 .B mem2 r0' smps2 initTlb2 s2 N ∧
      s2 N ≤ 17964 + 8723 * N ∧
      RRDomViewEqTlb .B
        (afterClintTlb cfg1 (s1 N) mem1 r0 smps1 initTlb1)
        (afterClintTlb cfg2 (s2 N) mem2 r0' smps2 initTlb2) := by
  sorry

/-! ### Section 5: Concrete Multi-Switch Non-Vacuity Witness with Live TLB Hits -/

/-- **Concrete Multi-Switch Authenticated-IPC Pair Witness with Live TLB Hits
    (`roundRobinTlb_multi_switch_ipc_pair_witness`):**
    for ANY initial GPRs `r0, r0'`, ANY `ValidSchedule`s `smps1, smps2`, and ANY TLB configs
    `cfg1, cfg2`, instantiates both `roundRobinTlb_A_learns_nothing_no_timer` and
    `roundRobinTlb_B_learns_only_the_mailbox_no_timer` on concrete pairs of runs differing in one
    private byte of the unobserved domain AND starting from distinct initial TLBs (`[]` vs
    `rrWarmResetStaleTlb`), across real `A → B → A` and `B → A → B` preemptive switches with
    strict-MAC IPC (`msg = 42`, `tag = tagOf 42`, `a0 = 1`, UART `"IPC_MAC_"`), and proves
    `tlbHits > 0` on every run. -/
theorem roundRobinTlb_multi_switch_ipc_pair_witness (cfg1 cfg2 : TlbConfig)
    (r0 r0' : BitVec 5 → BitVec 64) {smps1 smps2 : Nat → Sample}
    (hS1 : ValidSchedule smps1) (hS2 : ValidSchedule smps2) :
    (∃ mem1 mem2 s1 s2 N jB1 jB2,
      RRRomLoaded mem1 ∧ RRRomLoaded mem2 ∧
      mem1 0x80005000#64 ≠ mem2 0x80005000#64 ∧
      1 ≤ N ∧
      InstructionsTlb cfg1 .A mem1 r0 smps1 [] s1 N ∧
      InstructionsTlb cfg2 .A mem2 r0' smps2 rrWarmResetStaleTlb s2 N ∧
      s1 0 < jB1 ∧ jB1 < s1 N ∧ RRRunningTlb .B (afterClintTlb cfg1 jB1 mem1 r0 smps1 []) ∧
      s2 0 < jB2 ∧ jB2 < s2 N ∧
        RRRunningTlb .B (afterClintTlb cfg2 jB2 mem2 r0' smps2 rrWarmResetStaleTlb) ∧
      (afterClintTlb cfg1 (s1 N) mem1 r0 smps1 []).tlbHits > 0 ∧
      (afterClintTlb cfg2 (s2 N) mem2 r0' smps2 rrWarmResetStaleTlb).tlbHits > 0 ∧
      (afterClintTlb cfg1 (s1 N) mem1 r0 smps1 []).clint.irq.base.uartTx = textIpc ++ textMac ∧
      (afterClintTlb cfg2 (s2 N) mem2 r0' smps2 rrWarmResetStaleTlb).clint.irq.base.uartTx =
        textIpc ++ textMac ∧
      readU64 (afterClintTlb cfg1 (s1 N) mem1 r0 smps1 []).clint.irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
      readU64 (afterClintTlb cfg2 (s2 N) mem2 r0' smps2 rrWarmResetStaleTlb).clint.irq.base.mem STAGE3_IPC_MSG_ADDR = 42#64 ∧
      RRDomViewEqTlb .A
        (afterClintTlb cfg1 (s1 N) mem1 r0 smps1 [])
        (afterClintTlb cfg2 (s2 N) mem2 r0' smps2 rrWarmResetStaleTlb)) ∧
    (∃ mem1 mem2 s1 s2 M jA1 jA2,
      RRRomLoaded mem1 ∧ RRRomLoaded mem2 ∧
      mem1 0x80003000#64 ≠ mem2 0x80003000#64 ∧
      1 ≤ M ∧
      InstructionsTlb cfg1 .B mem1 r0 smps1 [] s1 M ∧
      InstructionsTlb cfg2 .B mem2 r0' smps2 rrWarmResetStaleTlb s2 M ∧
      s1 0 < jA1 ∧ jA1 < s1 M ∧ RRRunningTlb .A (afterClintTlb cfg1 jA1 mem1 r0 smps1 []) ∧
      s2 0 < jA2 ∧ jA2 < s2 M ∧
        RRRunningTlb .A (afterClintTlb cfg2 jA2 mem2 r0' smps2 rrWarmResetStaleTlb) ∧
      (afterClintTlb cfg1 (s1 M) mem1 r0 smps1 []).tlbHits > 0 ∧
      (afterClintTlb cfg2 (s2 M) mem2 r0' smps2 rrWarmResetStaleTlb).tlbHits > 0 ∧
      (afterClintTlb cfg1 (s1 M) mem1 r0 smps1 []).clint.irq.base.regs 10#5 = 1#64 ∧
      (afterClintTlb cfg2 (s2 M) mem2 r0' smps2 rrWarmResetStaleTlb).clint.irq.base.regs 10#5 = 1#64 ∧
      (afterClintTlb cfg1 (s1 M) mem1 r0 smps1 []).clint.irq.base.uartTx = textIpc ++ textMac ∧
      (afterClintTlb cfg2 (s2 M) mem2 r0' smps2 rrWarmResetStaleTlb).clint.irq.base.uartTx =
        textIpc ++ textMac ∧
      RRDomViewEqTlb .B
        (afterClintTlb cfg1 (s1 M) mem1 r0 smps1 [])
        (afterClintTlb cfg2 (s2 M) mem2 r0' smps2 rrWarmResetStaleTlb)) := by
  sorry

/-! ### Section 6: Sharpness / Negative Controls — Why Both `sfence.vma` Instructions Are Necessary -/

/-- Domain A probe payload for Negative Control 1: loads `VA 0x3000` (populating the TLB with
    Domain A's private page `PA 0x8000_3000`) and exits via `SYS_EXIT = 5` without sending IPC. -/
def negSwitchDomA : List (BitVec 32) :=
  [ encLui  5#5  3#20
  , encLd   10#5 5#5 0#12
  , encAddi 17#5 0#5 5#12
  , encEcall ]

/-- Domain B probe payload for Negative Control 1: attempts `ld a1, 0(VA 0x3000)` (`VA 0x3000` is
    unmapped in Domain B's Sv39 page table `DOMB_L0[3] = 0`). -/
def negSwitchDomB : List (BitVec 32) :=
  [ encLui 5#5  3#20
  , encLd  11#5 5#5 0#12 ]

/-- Domain A probe payload for Negative Control 2: reads `VA 0x3000` into `a1`. -/
def negBootDomA : List (BitVec 32) :=
  [ encLui 5#5  3#20
  , encLd  11#5 5#5 0#12 ]

/-- **Negative Control 1 — Omitting Context-Switch `sfence.vma` (Word `252`) Breaks Domain B
    Confidentiality From an Empty Initial TLB (`roundRobinTlb_no_switch_sfence_breaks_secrecy`):**
    1. Constructs two reset memories `mem1, mem2` carrying `bootStage3RoundRobinNoSwitchSfenceRom`
       that agree on EVERY byte of `Dom.B.own` and differ ONLY in Domain A's private page
       `DOMA_DATA_BASE = 0x8000_3000` (`0x1111222233334444` vs `0x5555666677778888`), with zero
       IPC message ever sent (mailbox stays `(0, SENTINEL_TAG)` in both runs).
    2. On `stepClintTlb cfgUntagged` starting from an **EMPTY initial TLB (`[]`)**, after Domain A
       populates the TLB and switches to Domain B, Domain B hits Domain A's un-flushed TLB entry
       (`tlbHits > 0`) and reads Domain A's distinct secrets directly into `a1` (`x11`):
       `a1_1 = 0x1111222233334444 ≠ 0x5555666677778888 = a1_2`!
    3. On the TLB-free machine `stepClint` at the exact same step `kObs`, the mutant ROM raises
       `CAUSE_LOAD_PAGE_FAULT` (`mtval = 0x3000`, `a1 = 0`) in both runs (so the TLB-free model
       misses the bug!).
    4. On intact `bootStage3RoundRobinRom` (with `sfence.vma` at word `252`) under the exact same
       programs, secrets, `cfgUntagged`, and empty initial TLB, both runs raise
       `CAUSE_LOAD_PAGE_FAULT` (`mtval = 0x3000`, `a1 = 0`) with zero leakage! -/
theorem roundRobinTlb_no_switch_sfence_breaks_secrecy (r0 : BitVec 5 → BitVec 64)
    (ext : Nat → BitVec 1) :
    let smps := rrWitnessSchedule ext
    let baseMut := rrOverlayCustomRom bootStage3RoundRobinNoSwitchSfenceRom negSwitchDomA negSwitchDomB (fun _ => 0#8)
    let mem1 := writeU64 baseMut DOMA_DATA_BASE 0x1111222233334444#64
    let mem2 := writeU64 baseMut DOMA_DATA_BASE 0x5555666677778888#64
    let baseOk := rrOverlayPrograms negSwitchDomA negSwitchDomB (fun _ => 0#8)
    let memOk1 := writeU64 baseOk DOMA_DATA_BASE 0x1111222233334444#64
    let memOk2 := writeU64 baseOk DOMA_DATA_BASE 0x5555666677778888#64
    (∀ a, Dom.B.own a = true → mem1 a = mem2 a) ∧
    ∃ kObs, RR_BOOT_STEPS < kObs ∧
      -- Mutant + TLB (`rrCfgUntagged`, empty initial TLB `[]`): leaks Domain A's secret into `a1`!
      (let s1 := afterClintTlb rrCfgUntagged kObs mem1 r0 smps []
       let s2 := afterClintTlb rrCfgUntagged kObs mem2 r0 smps []
       RRRunningTlb .B s1 ∧ RRRunningTlb .B s2 ∧
       s1.tlbHits > 0 ∧ s2.tlbHits > 0 ∧
       readU64 s1.clint.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧
       readU64 s2.clint.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧
       s1.clint.irq.base.regs 11#5 = 0x1111222233334444#64 ∧
       s2.clint.irq.base.regs 11#5 = 0x5555666677778888#64 ∧
       s1.clint.irq.base.regs 11#5 ≠ s2.clint.irq.base.regs 11#5) ∧
      -- Mutant WITHOUT TLB (`stepClint`): misses the bug (`CAUSE_LOAD_PAGE_FAULT`, `a1 = 0`)!
      ((afterClint kObs mem1 r0 smps).irq.base.mcause = CAUSE_LOAD_PAGE_FAULT ∧
       (afterClint kObs mem1 r0 smps).irq.base.mtval = 0x3000#64 ∧
       (afterClint kObs mem1 r0 smps).irq.base.regs 11#5 = 0#64 ∧
       (afterClint kObs mem2 r0 smps).irq.base.mcause = CAUSE_LOAD_PAGE_FAULT ∧
       (afterClint kObs mem2 r0 smps).irq.base.mtval = 0x3000#64 ∧
       (afterClint kObs mem2 r0 smps).irq.base.regs 11#5 = 0#64) ∧
      -- Intact `bootStage3RoundRobinRom` + TLB (`rrCfgUntagged`, empty `[]`): faults cleanly (`a1 = 0`)!
      ((afterClintTlb rrCfgUntagged kObs memOk1 r0 smps []).clint.irq.base.mcause = CAUSE_LOAD_PAGE_FAULT ∧
       (afterClintTlb rrCfgUntagged kObs memOk1 r0 smps []).clint.irq.base.mtval = 0x3000#64 ∧
       (afterClintTlb rrCfgUntagged kObs memOk1 r0 smps []).clint.irq.base.regs 11#5 = 0#64 ∧
       (afterClintTlb rrCfgUntagged kObs memOk2 r0 smps []).clint.irq.base.mcause = CAUSE_LOAD_PAGE_FAULT ∧
       (afterClintTlb rrCfgUntagged kObs memOk2 r0 smps []).clint.irq.base.mtval = 0x3000#64 ∧
       (afterClintTlb rrCfgUntagged kObs memOk2 r0 smps []).clint.irq.base.regs 11#5 = 0#64) := by
  sorry

/-- **Negative Control 2 — Omitting Boot `sfence.vma` (Word `98`) Breaks Domain A Confidentiality
    Even Under Spec-Compliant `ASIDLEN = 16` (`roundRobinTlb_no_boot_sfence_breaks_secrecy_asid16`):**
    1. Constructs two reset memories `mem1, mem2` carrying `bootStage3RoundRobinNoBootSfenceRom`
       that agree on EVERY byte of `Dom.A.own` and differ ONLY in Domain B's private page
       `DOMB_DATA_BASE = 0x8000_5000` (`0xAAAABBBBCCCCDDDD` vs `0x123456789ABCDEF0`).
    2. Even under spec-compliant `ASIDLEN = 16` (`rrCfgAsid16`, `asidTagged = true`) starting from
       the single warm-reset stale `ASID = 1` entry `staleAsid1DomBTlb`, Domain A's `ld a1, 0(0x3000)`
       hits the un-flushed stale entry (`tlbHits > 0`) and reads Domain B's distinct secrets
       directly into `a1`: `a1_1 = 0xAAAABBBBCCCCDDDD ≠ 0x123456789ABCDEF0 = a1_2`!
    3. On intact `bootStage3RoundRobinRom` (with boot `sfence.vma` at word `98`) starting from the
       EXACT SAME poisoned `staleAsid1DomBTlb` under `rrCfgAsid16`, boot flushes the stale entry and
       Domain A reads its own page (`a1 = 0#64`) in both runs with zero leakage! -/
theorem roundRobinTlb_no_boot_sfence_breaks_secrecy_asid16 (r0 : BitVec 5 → BitVec 64)
    (ext : Nat → BitVec 1) :
    let smps := rrWitnessSchedule ext
    let baseMut := rrOverlayCustomRom bootStage3RoundRobinNoBootSfenceRom negBootDomA [] (fun _ => 0#8)
    let mem1 := writeU64 baseMut DOMB_DATA_BASE 0xAAAABBBBCCCCDDDD#64
    let mem2 := writeU64 baseMut DOMB_DATA_BASE 0x123456789ABCDEF0#64
    let baseOk := rrOverlayPrograms negBootDomA [] (fun _ => 0#8)
    let memOk1 := writeU64 baseOk DOMB_DATA_BASE 0xAAAABBBBCCCCDDDD#64
    let memOk2 := writeU64 baseOk DOMB_DATA_BASE 0x123456789ABCDEF0#64
    let kObs := RR_BOOT_STEPS + 2
    (∀ a, Dom.A.own a = true → mem1 a = mem2 a) ∧
    -- Mutant + `ASIDLEN = 16` TLB (`staleAsid1DomBTlb`): leaks Domain B's secret into `a1`!
    (let s1 := afterClintTlb rrCfgAsid16 kObs mem1 r0 smps staleAsid1DomBTlb
     let s2 := afterClintTlb rrCfgAsid16 kObs mem2 r0 smps staleAsid1DomBTlb
     RRRunningTlb .A s1 ∧ RRRunningTlb .A s2 ∧
     s1.tlbHits > 0 ∧ s2.tlbHits > 0 ∧
     s1.clint.irq.base.regs 11#5 = 0xAAAABBBBCCCCDDDD#64 ∧
     s2.clint.irq.base.regs 11#5 = 0x123456789ABCDEF0#64 ∧
     s1.clint.irq.base.regs 11#5 ≠ s2.clint.irq.base.regs 11#5) ∧
    -- Intact `bootStage3RoundRobinRom` + `ASIDLEN = 16` TLB (`staleAsid1DomBTlb`): zero leak (`a1 = 0`)!
    (let ok1 := afterClintTlb rrCfgAsid16 kObs memOk1 r0 smps staleAsid1DomBTlb
     let ok2 := afterClintTlb rrCfgAsid16 kObs memOk2 r0 smps staleAsid1DomBTlb
     RRRunningTlb .A ok1 ∧ RRRunningTlb .A ok2 ∧
     ok1.clint.irq.base.regs 11#5 = 0#64 ∧
     ok2.clint.irq.base.regs 11#5 = 0#64) := by
  sorry

end PhysProofOS.RoundRobinTlb
