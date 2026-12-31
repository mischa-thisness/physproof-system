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

/-! ### Private Helpers: `ClintArchEqModWalks`, Sv39 Walk Invariance & Static ROM Control Audit -/

private theorem clintArchEq_with {a b : ClintState} (h : ClintArchEqModWalks a b) :
    b = { a with irq := { a.irq with base := { a.irq.base with mmuWalks := b.irq.base.mmuWalks } } } := by
  cases a with | mk ia msa mca oa =>
  cases b with | mk ib msb mcb ob =>
  cases ia with | mk ba miea sa =>
  cases ib with | mk bb mieb sb =>
  cases ba; cases bb
  unfold ClintArchEqModWalks at h; cases h; rfl

private theorem clintArchEq_refl (a : ClintState) : ClintArchEqModWalks a a := rfl
private theorem clintArchEq_symm {a b : ClintState} (h : ClintArchEqModWalks a b) : ClintArchEqModWalks b a := h.symm
private theorem clintArchEq_trans {a b c : ClintState} (h1 : ClintArchEqModWalks a b) (h2 : ClintArchEqModWalks b c) :
    ClintArchEqModWalks a c := h1.trans h2

private theorem clintArchEq_base {a b : ClintState} (h : ClintArchEqModWalks a b) :
    ArchEqModWalks a.irq.base b.irq.base := by
  rw [clintArchEq_with h]; rfl

private theorem clintArchEq_priv {a b : ClintState} (h : ClintArchEqModWalks a b) :
    a.irq.base.privMode = b.irq.base.privMode := by rw [clintArchEq_with h]
private theorem clintArchEq_pc {a b : ClintState} (h : ClintArchEqModWalks a b) :
    a.irq.base.pc = b.irq.base.pc := by rw [clintArchEq_with h]
private theorem clintArchEq_regs {a b : ClintState} (h : ClintArchEqModWalks a b) :
    a.irq.base.regs = b.irq.base.regs := by rw [clintArchEq_with h]
private theorem clintArchEq_mem {a b : ClintState} (h : ClintArchEqModWalks a b) :
    a.irq.base.mem = b.irq.base.mem := by rw [clintArchEq_with h]
private theorem clintArchEq_satp {a b : ClintState} (h : ClintArchEqModWalks a b) :
    a.irq.base.satp = b.irq.base.satp := by rw [clintArchEq_with h]
private theorem clintArchEq_mstatus {a b : ClintState} (h : ClintArchEqModWalks a b) :
    a.irq.base.mstatus = b.irq.base.mstatus := by rw [clintArchEq_with h]
private theorem clintArchEq_mtvec {a b : ClintState} (h : ClintArchEqModWalks a b) :
    a.irq.base.mtvec = b.irq.base.mtvec := by rw [clintArchEq_with h]
private theorem clintArchEq_mcause {a b : ClintState} (h : ClintArchEqModWalks a b) :
    a.irq.base.mcause = b.irq.base.mcause := by rw [clintArchEq_with h]
private theorem clintArchEq_mtval {a b : ClintState} (h : ClintArchEqModWalks a b) :
    a.irq.base.mtval = b.irq.base.mtval := by rw [clintArchEq_with h]
private theorem clintArchEq_mscratch {a b : ClintState} (h : ClintArchEqModWalks a b) :
    a.irq.base.aux.mscratch = b.irq.base.aux.mscratch := by rw [clintArchEq_with h]
private theorem clintArchEq_uartTx {a b : ClintState} (h : ClintArchEqModWalks a b) :
    a.irq.base.uartTx = b.irq.base.uartTx := by rw [clintArchEq_with h]
private theorem clintArchEq_halted {a b : ClintState} (h : ClintArchEqModWalks a b) :
    a.irq.base.halted = b.irq.base.halted := by rw [clintArchEq_with h]
private theorem clintArchEq_mie {a b : ClintState} (h : ClintArchEqModWalks a b) :
    a.irq.mie = b.irq.mie := by rw [clintArchEq_with h]
private theorem clintArchEq_mtimecmp {a b : ClintState} (h : ClintArchEqModWalks a b) :
    a.mtimecmp = b.mtimecmp := by rw [clintArchEq_with h]

private theorem rrUserState_of_clintArchEq {d : Dom} {a b : ClintState}
    (h : ClintArchEqModWalks a b) (hu : RRUserState d b) : RRUserState d a := by
  have r := clintArchEq_with h
  rw [r] at hu
  exact {
    satp := hu.satp, pmp := hu.pmp, mtvec := hu.mtvec, mscratch := hu.mscratch, x0 := hu.x0,
    running := hu.running, rom := hu.rom, pt := hu.pt, canary := hu.canary, k1 := hu.k1, k2 := hu.k2,
    mb := hu.mb, curDom := hu.curDom, exSelf := hu.exSelf, exOther := hu.exOther,
    mie := hu.mie, soft := hu.soft, msip := hu.msip, offset := hu.offset,
    priv := hu.priv, mstatus := hu.mstatus }

private theorem rrRunning_iff_of_clintArchEq {d : Dom} {a b : ClintState}
    (h : ClintArchEqModWalks a b) : RRRunning d a ↔ RRRunning d b := by
  unfold RRRunning; rw [clintArchEq_priv h, clintArchEq_satp h]

private theorem rrDomViewEq_of_clintArchEq {d : Dom} {a1 b1 a2 b2 : ClintState}
    (h1 : ClintArchEqModWalks a1 b1) (h2 : ClintArchEqModWalks a2 b2)
    (hv : RRDomViewEq d b1 b2) : RRDomViewEq d a1 a2 :=
  { user1 := rrUserState_of_clintArchEq h1 hv.user1
    user2 := rrUserState_of_clintArchEq h2 hv.user2
    pc := (clintArchEq_pc h1).trans (hv.pc.trans (clintArchEq_pc h2).symm)
    regs := (clintArchEq_regs h1).trans (hv.regs.trans (clintArchEq_regs h2).symm)
    own := fun a ha => by rw [clintArchEq_mem h1, clintArchEq_mem h2]; exact hv.own a ha
    mb := fun a ha => by rw [clintArchEq_mem h1, clintArchEq_mem h2]; exact hv.mb a ha }

private theorem afterClintTlb_add (cfg : TlbConfig) (i k : Nat) (mem : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (initTlb : List HwTlbEntry) :
    afterClintTlb cfg (i + k) mem r0 smps initTlb =
      runClintTlb cfg k (fun j => smps (i + j)) (afterClintTlb cfg i mem r0 smps initTlb) :=
  runClintTlb_add cfg i k smps (startClintTlb mem r0 initTlb)

private theorem stepClintTlb_halted_mie0 (cfg : TlbConfig) (i : Sample) (mt : ClintTlbState)
    (hH : mt.clint.irq.base.halted = true) (hMie : mt.clint.irq.mie = 0#64) :
    stepClintTlb cfg i mt = mt := by
  have hSt : mt.clint.starts i = false := by
    unfold ClintState.starts; rw [hH]; rfl
  have hPend : mt.clint.irq.pending (mt.clint.lines i) = 0#64 := by
    unfold IrqState.pending; rw [hMie, BitVec.and_zero]
  unfold stepClintTlb
  rw [hSt]
  simp only [Bool.false_eq_true, ↓reduceIte, stepIrqTlb, hH, hPend, beq_self_eq_true]

private theorem tlbCoherent3_of_archEq_rr {cfg : TlbConfig} {s1 s2 : Stage3State} {tlb : List HwTlbEntry}
    (hEq : ArchEqModWalks s1 s2) (hCoh : tlbCoherent3 cfg s1 tlb) :
    tlbCoherent3 cfg s2 tlb := by
  have r : s2 = { s1 with mmuWalks := s2.mmuWalks } := by
    cases s1; cases s2; unfold ArchEqModWalks at hEq; cases hEq; rfl
  rw [r]; exact hCoh

private theorem runClint_add (i k : Nat) (smps : Nat → Sample) (m : ClintState) :
    runClint (i + k) smps m = runClint k (fun j => smps (i + j)) (runClint i smps m) := by
  induction i generalizing smps m with
  | zero => simp [runClint]
  | succ i ih =>
    rw [Nat.succ_add, runClint, runClint, ih]
    congr 1; funext j; congr 1; omega

private theorem readU32_congr_rr {m n : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : ∀ j, j < 4 → m (a + BitVec.ofNat 64 j) = n (a + BitVec.ofNat 64 j)) :
    readU32 m a = readU32 n a := by
  have h0 := h 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU32
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem writeReg3_other_rr (st : Stage3State) (rd r : BitVec 5) (v : BitVec 64) (hne : rd ≠ r) :
    (writeReg3 st rd v).regs r = st.regs r := by
  unfold writeReg3
  split
  · rfl
  · simp [hne.symm]

private theorem writeReg3_fields (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) :
    (writeReg3 st rd v).privMode = st.privMode ∧
    (writeReg3 st rd v).mstatus = st.mstatus ∧
    (writeReg3 st rd v).mtvec = st.mtvec ∧
    (writeReg3 st rd v).satp = st.satp ∧
    (writeReg3 st rd v).pmpcfg0 = st.pmpcfg0 ∧
    (writeReg3 st rd v).pmpaddr0 = st.pmpaddr0 ∧
    (writeReg3 st rd v).pmpaddr1 = st.pmpaddr1 ∧
    (writeReg3 st rd v).pmpaddr2 = st.pmpaddr2 ∧
    (writeReg3 st rd v).pmpaddr3 = st.pmpaddr3 ∧
    (writeReg3 st rd v).pmpaddr4 = st.pmpaddr4 ∧
    (writeReg3 st rd v).pmpaddr5 = st.pmpaddr5 ∧
    (writeReg3 st rd v).pmpaddr6 = st.pmpaddr6 ∧
    (writeReg3 st rd v).pmpaddr7 = st.pmpaddr7 ∧
    (writeReg3 st rd v).halted = st.halted ∧
    (writeReg3 st rd v).mem = st.mem := by
  unfold writeReg3; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem readU64_congr_rr {m n : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : ∀ j, j < 8 → m (a + BitVec.ofNat 64 j) = n (a + BitVec.ofNat 64 j)) :
    readU64 m a = readU64 n a := by
  have h0 := h 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU64
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem readU64_cleanPt_eq {mem : BitVec 64 → BitVec 8}
    (hPt : ∀ a, inPtPages a = true → mem a = cleanPtMem a)
    {a : BitVec 64} (hLo : 0x80008000 ≤ a.toNat) (hHi : a.toNat + 8 ≤ 0x8000E000) :
    readU64 mem a = readU64 cleanPtMem a := by
  refine readU64_congr_rr fun j hj => hPt _ ?_
  unfold inPtPages
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem cleanPtMem_zero_outside {a : BitVec 64}
    (h : ∀ x ∈ ([0x80008000#64, 0x80009000#64, 0x8000A010#64, 0x8000A018#64,
                 DOMB_L2_ADDR, DOMB_L1_ADDR, DOMB_L0_ADDR + 32#64, DOMB_L0_ADDR + 40#64,
                 DOMB_L0_ADDR + 8#64] : List (BitVec 64)),
      a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat) :
    cleanPtMem a = 0#8 := by
  have hD : ∀ (m : BitVec 64 → BitVec 8) (x v : BitVec 64),
      (a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat) → x.toNat + 8 < 2 ^ 64 →
      writeU64 m x v a = m a := by
    intro m x v hne hx
    have hn : ∀ j, j < 8 → a ≠ x + BitVec.ofNat 64 j := fun j hj e => by
      subst e; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hne; omega
    have h0 := hn 0 (by decide); rw [BitVec.add_zero] at h0
    simp only [writeU64, writeByte, beq_false_of_ne h0, beq_false_of_ne (hn 1 (by decide)),
      beq_false_of_ne (hn 2 (by decide)), beq_false_of_ne (hn 3 (by decide)),
      beq_false_of_ne (hn 4 (by decide)), beq_false_of_ne (hn 5 (by decide)),
      beq_false_of_ne (hn 6 (by decide)), beq_false_of_ne (hn 7 (by decide)),
      Bool.false_eq_true, ↓reduceIte]
  unfold cleanPtMem
  rw [hD _ _ _ (h _ (by simp)) (by decide),
      hD _ _ _ (h _ (by simp)) (by decide),
      hD _ _ _ (h _ (by simp)) (by decide),
      hD _ _ _ (h _ (by simp)) (by decide),
      hD _ _ _ (h _ (by simp)) (by decide),
      hD _ _ _ (h _ (by simp)) (by decide),
      hD _ _ _ (h _ (by simp)) (by decide),
      hD _ _ _ (h _ (by simp)) (by decide),
      hD _ _ _ (h _ (by simp)) (by decide)]

private theorem readU64_cleanPtMem_l2_l1_zero {base : BitVec 64} {idx : Nat}
    (hBase : base = 0x80008000#64 ∨ base = 0x80009000#64 ∨ base = 0x8000B000#64 ∨ base = 0x8000C000#64)
    (hPos : 0 < idx) (hLt : idx < 512) :
    readU64 cleanPtMem (base + BitVec.ofNat 64 (8 * idx)) = 0#64 := by
  have h0 : readU64 (fun _ => 0#8) (base + BitVec.ofNat 64 (8 * idx)) = 0#64 := by
    unfold readU64; simp only; decide
  refine (readU64_congr_rr (n := fun _ => 0#8) fun j hj => ?_).trans h0
  apply cleanPtMem_zero_outside
  intro x hx
  have hNat : (base + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 j).toNat = base.toNat + 8 * idx + j := by
    rcases hBase with rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hBase with rfl | rfl | rfl | rfl <;>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [DOMB_L2_ADDR, DOMB_L1_ADDR, DOMB_L0_ADDR, BitVec.toNat_add, BitVec.toNat_ofNat] at hNat ⊢; omega)

private theorem readU64_cleanPtMem_ptes :
    readU64 cleanPtMem 0x80008000#64 = PTE_DOMA_L2 ∧
    readU64 cleanPtMem 0x80009000#64 = PTE_DOMA_L1 ∧
    readU64 cleanPtMem 0x8000B000#64 = PTE_DOMB_L2 ∧
    readU64 cleanPtMem 0x8000C000#64 = PTE_DOMB_L1 := by
  decide +kernel

private theorem pmpAllow8Range_eq_of_stage3Pmp {s1 s2 : Stage3State}
    (h1 : stage3PmpActive s1) (h2 : stage3PmpActive s2) (priv : BitVec 2) (a : BitVec 64)
    (width : Nat) (mask : BitVec 8) :
    pmpAllow8Range s1 priv a width mask = pmpAllow8Range s2 priv a width mask := by
  have hEntry : ∀ i, pmpAllow8 s1 priv i mask = pmpAllow8 s2 priv i mask := by
    intro i
    unfold pmpAllow8
    rcases h1 with ⟨c1, a01, a11, a21, a31, a41, a51, a61, a71⟩
    rcases h2 with ⟨c2, a02, a12, a22, a32, a42, a52, a62, a72⟩
    rw [c1, c2, a01, a02, a11, a12, a21, a22, a31, a32, a41, a42, a51, a52, a61, a62, a71, a72]
  have hSplit : pmpSplitsDword8 s1 a = pmpSplitsDword8 s2 a := by
    unfold pmpSplitsDword8
    rcases h1 with ⟨c1, a01, a11, a21, a31, a41, a51, a61, a71⟩
    rcases h2 with ⟨c2, a02, a12, a22, a32, a42, a52, a62, a72⟩
    rw [c1, c2, a01, a02, a11, a12, a21, a22, a31, a32, a41, a42, a51, a52, a61, a62, a71, a72]
  simp only [pmpAllow8Range, hEntry, hSplit]

private theorem ptSlot_toNat_rr (base : BitVec 64) (idx : BitVec 9) (hBase : base.toNat + 4096 < 2 ^ 64) :
    (base + (idx.zeroExtend 64 <<< 3)).toNat = base.toNat + 8 * idx.toNat := by
  have hIdx := idx.isLt
  have hSh : (idx.zeroExtend 64 <<< 3).toNat = 8 * idx.toNat := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_add, hSh]; omega

private theorem sv39WalkCore_eq_of_cleanPt {d : Dom} {s1 s2 : Stage3State}
    (hSatp1 : s1.satp = d.satp) (hSatp2 : s2.satp = d.satp)
    (hPmp1 : stage3PmpActive s1) (hPmp2 : stage3PmpActive s2)
    (hPt1 : ∀ a, inPtPages a = true → s1.mem a = cleanPtMem a)
    (hPt2 : ∀ a, inPtPages a = true → s2.mem a = cleanPtMem a) (va : BitVec 64) :
    sv39WalkCore s1.mem s1.satp va
      (fun a => pmpAllow8Range s1 PRIV_S a 8 PMP_R && inDramRange a 8) (fun _ => true) =
    sv39WalkCore s2.mem s2.satp va
      (fun a => pmpAllow8Range s2 PRIV_S a 8 PMP_R && inDramRange a 8) (fun _ => true) := by
  have hPmpEq : (fun a => pmpAllow8Range s1 PRIV_S a 8 PMP_R && inDramRange a 8) =
      (fun a => pmpAllow8Range s2 PRIV_S a 8 PMP_R && inDramRange a 8) :=
    funext fun a => by rw [pmpAllow8Range_eq_of_stage3Pmp hPmp1 hPmp2]
  rw [hSatp1, hSatp2, hPmpEq]
  obtain ⟨r8, r9, rB, rC⟩ := readU64_cleanPtMem_ptes
  unfold sv39WalkCore
  cases isCanonicalSv39 va
  · rfl
  · cases d with
    | A =>
      have hm : satpMode Dom.A.satp = SATP_MODE_SV39 := by decide
      have hb2 : (satpPpn Dom.A.satp).zeroExtend 64 <<< 12 = 0x80008000#64 := by decide
      have hb1 : (ptePpn PTE_DOMA_L2).zeroExtend 64 <<< 12 = 0x80009000#64 := by decide
      have hb0 : (ptePpn PTE_DOMA_L1).zeroExtend 64 <<< 12 = 0x8000A000#64 := by decide
      simp only [hm, hb2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have h2nat := ptSlot_toNat_rr 0x80008000#64 (va.extractLsb' 30 9) (by decide)
      have h2lt := (va.extractLsb' 30 9).isLt
      rw [readU64_cleanPt_eq hPt1 (by rw [h2nat]; simp only [BitVec.toNat_ofNat]; omega) (by rw [h2nat]; simp only [BitVec.toNat_ofNat]; omega),
          readU64_cleanPt_eq hPt2 (by rw [h2nat]; simp only [BitVec.toNat_ofNat]; omega) (by rw [h2nat]; simp only [BitVec.toNat_ofNat]; omega)]
      by_cases hv2 : va.extractLsb' 30 9 = 0#9
      · rw [hv2, show 0x80008000#64 + ((0#9).zeroExtend 64 <<< 3) = 0x80008000#64 by decide, r8]
        have hnl2 : (!pteValid PTE_DOMA_L2 || pteReserved PTE_DOMA_L2) = false ∧ pteIsLeaf PTE_DOMA_L2 = false := by decide
        simp only [hnl2.1, hnl2.2, hb1, Bool.false_eq_true, ↓reduceIte]
        have h1nat := ptSlot_toNat_rr 0x80009000#64 (va.extractLsb' 21 9) (by decide)
        have h1lt := (va.extractLsb' 21 9).isLt
        rw [readU64_cleanPt_eq hPt1 (by rw [h1nat]; simp only [BitVec.toNat_ofNat]; omega) (by rw [h1nat]; simp only [BitVec.toNat_ofNat]; omega),
            readU64_cleanPt_eq hPt2 (by rw [h1nat]; simp only [BitVec.toNat_ofNat]; omega) (by rw [h1nat]; simp only [BitVec.toNat_ofNat]; omega)]
        by_cases hv1 : va.extractLsb' 21 9 = 0#9
        · rw [hv1, show 0x80009000#64 + ((0#9).zeroExtend 64 <<< 3) = 0x80009000#64 by decide, r9]
          have hnl1 : (!pteValid PTE_DOMA_L1 || pteReserved PTE_DOMA_L1) = false ∧ pteIsLeaf PTE_DOMA_L1 = false := by decide
          simp only [hnl1.1, hnl1.2, hb0, Bool.false_eq_true, ↓reduceIte]
          have h0nat := ptSlot_toNat_rr 0x8000A000#64 (va.extractLsb' 12 9) (by decide)
          have h0lt := (va.extractLsb' 12 9).isLt
          rw [readU64_cleanPt_eq hPt1 (by rw [h0nat]; simp only [BitVec.toNat_ofNat]; omega) (by rw [h0nat]; simp only [BitVec.toNat_ofNat]; omega),
              readU64_cleanPt_eq hPt2 (by rw [h0nat]; simp only [BitVec.toNat_ofNat]; omega) (by rw [h0nat]; simp only [BitVec.toNat_ofNat]; omega)]
        · have hPos : 0 < (va.extractLsb' 21 9).toNat :=
            Nat.pos_of_ne_zero fun h0 => hv1 (BitVec.eq_of_toNat_eq (by simpa using h0))
          have hOff : (va.extractLsb' 21 9).zeroExtend 64 <<< 3 = BitVec.ofNat 64 (8 * (va.extractLsb' 21 9).toNat) := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
          rw [hOff, readU64_cleanPtMem_l2_l1_zero (.inr (.inl rfl)) hPos h1lt]
          simp only [show (!pteValid 0#64 || pteReserved 0#64) = true by decide, ↓reduceIte]
      · have hPos : 0 < (va.extractLsb' 30 9).toNat :=
          Nat.pos_of_ne_zero fun h0 => hv2 (BitVec.eq_of_toNat_eq (by simpa using h0))
        have hOff : (va.extractLsb' 30 9).zeroExtend 64 <<< 3 = BitVec.ofNat 64 (8 * (va.extractLsb' 30 9).toNat) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
        rw [hOff, readU64_cleanPtMem_l2_l1_zero (.inl rfl) hPos h2lt]
        simp only [show (!pteValid 0#64 || pteReserved 0#64) = true by decide, ↓reduceIte]
    | B =>
      have hm : satpMode Dom.B.satp = SATP_MODE_SV39 := by decide
      have hb2 : (satpPpn Dom.B.satp).zeroExtend 64 <<< 12 = 0x8000B000#64 := by decide
      have hb1 : (ptePpn PTE_DOMB_L2).zeroExtend 64 <<< 12 = 0x8000C000#64 := by decide
      have hb0 : (ptePpn PTE_DOMB_L1).zeroExtend 64 <<< 12 = 0x8000D000#64 := by decide
      simp only [hm, hb2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have h2nat := ptSlot_toNat_rr 0x8000B000#64 (va.extractLsb' 30 9) (by decide)
      have h2lt := (va.extractLsb' 30 9).isLt
      rw [readU64_cleanPt_eq hPt1 (by rw [h2nat]; simp only [BitVec.toNat_ofNat]; omega) (by rw [h2nat]; simp only [BitVec.toNat_ofNat]; omega),
          readU64_cleanPt_eq hPt2 (by rw [h2nat]; simp only [BitVec.toNat_ofNat]; omega) (by rw [h2nat]; simp only [BitVec.toNat_ofNat]; omega)]
      by_cases hv2 : va.extractLsb' 30 9 = 0#9
      · rw [hv2, show 0x8000B000#64 + ((0#9).zeroExtend 64 <<< 3) = 0x8000B000#64 by decide, rB]
        have hnl2 : (!pteValid PTE_DOMB_L2 || pteReserved PTE_DOMB_L2) = false ∧ pteIsLeaf PTE_DOMB_L2 = false := by decide
        simp only [hnl2.1, hnl2.2, hb1, Bool.false_eq_true, ↓reduceIte]
        have h1nat := ptSlot_toNat_rr 0x8000C000#64 (va.extractLsb' 21 9) (by decide)
        have h1lt := (va.extractLsb' 21 9).isLt
        rw [readU64_cleanPt_eq hPt1 (by rw [h1nat]; simp only [BitVec.toNat_ofNat]; omega) (by rw [h1nat]; simp only [BitVec.toNat_ofNat]; omega),
            readU64_cleanPt_eq hPt2 (by rw [h1nat]; simp only [BitVec.toNat_ofNat]; omega) (by rw [h1nat]; simp only [BitVec.toNat_ofNat]; omega)]
        by_cases hv1 : va.extractLsb' 21 9 = 0#9
        · rw [hv1, show 0x8000C000#64 + ((0#9).zeroExtend 64 <<< 3) = 0x8000C000#64 by decide, rC]
          have hnl1 : (!pteValid PTE_DOMB_L1 || pteReserved PTE_DOMB_L1) = false ∧ pteIsLeaf PTE_DOMB_L1 = false := by decide
          simp only [hnl1.1, hnl1.2, hb0, Bool.false_eq_true, ↓reduceIte]
          have h0nat := ptSlot_toNat_rr 0x8000D000#64 (va.extractLsb' 12 9) (by decide)
          have h0lt := (va.extractLsb' 12 9).isLt
          rw [readU64_cleanPt_eq hPt1 (by rw [h0nat]; simp only [BitVec.toNat_ofNat]; omega) (by rw [h0nat]; simp only [BitVec.toNat_ofNat]; omega),
              readU64_cleanPt_eq hPt2 (by rw [h0nat]; simp only [BitVec.toNat_ofNat]; omega) (by rw [h0nat]; simp only [BitVec.toNat_ofNat]; omega)]
        · have hPos : 0 < (va.extractLsb' 21 9).toNat :=
            Nat.pos_of_ne_zero fun h0 => hv1 (BitVec.eq_of_toNat_eq (by simpa using h0))
          have hOff : (va.extractLsb' 21 9).zeroExtend 64 <<< 3 = BitVec.ofNat 64 (8 * (va.extractLsb' 21 9).toNat) := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
          rw [hOff, readU64_cleanPtMem_l2_l1_zero (.inr (.inr (.inr rfl))) hPos h1lt]
          simp only [show (!pteValid 0#64 || pteReserved 0#64) = true by decide, ↓reduceIte]
      · have hPos : 0 < (va.extractLsb' 30 9).toNat :=
          Nat.pos_of_ne_zero fun h0 => hv2 (BitVec.eq_of_toNat_eq (by simpa using h0))
        have hOff : (va.extractLsb' 30 9).zeroExtend 64 <<< 3 = BitVec.ofNat 64 (8 * (va.extractLsb' 30 9).toNat) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
        rw [hOff, readU64_cleanPtMem_l2_l1_zero (.inr (.inr (.inl rfl))) hPos h2lt]
        simp only [show (!pteValid 0#64 || pteReserved 0#64) = true by decide, ↓reduceIte]

private theorem tlbCoherent3_transport_rr {cfg : TlbConfig} {d : Dom} {s1 s2 : Stage3State}
    {tlb : List HwTlbEntry}
    (hCoh : tlbCoherent3 cfg s1 tlb)
    (hSatp1 : s1.satp = d.satp) (hSatp2 : s2.satp = d.satp)
    (hPmp1 : stage3PmpActive s1) (hPmp2 : stage3PmpActive s2)
    (hPt1 : ∀ a, inPtPages a = true → s1.mem a = cleanPtMem a)
    (hPt2 : ∀ a, inPtPages a = true → s2.mem a = cleanPtMem a) :
    tlbCoherent3 cfg s2 tlb := by
  intro hSv e he va hCan hMatch
  rw [sv39WalkCore_eq_of_cleanPt hSatp2 hSatp1 hPmp2 hPmp1 hPt2 hPt1 va]
  rw [hSatp2, ← hSatp1] at hSv hMatch
  exact hCoh hSv e he va hCan hMatch

/-! ### Static Control-Flow & CSR Audit of All 322 Words of `bootStage3RoundRobinRom` -/

private theorem mstatusTrap_mprv (m : BitVec 64) (priv : BitVec 2) :
    (mstatusTrap m priv).getLsbD 17 = m.getLsbD 17 := by
  unfold mstatusTrap; simp

private theorem mstatusTrap_mie (m : BitVec 64) (priv : BitVec 2) :
    (mstatusTrap m priv).getLsbD 3 = false := by
  unfold mstatusTrap; simp

private theorem trap3_trapped_mono (st : Stage3State) (c v : BitVec 64) (h : st.trapped = true) :
    (trap3 st c v).trapped = true := by
  unfold trap3
  cases (st.mtvec != 0#64) <;> simp [h]

private theorem stepStage3_trapped_mono (st : Stage3State) (h : st.trapped = true) :
    (stepStage3 st).trapped = true := by
  have hIte : ∀ (c : Bool) (x y : Stage3State), x.trapped = true → y.trapped = true →
      (if c = true then x else y).trapped = true := fun c x y hx hy => by cases c <;> assumption
  unfold stepStage3
  cases hStop : st.stopped
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hBw : (bumpWalk { st with mcycle := st.mcycle + 1 }).trapped = true := by
      unfold bumpWalk; apply hIte <;> exact h
    generalize bumpWalk { st with mcycle := st.mcycle + 1 } = stf at hBw ⊢
    cases translateStage3 stf st.pc 4 .exec with
    | pageFault | accessFault | misaligned => exact trap3_trapped_mono stf _ _ hBw
    | ok pcPa =>
      dsimp only
      apply hIte
      · exact trap3_trapped_mono stf _ _ hBw
      · have hWr : ∀ (s : Stage3State) (rd : BitVec 5) (v : BitVec 64),
            s.trapped = true → (writeReg3 s rd v).trapped = true := fun s rd v hs => by
          unfold writeReg3; apply hIte <;> exact hs
        have hCsr : ∀ (s : Stage3State) (csr : BitVec 12) (v : BitVec 64),
            s.trapped = true → (writeCsr3 s csr v).trapped = true := fun s csr v hs => by
          unfold writeCsr3; dsimp only
          repeat' (apply hIte <;> try exact hs)
          all_goals exact hs
        have hLd : ∀ (p : BitVec 64) (rd : BitVec 5) (va : BitVec 64) (w : Nat) (sg : Bool),
            (doLoad3 stf p rd va w sg).trapped = true := fun p rd va w sg => by
          unfold doLoad3; dsimp only
          have hBd : (bumpDataWalk stf).trapped = true := by unfold bumpDataWalk; apply hIte <;> exact hBw
          generalize bumpDataWalk stf = b at hBd ⊢
          cases translateStage3 b.dataView va w .read with
          | pageFault | accessFault | misaligned => exact trap3_trapped_mono b _ _ hBd
          | ok pa =>
            dsimp only
            rcases w with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
            · exact trap3_trapped_mono b _ _ hBd
            · cases loadBytePhys3 b pa with
              | some _ => exact hWr b rd _ hBd
              | none => exact trap3_trapped_mono b _ _ hBd
            · apply hIte; exact hWr b rd _ hBd; exact trap3_trapped_mono b _ _ hBd
            · exact trap3_trapped_mono b _ _ hBd
            · apply hIte; exact hWr b rd _ hBd; exact trap3_trapped_mono b _ _ hBd
            · exact trap3_trapped_mono b _ _ hBd
            · exact trap3_trapped_mono b _ _ hBd
            · exact trap3_trapped_mono b _ _ hBd
            · apply hIte; exact hWr b rd _ hBd; exact trap3_trapped_mono b _ _ hBd
            · exact trap3_trapped_mono b _ _ hBd
        have hSt : ∀ (p va val : BitVec 64) (w : Nat),
            (doStore3 stf p va val w).trapped = true := fun p va val w => by
          unfold doStore3; dsimp only
          have hBd : (bumpDataWalk stf).trapped = true := by unfold bumpDataWalk; apply hIte <;> exact hBw
          generalize bumpDataWalk stf = b at hBd ⊢
          cases translateStage3 b.dataView va w .write with
          | pageFault | accessFault | misaligned => exact trap3_trapped_mono b _ _ hBd
          | ok pa =>
            dsimp only
            rcases w with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
            · exact trap3_trapped_mono b _ _ hBd
            · cases hU0 : (pa == UART0_BASE)
              · cases hU1 : (UART0_BASE < pa && pa < UART0_BASE + 8#64)
                · cases hD : inDram pa <;>
                    simp only [storeBytePhys3, hU0, hU1, hD, Bool.false_eq_true, ↓reduceIte]
                  · exact trap3_trapped_mono b _ _ hBd
                  · exact hBd
                · simp only [storeBytePhys3, hU0, hU1, Bool.false_eq_true, ↓reduceIte]; exact hBd
              · simp only [storeBytePhys3, hU0, ↓reduceIte]; exact hBd
            · apply hIte; exact hBd; exact trap3_trapped_mono b _ _ hBd
            · exact trap3_trapped_mono b _ _ hBd
            · apply hIte; exact hBd; exact trap3_trapped_mono b _ _ hBd
            · exact trap3_trapped_mono b _ _ hBd
            · exact trap3_trapped_mono b _ _ hBd
            · exact trap3_trapped_mono b _ _ hBd
            · apply hIte; exact hBd; exact trap3_trapped_mono b _ _ hBd
            · exact trap3_trapped_mono b _ _ hBd
        cases decodeStage3 (readU32 stf.mem pcPa) with
        | fence => exact hBw
        | sfenceVma _ _ => apply hIte; exact trap3_trapped_mono stf _ _ hBw; exact hBw
        | sret => apply hIte; exact trap3_trapped_mono stf _ _ hBw; exact hBw
        | mul _ _ _ | mulhu _ _ _ | divu _ _ _ | remu _ _ _ | mulDiv _ _ _ _
        | addiw _ _ _ | slliw _ _ _ | srliw _ _ _ | sraiw _ _ _
        | addw _ _ _ | subw _ _ _ | sllw _ _ _ | srlw _ _ _ | sraw _ _ _ => exact hWr stf _ _ hBw
        | base b =>
          cases b with
          | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ => exact hLd _ _ _ _ _
          | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ => exact hSt _ _ _ _
          | jal _ _ | jalr _ _ _ => apply hIte; exact trap3_trapped_mono stf _ _ hBw; exact hWr stf _ _ hBw
          | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
            apply hIte; exact trap3_trapped_mono stf _ _ hBw; exact hBw
          | csrrw _ _ _ | csrrwi _ _ _ =>
            apply hIte; exact trap3_trapped_mono stf _ _ hBw; exact hCsr _ _ _ (hWr stf _ _ hBw)
          | csrrs _ _ _ | csrrc _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
            apply hIte
            · exact trap3_trapped_mono stf _ _ hBw
            · exact hIte _ _ _ (hCsr _ _ _ (hWr stf _ _ hBw)) (hWr stf _ _ hBw)
          | ecall | ebreak | illegal _ => exact trap3_trapped_mono stf _ _ hBw
          | wfi | mret => apply hIte; exact trap3_trapped_mono stf _ _ hBw; exact hBw
          | _ => exact hWr stf _ _ hBw
  · simp only [↓reduceIte]; exact h

private theorem stepClint_trapped_mono (i : Sample) (m : ClintState) (h : m.irq.base.trapped = true) :
    (stepClint i m).irq.base.trapped = true := by
  unfold stepClint
  cases (if m.starts i then clintAccess m.irq.base else none) with
  | some x =>
    rcases x with ⟨a, r, p⟩
    dsimp only [ClintState.access]
    have hBd : (bumpDataWalk (PhysProofISA.Stage3Clint.running m.irq.base)).trapped = true := by
      unfold bumpDataWalk PhysProofISA.Stage3Clint.running bumpWalk; split <;> split <;> exact h
    split
    · cases r <;> exact hBd
    · unfold writeReg3; split <;> exact hBd
  | none =>
    dsimp only [stepIrq]
    split
    · split <;> exact h
    · cases m.irq.taken (m.lines i) with
      | some _ => exact h
      | none =>
        cases irqAccess m.irq.base with
        | some _ =>
          dsimp only [IrqState.access]
          unfold writeReg3; split <;> exact h
        | none => exact stepStage3_trapped_mono m.irq.base h

private theorem runClint_trapped_mono (n : Nat) (smps : Nat → Sample) (m : ClintState)
    (h : m.irq.base.trapped = true) :
    (runClint n smps m).irq.base.trapped = true := by
  induction n generalizing smps m with
  | zero => exact h
  | succ n ih => exact ih (fun k => smps (k + 1)) (stepClint (smps 0) m) (stepClint_trapped_mono (smps 0) m h)

private theorem rrPcOf_inj {i j : Nat} (hi : i < 322) (hj : j < 322) (h : rrPcOf i = rrPcOf j) : i = j := by
  have hNat := congrArg BitVec.toNat h
  unfold rrPcOf at hNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hNat
  omega

private theorem rrPcOf_succ (i : Nat) : rrPcOf i + 4#64 = rrPcOf (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  unfold rrPcOf
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private def rrPmpRefState : Stage3State :=
  { pmpcfg0 := STAGE3_PMPCFG0, pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1,
    pmpaddr2 := STAGE3_PMPADDR2, pmpaddr3 := STAGE3_PMPADDR3, pmpaddr4 := STAGE3_PMPADDR4,
    pmpaddr5 := STAGE3_PMPADDR5, pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7,
    privMode := PRIV_M }

private theorem crossesPageSv39_mmode (st : Stage3State) (hPriv : st.privMode = PRIV_M)
    (va : BitVec 64) (w : Nat) : crossesPageSv39 st va w = false := by
  unfold crossesPageSv39; rw [hPriv]; rfl

private theorem rr_pmp_active_rom_or_vault (st : Stage3State) (hp : stage3PmpActive st) {a : BitVec 64}
    (ha : 0x80000000 ≤ a.toNat ∧ a.toNat < 0x80002000) (mask : BitVec 8) :
    pmpAllow8 st PRIV_M a mask = true := by
  obtain ⟨c, a0, a1, a2, a3, a4, a5, a6, a7⟩ := hp
  unfold pmpAllow8 pmpAllow8Raw; rw [c, a0, a1, a2, a3, a4, a5, a6, a7]; dsimp only
  have hm0 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 0 8) 0#64 STAGE3_PMPADDR0 a = inMModeRom a := by
    change napotMatch STAGE1_PMPADDR0 a = inMModeRom a; exact stage1_napot0_iff a
  have hm1 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 8 8) STAGE3_PMPADDR0 STAGE3_PMPADDR1 a = inVault a := by
    change napotMatch STAGE1_PMPADDR1 a = inVault a; exact stage1_napot1_iff a
  rw [hm0, hm1]
  by_cases h1 : a.toNat < 0x80001000
  · have hR : inMModeRom a = true := by
      unfold inMModeRom; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]; omega
    rw [hR]; rfl
  · have hR : inMModeRom a = false := by
      unfold inMModeRom; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
    have hV : inVault a = true := by
      unfold inVault; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]; omega
    rw [hR, hV]; rfl

private theorem rr_pmp_active_outside_dram (st : Stage3State) (hp : stage3PmpActive st) {a : BitVec 64}
    (ha : a.toNat < 0x80000000) (mask : BitVec 8) : pmpAllow8 st PRIV_M a mask = true := by
  obtain ⟨c, a0, a1, a2, a3, a4, a5, a6, a7⟩ := hp
  unfold pmpAllow8 pmpAllow8Raw; rw [c, a0, a1, a2, a3, a4, a5, a6, a7]; dsimp only
  have hm0 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 0 8) 0#64 STAGE3_PMPADDR0 a = false := by
    change napotMatch STAGE1_PMPADDR0 a = false; rw [stage1_napot0_iff]
    unfold inMModeRom; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm1 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 8 8) STAGE3_PMPADDR0 STAGE3_PMPADDR1 a = false := by
    change napotMatch STAGE1_PMPADDR1 a = false; rw [stage1_napot1_iff]
    unfold inVault; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm2 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 16 8) STAGE3_PMPADDR1 STAGE3_PMPADDR2 a = false := by
    change napotMatch STAGE1_PMPADDR2 a = false; rw [stage1_napot2_iff]
    unfold inUCode; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm3 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 24 8) STAGE3_PMPADDR2 STAGE3_PMPADDR3 a = false := by
    change napotMatch STAGE1_PMPADDR3 a = false; rw [stage1_napot3_iff]
    unfold inUData; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm4 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 32 8) STAGE3_PMPADDR3 STAGE3_PMPADDR4 a = false := by
    change napotMatch STAGE3_PMPADDR4 a = false; rw [stage3_napot4_iff]
    unfold inDomBCode; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm5 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 40 8) STAGE3_PMPADDR4 STAGE3_PMPADDR5 a = false := by
    change napotMatch STAGE3_PMPADDR5 a = false; rw [stage3_napot5_iff]
    unfold inDomBData; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm6 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 48 8) STAGE3_PMPADDR5 STAGE3_PMPADDR6 a = false := by
    change napotMatch STAGE3_PMPADDR6 a = false; rw [stage3_napot6_iff]
    unfold inStage3Pt; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm7 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 56 8) STAGE3_PMPADDR6 STAGE3_PMPADDR7 a = false := rfl
  rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7]; rfl

private theorem pmpGate_rrPcOf_of_zero (st : Stage3State) (hPriv : st.privMode = PRIV_M)
    (hCfg : st.pmpcfg0 = 0#64) (i : Nat) :
    pmpGate st (rrPcOf i) (rrPcOf i) 4 .exec = .ok (rrPcOf i) := by
  have hMatch0 : ∀ lo hi' a, pmpEntryMatch 0#8 lo hi' a = false := fun lo hi' a => by
    unfold pmpEntryMatch; simp
  have hAllow : ∀ a, pmpAllow8 st PRIV_M a PMP_X = true := fun a => by
    unfold pmpAllow8 pmpAllow8Raw
    rw [hCfg]
    simp only [show (0#64 : BitVec 64).extractLsb' 0 8 = 0#8 by decide,
      show (0#64 : BitVec 64).extractLsb' 8 8 = 0#8 by decide,
      show (0#64 : BitVec 64).extractLsb' 16 8 = 0#8 by decide,
      show (0#64 : BitVec 64).extractLsb' 24 8 = 0#8 by decide,
      show (0#64 : BitVec 64).extractLsb' 32 8 = 0#8 by decide,
      show (0#64 : BitVec 64).extractLsb' 40 8 = 0#8 by decide,
      show (0#64 : BitVec 64).extractLsb' 48 8 = 0#8 by decide,
      show (0#64 : BitVec 64).extractLsb' 56 8 = 0#8 by decide,
      hMatch0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  unfold pmpGate
  rw [crossesPageSv39_mmode st hPriv, hPriv]
  simp only [Bool.false_eq_true, ↓reduceIte, pmpAllow8Range, accessToPmpMask, hAllow, Bool.and_self]

private theorem pmpGate_rrPcOf_of_active (st : Stage3State) (hPriv : st.privMode = PRIV_M)
    (hPmp : stage3PmpActive st) (i : Nat) (hi : i < 322) :
    pmpGate st (rrPcOf i) (rrPcOf i) 4 .exec = .ok (rrPcOf i) := by
  have hb : ∀ j, j < 4 → 0x80000000 ≤ (rrPcOf i + BitVec.ofNat 64 j).toNat ∧
      (rrPcOf i + BitVec.ofNat 64 j).toNat < 0x80002000 := by
    intro j hj; unfold rrPcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h0 : 0x80000000 ≤ (rrPcOf i).toNat ∧ (rrPcOf i).toNat < 0x80002000 := by
    unfold rrPcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold pmpGate
  rw [crossesPageSv39_mmode st hPriv, hPriv]
  simp only [Bool.false_eq_true, ↓reduceIte, pmpAllow8Range, accessToPmpMask,
    rr_pmp_active_rom_or_vault st hPmp h0,
    rr_pmp_active_rom_or_vault st hPmp (hb 1 (by decide)),
    rr_pmp_active_rom_or_vault st hPmp (hb 2 (by decide)),
    rr_pmp_active_rom_or_vault st hPmp (hb 3 (by decide)), Bool.and_self]

private theorem inDramRange_rrPcOf (i : Nat) (hi : i < 322) :
    inDramRange (rrPcOf i) 4 = true := by
  have hK : ∀ k : Fin 322, inDramRange (rrPcOf k.val) 4 = true := by decide +kernel
  exact hK ⟨i, hi⟩

private theorem rr_taken_none_of_mie0 (m : ClintState) (hPriv : m.irq.base.privMode = PRIV_M)
    (hMie : m.irq.base.mstatus.getLsbD 3 = false) (lines : BitVec 3) :
    m.irq.taken lines = none := by
  have hOn : irqOn m.irq.base = false := by
    unfold irqOn; simp [hPriv]; simpa [BitVec.getLsbD_eq_getElem] using hMie
  unfold IrqState.taken; rw [hOn]; rfl

/-- Compute target ROM word index for a branch/jal offset `off` from `i`, returning `some j` iff
    `rrPcOf i + off = rrPcOf j` with `j < 322`. -/
private def rrTargetIdx (i : Nat) (off : BitVec 64) : Option Nat :=
  let t := rrPcOf i + off
  if 0x80000000#64 <= t && t < 0x80000508#64 && (t &&& 3#64 == 0#64) then
    some ((t - 0x80000000#64).toNat / 4)
  else none

private theorem rrTargetIdx_eq {i j : Nat} {off : BitVec 64} (h : rrTargetIdx i off = some j) :
    j < 322 ∧ rrPcOf i + off = rrPcOf j ∧ jumpMisaligned (rrPcOf i + off) = false := by
  unfold rrTargetIdx at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    generalize hx : rrPcOf i + off = x at hc ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, BitVec.le_def, BitVec.lt_def] at hc
    obtain ⟨⟨hLo, hHi⟩, hMod⟩ := hc
    have hBase : (0x80000000#64).toNat = 0x80000000 := by rw [BitVec.toNat_ofNat]
    have hHiC : (0x80000508#64).toNat = 0x80000508 := by rw [BitVec.toNat_ofNat]
    have h3C : (3#64).toNat = 3 := by rw [BitVec.toNat_ofNat]
    have hLo' : 0x80000000 ≤ x.toNat := by rw [hBase] at hLo; exact hLo
    have hHi' : x.toNat < 0x80000508 := by rw [hHiC] at hHi; exact hHi
    have h4 : x.toNat % 4 = 0 := by
      have hN := congrArg BitVec.toNat hMod
      rw [BitVec.toNat_and, h3C, BitVec.toNat_zero] at hN
      have hAnd : x.toNat &&& 3 = x.toNat % 4 := Nat.and_two_pow_sub_one_eq_mod x.toNat 2
      omega
    have hSub : (x - 0x80000000#64).toNat = x.toNat - 0x80000000 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hBase]; exact hLo'), hBase]
    refine ⟨by omega, ?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      rw [hSub]; unfold rrPcOf
      rw [BitVec.toNat_add, hBase, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 4 * ((x.toNat - 0x80000000) / 4) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80000000 + 4 * ((x.toNat - 0x80000000) / 4) < 2 ^ 64)]
      omega
    · unfold jumpMisaligned; rw [bne_eq_false_iff_eq]; exact hMod
  · cases h

/-- Static verifier over all 322 words of `bootStage3RoundRobinRom`, checked once by `decide +kernel`. -/
private def rrWordPolicyOk (i : Nat) : Bool :=
  let ins := decodeStage3 (rrRomWord i)
  let inSub (j : Nat) : Bool := 306 <= j && j < 322
  let csrWriteOk (csr : BitVec 12) (isCsrrc : Bool) : Bool :=
    (csr != CSR_SATP || i == 97 || i == 251) &&
    (csr != CSR_MSTATUS || (i == 86 && isCsrrc)) &&
    (csr != CSR_MTVEC || i == 64) &&
    (csr != CSR_PMPCFG0 || i == 91) &&
    ((csr != CSR_PMPADDR0 && csr != CSR_PMPADDR1 && csr != CSR_PMPADDR2 && csr != CSR_PMPADDR3 &&
      csr != CSR_PMPADDR4 && csr != CSR_PMPADDR5 && csr != CSR_PMPADDR6 && csr != CSR_PMPADDR7) || i < 92)
  let targetOk (j : Nat) : Bool :=
    j < 322 &&
    (i < 62 → j <= 62) &&
    (i < 65 → j <= 65) &&
    (65 <= i → 65 <= j) &&
    (92 <= i → 92 <= j) &&
    (102 <= i → 102 <= j) &&
    (!inSub i → !inSub j || i == 170 || i == 184) &&
    (inSub i → inSub j)
  let seqOk : Bool := targetOk (i + 1) && i != 321
  let noRaWrite (rd : BitVec 5) : Bool := !inSub i || rd != 1#5
  let brOk (off : BitVec 13) : Bool :=
    !(62 <= i && i < 102) && seqOk &&
    match rrTargetIdx i (BitVec.signExtend 64 off) with
    | some j => targetOk j
    | none => false
  match ins with
  | .sfenceVma rs1 rs2 => (i == 98 || i == 252) && rs1 == 0#5 && rs2 == 0#5 && seqOk
  | .fence => seqOk
  | .mul rd _ _ | .mulhu rd _ _ | .divu rd _ _ | .remu rd _ _ | .mulDiv _ rd _ _
  | .addiw rd _ _ | .slliw rd _ _ | .srliw rd _ _ | .sraiw rd _ _
  | .addw rd _ _ | .subw rd _ _ | .sllw rd _ _ | .srlw rd _ _ | .sraw rd _ _ =>
    seqOk && noRaWrite rd
  | .sret => false
  | .base b =>
    match b with
    | .lui rd _ | .auipc rd _
    | .addi rd _ _ | .slti rd _ _ | .sltiu rd _ _ | .xori rd _ _ | .ori rd _ _ | .andi rd _ _
    | .slli rd _ _ | .srli rd _ _ | .srai rd _ _
    | .add rd _ _ | .sub rd _ _ | .sll rd _ _ | .slt rd _ _ | .sltu rd _ _
    | .xor rd _ _ | .srl rd _ _ | .sra rd _ _ | .or rd _ _ | .and rd _ _ =>
      seqOk && noRaWrite rd
    | .lb rd _ _ | .lbu rd _ _ | .lh rd _ _ | .lhu rd _ _ | .lw rd _ _ | .lwu rd _ _ | .ld rd _ _ =>
      !(i < 102) && !inSub i && seqOk && noRaWrite rd
    | .sb _ _ _ | .sh _ _ _ | .sw _ _ _ | .sd _ _ _ =>
      !(62 <= i && i < 102) && !inSub i && seqOk
    | .beq _ _ off | .bne _ _ off | .blt _ _ off | .bge _ _ off | .bltu _ _ off | .bgeu _ _ off =>
      brOk off
    | .jal rd off =>
      !(62 <= i && i < 101) && !inSub i && noRaWrite rd &&
      match rrTargetIdx i (BitVec.signExtend 64 off) with
      | some j =>
        targetOk j &&
        (!inSub j || (rd == 1#5 && (i == 170 || i == 184) && i + 1 < 306 && 102 <= i + 1))
      | none => false
    | .jalr rd rs1 off => i == 321 && rd == 0#5 && rs1 == 1#5 && off == 0#12
    | .csrrw rd _ csr => !inSub i && seqOk && noRaWrite rd && csrWriteOk csr false
    | .csrrs rd rs1 csr =>
      !inSub i && seqOk && noRaWrite rd && (rs1 == 0#5 || csrWriteOk csr false)
    | .csrrc rd rs1 csr =>
      !inSub i && seqOk && noRaWrite rd && (rs1 == 0#5 || csrWriteOk csr true)
    | .mret => i == 294
    | .wfi => i == 304 && seqOk
    | .csrrwi _ _ _ | .csrrsi _ _ _ | .csrrci _ _ _ | .ecall | .ebreak | .illegal _ => false

private theorem rrRom_policy_ok : ∀ i : Fin 322, rrWordPolicyOk i.val = true := by
  decide +kernel

/-! ### Stage A: Boot Prefix (`0..61`), Straight-Line Setup (`62..101`), and Handler Invariant (`102..321`) -/

private theorem rr_mmode_step_tlb (cfg : TlbConfig) (i : Sample) (mt : ClintTlbState)
    (m : ClintState) (idx : Nat) (hIdx : idx < 322)
    (hEq : ClintArchEqModWalks mt.clint m)
    (hPriv : m.irq.base.privMode = PRIV_M)
    (hMprv : m.irq.base.mstatus.getLsbD 17 = false)
    (hMie : m.irq.base.mstatus.getLsbD 3 = false)
    (hHalt : m.irq.base.halted = false)
    (hRom : RRRomLoaded m.irq.base.mem)
    (hPc : m.irq.base.pc = rrPcOf idx)
    (hPmp : m.irq.base.pmpcfg0 = 0#64 ∨ stage3PmpActive m.irq.base) :
    ClintArchEqModWalks (stepClintTlb cfg i mt).clint (stepClint i m) ∧
    ((idx = 98 ∨ idx = 252) → (stepClintTlb cfg i mt).tlb = []) ∧
    (idx ≠ 98 → idx ≠ 252 → (stepClintTlb cfg i mt).tlb = mt.tlb) := by
  have hPrivT : mt.clint.irq.base.privMode = PRIV_M := (clintArchEq_priv hEq).trans hPriv
  have hMprvT : mt.clint.irq.base.mstatus.getLsbD 17 = false := by
    rw [clintArchEq_mstatus hEq]; exact hMprv
  have hMm := stepClintTlb_mmode_refines cfg i mt hPrivT hMprvT
  have hRef : ClintArchEqModWalks (stepClintTlb cfg i mt).clint (stepClint i m) :=
    clintArchEq_trans hMm.1 (stepClint_archEqModWalks i hEq)
  have hPcT : mt.clint.irq.base.pc = rrPcOf idx := (clintArchEq_pc hEq).trans hPc
  have hMemT : mt.clint.irq.base.mem = m.irq.base.mem := clintArchEq_mem hEq
  have hHaltT : mt.clint.irq.base.halted = false := (clintArchEq_halted hEq).trans hHalt
  have hMieT : mt.clint.irq.base.mstatus.getLsbD 3 = false := by
    rw [clintArchEq_mstatus hEq]; exact hMie
  have hStartsT : mt.clint.starts i = true := by
    unfold ClintState.starts
    rw [hHaltT, rr_taken_none_of_mie0 mt.clint hPrivT hMieT (mt.clint.lines i)]; rfl
  have hGateT : pmpGate { mt.clint.irq.base with mcycle := mt.clint.irq.base.mcycle + 1 }
      mt.clint.irq.base.pc mt.clint.irq.base.pc 4 .exec = .ok (rrPcOf idx) := by
    rw [hPcT]
    rcases hPmp with hCfg0 | hAct
    · apply pmpGate_rrPcOf_of_zero _ hPrivT
      have hRec := clintArchEq_with hEq
      have : mt.clint.irq.base.pmpcfg0 = m.irq.base.pmpcfg0 := by rw [hRec]
      exact this.trans hCfg0
    · apply pmpGate_rrPcOf_of_active _ hPrivT
      have hRec := clintArchEq_with hEq
      rw [hRec] at hAct
      exact hAct
      exact hIdx
  have hDram := inDramRange_rrPcOf idx hIdx
  have hReadT : readU32 mt.clint.irq.base.mem (rrPcOf idx) = rrRomWord idx := by
    rw [hMemT]; exact hRom idx hIdx
  refine ⟨hRef, ?_, ?_⟩
  · intro hSf
    apply hMm.2.1 (rrPcOf idx) hStartsT hGateT hDram
    rw [hReadT]
    rcases hSf with rfl | rfl
    · decide +kernel
    · decide +kernel
  · intro h98 h252
    apply hMm.2.2
    intro pcPa _ hGate' _ rs1 rs2 hDec
    have hPa : pcPa = rrPcOf idx := by
      have hOk := hGateT.symm.trans hGate'
      cases hOk; rfl
    subst hPa
    rw [hReadT] at hDec
    have hPol := rrRom_policy_ok ⟨idx, hIdx⟩
    unfold rrWordPolicyOk at hPol; dsimp only at hPol
    rw [hDec] at hPol
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hPol
    rcases hPol.1.1.1 with h | h
    · exact h98 h
    · exact h252 h

/-- Every word `0..61` is strictly ALU, `bne`, `sb`, or `sd`, with zero loads, zero CSRs, zero
    `sfence.vma`, and all targets in `0..62`. -/
private def rrPre62WordOk (i : Nat) : Bool :=
  match decodeStage3 (rrRomWord i) with
  | .base (.lui _ _) | .base (.auipc _ _)
  | .base (.addi _ _ _) | .base (.ori _ _ _) | .base (.slli _ _ _)
  | .base (.add _ _ _) | .base (.sub _ _ _) | .base (.sb _ _ _) | .base (.sd _ _ _) =>
    i + 1 <= 62
  | .base (.bne _ _ off) =>
    i + 1 <= 62 &&
    match rrTargetIdx i (BitVec.signExtend 64 off) with
    | some j => j <= 62
    | none => false
  | _ => false

private theorem rrPre62_ok : ∀ i : Fin 62, rrPre62WordOk i.val = true := by
  decide +kernel

private theorem rrPre62_step (i : Sample) (m : ClintState) (idx : Nat) (hIdx : idx < 62)
    (hPriv : m.irq.base.privMode = PRIV_M) (hHalt : m.irq.base.halted = false)
    (hMs : m.irq.base.mstatus = 0x0000000A00001800#64) (hMtvec : m.irq.base.mtvec = 0#64)
    (hCfg : m.irq.base.pmpcfg0 = 0#64) (hSatp : m.irq.base.satp = 0#64)
    (hA0 : m.irq.base.pmpaddr0 = 0#64) (hA1 : m.irq.base.pmpaddr1 = 0#64)
    (hA2 : m.irq.base.pmpaddr2 = 0#64) (hA3 : m.irq.base.pmpaddr3 = 0#64)
    (hA4 : m.irq.base.pmpaddr4 = 0#64) (hA5 : m.irq.base.pmpaddr5 = 0#64)
    (hA6 : m.irq.base.pmpaddr6 = 0#64) (hA7 : m.irq.base.pmpaddr7 = 0#64)
    (hRom : RRRomLoaded m.irq.base.mem) (hPc : m.irq.base.pc = rrPcOf idx)
    (hNotTrapped : (stepClint i m).irq.base.trapped = false) :
    let m' := stepClint i m
    m'.irq.base.privMode = PRIV_M ∧ m'.irq.base.halted = false ∧
    m'.irq.base.mstatus = 0x0000000A00001800#64 ∧ m'.irq.base.mtvec = 0#64 ∧
    m'.irq.base.pmpcfg0 = 0#64 ∧ m'.irq.base.satp = 0#64 ∧
    (m'.irq.base.pmpaddr0 = 0#64 ∧ m'.irq.base.pmpaddr1 = 0#64 ∧
     m'.irq.base.pmpaddr2 = 0#64 ∧ m'.irq.base.pmpaddr3 = 0#64 ∧
     m'.irq.base.pmpaddr4 = 0#64 ∧ m'.irq.base.pmpaddr5 = 0#64 ∧
     m'.irq.base.pmpaddr6 = 0#64 ∧ m'.irq.base.pmpaddr7 = 0#64) ∧
    ∃ idx', idx' ≤ 62 ∧ m'.irq.base.pc = rrPcOf idx' := by
  intro m'
  have hAZ : m.irq.base.pmpaddr0 = 0#64 ∧ m.irq.base.pmpaddr1 = 0#64 ∧
      m.irq.base.pmpaddr2 = 0#64 ∧ m.irq.base.pmpaddr3 = 0#64 ∧
      m.irq.base.pmpaddr4 = 0#64 ∧ m.irq.base.pmpaddr5 = 0#64 ∧
      m.irq.base.pmpaddr6 = 0#64 ∧ m.irq.base.pmpaddr7 = 0#64 :=
    ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
  have hMprv : m.irq.base.mstatus.getLsbD 17 = false := by rw [hMs]; decide
  have hMie : m.irq.base.mstatus.getLsbD 3 = false := by rw [hMs]; decide
  have hTaken := rr_taken_none_of_mie0 m hPriv hMie (m.lines i)
  have hStarts : m.starts i = true := by unfold ClintState.starts; rw [hHalt, hTaken]; rfl
  have hBw : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } =
      { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by unfold bumpWalk; rw [hPriv]; rfl
  have hBd : bumpDataWalk (PhysProofISA.Stage3Clint.running m.irq.base) =
      { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
    change bumpDataWalk (bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) = _
    rw [hBw]; unfold bumpDataWalk effectivePriv; rw [hPriv, hMprv]; rfl
  have hGate := pmpGate_rrPcOf_of_zero { m.irq.base with mcycle := m.irq.base.mcycle + 1 } hPriv hCfg idx
  have hTrM : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } m.irq.base.pc 4 .exec = .ok (rrPcOf idx) := by
    unfold translateStage3
    have hC : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 }.privMode == PRIV_M ||
        satpMode { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.satp == SATP_MODE_BARE) = true := by
      simp [hPriv]
    simp only [hC, ↓reduceIte]; conv => lhs; arg 2; rw [hPc]
    conv => lhs; arg 3; rw [hPc]
    exact hGate
  have hDram := inDramRange_rrPcOf idx (by omega)
  have hWord := hRom idx (by omega)
  have hSucc := rrPcOf_succ idx
  have hFw : PhysProofISA.Stage3Irq.fetchWord m.irq.base = some (rrRomWord idx) := by
    unfold PhysProofISA.Stage3Irq.fetchWord; rw [hBw, hTrM]; dsimp only; rw [hDram]; simp [hWord]
  have hPol := rrPre62_ok ⟨idx, hIdx⟩
  unfold rrPre62WordOk at hPol
  have hIaNone : irqAccess m.irq.base = none := by
    unfold irqAccess; rw [hFw]; dsimp only
    cases hD : decodeStage3 (rrRomWord idx) with
    | base b => rw [hD] at hPol; cases b <;> first | cases hPol | rfl
    | _ => rw [hD] at hPol; cases hPol
  have hStepUnfold : m' = match clintAccess m.irq.base with
      | some (a, r, p) => m.access i a r p
      | none =>
        let st' := s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord idx) (decodeStage3 (rrRomWord idx))
        { m with irq := { m.irq with base := st' } } := by
    dsimp only [m']; unfold stepClint; rw [hStarts]; simp only [↓reduceIte]
    cases clintAccess m.irq.base with
    | some _ => rfl
    | none =>
      have hIrq : stepIrq (m.lines i) m.irq = { m.irq with base := stepStage3 m.irq.base } := by
        unfold stepIrq; rw [hHalt, hTaken]; dsimp only; rw [hIaNone]; rfl
      have hExec := stepStage3_eq_execBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 }
        (rrPcOf idx) (rrRomWord idx) hHalt hBw hTrM hDram hWord
      rw [hIrq, hExec]
  cases hCa : clintAccess m.irq.base with
  | some x =>
    rcases x with ⟨a, r, p⟩
    rw [hCa] at hStepUnfold; rw [hStepUnfold]; unfold ClintState.access; dsimp only; rw [hBd]
    split
    · cases r <;> exact ⟨hPriv, hHalt, hMs, hMtvec, hCfg, hSatp, hAZ, ⟨idx + 1, by omega, by rw [hPc, hSucc]⟩⟩
    · have hWf := writeReg3_fields { m.irq.base with mcycle := m.irq.base.mcycle + 1 } a.rd (p.load a.signed (m.read i r))
      exact ⟨hWf.1.trans hPriv, hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hHalt,
        hWf.2.1.trans hMs, hWf.2.2.1.trans hMtvec, hWf.2.2.2.2.1.trans hCfg, hWf.2.2.2.1.trans hSatp,
        ⟨hWf.2.2.2.2.2.1.trans hA0, hWf.2.2.2.2.2.2.1.trans hA1, hWf.2.2.2.2.2.2.2.1.trans hA2,
         hWf.2.2.2.2.2.2.2.2.1.trans hA3, hWf.2.2.2.2.2.2.2.2.2.1.trans hA4, hWf.2.2.2.2.2.2.2.2.2.2.1.trans hA5,
         hWf.2.2.2.2.2.2.2.2.2.2.2.1.trans hA6, hWf.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hA7⟩,
        ⟨idx + 1, by omega, by rw [hPc, hSucc]⟩⟩
  | none =>
    rw [hCa] at hStepUnfold; dsimp only at hStepUnfold
    have hNoTrap : ∀ c v, m' = { m with irq := { m.irq with base := trap3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } c v } } → False := by
      intro c v hEq
      have hT : m'.irq.base.trapped = true := by rw [hEq]; unfold trap3; simp [hMtvec]
      rw [hT] at hNotTrapped; cases hNotTrapped
    cases hD : decodeStage3 (rrRomWord idx) with
    | base b =>
      rw [hD] at hPol hStepUnfold
      cases b with
      | lui rd _ | auipc rd _ | addi rd _ _ | ori rd _ _ | slli rd _ _ | add rd _ _ | sub rd _ _ =>
        unfold s3ExecBody at hStepUnfold; dsimp only at hStepUnfold
        have hWf := fun v => writeReg3_fields { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v
        rw [hStepUnfold]
        exact ⟨(hWf _).1.trans hPriv, (hWf _).2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hHalt,
          (hWf _).2.1.trans hMs, (hWf _).2.2.1.trans hMtvec, (hWf _).2.2.2.2.1.trans hCfg, (hWf _).2.2.2.1.trans hSatp,
          ⟨(hWf _).2.2.2.2.2.1.trans hA0, (hWf _).2.2.2.2.2.2.1.trans hA1, (hWf _).2.2.2.2.2.2.2.1.trans hA2,
           (hWf _).2.2.2.2.2.2.2.2.1.trans hA3, (hWf _).2.2.2.2.2.2.2.2.2.1.trans hA4, (hWf _).2.2.2.2.2.2.2.2.2.2.1.trans hA5,
           (hWf _).2.2.2.2.2.2.2.2.2.2.2.1.trans hA6, (hWf _).2.2.2.2.2.2.2.2.2.2.2.2.1.trans hA7⟩,
          ⟨idx + 1, by omega, by rw [hPc, hSucc]⟩⟩
      | sb rs1 rs2 imm12 =>
        generalize hst1 : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 } : Stage3State) = st1 at hStepUnfold
        have hSt1Priv : st1.privMode = PRIV_M := by rw [← hst1]; exact hPriv
        have hSt1Mprv : st1.mstatus.getLsbD 17 = false := by rw [← hst1]; exact hMprv
        unfold s3ExecBody doStore3 at hStepUnfold; dsimp only at hStepUnfold
        have hBdS : bumpDataWalk st1 = st1 := by unfold bumpDataWalk effectivePriv; rw [hSt1Priv, hSt1Mprv]; rfl
        rw [hBdS] at hStepUnfold
        cases hTrS : translateStage3 st1.dataView (readReg3 st1 rs1 + BitVec.signExtend 64 imm12) 1 .write with
        | pageFault | accessFault | misaligned =>
          rw [hTrS] at hStepUnfold; dsimp only at hStepUnfold; rw [← hst1] at hStepUnfold
          exact absurd hStepUnfold (hNoTrap _ _)
        | ok pa =>
          rw [hTrS] at hStepUnfold; dsimp only at hStepUnfold
          cases hSb : storeBytePhys3 st1 pa ((readReg3 st1 rs2).extractLsb' 0 8) with
          | none =>
            rw [hSb] at hStepUnfold; dsimp only at hStepUnfold; rw [← hst1] at hStepUnfold
            exact absurd hStepUnfold (hNoTrap _ _)
          | some st2 =>
            have hBase : m'.irq.base = { st2 with pc := m.irq.base.pc + 4#64 } := by
              rw [hStepUnfold, hSb]; rfl
            unfold storeBytePhys3 at hSb
            split at hSb
            · cases hSb; rw [hBase, ← hst1]; exact ⟨hPriv, hHalt, hMs, hMtvec, hCfg, hSatp, hAZ, ⟨idx + 1, by omega, by rw [hPc, hSucc]⟩⟩
            · split at hSb
              · cases hSb; rw [hBase, ← hst1]; exact ⟨hPriv, hHalt, hMs, hMtvec, hCfg, hSatp, hAZ, ⟨idx + 1, by omega, by rw [hPc, hSucc]⟩⟩
              · split at hSb
                · cases hSb; rw [hBase, ← hst1]; exact ⟨hPriv, hHalt, hMs, hMtvec, hCfg, hSatp, hAZ, ⟨idx + 1, by omega, by rw [hPc, hSucc]⟩⟩
                · cases hSb
      | sd _ _ _ =>
        unfold s3ExecBody doStore3 at hStepUnfold; dsimp only at hStepUnfold
        have hBdS : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } =
            { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
          unfold bumpDataWalk effectivePriv; rw [hPriv, hMprv]; rfl
        rw [hBdS] at hStepUnfold
        cases hTrS : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView _ 8 .write with
        | pageFault | accessFault | misaligned => rw [hTrS] at hStepUnfold; exact absurd hStepUnfold (hNoTrap _ _)
        | ok pa =>
          rw [hTrS] at hStepUnfold; dsimp only at hStepUnfold
          cases hDr : inDramRange pa 8
          · rw [hDr] at hStepUnfold; simp only [Bool.false_eq_true, ↓reduceIte] at hStepUnfold
            exact absurd hStepUnfold (hNoTrap _ _)
          · rw [hDr] at hStepUnfold; simp only [↓reduceIte] at hStepUnfold
            rw [hStepUnfold]; exact ⟨hPriv, hHalt, hMs, hMtvec, hCfg, hSatp, hAZ, ⟨idx + 1, by omega, by rw [hPc, hSucc]⟩⟩
      | bne rs1 rs2 off =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hPol
        cases hT : rrTargetIdx idx (BitVec.signExtend 64 off) with
        | none => rw [hT] at hPol; cases hPol.2
        | some j =>
          rw [hT] at hPol
          obtain ⟨_, hjPc, hjAl⟩ := rrTargetIdx_eq hT
          unfold s3ExecBody at hStepUnfold; dsimp only at hStepUnfold
          cases hCmp : (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rs1 != readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rs2)
          · rw [hCmp] at hStepUnfold; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hStepUnfold
            rw [hStepUnfold]
            exact ⟨hPriv, hHalt, hMs, hMtvec, hCfg, hSatp, hAZ, ⟨idx + 1, by omega, by rw [hPc, hSucc]⟩⟩
          · rw [hCmp] at hStepUnfold; simp only [Bool.true_and, ↓reduceIte] at hStepUnfold
            rw [hPc, hjAl] at hStepUnfold
            simp only [Bool.false_eq_true, ↓reduceIte] at hStepUnfold
            rw [hStepUnfold]
            exact ⟨hPriv, hHalt, hMs, hMtvec, hCfg, hSatp, hAZ, ⟨j, by simpa using hPol.2, hjPc⟩⟩
      | _ => cases hPol
    | _ => rw [hD] at hPol; cases hPol

private theorem privM_lt_false (x : BitVec 2) : decide (PRIV_M < x) = false := by
  revert x; decide

/-- Lightweight symbolic state for the 40 straight-line register/CSR setup instructions `62..101 → 253`
    (zero memory accesses, zero dependence on `msip`/`soft`/`offset`/prior registers). -/
private structure Boot62Sym where
  pcIdx    : Nat
  flushed  : Bool
  hasT0    : Bool
  hasT1    : Bool
  hasT6    : Bool
  t0v      : BitVec 64
  t1v      : BitVec 64
  t6v      : BitVec 64
  mstatus  : BitVec 64
  mtvec    : BitVec 64
  mscratch : BitVec 64
  satp     : BitVec 64
  pmpcfg0  : BitVec 64
  pmpaddr0 : BitVec 64
  pmpaddr1 : BitVec 64
  pmpaddr2 : BitVec 64
  pmpaddr3 : BitVec 64
  pmpaddr4 : BitVec 64
  pmpaddr5 : BitVec 64
  pmpaddr6 : BitVec 64
  pmpaddr7 : BitVec 64
  deriving DecidableEq

private def boot62Init : Boot62Sym :=
  { pcIdx := 62, flushed := false, hasT0 := false, hasT1 := false, hasT6 := false,
    t0v := 0#64, t1v := 0#64, t6v := 0#64,
    mstatus := 0x0000000A00001800#64, mtvec := 0#64, mscratch := 0#64, satp := 0#64,
    pmpcfg0 := 0#64, pmpaddr0 := 0#64, pmpaddr1 := 0#64, pmpaddr2 := 0#64, pmpaddr3 := 0#64,
    pmpaddr4 := 0#64, pmpaddr5 := 0#64, pmpaddr6 := 0#64, pmpaddr7 := 0#64 }

private def Boot62Sym.Matches (s : Boot62Sym) (m : ClintState) : Prop :=
  m.irq.base.privMode = PRIV_M ∧ m.irq.base.halted = false ∧
  RRRomLoaded m.irq.base.mem ∧
  m.irq.base.pc = rrPcOf s.pcIdx ∧
  (s.hasT0 = true → m.irq.base.regs 5#5 = s.t0v) ∧
  (s.hasT1 = true → m.irq.base.regs 6#5 = s.t1v) ∧
  (s.hasT6 = true → m.irq.base.regs 31#5 = s.t6v) ∧
  m.irq.base.mstatus = s.mstatus ∧
  m.irq.base.mtvec = s.mtvec ∧
  m.irq.base.satp = s.satp ∧
  m.irq.base.pmpcfg0 = s.pmpcfg0 ∧
  m.irq.base.pmpaddr0 = s.pmpaddr0 ∧ m.irq.base.pmpaddr1 = s.pmpaddr1 ∧
  m.irq.base.pmpaddr2 = s.pmpaddr2 ∧ m.irq.base.pmpaddr3 = s.pmpaddr3 ∧
  m.irq.base.pmpaddr4 = s.pmpaddr4 ∧ m.irq.base.pmpaddr5 = s.pmpaddr5 ∧
  m.irq.base.pmpaddr6 = s.pmpaddr6 ∧ m.irq.base.pmpaddr7 = s.pmpaddr7

private def boot62StateOk (s : Boot62Sym) : Bool :=
  62 <= s.pcIdx && s.pcIdx < 102 &&
  !s.mstatus.getLsbD 17 && !s.mstatus.getLsbD 3 &&
  (s.pmpcfg0 == 0#64 ||
    (s.pmpcfg0 == STAGE3_PMPCFG0 &&
     s.pmpaddr0 == STAGE3_PMPADDR0 && s.pmpaddr1 == STAGE3_PMPADDR1 &&
     s.pmpaddr2 == STAGE3_PMPADDR2 && s.pmpaddr3 == STAGE3_PMPADDR3 &&
     s.pmpaddr4 == STAGE3_PMPADDR4 && s.pmpaddr5 == STAGE3_PMPADDR5 &&
     s.pmpaddr6 == STAGE3_PMPADDR6 && s.pmpaddr7 == STAGE3_PMPADDR7))

private def boot62GetReg (s : Boot62Sym) (r : BitVec 5) : Option (BitVec 64) :=
  if r == 0#5 then some 0#64
  else if r == 5#5 then if s.hasT0 then some s.t0v else none
  else if r == 6#5 then if s.hasT1 then some s.t1v else none
  else if r == 31#5 then if s.hasT6 then some s.t6v else none
  else none

private def boot62SetReg (s : Boot62Sym) (rd : BitVec 5) (v : BitVec 64) : Option Boot62Sym :=
  if rd == 0#5 then some s
  else if rd == 5#5 then some { s with hasT0 := true, t0v := v }
  else if rd == 6#5 then some { s with hasT1 := true, t1v := v }
  else if rd == 31#5 then some { s with hasT6 := true, t6v := v }
  else none

private def boot62WriteCsr (s : Boot62Sym) (csr : BitVec 12) (v : BitVec 64) : Option Boot62Sym :=
  let mask54 : BitVec 64 := 0x003FFFFFFFFFFFFF#64
  if csr == CSR_MSTATUS then some { s with mstatus := legalMstatus s.mstatus v }
  else if csr == CSR_MTVEC then some { s with mtvec := legalTvec s.mtvec v }
  else if csr == CSR_MSCRATCH then some { s with mscratch := v }
  else if csr == CSR_SATP then some { s with satp := legalSatp s.satp v }
  else if csr == CSR_PMPCFG0 then some { s with pmpcfg0 := writePmpCfg0Locked s.pmpcfg0 v }
  else if csr == CSR_PMPADDR0 then
    some { s with pmpaddr0 := if pmpAddrLocked8 s.pmpcfg0 ⟨0, by decide⟩ then s.pmpaddr0 else v &&& mask54 }
  else if csr == CSR_PMPADDR1 then
    some { s with pmpaddr1 := if pmpAddrLocked8 s.pmpcfg0 ⟨1, by decide⟩ then s.pmpaddr1 else v &&& mask54 }
  else if csr == CSR_PMPADDR2 then
    some { s with pmpaddr2 := if pmpAddrLocked8 s.pmpcfg0 ⟨2, by decide⟩ then s.pmpaddr2 else v &&& mask54 }
  else if csr == CSR_PMPADDR3 then
    some { s with pmpaddr3 := if pmpAddrLocked8 s.pmpcfg0 ⟨3, by decide⟩ then s.pmpaddr3 else v &&& mask54 }
  else if csr == CSR_PMPADDR4 then
    some { s with pmpaddr4 := if pmpAddrLocked8 s.pmpcfg0 ⟨4, by decide⟩ then s.pmpaddr4 else v &&& mask54 }
  else if csr == CSR_PMPADDR5 then
    some { s with pmpaddr5 := if pmpAddrLocked8 s.pmpcfg0 ⟨5, by decide⟩ then s.pmpaddr5 else v &&& mask54 }
  else if csr == CSR_PMPADDR6 then
    some { s with pmpaddr6 := if pmpAddrLocked8 s.pmpcfg0 ⟨6, by decide⟩ then s.pmpaddr6 else v &&& mask54 }
  else if csr == CSR_PMPADDR7 then
    some { s with pmpaddr7 := if pmpAddrLocked8 s.pmpcfg0 ⟨7, by decide⟩ then s.pmpaddr7 else v &&& mask54 }
  else none

private def boot62Step (s : Boot62Sym) : Option Boot62Sym :=
  if !boot62StateOk s then none
  else
    let pc := rrPcOf s.pcIdx
    match decodeStage3 (rrRomWord s.pcIdx) with
    | .sfenceVma rs1 rs2 =>
      if rs1 == 0#5 && rs2 == 0#5 && s.pcIdx == 98 then
        some { s with pcIdx := s.pcIdx + 1, flushed := true }
      else none
    | .base (.lui rd imm20) =>
      (boot62SetReg s rd (BitVec.signExtend 64 (imm20 ++ 0#12))).map ({ · with pcIdx := s.pcIdx + 1 })
    | .base (.auipc rd imm20) =>
      (boot62SetReg s rd (pc + BitVec.signExtend 64 (imm20 ++ 0#12))).map ({ · with pcIdx := s.pcIdx + 1 })
    | .base (.addi rd rs1 imm12) =>
      (boot62GetReg s rs1).bind fun v1 =>
        (boot62SetReg s rd (v1 + BitVec.signExtend 64 imm12)).map ({ · with pcIdx := s.pcIdx + 1 })
    | .base (.ori rd rs1 imm12) =>
      (boot62GetReg s rs1).bind fun v1 =>
        (boot62SetReg s rd (v1 ||| BitVec.signExtend 64 imm12)).map ({ · with pcIdx := s.pcIdx + 1 })
    | .base (.slli rd rs1 shamt) =>
      (boot62GetReg s rs1).bind fun v1 =>
        (boot62SetReg s rd (v1 <<< shamt.toNat)).map ({ · with pcIdx := s.pcIdx + 1 })
    | .base (.or rd rs1 rs2) =>
      (boot62GetReg s rs1).bind fun v1 => (boot62GetReg s rs2).bind fun v2 =>
        (boot62SetReg s rd (v1 ||| v2)).map ({ · with pcIdx := s.pcIdx + 1 })
    | .base (.csrrw rd rs1 csr) =>
      if rd == 0#5 then
        (boot62GetReg s rs1).bind fun v1 =>
          (boot62WriteCsr s csr v1).map ({ · with pcIdx := s.pcIdx + 1 })
      else none
    | .base (.csrrc rd rs1 csr) =>
      if rd == 0#5 && rs1 != 0#5 && csr == CSR_MSTATUS then
        (boot62GetReg s rs1).bind fun v1 =>
          some { s with mstatus := legalMstatus s.mstatus (s.mstatus &&& ~~~v1), pcIdx := s.pcIdx + 1 }
      else none
    | .base (.jal rd off) =>
      if rd == 0#5 then
        (rrTargetIdx s.pcIdx (BitVec.signExtend 64 off)).map fun j => { s with pcIdx := j }
      else none
    | _ => none

private def boot62Run : Nat → Boot62Sym → Option Boot62Sym
  | 0, s => some s
  | n + 1, s => (boot62Step s).bind (boot62Run n)

private def boot62Target : Boot62Sym :=
  { pcIdx := 253, flushed := true, hasT0 := true, hasT1 := true, hasT6 := true,
    t0v := SATP_DOMA, t1v := 0x00080000#64, t6v := RR_CTX_A_BASE,
    mstatus := 0x0000000A00000000#64, mtvec := RR_TRAP_HANDLER_PC, mscratch := 0#64,
    satp := SATP_DOMA, pmpcfg0 := STAGE3_PMPCFG0,
    pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1, pmpaddr2 := STAGE3_PMPADDR2,
    pmpaddr3 := STAGE3_PMPADDR3, pmpaddr4 := STAGE3_PMPADDR4, pmpaddr5 := STAGE3_PMPADDR5,
    pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7 }

private theorem boot62Run_40 : boot62Run 40 boot62Init = some boot62Target := by
  decide +kernel

private theorem boot62Step_sound (cfg : TlbConfig) (i : Sample) {s s' : Boot62Sym}
    {m : ClintState} {mt : ClintTlbState}
    (hm : s.Matches m) (hs : boot62Step s = some s')
    (hEq : ClintArchEqModWalks mt.clint m)
    (hFl : s.flushed = true → mt.tlb = []) :
    s'.Matches (stepClint i m) ∧
    ClintArchEqModWalks (stepClintTlb cfg i mt).clint (stepClint i m) ∧
    (s'.flushed = true → (stepClintTlb cfg i mt).tlb = []) := by
  rcases hm with ⟨hPriv, hHalt, hRom, hPc, hT0, hT1, hT6, hMs, hMv, hSatp, hCfg, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
  have hOk : boot62StateOk s = true := by
    unfold boot62Step at hs
    cases h : boot62StateOk s
    · rw [h] at hs; simp at hs
    · rfl
  have hOkUnf := hOk
  unfold boot62StateOk at hOkUnf
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hOkUnf
  rcases hOkUnf with ⟨⟨⟨⟨hGe62, hLt102⟩, hMprv⟩, hMie⟩, hPmp⟩
  have hPmpM : m.irq.base.pmpcfg0 = 0#64 ∨ stage3PmpActive m.irq.base := by
    rcases hPmp with h0 | ⟨⟨⟨⟨⟨⟨⟨⟨hc, ha0⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩, ha7⟩
    · exact .inl (hCfg.trans h0)
    · exact .inr ⟨hCfg.trans hc, hA0.trans ha0, hA1.trans ha1, hA2.trans ha2, hA3.trans ha3,
        hA4.trans ha4, hA5.trans ha5, hA6.trans ha6, hA7.trans ha7⟩
  have hTlbStep := rr_mmode_step_tlb cfg i mt m s.pcIdx (by omega) hEq hPriv
    (by rw [hMs]; exact hMprv) (by rw [hMs]; exact hMie) hHalt hRom hPc hPmpM
  have hTaken := rr_taken_none_of_mie0 m hPriv (by rw [hMs]; exact hMie) (m.lines i)
  have hStarts : m.starts i = true := by unfold ClintState.starts; rw [hHalt, hTaken]; rfl
  have hBw : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } =
      { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by unfold bumpWalk; rw [hPriv]; rfl
  have hGate : pmpGate { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrPcOf s.pcIdx) (rrPcOf s.pcIdx) 4 .exec = .ok (rrPcOf s.pcIdx) := by
    rcases hPmpM with h0 | hAct
    · exact pmpGate_rrPcOf_of_zero _ hPriv h0 s.pcIdx
    · exact pmpGate_rrPcOf_of_active _ hPriv hAct s.pcIdx (by omega)
  have hTrM : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } m.irq.base.pc 4 .exec = .ok (rrPcOf s.pcIdx) := by
    unfold translateStage3
    have hC : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 }.privMode == PRIV_M ||
        satpMode { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.satp == SATP_MODE_BARE) = true := by
      simp [hPriv]
    simp only [hC, ↓reduceIte]; conv => lhs; arg 2; rw [hPc]
    conv => lhs; arg 3; rw [hPc]
    exact hGate
  have hDram := inDramRange_rrPcOf s.pcIdx (by omega)
  have hWord := hRom s.pcIdx (by omega)
  have hSucc := rrPcOf_succ s.pcIdx
  have hFw : PhysProofISA.Stage3Irq.fetchWord m.irq.base = some (rrRomWord s.pcIdx) := by
    unfold PhysProofISA.Stage3Irq.fetchWord; rw [hBw, hTrM]; dsimp only; rw [hDram]; simp [hWord]
  have hNoClintIrq : clintAccess m.irq.base = none ∧ irqAccess m.irq.base = none := by
    have hK : ∀ k : Fin 40,
        (match decodeStage3 (rrRomWord (62 + k.val)) with
         | .base (.lb _ _ _) | .base (.lbu _ _ _) | .base (.lh _ _ _) | .base (.lhu _ _ _)
         | .base (.lw _ _ _) | .base (.lwu _ _ _) | .base (.ld _ _ _)
         | .base (.sb _ _ _) | .base (.sh _ _ _) | .base (.sw _ _ _) | .base (.sd _ _ _) => false
         | .base (.csrrw _ _ c) | .base (.csrrs _ _ c) | .base (.csrrc _ _ c)
         | .base (.csrrwi _ _ c) | .base (.csrrsi _ _ c) | .base (.csrrci _ _ c) =>
           !(c == CSR_MIE || c == CSR_MIP)
         | _ => true) = true := by decide +kernel
    have hC := hK ⟨s.pcIdx - 62, by omega⟩
    rw [show 62 + (s.pcIdx - 62) = s.pcIdx by omega] at hC
    refine ⟨?_, ?_⟩
    · unfold clintAccess; rw [hFw]; dsimp only
      cases hD : decodeStage3 (rrRomWord s.pcIdx) with
      | base b => rw [hD] at hC; cases b <;> (dsimp only at hC; first | exact absurd hC (by decide) | rfl)
      | _ => rfl
    · unfold irqAccess; rw [hFw]; dsimp only
      cases hD : decodeStage3 (rrRomWord s.pcIdx) with
      | base b =>
        rw [hD] at hC
        cases b with
        | csrrw _ _ c | csrrs _ _ c | csrrc _ _ c | csrrwi _ _ c | csrrsi _ _ c | csrrci _ _ c =>
          simp only [csrAccessOf, hPriv, beq_self_eq_true, Bool.true_and, Bool.not_eq_true'] at hC ⊢
          rw [hC]; rfl
        | _ => rfl
      | _ => rfl
  have hStepEq : stepClint i m =
      let st' := s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (decodeStage3 (rrRomWord s.pcIdx))
      { m with irq := { m.irq with base := st' } } := by
    unfold stepClint; rw [hStarts, hNoClintIrq.1]; simp only [↓reduceIte]
    have hIrq : stepIrq (m.lines i) m.irq = { m.irq with base := stepStage3 m.irq.base } := by
      unfold stepIrq; rw [hHalt, hTaken]; dsimp only; rw [hNoClintIrq.2]; rfl
    have hExec := stepStage3_eq_execBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 }
      (rrPcOf s.pcIdx) (rrRomWord s.pcIdx) hHalt hBw hTrM hDram hWord
    rw [hIrq, hExec]
  have hGetSound : ∀ r v, boot62GetReg s r = some v → readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } r = v := by
    intro r v hg
    unfold boot62GetReg at hg; unfold readReg3
    split at hg
    · rename_i hr0; cases hg; simp only [beq_iff_eq] at hr0; subst hr0; rfl
    · split at hg
      · rename_i hr5; simp only [beq_iff_eq] at hr5; subst hr5
        split at hg
        · cases hg; exact hT0 ‹_›
        · cases hg
      · split at hg
        · rename_i hr6; simp only [beq_iff_eq] at hr6; subst hr6
          split at hg
          · cases hg; exact hT1 ‹_›
          · cases hg
        · split at hg
          · rename_i hr31; simp only [beq_iff_eq] at hr31; subst hr31
            split at hg
            · cases hg; exact hT6 ‹_›
            · cases hg
          · cases hg
  have hSetMatch : ∀ rd v s1, boot62SetReg s rd v = some s1 →
      ({ s1 with pcIdx := s.pcIdx + 1 } : Boot62Sym).Matches
        { m with irq := { m.irq with base := { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v with pc := m.irq.base.pc + 4#64 } } } ∧
      s1.flushed = s.flushed := by
    intro rd v s1 hset
    have hWf := writeReg3_fields { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v
    unfold boot62SetReg at hset
    split at hset
    · rename_i hr0; cases hset; simp only [beq_iff_eq] at hr0; subst hr0
      exact ⟨⟨hWf.1.trans hPriv, hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hHalt, hRom, by rw [hPc, hSucc],
        fun h => hT0 h, fun h => hT1 h, fun h => hT6 h,
        hWf.2.1.trans hMs, hWf.2.2.1.trans hMv, hWf.2.2.2.1.trans hSatp, hWf.2.2.2.2.1.trans hCfg,
        hWf.2.2.2.2.2.1.trans hA0, hWf.2.2.2.2.2.2.1.trans hA1, hWf.2.2.2.2.2.2.2.1.trans hA2,
        hWf.2.2.2.2.2.2.2.2.1.trans hA3, hWf.2.2.2.2.2.2.2.2.2.1.trans hA4, hWf.2.2.2.2.2.2.2.2.2.2.1.trans hA5,
        hWf.2.2.2.2.2.2.2.2.2.2.2.1.trans hA6, hWf.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hA7⟩, rfl⟩
    · split at hset
      · rename_i hr5; cases hset; simp only [beq_iff_eq] at hr5; subst hr5
        exact ⟨⟨hWf.1.trans hPriv, hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hHalt, hRom, by rw [hPc, hSucc],
          fun _ => by unfold writeReg3; simp,
          fun h => by rw [writeReg3_other_rr _ 5#5 6#5 v (by decide)]; exact hT1 h,
          fun h => by rw [writeReg3_other_rr _ 5#5 31#5 v (by decide)]; exact hT6 h,
          hWf.2.1.trans hMs, hWf.2.2.1.trans hMv, hWf.2.2.2.1.trans hSatp, hWf.2.2.2.2.1.trans hCfg,
          hWf.2.2.2.2.2.1.trans hA0, hWf.2.2.2.2.2.2.1.trans hA1, hWf.2.2.2.2.2.2.2.1.trans hA2,
          hWf.2.2.2.2.2.2.2.2.1.trans hA3, hWf.2.2.2.2.2.2.2.2.2.1.trans hA4, hWf.2.2.2.2.2.2.2.2.2.2.1.trans hA5,
          hWf.2.2.2.2.2.2.2.2.2.2.2.1.trans hA6, hWf.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hA7⟩, rfl⟩
      · split at hset
        · rename_i hr6; cases hset; simp only [beq_iff_eq] at hr6; subst hr6
          exact ⟨⟨hWf.1.trans hPriv, hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hHalt, hRom, by rw [hPc, hSucc],
            fun h => by rw [writeReg3_other_rr _ 6#5 5#5 v (by decide)]; exact hT0 h,
            fun _ => by unfold writeReg3; simp,
            fun h => by rw [writeReg3_other_rr _ 6#5 31#5 v (by decide)]; exact hT6 h,
            hWf.2.1.trans hMs, hWf.2.2.1.trans hMv, hWf.2.2.2.1.trans hSatp, hWf.2.2.2.2.1.trans hCfg,
            hWf.2.2.2.2.2.1.trans hA0, hWf.2.2.2.2.2.2.1.trans hA1, hWf.2.2.2.2.2.2.2.1.trans hA2,
            hWf.2.2.2.2.2.2.2.2.1.trans hA3, hWf.2.2.2.2.2.2.2.2.2.1.trans hA4, hWf.2.2.2.2.2.2.2.2.2.2.1.trans hA5,
            hWf.2.2.2.2.2.2.2.2.2.2.2.1.trans hA6, hWf.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hA7⟩, rfl⟩
        · split at hset
          · rename_i hr31; cases hset; simp only [beq_iff_eq] at hr31; subst hr31
            exact ⟨⟨hWf.1.trans hPriv, hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hHalt, hRom, by rw [hPc, hSucc],
              fun h => by rw [writeReg3_other_rr _ 31#5 5#5 v (by decide)]; exact hT0 h,
              fun h => by rw [writeReg3_other_rr _ 31#5 6#5 v (by decide)]; exact hT1 h,
              fun _ => by unfold writeReg3; simp,
              hWf.2.1.trans hMs, hWf.2.2.1.trans hMv, hWf.2.2.2.1.trans hSatp, hWf.2.2.2.2.1.trans hCfg,
              hWf.2.2.2.2.2.1.trans hA0, hWf.2.2.2.2.2.2.1.trans hA1, hWf.2.2.2.2.2.2.2.1.trans hA2,
              hWf.2.2.2.2.2.2.2.2.1.trans hA3, hWf.2.2.2.2.2.2.2.2.2.1.trans hA4, hWf.2.2.2.2.2.2.2.2.2.2.1.trans hA5,
              hWf.2.2.2.2.2.2.2.2.2.2.2.1.trans hA6, hWf.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hA7⟩, rfl⟩
          · cases hset
  have hWriteCsrMatch : ∀ csr v s1, boot62WriteCsr s csr v = some s1 →
      ({ s1 with pcIdx := s.pcIdx + 1 } : Boot62Sym).Matches
        { m with irq := { m.irq with base := { writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } csr v with pc := m.irq.base.pc + 4#64 } } } ∧
      (m.irq.base.privMode < csrPriv m.irq.base.mstatus csr || csrReadOnly csr || !csrExists csr) = false ∧
      s1.flushed = s.flushed := by
    intro csr v s1 hwc
    unfold boot62WriteCsr at hwc; dsimp only at hwc
    by_cases h0 : csr = CSR_MSTATUS
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hwc; cases hwc
      refine ⟨?_, by rw [hPriv, privM_lt_false]; decide, rfl⟩
      unfold writeCsr3; simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨hPriv, hHalt, hRom, by rw [hPc, hSucc], hT0, hT1, hT6, by rw [hMs], hMv, hSatp, hCfg, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
    · rw [show (csr == CSR_MSTATUS) = false from beq_false_of_ne h0] at hwc; simp only [Bool.false_eq_true, ↓reduceIte] at hwc
      by_cases h1 : csr = CSR_MTVEC
      · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at hwc; cases hwc
        refine ⟨?_, by rw [hPriv, privM_lt_false]; decide, rfl⟩
        unfold writeCsr3; simp only [show (CSR_MTVEC == CSR_MSTATUS) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hPriv, hHalt, hRom, by rw [hPc, hSucc], hT0, hT1, hT6, hMs, by rw [hMv], hSatp, hCfg, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
      · rw [show (csr == CSR_MTVEC) = false from beq_false_of_ne h1] at hwc; simp only [Bool.false_eq_true, ↓reduceIte] at hwc
        by_cases h2 : csr = CSR_MSCRATCH
        · subst h2; simp only [beq_self_eq_true, ↓reduceIte] at hwc; cases hwc
          refine ⟨?_, by rw [hPriv, privM_lt_false]; decide, rfl⟩
          unfold writeCsr3; simp only [show (CSR_MSCRATCH == CSR_MSTATUS) = false by decide,
            show (CSR_MSCRATCH == CSR_MTVEC) = false by decide, show (CSR_MSCRATCH == CSR_MEPC) = false by decide,
            show (CSR_MSCRATCH == CSR_MCAUSE) = false by decide, show (CSR_MSCRATCH == CSR_MTVAL) = false by decide,
            show (CSR_MSCRATCH == CSR_PMPCFG0) = false by decide, show (CSR_MSCRATCH == CSR_PMPADDR0) = false by decide,
            show (CSR_MSCRATCH == CSR_PMPADDR1) = false by decide, show (CSR_MSCRATCH == CSR_PMPADDR2) = false by decide,
            show (CSR_MSCRATCH == CSR_PMPADDR3) = false by decide, show (CSR_MSCRATCH == CSR_PMPADDR4) = false by decide,
            show (CSR_MSCRATCH == CSR_PMPADDR5) = false by decide, show (CSR_MSCRATCH == CSR_PMPADDR6) = false by decide,
            show (CSR_MSCRATCH == CSR_PMPADDR7) = false by decide, show (CSR_MSCRATCH == CSR_SATP) = false by decide,
            show (CSR_MSCRATCH == CSR_SSTATUS) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hPriv, hHalt, hRom, by rw [hPc, hSucc], hT0, hT1, hT6, hMs, hMv, hSatp, hCfg, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
        · rw [show (csr == CSR_MSCRATCH) = false from beq_false_of_ne h2] at hwc; simp only [Bool.false_eq_true, ↓reduceIte] at hwc
          by_cases h3 : csr = CSR_SATP
          · subst h3; simp only [beq_self_eq_true, ↓reduceIte] at hwc; cases hwc
            refine ⟨?_, by rw [hPriv, privM_lt_false]; decide, rfl⟩
            unfold writeCsr3; simp only [show (CSR_SATP == CSR_MSTATUS) = false by decide,
              show (CSR_SATP == CSR_MTVEC) = false by decide, show (CSR_SATP == CSR_MEPC) = false by decide,
              show (CSR_SATP == CSR_MCAUSE) = false by decide, show (CSR_SATP == CSR_MTVAL) = false by decide,
              show (CSR_SATP == CSR_PMPCFG0) = false by decide, show (CSR_SATP == CSR_PMPADDR0) = false by decide,
              show (CSR_SATP == CSR_PMPADDR1) = false by decide, show (CSR_SATP == CSR_PMPADDR2) = false by decide,
              show (CSR_SATP == CSR_PMPADDR3) = false by decide, show (CSR_SATP == CSR_PMPADDR4) = false by decide,
              show (CSR_SATP == CSR_PMPADDR5) = false by decide, show (CSR_SATP == CSR_PMPADDR6) = false by decide,
              show (CSR_SATP == CSR_PMPADDR7) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hPriv, hHalt, hRom, by rw [hPc, hSucc], hT0, hT1, hT6, hMs, hMv, by rw [hSatp], hCfg, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
          · rw [show (csr == CSR_SATP) = false from beq_false_of_ne h3] at hwc; simp only [Bool.false_eq_true, ↓reduceIte] at hwc
            by_cases h4 : csr = CSR_PMPCFG0
            · subst h4; simp only [beq_self_eq_true, ↓reduceIte] at hwc; cases hwc
              refine ⟨?_, by rw [hPriv, privM_lt_false]; decide, rfl⟩
              unfold writeCsr3; simp only [show (CSR_PMPCFG0 == CSR_MSTATUS) = false by decide,
                show (CSR_PMPCFG0 == CSR_MTVEC) = false by decide, show (CSR_PMPCFG0 == CSR_MEPC) = false by decide,
                show (CSR_PMPCFG0 == CSR_MCAUSE) = false by decide, show (CSR_PMPCFG0 == CSR_MTVAL) = false by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hPriv, hHalt, hRom, by rw [hPc, hSucc], hT0, hT1, hT6, hMs, hMv, hSatp, by rw [hCfg], hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
            · rw [show (csr == CSR_PMPCFG0) = false from beq_false_of_ne h4] at hwc; simp only [Bool.false_eq_true, ↓reduceIte] at hwc
              by_cases h5 : csr = CSR_PMPADDR0
              · subst h5; simp only [beq_self_eq_true, ↓reduceIte] at hwc; cases hwc
                refine ⟨?_, by rw [hPriv, privM_lt_false]; decide, rfl⟩
                unfold writeCsr3; simp only [show (CSR_PMPADDR0 == CSR_MSTATUS) = false by decide,
                  show (CSR_PMPADDR0 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR0 == CSR_MEPC) = false by decide,
                  show (CSR_PMPADDR0 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR0 == CSR_MTVAL) = false by decide,
                  show (CSR_PMPADDR0 == CSR_PMPCFG0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                rw [hCfg]; split <;> exact ⟨hPriv, hHalt, hRom, by rw [hPc, hSucc], hT0, hT1, hT6, hMs, hMv, hSatp, rfl, by first | exact hA0 | rfl, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
              · rw [show (csr == CSR_PMPADDR0) = false from beq_false_of_ne h5] at hwc; simp only [Bool.false_eq_true, ↓reduceIte] at hwc
                by_cases h6 : csr = CSR_PMPADDR1
                · subst h6; simp only [beq_self_eq_true, ↓reduceIte] at hwc; cases hwc
                  refine ⟨?_, by rw [hPriv, privM_lt_false]; decide, rfl⟩
                  unfold writeCsr3; simp only [show (CSR_PMPADDR1 == CSR_MSTATUS) = false by decide,
                    show (CSR_PMPADDR1 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR1 == CSR_MEPC) = false by decide,
                    show (CSR_PMPADDR1 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR1 == CSR_MTVAL) = false by decide,
                    show (CSR_PMPADDR1 == CSR_PMPCFG0) = false by decide, show (CSR_PMPADDR1 == CSR_PMPADDR0) = false by decide,
                    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                  rw [hCfg]; split <;> exact ⟨hPriv, hHalt, hRom, by rw [hPc, hSucc], hT0, hT1, hT6, hMs, hMv, hSatp, rfl, hA0, by first | exact hA1 | rfl, hA2, hA3, hA4, hA5, hA6, hA7⟩
                · rw [show (csr == CSR_PMPADDR1) = false from beq_false_of_ne h6] at hwc; simp only [Bool.false_eq_true, ↓reduceIte] at hwc
                  by_cases h7 : csr = CSR_PMPADDR2
                  · subst h7; simp only [beq_self_eq_true, ↓reduceIte] at hwc; cases hwc
                    refine ⟨?_, by rw [hPriv, privM_lt_false]; decide, rfl⟩
                    unfold writeCsr3; simp only [show (CSR_PMPADDR2 == CSR_MSTATUS) = false by decide,
                      show (CSR_PMPADDR2 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR2 == CSR_MEPC) = false by decide,
                      show (CSR_PMPADDR2 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR2 == CSR_MTVAL) = false by decide,
                      show (CSR_PMPADDR2 == CSR_PMPCFG0) = false by decide, show (CSR_PMPADDR2 == CSR_PMPADDR0) = false by decide,
                      show (CSR_PMPADDR2 == CSR_PMPADDR1) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                    rw [hCfg]; split <;> exact ⟨hPriv, hHalt, hRom, by rw [hPc, hSucc], hT0, hT1, hT6, hMs, hMv, hSatp, rfl, hA0, hA1, by first | exact hA2 | rfl, hA3, hA4, hA5, hA6, hA7⟩
                  · rw [show (csr == CSR_PMPADDR2) = false from beq_false_of_ne h7] at hwc; simp only [Bool.false_eq_true, ↓reduceIte] at hwc
                    by_cases h8 : csr = CSR_PMPADDR3
                    · subst h8; simp only [beq_self_eq_true, ↓reduceIte] at hwc; cases hwc
                      refine ⟨?_, by rw [hPriv, privM_lt_false]; decide, rfl⟩
                      unfold writeCsr3; simp only [show (CSR_PMPADDR3 == CSR_MSTATUS) = false by decide,
                        show (CSR_PMPADDR3 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR3 == CSR_MEPC) = false by decide,
                        show (CSR_PMPADDR3 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR3 == CSR_MTVAL) = false by decide,
                        show (CSR_PMPADDR3 == CSR_PMPCFG0) = false by decide, show (CSR_PMPADDR3 == CSR_PMPADDR0) = false by decide,
                        show (CSR_PMPADDR3 == CSR_PMPADDR1) = false by decide, show (CSR_PMPADDR3 == CSR_PMPADDR2) = false by decide,
                        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                      rw [hCfg]; split <;> exact ⟨hPriv, hHalt, hRom, by rw [hPc, hSucc], hT0, hT1, hT6, hMs, hMv, hSatp, rfl, hA0, hA1, hA2, by first | exact hA3 | rfl, hA4, hA5, hA6, hA7⟩
                    · rw [show (csr == CSR_PMPADDR3) = false from beq_false_of_ne h8] at hwc; simp only [Bool.false_eq_true, ↓reduceIte] at hwc
                      by_cases h9 : csr = CSR_PMPADDR4
                      · subst h9; simp only [beq_self_eq_true, ↓reduceIte] at hwc; cases hwc
                        refine ⟨?_, by rw [hPriv, privM_lt_false]; decide, rfl⟩
                        unfold writeCsr3; simp only [show (CSR_PMPADDR4 == CSR_MSTATUS) = false by decide,
                          show (CSR_PMPADDR4 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR4 == CSR_MEPC) = false by decide,
                          show (CSR_PMPADDR4 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR4 == CSR_MTVAL) = false by decide,
                          show (CSR_PMPADDR4 == CSR_PMPCFG0) = false by decide, show (CSR_PMPADDR4 == CSR_PMPADDR0) = false by decide,
                          show (CSR_PMPADDR4 == CSR_PMPADDR1) = false by decide, show (CSR_PMPADDR4 == CSR_PMPADDR2) = false by decide,
                          show (CSR_PMPADDR4 == CSR_PMPADDR3) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                        rw [hCfg]; split <;> exact ⟨hPriv, hHalt, hRom, by rw [hPc, hSucc], hT0, hT1, hT6, hMs, hMv, hSatp, rfl, hA0, hA1, hA2, hA3, by first | exact hA4 | rfl, hA5, hA6, hA7⟩
                      · rw [show (csr == CSR_PMPADDR4) = false from beq_false_of_ne h9] at hwc; simp only [Bool.false_eq_true, ↓reduceIte] at hwc
                        by_cases h10 : csr = CSR_PMPADDR5
                        · subst h10; simp only [beq_self_eq_true, ↓reduceIte] at hwc; cases hwc
                          refine ⟨?_, by rw [hPriv, privM_lt_false]; decide, rfl⟩
                          unfold writeCsr3; simp only [show (CSR_PMPADDR5 == CSR_MSTATUS) = false by decide,
                            show (CSR_PMPADDR5 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR5 == CSR_MEPC) = false by decide,
                            show (CSR_PMPADDR5 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR5 == CSR_MTVAL) = false by decide,
                            show (CSR_PMPADDR5 == CSR_PMPCFG0) = false by decide, show (CSR_PMPADDR5 == CSR_PMPADDR0) = false by decide,
                            show (CSR_PMPADDR5 == CSR_PMPADDR1) = false by decide, show (CSR_PMPADDR5 == CSR_PMPADDR2) = false by decide,
                            show (CSR_PMPADDR5 == CSR_PMPADDR3) = false by decide, show (CSR_PMPADDR5 == CSR_PMPADDR4) = false by decide,
                            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                          rw [hCfg]; split <;> exact ⟨hPriv, hHalt, hRom, by rw [hPc, hSucc], hT0, hT1, hT6, hMs, hMv, hSatp, rfl, hA0, hA1, hA2, hA3, hA4, by first | exact hA5 | rfl, hA6, hA7⟩
                        · rw [show (csr == CSR_PMPADDR5) = false from beq_false_of_ne h10] at hwc; simp only [Bool.false_eq_true, ↓reduceIte] at hwc
                          by_cases h11 : csr = CSR_PMPADDR6
                          · subst h11; simp only [beq_self_eq_true, ↓reduceIte] at hwc; cases hwc
                            refine ⟨?_, by rw [hPriv, privM_lt_false]; decide, rfl⟩
                            unfold writeCsr3; simp only [show (CSR_PMPADDR6 == CSR_MSTATUS) = false by decide,
                              show (CSR_PMPADDR6 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR6 == CSR_MEPC) = false by decide,
                              show (CSR_PMPADDR6 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR6 == CSR_MTVAL) = false by decide,
                              show (CSR_PMPADDR6 == CSR_PMPCFG0) = false by decide, show (CSR_PMPADDR6 == CSR_PMPADDR0) = false by decide,
                              show (CSR_PMPADDR6 == CSR_PMPADDR1) = false by decide, show (CSR_PMPADDR6 == CSR_PMPADDR2) = false by decide,
                              show (CSR_PMPADDR6 == CSR_PMPADDR3) = false by decide, show (CSR_PMPADDR6 == CSR_PMPADDR4) = false by decide,
                              show (CSR_PMPADDR6 == CSR_PMPADDR5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                            rw [hCfg]; split <;> exact ⟨hPriv, hHalt, hRom, by rw [hPc, hSucc], hT0, hT1, hT6, hMs, hMv, hSatp, rfl, hA0, hA1, hA2, hA3, hA4, hA5, by first | exact hA6 | rfl, hA7⟩
                          · rw [show (csr == CSR_PMPADDR6) = false from beq_false_of_ne h11] at hwc; simp only [Bool.false_eq_true, ↓reduceIte] at hwc
                            by_cases h12 : csr = CSR_PMPADDR7
                            · subst h12; simp only [beq_self_eq_true, ↓reduceIte] at hwc; cases hwc
                              refine ⟨?_, by rw [hPriv, privM_lt_false]; decide, rfl⟩
                              unfold writeCsr3; simp only [show (CSR_PMPADDR7 == CSR_MSTATUS) = false by decide,
                                show (CSR_PMPADDR7 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR7 == CSR_MEPC) = false by decide,
                                show (CSR_PMPADDR7 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR7 == CSR_MTVAL) = false by decide,
                                show (CSR_PMPADDR7 == CSR_PMPCFG0) = false by decide, show (CSR_PMPADDR7 == CSR_PMPADDR0) = false by decide,
                                show (CSR_PMPADDR7 == CSR_PMPADDR1) = false by decide, show (CSR_PMPADDR7 == CSR_PMPADDR2) = false by decide,
                                show (CSR_PMPADDR7 == CSR_PMPADDR3) = false by decide, show (CSR_PMPADDR7 == CSR_PMPADDR4) = false by decide,
                                show (CSR_PMPADDR7 == CSR_PMPADDR5) = false by decide, show (CSR_PMPADDR7 == CSR_PMPADDR6) = false by decide,
                                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                              rw [hCfg]; split <;> exact ⟨hPriv, hHalt, hRom, by rw [hPc, hSucc], hT0, hT1, hT6, hMs, hMv, hSatp, rfl, hA0, hA1, hA2, hA3, hA4, hA5, hA6, by first | exact hA7 | rfl⟩
                            · rw [show (csr == CSR_PMPADDR7) = false from beq_false_of_ne h12] at hwc; simp at hwc
  have hFlKeep : s'.flushed = s.flushed → s'.flushed = true → (stepClintTlb cfg i mt).tlb = [] := by
    intro heq htrue
    by_cases h98 : s.pcIdx = 98
    · exact hTlbStep.2.1 (.inl h98)
    · rw [hTlbStep.2.2 h98 (by omega)]; exact hFl (heq ▸ htrue)
  unfold boot62Step at hs
  rw [hOk] at hs; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
  cases hD : decodeStage3 (rrRomWord s.pcIdx) with
  | sfenceVma rs1 rs2 =>
    rw [hD] at hs; dsimp only at hs
    split at hs
    · rename_i hC; cases hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hC
      have hSfOk : sfenceIllegal m.irq.base.privMode m.irq.base.mstatus = false := by
        unfold sfenceIllegal; rw [hPriv]; rfl
      refine ⟨?_, hTlbStep.1, fun _ => hTlbStep.2.1 (.inl hC.2)⟩
      rw [hStepEq, hD]; unfold s3ExecBody; simp only [hSfOk, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hPriv, hHalt, hRom, by rw [hPc, hSucc], hT0, hT1, hT6, hMs, hMv, hSatp, hCfg, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
    · cases hs
  | base b =>
    rw [hD] at hs
    cases b with
    | lui rd imm20 =>
      dsimp only at hs
      cases hSet : boot62SetReg s rd (BitVec.signExtend 64 (imm20 ++ 0#12)) with
      | none => rw [hSet] at hs; cases hs
      | some s1 =>
        rw [hSet] at hs; cases hs
        obtain ⟨hm', hfl'⟩ := hSetMatch rd _ s1 hSet
        exact ⟨by rw [hStepEq, hD]; exact hm', hTlbStep.1, hFlKeep hfl'⟩
    | auipc rd imm20 =>
      dsimp only at hs
      cases hSet : boot62SetReg s rd (rrPcOf s.pcIdx + BitVec.signExtend 64 (imm20 ++ 0#12)) with
      | none => rw [hSet] at hs; cases hs
      | some s1 =>
        rw [hSet] at hs; cases hs
        obtain ⟨hm', hfl'⟩ := hSetMatch rd _ s1 hSet
        rw [← hPc] at hm'
        exact ⟨by rw [hStepEq, hD]; exact hm', hTlbStep.1, hFlKeep hfl'⟩
    | addi rd rs1 imm12 =>
      dsimp only at hs
      cases hG : boot62GetReg s rs1 with
      | none => rw [hG] at hs; cases hs
      | some v1 =>
        rw [hG] at hs; dsimp only [Option.bind] at hs
        cases hSet : boot62SetReg s rd (v1 + BitVec.signExtend 64 imm12) with
        | none => rw [hSet] at hs; cases hs
        | some s1 =>
          rw [hSet] at hs; cases hs
          obtain ⟨hm', hfl'⟩ := hSetMatch rd _ s1 hSet
          exact ⟨by rw [hStepEq, hD]; unfold s3ExecBody; dsimp only; rw [hGetSound rs1 v1 hG]; exact hm', hTlbStep.1, hFlKeep hfl'⟩
    | ori rd rs1 imm12 =>
      dsimp only at hs
      cases hG : boot62GetReg s rs1 with
      | none => rw [hG] at hs; cases hs
      | some v1 =>
        rw [hG] at hs; dsimp only [Option.bind] at hs
        cases hSet : boot62SetReg s rd (v1 ||| BitVec.signExtend 64 imm12) with
        | none => rw [hSet] at hs; cases hs
        | some s1 =>
          rw [hSet] at hs; cases hs
          obtain ⟨hm', hfl'⟩ := hSetMatch rd _ s1 hSet
          exact ⟨by rw [hStepEq, hD]; unfold s3ExecBody; dsimp only; rw [hGetSound rs1 v1 hG]; exact hm', hTlbStep.1, hFlKeep hfl'⟩
    | slli rd rs1 shamt =>
      dsimp only at hs
      cases hG : boot62GetReg s rs1 with
      | none => rw [hG] at hs; cases hs
      | some v1 =>
        rw [hG] at hs; dsimp only [Option.bind] at hs
        cases hSet : boot62SetReg s rd (v1 <<< shamt.toNat) with
        | none => rw [hSet] at hs; cases hs
        | some s1 =>
          rw [hSet] at hs; cases hs
          obtain ⟨hm', hfl'⟩ := hSetMatch rd _ s1 hSet
          exact ⟨by rw [hStepEq, hD]; unfold s3ExecBody; dsimp only; rw [hGetSound rs1 v1 hG]; exact hm', hTlbStep.1, hFlKeep hfl'⟩
    | or rd rs1 rs2 =>
      dsimp only at hs
      cases hG1 : boot62GetReg s rs1 with
      | none => rw [hG1] at hs; cases hs
      | some v1 =>
        rw [hG1] at hs; dsimp only [Option.bind] at hs
        cases hG2 : boot62GetReg s rs2 with
        | none => rw [hG2] at hs; cases hs
        | some v2 =>
          rw [hG2] at hs; dsimp only [Option.bind] at hs
          cases hSet : boot62SetReg s rd (v1 ||| v2) with
          | none => rw [hSet] at hs; cases hs
          | some s1 =>
            rw [hSet] at hs; cases hs
            obtain ⟨hm', hfl'⟩ := hSetMatch rd _ s1 hSet
            exact ⟨by rw [hStepEq, hD]; unfold s3ExecBody; dsimp only; rw [hGetSound rs1 v1 hG1, hGetSound rs2 v2 hG2]; exact hm', hTlbStep.1, hFlKeep hfl'⟩
    | csrrw rd rs1 csr =>
      dsimp only at hs
      split at hs
      · rename_i hrd; simp only [beq_iff_eq] at hrd; subst hrd
        cases hG : boot62GetReg s rs1 with
        | none => rw [hG] at hs; cases hs
        | some v1 =>
          rw [hG] at hs; dsimp only [Option.bind] at hs
          cases hW : boot62WriteCsr s csr v1 with
          | none => rw [hW] at hs; cases hs
          | some s1 =>
            rw [hW] at hs; cases hs
            obtain ⟨hm', hLeg, hfl'⟩ := hWriteCsrMatch csr v1 s1 hW
            refine ⟨?_, hTlbStep.1, hFlKeep hfl'⟩
            rw [hStepEq, hD]; unfold s3ExecBody; dsimp only
            rw [hLeg]; simp only [Bool.false_eq_true, ↓reduceIte, hGetSound rs1 v1 hG]
            have hWr0 : writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 0#5
                (readCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } csr) =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := rfl
            rw [hWr0]; exact hm'
      · cases hs
    | csrrc rd rs1 csr =>
      dsimp only at hs
      split at hs
      · rename_i hC
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hC
        rcases hC with ⟨⟨hrd, hrs1⟩, hcsr⟩; subst hrd; subst hcsr
        cases hG : boot62GetReg s rs1 with
        | none => rw [hG] at hs; cases hs
        | some v1 =>
          rw [hG] at hs; cases hs
          refine ⟨?_, hTlbStep.1, hFlKeep rfl⟩
          have hLeg : (m.irq.base.privMode < csrPriv m.irq.base.mstatus CSR_MSTATUS ||
              (rs1 != 0#5 && csrReadOnly CSR_MSTATUS) || !csrExists CSR_MSTATUS) = false := by
            rw [hPriv, privM_lt_false]
            simp only [show csrReadOnly CSR_MSTATUS = false by decide, show csrExists CSR_MSTATUS = true by decide,
              Bool.and_false, Bool.or_false, Bool.not_true]
          rw [hStepEq, hD]; unfold s3ExecBody; dsimp only
          rw [hLeg]; simp only [Bool.false_eq_true, ↓reduceIte, hGetSound rs1 v1 hG]
          have hNe : (rs1 != 0#5) = true := by simp [hrs1]
          rw [hNe]; simp only [↓reduceIte]
          have hRdMs : readCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_MSTATUS = m.irq.base.mstatus := by
            unfold readCsr3; simp
          have hWr0 : writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 0#5 m.irq.base.mstatus =
              { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := rfl
          rw [hRdMs, hWr0]; unfold writeCsr3; simp only [beq_self_eq_true, ↓reduceIte]
          exact ⟨hPriv, hHalt, hRom, by rw [hPc, hSucc], hT0, hT1, hT6, by rw [hMs], hMv, hSatp, hCfg, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
      · cases hs
    | jal rd off =>
      dsimp only at hs
      split at hs
      · rename_i hrd; simp only [beq_iff_eq] at hrd; subst hrd
        cases hT : rrTargetIdx s.pcIdx (BitVec.signExtend 64 off) with
        | none => rw [hT] at hs; cases hs
        | some j =>
          rw [hT] at hs; cases hs
          obtain ⟨_, hjPc, hjAl⟩ := rrTargetIdx_eq hT
          refine ⟨?_, hTlbStep.1, hFlKeep rfl⟩
          rw [hStepEq, hD]; unfold s3ExecBody; dsimp only
          have hWr0 : ∀ st v, writeReg3 st 0#5 v = st := fun _ _ => rfl
          have hAl' : jumpMisaligned (m.irq.base.pc + BitVec.signExtend 64 off) = false := by rw [hPc]; exact hjAl
          have hTgt' : m.irq.base.pc + BitVec.signExtend 64 off = rrPcOf j := by rw [hPc]; exact hjPc
          rw [hAl', hTgt', hWr0]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hPriv, hHalt, hRom, rfl, hT0, hT1, hT6, hMs, hMv, hSatp, hCfg, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
      · cases hs
    | _ => cases hs
  | _ => rw [hD] at hs; cases hs

private theorem boot62Run_sound (cfg : TlbConfig) (n : Nat) (smps : Nat → Sample)
    {s s' : Boot62Sym} {m : ClintState} {mt : ClintTlbState}
    (hm : s.Matches m) (hr : boot62Run n s = some s')
    (hEq : ClintArchEqModWalks mt.clint m)
    (hFl : s.flushed = true → mt.tlb = []) :
    s'.Matches (runClint n smps m) ∧
    (∀ k, k ≤ n → ClintArchEqModWalks (runClintTlb cfg k smps mt).clint (runClint k smps m)) ∧
    (s'.flushed = true → (runClintTlb cfg n smps mt).tlb = []) := by
  induction n generalizing smps s m mt with
  | zero =>
    cases hr
    refine ⟨hm, fun k hk => by cases Nat.eq_zero_of_le_zero hk; exact hEq, hFl⟩
  | succ n ih =>
    unfold boot62Run at hr
    cases hs : boot62Step s with
    | none => rw [hs] at hr; cases hr
    | some s1 =>
      rw [hs] at hr
      obtain ⟨hm1, hEq1, hFl1⟩ := boot62Step_sound cfg (smps 0) hm hs hEq hFl
      obtain ⟨hmN, hEqN, hFlN⟩ := ih (fun k => smps (k + 1)) hm1 hr hEq1 hFl1
      refine ⟨hmN, ?_, hFlN⟩
      intro k hk
      cases k with
      | zero => exact hEq
      | succ k => exact hEqN k (Nat.le_of_succ_le_succ hk)

/-! ### Stage B: Handler Base-Register Invariant (`102..321`), Zero-Trap & Zero-ROM-Load Step -/

private theorem pmpGate_mmode_dram8_ok (st : Stage3State) (hPriv : st.privMode = PRIV_M)
    (hPmp : stage3PmpActive st) (k : Fin 96) (acc : MemAccess) :
    let a : BitVec 64 := 0x80001000#64 + BitVec.ofNat 64 (8 * k.val)
    pmpGate st a a 8 acc = .ok a ∧ inDramRange a 8 = true ∧ clintAt a 8 = none := by
  have hk := k.isLt
  have haNat : (0x80001000#64 + BitVec.ofNat 64 (8 * k.val)).toNat = 0x80001000 + 8 * k.val := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hb : ∀ j, j < 8 → 0x80000000 ≤ (0x80001000#64 + BitVec.ofNat 64 (8 * k.val) + BitVec.ofNat 64 j).toNat ∧
      (0x80001000#64 + BitVec.ofNat 64 (8 * k.val) + BitVec.ofNat 64 j).toNat < 0x80002000 := by
    intro j hj; rw [BitVec.toNat_add, haNat, BitVec.toNat_ofNat]; omega
  have h0 : 0x80000000 ≤ (0x80001000#64 + BitVec.ofNat 64 (8 * k.val)).toNat ∧
      (0x80001000#64 + BitVec.ofNat 64 (8 * k.val)).toNat < 0x80002000 := by omega
  have hNapot : PmpNapotOnly st.pmpcfg0 := by
    rw [hPmp.1]
    intro ⟨j, hj⟩
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => dsimp only; exact .inr (by decide)
    | 7, _ => dsimp only; exact .inl (by decide)
    | _ + 8, hj => exact absurd hj (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold pmpGate
    rw [crossesPageSv39_mmode st hPriv, hPriv]
    simp only [Bool.false_eq_true, ↓reduceIte, pmpAllow8Range,
      pmpSplitsDword8_of_napotOnly st hNapot, Bool.not_false,
      rr_pmp_active_rom_or_vault st hPmp h0,
      rr_pmp_active_rom_or_vault st hPmp (hb 1 (by decide)),
      rr_pmp_active_rom_or_vault st hPmp (hb 2 (by decide)),
      rr_pmp_active_rom_or_vault st hPmp (hb 3 (by decide)),
      rr_pmp_active_rom_or_vault st hPmp (hb 4 (by decide)),
      rr_pmp_active_rom_or_vault st hPmp (hb 5 (by decide)),
      rr_pmp_active_rom_or_vault st hPmp (hb 6 (by decide)),
      rr_pmp_active_rom_or_vault st hPmp (hb 7 (by decide)), Bool.and_self]
  · have hInD : ∀ x : BitVec 64, 0x80000000 ≤ x.toNat → x.toNat < 0x80002000 → inDram x = true := by
      intro x hx1 hx2
      have hEnd : DRAM_BASE + DRAM_SIZE = 0x80010000#64 := by decide
      unfold inDram; rw [hEnd]
      simp only [DRAM_BASE, RESET_PC, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
      omega
    simp only [inDramRange, hInD _ h0.1 h0.2,
      hInD _ (hb 1 (by decide)).1 (hb 1 (by decide)).2,
      hInD _ (hb 2 (by decide)).1 (hb 2 (by decide)).2,
      hInD _ (hb 3 (by decide)).1 (hb 3 (by decide)).2,
      hInD _ (hb 4 (by decide)).1 (hb 4 (by decide)).2,
      hInD _ (hb 5 (by decide)).1 (hb 5 (by decide)).2,
      hInD _ (hb 6 (by decide)).1 (hb 6 (by decide)).2,
      hInD _ (hb 7 (by decide)).1 (hb 7 (by decide)).2, Bool.and_self]
  · unfold clintAt MTIMECMP_ADDR MTIME_ADDR
    have hNe1 : 0x80001000#64 + BitVec.ofNat 64 (8 * k.val) ≠ 0x02004000#64 := fun e => by
      have := congrArg BitVec.toNat e; rw [haNat] at this; simp at this; omega
    have hNe2 : 0x80001000#64 + BitVec.ofNat 64 (8 * k.val) ≠ 0x0200BFF8#64 := fun e => by
      have := congrArg BitVec.toNat e; rw [haNat] at this; simp at this; omega
    simp [hNe1, hNe2]

private theorem pmpGate_mmode_uart_ok (st : Stage3State) (hPriv : st.privMode = PRIV_M)
    (hPmp : stage3PmpActive st) :
    pmpGate st UART0_BASE UART0_BASE 1 .write = .ok UART0_BASE ∧ clintAt UART0_BASE 1 = none := by
  refine ⟨?_, by decide⟩
  unfold pmpGate
  rw [crossesPageSv39_mmode st hPriv, hPriv]
  simp only [Bool.false_eq_true, ↓reduceIte, pmpAllow8Range,
    rr_pmp_active_outside_dram st hPmp (by decide : UART0_BASE.toNat < 0x80000000)]

private theorem pmpGate_mmode_clint_ok (st : Stage3State) (hPriv : st.privMode = PRIV_M)
    (hPmp : stage3PmpActive st) :
    pmpGate st MTIME_ADDR MTIME_ADDR 8 .read = .ok MTIME_ADDR ∧
    pmpGate st MTIMECMP_ADDR MTIMECMP_ADDR 8 .write = .ok MTIMECMP_ADDR ∧
    clintAt MTIME_ADDR 8 = some (.mtime, .whole) ∧
    clintAt MTIMECMP_ADDR 8 = some (.mtimecmp, .whole) := by
  have hNapot : PmpNapotOnly st.pmpcfg0 := by
    rw [hPmp.1]
    intro ⟨j, hj⟩
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => dsimp only; exact .inr (by decide)
    | 7, _ => dsimp only; exact .inl (by decide)
    | _ + 8, hj => exact absurd hj (by omega)
  refine ⟨?_, ?_, by decide, by decide⟩
  · unfold pmpGate
    rw [crossesPageSv39_mmode st hPriv, hPriv]
    simp only [Bool.false_eq_true, ↓reduceIte, pmpAllow8Range,
      pmpSplitsDword8_of_napotOnly st hNapot, Bool.not_false,
      rr_pmp_active_outside_dram st hPmp (by decide : MTIME_ADDR.toNat < 0x80000000),
      rr_pmp_active_outside_dram st hPmp (by decide : (MTIME_ADDR + 1#64).toNat < 0x80000000),
      rr_pmp_active_outside_dram st hPmp (by decide : (MTIME_ADDR + 2#64).toNat < 0x80000000),
      rr_pmp_active_outside_dram st hPmp (by decide : (MTIME_ADDR + 3#64).toNat < 0x80000000),
      rr_pmp_active_outside_dram st hPmp (by decide : (MTIME_ADDR + 4#64).toNat < 0x80000000),
      rr_pmp_active_outside_dram st hPmp (by decide : (MTIME_ADDR + 5#64).toNat < 0x80000000),
      rr_pmp_active_outside_dram st hPmp (by decide : (MTIME_ADDR + 6#64).toNat < 0x80000000),
      rr_pmp_active_outside_dram st hPmp (by decide : (MTIME_ADDR + 7#64).toNat < 0x80000000),
      Bool.and_self]
  · unfold pmpGate
    rw [crossesPageSv39_mmode st hPriv, hPriv]
    simp only [Bool.false_eq_true, ↓reduceIte, pmpAllow8Range,
      pmpSplitsDword8_of_napotOnly st hNapot, Bool.not_false,
      rr_pmp_active_outside_dram st hPmp (by decide : MTIMECMP_ADDR.toNat < 0x80000000),
      rr_pmp_active_outside_dram st hPmp (by decide : (MTIMECMP_ADDR + 1#64).toNat < 0x80000000),
      rr_pmp_active_outside_dram st hPmp (by decide : (MTIMECMP_ADDR + 2#64).toNat < 0x80000000),
      rr_pmp_active_outside_dram st hPmp (by decide : (MTIMECMP_ADDR + 3#64).toNat < 0x80000000),
      rr_pmp_active_outside_dram st hPmp (by decide : (MTIMECMP_ADDR + 4#64).toNat < 0x80000000),
      rr_pmp_active_outside_dram st hPmp (by decide : (MTIMECMP_ADDR + 5#64).toNat < 0x80000000),
      rr_pmp_active_outside_dram st hPmp (by decide : (MTIMECMP_ADDR + 6#64).toNat < 0x80000000),
      rr_pmp_active_outside_dram st hPmp (by decide : (MTIMECMP_ADDR + 7#64).toNat < 0x80000000),
      Bool.and_self]

private theorem writeU64_preserves_romLoaded {mem : BitVec 64 → BitVec 8}
    (hRom : RRRomLoaded mem) (k : Fin 96) (v : BitVec 64) :
    RRRomLoaded (writeU64 mem (0x80001000#64 + BitVec.ofNat 64 (8 * k.val)) v) := by
  intro i hi
  have hByte : ∀ b, b < 4 →
      writeU64 mem (0x80001000#64 + BitVec.ofNat 64 (8 * k.val)) v (rrPcOf i + BitVec.ofNat 64 b) =
        mem (rrPcOf i + BitVec.ofNat 64 b) := by
    intro b hb
    have hGe : (rrPcOf i + BitVec.ofNat 64 b).toNat < (0x80001000#64 + BitVec.ofNat 64 (8 * k.val)).toNat := by
      unfold rrPcOf
      have hk := k.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hNoWrap : (0x80001000#64 + BitVec.ofNat 64 (8 * k.val)).toNat + 8 < 2 ^ 64 := by
      have hk := k.isLt; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hNe : ∀ j, j < 8 → rrPcOf i + BitVec.ofNat 64 b ≠ 0x80001000#64 + BitVec.ofNat 64 (8 * k.val) + BitVec.ofNat 64 j := by
      intro j hj heq
      have hN := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add (0x80001000#64 + BitVec.ofNat 64 (8 * k.val)), BitVec.toNat_ofNat] at hN
      omega
    have h0 := hNe 0 (by decide); rw [BitVec.add_zero] at h0
    simp only [writeU64, writeByte, beq_false_of_ne h0, beq_false_of_ne (hNe 1 (by decide)),
      beq_false_of_ne (hNe 2 (by decide)), beq_false_of_ne (hNe 3 (by decide)),
      beq_false_of_ne (hNe 4 (by decide)), beq_false_of_ne (hNe 5 (by decide)),
      beq_false_of_ne (hNe 6 (by decide)), beq_false_of_ne (hNe 7 (by decide)),
      Bool.false_eq_true, ↓reduceIte]
  exact (readU32_congr_rr hByte).trans (hRom i hi)

private theorem writeU64_ctx_preserves_curDom (mem : BitVec 64 → BitVec 8)
    (base : BitVec 64) (hBase : base = RR_CTX_A_BASE ∨ base = RR_CTX_B_BASE)
    (off : BitVec 12) (hOff : off.toNat < 256 ∧ off.toNat % 8 = 0) (v : BitVec 64) :
    readU64 (writeU64 mem (base + BitVec.signExtend 64 off) v) RR_CUR_DOM_ADDR =
      readU64 mem RR_CUR_DOM_ADDR := by
  have hSign : (BitVec.signExtend 64 off).toNat = off.toNat := by
    have hLt : off.toNat < 2 ^ 11 := by omega
    have hMsb : off.msb = false := by
      rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not, Nat.not_le]; exact hLt
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hMsb, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hBaseNat : base.toNat = 0x80001100 ∨ base.toNat = 0x80001200 := by
    rcases hBase with rfl | rfl <;> simp [RR_CTX_A_BASE, RR_CTX_B_BASE]
  have hAddrGe : 0x80001100 ≤ (base + BitVec.signExtend 64 off).toNat ∧
      (base + BitVec.signExtend 64 off).toNat + 8 < 2 ^ 64 := by
    simp only [BitVec.toNat_add, hSign]; rcases hBaseNat with h | h <;> rw [h] <;> omega
  apply readU64_congr_rr
  intro b hb
  have hCurLt : (RR_CUR_DOM_ADDR + BitVec.ofNat 64 b).toNat < (base + BitVec.signExtend 64 off).toNat := by
    unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hNe : ∀ j, j < 8 → RR_CUR_DOM_ADDR + BitVec.ofNat 64 b ≠ base + BitVec.signExtend 64 off + BitVec.ofNat 64 j := by
    intro j hj heq
    have hN := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add (base + BitVec.signExtend 64 off), BitVec.toNat_ofNat] at hN
    omega
  have h0 := hNe 0 (by decide); rw [BitVec.add_zero] at h0
  simp only [writeU64, writeByte, beq_false_of_ne h0, beq_false_of_ne (hNe 1 (by decide)),
    beq_false_of_ne (hNe 2 (by decide)), beq_false_of_ne (hNe 3 (by decide)),
    beq_false_of_ne (hNe 4 (by decide)), beq_false_of_ne (hNe 5 (by decide)),
    beq_false_of_ne (hNe 6 (by decide)), beq_false_of_ne (hNe 7 (by decide)),
    Bool.false_eq_true, ↓reduceIte]

/-- Base-register invariant across the entire M-mode trap handler `102..321` (guaranteeing zero
    traps, zero ROM-byte loads, and exact `sfence.vma` coverage across every `RROutcome` and the
    boot tail `253..294`). -/
private def RRMemRegsOk (idx : Nat) (m : ClintState) : Prop :=
  let regs := m.irq.base.regs
  (idx = 107 → regs 31#5 = 0x800011A8#64) ∧
  (idx = 108 → regs 31#5 = RR_CTX_A_BASE) ∧
  (idx = 110 → regs 31#5 = 0x800011B4#64) ∧
  (((111 ≤ idx ∧ idx ≤ 293) ∨ (306 ≤ idx ∧ idx ≤ 321)) →
    regs 31#5 = RR_CTX_A_BASE ∨ regs 31#5 = RR_CTX_B_BASE) ∧
  (((146 ≤ idx ∧ idx ≤ 252) ∨ (306 ≤ idx ∧ idx ≤ 321)) → regs 8#5 = 0x80001000#64) ∧
  (((147 ≤ idx ∧ idx ≤ 252) ∨ (306 ≤ idx ∧ idx ≤ 321)) → regs 9#5 = 0#64 ∨ regs 9#5 = 1#64) ∧
  (idx ≤ 146 →
    readU64 m.irq.base.mem RR_CUR_DOM_ADDR = 0#64 ∨ readU64 m.irq.base.mem RR_CUR_DOM_ADDR = 1#64) ∧
  ((306 ≤ idx ∧ idx ≤ 321) → regs 1#5 = rrPcOf 171 ∨ regs 1#5 = rrPcOf 185) ∧
  (idx = 209 → regs 5#5 = 1#64) ∧
  ((254 ≤ idx ∧ idx ≤ 258) → regs 5#5 = MTIMECMP_ADDR) ∧
  (((195 ≤ idx ∧ idx ≤ 201) ∨ (297 ≤ idx ∧ idx ≤ 302)) → regs 6#5 = UART0_BASE) ∧
  ((idx = 211 ∨ idx = 223 ∨ idx = 230) → regs 6#5 = 0#64 ∨ regs 6#5 = 8#64) ∧
  ((idx = 212 ∨ idx = 224 ∨ idx = 225 ∨ idx = 231) →
    regs 6#5 = 0x80001000#64 ∨ regs 6#5 = 0x80001008#64) ∧
  ((idx = 255 ∨ idx = 256) → regs 6#5 = 0x0200C000#64) ∧
  ((225 ≤ idx ∧ idx ≤ 228) → regs 7#5 = 1#64) ∧
  ((idx = 210 ∨ idx = 229) → regs 18#5 = 0#64 ∨ regs 18#5 = 1#64)

private def rrHandlerEdgeOk (idx j : Nat) (rd : BitVec 5) : Bool :=
  102 <= j && j < 322 &&
  (j == 252 → idx == 251) &&
  (j <= 146 → idx <= 145) &&
  (j == 107 → idx == 106) &&
  (j == 108 → idx == 107) &&
  (j == 110 → idx == 109) &&
  (((111 <= j && j <= 293) || (306 <= j && j <= 321)) →
    (idx == 108 && rd != 31#5) || idx == 110 || idx == 243 || idx == 250 ||
    (((111 <= idx && idx <= 293) || (306 <= idx && idx <= 321)) && rd != 31#5)) &&
  (((146 <= j && j <= 252) || (306 <= j && j <= 321)) →
    idx == 145 || (((146 <= idx && idx <= 252) || (306 <= idx && idx <= 321)) && rd != 8#5)) &&
  (((147 <= j && j <= 252) || (306 <= j && j <= 321)) →
    idx == 146 || (((147 <= idx && idx <= 252) || (306 <= idx && idx <= 321)) && rd != 9#5)) &&
  ((306 <= j && j <= 321) →
    idx == 170 || idx == 184 || ((306 <= idx && idx <= 321) && rd != 1#5)) &&
  (j == 209 → idx == 208) &&
  ((254 <= j && j <= 258) → idx == 253 || ((254 <= idx && idx <= 258) && rd != 5#5)) &&
  (((195 <= j && j <= 201) || (297 <= j && j <= 302)) →
    idx == 194 || idx == 296 || (((195 <= idx && idx <= 201) || (297 <= idx && idx <= 302)) && rd != 6#5)) &&
  ((j == 211 || j == 223 || j == 230) → idx == 210 || idx == 222 || idx == 229) &&
  ((j == 212 || j == 224 || j == 225 || j == 231) →
    idx == 211 || idx == 223 || idx == 230 || ((idx == 224) && rd != 6#5)) &&
  ((j == 255 || j == 256) → idx == 254 || (idx == 255 && rd != 6#5)) &&
  ((225 <= j && j <= 228) → idx == 224 || ((225 <= idx && idx <= 228) && rd != 7#5)) &&
  ((j == 210 || j == 229) → idx == 209 || idx == 228)

private def rrDram8OffOk (imm : BitVec 12) : Bool :=
  imm.toNat < 256 && imm.toNat % 8 == 0

private def rrS0OffOk (imm : BitVec 12) : Bool :=
  imm == 0x020#12 || imm == 0x028#12 || imm == 0x040#12 || imm == 0x048#12 ||
  imm == 0x080#12 || imm == 0x098#12

private def rrHandlerInstrOk (idx : Nat) : Bool :=
  match decodeStage3 (rrRomWord idx) with
  | .sfenceVma rs1 rs2 => idx == 252 && rs1 == 0#5 && rs2 == 0#5 && rrHandlerEdgeOk idx (idx + 1) 0#5
  | .mul rd _ _ | .mulhu rd _ _ =>
    rrHandlerEdgeOk idx (idx + 1) rd &&
    !(idx == 106 || idx == 107 || idx == 109 || idx == 110 || idx == 145 || idx == 146 ||
      idx == 170 || idx == 184 || idx == 194 || idx == 208 || idx == 209 || idx == 210 ||
      idx == 211 || idx == 222 || idx == 223 || idx == 224 || idx == 228 || idx == 229 ||
      idx == 230 || idx == 243 || idx == 250 || idx == 253 || idx == 254 || idx == 296)
  | .base b =>
    match b with
    | .lui rd _ | .auipc rd _
    | .addi rd _ _ | .ori rd _ _ | .andi rd _ _ | .slli rd _ _ | .srli rd _ _
    | .add rd _ _ | .sub rd _ _ | .xor rd _ _ | .or rd _ _ | .and rd _ _ =>
      rrHandlerEdgeOk idx (idx + 1) rd
    | .ld rd rs1 imm =>
      rrHandlerEdgeOk idx (idx + 1) rd &&
      ((idx == 256 && rs1 == 6#5 && imm == (-8#12) && rd == 6#5) ||
       (rs1 == 31#5 && 111 <= idx && idx <= 293 && rrDram8OffOk imm) ||
       (rs1 == 8#5 && 146 <= idx && idx <= 252 && rrS0OffOk imm) ||
       (rs1 == 6#5 && (idx == 212 || idx == 231) && imm == 0x088#12))
    | .sd rs1 _ imm =>
      rrHandlerEdgeOk idx (idx + 1) 0#5 &&
      ((idx == 258 && rs1 == 5#5 && imm == 0#12) ||
       (rs1 == 31#5 && 111 <= idx && idx <= 293 && rrDram8OffOk imm) ||
       (rs1 == 8#5 && 147 <= idx && idx <= 252 && rrS0OffOk imm) ||
       (rs1 == 6#5 && idx == 225 && imm == 0x088#12))
    | .sb rs1 _ imm =>
      rrHandlerEdgeOk idx (idx + 1) 0#5 &&
      rs1 == 6#5 && ((195 <= idx && idx <= 201) || (297 <= idx && idx <= 302)) && imm == 0#12
    | .beq _ _ off | .bne _ _ off | .blt _ _ off | .bltu _ _ off =>
      rrHandlerEdgeOk idx (idx + 1) 0#5 &&
      match rrTargetIdx idx (BitVec.signExtend 64 off) with
      | some j => rrHandlerEdgeOk idx j 0#5
      | none => false
    | .jal rd off =>
      match rrTargetIdx idx (BitVec.signExtend 64 off) with
      | some j => rrHandlerEdgeOk idx j rd && (rd == 0#5 || (rd == 1#5 && (idx == 170 || idx == 184) && j == 306))
      | none => false
    | .jalr rd rs1 off =>
      idx == 321 && rd == 0#5 && rs1 == 1#5 && off == 0#12 &&
      rrHandlerEdgeOk idx 171 0#5 && rrHandlerEdgeOk idx 185 0#5
    | .csrrw rd _ csr =>
      rrHandlerEdgeOk idx (idx + 1) rd &&
      (csr == CSR_MSCRATCH || csr == CSR_MCAUSE || csr == CSR_MTVAL || csr == CSR_MEPC ||
       (csr == CSR_SATP && idx == 251 && rd == 0#5) ||
       (csr == CSR_MIE && (idx == 260 || idx == 303) && rd == 0#5))
    | .csrrs rd rs1 csr =>
      rrHandlerEdgeOk idx (idx + 1) rd && rs1 == 0#5 &&
      (csr == CSR_SATP || csr == CSR_MEPC || csr == CSR_MCAUSE)
    | .mret => idx == 294
    | .wfi => idx == 304
    | _ => false
  | _ => false

private theorem rrHandlerInstr_ok : ∀ k : Fin 220, rrHandlerInstrOk (102 + k.val) = true := by
  decide +kernel

/-- Exact concrete encodings of the 24 register-setting instructions inside `102..321`. -/
private theorem rrHandler_special_words :
    decodeStage3 (rrRomWord 106) = .base (.auipc 31#5 1#20) ∧
    decodeStage3 (rrRomWord 107) = .base (.addi 31#5 31#5 (-168#12)) ∧
    decodeStage3 (rrRomWord 109) = .base (.auipc 31#5 1#20) ∧
    decodeStage3 (rrRomWord 110) = .base (.addi 31#5 31#5 0x04C#12) ∧
    decodeStage3 (rrRomWord 145) = .base (.andi 8#5 31#5 (-1024#12)) ∧
    decodeStage3 (rrRomWord 146) = .base (.ld 9#5 8#5 0x080#12) ∧
    decodeStage3 (rrRomWord 170) = .base (.jal 1#5 544#21) ∧
    decodeStage3 (rrRomWord 184) = .base (.jal 1#5 488#21) ∧
    decodeStage3 (rrRomWord 194) = .base (.lui 6#5 0x10000#20) ∧
    decodeStage3 (rrRomWord 208) = .base (.addi 5#5 0#5 1#12) ∧
    decodeStage3 (rrRomWord 209) = .base (.sub 18#5 5#5 9#5) ∧
    decodeStage3 (rrRomWord 210) = .base (.slli 6#5 18#5 3#6) ∧
    decodeStage3 (rrRomWord 211) = .base (.add 6#5 8#5 6#5) ∧
    decodeStage3 (rrRomWord 222) = .base (.slli 6#5 9#5 3#6) ∧
    decodeStage3 (rrRomWord 223) = .base (.add 6#5 8#5 6#5) ∧
    decodeStage3 (rrRomWord 224) = .base (.addi 7#5 0#5 1#12) ∧
    decodeStage3 (rrRomWord 228) = .base (.sub 18#5 7#5 9#5) ∧
    decodeStage3 (rrRomWord 229) = .base (.slli 6#5 18#5 3#6) ∧
    decodeStage3 (rrRomWord 230) = .base (.add 6#5 8#5 6#5) ∧
    decodeStage3 (rrRomWord 243) = .base (.addi 31#5 8#5 0x100#12) ∧
    decodeStage3 (rrRomWord 250) = .base (.addi 31#5 8#5 0x200#12) ∧
    decodeStage3 (rrRomWord 253) = .base (.lui 5#5 0x02004#20) ∧
    decodeStage3 (rrRomWord 254) = .base (.lui 6#5 0x0200C#20) ∧
    decodeStage3 (rrRomWord 296) = .base (.lui 6#5 0x10000#20) := by
  decide +kernel

private theorem rrMemRegsOk_step {idx j : Nat} {rd : BitVec 5} {v : BitVec 64}
    {m m' : ClintState} (hOk : RRMemRegsOk idx m) (hEdge : rrHandlerEdgeOk idx j rd = true)
    (hRegs : ∀ r, m'.irq.base.regs r = (writeReg3 m.irq.base rd v).regs r)
    (hCur : j ≤ 146 → readU64 m'.irq.base.mem RR_CUR_DOM_ADDR = readU64 m.irq.base.mem RR_CUR_DOM_ADDR)
    (h106 : idx = 106 → rd = 31#5 ∧ v = 0x800011A8#64)
    (h107 : idx = 107 → rd = 31#5 ∧ v = RR_CTX_A_BASE)
    (h109 : idx = 109 → rd = 31#5 ∧ v = 0x800011B4#64)
    (h110 : idx = 110 → rd = 31#5 ∧ v = RR_CTX_B_BASE)
    (h145 : idx = 145 → rd = 8#5 ∧ v = 0x80001000#64)
    (h146 : idx = 146 → rd = 9#5 ∧ (v = 0#64 ∨ v = 1#64))
    (h170 : idx = 170 → rd = 1#5 ∧ v = rrPcOf 171)
    (h184 : idx = 184 → rd = 1#5 ∧ v = rrPcOf 185)
    (h194 : idx = 194 → rd = 6#5 ∧ v = UART0_BASE)
    (h208 : idx = 208 → rd = 5#5 ∧ v = 1#64)
    (h209 : idx = 209 → rd = 18#5 ∧ (v = 0#64 ∨ v = 1#64))
    (h210 : idx = 210 → rd = 6#5 ∧ (v = 0#64 ∨ v = 8#64))
    (h211 : idx = 211 → rd = 6#5 ∧ (v = 0x80001000#64 ∨ v = 0x80001008#64))
    (h222 : idx = 222 → rd = 6#5 ∧ (v = 0#64 ∨ v = 8#64))
    (h223 : idx = 223 → rd = 6#5 ∧ (v = 0x80001000#64 ∨ v = 0x80001008#64))
    (h224 : idx = 224 → rd = 7#5 ∧ v = 1#64)
    (h228 : idx = 228 → rd = 18#5 ∧ (v = 0#64 ∨ v = 1#64))
    (h229 : idx = 229 → rd = 6#5 ∧ (v = 0#64 ∨ v = 8#64))
    (h230 : idx = 230 → rd = 6#5 ∧ (v = 0x80001000#64 ∨ v = 0x80001008#64))
    (h243 : idx = 243 → rd = 31#5 ∧ v = RR_CTX_A_BASE)
    (h250 : idx = 250 → rd = 31#5 ∧ v = RR_CTX_B_BASE)
    (h253 : idx = 253 → rd = 5#5 ∧ v = MTIMECMP_ADDR)
    (h254 : idx = 254 → rd = 6#5 ∧ v = 0x0200C000#64)
    (h296 : idx = 296 → rd = 6#5 ∧ v = UART0_BASE) :
    RRMemRegsOk j m' := by
  rcases hOk with ⟨c107, c108, c110, cT6, cS0, cS1, cCur, cRa, c209, cT0, cUart, cT1s, cT1a, cT1c, cT2, cS2⟩
  unfold rrHandlerEdgeOk at hEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hEdge
  rcases hEdge with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, eCur⟩, e107⟩, e108⟩, e110⟩, eT6⟩, eS0⟩, eS1⟩, eRa⟩, e209⟩, eT0⟩, eUart⟩, eT1s⟩, eT1a⟩, eT1c⟩, eT2⟩, eS2⟩
  have hWrSame : ∀ r, rd = r → r ≠ 0#5 → m'.irq.base.regs r = v := by
    intro r hr h0; rw [hRegs r, hr]; unfold writeReg3
    have h0' : (r == 0#5) = false := by simp [h0]
    simp [h0']
  have hWrDiff : ∀ r, rd ≠ r → m'.irq.base.regs r = m.irq.base.regs r := by
    intro r hne; rw [hRegs r]; exact writeReg3_other_rr _ rd r v hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hj; obtain ⟨hrd, hv⟩ := h106 (e107 hj); rw [hWrSame 31#5 hrd (by decide), hv]
  · intro hj; obtain ⟨hrd, hv⟩ := h107 (e108 hj); rw [hWrSame 31#5 hrd (by decide), hv]
  · intro hj; obtain ⟨hrd, hv⟩ := h109 (e110 hj); rw [hWrSame 31#5 hrd (by decide), hv]
  · intro hj
    have hT := eT6 hj
    rcases hT with (((⟨h, hNe⟩ | h) | h) | h) | ⟨hIn, hNe⟩
    · subst h; rw [hWrDiff 31#5 hNe]; exact .inl (c108 rfl)
    · obtain ⟨hrd, hv⟩ := h110 h; rw [hWrSame 31#5 hrd (by decide), hv]; exact .inr rfl
    · obtain ⟨hrd, hv⟩ := h243 h; rw [hWrSame 31#5 hrd (by decide), hv]; exact .inl rfl
    · obtain ⟨hrd, hv⟩ := h250 h; rw [hWrSame 31#5 hrd (by decide), hv]; exact .inr rfl
    · rw [hWrDiff 31#5 hNe]; exact cT6 hIn
  · intro hj
    rcases eS0 hj with h | ⟨hIn, hNe⟩
    · obtain ⟨hrd, hv⟩ := h145 h; rw [hWrSame 8#5 hrd (by decide), hv]
    · rw [hWrDiff 8#5 hNe]; exact cS0 hIn
  · intro hj
    rcases eS1 hj with h | ⟨hIn, hNe⟩
    · obtain ⟨hrd, hv⟩ := h146 h; rw [hWrSame 9#5 hrd (by decide)]; exact hv
    · rw [hWrDiff 9#5 hNe]; exact cS1 hIn
  · intro hj; rw [hCur hj]; exact cCur (by have := eCur hj; omega)
  · intro hj
    rcases eRa hj with (h | h) | ⟨hIn, hNe⟩
    · obtain ⟨hrd, hv⟩ := h170 h; rw [hWrSame 1#5 hrd (by decide), hv]; exact .inl rfl
    · obtain ⟨hrd, hv⟩ := h184 h; rw [hWrSame 1#5 hrd (by decide), hv]; exact .inr rfl
    · rw [hWrDiff 1#5 hNe]; exact cRa hIn
  · intro hj; obtain ⟨hrd, hv⟩ := h208 (e209 hj); rw [hWrSame 5#5 hrd (by decide), hv]
  · intro hj
    rcases eT0 hj with h | ⟨hIn, hNe⟩
    · obtain ⟨hrd, hv⟩ := h253 h; rw [hWrSame 5#5 hrd (by decide), hv]
    · rw [hWrDiff 5#5 hNe]; exact cT0 hIn
  · intro hj
    rcases eUart hj with (h | h) | ⟨hIn, hNe⟩
    · obtain ⟨hrd, hv⟩ := h194 h; rw [hWrSame 6#5 hrd (by decide), hv]
    · obtain ⟨hrd, hv⟩ := h296 h; rw [hWrSame 6#5 hrd (by decide), hv]
    · rw [hWrDiff 6#5 hNe]; exact cUart hIn
  · intro hj
    rcases eT1s (by rcases hj with h | h | h <;> simp [h]) with (h | h) | h
    · obtain ⟨hrd, hv⟩ := h210 h; rw [hWrSame 6#5 hrd (by decide)]; exact hv
    · obtain ⟨hrd, hv⟩ := h222 h; rw [hWrSame 6#5 hrd (by decide)]; exact hv
    · obtain ⟨hrd, hv⟩ := h229 h; rw [hWrSame 6#5 hrd (by decide)]; exact hv
  · intro hj
    rcases eT1a (by rcases hj with h | h | h | h <;> simp [h]) with ((h | h) | h) | ⟨hIn, hNe⟩
    · obtain ⟨hrd, hv⟩ := h211 h; rw [hWrSame 6#5 hrd (by decide)]; exact hv
    · obtain ⟨hrd, hv⟩ := h223 h; rw [hWrSame 6#5 hrd (by decide)]; exact hv
    · obtain ⟨hrd, hv⟩ := h230 h; rw [hWrSame 6#5 hrd (by decide)]; exact hv
    · rw [hWrDiff 6#5 hNe]; exact cT1a (.inr (.inl hIn))
  · intro hj
    rcases eT1c (by rcases hj with h | h <;> simp [h]) with h | ⟨hIn, hNe⟩
    · obtain ⟨hrd, hv⟩ := h254 h; rw [hWrSame 6#5 hrd (by decide), hv]
    · rw [hWrDiff 6#5 hNe]; exact cT1c (.inl hIn)
  · intro hj
    rcases eT2 hj with h | ⟨hIn, hNe⟩
    · obtain ⟨hrd, hv⟩ := h224 h; rw [hWrSame 7#5 hrd (by decide), hv]
    · rw [hWrDiff 7#5 hNe]; exact cT2 hIn
  · intro hj
    rcases eS2 (by rcases hj with h | h <;> simp [h]) with h | h
    · obtain ⟨hrd, hv⟩ := h209 h; rw [hWrSame 18#5 hrd (by decide)]; exact hv
    · obtain ⟨hrd, hv⟩ := h228 h; rw [hWrSame 18#5 hrd (by decide)]; exact hv

/-- Full invariant for any step inside `102..321` (covers both boot tail `253..294` and every
    `RROutcome` path). -/
private structure RRHandlerInv (cfg : TlbConfig) (satp0 : BitVec 64) (tlb0 : List HwTlbEntry)
    (idx : Nat) (m : ClintState) (mt : ClintTlbState) : Prop where
  idxLo   : 102 ≤ idx
  idxHi   : idx < 322
  priv    : m.irq.base.privMode = PRIV_M
  halted  : m.irq.base.halted = false
  mstatus : m.irq.base.mstatus = 0x0000000A00000000#64
  pmp     : stage3PmpActive m.irq.base
  rom     : RRRomLoaded m.irq.base.mem
  pc      : m.irq.base.pc = rrPcOf idx
  regs    : RRMemRegsOk idx m
  archEq  : ClintArchEqModWalks mt.clint m
  tlbOk   : (mt.tlb = [] ∨ (m.irq.base.satp = satp0 ∧ mt.tlb = tlb0)) ∨ idx = 252

private theorem rr_dram8_of_addr {idx : Nat} {m : ClintState} (hRegs : RRMemRegsOk idx m)
    {rs1 : BitVec 5} {imm : BitVec 12}
    (hAddr : (rs1 = 31#5 ∧ 111 ≤ idx ∧ idx ≤ 293 ∧ rrDram8OffOk imm = true) ∨
             (rs1 = 8#5 ∧ 146 ≤ idx ∧ idx ≤ 252 ∧ rrS0OffOk imm = true) ∨
             (rs1 = 6#5 ∧ (idx = 212 ∨ idx = 225 ∨ idx = 231) ∧ imm = 0x088#12)) :
    ∃ k : Fin 96, readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rs1 + BitVec.signExtend 64 imm =
      0x80001000#64 + BitVec.ofNat 64 (8 * k.val) := by
  rcases hAddr with ⟨rfl, h1, h2, hOff⟩ | ⟨rfl, h1, h2, hOff⟩ | ⟨rfl, hIdx, rfl⟩
  · have hT6 : m.irq.base.regs 31#5 = RR_CTX_A_BASE ∨ m.irq.base.regs 31#5 = RR_CTX_B_BASE :=
      hRegs.2.2.2.1 (.inl ⟨h1, h2⟩)
    unfold rrDram8OffOk at hOff; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hOff
    have hSign : BitVec.signExtend 64 imm = BitVec.ofNat 64 imm.toNat := by
      apply BitVec.eq_of_toNat_eq
      have hMsb : imm.msb = false := by
        rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not, Nat.not_le]; omega
      rw [BitVec.signExtend_eq_setWidth_of_msb_false hMsb, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hRd : readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 31#5 = m.irq.base.regs 31#5 := rfl
    rw [hRd, hSign]
    rcases hT6 with hA | hB
    · refine ⟨⟨32 + imm.toNat / 8, by omega⟩, ?_⟩
      rw [hA]; apply BitVec.eq_of_toNat_eq
      simp only [RR_CTX_A_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · refine ⟨⟨64 + imm.toNat / 8, by omega⟩, ?_⟩
      rw [hB]; apply BitVec.eq_of_toNat_eq
      simp only [RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · have hS0 : m.irq.base.regs 8#5 = 0x80001000#64 := hRegs.2.2.2.2.1 (.inl ⟨h1, h2⟩)
    have hRd : readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 8#5 = 0x80001000#64 := hS0
    rw [hRd]
    unfold rrS0OffOk at hOff; simp only [Bool.or_eq_true, beq_iff_eq] at hOff
    rcases hOff with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl
    · exact ⟨⟨4, by decide⟩, by decide⟩
    · exact ⟨⟨5, by decide⟩, by decide⟩
    · exact ⟨⟨8, by decide⟩, by decide⟩
    · exact ⟨⟨9, by decide⟩, by decide⟩
    · exact ⟨⟨16, by decide⟩, by decide⟩
    · exact ⟨⟨19, by decide⟩, by decide⟩
  · have hT1 : m.irq.base.regs 6#5 = 0x80001000#64 ∨ m.irq.base.regs 6#5 = 0x80001008#64 :=
      hRegs.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rcases hIdx with rfl | rfl | rfl <;> simp)
    have hRd : readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 6#5 = m.irq.base.regs 6#5 := rfl
    rw [hRd]
    rcases hT1 with h0 | h8
    · rw [h0]; exact ⟨⟨17, by decide⟩, by decide⟩
    · rw [h8]; exact ⟨⟨18, by decide⟩, by decide⟩

private theorem writeCsr3_std_fields (st' : Stage3State) (csr : BitVec 12) (v' : BitVec 64)
    (hStd : csr = CSR_MSCRATCH ∨ csr = CSR_MCAUSE ∨ csr = CSR_MTVAL ∨ csr = CSR_MEPC) :
    let st2 := writeCsr3 st' csr v'
    st2.privMode = st'.privMode ∧ st2.halted = st'.halted ∧ st2.mstatus = st'.mstatus ∧
    st2.mem = st'.mem ∧ st2.regs = st'.regs ∧ st2.satp = st'.satp ∧
    st2.pmpcfg0 = st'.pmpcfg0 ∧ st2.pmpaddr0 = st'.pmpaddr0 ∧ st2.pmpaddr1 = st'.pmpaddr1 ∧
    st2.pmpaddr2 = st'.pmpaddr2 ∧ st2.pmpaddr3 = st'.pmpaddr3 ∧ st2.pmpaddr4 = st'.pmpaddr4 ∧
    st2.pmpaddr5 = st'.pmpaddr5 ∧ st2.pmpaddr6 = st'.pmpaddr6 ∧ st2.pmpaddr7 = st'.pmpaddr7 := by
  rcases hStd with rfl | rfl | rfl | rfl
  · dsimp only; unfold writeCsr3
    simp only [show (CSR_MSCRATCH == CSR_MSTATUS) = false by decide,
      show (CSR_MSCRATCH == CSR_MTVEC) = false by decide, show (CSR_MSCRATCH == CSR_MEPC) = false by decide,
      show (CSR_MSCRATCH == CSR_MCAUSE) = false by decide, show (CSR_MSCRATCH == CSR_MTVAL) = false by decide,
      show (CSR_MSCRATCH == CSR_PMPCFG0) = false by decide, show (CSR_MSCRATCH == CSR_PMPADDR0) = false by decide,
      show (CSR_MSCRATCH == CSR_PMPADDR1) = false by decide, show (CSR_MSCRATCH == CSR_PMPADDR2) = false by decide,
      show (CSR_MSCRATCH == CSR_PMPADDR3) = false by decide, show (CSR_MSCRATCH == CSR_PMPADDR4) = false by decide,
      show (CSR_MSCRATCH == CSR_PMPADDR5) = false by decide, show (CSR_MSCRATCH == CSR_PMPADDR6) = false by decide,
      show (CSR_MSCRATCH == CSR_PMPADDR7) = false by decide, show (CSR_MSCRATCH == CSR_SATP) = false by decide,
      show (CSR_MSCRATCH == CSR_SSTATUS) = false by decide, Bool.false_eq_true, ↓reduceIte, and_self]
  · dsimp only; unfold writeCsr3
    simp only [show (CSR_MCAUSE == CSR_MSTATUS) = false by decide,
      show (CSR_MCAUSE == CSR_MTVEC) = false by decide, show (CSR_MCAUSE == CSR_MEPC) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, and_self]
  · dsimp only; unfold writeCsr3
    simp only [show (CSR_MTVAL == CSR_MSTATUS) = false by decide,
      show (CSR_MTVAL == CSR_MTVEC) = false by decide, show (CSR_MTVAL == CSR_MEPC) = false by decide,
      show (CSR_MTVAL == CSR_MCAUSE) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, and_self]
  · dsimp only; unfold writeCsr3
    simp only [show (CSR_MEPC == CSR_MSTATUS) = false by decide,
      show (CSR_MEPC == CSR_MTVEC) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, and_self]

private def rrIsSpecialIdx (idx : Nat) : Bool :=
  idx == 106 || idx == 107 || idx == 109 || idx == 110 || idx == 145 || idx == 146 ||
  idx == 170 || idx == 184 || idx == 194 || idx == 208 || idx == 209 || idx == 210 ||
  idx == 211 || idx == 222 || idx == 223 || idx == 224 || idx == 228 || idx == 229 ||
  idx == 230 || idx == 243 || idx == 250 || idx == 253 || idx == 254 || idx == 296

private theorem rrHandler_nonSpecial_instrs :
    ∀ k : Fin 220,
      (match decodeStage3 (rrRomWord (102 + k.val)) with
       | .base (.ori _ _ _) | .base (.srli _ _ _) | .base (.xor _ _ _) | .base (.or _ _ _) | .base (.and _ _ _)
       | .base (.sd _ _ _) | .base (.beq _ _ _) | .base (.bne _ _ _) | .base (.blt _ _ _) | .base (.bltu _ _ _)
       | .base (.csrrw _ _ _) | .base (.csrrs _ _ _) => !rrIsSpecialIdx (102 + k.val)
       | _ => true) = true := by
  decide +kernel

private theorem translateStage3_mmode_dataView (st : Stage3State)
    (hPriv : st.privMode = PRIV_M) (hMprv : st.mstatus.getLsbD 17 = false)
    (va : BitVec 64) (w : Nat) (acc : MemAccess) :
    translateStage3 st.dataView va w acc = pmpGate st.dataView va va w acc := by
  unfold translateStage3
  have hP : st.dataView.privMode = PRIV_M := by
    unfold Stage3State.dataView effectivePriv; rw [hPriv, hMprv]; rfl
  simp only [hP, beq_self_eq_true, Bool.true_or, ↓reduceIte]

private theorem rr_handler_step (cfg : TlbConfig) (i : Sample) {satp0 : BitVec 64}
    {tlb0 : List HwTlbEntry} {idx : Nat} {m : ClintState} {mt : ClintTlbState}
    (h : RRHandlerInv cfg satp0 tlb0 idx m mt) :
    let m' := stepClint i m
    let mt' := stepClintTlb cfg i mt
    ClintArchEqModWalks mt'.clint m' ∧
    (idx = 294 →
      m'.irq.base.privMode = PRIV_U ∧ m'.irq.base.halted = false ∧
      (mt'.tlb = [] ∨ (m'.irq.base.satp = satp0 ∧ mt'.tlb = tlb0))) ∧
    (idx = 304 → m'.irq.base.halted = true) ∧
    (idx ≠ 294 → idx ≠ 304 → ∃ idx', RRHandlerInv cfg satp0 tlb0 idx' m' mt') := by
  intro m' mt'
  have hMprv : m.irq.base.mstatus.getLsbD 17 = false := by rw [h.mstatus]; decide
  have hMie : m.irq.base.mstatus.getLsbD 3 = false := by rw [h.mstatus]; decide
  have hTlbStep := rr_mmode_step_tlb cfg i mt m idx h.idxHi h.archEq h.priv hMprv hMie h.halted h.rom h.pc (.inr h.pmp)
  have hTaken := rr_taken_none_of_mie0 m h.priv hMie (m.lines i)
  have hStarts : m.starts i = true := by unfold ClintState.starts; rw [h.halted, hTaken]; rfl
  have hBw : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } =
      { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by unfold bumpWalk; rw [h.priv]; rfl
  have hBd : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } =
      { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
    unfold bumpDataWalk effectivePriv; rw [h.priv, hMprv]; rfl
  have hGate := pmpGate_rrPcOf_of_active { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv h.pmp idx h.idxHi
  have hTrM : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } m.irq.base.pc 4 .exec = .ok (rrPcOf idx) := by
    unfold translateStage3
    have hC : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 }.privMode == PRIV_M ||
        satpMode { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.satp == SATP_MODE_BARE) = true := by
      simp [h.priv]
    simp only [hC, ↓reduceIte]; conv => lhs; arg 2; rw [h.pc]
    conv => lhs; arg 3; rw [h.pc]
    exact hGate
  have hDram := inDramRange_rrPcOf idx h.idxHi
  have hWord := h.rom idx h.idxHi
  have hSucc := rrPcOf_succ idx
  have hNextPc : m.irq.base.pc + 4#64 = rrPcOf (idx + 1) := by rw [h.pc, hSucc]
  have hFw : PhysProofISA.Stage3Irq.fetchWord m.irq.base = some (rrRomWord idx) := by
    unfold PhysProofISA.Stage3Irq.fetchWord; rw [hBw, hTrM]; dsimp only; rw [hDram]; simp [hWord]
  have hInst := rrHandlerInstr_ok ⟨idx - 102, by have := h.idxLo; have := h.idxHi; omega⟩
  rw [show 102 + (idx - 102) = idx by have := h.idxLo; omega] at hInst
  unfold rrHandlerInstrOk at hInst
  have hTlbPres : idx ≠ 251 → idx ≠ 252 → m'.irq.base.satp = m.irq.base.satp →
      mt'.tlb = [] ∨ (m'.irq.base.satp = satp0 ∧ mt'.tlb = tlb0) := by
    intro h251 h252 hSatpEq
    have hNe98 : idx ≠ 98 := by have := h.idxLo; omega
    rw [hTlbStep.2.2 hNe98 h252, hSatpEq]
    exact h.tlbOk.resolve_right h252
  refine ⟨hTlbStep.1, ?_, ?_, ?_⟩
  · -- idx = 294 (mret)
    intro h294; subst h294
    have hD294 : decodeStage3 (rrRomWord 294) = .base .mret := by decide +kernel
    have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD294]; rfl
    have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD294]; rfl
    let stMret : Stage3State :=
      { m.irq.base with
        mcycle := m.irq.base.mcycle + 1, privMode := PRIV_U,
        mstatus := mstatusMret m.irq.base.mstatus, pc := legalEpc m.irq.base.mepc }
    have hSt : m' = { m with irq := { m.irq with base := stMret } } := by
      dsimp only [m', stMret]; unfold stepClint; rw [hStarts, hCa]; simp only [↓reduceIte]
      unfold stepIrq; rw [h.halted, hTaken]; dsimp only; rw [hIa]; dsimp only
      have hExec := stepStage3_eq_execBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 }
        (rrPcOf 294) (rrRomWord 294) h.halted hBw hTrM hDram hWord
      rw [hExec, hD294]; unfold s3ExecBody
      have hMpp : m.irq.base.mstatus.extractLsb' 11 2 = PRIV_U := by rw [h.mstatus]; decide
      simp [h.priv, hMpp, h.halted]
    have hTlbMret := hTlbPres (by decide) (by decide) (by rw [hSt])
    rw [hSt] at hTlbMret ⊢
    exact ⟨rfl, h.halted, hTlbMret⟩
  · -- idx = 304 (wfi)
    intro h304; subst h304
    have hD304 : decodeStage3 (rrRomWord 304) = .base .wfi := by decide +kernel
    have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD304]; rfl
    have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD304]; rfl
    dsimp only [m']; unfold stepClint; rw [hStarts, hCa]; simp only [↓reduceIte]
    unfold stepIrq; rw [h.halted, hTaken]; dsimp only; rw [hIa]; dsimp only
    have hExec := stepStage3_eq_execBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 }
      (rrPcOf 304) (rrRomWord 304) h.halted hBw hTrM hDram hWord
    rw [hExec, hD304]; unfold s3ExecBody
    have hWfiOk : wfiIllegal m.irq.base.privMode m.irq.base.mstatus = false := by
      unfold wfiIllegal; rw [h.priv]; rfl
    simp [hWfiOk]
  · -- General step: idx ≠ 294 ∧ idx ≠ 304
    intro hNe294 hNe304
    have hStepNoClint : clintAccess m.irq.base = none → irqAccess m.irq.base = none →
        m' =
          let st' := s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord idx) (decodeStage3 (rrRomWord idx))
          { m with irq := { m.irq with base := st' } } := by
      intro hCa hIa
      dsimp only [m']; unfold stepClint; rw [hStarts, hCa]; simp only [↓reduceIte]
      have hIrq : stepIrq (m.lines i) m.irq = { m.irq with base := stepStage3 m.irq.base } := by
        unfold stepIrq; rw [h.halted, hTaken]; dsimp only; rw [hIa]; rfl
      have hExec := stepStage3_eq_execBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 }
        (rrPcOf idx) (rrRomWord idx) h.halted hBw hTrM hDram hWord
      rw [hIrq, hExec]
    have hEdgeBnd : ∀ j rd, rrHandlerEdgeOk idx j rd = true → 102 ≤ j ∧ j < 322 := by
      intro j rd he; unfold rrHandlerEdgeOk at he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he; exact ⟨he.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, he.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
    have hMkRegStep : ∀ (j : Nat) (rd : BitVec 5) (v : BitVec 64)
        (hEdge : rrHandlerEdgeOk idx j rd = true)
        (hEqM : m' = { m with irq := { m.irq with base := { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v with pc := rrPcOf j } } })
        (h251 : idx ≠ 251) (h252 : idx ≠ 252)
        (h106 : idx = 106 → rd = 31#5 ∧ v = 0x800011A8#64)
        (h107 : idx = 107 → rd = 31#5 ∧ v = RR_CTX_A_BASE)
        (h109 : idx = 109 → rd = 31#5 ∧ v = 0x800011B4#64)
        (h110 : idx = 110 → rd = 31#5 ∧ v = RR_CTX_B_BASE)
        (h145 : idx = 145 → rd = 8#5 ∧ v = 0x80001000#64)
        (h146 : idx = 146 → rd = 9#5 ∧ (v = 0#64 ∨ v = 1#64))
        (h170 : idx = 170 → rd = 1#5 ∧ v = rrPcOf 171)
        (h184 : idx = 184 → rd = 1#5 ∧ v = rrPcOf 185)
        (h194 : idx = 194 → rd = 6#5 ∧ v = UART0_BASE)
        (h208 : idx = 208 → rd = 5#5 ∧ v = 1#64)
        (h209 : idx = 209 → rd = 18#5 ∧ (v = 0#64 ∨ v = 1#64))
        (h210 : idx = 210 → rd = 6#5 ∧ (v = 0#64 ∨ v = 8#64))
        (h211 : idx = 211 → rd = 6#5 ∧ (v = 0x80001000#64 ∨ v = 0x80001008#64))
        (h222 : idx = 222 → rd = 6#5 ∧ (v = 0#64 ∨ v = 8#64))
        (h223 : idx = 223 → rd = 6#5 ∧ (v = 0x80001000#64 ∨ v = 0x80001008#64))
        (h224 : idx = 224 → rd = 7#5 ∧ v = 1#64)
        (h228 : idx = 228 → rd = 18#5 ∧ (v = 0#64 ∨ v = 1#64))
        (h229 : idx = 229 → rd = 6#5 ∧ (v = 0#64 ∨ v = 8#64))
        (h230 : idx = 230 → rd = 6#5 ∧ (v = 0x80001000#64 ∨ v = 0x80001008#64))
        (h243 : idx = 243 → rd = 31#5 ∧ v = RR_CTX_A_BASE)
        (h250 : idx = 250 → rd = 31#5 ∧ v = RR_CTX_B_BASE)
        (h253 : idx = 253 → rd = 5#5 ∧ v = MTIMECMP_ADDR)
        (h254 : idx = 254 → rd = 6#5 ∧ v = 0x0200C000#64)
        (h296 : idx = 296 → rd = 6#5 ∧ v = UART0_BASE),
        ∃ idx', RRHandlerInv cfg satp0 tlb0 idx' m' mt' := by
      intro j rd v hEdge hEqM h251 h252 h106 h107 h109 h110 h145 h146 h170 h184 h194 h208 h209
        h210 h211 h222 h223 h224 h228 h229 h230 h243 h250 h253 h254 h296
      have hWf := writeReg3_fields { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v
      have hB := hEdgeBnd j rd hEdge
      have hPmp' : stage3PmpActive m'.irq.base := by
        rw [hEqM]
        exact ⟨hWf.2.2.2.2.1.trans h.pmp.1, hWf.2.2.2.2.2.1.trans h.pmp.2.1,
          hWf.2.2.2.2.2.2.1.trans h.pmp.2.2.1, hWf.2.2.2.2.2.2.2.1.trans h.pmp.2.2.2.1,
          hWf.2.2.2.2.2.2.2.2.1.trans h.pmp.2.2.2.2.1, hWf.2.2.2.2.2.2.2.2.2.1.trans h.pmp.2.2.2.2.2.1,
          hWf.2.2.2.2.2.2.2.2.2.2.1.trans h.pmp.2.2.2.2.2.2.1,
          hWf.2.2.2.2.2.2.2.2.2.2.2.1.trans h.pmp.2.2.2.2.2.2.2.1,
          hWf.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.pmp.2.2.2.2.2.2.2.2⟩
      have hMemEq : m'.irq.base.mem = m.irq.base.mem := by rw [hEqM]; exact hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hSatpEq : m'.irq.base.satp = m.irq.base.satp := by rw [hEqM]; exact hWf.2.2.2.1
      refine ⟨j, {
        idxLo := hB.1, idxHi := hB.2,
        priv := by rw [hEqM]; exact hWf.1.trans h.priv,
        halted := by rw [hEqM]; exact hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.halted,
        mstatus := by rw [hEqM]; exact hWf.2.1.trans h.mstatus,
        pmp := hPmp', rom := by rw [hMemEq]; exact h.rom, pc := by rw [hEqM],
        regs := rrMemRegsOk_step h.regs hEdge (fun r => by rw [hEqM]; unfold writeReg3; split <;> rfl)
          (fun _ => by rw [hMemEq]) h106 h107 h109 h110 h145 h146 h170 h184 h194 h208 h209
          h210 h211 h222 h223 h224 h228 h229 h230 h243 h250 h253 h254 h296,
        archEq := hTlbStep.1,
        tlbOk := .inl (hTlbPres h251 h252 hSatpEq) }⟩
    have hSp := rrHandler_special_words
    cases hD : decodeStage3 (rrRomWord idx) with
    | sfenceVma rs1 rs2 =>
      rw [hD] at hInst
      simp only [Bool.and_eq_true, beq_iff_eq] at hInst
      rcases hInst with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hEdge⟩
      have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
      have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
      have hM' := hStepNoClint hCa hIa; rw [hD] at hM'
      have hSfOk : sfenceIllegal m.irq.base.privMode m.irq.base.mstatus = false := by
        unfold sfenceIllegal; rw [h.priv]; rfl
      unfold s3ExecBody at hM'; simp only [hSfOk, Bool.false_eq_true, ↓reduceIte, h.pc, hSucc] at hM'
      have hB := hEdgeBnd 253 0#5 hEdge
      refine ⟨253, {
        idxLo := hB.1, idxHi := hB.2, priv := by rw [hM']; exact h.priv,
        halted := by rw [hM']; exact h.halted, mstatus := by rw [hM']; exact h.mstatus,
        pmp := by rw [hM']; exact h.pmp, rom := by rw [hM']; exact h.rom, pc := by rw [hM'],
        regs := rrMemRegsOk_step (v := 0#64) h.regs hEdge (fun _ => by rw [hM']; rfl) (fun _ => by rw [hM'])
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        archEq := hTlbStep.1,
        tlbOk := .inl (.inl (hTlbStep.2.1 (.inr rfl))) }⟩
    | mul rd rs1 rs2 =>
      rw [hD] at hInst; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hInst
      have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
      have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
      have hM' := hStepNoClint hCa hIa; rw [hD] at hM'; unfold s3ExecBody at hM'; rw [h.pc, hSucc] at hM'
      have hNotSp := hInst.2
      exact hMkRegStep (idx + 1) rd _ hInst.1 hM'
        (fun e => by subst e; have h251 : decodeStage3 (rrRomWord 251) = .base (.csrrw 0#5 5#5 CSR_SATP) := (by decide +kernel); rw [hD] at h251; cases h251)
        (fun e => by subst e; have h252 : decodeStage3 (rrRomWord 252) = .sfenceVma 0#5 0#5 := (by decide +kernel); rw [hD] at h252; cases h252)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
    | mulhu rd rs1 rs2 =>
      rw [hD] at hInst; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hInst
      have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
      have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
      have hM' := hStepNoClint hCa hIa; rw [hD] at hM'; unfold s3ExecBody at hM'; rw [h.pc, hSucc] at hM'
      have hNotSp := hInst.2
      exact hMkRegStep (idx + 1) rd _ hInst.1 hM'
        (fun e => by subst e; have h251 : decodeStage3 (rrRomWord 251) = .base (.csrrw 0#5 5#5 CSR_SATP) := (by decide +kernel); rw [hD] at h251; cases h251)
        (fun e => by subst e; have h252 : decodeStage3 (rrRomWord 252) = .sfenceVma 0#5 0#5 := (by decide +kernel); rw [hD] at h252; cases h252)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
        (fun e => by simp [e] at hNotSp) (fun e => by simp [e] at hNotSp)
    | base b =>
      rw [hD] at hInst
      have hNot251 : (∀ rd rs1 csr, b ≠ .csrrw rd rs1 csr) → idx ≠ 251 := by
        intro hne e; subst e
        have h251 : decodeStage3 (rrRomWord 251) = .base (.csrrw 0#5 5#5 CSR_SATP) := by decide +kernel
        rw [hD] at h251; cases h251; exact hne _ _ _ rfl
      have hNot252 : idx ≠ 252 := by
        intro e; subst e
        have h252 : decodeStage3 (rrRomWord 252) = .sfenceVma 0#5 0#5 := by decide +kernel
        rw [hD] at h252; cases h252
      cases b with
      | lui rd imm20 =>
        have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hM' := hStepNoClint hCa hIa; rw [hD] at hM'; unfold s3ExecBody at hM'; rw [h.pc, hSucc] at hM'
        exact hMkRegStep (idx + 1) rd _ hInst hM' (hNot251 (by simp)) hNot252
          (fun e => by subst e; rw [hD] at hSp; cases hSp.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.1; exact ⟨rfl, by decide⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ⟨rfl, by decide⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ⟨rfl, by decide⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; exact ⟨rfl, by decide⟩)
      | auipc rd imm20 =>
        have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hM' := hStepNoClint hCa hIa; rw [hD] at hM'; unfold s3ExecBody at hM'; rw [h.pc, hSucc] at hM'
        exact hMkRegStep (idx + 1) rd _ hInst hM' (hNot251 (by simp)) hNot252
          (fun e => by subst e; rw [hD] at hSp; cases hSp.1; exact ⟨rfl, by decide⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.1; exact ⟨rfl, by decide⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      | addi rd rs1 imm12 =>
        have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hM' := hStepNoClint hCa hIa; rw [hD] at hM'; unfold s3ExecBody at hM'; rw [h.pc, hSucc] at hM'
        exact hMkRegStep (idx + 1) rd _ hInst hM' (hNot251 (by simp)) hNot252
          (fun e => by subst e; rw [hD] at hSp; cases hSp.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.1; exact ⟨rfl, by
            have hT6 := h.regs.1 rfl; dsimp only [readReg3]; rw [hT6]; decide⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.1; exact ⟨rfl, by
            have hT6 := h.regs.2.2.1 rfl; dsimp only [readReg3]; rw [hT6]; decide⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.1; exact ⟨rfl, by simp only [readReg3, beq_self_eq_true, ↓reduceIte]; decide⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ⟨rfl, by simp only [readReg3, beq_self_eq_true, ↓reduceIte]; decide⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ⟨rfl, by
            have hS0 := h.regs.2.2.2.2.1 (.inl ⟨by decide, by decide⟩); dsimp only [readReg3]; rw [hS0]; decide⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ⟨rfl, by
            have hS0 := h.regs.2.2.2.2.1 (.inl ⟨by decide, by decide⟩); dsimp only [readReg3]; rw [hS0]; decide⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      | andi rd rs1 imm12 =>
        have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hM' := hStepNoClint hCa hIa; rw [hD] at hM'; unfold s3ExecBody at hM'; rw [h.pc, hSucc] at hM'
        exact hMkRegStep (idx + 1) rd _ hInst hM' (hNot251 (by simp)) hNot252
          (fun e => by subst e; rw [hD] at hSp; cases hSp.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.1; exact ⟨rfl, by
            rcases h.regs.2.2.2.1 (.inl ⟨by decide, by decide⟩) with hT6 | hT6 <;>
              (dsimp only [readReg3]; rw [hT6]; decide)⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      | slli rd rs1 shamt =>
        have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hM' := hStepNoClint hCa hIa; rw [hD] at hM'; unfold s3ExecBody at hM'; rw [h.pc, hSucc] at hM'
        exact hMkRegStep (idx + 1) rd _ hInst hM' (hNot251 (by simp)) hNot252
          (fun e => by subst e; rw [hD] at hSp; cases hSp.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.1; exact ⟨rfl, by
            rcases h.regs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (.inl rfl) with h0 | h1 <;>
              (dsimp only [readReg3]; (first | rw [h0] | rw [h1]); decide)⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ⟨rfl, by
            rcases h.regs.2.2.2.2.2.1 (.inl ⟨by decide, by decide⟩) with h0 | h1 <;>
              (dsimp only [readReg3]; (first | rw [h0] | rw [h1]); decide)⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ⟨rfl, by
            rcases h.regs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (.inr rfl) with h0 | h1 <;>
              (dsimp only [readReg3]; (first | rw [h0] | rw [h1]); decide)⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      | add rd rs1 rs2 =>
        have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hM' := hStepNoClint hCa hIa; rw [hD] at hM'; unfold s3ExecBody at hM'; rw [h.pc, hSucc] at hM'
        exact hMkRegStep (idx + 1) rd _ hInst hM' (hNot251 (by simp)) hNot252
          (fun e => by subst e; rw [hD] at hSp; cases hSp.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ⟨rfl, by
            have hS0 := h.regs.2.2.2.2.1 (.inl ⟨by decide, by decide⟩)
            rcases h.regs.2.2.2.2.2.2.2.2.2.2.2.1 (.inl rfl) with h0 | h8 <;>
              (dsimp only [readReg3]; rw [hS0]; (first | rw [h0] | rw [h8]); decide)⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ⟨rfl, by
            have hS0 := h.regs.2.2.2.2.1 (.inl ⟨by decide, by decide⟩)
            rcases h.regs.2.2.2.2.2.2.2.2.2.2.2.1 (.inr (.inl rfl)) with h0 | h8 <;>
              (dsimp only [readReg3]; rw [hS0]; (first | rw [h0] | rw [h8]); decide)⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ⟨rfl, by
            have hS0 := h.regs.2.2.2.2.1 (.inl ⟨by decide, by decide⟩)
            rcases h.regs.2.2.2.2.2.2.2.2.2.2.2.1 (.inr (.inr rfl)) with h0 | h8 <;>
              (dsimp only [readReg3]; rw [hS0]; (first | rw [h0] | rw [h8]); decide)⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      | sub rd rs1 rs2 =>
        have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hM' := hStepNoClint hCa hIa; rw [hD] at hM'; unfold s3ExecBody at hM'; rw [h.pc, hSucc] at hM'
        exact hMkRegStep (idx + 1) rd _ hInst hM' (hNot251 (by simp)) hNot252
          (fun e => by subst e; rw [hD] at hSp; cases hSp.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.1; exact ⟨rfl, by
            have hT0 := h.regs.2.2.2.2.2.2.2.2.1 rfl
            rcases h.regs.2.2.2.2.2.1 (.inl ⟨by decide, by decide⟩) with h0 | h1 <;>
              (dsimp only [readReg3]; rw [hT0]; (first | rw [h0] | rw [h1]); decide)⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact ⟨rfl, by
            have hT2 := h.regs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨by decide, by decide⟩
            rcases h.regs.2.2.2.2.2.1 (.inl ⟨by decide, by decide⟩) with h0 | h1 <;>
              (dsimp only [readReg3]; rw [hT2]; (first | rw [h0] | rw [h1]); decide)⟩)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      | ori rd _ _ | srli rd _ _ | xor rd _ _ | or rd _ _ | and rd _ _ =>
        have hNsp := rrHandler_nonSpecial_instrs ⟨idx - 102, by have := h.idxLo; have := h.idxHi; omega⟩
        rw [show 102 + (idx - 102) = idx by have := h.idxLo; omega, hD] at hNsp; dsimp only at hNsp
        have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hM' := hStepNoClint hCa hIa; rw [hD] at hM'; unfold s3ExecBody at hM'; rw [h.pc, hSucc] at hM'
        exact hMkRegStep (idx + 1) rd _ hInst hM' (hNot251 (by simp)) hNot252
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
      | ld rd rs1 imm =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hInst
        rcases hInst with ⟨hEdge, hLd⟩
        have hLdSplit : (idx = 256 ∧ rs1 = 6#5 ∧ imm = (-8#12) ∧ rd = 6#5) ∨
            ((rs1 = 31#5 ∧ 111 ≤ idx ∧ idx ≤ 293 ∧ rrDram8OffOk imm = true) ∨
             (rs1 = 8#5 ∧ 146 ≤ idx ∧ idx ≤ 252 ∧ rrS0OffOk imm = true) ∨
             (rs1 = 6#5 ∧ (idx = 212 ∨ idx = 225 ∨ idx = 231) ∧ imm = 0x088#12)) := by
          rcases hLd with (((⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨h1, hIdx⟩, h3⟩)
          · exact .inl ⟨h1, h2, h3, h4⟩
          · exact .inr (.inl ⟨h1, h2, h3, h4⟩)
          · exact .inr (.inr (.inl ⟨h1, h2, h3, h4⟩))
          · exact .inr (.inr (.inr ⟨h1, hIdx.elim .inl (fun e => .inr (.inr e)), h3⟩))
        rcases hLdSplit with ⟨rfl, rfl, rfl, rfl⟩ | hDram
        · -- idx = 256: CLINT mtime load
          have hT1 : m.irq.base.regs 6#5 = 0x0200C000#64 := h.regs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.inr rfl)
          have hVa : readReg3 m.irq.base 6#5 + BitVec.signExtend 64 (-8#12) = MTIME_ADDR := by
            dsimp only [readReg3]; rw [hT1]; decide
          have hCl := pmpGate_mmode_clint_ok { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
            (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp
          have hCa : clintAccess m.irq.base = some ({ acc := .read, va := MTIME_ADDR, width := 8, rd := 6#5, signed := false, val := 0#64 }, .mtime, .whole) := by
            unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; dsimp only [dataAccessOf]; rw [hVa]
            have hTrD : translateStage3 (bumpDataWalk (PhysProofISA.Stage3Clint.running m.irq.base)).dataView MTIME_ADDR 8 .read = .ok MTIME_ADDR := by
              change translateStage3 (bumpDataWalk (bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 })).dataView _ _ _ = _
              rw [hBw, hBd, translateStage3_mmode_dataView { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv hMprv]; exact hCl.1
            rw [hTrD]; dsimp only; rw [hCl.2.2.1]; rfl
          have hM' : m' = { m with irq := { m.irq with base :=
              { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 6#5 (m.read i .mtime) with pc := rrPcOf 257 } } } := by
            dsimp only [m']; unfold stepClint; rw [hStarts, hCa]; simp only [↓reduceIte]
            unfold ClintState.access PhysProofISA.Stage3Clint.running; dsimp only [Part.load]
            rw [hBw, hBd]; dsimp only; rw [hNextPc]; rfl
          exact hMkRegStep 257 6#5 _ hEdge hM' (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · -- DRAM load via t6/s0/t1
          obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs hDram
          have hPg := pmpGate_mmode_dram8_ok { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
            (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp k .read
          have hTrD : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
              (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rs1 + BitVec.signExtend 64 imm) 8 .read =
              .ok (0x80001000#64 + BitVec.ofNat 64 (8 * k.val)) := by
            rw [hk, translateStage3_mmode_dataView { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv hMprv]; exact hPg.1
          have hCa : clintAccess m.irq.base = none := by
            unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; dsimp only [dataAccessOf]
            unfold PhysProofISA.Stage3Clint.running; rw [hBw, hBd]
            have hTrD' : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
                (readReg3 m.irq.base rs1 + BitVec.signExtend 64 imm) 8 .read =
                .ok (0x80001000#64 + BitVec.ofNat 64 (8 * k.val)) := hTrD
            rw [hTrD']; dsimp only; rw [hPg.2.2]; rfl
          have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
          have hM' := hStepNoClint hCa hIa; rw [hD] at hM'
          unfold s3ExecBody doLoad3 at hM'; dsimp only at hM'
          rw [hBd, hTrD] at hM'; dsimp only at hM'; rw [hPg.2.1] at hM'
          simp only [↓reduceIte, hNextPc] at hM'
          exact hMkRegStep (idx + 1) rd (readU64 m.irq.base.mem (0x80001000#64 + BitVec.ofNat 64 (8 * k.val))) hEdge hM' (hNot251 (by simp)) hNot252
            (fun e => by subst e; rw [hD] at hSp; cases hSp.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.1)
            (fun e => by
              subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.1
              have hS0 : m.irq.base.regs 8#5 = 0x80001000#64 := h.regs.2.2.2.2.1 (.inl ⟨by decide, by decide⟩)
              have hEqA : 0x80001000#64 + BitVec.ofNat 64 (8 * k.val) = RR_CUR_DOM_ADDR := by
                rw [← hk]; dsimp only [readReg3]; rw [hS0]; decide
              rw [hEqA]; exact ⟨rfl, h.regs.2.2.2.2.2.2.1 (by decide)⟩)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      | sd rs1 rs2 imm =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hInst
        rcases hInst with ⟨hEdge, hSd⟩
        have hSdSplit : (idx = 258 ∧ rs1 = 5#5 ∧ imm = 0#12) ∨
            ((rs1 = 31#5 ∧ 111 ≤ idx ∧ idx ≤ 293 ∧ rrDram8OffOk imm = true) ∨
             (rs1 = 8#5 ∧ 147 ≤ idx ∧ idx ≤ 252 ∧ rrS0OffOk imm = true) ∨
             (rs1 = 6#5 ∧ idx = 225 ∧ imm = 0x088#12)) := by
          rcases hSd with (((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨h1, h2⟩, h3⟩)
          · exact .inl ⟨h1, h2, h3⟩
          · exact .inr (.inl ⟨h1, h2, h3, h4⟩)
          · exact .inr (.inr (.inl ⟨h1, h2, h3, h4⟩))
          · exact .inr (.inr (.inr ⟨h1, h2, h3⟩))
        rcases hSdSplit with ⟨rfl, rfl, rfl⟩ | hDram
        · -- idx = 258: CLINT mtimecmp store
          have hT0 : m.irq.base.regs 5#5 = MTIMECMP_ADDR := h.regs.2.2.2.2.2.2.2.2.2.1 ⟨by decide, by decide⟩
          have hVa : readReg3 m.irq.base 5#5 + BitVec.signExtend 64 0#12 = MTIMECMP_ADDR := by
            dsimp only [readReg3]; rw [hT0]; decide
          have hCl := pmpGate_mmode_clint_ok { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
            (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp
          have hCa : clintAccess m.irq.base = some ({ acc := .write, va := MTIMECMP_ADDR, width := 8, rd := 0#5, signed := false, val := readReg3 m.irq.base rs2 }, .mtimecmp, .whole) := by
            unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; dsimp only [dataAccessOf]; rw [hVa]
            have hTrD : translateStage3 (bumpDataWalk (PhysProofISA.Stage3Clint.running m.irq.base)).dataView MTIMECMP_ADDR 8 .write = .ok MTIMECMP_ADDR := by
              change translateStage3 (bumpDataWalk (bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 })).dataView _ _ _ = _
              rw [hBw, hBd, translateStage3_mmode_dataView { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv hMprv]; exact hCl.2.1
            rw [hTrD]; dsimp only; rw [hCl.2.2.2]; rfl
          have hM' : m' = { m.write i (readReg3 m.irq.base rs2) .mtimecmp with
              irq := { m.irq with base := { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf 259 } } } := by
            dsimp only [m']; unfold stepClint; rw [hStarts, hCa]; simp only [↓reduceIte]
            unfold ClintState.access PhysProofISA.Stage3Clint.running; dsimp only [Part.store]
            rw [hBw, hBd]; dsimp only; rw [hNextPc]; rfl
          have hB := hEdgeBnd 259 0#5 hEdge
          refine ⟨259, {
            idxLo := hB.1, idxHi := hB.2, priv := by rw [hM']; exact h.priv,
            halted := by rw [hM']; exact h.halted, mstatus := by rw [hM']; exact h.mstatus,
            pmp := by rw [hM']; exact h.pmp, rom := by rw [hM']; exact h.rom, pc := by rw [hM'],
            regs := rrMemRegsOk_step (v := 0#64) h.regs hEdge (fun _ => by rw [hM']; rfl) (fun _ => by rw [hM'])
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            archEq := hTlbStep.1,
            tlbOk := .inl (hTlbPres (by decide) (by decide) (by rw [hM'])) }⟩
        · -- DRAM store via t6/s0/t1
          have hDram' : (rs1 = 31#5 ∧ 111 ≤ idx ∧ idx ≤ 293 ∧ rrDram8OffOk imm = true) ∨
              (rs1 = 8#5 ∧ 146 ≤ idx ∧ idx ≤ 252 ∧ rrS0OffOk imm = true) ∨
              (rs1 = 6#5 ∧ (idx = 212 ∨ idx = 225 ∨ idx = 231) ∧ imm = 0x088#12) := by
            rcases hDram with h1 | ⟨rfl, h1, h2, hOff⟩ | ⟨rfl, rfl, rfl⟩
            · exact .inl h1
            · exact .inr (.inl ⟨rfl, by omega, h2, hOff⟩)
            · exact .inr (.inr ⟨rfl, .inr (.inl rfl), rfl⟩)
          obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs hDram'
          have hPg := pmpGate_mmode_dram8_ok { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
            (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp k .write
          have hTrD : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
              (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rs1 + BitVec.signExtend 64 imm) 8 .write =
              .ok (0x80001000#64 + BitVec.ofNat 64 (8 * k.val)) := by
            rw [hk, translateStage3_mmode_dataView { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv hMprv]; exact hPg.1
          have hCa : clintAccess m.irq.base = none := by
            unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; dsimp only [dataAccessOf]
            unfold PhysProofISA.Stage3Clint.running; rw [hBw, hBd]
            have hTrD' : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
                (readReg3 m.irq.base rs1 + BitVec.signExtend 64 imm) 8 .write =
                .ok (0x80001000#64 + BitVec.ofNat 64 (8 * k.val)) := hTrD
            rw [hTrD']; dsimp only; rw [hPg.2.2]; rfl
          have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
          have hM' := hStepNoClint hCa hIa; rw [hD] at hM'
          unfold s3ExecBody doStore3 at hM'; dsimp only at hM'
          rw [hBd, hTrD] at hM'; dsimp only at hM'; rw [hPg.2.1] at hM'
          simp only [↓reduceIte, hNextPc] at hM'
          have hNsp := rrHandler_nonSpecial_instrs ⟨idx - 102, by have := h.idxLo; have := h.idxHi; omega⟩
          rw [show 102 + (idx - 102) = idx by have := h.idxLo; omega, hD] at hNsp; dsimp only at hNsp
          have hB := hEdgeBnd (idx + 1) 0#5 hEdge
          refine ⟨idx + 1, {
            idxLo := hB.1, idxHi := hB.2, priv := by rw [hM']; exact h.priv,
            halted := by rw [hM']; exact h.halted, mstatus := by rw [hM']; exact h.mstatus,
            pmp := by rw [hM']; exact h.pmp,
            rom := by rw [hM']; exact writeU64_preserves_romLoaded h.rom k _,
            pc := by rw [hM'],
            regs := rrMemRegsOk_step (v := 0#64) h.regs hEdge (fun _ => by rw [hM']; rfl)
              (fun hLe => by
                rw [hM']; dsimp only
                rcases hDram with ⟨rfl, h1, h2, hOff⟩ | ⟨_, h1, _, _⟩ | ⟨_, rfl, _⟩
                · rw [← hk]; exact writeU64_ctx_preserves_curDom m.irq.base.mem (m.irq.base.regs 31#5)
                    (h.regs.2.2.2.1 (.inl ⟨h1, h2⟩)) imm (by unfold rrDram8OffOk at hOff; simpa using hOff) _
                · omega
                · omega)
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide)),
            archEq := hTlbStep.1,
            tlbOk := .inl (hTlbPres (hNot251 (by simp)) hNot252 (by rw [hM'])) }⟩
      | sb rs1 rs2 imm =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hInst
        rcases hInst with ⟨⟨⟨hEdge, rfl⟩, hRng⟩, rfl⟩
        have hT1 : m.irq.base.regs 6#5 = UART0_BASE := h.regs.2.2.2.2.2.2.2.2.2.2.1 hRng
        have hVa : readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 6#5 + BitVec.signExtend 64 0#12 = UART0_BASE := by
          change m.irq.base.regs 6#5 + _ = _; rw [hT1]; decide
        have hPg := pmpGate_mmode_uart_ok { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
          (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp
        have hTrD : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
            (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 6#5 + BitVec.signExtend 64 0#12) 1 .write =
            .ok UART0_BASE := by
          rw [hVa, translateStage3_mmode_dataView { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv hMprv]; exact hPg.1
        have hCa : clintAccess m.irq.base = none := by
          unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hM' := hStepNoClint hCa hIa; rw [hD] at hM'
        unfold s3ExecBody doStore3 at hM'; dsimp only at hM'
        rw [hBd, hTrD] at hM'; dsimp only [storeBytePhys3] at hM'
        simp only [beq_self_eq_true, ↓reduceIte, hNextPc] at hM'
        have hB := hEdgeBnd (idx + 1) 0#5 hEdge
        refine ⟨idx + 1, {
          idxLo := hB.1, idxHi := hB.2, priv := by rw [hM']; exact h.priv,
          halted := by rw [hM']; exact h.halted, mstatus := by rw [hM']; exact h.mstatus,
          pmp := by rw [hM']; exact h.pmp, rom := by rw [hM']; exact h.rom, pc := by rw [hM'],
          regs := rrMemRegsOk_step (v := 0#64) h.regs hEdge (fun _ => by rw [hM']; rfl) (fun _ => by rw [hM'])
            (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
            (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
            (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
            (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
            (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
            (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
            (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
            (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
            (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
            (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
            (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
            (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega),
          archEq := hTlbStep.1,
          tlbOk := .inl (hTlbPres (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
            (by rcases hRng with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rw [hM'])) }⟩
      | beq rs1 rs2 off | bne rs1 rs2 off | blt rs1 rs2 off | bltu rs1 rs2 off =>
        dsimp only at hInst
        simp only [Bool.and_eq_true] at hInst
        rcases hInst with ⟨hEdgeF, hBr⟩
        cases hT : rrTargetIdx idx (BitVec.signExtend 64 off) with
        | none => rw [hT] at hBr; cases hBr
        | some j =>
          rw [hT] at hBr
          obtain ⟨_, hjPc, hjAl⟩ := rrTargetIdx_eq hT
          have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
          have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
          have hM' := hStepNoClint hCa hIa; rw [hD] at hM'
          unfold s3ExecBody at hM'; dsimp only at hM'
          have hTgtEq : m.irq.base.pc + BitVec.signExtend 64 off = rrPcOf j := by rw [h.pc]; exact hjPc
          have hAl' : jumpMisaligned (m.irq.base.pc + BitVec.signExtend 64 off) = false := by rw [h.pc]; exact hjAl
          rw [hAl', hTgtEq, hNextPc] at hM'
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hM'
          have hNsp := rrHandler_nonSpecial_instrs ⟨idx - 102, by have := h.idxLo; have := h.idxHi; omega⟩
          rw [show 102 + (idx - 102) = idx by have := h.idxLo; omega, hD] at hNsp; dsimp only at hNsp
          have hMkBr : ∀ tgt, rrHandlerEdgeOk idx tgt 0#5 = true →
              m' = { m with irq := { m.irq with base := { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf tgt } } } →
              ∃ idx', RRHandlerInv cfg satp0 tlb0 idx' m' mt' := by
            intro tgt hEt hEq
            have hB := hEdgeBnd tgt 0#5 hEt
            exact ⟨tgt, {
              idxLo := hB.1, idxHi := hB.2, priv := by rw [hEq]; exact h.priv,
              halted := by rw [hEq]; exact h.halted, mstatus := by rw [hEq]; exact h.mstatus,
              pmp := by rw [hEq]; exact h.pmp, rom := by rw [hEq]; exact h.rom, pc := by rw [hEq],
              regs := rrMemRegsOk_step (v := 0#64) h.regs hEt (fun _ => by rw [hEq]; rfl) (fun _ => by rw [hEq])
                (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
                (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
                (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
                (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
                (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
                (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
                (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
                (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
                (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
                (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
                (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
                (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide)),
              archEq := hTlbStep.1,
              tlbOk := .inl (hTlbPres (hNot251 (by simp)) hNot252 (by rw [hEq])) }⟩
          split at hM'
          · exact hMkBr j hBr hM'
          · exact hMkBr (idx + 1) hEdgeF hM'
      | jal rd off =>
        dsimp only at hInst
        cases hT : rrTargetIdx idx (BitVec.signExtend 64 off) with
        | none => rw [hT] at hInst; cases hInst
        | some j =>
          rw [hT] at hInst; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hInst
          obtain ⟨_, hjPc, hjAl⟩ := rrTargetIdx_eq hT
          have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
          have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
          have hM' := hStepNoClint hCa hIa; rw [hD] at hM'
          unfold s3ExecBody at hM'; dsimp only at hM'
          have hTgtEq : m.irq.base.pc + BitVec.signExtend 64 off = rrPcOf j := by rw [h.pc]; exact hjPc
          have hAl' : jumpMisaligned (m.irq.base.pc + BitVec.signExtend 64 off) = false := by rw [h.pc]; exact hjAl
          rw [hAl', hTgtEq, hNextPc] at hM'; simp only [Bool.false_eq_true, ↓reduceIte] at hM'
          exact hMkRegStep j rd (rrPcOf (idx + 1)) hInst.1 hM' (hNot251 (by simp)) hNot252
            (fun e => by subst e; rw [hD] at hSp; cases hSp.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.1; exact ⟨rfl, rfl⟩)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.1; exact ⟨rfl, rfl⟩)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (fun e => by subst e; rw [hD] at hSp; cases hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      | jalr rd rs1 off =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hInst
        rcases hInst with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hE171⟩, hE185⟩
        have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hM' := hStepNoClint hCa hIa; rw [hD] at hM'; unfold s3ExecBody at hM'; dsimp only at hM'
        rcases h.regs.2.2.2.2.2.2.2.1 ⟨by decide, by decide⟩ with hRa | hRa
        · have hTgt : (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 1#5 + BitVec.signExtend 64 0#12) &&& ~~~1#64 = rrPcOf 171 := by
            dsimp only [readReg3]; rw [hRa]; decide
          have hAl : jumpMisaligned (rrPcOf 171) = false := by decide
          rw [hTgt, hAl] at hM'; simp only [Bool.false_eq_true, ↓reduceIte] at hM'
          exact hMkRegStep 171 0#5 _ hE171 hM' (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · have hTgt : (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 1#5 + BitVec.signExtend 64 0#12) &&& ~~~1#64 = rrPcOf 185 := by
            dsimp only [readReg3]; rw [hRa]; decide
          have hAl : jumpMisaligned (rrPcOf 185) = false := by decide
          rw [hTgt, hAl] at hM'; simp only [Bool.false_eq_true, ↓reduceIte] at hM'
          exact hMkRegStep 185 0#5 _ hE185 hM' (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      | csrrw rd rs1 csr =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hInst
        rcases hInst with ⟨hEdge, hCsrCase⟩
        have hCsrSplit : (csr = CSR_MSCRATCH ∨ csr = CSR_MCAUSE ∨ csr = CSR_MTVAL ∨ csr = CSR_MEPC) ∨
            (csr = CSR_SATP ∧ idx = 251 ∧ rd = 0#5) ∨
            (csr = CSR_MIE ∧ (idx = 260 ∨ idx = 303) ∧ rd = 0#5) := by
          rcases hCsrCase with ((((h1 | h1) | h1) | h1) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
          · exact .inl (.inl h1)
          · exact .inl (.inr (.inl h1))
          · exact .inl (.inr (.inr (.inl h1)))
          · exact .inl (.inr (.inr (.inr h1)))
          · exact .inr (.inl ⟨h1, h2, h3⟩)
          · exact .inr (.inr ⟨h1, h2, h3⟩)
        rcases hCsrSplit with hStd | ⟨rfl, rfl, rfl⟩ | ⟨rfl, hMieIdx, rfl⟩
        · -- CSR_MSCRATCH / CSR_MCAUSE / CSR_MTVAL / CSR_MEPC
          have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
          have hIa : irqAccess m.irq.base = none := by
            unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; dsimp only [csrAccessOf]; rw [h.priv]
            have hNotIrq : (PRIV_M == PRIV_M && (csr == CSR_MIE || csr == CSR_MIP)) = false := by
              rcases hStd with rfl | rfl | rfl | rfl <;> decide
            simp only [hNotIrq, Bool.false_eq_true, ↓reduceIte]
          have hM' := hStepNoClint hCa hIa; rw [hD] at hM'; unfold s3ExecBody at hM'; dsimp only at hM'
          have hLeg : (m.irq.base.privMode < csrPriv m.irq.base.mstatus csr || csrReadOnly csr || !csrExists csr) = false := by
            rcases hStd with rfl | rfl | rfl | rfl <;> (rw [h.priv, privM_lt_false]; decide)
          rw [hLeg] at hM'; simp only [Bool.false_eq_true, ↓reduceIte, hNextPc] at hM'
          have hB := hEdgeBnd (idx + 1) rd hEdge
          have hWf := writeReg3_fields { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd
            (readCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } csr)
          have hC := writeCsr3_std_fields
            (writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd
              (readCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } csr))
            csr (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rs1) hStd
          have h251Ne : idx ≠ 251 := fun e => by
            subst e; have h251 : decodeStage3 (rrRomWord 251) = .base (.csrrw 0#5 5#5 CSR_SATP) := (by decide +kernel)
            rw [hD] at h251; cases h251
            rcases hStd with h1 | h1 | h1 | h1 <;> exact absurd h1 (by decide)
          have hNsp := rrHandler_nonSpecial_instrs ⟨idx - 102, by have := h.idxLo; have := h.idxHi; omega⟩
          rw [show 102 + (idx - 102) = idx by have := h.idxLo; omega, hD] at hNsp; dsimp only at hNsp
          refine ⟨idx + 1, {
            idxLo := hB.1, idxHi := hB.2,
            priv := by rw [hM']; exact hC.1.trans (hWf.1.trans h.priv),
            halted := by rw [hM']; exact hC.2.1.trans (hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.halted),
            mstatus := by rw [hM']; exact hC.2.2.1.trans (hWf.2.1.trans h.mstatus),
            pmp := by
              rw [hM']
              exact ⟨hC.2.2.2.2.2.2.1.trans (hWf.2.2.2.2.1.trans h.pmp.1),
                hC.2.2.2.2.2.2.2.1.trans (hWf.2.2.2.2.2.1.trans h.pmp.2.1),
                hC.2.2.2.2.2.2.2.2.1.trans (hWf.2.2.2.2.2.2.1.trans h.pmp.2.2.1),
                hC.2.2.2.2.2.2.2.2.2.1.trans (hWf.2.2.2.2.2.2.2.1.trans h.pmp.2.2.2.1),
                hC.2.2.2.2.2.2.2.2.2.2.1.trans (hWf.2.2.2.2.2.2.2.2.1.trans h.pmp.2.2.2.2.1),
                hC.2.2.2.2.2.2.2.2.2.2.2.1.trans (hWf.2.2.2.2.2.2.2.2.2.1.trans h.pmp.2.2.2.2.2.1),
                hC.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hWf.2.2.2.2.2.2.2.2.2.2.1.trans h.pmp.2.2.2.2.2.2.1),
                hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hWf.2.2.2.2.2.2.2.2.2.2.2.1.trans h.pmp.2.2.2.2.2.2.2.1),
                hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hWf.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h.pmp.2.2.2.2.2.2.2.2)⟩,
            rom := by rw [hM', hC.2.2.2.1, hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact h.rom,
            pc := by rw [hM'],
            regs := rrMemRegsOk_step h.regs hEdge
              (fun r => by rw [hM']; dsimp only; rw [hC.2.2.2.2.1]; unfold writeReg3; split <;> rfl)
              (fun _ => by rw [hM', hC.2.2.2.1, hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2])
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
              (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide)),
            archEq := hTlbStep.1,
            tlbOk := .inl (hTlbPres h251Ne hNot252 (by rw [hM']; exact hC.2.2.2.2.2.1.trans hWf.2.2.2.1)) }⟩
        · -- idx = 251: csrrw x0, satp, t0 -> idx' = 252!
          have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
          have hIa : irqAccess m.irq.base = none := by
            unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; dsimp only [csrAccessOf]; rw [h.priv]
            simp only [show (PRIV_M == PRIV_M && (CSR_SATP == CSR_MIE || CSR_SATP == CSR_MIP)) = false by decide, Bool.false_eq_true, ↓reduceIte]
          have hM' := hStepNoClint hCa hIa; rw [hD] at hM'; unfold s3ExecBody at hM'; dsimp only at hM'
          have hLeg : (m.irq.base.privMode < csrPriv m.irq.base.mstatus CSR_SATP || csrReadOnly CSR_SATP || !csrExists CSR_SATP) = false := by
            rw [h.priv, privM_lt_false]; decide
          rw [hLeg] at hM'; simp only [Bool.false_eq_true, ↓reduceIte, hNextPc] at hM'
          have hWr0 : writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 0#5
              (readCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_SATP) =
              { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := rfl
          rw [hWr0] at hM'; unfold writeCsr3 at hM'
          simp only [show (CSR_SATP == CSR_MSTATUS) = false by decide, show (CSR_SATP == CSR_MTVEC) = false by decide,
            show (CSR_SATP == CSR_MEPC) = false by decide, show (CSR_SATP == CSR_MCAUSE) = false by decide,
            show (CSR_SATP == CSR_MTVAL) = false by decide, show (CSR_SATP == CSR_PMPCFG0) = false by decide,
            show (CSR_SATP == CSR_PMPADDR0) = false by decide, show (CSR_SATP == CSR_PMPADDR1) = false by decide,
            show (CSR_SATP == CSR_PMPADDR2) = false by decide, show (CSR_SATP == CSR_PMPADDR3) = false by decide,
            show (CSR_SATP == CSR_PMPADDR4) = false by decide, show (CSR_SATP == CSR_PMPADDR5) = false by decide,
            show (CSR_SATP == CSR_PMPADDR6) = false by decide, show (CSR_SATP == CSR_PMPADDR7) = false by decide,
            show (CSR_SATP == CSR_SATP) = true by decide, Bool.false_eq_true, ↓reduceIte] at hM'
          have hB := hEdgeBnd 252 0#5 hEdge
          refine ⟨252, {
            idxLo := hB.1, idxHi := hB.2, priv := by rw [hM']; exact h.priv,
            halted := by rw [hM']; exact h.halted, mstatus := by rw [hM']; exact h.mstatus,
            pmp := by rw [hM']; exact h.pmp, rom := by rw [hM']; exact h.rom, pc := by rw [hM'],
            regs := rrMemRegsOk_step (v := 0#64) h.regs hEdge (fun _ => by rw [hM']; rfl) (fun _ => by rw [hM'])
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            archEq := hTlbStep.1, tlbOk := .inr rfl }⟩
        · -- idx ∈ {260, 303}: csrrw x0, mie, rs1 (irqAccess)
          have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
          have hIa : irqAccess m.irq.base = some { rd := 0#5, csr := CSR_MIE, writes := true, new := fun _ => readReg3 m.irq.base rs1 } := by
            unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; dsimp only [csrAccessOf]; rw [h.priv]
            simp only [show (PRIV_M == PRIV_M && (CSR_MIE == CSR_MIE || CSR_MIE == CSR_MIP)) = true by decide, ↓reduceIte]
          have hM' : m' = { m with irq := m.irq.access (m.lines i) { rd := 0#5, csr := CSR_MIE, writes := true, new := fun _ => readReg3 m.irq.base rs1 } } := by
            dsimp only [m']; unfold stepClint; rw [hStarts, hCa]; simp only [↓reduceIte]
            unfold stepIrq; rw [h.halted, hTaken]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hIa]
          have hBase' : m'.irq.base = { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (idx + 1) } := by
            rw [hM']; unfold IrqState.access; dsimp only; unfold writeReg3
            simp only [beq_self_eq_true, ↓reduceIte, hNextPc]
          have hB := hEdgeBnd (idx + 1) 0#5 hEdge
          refine ⟨idx + 1, {
            idxLo := hB.1, idxHi := hB.2, priv := by rw [hBase']; exact h.priv,
            halted := by rw [hBase']; exact h.halted, mstatus := by rw [hBase']; exact h.mstatus,
            pmp := by rw [hBase']; exact h.pmp, rom := by rw [hBase']; exact h.rom, pc := by rw [hBase'],
            regs := rrMemRegsOk_step (v := 0#64) h.regs hEdge (fun _ => by rw [hBase']; rfl) (fun _ => by rw [hBase'])
              (by rcases hMieIdx with rfl | rfl <;> omega) (by rcases hMieIdx with rfl | rfl <;> omega)
              (by rcases hMieIdx with rfl | rfl <;> omega) (by rcases hMieIdx with rfl | rfl <;> omega)
              (by rcases hMieIdx with rfl | rfl <;> omega) (by rcases hMieIdx with rfl | rfl <;> omega)
              (by rcases hMieIdx with rfl | rfl <;> omega) (by rcases hMieIdx with rfl | rfl <;> omega)
              (by rcases hMieIdx with rfl | rfl <;> omega) (by rcases hMieIdx with rfl | rfl <;> omega)
              (by rcases hMieIdx with rfl | rfl <;> omega) (by rcases hMieIdx with rfl | rfl <;> omega)
              (by rcases hMieIdx with rfl | rfl <;> omega) (by rcases hMieIdx with rfl | rfl <;> omega)
              (by rcases hMieIdx with rfl | rfl <;> omega) (by rcases hMieIdx with rfl | rfl <;> omega)
              (by rcases hMieIdx with rfl | rfl <;> omega) (by rcases hMieIdx with rfl | rfl <;> omega)
              (by rcases hMieIdx with rfl | rfl <;> omega) (by rcases hMieIdx with rfl | rfl <;> omega)
              (by rcases hMieIdx with rfl | rfl <;> omega) (by rcases hMieIdx with rfl | rfl <;> omega)
              (by rcases hMieIdx with rfl | rfl <;> omega) (by rcases hMieIdx with rfl | rfl <;> omega),
            archEq := hTlbStep.1,
            tlbOk := .inl (hTlbPres (by rcases hMieIdx with rfl | rfl <;> decide)
              (by rcases hMieIdx with rfl | rfl <;> decide) (by rw [hBase'])) }⟩
      | csrrs rd rs1 csr =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hInst
        rcases hInst with ⟨⟨hEdge, rfl⟩, hCsr⟩
        have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD]; rfl
        have hIa : irqAccess m.irq.base = none := by
          unfold irqAccess; rw [hFw]; dsimp only; rw [hD]; dsimp only [csrAccessOf]; rw [h.priv]
          have hNotIrq : (PRIV_M == PRIV_M && (csr == CSR_MIE || csr == CSR_MIP)) = false := by
            rcases hCsr with (rfl | rfl) | rfl <;> decide
          simp only [hNotIrq, Bool.false_eq_true, ↓reduceIte]
        have hM' := hStepNoClint hCa hIa; rw [hD] at hM'; unfold s3ExecBody at hM'; dsimp only at hM'
        have hLeg : (m.irq.base.privMode < csrPriv m.irq.base.mstatus csr ||
            (0#5 != 0#5 && csrReadOnly csr) || !csrExists csr) = false := by
          rcases hCsr with (rfl | rfl) | rfl <;> (rw [h.priv, privM_lt_false]; decide)
        rw [hLeg] at hM'; simp only [Bool.false_eq_true, bne_self_eq_false, ↓reduceIte, hNextPc] at hM'
        have hNsp := rrHandler_nonSpecial_instrs ⟨idx - 102, by have := h.idxLo; have := h.idxHi; omega⟩
        rw [show 102 + (idx - 102) = idx by have := h.idxLo; omega, hD] at hNsp; dsimp only at hNsp
        exact hMkRegStep (idx + 1) rd _ hEdge hM' (hNot251 (by simp)) hNot252
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
          (fun e => by subst e; exact absurd hNsp (by decide)) (fun e => by subst e; exact absurd hNsp (by decide))
      | mret => simp at hInst; exact absurd hInst hNe294
      | wfi => simp at hInst; exact absurd hInst hNe304
      | _ => cases hInst
    | _ => rw [hD] at hInst; cases hInst

private theorem rr_handler_tlb_refines (cfg : TlbConfig) (n : Nat) (smps : Nat → Sample)
    {satp0 : BitVec 64} {tlb0 : List HwTlbEntry} {idx : Nat} {m : ClintState} {mt : ClintTlbState}
    (h : RRHandlerInv cfg satp0 tlb0 idx m mt)
    (hMode : ∀ k, k < n → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) :
    (∀ k, k ≤ n → ClintArchEqModWalks (runClintTlb cfg k smps mt).clint (runClint k smps m)) ∧
    ((runClint n smps m).irq.base.privMode = PRIV_U →
      (runClintTlb cfg n smps mt).tlb = [] ∨
      ((runClint n smps m).irq.base.satp = satp0 ∧ (runClintTlb cfg n smps mt).tlb = tlb0)) := by
  induction n generalizing smps idx m mt with
  | zero =>
    refine ⟨fun k hk => by cases Nat.eq_zero_of_le_zero hk; exact h.archEq, ?_⟩
    intro hU; change m.irq.base.privMode = PRIV_U at hU; rw [h.priv] at hU; cases hU
  | succ n ih =>
    obtain ⟨hEq1, hMret, hWfi, hStay⟩ := rr_handler_step cfg (smps 0) h
    by_cases h294 : idx = 294
    · obtain ⟨hU, _, hTlb⟩ := hMret h294
      cases n with
      | zero =>
        refine ⟨?_, fun _ => hTlb⟩
        intro k hk
        cases k with
        | zero => exact h.archEq
        | succ k => cases Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk); exact hEq1
      | succ n =>
        have hM := (hMode 1 (by omega)).1
        change (stepClint (smps 0) m).irq.base.privMode = PRIV_M at hM
        rw [hU] at hM; cases hM
    · by_cases h304 : idx = 304
      · have hH := hWfi h304
        cases n with
        | zero =>
          refine ⟨?_, ?_⟩
          · intro k hk
            cases k with
            | zero => exact h.archEq
            | succ k => cases Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk); exact hEq1
          · intro hU
            subst h304
            have hD304 : decodeStage3 (rrRomWord 304) = .base .wfi := by decide +kernel
            have hPrivM : (stepClint (smps 0) m).irq.base.privMode = PRIV_M := by
              have hMie : m.irq.base.mstatus.getLsbD 3 = false := by rw [h.mstatus]; decide
              have hTaken := rr_taken_none_of_mie0 m h.priv hMie (m.lines (smps 0))
              have hStarts : m.starts (smps 0) = true := by unfold ClintState.starts; rw [h.halted, hTaken]; rfl
              have hBw : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } =
                  { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by unfold bumpWalk; rw [h.priv]; rfl
              have hGate := pmpGate_rrPcOf_of_active { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv h.pmp 304 (by decide)
              have hTrM : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } m.irq.base.pc 4 .exec = .ok (rrPcOf 304) := by
                unfold translateStage3
                have hC : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 }.privMode == PRIV_M ||
                    satpMode { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.satp == SATP_MODE_BARE) = true := by
                  simp [h.priv]
                simp only [hC, ↓reduceIte]; conv => lhs; arg 2; rw [h.pc]
                conv => lhs; arg 3; rw [h.pc]
                exact hGate
              have hDram := inDramRange_rrPcOf 304 (by decide)
              have hWord := h.rom 304 (by decide)
              have hFw : PhysProofISA.Stage3Irq.fetchWord m.irq.base = some (rrRomWord 304) := by
                unfold PhysProofISA.Stage3Irq.fetchWord; rw [hBw, hTrM]; dsimp only; rw [hDram]; simp [hWord]
              have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD304]; rfl
              have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD304]; rfl
              unfold stepClint; rw [hStarts, hCa]; simp only [↓reduceIte]
              have hIrq : stepIrq (m.lines (smps 0)) m.irq = { m.irq with base := stepStage3 m.irq.base } := by
                unfold stepIrq; rw [h.halted, hTaken]; dsimp only; rw [hIa]; rfl
              have hExec := stepStage3_eq_execBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 }
                (rrPcOf 304) (rrRomWord 304) h.halted hBw hTrM hDram hWord
              rw [hIrq, hExec, hD304]; unfold s3ExecBody; dsimp only
              have hWfiOk : wfiIllegal m.irq.base.privMode m.irq.base.mstatus = false := by
                unfold wfiIllegal; rw [h.priv]; rfl
              rw [hWfiOk]; simp [h.priv]
            change (stepClint (smps 0) m).irq.base.privMode = PRIV_U at hU
            rw [hPrivM] at hU; cases hU
        | succ n =>
          have hM := (hMode 1 (by omega)).2
          change (stepClint (smps 0) m).irq.base.halted = false at hM
          rw [hH] at hM; cases hM
      · obtain ⟨idx', hInv'⟩ := hStay h294 h304
        obtain ⟨hEqN, hTlbN⟩ := ih (fun k => smps (k + 1)) hInv' (fun k hk => hMode (k + 1) (Nat.succ_lt_succ hk))
        refine ⟨?_, hTlbN⟩
        intro k hk
        cases k with
        | zero => exact h.archEq
        | succ k => exact hEqN k (Nat.le_of_succ_le_succ hk)

/-- Confirms that the kernel's two `satp` writes (words `97` and `251`) in `bootStage3RoundRobinRom`
    are immediately followed by `sfence.vma x0, x0` (`0x12000073`) at words `98` (`0x188`) and
    `252` (`0x3F0`). -/
theorem roundRobinTlb_sfence_offsets_exact :
    bootStage3RoundRobinRom[97]? = some (encCsrrw 0#5 5#5 CSR_SATP) ∧
    bootStage3RoundRobinRom[98]? = some rrSfenceWord ∧
    bootStage3RoundRobinRom[251]? = some (encCsrrw 0#5 5#5 CSR_SATP) ∧
    bootStage3RoundRobinRom[252]? = some rrSfenceWord := by
  decide +kernel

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
  have hb := rr_boot_runs mem hRom r0 smps
  dsimp only at hb
  have hPrivBootEnd : (afterClint RR_BOOT_STEPS mem r0 smps).irq.base.privMode = PRIV_U := by
    unfold afterClint; exact hb.1
  have hSatpBootEnd : (afterClint RR_BOOT_STEPS mem r0 smps).irq.base.satp = SATP_DOMA := by
    unfold afterClint; exact hb.2.2.2.2.2.2.2.2.2.2.2.1
  have hTrBootEnd : (afterClint RR_BOOT_STEPS mem r0 smps).irq.base.trapped = false := by
    unfold afterClint; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hModeBoot : ∀ k, k < RR_BOOT_STEPS →
      (afterClint k mem r0 smps).irq.base.privMode = PRIV_M ∧
      (afterClint k mem r0 smps).irq.base.halted = false := by
    unfold afterClint; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMemBoot : ∀ k, k ≤ RR_BOOT_STEPS → ∀ a, inRRBootWritable a = false →
      (afterClint k mem r0 smps).irq.base.mem a = mem a := by
    unfold afterClint; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hTrFalse : ∀ k, k ≤ RR_BOOT_STEPS → (afterClint k mem r0 smps).irq.base.trapped = false := by
    intro k hk
    cases hT : (afterClint k mem r0 smps).irq.base.trapped
    · rfl
    · have hMono := runClint_trapped_mono (RR_BOOT_STEPS - k) (fun j => smps (k + j)) (afterClint k mem r0 smps) hT
      have hAdd : runClint (RR_BOOT_STEPS - k) (fun j => smps (k + j)) (afterClint k mem r0 smps) =
          afterClint RR_BOOT_STEPS mem r0 smps := by
        unfold afterClint; rw [← runClint_add, Nat.add_sub_of_le hk]
      rw [hAdd, hTrBootEnd] at hMono; cases hMono
  have hRomAt : ∀ k, k ≤ RR_BOOT_STEPS → RRRomLoaded (afterClint k mem r0 smps).irq.base.mem := by
    intro k hk i hi
    apply (readU32_congr_rr (n := mem) fun b hbLt => ?_).trans (hRom i hi)
    apply hMemBoot k hk
    have hLt : (rrPcOf i + BitVec.ofNat 64 b).toNat < 0x80001000 := by
      unfold rrPcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    cases hB : inRRBootWritable (rrPcOf i + BitVec.ofNat 64 b)
    · rfl
    · generalize hx : rrPcOf i + BitVec.ofNat 64 b = x at hLt hB
      unfold inRRBootWritable inPtPages PhysProofOS.PreemptStrict.inVaultFixed inMailbox inSchedMeta inCtxAll at hB
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat,
        STAGE3_VAULT_CANARY_ADDR, STAGE3_VAULT_K1_ADDR, STAGE3_VAULT_K2_ADDR] at hB
      rcases hB with (((⟨h1, _⟩ | ((h1 | ⟨h1, _⟩) | ⟨h1, _⟩)) | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩
      · omega
      · have := congrArg BitVec.toNat h1; simp only [BitVec.toNat_ofNat] at this; omega
      · omega
      · omega
      · omega
      · omega
      · omega
  -- Stage 1: induction over prefix 0..61 until first hit of pc = rrPcOf 62
  let Pre62 (k : Nat) : Prop :=
    let m := afterClint k mem r0 smps
    let mt := afterClintTlb cfg k mem r0 smps initTlb
    m.irq.base.privMode = PRIV_M ∧ m.irq.base.halted = false ∧
    m.irq.base.mstatus = 0x0000000A00001800#64 ∧ m.irq.base.mtvec = 0#64 ∧
    m.irq.base.pmpcfg0 = 0#64 ∧ m.irq.base.satp = 0#64 ∧
    (m.irq.base.pmpaddr0 = 0#64 ∧ m.irq.base.pmpaddr1 = 0#64 ∧
     m.irq.base.pmpaddr2 = 0#64 ∧ m.irq.base.pmpaddr3 = 0#64 ∧
     m.irq.base.pmpaddr4 = 0#64 ∧ m.irq.base.pmpaddr5 = 0#64 ∧
     m.irq.base.pmpaddr6 = 0#64 ∧ m.irq.base.pmpaddr7 = 0#64) ∧
    ClintArchEqModWalks mt.clint m ∧
    ∃ idx, idx ≤ 62 ∧ m.irq.base.pc = rrPcOf idx
  have hPreStep : ∀ k, k ≤ RR_BOOT_STEPS →
      (∀ j, j ≤ k → Pre62 j ∧ (j < k → (afterClint j mem r0 smps).irq.base.pc ≠ rrPcOf 62)) ∨
      ∃ k62, k62 ≤ k ∧ (afterClint k62 mem r0 smps).irq.base.pc = rrPcOf 62 ∧
        Pre62 k62 ∧
        (∀ j, j ≤ k62 → ClintArchEqModWalks (afterClintTlb cfg j mem r0 smps initTlb).clint (afterClint j mem r0 smps)) := by
    intro k hk
    induction k with
    | zero =>
      left; intro j hj; cases Nat.eq_zero_of_le_zero hj
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        clintArchEq_refl _, ⟨0, by decide, rfl⟩⟩, fun h => by omega⟩
    | succ k ih =>
      rcases ih (by omega) with hAll | ⟨k62, hk62, hpc62, hp62, hEq62⟩
      · obtain ⟨⟨hPriv, hHalt, hMs, hMv, hCfg, hSatp, ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩, hEq, idx, hIdxLe, hPc⟩, _⟩ := hAll k (Nat.le_refl _)
        by_cases hIs62 : idx = 62
        · right; subst hIs62
          exact ⟨k, by omega, hPc,
            ⟨hPriv, hHalt, hMs, hMv, hCfg, hSatp, ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩, hEq, ⟨62, Nat.le_refl _, hPc⟩⟩,
            fun j hj => (hAll j hj).1.2.2.2.2.2.2.2.1⟩
        · left
          have hIdxLt : idx < 62 := by omega
          have hNe62 : (afterClint k mem r0 smps).irq.base.pc ≠ rrPcOf 62 := by
            rw [hPc]; intro hE; exact hIs62 (rrPcOf_inj (by omega) (by decide) hE)
          have hNextM : afterClint (k + 1) mem r0 smps = stepClint (smps k) (afterClint k mem r0 smps) := by
            unfold afterClint; rw [runClint_add]; rfl
          have hNextT : afterClintTlb cfg (k + 1) mem r0 smps initTlb =
              stepClintTlb cfg (smps k) (afterClintTlb cfg k mem r0 smps initTlb) := by
            rw [afterClintTlb_add]; rfl
          have hSt := rrPre62_step (smps k) (afterClint k mem r0 smps) idx hIdxLt hPriv hHalt hMs hMv hCfg hSatp
            hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7
            (hRomAt k (by omega)) hPc (by rw [← hNextM]; exact hTrFalse (k + 1) hk)
          have hTlb := rr_mmode_step_tlb cfg (smps k) (afterClintTlb cfg k mem r0 smps initTlb)
            (afterClint k mem r0 smps) idx (by omega) hEq hPriv (by rw [hMs]; decide) (by rw [hMs]; decide)
            hHalt (hRomAt k (by omega)) hPc (.inl hCfg)
          intro j hj
          by_cases hEqJ : j = k + 1
          · subst hEqJ
            exact ⟨⟨by rw [hNextM]; exact hSt.1, by rw [hNextM]; exact hSt.2.1,
              by rw [hNextM]; exact hSt.2.2.1, by rw [hNextM]; exact hSt.2.2.2.1,
              by rw [hNextM]; exact hSt.2.2.2.2.1, by rw [hNextM]; exact hSt.2.2.2.2.2.1,
              by rw [hNextM]; exact hSt.2.2.2.2.2.2.1,
              by rw [hNextT, hNextM]; exact hTlb.1,
              by rw [hNextM]; exact hSt.2.2.2.2.2.2.2⟩, fun h => by omega⟩
          · have hjLe : j ≤ k := by omega
            refine ⟨(hAll j hjLe).1, fun _ => ?_⟩
            by_cases hjk : j = k
            · subst hjk; exact hNe62
            · exact (hAll j hjLe).2 (by omega)
      · right; exact ⟨k62, by omega, hpc62, hp62, hEq62⟩
  -- `k62` MUST exist (at RR_BOOT_STEPS, satp = SATP_DOMA ≠ 0!)
  obtain ⟨k62, hk62Le, hPc62, ⟨hPriv62, hHalt62, hMs62, hMv62, hCfg62, hSatp62, ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩, hEq62, _⟩, hEqPre⟩ :
      ∃ k62, k62 ≤ RR_BOOT_STEPS ∧ (afterClint k62 mem r0 smps).irq.base.pc = rrPcOf 62 ∧
        Pre62 k62 ∧
        (∀ j, j ≤ k62 → ClintArchEqModWalks (afterClintTlb cfg j mem r0 smps initTlb).clint (afterClint j mem r0 smps)) := by
    rcases hPreStep RR_BOOT_STEPS (Nat.le_refl _) with hAll | hEx
    · have hSatpEnd := (hAll RR_BOOT_STEPS (Nat.le_refl _)).1.2.2.2.2.2.1
      rw [hSatpBootEnd] at hSatpEnd
      exact absurd hSatpEnd (by decide)
    · exact hEx
  -- Stage 2: 40 straight-line setup steps `62..101 -> 253` (flushes TLB at word 98!)
  have hm62 : boot62Init.Matches (afterClint k62 mem r0 smps) :=
    ⟨hPriv62, hHalt62, hRomAt k62 hk62Le, hPc62,
     (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
     hMs62, hMv62, hSatp62, hCfg62, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
  obtain ⟨hm253, hEqMid, hTlb253⟩ := boot62Run_sound cfg 40 (fun j => smps (k62 + j)) hm62 boot62Run_40 hEq62 (fun h => by cases h)
  have hTlb253Nil : (afterClintTlb cfg (k62 + 40) mem r0 smps initTlb).tlb = [] := by
    rw [afterClintTlb_add]; exact hTlb253 rfl
  have hk253Le : k62 + 40 ≤ RR_BOOT_STEPS := by
    apply Classical.byContradiction
    intro hGt
    have hSub : RR_BOOT_STEPS - k62 < 40 := by omega
    have hRun : ∀ n, n < 40 → ∃ s, boot62Run n boot62Init = some s ∧
        (s.Matches (runClint n (fun j => smps (k62 + j)) (afterClint k62 mem r0 smps))) := by
      intro n hn
      have hSplit : boot62Run 40 boot62Init = (boot62Run n boot62Init).bind (boot62Run (40 - n)) := by
        clear hm62 hm253 hEqMid hTlb253 hTlb253Nil hGt hSub
        have hAdd : ∀ a b s, boot62Run (a + b) s = (boot62Run a s).bind (boot62Run b) := by
          intro a; induction a with
          | zero => intro b s; simp only [Nat.zero_add]; rfl
          | succ a ih =>
            intro b s; rw [Nat.succ_add]; unfold boot62Run
            cases boot62Step s with
            | none => rfl
            | some s1 => exact ih b s1
        rw [← hAdd n (40 - n), Nat.add_sub_of_le (by omega)]
      have h40 := boot62Run_40
      rw [hSplit] at h40
      cases hr : boot62Run n boot62Init with
      | none => rw [hr] at h40; cases h40
      | some s =>
        exact ⟨s, rfl, (boot62Run_sound cfg n (fun j => smps (k62 + j)) hm62 hr hEq62 (fun h => by cases h)).1⟩
    obtain ⟨s, _, hms⟩ := hRun (RR_BOOT_STEPS - k62) hSub
    have hPrivEnd : (afterClint RR_BOOT_STEPS mem r0 smps).irq.base.privMode = PRIV_M := by
      have hAdd : runClint (RR_BOOT_STEPS - k62) (fun j => smps (k62 + j)) (afterClint k62 mem r0 smps) =
          afterClint RR_BOOT_STEPS mem r0 smps := by
        unfold afterClint; rw [← runClint_add, Nat.add_sub_of_le hk62Le]
      rw [← hAdd]; exact hms.1
    rw [hPrivBootEnd] at hPrivEnd; cases hPrivEnd
  -- Stage 3: boot tail `253..294` via `rr_handler_tlb_refines`
  have hM253Eq : runClint 40 (fun j => smps (k62 + j)) (afterClint k62 mem r0 smps) =
      afterClint (k62 + 40) mem r0 smps := by unfold afterClint; rw [← runClint_add]
  have hT253Eq : runClintTlb cfg 40 (fun j => smps (k62 + j)) (afterClintTlb cfg k62 mem r0 smps initTlb) =
      afterClintTlb cfg (k62 + 40) mem r0 smps initTlb := by rw [← afterClintTlb_add]
  rw [hM253Eq] at hm253
  have hInv253 : RRHandlerInv cfg SATP_DOMA [] 253
      (afterClint (k62 + 40) mem r0 smps) (afterClintTlb cfg (k62 + 40) mem r0 smps initTlb) := by
    rcases hm253 with ⟨hP, hH, hR, hPc, _, _, hT6, hMs, _, _, hCfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
    refine {
      idxLo := by decide, idxHi := by decide, priv := hP, halted := hH, mstatus := hMs,
      pmp := ⟨hCfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩, rom := hR, pc := hPc,
      regs := ⟨by omega, by omega, by omega, fun _ => .inl (hT6 rfl),
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩,
      archEq := by rw [← hT253Eq, ← hM253Eq]; exact hEqMid 40 (Nat.le_refl _),
      tlbOk := .inl (.inl hTlb253Nil) }
  obtain ⟨hEqTail, hTlbTail⟩ := rr_handler_tlb_refines cfg (RR_BOOT_STEPS - (k62 + 40))
    (fun j => smps (k62 + 40 + j)) hInv253 (fun j hj => by
      have hAdd : runClint j (fun i => smps (k62 + 40 + i)) (afterClint (k62 + 40) mem r0 smps) =
          afterClint (k62 + 40 + j) mem r0 smps := by unfold afterClint; rw [← runClint_add]
      rw [hAdd]; exact hModeBoot (k62 + 40 + j) (by omega))
  refine ⟨?_, ?_⟩
  · intro k hk
    by_cases h1 : k ≤ k62
    · exact hEqPre k h1
    · by_cases h2 : k ≤ k62 + 40
      · have hE := hEqMid (k - k62) (by omega)
        have hM : runClint (k - k62) (fun j => smps (k62 + j)) (afterClint k62 mem r0 smps) =
            afterClint k mem r0 smps := by unfold afterClint; rw [← runClint_add, Nat.add_sub_of_le (by omega)]
        have hT : runClintTlb cfg (k - k62) (fun j => smps (k62 + j)) (afterClintTlb cfg k62 mem r0 smps initTlb) =
            afterClintTlb cfg k mem r0 smps initTlb := by rw [← afterClintTlb_add, Nat.add_sub_of_le (by omega)]
        rwa [hM, hT] at hE
      · have hE := hEqTail (k - (k62 + 40)) (by omega)
        have hM : runClint (k - (k62 + 40)) (fun j => smps (k62 + 40 + j)) (afterClint (k62 + 40) mem r0 smps) =
            afterClint k mem r0 smps := by unfold afterClint; rw [← runClint_add, Nat.add_sub_of_le (by omega)]
        have hT : runClintTlb cfg (k - (k62 + 40)) (fun j => smps (k62 + 40 + j)) (afterClintTlb cfg (k62 + 40) mem r0 smps initTlb) =
            afterClintTlb cfg k mem r0 smps initTlb := by rw [← afterClintTlb_add, Nat.add_sub_of_le (by omega)]
        rwa [hM, hT] at hE
  · have hM : runClint (RR_BOOT_STEPS - (k62 + 40)) (fun j => smps (k62 + 40 + j)) (afterClint (k62 + 40) mem r0 smps) =
        afterClint RR_BOOT_STEPS mem r0 smps := by unfold afterClint; rw [← runClint_add, Nat.add_sub_of_le hk253Le]
    have hT : runClintTlb cfg (RR_BOOT_STEPS - (k62 + 40)) (fun j => smps (k62 + 40 + j)) (afterClintTlb cfg (k62 + 40) mem r0 smps initTlb) =
        afterClintTlb cfg RR_BOOT_STEPS mem r0 smps initTlb := by rw [← afterClintTlb_add, Nat.add_sub_of_le hk253Le]
    rw [hM, hT] at hTlbTail
    rcases hTlbTail hPrivBootEnd with hNil | ⟨_, hNil⟩ <;> exact hNil

private inductive RRPhaseTlb (cfg : TlbConfig) (mem : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (initTlb : List HwTlbEntry) (k : Nat) : Prop where
  | user (d : Dom)
      (hu : RRUserState d (afterClint k mem r0 smps))
      (hEq : ClintArchEqModWalks (afterClintTlb cfg k mem r0 smps initTlb).clint (afterClint k mem r0 smps))
      (hCoh : tlbCoherent3 cfg (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base
        (afterClintTlb cfg k mem r0 smps initTlb).tlb)
  | kernel (d : Dom) (j n : Nat) (kind : RROutcomeKind)
      (ht : RRTrapState d (afterClint j mem r0 smps))
      (ho : RROutcome d (afterClint j mem r0 smps) n (fun i => smps (j + i)) kind)
      (h1 : j ≤ k) (h2 : k < j + n)
      (hEqAll : ∀ i, i ≤ n →
        ClintArchEqModWalks (afterClintTlb cfg (j + i) mem r0 smps initTlb).clint (afterClint (j + i) mem r0 smps))
      (hTlbEnd : (afterClint (j + n) mem r0 smps).irq.base.privMode = PRIV_U →
        tlbCoherent3 cfg (afterClintTlb cfg (j + n) mem r0 smps initTlb).clint.irq.base
          (afterClintTlb cfg (j + n) mem r0 smps initTlb).tlb)
      (hEnd : match kind with
        | .retSame _ _ => RRUserState d (afterClint (j + n) mem r0 smps)
        | .switchOther _ => RRUserState d.other (afterClint (j + n) mem r0 smps)
        | .haltBoth _ => RRHalted (afterClint (j + n) mem r0 smps))
  | halted
      (hh : RRHalted (afterClint k mem r0 smps))
      (hEq : ClintArchEqModWalks (afterClintTlb cfg k mem r0 smps initTlb).clint (afterClint k mem r0 smps))

private theorem RRPhaseTlb.step {cfg : TlbConfig} {mem : BitVec 64 → BitVec 8}
    {r0 : BitVec 5 → BitVec 64} {smps : Nat → Sample} {initTlb : List HwTlbEntry} {k : Nat}
    (hp : RRPhaseTlb cfg mem r0 smps initTlb k) :
    RRPhaseTlb cfg mem r0 smps initTlb (k + 1) := by
  cases hp with
  | user d hu hEq hCoh =>
    have hNextM : afterClint (k + 1) mem r0 smps = stepClint (smps k) (afterClint k mem r0 smps) := by
      unfold afterClint; rw [runClint_add]; rfl
    have hNextT : afterClintTlb cfg (k + 1) mem r0 smps initTlb =
        stepClintTlb cfg (smps k) (afterClintTlb cfg k mem r0 smps initTlb) := by
      rw [afterClintTlb_add]; rfl
    have hEq1 : ClintArchEqModWalks (afterClintTlb cfg (k + 1) mem r0 smps initTlb).clint
        (afterClint (k + 1) mem r0 smps) := by
      rw [hNextT, hNextM]
      exact clintArchEq_trans (stepClintTlb_refines_stepClint_of_coherent cfg (smps k) _ hCoh)
        (stepClint_archEqModWalks (smps k) hEq)
    have hStepArch : ClintArchEqModWalks (stepClint (smps k) (afterClintTlb cfg k mem r0 smps initTlb).clint)
        (afterClint (k + 1) mem r0 smps) := by
      rw [hNextM]; exact stepClint_archEqModWalks (smps k) hEq
    have hKerOk1 : ∀ (hk1 : RRKernelOk d (afterClint (k + 1) mem r0 smps)),
        tlbCoherent3 cfg (afterClintTlb cfg (k + 1) mem r0 smps initTlb).clint.irq.base
          (afterClintTlb cfg (k + 1) mem r0 smps initTlb).tlb := by
      intro hk1
      rw [hNextT]
      have hSatp1 : (stepClint (smps k) (afterClintTlb cfg k mem r0 smps initTlb).clint).irq.base.satp =
          (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.satp := by
        rw [clintArchEq_satp hStepArch, hk1.satp, clintArchEq_satp hEq, hu.satp]
      have hWalkEq : ∀ va, isCanonicalSv39 va = true →
          sv39WalkCore (stepClint (smps k) (afterClintTlb cfg k mem r0 smps initTlb).clint).irq.base.mem
            (stepClint (smps k) (afterClintTlb cfg k mem r0 smps initTlb).clint).irq.base.satp va
            (fun a => pmpAllow8Range (stepClint (smps k) (afterClintTlb cfg k mem r0 smps initTlb).clint).irq.base PRIV_S a 8 PMP_R && inDramRange a 8) (fun _ => true) =
          sv39WalkCore (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.mem
            (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base.satp va
            (fun a => pmpAllow8Range (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base PRIV_S a 8 PMP_R && inDramRange a 8) (fun _ => true) := by
        intro va hCan
        have hPmp0 : stage3PmpActive (afterClintTlb cfg k mem r0 smps initTlb).clint.irq.base := by
          have hW := clintArchEq_with hEq; rw [hW] at hu; exact hu.pmp
        have hPmp1 : stage3PmpActive (stepClint (smps k) (afterClintTlb cfg k mem r0 smps initTlb).clint).irq.base := by
          have hW := clintArchEq_with hStepArch; rw [hW] at hk1; exact hk1.pmp
        exact sv39WalkCore_eq_of_cleanPt (d := d)
          ((clintArchEq_satp hStepArch).trans hk1.satp) ((clintArchEq_satp hEq).trans hu.satp)
          hPmp1 hPmp0
          (fun a ha => (congrFun (clintArchEq_mem hStepArch) a).trans (hk1.pt a ha))
          (fun a ha => (congrFun (clintArchEq_mem hEq) a).trans (hu.pt a ha)) va
      exact stepClintTlb_preserves_coherent cfg (smps k) _ hCoh hSatp1 hWalkEq
    rcases (rr_stepUser hu (smps k)).1 with hu' | ht'
    · rw [← hNextM] at hu'
      exact .user d hu' hEq1 (hKerOk1 hu'.toRRKernelOk)
    · rw [← hNextM] at ht'
      have hCohTrap := hKerOk1 ht'.toRRKernelOk
      obtain ⟨n, kind, ho, hPost, _⟩ := rr_trap_handles ht' (fun i => smps (k + 1 + i))
      have hInv102 : RRHandlerInv cfg d.satp (afterClintTlb cfg (k + 1) mem r0 smps initTlb).tlb 102
          (afterClint (k + 1) mem r0 smps) (afterClintTlb cfg (k + 1) mem r0 smps initTlb) := {
        idxLo := by decide, idxHi := by decide, priv := ht'.priv, halted := ht'.running.1,
        mstatus := ht'.mstatus, pmp := ht'.pmp, rom := ht'.rom, pc := ht'.pc,
        regs := ⟨by omega, by omega, by omega, by omega, by omega, by omega,
          fun _ => by rw [ht'.curDom]; cases d <;> simp [domCode],
          by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
        archEq := hEq1, tlbOk := .inl (.inr ⟨ht'.satp, rfl⟩) }
      obtain ⟨hEqH, hTlbH⟩ := rr_handler_tlb_refines cfg n (fun i => smps (k + 1 + i)) hInv102 ho.mode
      have hEqAll : ∀ i, i ≤ n →
          ClintArchEqModWalks (afterClintTlb cfg (k + 1 + i) mem r0 smps initTlb).clint
            (afterClint (k + 1 + i) mem r0 smps) := by
        intro i hi
        have hM : runClint i (fun j => smps (k + 1 + j)) (afterClint (k + 1) mem r0 smps) =
            afterClint (k + 1 + i) mem r0 smps := by unfold afterClint; rw [← runClint_add]
        have hT : runClintTlb cfg i (fun j => smps (k + 1 + j)) (afterClintTlb cfg (k + 1) mem r0 smps initTlb) =
            afterClintTlb cfg (k + 1 + i) mem r0 smps initTlb := by rw [← afterClintTlb_add]
        rw [← hM, ← hT]; exact hEqH i hi
      have hAddN : runClint n (fun i => smps (k + 1 + i)) (afterClint (k + 1) mem r0 smps) =
          afterClint (k + 1 + n) mem r0 smps := by unfold afterClint; rw [← runClint_add]
      have hTlbAddN : runClintTlb cfg n (fun i => smps (k + 1 + i)) (afterClintTlb cfg (k + 1) mem r0 smps initTlb) =
          afterClintTlb cfg (k + 1 + n) mem r0 smps initTlb := by rw [← afterClintTlb_add]
      rw [hAddN, hTlbAddN] at hTlbH
      cases kind with
      | retSame r u =>
        rw [hAddN] at hPost
        refine .kernel d (k + 1) n (.retSame r u) ht' ho (Nat.le_refl _) (Nat.lt_add_of_pos_right ho.pos) hEqAll ?_ hPost
        intro hU
        rcases hTlbH hU with hNil | ⟨_, hTlbEq⟩
        · rw [hNil]; intro _ _ he; cases he
        · rw [hTlbEq]
          have hEqN := hEqAll n (Nat.le_refl _)
          have hPmp0 : stage3PmpActive (afterClintTlb cfg (k + 1) mem r0 smps initTlb).clint.irq.base := by
            have hW := clintArchEq_with hEq1; rw [hW] at ht'; exact ht'.pmp
          have hPmpN : stage3PmpActive (afterClintTlb cfg (k + 1 + n) mem r0 smps initTlb).clint.irq.base := by
            have hW := clintArchEq_with hEqN; rw [hW] at hPost; exact hPost.pmp
          exact tlbCoherent3_transport_rr (d := d) hCohTrap
            ((clintArchEq_satp hEq1).trans ht'.satp) ((clintArchEq_satp hEqN).trans hPost.satp)
            hPmp0 hPmpN
            (fun a ha => (congrFun (clintArchEq_mem hEq1) a).trans (ht'.pt a ha))
            (fun a ha => (congrFun (clintArchEq_mem hEqN) a).trans (hPost.pt a ha))
      | switchOther p =>
        rw [hAddN] at hPost
        refine .kernel d (k + 1) n (.switchOther p) ht' ho (Nat.le_refl _) (Nat.lt_add_of_pos_right ho.pos) hEqAll ?_ hPost.1
        intro hU
        rcases hTlbH hU with hNil | ⟨hSatpEq, _⟩
        · rw [hNil]; intro _ _ he; cases he
        · have hNe : d.other.satp ≠ d.satp := by cases d <;> decide
          exact absurd (hPost.1.satp.symm.trans hSatpEq) hNe
      | haltBoth ce =>
        rw [hAddN] at hPost
        refine .kernel d (k + 1) n (.haltBoth ce) ht' ho (Nat.le_refl _) (Nat.lt_add_of_pos_right ho.pos) hEqAll ?_ hPost
        intro hU
        rw [hPost.priv] at hU; cases hU
  | kernel d j n kind ht ho h1 h2 hEqAll hTlbEnd hEnd =>
    by_cases hlt : k + 1 < j + n
    · exact .kernel d j n kind ht ho (Nat.le_succ_of_le h1) hlt hEqAll hTlbEnd hEnd
    · have heq : k + 1 = j + n := by omega
      rw [heq]
      cases kind with
      | retSame _ _ => exact .user d hEnd (hEqAll n (Nat.le_refl _)) (hTlbEnd hEnd.priv)
      | switchOther _ => exact .user d.other hEnd (hEqAll n (Nat.le_refl _)) (hTlbEnd hEnd.priv)
      | haltBoth _ => exact .halted hEnd (hEqAll n (Nat.le_refl _))
  | halted hh hEq =>
    have hNextM : afterClint (k + 1) mem r0 smps = afterClint k mem r0 smps := by
      unfold afterClint; rw [runClint_add]
      change stepClint (smps k) (afterClint k mem r0 smps) = _
      unfold stepClint ClintState.starts
      have hH := hh.halted; have hMie := hh.mie
      simp only [hH, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold stepIrq IrqState.pending
      simp [hH, hMie]; rfl
    have hNextT : afterClintTlb cfg (k + 1) mem r0 smps initTlb = afterClintTlb cfg k mem r0 smps initTlb := by
      rw [afterClintTlb_add]
      exact stepClintTlb_halted_mie0 cfg (smps k) _ ((clintArchEq_halted hEq).trans hh.halted)
        ((clintArchEq_mie hEq).trans hh.mie)
    exact .halted (by rw [hNextM]; exact hh) (by rw [hNextT, hNextM]; exact hEq)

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
  have hBoot := roundRobinTlb_boot_refines cfg mem hRom r0 smps initTlb
  by_cases hLt : k < RR_BOOT_STEPS
  · have hEq := hBoot.1 k (Nat.le_of_lt hLt)
    refine ⟨hEq, fun hNe => ?_⟩
    have hPrivM := (rr_boot_runs mem hRom r0 smps).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k hLt
    exact absurd ((clintArchEq_priv hEq).trans hPrivM.1) hNe
  · have hGe : RR_BOOT_STEPS ≤ k := Nat.le_of_not_lt hLt
    have hPhase : RRPhaseTlb cfg mem r0 smps initTlb k := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hGe
      clear hLt hGe
      induction n with
      | zero =>
        exact .user .A (rr_boot_userA mem hRom r0 smps).1 (hBoot.1 RR_BOOT_STEPS (Nat.le_refl _))
          (by simp only [Nat.add_zero]; rw [hBoot.2]; intro _ _ he; cases he)
      | succ n ih => exact ih.step
    cases hPhase with
    | user d _ hEq hCoh => exact ⟨hEq, fun _ => hCoh⟩
    | kernel d j n kind _ ho h1 h2 hEqAll _ _ =>
      have hEq : ClintArchEqModWalks (afterClintTlb cfg k mem r0 smps initTlb).clint (afterClint k mem r0 smps) := by
        have := hEqAll (k - j) (by omega)
        rwa [Nat.add_sub_of_le h1] at this
      refine ⟨hEq, fun hNe => ?_⟩
      have hM := (ho.mode (k - j) (by omega)).1
      have hAdd : runClint (k - j) (fun i => smps (j + i)) (afterClint j mem r0 smps) =
          afterClint k mem r0 smps := by unfold afterClint; rw [← runClint_add, Nat.add_sub_of_le h1]
      rw [hAdd] at hM
      exact absurd ((clintArchEq_priv hEq).trans hM) hNe
    | halted hh hEq =>
      exact ⟨hEq, fun hNe => absurd ((clintArchEq_priv hEq).trans hh.priv) hNe⟩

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
  have hRefK := (roundRobinTlb_refines_clint cfg mem hRom r0 smps initTlb k).1
  have hInt := roundRobin_integrity mem hRom r0 smps k
  refine ⟨fun a ha => by rw [clintArchEq_mem hRefK]; exact hInt.1 a ha,
    fun hk => by
      have h2 := hInt.2.1 hk
      rw [clintArchEq_mem hRefK]; exact h2,
    fun d j0 hle hU0 hNo => ?_⟩
  have hRefJ0 := (roundRobinTlb_refines_clint cfg mem hRom r0 smps initTlb j0).1
  have hU0' : RRUserState d (afterClint j0 mem r0 smps) :=
    rrUserState_of_clintArchEq (clintArchEq_symm hRefJ0) hU0
  have hNo' : ∀ i, j0 ≤ i → i < k → ¬ RRRunning d.other (afterClint i mem r0 smps) := fun i hi1 hi2 hr =>
    hNo i hi1 hi2 ((rrRunning_iff_of_clintArchEq (roundRobinTlb_refines_clint cfg mem hRom r0 smps initTlb i).1).mpr hr)
  have h3 := hInt.2.2 d j0 hle hU0' hNo'
  refine ⟨fun a ha => by rw [clintArchEq_mem hRefK, clintArchEq_mem hRefJ0]; exact h3.1 a ha,
    fun hB hBdy a ha => by
      rw [clintArchEq_mem hRefK, clintArchEq_mem hRefJ0]
      rw [clintArchEq_priv hRefK, clintArchEq_halted hRefK] at hBdy
      exact h3.2 hB hBdy a ha⟩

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
  have hRefK := (roundRobinTlb_refines_clint cfg mem hRom r0 smps initTlb k).1
  have hRefK' := roundRobinTlb_refines_clint cfg mem hRom r0 smps initTlb k'
  have hRun' := (rrRunning_iff_of_clintArchEq hRefK).mp hRun
  have hNext' := (rrRunning_iff_of_clintArchEq hRefK'.1).mp hNext
  have hTick' : BitVec.ult (smps k).tick (afterClint k mem r0 smps).mtimecmp = false := by
    rwa [← clintArchEq_mtimecmp hRefK]
  have hFirst' : ∀ i, k < i → i < k' → ¬ RRRunning d (afterClint i mem r0 smps) := fun i hi1 hi2 hr =>
    hFirst i hi1 hi2 ((rrRunning_iff_of_clintArchEq (roundRobinTlb_refines_clint cfg mem hRom r0 smps initTlb i).1).mpr hr)
  obtain ⟨hU', hPc', hRegs', hMsc', hOwn', hMb'⟩ :=
    roundRobin_context_preserved hRom r0 smps d hk hRun' hTick' hlt hNext' hFirst'
  have hCoh : tlbCoherent3 cfg (afterClintTlb cfg k' mem r0 smps initTlb).clint.irq.base
      (afterClintTlb cfg k' mem r0 smps initTlb).tlb :=
    hRefK'.2 (by rw [hNext.1]; decide)
  exact ⟨rrUserState_of_clintArchEq hRefK'.1 hU', hCoh,
    by rw [clintArchEq_pc hRefK'.1, clintArchEq_pc hRefK]; exact hPc',
    fun r => by rw [clintArchEq_regs hRefK'.1, clintArchEq_regs hRefK]; exact hRegs' r,
    by rw [clintArchEq_mscratch hRefK'.1]; exact hMsc',
    fun a ha => by rw [clintArchEq_mem hRefK'.1, clintArchEq_mem hRefK]; exact hOwn' a ha,
    fun hA a ha => by rw [clintArchEq_mem hRefK'.1, clintArchEq_mem hRefK]; exact hMb' hA a ha⟩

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
  have hRefK := (roundRobinTlb_refines_clint cfg mem hRom r0 smps initTlb k).1
  have hRef1 := (roundRobinTlb_refines_clint cfg mem hRom r0 smps initTlb (k + 1)).1
  have hB' := (rrRunning_iff_of_clintArchEq hRefK).mp hB
  have hTrap' : (afterClint (k + 1) mem r0 smps).irq.base.privMode = PRIV_M := by
    rw [← clintArchEq_priv hRef1]; exact hTrap
  have hEc' : (afterClint (k + 1) mem r0 smps).irq.base.mcause = CAUSE_ECALL_U := by
    rw [← clintArchEq_mcause hRef1]; exact hEc
  have hA7' : (afterClint (k + 1) mem r0 smps).irq.base.regs 17#5 = SYS_IPC_VERIFY_MAC := by
    rw [← clintArchEq_regs hRef1]; exact hA7
  obtain ⟨n, hPos, hBnd, hRunN, hMbN, hGe, hLt⟩ :=
    roundRobin_strict_authenticity_at hRom r0 smps k hB' hTrap' hEc' hA7'
  have hRefN := (roundRobinTlb_refines_clint cfg mem hRom r0 smps initTlb (k + 1 + n)).1
  dsimp only
  refine ⟨n, hPos, hBnd, (rrRunning_iff_of_clintArchEq hRefN).mpr hRunN, ?_, ?_, ?_⟩
  · intro a ha; rw [clintArchEq_mem hRefN, clintArchEq_mem hRef1]; exact hMbN a ha
  · intro hF
    rw [clintArchEq_mem hRef1, clintArchEq_regs hRef1] at hF
    have hR := hGe hF
    rw [clintArchEq_regs hRefN, clintArchEq_uartTx hRefN, clintArchEq_uartTx hRef1]; exact hR
  · intro hT
    rw [clintArchEq_mem hRef1, clintArchEq_regs hRef1] at hT ⊢
    have hR := hLt hT
    rw [clintArchEq_regs hRefN, clintArchEq_uartTx hRefN, clintArchEq_uartTx hRef1]; exact hR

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
  obtain ⟨jB, hGt, hLe, hUb, armB, hArmLt, hCmp⟩ := roundRobin_a_loops_b_still_runs hRom r0 hS
  have hRef := roundRobinTlb_refines_clint cfg mem hRom r0 smps initTlb jB
  have hUb' := rrUserState_of_clintArchEq hRef.1 hUb
  exact ⟨jB, hGt, hLe, hUb', hRef.2 (by rw [hUb'.priv]; decide),
    ⟨armB, hArmLt, (clintArchEq_mtimecmp hRef.1).trans hCmp⟩⟩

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
  have hRefB := (roundRobinTlb_refines_clint cfg mem hRom r0 smps initTlb jB).1
  have hUb' := rrUserState_of_clintArchEq (clintArchEq_symm hRefB) hUb
  have hCmp' : (afterClint jB mem r0 smps).mtimecmp = (smps armB).tick + RR_QUANTUM :=
    (clintArchEq_mtimecmp hRefB).symm.trans hCmp
  have hExA0' : readU64 (afterClint jB mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 := by
    rw [← clintArchEq_mem hRefB]; exact hExA0
  obtain ⟨jA, hGt, hLe, hUa, armA, hArmLt, hCmpA⟩ :=
    roundRobin_b_loops_a_still_runs r0 hS hUb' hCmp' hExA0' hBound
  have hRefA := roundRobinTlb_refines_clint cfg mem hRom r0 smps initTlb jA
  have hUa' := rrUserState_of_clintArchEq hRefA.1 hUa
  exact ⟨jA, hGt, hLe, hUa', hRefA.2 (by rw [hUa'.priv]; decide),
    ⟨armA, hArmLt, (clintArchEq_mtimecmp hRefA.1).trans hCmpA⟩⟩

/-! ### Section 4: Timer-Assumption-Free Confidentiality & Equal Progress on `stepClintTlb` -/

private theorem execTlb_iff (cfg : TlbConfig) (d : Dom) {mem : BitVec 64 → BitVec 8}
    (hRom : RRRomLoaded mem) (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample)
    (initTlb : List HwTlbEntry) (t : Nat) :
    ExecTlb cfg d mem r0 smps initTlb t ↔ Exec d mem r0 smps t := by
  have hRef := (roundRobinTlb_refines_clint cfg mem hRom r0 smps initTlb t).1
  unfold ExecTlb Exec RRRunningTlb
  rw [rrRunning_iff_of_clintArchEq hRef, clintArchEq_mtimecmp hRef]

private theorem instructionsTlb_iff (cfg : TlbConfig) (d : Dom) {mem : BitVec 64 → BitVec 8}
    (hRom : RRRomLoaded mem) (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample)
    (initTlb : List HwTlbEntry) (s : Nat → Nat) (N : Nat) :
    InstructionsTlb cfg d mem r0 smps initTlb s N ↔ Instructions d mem r0 smps s N := by
  constructor
  · intro h
    refine ⟨⟨(execTlb_iff cfg d hRom r0 smps initTlb (s 0)).mp h.first.1,
        fun t ht he => h.first.2 t ht ((execTlb_iff cfg d hRom r0 smps initTlb t).mpr he)⟩,
      fun i hi => ?_⟩
    have hn := h.next i hi
    exact ⟨hn.1, (execTlb_iff cfg d hRom r0 smps initTlb (s (i + 1))).mp hn.2.1,
      fun t h1 h2 he => hn.2.2 t h1 h2 ((execTlb_iff cfg d hRom r0 smps initTlb t).mpr he)⟩
  · intro h
    refine ⟨⟨(execTlb_iff cfg d hRom r0 smps initTlb (s 0)).mpr h.first.1,
        fun t ht he => h.first.2 t ht ((execTlb_iff cfg d hRom r0 smps initTlb t).mp he)⟩,
      fun i hi => ?_⟩
    have hn := h.next i hi
    exact ⟨hn.1, (execTlb_iff cfg d hRom r0 smps initTlb (s (i + 1))).mpr hn.2.1,
      fun t h1 h2 he => hn.2.2 t h1 h2 ((execTlb_iff cfg d hRom r0 smps initTlb t).mp he)⟩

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
  have hBase := A_learns_nothing_no_timer hR1 hR2 hA r0 r0' smps1 smps2 s1 s2 N
    ((instructionsTlb_iff cfg1 .A hR1 r0 smps1 initTlb1 s1 N).mp h1)
    ((instructionsTlb_iff cfg2 .A hR2 r0' smps2 initTlb2 s2 N).mp h2)
  exact rrDomViewEq_of_clintArchEq
    (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 initTlb1 (s1 N)).1
    (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 initTlb2 (s2 N)).1
    hBase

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
  have hMb' : ∀ i, i ≤ N → ∀ a, inMailbox a = true →
      (afterClint (s1 i) mem1 r0 smps1).irq.base.mem a =
      (afterClint (s2 i) mem2 r0' smps2).irq.base.mem a := fun i hi a ha => by
    rw [← clintArchEq_mem (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 initTlb1 (s1 i)).1,
        ← clintArchEq_mem (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 initTlb2 (s2 i)).1]
    exact hMb i hi a ha
  have hBase := B_learns_only_the_mailbox_no_timer hR1 hR2 hB r0 r0' smps1 smps2 s1 s2 N
    ((instructionsTlb_iff cfg1 .B hR1 r0 smps1 initTlb1 s1 N).mp h1)
    ((instructionsTlb_iff cfg2 .B hR2 r0' smps2 initTlb2 s2 N).mp h2)
    hMb'
  exact rrDomViewEq_of_clintArchEq
    (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 initTlb1 (s1 N)).1
    (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 initTlb2 (s2 N)).1
    hBase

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
  obtain ⟨s2, h2, hLe, hView⟩ := A_gets_equally_far_and_learns_nothing hR1 hR2 hA r0 r0' hS2 s1 N
    ((instructionsTlb_iff cfg1 .A hR1 r0 smps1 initTlb1 s1 N).mp h1) hBound
  exact ⟨s2, (instructionsTlb_iff cfg2 .A hR2 r0' smps2 initTlb2 s2 N).mpr h2, hLe,
    rrDomViewEq_of_clintArchEq
      (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 initTlb1 (s1 N)).1
      (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 initTlb2 (s2 N)).1
      hView⟩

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
  have hMb' : ∀ i (s2' : Nat → Nat), i ≤ N →
      Instructions .B mem2 r0' smps2 s2' i →
      ∀ a, inMailbox a = true →
        (afterClint (s1 i) mem1 r0 smps1).irq.base.mem a =
        (afterClint (s2' i) mem2 r0' smps2).irq.base.mem a := fun i s2' hi hI2' a ha => by
    rw [← clintArchEq_mem (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 initTlb1 (s1 i)).1,
        ← clintArchEq_mem (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 initTlb2 (s2' i)).1]
    exact hMb i s2' hi ((instructionsTlb_iff cfg2 .B hR2 r0' smps2 initTlb2 s2' i).mpr hI2') a ha
  obtain ⟨s2, h2, hLe, hView⟩ := B_gets_equally_far_and_learns_only_the_mailbox hR1 hR2 hB r0 r0' hS2 s1 N
    ((instructionsTlb_iff cfg1 .B hR1 r0 smps1 initTlb1 s1 N).mp h1) hBound hMb'
  exact ⟨s2, (instructionsTlb_iff cfg2 .B hR2 r0' smps2 initTlb2 s2 N).mpr h2, hLe,
    rrDomViewEq_of_clintArchEq
      (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 initTlb1 (s1 N)).1
      (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 initTlb2 (s2 N)).1
      hView⟩

/-! ### Section 5: Concrete Multi-Switch Non-Vacuity Witness with Live TLB Hits -/

private def rrRefUser (d : Dom) : Stage3State :=
  { mem := cleanPtMem, satp := d.satp, privMode := PRIV_U, mstatus := 0x0000000A00000080#64
  , pmpcfg0 := STAGE3_PMPCFG0, pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1
  , pmpaddr2 := STAGE3_PMPADDR2, pmpaddr3 := STAGE3_PMPADDR3, pmpaddr4 := STAGE3_PMPADDR4
  , pmpaddr5 := STAGE3_PMPADDR5, pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7 }

private theorem pmpGate_eq_ref {d : Dom} {st : Stage3State}
    (hPriv : st.privMode = PRIV_U) (hSatp : st.satp = d.satp) (hPmp : stage3PmpActive st)
    (va pa : BitVec 64) (w : Nat) (acc : MemAccess) :
    pmpGate st va pa w acc = pmpGate (rrRefUser d) va pa w acc := by
  have hPmpRef : stage3PmpActive (rrRefUser d) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hAllow : pmpAllow8 st PRIV_U pa (accessToPmpMask acc) = pmpAllow8 (rrRefUser d) PRIV_U pa (accessToPmpMask acc) := by
    unfold pmpAllow8
    rcases hPmp with ⟨c1, a01, a11, a21, a31, a41, a51, a61, a71⟩
    rw [c1, a01, a11, a21, a31, a41, a51, a61, a71]; rfl
  have hCross : crossesPageSv39 st va w = crossesPageSv39 (rrRefUser d) va w := by
    unfold crossesPageSv39; rw [hPriv, hSatp]; rfl
  unfold pmpGate
  rw [hCross, hPriv, hAllow, pmpAllow8Range_eq_of_stage3Pmp hPmp hPmpRef]
  rfl

private theorem sv39WalkStage3_eq_ref {d : Dom} {st : Stage3State}
    (hPriv : st.privMode = PRIV_U) (hSatp : st.satp = d.satp)
    (hMs : st.mstatus = 0x0000000A00000080#64) (hPmp : stage3PmpActive st)
    (hPt : ∀ a, inPtPages a = true → st.mem a = cleanPtMem a)
    {va : BitVec 64} (hCan : isCanonicalSv39 va = true)
    (hV2 : va.extractLsb' 30 9 = 0#9) (hV1 : va.extractLsb' 21 9 = 0#9) (acc : MemAccess) :
    sv39WalkStage3 st va acc = sv39WalkStage3 (rrRefUser d) va acc := by
  have hPmpRef : stage3PmpActive (rrRefUser d) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hPmpEq : (fun a => pmpAllow8Range st PRIV_S a 8 PMP_R && inDramRange a 8) =
      (fun a => pmpAllow8Range (rrRefUser d) PRIV_S a 8 PMP_R && inDramRange a 8) :=
    funext fun a => by rw [pmpAllow8Range_eq_of_stage3Pmp hPmp hPmpRef]
  obtain ⟨r8, r9, rB, rC⟩ := readU64_cleanPtMem_ptes
  unfold sv39WalkStage3
  rw [hPriv, hSatp, hMs, hPmpEq]
  unfold sv39WalkCore
  dsimp only [rrRefUser]
  rw [hCan]
  change (if satpMode d.satp != SATP_MODE_SV39 then _ else _) =
         (if satpMode d.satp != SATP_MODE_SV39 then _ else _)
  cases d with
  | A =>
    have h1 : (satpMode Dom.A.satp != SATP_MODE_SV39) = false := by decide
    have h2 : (satpPpn Dom.A.satp).zeroExtend 64 <<< 12 + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3) = 0x80008000#64 := by rw [hV2]; decide
    have h3 : (ptePpn PTE_DOMA_L2).zeroExtend 64 <<< 12 + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3) = 0x80009000#64 := by rw [hV1]; decide
    have hb0 : (ptePpn PTE_DOMA_L1).zeroExtend 64 <<< 12 = 0x8000A000#64 := by decide
    have h0nat := ptSlot_toNat_rr 0x8000A000#64 (va.extractLsb' 12 9) (by decide)
    have h0lt := (va.extractLsb' 12 9).isLt
    have hr8' : readU64 st.mem 0x80008000#64 = PTE_DOMA_L2 :=
      (readU64_cleanPt_eq hPt (by decide) (by decide)).trans r8
    have hr9' : readU64 st.mem 0x80009000#64 = PTE_DOMA_L1 :=
      (readU64_cleanPt_eq hPt (by decide) (by decide)).trans r9
    have hr0' : readU64 st.mem (0x8000A000#64 + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3)) =
        readU64 cleanPtMem (0x8000A000#64 + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3)) :=
      readU64_cleanPt_eq hPt (by rw [h0nat]; simp only [BitVec.toNat_ofNat]; omega)
        (by rw [h0nat]; simp only [BitVec.toNat_ofNat]; omega)
    simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, hr8', r8,
      show (!pteValid PTE_DOMA_L2 || pteReserved PTE_DOMA_L2) = false by decide,
      show pteIsLeaf PTE_DOMA_L2 = false by decide, h3, hr9', r9,
      show (!pteValid PTE_DOMA_L1 || pteReserved PTE_DOMA_L1) = false by decide,
      show pteIsLeaf PTE_DOMA_L1 = false by decide, hb0, hr0']
  | B =>
    have h1 : (satpMode Dom.B.satp != SATP_MODE_SV39) = false := by decide
    have h2 : (satpPpn Dom.B.satp).zeroExtend 64 <<< 12 + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3) = 0x8000B000#64 := by rw [hV2]; decide
    have h3 : (ptePpn PTE_DOMB_L2).zeroExtend 64 <<< 12 + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3) = 0x8000C000#64 := by rw [hV1]; decide
    have hb0 : (ptePpn PTE_DOMB_L1).zeroExtend 64 <<< 12 = 0x8000D000#64 := by decide
    have h0nat := ptSlot_toNat_rr 0x8000D000#64 (va.extractLsb' 12 9) (by decide)
    have h0lt := (va.extractLsb' 12 9).isLt
    have hrB' : readU64 st.mem 0x8000B000#64 = PTE_DOMB_L2 :=
      (readU64_cleanPt_eq hPt (by decide) (by decide)).trans rB
    have hrC' : readU64 st.mem 0x8000C000#64 = PTE_DOMB_L1 :=
      (readU64_cleanPt_eq hPt (by decide) (by decide)).trans rC
    have hr0' : readU64 st.mem (0x8000D000#64 + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3)) =
        readU64 cleanPtMem (0x8000D000#64 + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3)) :=
      readU64_cleanPt_eq hPt (by rw [h0nat]; simp only [BitVec.toNat_ofNat]; omega)
        (by rw [h0nat]; simp only [BitVec.toNat_ofNat]; omega)
    simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, hrB', rB,
      show (!pteValid PTE_DOMB_L2 || pteReserved PTE_DOMB_L2) = false by decide,
      show pteIsLeaf PTE_DOMB_L2 = false by decide, h3, hrC', rC,
      show (!pteValid PTE_DOMB_L1 || pteReserved PTE_DOMB_L1) = false by decide,
      show pteIsLeaf PTE_DOMB_L1 = false by decide, hb0, hr0']

private theorem rrRefUser_walk_pmp_domA_code :
    sv39WalkStage3 (rrRefUser .A) 0x2000#64 .exec = .ok PTE_DOMA_CODE DOMA_CODE_BASE 0 ∧
    pmpGate (rrRefUser .A) 0x2000#64 DOMA_CODE_BASE 4 .exec = .ok DOMA_CODE_BASE ∧
    pmpGate (rrRefUser .A) 0x2004#64 (DOMA_CODE_BASE + 4#64) 4 .exec = .ok (DOMA_CODE_BASE + 4#64) := by
  decide +kernel

private theorem rr_umode_taken_none_tlb {m : ClintState}
    (hMie : m.irq.mie = 128#64) (hSoft : m.irq.soft = 0#64) (hMsip : m.msip = 0#1)
    (hOff : m.offset = 0#64) {i : Sample} (hUlt : BitVec.ult i.tick m.mtimecmp = true) :
    m.irq.taken (m.lines i) = none := by
  have hExt : i.ext = 0#1 ∨ i.ext = 1#1 := by
    have hlt := i.ext.isLt
    rcases (show i.ext.toNat = 0 ∨ i.ext.toNat = 1 by omega) with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h1
  have hLines : m.lines i = 0#3 ∨ m.lines i = 4#3 := by
    unfold ClintState.lines ClintState.mtime
    rw [hOff, BitVec.add_zero, hMsip, hUlt]
    simp only [Bool.not_true]
    rcases hExt with he | he <;> rw [he]
    · left; decide
    · right; decide
  unfold IrqState.taken
  cases irqOn m.irq.base
  · rfl
  · unfold IrqState.pending IrqState.mip; rw [hMie, hSoft]
    rcases hLines with hl | hl <;> (rw [hl]; decide)

private theorem rr_umode_irqAccessTlb_none (cfg : TlbConfig) (m : Stage3TlbState)
    (hPriv : m.base.privMode = PRIV_U) : irqAccessTlb cfg m = none := by
  unfold irqAccessTlb
  cases fetchWordTlb cfg m with
  | none => rfl
  | some w =>
    dsimp only
    cases csrAccessOf m.base (decodeStage3 w) with
    | none => rfl
    | some a => dsimp only; rw [hPriv]; rfl

private theorem rr_domA_two_fetches_tlbHit (cfg : TlbConfig) {mem : BitVec 64 → BitVec 8}
    (hRom : RRRomLoaded mem)
    (hA0 : readU32 mem DOMA_CODE_BASE = encAddi 10#5 0#5 42#12)
    (hA1 : readU32 mem (DOMA_CODE_BASE + 4#64) = encAddi 17#5 0#5 3#12)
    (r0 : BitVec 5 → BitVec 64) {smps : Nat → Sample} (hS : ValidSchedule smps)
    (initTlb : List HwTlbEntry) (k : Nat) (hk : RR_BOOT_STEPS + 2 ≤ k) :
    (afterClintTlb cfg k mem r0 smps initTlb).tlbHits > 0 := by
  obtain ⟨k0, hk0Eq⟩ : ∃ k0, k0 = RR_BOOT_STEPS := ⟨_, rfl⟩
  have hk0Val : k0 = 9546 := hk0Eq
  have hBoot := roundRobinTlb_boot_refines cfg mem hRom r0 smps initTlb
  have hEq0 : ClintArchEqModWalks (afterClintTlb cfg k0 mem r0 smps initTlb).clint (afterClint k0 mem r0 smps) := by
    rw [hk0Eq]; exact hBoot.1 RR_BOOT_STEPS (Nat.le_refl _)
  have hTlb0 : (afterClintTlb cfg k0 mem r0 smps initTlb).tlb = [] := by
    rw [hk0Eq]; exact hBoot.2
  have hb := rr_boot_userA mem hRom r0 smps
  rw [← hk0Eq] at hb
  let mt0 := afterClintTlb cfg k0 mem r0 smps initTlb
  have hu0 : RRUserState .A mt0.clint := rrUserState_of_clintArchEq hEq0 hb.1
  have hPc0 : mt0.clint.irq.base.pc = 0x2000#64 := (clintArchEq_pc hEq0).trans hb.2.1
  have hCmp0 : mt0.clint.mtimecmp = (smps RR_BOOT_ARM_STEP).tick + RR_QUANTUM :=
    (clintArchEq_mtimecmp hEq0).trans hb.2.2.2.2.2.2.2.2.1
  have hWord0 : readU32 mt0.clint.irq.base.mem DOMA_CODE_BASE = encAddi 10#5 0#5 42#12 := by
    rw [clintArchEq_mem hEq0]
    refine (readU32_congr_rr fun j hj => hb.2.2.2.2.2.2.2.2.2.2 k0 (Nat.le_refl _) _ ?_).trans hA0
    have hK : ∀ jj : Fin 4, inRRBootWritable (DOMA_CODE_BASE + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hWord1 : readU32 mt0.clint.irq.base.mem (DOMA_CODE_BASE + 4#64) = encAddi 17#5 0#5 3#12 := by
    rw [clintArchEq_mem hEq0]
    refine (readU32_congr_rr fun j hj => hb.2.2.2.2.2.2.2.2.2.2 k0 (Nat.le_refl _) _ ?_).trans hA1
    have hK : ∀ jj : Fin 4, inRRBootWritable (DOMA_CODE_BASE + 4#64 + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hUlt0 : BitVec.ult (smps k0).tick mt0.clint.mtimecmp = true := by
    rw [hCmp0]; exact rr_validSchedule_fresh hS (by unfold RR_BOOT_ARM_STEP; omega) (by unfold RR_BOOT_ARM_STEP; omega) (by omega)
  have hUlt1 : BitVec.ult (smps (k0 + 1)).tick mt0.clint.mtimecmp = true := by
    rw [hCmp0]; exact rr_validSchedule_fresh hS (by unfold RR_BOOT_ARM_STEP; omega) (by unfold RR_BOOT_ARM_STEP; omega) (by omega)
  have hTaken0 : mt0.clint.irq.taken (mt0.clint.lines (smps k0)) = none :=
    rr_umode_taken_none_tlb hu0.mie hu0.soft hu0.msip hu0.offset hUlt0
  have hStarts0 : mt0.clint.starts (smps k0) = true := by
    unfold ClintState.starts; rw [hu0.running.1, hTaken0]; rfl
  let eA0 : HwTlbEntry := { asid := satpAsid SATP_DOMA, vpn := vaVpn 0x2000#64, level := 0, pte := PTE_DOMA_CODE }
  let m0_0 : Stage3TlbState :=
    { base := { mt0.clint.irq.base with mcycle := mt0.clint.irq.base.mcycle + 1 }
    , tlb := mt0.tlb, tlbHits := mt0.tlbHits }
  have hTr0 : translateStage3Tlb cfg m0_0 mt0.clint.irq.base.pc 4 .exec =
      (.ok DOMA_CODE_BASE, { m0_0 with base := { m0_0.base with mmuWalks := m0_0.base.mmuWalks + 1 }, tlb := [eA0] }) := by
    rw [hPc0]
    unfold translateStage3Tlb
    have hP0 : (m0_0.base.privMode == PRIV_M || satpMode m0_0.base.satp == SATP_MODE_BARE) = false := by
      change (mt0.clint.irq.base.privMode == PRIV_M || satpMode mt0.clint.irq.base.satp == SATP_MODE_BARE) = false
      rw [hu0.priv, hu0.satp]; decide
    have hSv0 : (satpMode m0_0.base.satp != SATP_MODE_SV39) = false := by
      change (satpMode mt0.clint.irq.base.satp != SATP_MODE_SV39) = false; rw [hu0.satp]; decide
    have hCan0 : (!isCanonicalSv39 0x2000#64) = false := by decide
    have hWalk0 : sv39WalkStage3 m0_0.base 0x2000#64 .exec = .ok PTE_DOMA_CODE DOMA_CODE_BASE 0 := by
      rw [sv39WalkStage3_eq_ref (d := .A) (st := m0_0.base) hu0.priv hu0.satp hu0.mstatus hu0.pmp hu0.pt (by decide) (by decide) (by decide)]
      exact rrRefUser_walk_pmp_domA_code.1
    have hPmp0 : pmpGate m0_0.base 0x2000#64 DOMA_CODE_BASE 4 .exec = .ok DOMA_CODE_BASE := by
      rw [pmpGate_eq_ref (d := .A) (st := m0_0.base) hu0.priv hu0.satp hu0.pmp]; exact rrRefUser_walk_pmp_domA_code.2.1
    rw [hP0, hSv0, hCan0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hTlb0' : m0_0.tlb = [] := hTlb0
    have hSatp0' : m0_0.base.satp = SATP_DOMA := hu0.satp
    rw [hTlb0', List.find?_nil]; dsimp only; rw [hWalk0]; dsimp only; rw [hPmp0, hSatp0']
  have hDec0 : decodeStage3 (encAddi 10#5 0#5 42#12) = .base (.addi 10#5 0#5 42#12) := by decide
  have hCa0 : clintAccessTlb cfg mt0 = none := by
    unfold clintAccessTlb; dsimp only
    change (let (fRes, mFetch) := translateStage3Tlb cfg m0_0 mt0.clint.irq.base.pc 4 .exec; _) = none
    rw [hTr0]; dsimp only
    have hDr : (!inDramRange DOMA_CODE_BASE 4) = false := by decide
    rw [hDr]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (match dataAccessOf mt0.clint.irq.base (decodeStage3 (readU32 mt0.clint.irq.base.mem DOMA_CODE_BASE)) with | _ => _) = none
    rw [hWord0, hDec0]; rfl
  let mt1 := stepClintTlb cfg (smps k0) mt0
  have hMt1Eq : mt1 =
      { clint := { mt0.clint with irq := { mt0.clint.irq with base :=
          { writeReg3 { m0_0.base with mmuWalks := m0_0.base.mmuWalks + 1 } 10#5
              (readReg3 { m0_0.base with mmuWalks := m0_0.base.mmuWalks + 1 } 0#5 + BitVec.signExtend 64 42#12)
            with pc := 0x2004#64 } } }
      , tlb := [eA0], tlbHits := mt0.tlbHits } := by
    change stepClintTlb cfg (smps k0) mt0 = _
    unfold stepClintTlb; rw [hStarts0, hCa0]; simp only [↓reduceIte]
    have hIrq0 : stepIrqTlb cfg (mt0.clint.lines (smps k0)) mt0 =
        let next := stepStage3Tlb cfg mt0.toStage3Tlb
        { clint := { mt0.clint with irq := { mt0.clint.irq with base := next.base } }
        , tlb := next.tlb, tlbHits := next.tlbHits } := by
      unfold stepIrqTlb; rw [hu0.running.1, hTaken0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [rr_umode_irqAccessTlb_none cfg mt0.toStage3Tlb hu0.priv]
    have hStep0 : stepStage3Tlb cfg mt0.toStage3Tlb =
        { base := { writeReg3 { m0_0.base with mmuWalks := m0_0.base.mmuWalks + 1 } 10#5
            (readReg3 { m0_0.base with mmuWalks := m0_0.base.mmuWalks + 1 } 0#5 + BitVec.signExtend 64 42#12)
          with pc := 0x2004#64 }, tlb := [eA0], tlbHits := mt0.tlbHits } := by
      unfold stepStage3Tlb ClintTlbState.toStage3Tlb
      have hStop0 : mt0.clint.irq.base.stopped = false := by
        unfold Stage3State.stopped; exact hu0.running.1
      rw [hStop0]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (let (fRes, mFetch) := translateStage3Tlb cfg m0_0 mt0.clint.irq.base.pc 4 .exec; _) = _
      rw [hTr0]; dsimp only
      have hDr : (!inDramRange DOMA_CODE_BASE 4) = false := by decide
      rw [hDr]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (let word := readU32 mt0.clint.irq.base.mem DOMA_CODE_BASE; _) = _
      rw [hWord0, hDec0]; dsimp only [s3ExecBody]
      have hNext0 : mt0.clint.irq.base.pc + 4#64 = 0x2004#64 := by rw [hPc0]; decide
      rw [hNext0]
    rw [hIrq0, hStep0]
  -- Step `k0 + 1`: `pc = 0x2004#64` hits `eA0` in `mt1.tlb = [eA0]` for EVERY `cfg : TlbConfig`!
  obtain ⟨hWpriv, hWms, _, hWsatp, hWcfg, hWa0, hWa1, hWa2, hWa3, hWa4, hWa5, hWa6, hWa7, hWhalt, hWmem⟩ :=
    writeReg3_fields { m0_0.base with mmuWalks := m0_0.base.mmuWalks + 1 } 10#5
      (readReg3 { m0_0.base with mmuWalks := m0_0.base.mmuWalks + 1 } 0#5 + BitVec.signExtend 64 42#12)
  have hPriv1 : mt1.clint.irq.base.privMode = PRIV_U := by rw [hMt1Eq]; exact hWpriv.trans hu0.priv
  have hSatp1 : mt1.clint.irq.base.satp = SATP_DOMA := by rw [hMt1Eq]; exact hWsatp.trans hu0.satp
  have hMs1 : mt1.clint.irq.base.mstatus = 0x0000000A00000080#64 := by rw [hMt1Eq]; exact hWms.trans hu0.mstatus
  have hHalt1 : mt1.clint.irq.base.halted = false := by rw [hMt1Eq]; exact hWhalt.trans hu0.running.1
  have hTrap1 : mt1.clint.irq.base.trapped = false := by
    rw [hMt1Eq]; dsimp only; unfold writeReg3; simp only [show (10#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact hu0.running.2
  have hMem1 : mt1.clint.irq.base.mem = mt0.clint.irq.base.mem := by rw [hMt1Eq]; exact hWmem
  have hPmp1 : stage3PmpActive mt1.clint.irq.base := by
    rw [hMt1Eq]
    exact ⟨hWcfg.trans hu0.pmp.1, hWa0.trans hu0.pmp.2.1, hWa1.trans hu0.pmp.2.2.1,
      hWa2.trans hu0.pmp.2.2.2.1, hWa3.trans hu0.pmp.2.2.2.2.1, hWa4.trans hu0.pmp.2.2.2.2.2.1,
      hWa5.trans hu0.pmp.2.2.2.2.2.2.1, hWa6.trans hu0.pmp.2.2.2.2.2.2.2.1, hWa7.trans hu0.pmp.2.2.2.2.2.2.2.2⟩
  have hPc1 : mt1.clint.irq.base.pc = 0x2004#64 := by rw [hMt1Eq]
  have hTlb1 : mt1.tlb = [eA0] := by rw [hMt1Eq]
  have hTaken1 : mt1.clint.irq.taken (mt1.clint.lines (smps (k0 + 1))) = none :=
    rr_umode_taken_none_tlb (by rw [hMt1Eq]; exact hu0.mie) (by rw [hMt1Eq]; exact hu0.soft)
      (by rw [hMt1Eq]; exact hu0.msip) (by rw [hMt1Eq]; exact hu0.offset) (by rw [hMt1Eq]; exact hUlt1)
  have hStarts1 : mt1.clint.starts (smps (k0 + 1)) = true := by
    unfold ClintState.starts; rw [hHalt1, hTaken1]; rfl
  let m1_0 : Stage3TlbState :=
    { base := { mt1.clint.irq.base with mcycle := mt1.clint.irq.base.mcycle + 1 }
    , tlb := mt1.tlb, tlbHits := mt1.tlbHits }
  have hMatch1 : hwTlbMatches cfg (satpAsid SATP_DOMA) 0x2004#64 eA0 = true := by
    rcases cfg with ⟨atg⟩; cases atg <;> decide
  have hTr1 : translateStage3Tlb cfg m1_0 mt1.clint.irq.base.pc 4 .exec =
      (.ok (DOMA_CODE_BASE + 4#64), { m1_0 with tlbHits := m1_0.tlbHits + 1 }) := by
    rw [hPc1]
    unfold translateStage3Tlb
    have hP1 : (m1_0.base.privMode == PRIV_M || satpMode m1_0.base.satp == SATP_MODE_BARE) = false := by
      change (mt1.clint.irq.base.privMode == PRIV_M || satpMode mt1.clint.irq.base.satp == SATP_MODE_BARE) = false
      rw [hPriv1, hSatp1]; decide
    have hSv1 : (satpMode m1_0.base.satp != SATP_MODE_SV39) = false := by
      change (satpMode mt1.clint.irq.base.satp != SATP_MODE_SV39) = false; rw [hSatp1]; decide
    have hCan1 : (!isCanonicalSv39 0x2004#64) = false := by decide
    have hAllow1 : (!pteAllowsHw m1_0.base.privMode m1_0.base.mstatus eA0.pte .exec) = false := by
      change (!pteAllowsHw mt1.clint.irq.base.privMode mt1.clint.irq.base.mstatus PTE_DOMA_CODE .exec) = false
      rw [hPriv1, hMs1]; decide
    have hPa1 : leafPaOfLevel eA0.pte 0x2004#64 eA0.level = DOMA_CODE_BASE + 4#64 := by decide
    have hPmp1Ok : pmpGate m1_0.base 0x2004#64 (DOMA_CODE_BASE + 4#64) 4 .exec = .ok (DOMA_CODE_BASE + 4#64) := by
      rw [pmpGate_eq_ref (d := .A) (st := m1_0.base) hPriv1 hSatp1 hPmp1]; exact rrRefUser_walk_pmp_domA_code.2.2
    rw [hP1, hSv1, hCan1]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hTlb1' : m1_0.tlb = [eA0] := hTlb1
    have hSatp1' : m1_0.base.satp = SATP_DOMA := hSatp1
    rw [hTlb1', hSatp1']; dsimp only [List.find?]; rw [hMatch1]; dsimp only
    rw [hAllow1]; simp only [Bool.false_eq_true, ↓reduceIte, hPa1, hPmp1Ok]
  have hDec1 : decodeStage3 (encAddi 17#5 0#5 3#12) = .base (.addi 17#5 0#5 3#12) := by decide
  have hCa1 : clintAccessTlb cfg mt1 = none := by
    unfold clintAccessTlb; dsimp only
    change (let (fRes, mFetch) := translateStage3Tlb cfg m1_0 mt1.clint.irq.base.pc 4 .exec; _) = none
    rw [hTr1]; dsimp only
    have hDr : (!inDramRange (DOMA_CODE_BASE + 4#64) 4) = false := by decide
    rw [hDr]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (match dataAccessOf mt1.clint.irq.base (decodeStage3 (readU32 mt1.clint.irq.base.mem (DOMA_CODE_BASE + 4#64))) with | _ => _) = none
    rw [hMem1, hWord1, hDec1]; rfl
  have hHit2 : (stepClintTlb cfg (smps (k0 + 1)) mt1).tlbHits > 0 := by
    unfold stepClintTlb; rw [hStarts1, hCa1]; simp only [↓reduceIte]
    unfold stepIrqTlb; rw [hHalt1, hTaken1]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [rr_umode_irqAccessTlb_none cfg mt1.toStage3Tlb hPriv1]
    dsimp only; unfold stepStage3Tlb ClintTlbState.toStage3Tlb
    have hStop1 : mt1.clint.irq.base.stopped = false := by unfold Stage3State.stopped; exact hHalt1
    change (let next : Stage3TlbState := if mt1.clint.irq.base.stopped then _ else _; next.tlbHits) > 0
    rw [hStop1]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (let next : Stage3TlbState := let (fRes, mFetch) := translateStage3Tlb cfg m1_0 mt1.clint.irq.base.pc 4 .exec; _; next.tlbHits) > 0
    rw [hTr1]; dsimp only
    have hDr : (!inDramRange (DOMA_CODE_BASE + 4#64) 4) = false := by decide
    rw [hDr]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (let next : Stage3TlbState := let word := readU32 mt1.clint.irq.base.mem (DOMA_CODE_BASE + 4#64); _; next.tlbHits) > 0
    rw [hMem1, hWord1, hDec1]; dsimp only; omega
  have hAt2 : afterClintTlb cfg (k0 + 2) mem r0 smps initTlb = stepClintTlb cfg (smps (k0 + 1)) mt1 := by
    rw [afterClintTlb_add]; rfl
  rw [show k = (k0 + 2) + (k - (k0 + 2)) by omega, afterClintTlb_add, hAt2]
  exact Nat.lt_of_lt_of_le hHit2 (runClintTlb_tlbHits_mono cfg _ _ _)

private theorem rr_running_ge_boot_tlb {d : Dom} {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) {k : Nat}
    (hRun : RRRunning d (afterClint k mem r0 smps)) : RR_BOOT_STEPS ≤ k := by
  apply Classical.byContradiction; intro hLt
  have hM := ((rr_boot_userA mem hRom r0 smps).2.2.2.2.2.2.2.2.2.1 k (by omega)).1
  exact absurd (hM.symm.trans hRun.1) (by decide)

private theorem rr_byte_of_readU64_eq {m1 m2 : BitVec 64 → BitVec 8} {x : BitVec 64}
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

private theorem rr_msg_mailbox_bytes_eq {m1 m2 : BitVec 64 → BitVec 8}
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
    rw [he]; exact rr_byte_of_readU64_eq (h1.1.trans h2.1.symm) j (by omega)
  · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001048 := ⟨_, rfl⟩
    have he : a = STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [he]; exact rr_byte_of_readU64_eq (h1.2.trans h2.2.symm) j (by omega)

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
        subst e; unfold Dom.own Dom.code Dom.data at ha; exact absurd ha (by decide)
      simp [bg1, bg2, hNe]
    have hDiffB : mem1 0x80005000#64 ≠ mem2 0x80005000#64 := by
      change rrOverlayPrograms rrMsgDomA rrMsgDomB bg1 0x80005000#64 ≠ rrOverlayPrograms rrMsgDomA rrMsgDomB bg2 0x80005000#64
      rw [hOvKeep bg1 _ (.inr rfl), hOvKeep bg2 _ (.inr rfl)]; decide
    have w1 := hWords bg1; have w2 := hWords bg2
    have hA0_1 : readU32 mem1 DOMA_CODE_BASE = encAddi 10#5 0#5 42#12 := by simpa [BitVec.add_zero] using w1.1
    have hA0_2 : readU32 mem2 DOMA_CODE_BASE = encAddi 10#5 0#5 42#12 := by simpa [BitVec.add_zero] using w2.1
    obtain ⟨NA1, sA1, _, _, jB1, _, hNA1, hIA1, hS01, hLt1a, hLt1b, _, hLe1, hRunB1, _, _, _, _, _, _, _, hPost1, _⟩ :=
      rr_msg_multi_switch_execs hR1 w1.1 w1.2.1 w1.2.2.1 w1.2.2.2.1 w1.2.2.2.2.1 w1.2.2.2.2.2.1 w1.2.2.2.2.2.2.1 w1.2.2.2.2.2.2.2 r0 hS1
    obtain ⟨NA2, sA2, _, _, jB2, _, hNA2, hIA2, hS02, hLt2a, hLt2b, _, hLe2, hRunB2, _, _, _, _, _, _, _, hPost2, _⟩ :=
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
      have hEq1 := (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 [] (sA1' NA2)).1
      have hEq2 := (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 rrWarmResetStaleTlb (sA2 NA2)).1
      have hIT1 := (instructionsTlb_iff cfg1 .A hR1 r0 smps1 [] sA1' NA2).mpr hIA1'
      have hIT2 := (instructionsTlb_iff cfg2 .A hR2 r0' smps2 rrWarmResetStaleTlb sA2 NA2).mpr hIA2
      exact ⟨mem1, mem2, sA1', sA2, NA2, jB1, jB2, hR1, hR2, hDiffB, hNA2, hIT1, hIT2,
        by omega, by omega,
        (rrRunning_iff_of_clintArchEq (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 [] jB1).1).mpr hRunB1,
        hLt2a, hLt2b,
        (rrRunning_iff_of_clintArchEq (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 rrWarmResetStaleTlb jB2).1).mpr hRunB2,
        rr_domA_two_fetches_tlbHit cfg1 hR1 hA0_1 w1.2.1 r0 hS1 [] (sA1' NA2) (by omega),
        rr_domA_two_fetches_tlbHit cfg2 hR2 hA0_2 w2.2.1 r0' hS2 rrWarmResetStaleTlb (sA2 NA2) (by omega),
        (clintArchEq_uartTx hEq1).trans hP1.1,
        (clintArchEq_uartTx hEq2).trans hP2.1,
        by rw [clintArchEq_mem hEq1]; exact hP1.2.1,
        by rw [clintArchEq_mem hEq2]; exact hP2.2.1,
        roundRobinTlb_A_learns_nothing_no_timer cfg1 cfg2 hR1 hR2 hAgreeA r0 r0' smps1 smps2 [] rrWarmResetStaleTlb sA1' sA2 NA2 hIT1 hIT2⟩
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
      have hEq1 := (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 [] (sA1 NA1)).1
      have hEq2 := (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 rrWarmResetStaleTlb (sA2' NA1)).1
      have hIT1 := (instructionsTlb_iff cfg1 .A hR1 r0 smps1 [] sA1 NA1).mpr hIA1
      have hIT2 := (instructionsTlb_iff cfg2 .A hR2 r0' smps2 rrWarmResetStaleTlb sA2' NA1).mpr hIA2'
      exact ⟨mem1, mem2, sA1, sA2', NA1, jB1, jB2, hR1, hR2, hDiffB, hNA1, hIT1, hIT2,
        hLt1a, hLt1b,
        (rrRunning_iff_of_clintArchEq (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 [] jB1).1).mpr hRunB1,
        by omega, by omega,
        (rrRunning_iff_of_clintArchEq (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 rrWarmResetStaleTlb jB2).1).mpr hRunB2,
        rr_domA_two_fetches_tlbHit cfg1 hR1 hA0_1 w1.2.1 r0 hS1 [] (sA1 NA1) (by omega),
        rr_domA_two_fetches_tlbHit cfg2 hR2 hA0_2 w2.2.1 r0' hS2 rrWarmResetStaleTlb (sA2' NA1) (by omega),
        (clintArchEq_uartTx hEq1).trans hP1.1,
        (clintArchEq_uartTx hEq2).trans hP2.1,
        by rw [clintArchEq_mem hEq1]; exact hP1.2.1,
        by rw [clintArchEq_mem hEq2]; exact hP2.2.1,
        roundRobinTlb_A_learns_nothing_no_timer cfg1 cfg2 hR1 hR2 hAgreeA r0 r0' smps1 smps2 [] rrWarmResetStaleTlb sA1 sA2' NA1 hIT1 hIT2⟩
  · let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x33#8 else 0#8
    let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x44#8 else 0#8
    let mem1 := rrOverlayPrograms rrMsgDomA rrMsgDomB bg1
    let mem2 := rrOverlayPrograms rrMsgDomA rrMsgDomB bg2
    have hR1 : RRRomLoaded mem1 := rrOverlayPrograms_romLoaded rrMsgDomA rrMsgDomB bg1
    have hR2 : RRRomLoaded mem2 := rrOverlayPrograms_romLoaded rrMsgDomA rrMsgDomB bg2
    have hAgreeB : ∀ a, Dom.B.own a = true → mem1 a = mem2 a := by
      intro a ha; apply hOvEq
      have hNe : a ≠ 0x80003000#64 := fun e => by
        subst e; unfold Dom.own Dom.code Dom.data at ha; exact absurd ha (by decide)
      simp [bg1, bg2, hNe]
    have hDiffA : mem1 0x80003000#64 ≠ mem2 0x80003000#64 := by
      change rrOverlayPrograms rrMsgDomA rrMsgDomB bg1 0x80003000#64 ≠ rrOverlayPrograms rrMsgDomA rrMsgDomB bg2 0x80003000#64
      rw [hOvKeep bg1 _ (.inl rfl), hOvKeep bg2 _ (.inl rfl)]; decide
    have w1 := hWords bg1; have w2 := hWords bg2
    have hA0_1 : readU32 mem1 DOMA_CODE_BASE = encAddi 10#5 0#5 42#12 := by simpa [BitVec.add_zero] using w1.1
    have hA0_2 : readU32 mem2 DOMA_CODE_BASE = encAddi 10#5 0#5 42#12 := by simpa [BitVec.add_zero] using w2.1
    obtain ⟨NA1, sA1, NB1, sB1, jB1, jA1, _, _, _, _, _, hEqA1, _, _, hNB1, hIB1, hLeB1, hLtBA1, hLtB1, hLeBEnd1, hRunA1, hPost1, hAllB1⟩ :=
      rr_msg_multi_switch_execs hR1 w1.1 w1.2.1 w1.2.2.1 w1.2.2.2.1 w1.2.2.2.2.1 w1.2.2.2.2.2.1 w1.2.2.2.2.2.2.1 w1.2.2.2.2.2.2.2 r0 hS1
    obtain ⟨NA2, sA2, NB2, sB2, jB2, jA2, _, _, _, _, _, hEqA2, _, _, hNB2, hIB2, hLeB2, hLtBA2, hLtB2, hLeBEnd2, hRunA2, hPost2, hAllB2⟩ :=
      rr_msg_multi_switch_execs hR2 w2.1 w2.2.1 w2.2.2.1 w2.2.2.2.1 w2.2.2.2.2.1 w2.2.2.2.2.2.1 w2.2.2.2.2.2.2.1 w2.2.2.2.2.2.2.2 r0' hS2
    have hNB1Le : NB1 ≤ 36000 := Nat.le_trans (hIB1.le_self NB1 (Nat.le_refl _)) hLeBEnd1
    have hNB2Le : NB2 ≤ 36000 := Nat.le_trans (hIB2.le_self NB2 (Nat.le_refl _)) hLeBEnd2
    have hGeB1 : RR_BOOT_STEPS ≤ sB1 0 := rr_running_ge_boot_tlb hR1 r0 smps1 (hIB1.exec 0 (Nat.zero_le _)).1
    have hGeB2 : RR_BOOT_STEPS ≤ sB2 0 := rr_running_ge_boot_tlb hR2 r0' smps2 (hIB2.exec 0 (Nat.zero_le _)).1
    have hMbPair : ∀ k1 k2, RRRunning .B (afterClint k1 mem1 r0 smps1) → RRRunning .B (afterClint k2 mem2 r0' smps2) →
        ∀ a, inMailbox a = true →
          (afterClint k1 mem1 r0 smps1).irq.base.mem a = (afterClint k2 mem2 r0' smps2).irq.base.mem a :=
      fun k1 k2 h1 h2 => rr_msg_mailbox_bytes_eq
        (hAllB1 k1 (rr_running_ge_boot_tlb hR1 r0 smps1 h1) h1)
        (hAllB2 k2 (rr_running_ge_boot_tlb hR2 r0' smps2 h2) h2)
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
      have hEq1 := (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 [] (sB1' NB2)).1
      have hEq2 := (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 rrWarmResetStaleTlb (sB2 NB2)).1
      have hIT1 := (instructionsTlb_iff cfg1 .B hR1 r0 smps1 [] sB1' NB2).mpr hIB1'
      have hIT2 := (instructionsTlb_iff cfg2 .B hR2 r0' smps2 rrWarmResetStaleTlb sB2 NB2).mpr hIB2
      exact ⟨mem1, mem2, sB1', sB2, NB2, jA1, jA2, hR1, hR2, hDiffA, hNB2, hIT1, hIT2,
        by omega, by omega,
        (rrRunning_iff_of_clintArchEq (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 [] jA1).1).mpr hRunA1,
        by omega, hLtB2,
        (rrRunning_iff_of_clintArchEq (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 rrWarmResetStaleTlb jA2).1).mpr hRunA2,
        rr_domA_two_fetches_tlbHit cfg1 hR1 hA0_1 w1.2.1 r0 hS1 [] (sB1' NB2) (by omega),
        rr_domA_two_fetches_tlbHit cfg2 hR2 hA0_2 w2.2.1 r0' hS2 rrWarmResetStaleTlb (sB2 NB2) (by omega),
        by rw [clintArchEq_regs hEq1]; exact hP1.2.2.2 rfl,
        by rw [clintArchEq_regs hEq2]; exact hP2.2.2.2 rfl,
        (clintArchEq_uartTx hEq1).trans hP1.1,
        (clintArchEq_uartTx hEq2).trans hP2.1,
        roundRobinTlb_B_learns_only_the_mailbox_no_timer cfg1 cfg2 hR1 hR2 hAgreeB r0 r0' smps1 smps2 [] rrWarmResetStaleTlb sB1' sB2 NB2 hIT1 hIT2
          (fun i hi a ha => by
            rw [clintArchEq_mem (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 [] (sB1' i)).1,
                clintArchEq_mem (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 rrWarmResetStaleTlb (sB2 i)).1]
            exact hMbPair (sB1' i) (sB2 i) (hIB1'.exec i hi).1 (hIB2.exec i hi).1 a ha)⟩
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
      have hEq1 := (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 [] (sB1 NB1)).1
      have hEq2 := (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 rrWarmResetStaleTlb (sB2' NB1)).1
      have hIT1 := (instructionsTlb_iff cfg1 .B hR1 r0 smps1 [] sB1 NB1).mpr hIB1
      have hIT2 := (instructionsTlb_iff cfg2 .B hR2 r0' smps2 rrWarmResetStaleTlb sB2' NB1).mpr hIB2'
      exact ⟨mem1, mem2, sB1, sB2', NB1, jA1, jA2, hR1, hR2, hDiffA, hNB1, hIT1, hIT2,
        by omega, hLtB1,
        (rrRunning_iff_of_clintArchEq (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 [] jA1).1).mpr hRunA1,
        by omega, by omega,
        (rrRunning_iff_of_clintArchEq (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 rrWarmResetStaleTlb jA2).1).mpr hRunA2,
        rr_domA_two_fetches_tlbHit cfg1 hR1 hA0_1 w1.2.1 r0 hS1 [] (sB1 NB1) (by omega),
        rr_domA_two_fetches_tlbHit cfg2 hR2 hA0_2 w2.2.1 r0' hS2 rrWarmResetStaleTlb (sB2' NB1) (by omega),
        by rw [clintArchEq_regs hEq1]; exact hP1.2.2.2 rfl,
        by rw [clintArchEq_regs hEq2]; exact hP2.2.2.2 rfl,
        (clintArchEq_uartTx hEq1).trans hP1.1,
        (clintArchEq_uartTx hEq2).trans hP2.1,
        roundRobinTlb_B_learns_only_the_mailbox_no_timer cfg1 cfg2 hR1 hR2 hAgreeB r0 r0' smps1 smps2 [] rrWarmResetStaleTlb sB1 sB2' NB1 hIT1 hIT2
          (fun i hi a ha => by
            rw [clintArchEq_mem (roundRobinTlb_refines_clint cfg1 mem1 hR1 r0 smps1 [] (sB1 i)).1,
                clintArchEq_mem (roundRobinTlb_refines_clint cfg2 mem2 hR2 r0' smps2 rrWarmResetStaleTlb (sB2' i)).1]
            exact hMbPair (sB1 i) (sB2' i) (hIB1.exec i hi).1 (hIB2'.exec i hi).1 a ha)⟩

/-! ### Section 6: Sharpness / Negative Controls — Why Both `sfence.vma` Instructions Are Necessary -/

/-- Memory equivalence modulo the 4 bytes of ROM word `wIdx`, where `m1` carries `rrNopWord` at `rrPcOf wIdx`. -/
private def MemEqModWord (wIdx : Nat) (m1 m2 : BitVec 64 → BitVec 8) : Prop :=
  (∀ a, a ≠ rrPcOf wIdx → a ≠ rrPcOf wIdx + 1#64 → a ≠ rrPcOf wIdx + 2#64 → a ≠ rrPcOf wIdx + 3#64 → m1 a = m2 a) ∧
  readU32 m1 (rrPcOf wIdx) = rrNopWord

/-- `ClintState` equivalence modulo ROM word `wIdx` and `mmuWalks`. -/
private def ClintEqModWord (wIdx : Nat) (a b : ClintState) : Prop :=
  MemEqModWord wIdx a.irq.base.mem b.irq.base.mem ∧
  ClintArchEqModWalks { a with irq := { a.irq with base := { a.irq.base with mem := b.irq.base.mem } } } b

private theorem clintEqModWord_with {wIdx : Nat} {a b : ClintState} (h : ClintEqModWord wIdx a b) :
    a = { b with irq := { b.irq with base := { b.irq.base with mem := a.irq.base.mem, mmuWalks := a.irq.base.mmuWalks } } } := by
  have hEq := h.2
  cases a with | mk ia msipa cmpa offa =>
  cases b with | mk ib msipb cmpb offb =>
  cases ia with | mk ba miea softa =>
  cases ib with | mk bb mieb softb =>
  cases ba; cases bb
  unfold ClintArchEqModWalks at hEq; cases hEq; rfl

private theorem memEqModWord_outside_rom {wIdx : Nat} (hw : wIdx < 322) {m1 m2 : BitVec 64 → BitVec 8}
    (h : MemEqModWord wIdx m1 m2) {a : BitVec 64} (ha : a.toNat < 0x80000000 ∨ 0x80000508 ≤ a.toNat) :
    m1 a = m2 a := by
  have hNe : ∀ j, j < 4 → a ≠ rrPcOf wIdx + BitVec.ofNat 64 j := fun j hj e => by
    subst e; unfold rrPcOf at ha; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ha; omega
  have h0 := hNe 0 (by decide); rw [BitVec.add_zero] at h0
  exact h.1 a h0 (hNe 1 (by decide)) (hNe 2 (by decide)) (hNe 3 (by decide))

private theorem memEqModWord_readU32_ne {wIdx idx : Nat} (hw : wIdx < 322) (hi : idx < 322) (hne : idx ≠ wIdx)
    {m1 m2 : BitVec 64 → BitVec 8} (h : MemEqModWord wIdx m1 m2) :
    readU32 m1 (rrPcOf idx) = readU32 m2 (rrPcOf idx) := by
  refine readU32_congr_rr fun j hj => ?_
  have hNe : ∀ j', j' < 4 → rrPcOf idx + BitVec.ofNat 64 j ≠ rrPcOf wIdx + BitVec.ofNat 64 j' := fun j' hj' e => by
    have hN := congrArg BitVec.toNat e
    unfold rrPcOf at hN; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hN; omega
  have h0 := hNe 0 (by decide); rw [BitVec.add_zero] at h0
  exact h.1 _ h0 (hNe 1 (by decide)) (hNe 2 (by decide)) (hNe 3 (by decide))

private theorem memEqModWord_readU64_ge {wIdx : Nat} (hw : wIdx < 322) {m1 m2 : BitVec 64 → BitVec 8}
    (h : MemEqModWord wIdx m1 m2) {a : BitVec 64} (hLo : 0x80001000 ≤ a.toNat) (hHi : a.toNat + 8 < 2 ^ 64) :
    readU64 m1 a = readU64 m2 a :=
  readU64_congr_rr fun j hj =>
    memEqModWord_outside_rom hw h (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

private theorem memEqModWord_writeByte_ge {wIdx : Nat} (hw : wIdx < 322) {m1 m2 : BitVec 64 → BitVec 8}
    (h : MemEqModWord wIdx m1 m2) {pa : BitVec 64} (hLo : 0x80001000 ≤ pa.toNat) (v : BitVec 8) :
    MemEqModWord wIdx (writeByte m1 pa v) (writeByte m2 pa v) := by
  refine ⟨fun a h0 h1 h2 h3 => ?_, ?_⟩
  · unfold writeByte; split
    · rfl
    · exact h.1 a h0 h1 h2 h3
  · refine (readU32_congr_rr fun j hj => ?_).trans h.2
    have hNe : rrPcOf wIdx + BitVec.ofNat 64 j ≠ pa := fun e => by
      subst e; unfold rrPcOf at hLo; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hLo; omega
    unfold writeByte; simp [hNe]

private theorem memEqModWord_writeU64_ge {wIdx : Nat} (hw : wIdx < 322) {m1 m2 : BitVec 64 → BitVec 8}
    (h : MemEqModWord wIdx m1 m2) {pa : BitVec 64} (hLo : 0x80001000 ≤ pa.toNat) (hHi : pa.toNat + 8 < 2 ^ 64)
    (v : BitVec 64) :
    MemEqModWord wIdx (writeU64 m1 pa v) (writeU64 m2 pa v) := by
  unfold writeU64
  have hB : ∀ j, j < 8 → 0x80001000 ≤ (pa + BitVec.ofNat 64 j).toNat := fun j hj => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact memEqModWord_writeByte_ge hw
    (memEqModWord_writeByte_ge hw
      (memEqModWord_writeByte_ge hw
        (memEqModWord_writeByte_ge hw
          (memEqModWord_writeByte_ge hw
            (memEqModWord_writeByte_ge hw
              (memEqModWord_writeByte_ge hw
                (memEqModWord_writeByte_ge hw h hLo _)
                (hB 1 (by decide)) _)
              (hB 2 (by decide)) _)
            (hB 3 (by decide)) _)
          (hB 4 (by decide)) _)
        (hB 5 (by decide)) _)
      (hB 6 (by decide)) _)
    (hB 7 (by decide)) _

private theorem memEqModWord_overlay (wIdx : Nat) (hw : wIdx < 322)
    (aP bP : List (BitVec 32)) (bg : BitVec 64 → BitVec 8) :
    MemEqModWord wIdx
      (rrOverlayCustomRom (rrReplaceWord bootStage3RoundRobinRom wIdx rrNopWord) aP bP bg)
      (rrOverlayPrograms aP bP bg) := by
  have hLen : bootStage3RoundRobinRom.length = 322 := by decide +kernel
  constructor
  · intro a h0 h1 h2 h3
    unfold rrOverlayCustomRom rrOverlayPrograms rrReplaceWord loadWordListByte
    by_cases hLt : a < MROM_BASE
    · simp only [hLt, ↓reduceIte]
      rfl
    · simp only [hLt, ↓reduceIte]
      have hGe : 0x80000000 ≤ a.toNat := by
        rw [BitVec.lt_def] at hLt
        have hM : MROM_BASE.toNat = 0x80000000 := by decide
        omega
      have hSub : (a - MROM_BASE).toNat = a.toNat - 0x80000000 := by
        have hM : MROM_BASE.toNat = 0x80000000 := by decide
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hM]; exact hGe), hM]
      have hNeIdx : (a - MROM_BASE).toNat / 4 ≠ wIdx := fun e => by
        rw [hSub] at e
        have hRem : (a.toNat - 0x80000000) % 4 = 0 ∨ (a.toNat - 0x80000000) % 4 = 1 ∨
            (a.toNat - 0x80000000) % 4 = 2 ∨ (a.toNat - 0x80000000) % 4 = 3 := by omega
        have hEqA : ∀ j, j < 4 → (a.toNat - 0x80000000) % 4 = j → a = rrPcOf wIdx + BitVec.ofNat 64 j := fun j hj hr => by
          apply BitVec.eq_of_toNat_eq; unfold rrPcOf
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rcases hRem with hr | hr | hr | hr
        · have he := hEqA 0 (by decide) hr; rw [BitVec.add_zero] at he; exact h0 he
        · exact h1 (hEqA 1 (by decide) hr)
        · exact h2 (hEqA 2 (by decide) hr)
        · exact h3 (hEqA 3 (by decide) hr)
      rw [List.getElem?_set_ne hNeIdx.symm]
      rfl
  · have hAt : ∀ j, j < 4 →
        rrOverlayCustomRom (rrReplaceWord bootStage3RoundRobinRom wIdx rrNopWord) aP bP bg (rrPcOf wIdx + BitVec.ofNat 64 j) =
        rrNopWord.extractLsb' (j * 8) 8 := by
      intro j hj
      unfold rrOverlayCustomRom rrReplaceWord loadWordListByte
      have hNotLt : ¬(rrPcOf wIdx + BitVec.ofNat 64 j < MROM_BASE) := by
        rw [BitVec.lt_def]; unfold rrPcOf MROM_BASE
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hSub : (rrPcOf wIdx + BitVec.ofNat 64 j - MROM_BASE).toNat = 4 * wIdx + j := by
        have hM : MROM_BASE.toNat = 0x80000000 := by decide
        have hP : (rrPcOf wIdx + BitVec.ofNat 64 j).toNat = 0x80000000 + 4 * wIdx + j := by
          unfold rrPcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hM, hP]; omega), hP, hM]; omega
      simp only [hNotLt, ↓reduceIte, hSub, show (4 * wIdx + j) / 4 = wIdx by omega,
        show (4 * wIdx + j) % 4 = j by omega]
      rw [List.getElem?_set_self (by omega)]
    unfold readU32
    have h0 := hAt 0 (by decide); rw [BitVec.add_zero] at h0
    rw [h0, hAt 1 (by decide), hAt 2 (by decide), hAt 3 (by decide)]
    decide

private theorem rrRom_no_subword_ls :
    ∀ k : Fin 322,
      (match decodeStage3 (rrRomWord k.val) with
       | .base (.lb _ _ _) | .base (.lbu _ _ _) | .base (.lh _ _ _) | .base (.lhu _ _ _)
       | .base (.lw _ _ _) | .base (.lwu _ _ _) | .base (.sh _ _ _) | .base (.sw _ _ _) => false
       | _ => true) = true := by
  decide +kernel

private theorem rrRom_sfence_iff :
    ∀ k : Fin 322,
      (match decodeStage3 (rrRomWord k.val) with
       | .sfenceVma rs1 rs2 => (k.val == 98 || k.val == 252) && rs1 == 0#5 && rs2 == 0#5
       | _ => !(k.val == 98 || k.val == 252)) = true := by
  decide +kernel

private theorem s3ExecBody_eqModMemWalks {st1 st2 st1' st2' : Stage3State} {w : BitVec 32} {ins : Stage3Instr}
    (h1 : st1 = { st2 with mem := st1.mem, mmuWalks := st1.mmuWalks })
    (h1' : st1' = { st2' with mem := st1.mem, mmuWalks := st1'.mmuWalks })
    (hNotLS : (match ins with
      | .base (.lb _ _ _) | .base (.lbu _ _ _) | .base (.lh _ _ _) | .base (.lhu _ _ _)
      | .base (.lw _ _ _) | .base (.lwu _ _ _) | .base (.ld _ _ _)
      | .base (.sb _ _ _) | .base (.sh _ _ _) | .base (.sw _ _ _) | .base (.sd _ _ _) => false
      | _ => true) = true) :
    (s3ExecBody st1 st1' w ins).mem = st1.mem ∧
    (s3ExecBody st2 st2' w ins).mem = st2'.mem ∧
    s3ExecBody st1 st1' w ins =
      { s3ExecBody st2 st2' w ins with mem := st1.mem, mmuWalks := (s3ExecBody st1 st1' w ins).mmuWalks } := by
  generalize st1.mem = m1, st1.mmuWalks = w1, st1'.mmuWalks = w1' at h1 h1' ⊢
  subst h1; subst h1'
  have hReg : ∀ r, readReg3 { st2' with mem := m1, mmuWalks := w1' } r = readReg3 st2' r := fun _ => rfl
  have hCsrR : ∀ c, readCsr3 { st2' with mem := m1, mmuWalks := w1' } c = readCsr3 st2' c := fun _ => rfl
  have hTrap : ∀ c v,
      (trap3 { st2' with mem := m1, mmuWalks := w1' } c v).mem = m1 ∧
      (trap3 st2' c v).mem = st2'.mem ∧
      trap3 { st2' with mem := m1, mmuWalks := w1' } c v =
        { trap3 st2' c v with mem := m1, mmuWalks := (trap3 { st2' with mem := m1, mmuWalks := w1' } c v).mmuWalks } := by
    intro c v; unfold trap3; split <;> exact ⟨rfl, rfl, rfl⟩
  have hWReg : ∀ rd v,
      (writeReg3 { st2' with mem := m1, mmuWalks := w1' } rd v).mem = m1 ∧
      (writeReg3 st2' rd v).mem = st2'.mem ∧
      writeReg3 { st2' with mem := m1, mmuWalks := w1' } rd v =
        { writeReg3 st2' rd v with mem := m1, mmuWalks := w1' } := by
    intro rd v; unfold writeReg3; split <;> exact ⟨rfl, rfl, rfl⟩
  have hWCsrEq : ∀ (b : Stage3State) (w : Nat) c v,
      writeCsr3 { b with mem := m1, mmuWalks := w } c v = { writeCsr3 b c v with mem := m1, mmuWalks := w } := by
    intro b w c v; unfold writeCsr3; dsimp only
    cases (c == CSR_MSTATUS) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_MTVEC) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_MEPC) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_MCAUSE) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_MTVAL) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPCFG0) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR0) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨0, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR1) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨1, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR2) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨2, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR3) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨3, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR4) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨4, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR5) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨5, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR6) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨6, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR7) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨7, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_SATP) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_SSTATUS) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
  have hWCsrMem : ∀ (b : Stage3State) c v, (writeCsr3 b c v).mem = b.mem := by
    intro b c v; unfold writeCsr3; dsimp only
    cases (c == CSR_MSTATUS) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_MTVEC) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_MEPC) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_MCAUSE) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_MTVAL) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPCFG0) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR0) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨0, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR1) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨1, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR2) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨2, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR3) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨3, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR4) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨4, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR5) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨5, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR6) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨6, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR7) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 b.pmpcfg0 ⟨7, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_SATP) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_SSTATUS) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
  have hWCsr : ∀ (a b : Stage3State) (w : Nat) c v, a = { b with mem := m1, mmuWalks := w } →
      (writeCsr3 a c v).mem = m1 ∧ (writeCsr3 b c v).mem = b.mem ∧
      writeCsr3 a c v = { writeCsr3 b c v with mem := m1, mmuWalks := w } := by
    intro a b w c v hab; rw [hab, hWCsrEq]; exact ⟨rfl, hWCsrMem b c v, rfl⟩
  unfold s3ExecBody
  cases ins with
  | fence => exact ⟨rfl, rfl, rfl⟩
  | sfenceVma _ _ => dsimp only; split <;> first | exact hTrap _ _ | exact ⟨rfl, rfl, rfl⟩
  | sret => dsimp only; split <;> first | exact hTrap _ _ | exact ⟨rfl, rfl, rfl⟩
  | mul rd _ _ | mulhu rd _ _ | divu rd _ _ | remu rd _ _ | mulDiv _ rd _ _
  | addw rd _ _ | subw rd _ _ | sllw rd _ _ | srlw rd _ _ | sraw rd _ _ =>
    dsimp only; rw [hReg, hReg]; obtain ⟨_, _, hw⟩ := hWReg rd _; rw [hw]; exact ⟨rfl, (hWReg rd _).2.1, rfl⟩
  | addiw rd _ _ | slliw rd _ _ | srliw rd _ _ | sraiw rd _ _ =>
    dsimp only; rw [hReg]; obtain ⟨_, _, hw⟩ := hWReg rd _; rw [hw]; exact ⟨rfl, (hWReg rd _).2.1, rfl⟩
  | base b =>
    cases b with
    | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _
    | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ => cases hNotLS
    | lui rd _ | auipc rd _ =>
      dsimp only; obtain ⟨_, _, hw⟩ := hWReg rd _; rw [hw]; exact ⟨rfl, (hWReg rd _).2.1, rfl⟩
    | addi rd _ _ | slti rd _ _ | sltiu rd _ _ | xori rd _ _ | ori rd _ _ | andi rd _ _
    | slli rd _ _ | srli rd _ _ | srai rd _ _ =>
      dsimp only; rw [hReg]; obtain ⟨_, _, hw⟩ := hWReg rd _; rw [hw]; exact ⟨rfl, (hWReg rd _).2.1, rfl⟩
    | add rd _ _ | sub rd _ _ | sll rd _ _ | slt rd _ _ | sltu rd _ _ | xor rd _ _
    | srl rd _ _ | sra rd _ _ | or rd _ _ | and rd _ _ =>
      dsimp only; rw [hReg, hReg]; obtain ⟨_, _, hw⟩ := hWReg rd _; rw [hw]; exact ⟨rfl, (hWReg rd _).2.1, rfl⟩
    | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
      dsimp only; rw [hReg, hReg]; split <;> first | exact hTrap _ _ | exact ⟨rfl, rfl, rfl⟩
    | jal rd _ =>
      dsimp only; split
      · exact hTrap _ _
      · obtain ⟨_, _, hw⟩ := hWReg rd _; rw [hw]; exact ⟨rfl, (hWReg rd _).2.1, rfl⟩
    | jalr rd _ _ =>
      dsimp only; rw [hReg]; split
      · exact hTrap _ _
      · obtain ⟨_, _, hw⟩ := hWReg rd _; rw [hw]; exact ⟨rfl, (hWReg rd _).2.1, rfl⟩
    | csrrw rd _ c | csrrwi rd _ c =>
      dsimp only; rw [hCsrR]; split
      · exact hTrap _ _
      · obtain ⟨_, hmb, hw⟩ := hWReg rd _
        obtain ⟨hm1, hm2, hwc⟩ := hWCsr _ _ w1' c _ hw
        rw [hwc]; exact ⟨rfl, hm2.trans hmb, rfl⟩
    | csrrs rd _ c | csrrc rd _ c | csrrsi rd _ c | csrrci rd _ c =>
      dsimp only; rw [hCsrR]; split
      · exact hTrap _ _
      · split
        · obtain ⟨_, hmb, hw⟩ := hWReg rd _
          obtain ⟨hm1, hm2, hwc⟩ := hWCsr _ _ w1' c _ hw
          rw [hwc]; exact ⟨rfl, hm2.trans hmb, rfl⟩
        · obtain ⟨_, hmb, hw⟩ := hWReg rd _; rw [hw]; exact ⟨rfl, hmb, rfl⟩
    | ecall | ebreak | illegal _ => dsimp only; exact hTrap _ _
    | wfi => dsimp only; split <;> first | exact hTrap _ _ | exact ⟨rfl, rfl, rfl⟩
    | mret => dsimp only; split <;> first | exact hTrap _ _ | exact ⟨rfl, rfl, rfl⟩

/-- Unified single-step M-mode mutant simulation: for `wIdx ∈ {98, 252}`, preserves `ClintEqModWord wIdx`
    on `stepClint` AND tracks `tlb` on `stepClintTlb` via `stepClintTlb_mmode_refines` (no flush at `wIdx`!). -/
private theorem rr_mmode_step_eqModWord (cfg : TlbConfig) (i : Sample) {wIdx idx : Nat}
    (hw : wIdx = 98 ∨ wIdx = 252) (hIdx : idx < 322)
    {mMut mOk : ClintState} {mtMut : ClintTlbState}
    (hEqM : ClintEqModWord wIdx mMut mOk)
    (hEqT : ClintArchEqModWalks mtMut.clint mMut)
    (hPriv : mOk.irq.base.privMode = PRIV_M)
    (hMprv : mOk.irq.base.mstatus.getLsbD 17 = false)
    (hMie : mOk.irq.base.mstatus.getLsbD 3 = false)
    (hHalt : mOk.irq.base.halted = false)
    (hRom : RRRomLoaded mOk.irq.base.mem)
    (hPc : mOk.irq.base.pc = rrPcOf idx)
    (hPmp : mOk.irq.base.pmpcfg0 = 0#64 ∨ stage3PmpActive mOk.irq.base)
    (hMemSafe : idx ≠ wIdx →
      (∀ rd rs1 imm, decodeStage3 (rrRomWord idx) = .base (.ld rd rs1 imm) →
        let pa := readReg3 mOk.irq.base rs1 + imm.signExtend 64
        clintAt pa 8 ≠ none ∨ (0x80001000 ≤ pa.toNat ∧ pa.toNat + 8 < 2 ^ 64)) ∧
      (∀ rs1 rs2 imm, decodeStage3 (rrRomWord idx) = .base (.sd rs1 rs2 imm) →
        let pa := readReg3 mOk.irq.base rs1 + imm.signExtend 64
        clintAt pa 8 ≠ none ∨ (0x80001000 ≤ pa.toNat ∧ pa.toNat + 8 < 2 ^ 64)) ∧
      (∀ rs1 rs2 imm, decodeStage3 (rrRomWord idx) = .base (.sb rs1 rs2 imm) →
        let pa := readReg3 mOk.irq.base rs1 + imm.signExtend 64
        pa = UART0_BASE ∨ 0x80001000 ≤ pa.toNat)) :
    ClintEqModWord wIdx (stepClint i mMut) (stepClint i mOk) ∧
    ClintArchEqModWalks (stepClintTlb cfg i mtMut).clint (stepClint i mMut) ∧
    (stepClintTlb cfg i mtMut).tlb = (if (idx = 98 ∨ idx = 252) ∧ idx ≠ wIdx then [] else mtMut.tlb) := by
  have hwLt : wIdx < 322 := by rcases hw with rfl | rfl <;> decide
  have hmW := clintEqModWord_with hEqM
  have htW := clintArchEq_with (clintArchEq_symm hEqT)
  have hPrivM : mMut.irq.base.privMode = PRIV_M := by rw [hmW]; exact hPriv
  have hMprvM : mMut.irq.base.mstatus.getLsbD 17 = false := by rw [hmW]; exact hMprv
  have hHaltM : mMut.irq.base.halted = false := by rw [hmW]; exact hHalt
  have hPcM : mMut.irq.base.pc = rrPcOf idx := by rw [hmW]; exact hPc
  have hTakenOk := rr_taken_none_of_mie0 mOk hPriv hMie (mOk.lines i)
  have hTakenM : mMut.irq.taken (mMut.lines i) = none :=
    rr_taken_none_of_mie0 mMut hPrivM (by rw [hmW]; exact hMie) (mMut.lines i)
  have hStartsOk : mOk.starts i = true := by unfold ClintState.starts; rw [hHalt, hTakenOk]; rfl
  have hStartsM : mMut.starts i = true := by unfold ClintState.starts; rw [hHaltM, hTakenM]; rfl
  have hDram := inDramRange_rrPcOf idx hIdx
  have hGateOk : pmpGate { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } (rrPcOf idx) (rrPcOf idx) 4 .exec = .ok (rrPcOf idx) := by
    rcases hPmp with h0 | hAct
    · exact pmpGate_rrPcOf_of_zero _ hPriv h0 idx
    · exact pmpGate_rrPcOf_of_active _ hPriv hAct idx hIdx
  have hGateM : pmpGate { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } (rrPcOf idx) (rrPcOf idx) 4 .exec = .ok (rrPcOf idx) := by
    rcases hPmp with h0 | hAct
    · exact pmpGate_rrPcOf_of_zero _ hPrivM (by rw [hmW]; exact h0) idx
    · exact pmpGate_rrPcOf_of_active _ hPrivM (by rw [hmW]; exact hAct) idx hIdx
  have hGateT : pmpGate { mtMut.clint.irq.base with mcycle := mtMut.clint.irq.base.mcycle + 1 }
      mtMut.clint.irq.base.pc mtMut.clint.irq.base.pc 4 .exec = .ok (rrPcOf idx) := by
    rw [clintArchEq_pc hEqT, hPcM]
    rcases hPmp with h0 | hAct
    · exact pmpGate_rrPcOf_of_zero _ (by rw [htW]; exact hPrivM) (by rw [htW, hmW]; exact h0) idx
    · exact pmpGate_rrPcOf_of_active _ (by rw [htW]; exact hPrivM) (by rw [htW, hmW]; exact hAct) idx hIdx
  have hTlbRef := stepClintTlb_mmode_refines cfg i mtMut (by rw [htW]; exact hPrivM) (by rw [htW]; exact hMprvM)
  have hTlbArch : ClintArchEqModWalks (stepClintTlb cfg i mtMut).clint (stepClint i mMut) :=
    clintArchEq_trans hTlbRef.1 (stepClint_archEqModWalks i hEqT)
  have hTlbMem : mtMut.clint.irq.base.mem = mMut.irq.base.mem := clintArchEq_mem hEqT
  have hStartsT : mtMut.clint.starts i = true := by rw [htW]; exact hStartsM
  have hTlbEq : (stepClintTlb cfg i mtMut).tlb = (if (idx = 98 ∨ idx = 252) ∧ idx ≠ wIdx then [] else mtMut.tlb) := by
    by_cases hEqW : idx = wIdx
    · subst hEqW
      have hFalse : ((idx = 98 ∨ idx = 252) ∧ idx ≠ idx) = False := by simp
      simp only [hFalse, ↓reduceIte]
      apply hTlbRef.2.2
      intro pcPa _ hG _ rs1 rs2
      rw [hGateT] at hG; cases hG
      rw [hTlbMem, hEqM.1.2]
      have hD : decodeStage3 rrNopWord = .base (.addi 0#5 0#5 0#12) := by decide
      rw [hD]; intro hc; cases hc
    · have hW : readU32 mtMut.clint.irq.base.mem (rrPcOf idx) = rrRomWord idx := by
        rw [hTlbMem, memEqModWord_readU32_ne hwLt hIdx hEqW hEqM.1]; exact hRom idx hIdx
      have hSf := rrRom_sfence_iff ⟨idx, hIdx⟩
      by_cases hIsSf : idx = 98 ∨ idx = 252
      · split
        · apply hTlbRef.2.1 (rrPcOf idx) hStartsT hGateT hDram
          rw [hW]
          cases hD : decodeStage3 (rrRomWord idx) with
          | sfenceVma rs1 rs2 =>
            rw [hD] at hSf; simp only [Bool.and_eq_true, beq_iff_eq] at hSf
            rw [hSf.1.2, hSf.2]
          | _ => rw [hD] at hSf; rcases hIsSf with rfl | rfl <;> simp at hSf
        · rename_i hc; exact absurd ⟨hIsSf, hEqW⟩ hc
      · have hCond : ((idx = 98 ∨ idx = 252) ∧ idx ≠ wIdx) = False := by simp [hIsSf]
        simp only [hCond, ↓reduceIte]
        apply hTlbRef.2.2
        intro pcPa _ hG _ rs1 rs2
        rw [hGateT] at hG; cases hG
        rw [hW]; intro hD; rw [hD] at hSf
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSf
        exact hIsSf hSf.1.1
  refine ⟨?_, hTlbArch, hTlbEq⟩
  -- Prove `ClintEqModWord wIdx (stepClint i mMut) (stepClint i mOk)`
  have hBwOk : bumpWalk { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } =
      { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } := by unfold bumpWalk; rw [hPriv]; rfl
  have hBwM : bumpWalk { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } =
      { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } := by unfold bumpWalk; rw [hPrivM]; rfl
  have hBdOk : bumpDataWalk { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } =
      { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } := by
    unfold bumpDataWalk effectivePriv; rw [hPriv, hMprv]; rfl
  have hBdM : bumpDataWalk { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } =
      { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } := by
    unfold bumpDataWalk effectivePriv; rw [hPrivM, hMprvM]; rfl
  have hTrOk : translateStage3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } mOk.irq.base.pc 4 .exec = .ok (rrPcOf idx) := by
    rw [hPc]; unfold translateStage3
    have hC : ({ mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.privMode == PRIV_M ||
        satpMode { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.satp == SATP_MODE_BARE) = true := by
      change (mOk.irq.base.privMode == PRIV_M || _) = true; rw [hPriv]; rfl
    rw [hC]; exact hGateOk
  have hTrM : translateStage3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } mMut.irq.base.pc 4 .exec = .ok (rrPcOf idx) := by
    rw [hPcM]; unfold translateStage3
    have hC : ({ mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 }.privMode == PRIV_M ||
        satpMode { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 }.satp == SATP_MODE_BARE) = true := by
      change (mMut.irq.base.privMode == PRIV_M || _) = true; rw [hPrivM]; rfl
    rw [hC]; exact hGateM
  have hWordOk := hRom idx hIdx
  have hFwOk : PhysProofISA.Stage3Irq.fetchWord mOk.irq.base = some (rrRomWord idx) := by
    unfold PhysProofISA.Stage3Irq.fetchWord; rw [hBwOk, hTrOk]; dsimp only; rw [hDram]; simp [hWordOk]
  by_cases hEqW : idx = wIdx
  · subst hEqW
    have hD_ok : decodeStage3 (rrRomWord idx) = .sfenceVma 0#5 0#5 := by
      rcases hw with rfl | rfl <;> decide +kernel
    have hD_m : decodeStage3 rrNopWord = .base (.addi 0#5 0#5 0#12) := by decide
    have hFwM : PhysProofISA.Stage3Irq.fetchWord mMut.irq.base = some rrNopWord := by
      unfold PhysProofISA.Stage3Irq.fetchWord; rw [hBwM, hTrM]; dsimp only; rw [hDram]; simp [hEqM.1.2]
    have hCaOk : clintAccess mOk.irq.base = none := by unfold clintAccess; rw [hFwOk]; dsimp only; rw [hD_ok]; rfl
    have hIaOk : irqAccess mOk.irq.base = none := by unfold irqAccess; rw [hFwOk]; dsimp only; rw [hD_ok]; rfl
    have hCaM : clintAccess mMut.irq.base = none := by unfold clintAccess; rw [hFwM]; dsimp only; rw [hD_m]; rfl
    have hIaM : irqAccess mMut.irq.base = none := by unfold irqAccess; rw [hFwM]; dsimp only; rw [hD_m]; rfl
    have hStepOk : stepClint i mOk = { mOk with irq := { mOk.irq with base := { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1, pc := mOk.irq.base.pc + 4#64 } } } := by
      unfold stepClint; rw [hStartsOk, hCaOk]; simp only [↓reduceIte]
      have hIrq : stepIrq (mOk.lines i) mOk.irq = { mOk.irq with base := stepStage3 mOk.irq.base } := by
        unfold stepIrq; rw [hHalt, hTakenOk]; dsimp only; rw [hIaOk]; rfl
      rw [hIrq, stepStage3_eq_execBody mOk.irq.base _ (rrPcOf idx) (rrRomWord idx) hHalt hBwOk hTrOk hDram hWordOk, hD_ok]
      unfold s3ExecBody; dsimp only
      have hSfOk : sfenceIllegal mOk.irq.base.privMode mOk.irq.base.mstatus = false := by unfold sfenceIllegal; rw [hPriv]; rfl
      rw [hSfOk]; simp
    have hStepM : stepClint i mMut = { mMut with irq := { mMut.irq with base := { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1, pc := mMut.irq.base.pc + 4#64 } } } := by
      unfold stepClint; rw [hStartsM, hCaM]; simp only [↓reduceIte]
      have hIrq : stepIrq (mMut.lines i) mMut.irq = { mMut.irq with base := stepStage3 mMut.irq.base } := by
        unfold stepIrq; rw [hHaltM, hTakenM]; dsimp only; rw [hIaM]; rfl
      rw [hIrq, stepStage3_eq_execBody mMut.irq.base _ (rrPcOf idx) rrNopWord hHaltM hBwM hTrM hDram hEqM.1.2, hD_m]
      unfold s3ExecBody writeReg3; simp
    rw [hStepM, hStepOk]
    exact ⟨hEqM.1, by rw [hmW]; rfl⟩
  · have hWordM : readU32 mMut.irq.base.mem (rrPcOf idx) = rrRomWord idx :=
      (memEqModWord_readU32_ne hwLt hIdx hEqW hEqM.1).trans hWordOk
    have hFwM : PhysProofISA.Stage3Irq.fetchWord mMut.irq.base = some (rrRomWord idx) := by
      unfold PhysProofISA.Stage3Irq.fetchWord; rw [hBwM, hTrM]; dsimp only; rw [hDram]; simp [hWordM]
    have hTrDataEq : ∀ va w acc,
        translateStage3 (bumpDataWalk (PhysProofISA.Stage3Clint.running mMut.irq.base)).dataView va w acc =
        translateStage3 (bumpDataWalk (PhysProofISA.Stage3Clint.running mOk.irq.base)).dataView va w acc := by
      intro va w acc
      unfold PhysProofISA.Stage3Clint.running
      rw [hBwM, hBwOk, hBdM, hBdOk,
        translateStage3_mmode_dataView { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } hPrivM hMprvM,
        translateStage3_mmode_dataView { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } hPriv hMprv]
      rw [hmW]; rfl
    have hRegsEq : mMut.irq.base.regs = mOk.irq.base.regs := by rw [hmW]
    have hCaEq : clintAccess mMut.irq.base = clintAccess mOk.irq.base := by
      unfold clintAccess; rw [hFwM, hFwOk]; dsimp only
      have hDa : dataAccessOf mMut.irq.base (decodeStage3 (rrRomWord idx)) =
          dataAccessOf mOk.irq.base (decodeStage3 (rrRomWord idx)) := by
        unfold dataAccessOf readReg3; rw [hRegsEq]
      rw [hDa]
      cases dataAccessOf mOk.irq.base (decodeStage3 (rrRomWord idx)) with
      | none => rfl
      | some a => dsimp only; rw [hTrDataEq]
    have hIaEq : irqAccess mMut.irq.base = irqAccess mOk.irq.base := by
      have hCsr : csrAccessOf mMut.irq.base (decodeStage3 (rrRomWord idx)) =
          csrAccessOf mOk.irq.base (decodeStage3 (rrRomWord idx)) := by
        unfold csrAccessOf readReg3; rw [hRegsEq]
      unfold irqAccess; rw [hFwM, hFwOk]; dsimp only; rw [hCsr, hPrivM, hPriv]
    have hWmem : ∀ (st : Stage3State) rd v, (writeReg3 st rd v).mem = st.mem :=
      fun st rd v => by unfold writeReg3; split <;> rfl
    have hTrapMem : ∀ (st : Stage3State) c v, (trap3 st c v).mem = st.mem :=
      fun st c v => by unfold trap3; split <;> rfl
    unfold stepClint; rw [hStartsM, hStartsOk, hCaEq]; simp only [↓reduceIte]
    cases hCa : clintAccess mOk.irq.base with
    | some x =>
      rcases x with ⟨a, r, p⟩
      dsimp only; unfold ClintState.access
      unfold PhysProofISA.Stage3Clint.running; rw [hBwM, hBwOk, hBdM, hBdOk]
      split
      · refine ⟨hEqM.1, ?_⟩
        rw [hmW]; cases r <;> rfl
      · refine ⟨?_, ?_⟩
        · dsimp only; rw [hWmem, hWmem]; exact hEqM.1
        · rw [hmW]; unfold writeReg3; split <;> rfl
    | none =>
      dsimp only
      have hIrqOk : stepIrq (mOk.lines i) mOk.irq =
          match irqAccess mOk.irq.base with
          | some a => mOk.irq.access (mOk.lines i) a
          | none => { mOk.irq with base := stepStage3 mOk.irq.base } := by
        unfold stepIrq; rw [hHalt, hTakenOk]; rfl
      have hIrqM : stepIrq (mMut.lines i) mMut.irq =
          match irqAccess mMut.irq.base with
          | some a => mMut.irq.access (mMut.lines i) a
          | none => { mMut.irq with base := stepStage3 mMut.irq.base } := by
        unfold stepIrq; rw [hHaltM, hTakenM]; rfl
      rw [hIrqM, hIrqOk, hIaEq]
      cases hIa : irqAccess mOk.irq.base with
      | some a =>
        dsimp only; unfold IrqState.access
        refine ⟨?_, ?_⟩
        · dsimp only; rw [hWmem, hWmem]; exact hEqM.1
        · rw [hmW]; unfold writeReg3; split <;> rfl
      | none =>
        dsimp only
        rw [stepStage3_eq_execBody mMut.irq.base _ (rrPcOf idx) (rrRomWord idx) hHaltM hBwM hTrM hDram hWordM,
            stepStage3_eq_execBody mOk.irq.base _ (rrPcOf idx) (rrRomWord idx) hHalt hBwOk hTrOk hDram hWordOk]
        have hNoSub := rrRom_no_subword_ls ⟨idx, hIdx⟩
        obtain ⟨hSafeLd, hSafeSd, hSafeSb⟩ := hMemSafe hEqW
        have hNonLS : ∀ (ins : Stage3Instr),
            (match ins with
              | .base (.lb _ _ _) | .base (.lbu _ _ _) | .base (.lh _ _ _) | .base (.lhu _ _ _)
              | .base (.lw _ _ _) | .base (.lwu _ _ _) | .base (.ld _ _ _)
              | .base (.sb _ _ _) | .base (.sh _ _ _) | .base (.sw _ _ _) | .base (.sd _ _ _) => false
              | _ => true) = true →
            ClintEqModWord wIdx
              { mMut with irq := { mMut.irq with base := s3ExecBody mMut.irq.base { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } (rrRomWord idx) ins } }
              { mOk with irq := { mOk.irq with base := s3ExecBody mOk.irq.base { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } (rrRomWord idx) ins } } := by
          intro ins hNotLS
          obtain ⟨hm1, hm2, heq⟩ := s3ExecBody_eqModMemWalks
            (st1 := mMut.irq.base) (st2 := mOk.irq.base)
            (st1' := { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 })
            (st2' := { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 })
            (w := rrRomWord idx) (ins := ins) (by rw [hmW]) (by rw [hmW]) hNotLS
          refine ⟨?_, ?_⟩
          · dsimp only; rw [hm1, hm2]; exact hEqM.1
          · unfold ClintArchEqModWalks; dsimp only; rw [heq]; rw [hmW]
        cases hD : decodeStage3 (rrRomWord idx) with
        | base b =>
          rw [hD] at hNoSub
          cases b with
          | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | sh _ _ _ | sw _ _ _ => cases hNoSub
          | ld rd rs1 imm =>
            unfold s3ExecBody doLoad3; dsimp only; rw [hBdM, hBdOk]
            have hVaEq : readReg3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } rs1 + imm.signExtend 64 =
                readReg3 mOk.irq.base rs1 + imm.signExtend 64 := by unfold readReg3; dsimp only; rw [hRegsEq]
            have hTrEq : translateStage3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 }.dataView
                (readReg3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .read =
                translateStage3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                (readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .read := by
              rw [translateStage3_mmode_dataView { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } hPrivM hMprvM,
                  translateStage3_mmode_dataView { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } hPriv hMprv, hmW]; rfl
            rw [hTrEq]
            cases hTr : translateStage3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                (readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .read with
            | pageFault | misaligned =>
              dsimp only; refine ⟨by dsimp only; rw [hTrapMem, hTrapMem]; exact hEqM.1, ?_⟩; rw [hmW]; unfold trap3; split <;> rfl
            | accessFault =>
              dsimp only
              have hAfa : accessFaultAddr3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 }.dataView
                  (readReg3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .read =
                  accessFaultAddr3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                  (readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .read := by
                unfold accessFaultAddr3
                rw [hVaEq]
                have hTr1 : translateStage3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 }.dataView
                    (readReg3 mOk.irq.base rs1 + imm.signExtend 64) 1 .read =
                    translateStage3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                    (readReg3 mOk.irq.base rs1 + imm.signExtend 64) 1 .read := by
                  rw [translateStage3_mmode_dataView { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } hPrivM hMprvM,
                      translateStage3_mmode_dataView { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } hPriv hMprv, hmW]; rfl
                rw [hTr1]; rw [hmW]; rfl
              rw [hAfa]; refine ⟨by dsimp only; rw [hTrapMem, hTrapMem]; exact hEqM.1, ?_⟩; rw [hmW]; unfold trap3; split <;> rfl
            | ok pa =>
              dsimp only
              have hPaEq : pa = readReg3 mOk.irq.base rs1 + imm.signExtend 64 := by
                rw [translateStage3_mmode_dataView { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } hPriv hMprv] at hTr
                unfold pmpGate at hTr
                split at hTr
                · split at hTr <;> cases hTr
                · split at hTr <;> cases hTr; rfl
              have hNotClint : clintAt pa 8 = none := by
                unfold clintAccess at hCa; rw [hFwOk] at hCa; dsimp only at hCa; rw [hD] at hCa
                dsimp only [dataAccessOf] at hCa; unfold PhysProofISA.Stage3Clint.running at hCa
                rw [hBwOk, hBdOk] at hCa
                have hTr' : translateStage3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                    (readReg3 mOk.irq.base rs1 + imm.signExtend 64) 8 .read = .ok pa := hTr
                rw [hTr'] at hCa; dsimp only at hCa
                cases hc : clintAt pa 8 with
                | none => rfl
                | some _ => rw [hc] at hCa; cases hCa
              have hRng : 0x80001000 ≤ pa.toNat ∧ pa.toNat + 8 < 2 ^ 64 := by
                rcases hSafeLd rd rs1 imm hD with hC | hR
                · exact absurd hNotClint (by rw [← hPaEq] at hC; exact hC)
                · rw [← hPaEq] at hR; exact hR
              change ClintEqModWord wIdx
                { mMut with irq := { mMut.irq with base :=
                    (if inDramRange pa 8 then
                      { writeReg3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } rd (readU64 mMut.irq.base.mem pa) with pc := mMut.irq.base.pc + 4#64 }
                    else trap3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } CAUSE_LOAD_FAULT (readReg3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } rs1 + imm.signExtend 64)) } }
                { mOk with irq := { mOk.irq with base :=
                    (if inDramRange pa 8 then
                      { writeReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rd (readU64 mOk.irq.base.mem pa) with pc := mOk.irq.base.pc + 4#64 }
                    else trap3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } CAUSE_LOAD_FAULT (readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs1 + imm.signExtend 64)) } }
              cases inDramRange pa 8 with
              | true =>
                simp only [↓reduceIte]
                have hVal : readU64 mMut.irq.base.mem pa = readU64 mOk.irq.base.mem pa :=
                  memEqModWord_readU64_ge hwLt hEqM.1 hRng.1 hRng.2
                rw [hVal]
                refine ⟨?_, ?_⟩
                · dsimp only; rw [hWmem, hWmem]; exact hEqM.1
                · rw [hmW]; unfold writeReg3; split <;> rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                refine ⟨by dsimp only; rw [hTrapMem, hTrapMem]; exact hEqM.1, ?_⟩; rw [hmW]; unfold trap3; split <;> rfl
          | sd rs1 rs2 imm =>
            unfold s3ExecBody doStore3; dsimp only; rw [hBdM, hBdOk]
            have hVaEq : readReg3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } rs1 + imm.signExtend 64 =
                readReg3 mOk.irq.base rs1 + imm.signExtend 64 := by unfold readReg3; dsimp only; rw [hRegsEq]
            have hValEq : readReg3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } rs2 =
                readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs2 := by unfold readReg3; dsimp only; rw [hRegsEq]
            have hTrEq : translateStage3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 }.dataView
                (readReg3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .write =
                translateStage3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                (readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .write := by
              rw [translateStage3_mmode_dataView { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } hPrivM hMprvM,
                  translateStage3_mmode_dataView { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } hPriv hMprv, hmW]; rfl
            rw [hTrEq, hValEq]
            cases hTr : translateStage3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                (readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .write with
            | pageFault | misaligned =>
              dsimp only; refine ⟨by dsimp only; rw [hTrapMem, hTrapMem]; exact hEqM.1, ?_⟩; rw [hmW]; unfold trap3; split <;> rfl
            | accessFault =>
              dsimp only
              have hAfa : accessFaultAddr3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 }.dataView
                  (readReg3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .write =
                  accessFaultAddr3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                  (readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .write := by
                unfold accessFaultAddr3; rw [hVaEq]
                have hTr1 : translateStage3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 }.dataView
                    (readReg3 mOk.irq.base rs1 + imm.signExtend 64) 1 .write =
                    translateStage3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                    (readReg3 mOk.irq.base rs1 + imm.signExtend 64) 1 .write := by
                  rw [translateStage3_mmode_dataView { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } hPrivM hMprvM,
                      translateStage3_mmode_dataView { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } hPriv hMprv, hmW]; rfl
                rw [hTr1]; rw [hmW]; rfl
              rw [hAfa]; refine ⟨by dsimp only; rw [hTrapMem, hTrapMem]; exact hEqM.1, ?_⟩; rw [hmW]; unfold trap3; split <;> rfl
            | ok pa =>
              dsimp only
              have hPaEq : pa = readReg3 mOk.irq.base rs1 + imm.signExtend 64 := by
                rw [translateStage3_mmode_dataView { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } hPriv hMprv] at hTr
                unfold pmpGate at hTr
                split at hTr
                · split at hTr <;> cases hTr
                · split at hTr <;> cases hTr; rfl
              have hNotClint : clintAt pa 8 = none := by
                unfold clintAccess at hCa; rw [hFwOk] at hCa; dsimp only at hCa; rw [hD] at hCa
                dsimp only [dataAccessOf] at hCa; unfold PhysProofISA.Stage3Clint.running at hCa
                rw [hBwOk, hBdOk] at hCa
                have hTr' : translateStage3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                    (readReg3 mOk.irq.base rs1 + imm.signExtend 64) 8 .write = .ok pa := hTr
                rw [hTr'] at hCa; dsimp only at hCa
                cases hc : clintAt pa 8 with
                | none => rfl
                | some _ => rw [hc] at hCa; cases hCa
              have hRng : 0x80001000 ≤ pa.toNat ∧ pa.toNat + 8 < 2 ^ 64 := by
                rcases hSafeSd rs1 rs2 imm hD with hC | hR
                · exact absurd hNotClint (by rw [← hPaEq] at hC; exact hC)
                · rw [← hPaEq] at hR; exact hR
              change ClintEqModWord wIdx
                { mMut with irq := { mMut.irq with base :=
                    (if inDramRange pa 8 then
                      { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1, mem := writeU64 mMut.irq.base.mem pa (readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs2), pc := mMut.irq.base.pc + 4#64 }
                    else trap3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } CAUSE_STORE_FAULT (readReg3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } rs1 + imm.signExtend 64)) } }
                { mOk with irq := { mOk.irq with base :=
                    (if inDramRange pa 8 then
                      { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1, mem := writeU64 mOk.irq.base.mem pa (readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs2), pc := mOk.irq.base.pc + 4#64 }
                    else trap3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } CAUSE_STORE_FAULT (readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs1 + imm.signExtend 64)) } }
              cases inDramRange pa 8 with
              | true =>
                simp only [↓reduceIte]
                exact ⟨memEqModWord_writeU64_ge hwLt hEqM.1 hRng.1 hRng.2 _, by rw [hmW]; rfl⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                refine ⟨by dsimp only; rw [hTrapMem, hTrapMem]; exact hEqM.1, ?_⟩; rw [hmW]; unfold trap3; split <;> rfl
          | sb rs1 rs2 imm =>
            unfold s3ExecBody doStore3; dsimp only; rw [hBdM, hBdOk]
            have hVaEq : readReg3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } rs1 + imm.signExtend 64 =
                readReg3 mOk.irq.base rs1 + imm.signExtend 64 := by unfold readReg3; dsimp only; rw [hRegsEq]
            have hValEq : readReg3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } rs2 =
                readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs2 := by unfold readReg3; dsimp only; rw [hRegsEq]
            have hTrEq : translateStage3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 }.dataView
                (readReg3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 1 .write =
                translateStage3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                (readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 1 .write := by
              rw [translateStage3_mmode_dataView { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } hPrivM hMprvM,
                  translateStage3_mmode_dataView { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } hPriv hMprv, hmW]; rfl
            rw [hTrEq, hValEq]
            cases hTr : translateStage3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                (readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 1 .write with
            | pageFault | misaligned =>
              dsimp only; refine ⟨by dsimp only; rw [hTrapMem, hTrapMem]; exact hEqM.1, ?_⟩; rw [hmW]; unfold trap3; split <;> rfl
            | accessFault =>
              dsimp only
              have hAfa : accessFaultAddr3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 }.dataView
                  (readReg3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 1 .write =
                  accessFaultAddr3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                  (readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 1 .write := by
                unfold accessFaultAddr3; rw [hVaEq]
                have hTr1 : translateStage3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 }.dataView
                    (readReg3 mOk.irq.base rs1 + imm.signExtend 64) 1 .write =
                    translateStage3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                    (readReg3 mOk.irq.base rs1 + imm.signExtend 64) 1 .write := by
                  rw [translateStage3_mmode_dataView { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } hPrivM hMprvM,
                      translateStage3_mmode_dataView { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } hPriv hMprv, hmW]; rfl
                rw [hTr1]; rw [hmW]; rfl
              rw [hAfa]; refine ⟨by dsimp only; rw [hTrapMem, hTrapMem]; exact hEqM.1, ?_⟩; rw [hmW]; unfold trap3; split <;> rfl
            | ok pa =>
              dsimp only
              have hPaEq : pa = readReg3 mOk.irq.base rs1 + imm.signExtend 64 := by
                rw [translateStage3_mmode_dataView { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } hPriv hMprv] at hTr
                unfold pmpGate at hTr
                split at hTr
                · split at hTr <;> cases hTr
                · split at hTr <;> cases hTr; rfl
              have hSbSafe := hSafeSb rs1 rs2 imm hD
              rw [← hPaEq] at hSbSafe
              let vByte := (readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs2).extractLsb' 0 8
              change ClintEqModWord wIdx
                { mMut with irq := { mMut.irq with base :=
                    (match storeBytePhys3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } pa vByte with
                    | some st2 => { st2 with pc := mMut.irq.base.pc + 4#64 }
                    | none => trap3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } CAUSE_STORE_FAULT (readReg3 { mMut.irq.base with mcycle := mMut.irq.base.mcycle + 1 } rs1 + imm.signExtend 64)) } }
                { mOk with irq := { mOk.irq with base :=
                    (match storeBytePhys3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } pa vByte with
                    | some st2 => { st2 with pc := mOk.irq.base.pc + 4#64 }
                    | none => trap3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } CAUSE_STORE_FAULT (readReg3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } rs1 + imm.signExtend 64)) } }
              unfold storeBytePhys3
              cases hUart : (pa == UART0_BASE) with
              | true => simp only [↓reduceIte]; exact ⟨hEqM.1, by rw [hmW]; rfl⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases (UART0_BASE < pa && pa < UART0_BASE + 8#64) with
                | true => simp only [↓reduceIte]; exact ⟨hEqM.1, by rw [hmW]; rfl⟩
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases inDram pa with
                  | true =>
                    simp only [↓reduceIte]
                    rcases hSbSafe with rfl | hLo
                    · exact absurd (by decide : (UART0_BASE == UART0_BASE) = true) (by rw [hUart]; decide)
                    · exact ⟨memEqModWord_writeByte_ge hwLt hEqM.1 hLo _, by rw [hmW]; rfl⟩
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ⟨by dsimp only; rw [hTrapMem, hTrapMem]; exact hEqM.1, by rw [hmW]; unfold trap3; split <;> rfl⟩
          | _ => exact hNonLS _ rfl
        | _ => exact hNonLS _ rfl

/-- Address invariant for boot prefix `0..61`, ensuring every `sb`/`sd` writes in `[0x80001000, 0x8000F000)`. -/
private def pre62T0Val (idx : Nat) : Option (BitVec 64) :=
  if idx == 1 || idx == 2 || (7 ≤ idx && idx ≤ 11) then some 0x80008000#64
  else if 12 ≤ idx && idx ≤ 14 then some 0x80009000#64
  else if 15 ≤ idx && idx ≤ 20 then some 0x8000A000#64
  else if 21 ≤ idx && idx ≤ 24 then some 0x8000B000#64
  else if 25 ≤ idx && idx ≤ 27 then some 0x8000C000#64
  else if 28 ≤ idx && idx ≤ 34 then some 0x8000D000#64
  else if idx == 35 then some 0x80001088#64
  else if 36 ≤ idx && idx ≤ 62 then some 0x80001000#64
  else none

private def Pre62AddrInv (idx : Nat) (m : ClintState) : Prop :=
  (1 ≤ idx ∧ idx ≤ 4 → 0x80008000 ≤ (m.irq.base.regs 5#5).toNat ∧ (m.irq.base.regs 5#5).toNat < 0x8000E000 ∧ (m.irq.base.regs 5#5).toNat % 8 = 0) ∧
  (idx = 5 → 0x80008000 ≤ (m.irq.base.regs 5#5).toNat ∧ (m.irq.base.regs 5#5).toNat ≤ 0x8000E000 ∧ (m.irq.base.regs 5#5).toNat % 8 = 0) ∧
  (idx = 6 → m.irq.base.regs 5#5 = 0x8000E000#64) ∧
  (2 ≤ idx ∧ idx ≤ 6 → m.irq.base.regs 7#5 = 0x6000#64) ∧
  (3 ≤ idx ∧ idx ≤ 5 → m.irq.base.regs 6#5 = 0x8000E000#64) ∧
  (8 ≤ idx ∧ idx ≤ 34 → m.irq.base.regs 7#5 = 0x1000#64) ∧
  (∀ v, pre62T0Val idx = some v → m.irq.base.regs 5#5 = v) ∧
  (54 ≤ idx ∧ idx ≤ 56 → 0x80001100 ≤ (m.irq.base.regs 6#5).toNat ∧ (m.irq.base.regs 6#5).toNat < 0x80001300 ∧ (m.irq.base.regs 6#5).toNat % 8 = 0) ∧
  (idx = 57 → 0x80001100 ≤ (m.irq.base.regs 6#5).toNat ∧ (m.irq.base.regs 6#5).toNat ≤ 0x80001300 ∧ (m.irq.base.regs 6#5).toNat % 8 = 0) ∧
  (55 ≤ idx ∧ idx ≤ 57 → m.irq.base.regs 7#5 = 0x80001300#64)

private def rrPre62AddrWordOk (idx : Nat) : Bool :=
  match decodeStage3 (rrRomWord idx) with
  | .base (.lui rd imm20) =>
    (rd != 5#5) &&
    (if 3 ≤ idx && idx ≤ 5 then rd != 6#5 else true) &&
    (if 54 ≤ idx && idx ≤ 57 then rd != 6#5 else true) &&
    (if 2 ≤ idx && idx ≤ 6 then rd != 7#5 else true) &&
    (if 8 ≤ idx && idx ≤ 34 then rd != 7#5 else true) &&
    (if 55 ≤ idx && idx ≤ 57 then rd != 7#5 else true) &&
    (if idx == 1 then rd == 7#5 && imm20 == 6#20 else true) &&
    (if idx == 7 then rd == 7#5 && imm20 == 1#20 else true)
  | .base (.auipc rd imm20) =>
    (idx == 0 && rd == 5#5 && imm20 == 8#20) ||
    (idx == 34 && rd == 5#5 && imm20 == 1#20)
  | .base (.addi rd rs1 imm12) =>
    (if idx == 4 then rd == 5#5 && rs1 == 5#5 && imm12 == 8#12
     else if idx == 35 then rd == 5#5 && rs1 == 5#5 && imm12 == (-136#12)
     else if idx == 53 then rd == 6#5 && rs1 == 5#5 && imm12 == 0x100#12
     else if idx == 54 then rd == 7#5 && rs1 == 5#5 && imm12 == 0x300#12
     else if idx == 56 then rd == 6#5 && rs1 == 6#5 && imm12 == 8#12
     else rd != 5#5 && rd != 7#5 && (if (3 ≤ idx && idx ≤ 5) || (54 ≤ idx && idx ≤ 57) then rd != 6#5 else true))
  | .base (.ori rd _ _) | .base (.slli rd _ _) =>
    rd != 5#5 && rd != 7#5 && (if (3 ≤ idx && idx ≤ 5) || (54 ≤ idx && idx ≤ 57) then rd != 6#5 else true)
  | .base (.add rd rs1 rs2) =>
    (if idx == 2 then rd == 6#5 && rs1 == 5#5 && rs2 == 7#5
     else if idx == 11 || idx == 14 || idx == 20 || idx == 24 || idx == 27 then rd == 5#5 && rs1 == 5#5 && rs2 == 7#5
     else rd != 5#5 && rd != 7#5 && (if (3 ≤ idx && idx ≤ 5) || (54 ≤ idx && idx ≤ 57) then rd != 6#5 else true))
  | .base (.sub rd rs1 rs2) =>
    (if idx == 6 then rd == 5#5 && rs1 == 5#5 && rs2 == 7#5
     else rd != 5#5 && rd != 7#5 && (if (3 ≤ idx && idx ≤ 5) || (54 ≤ idx && idx ≤ 57) then rd != 6#5 else true))
  | .base (.sb rs1 _ imm12) => idx == 37 && rs1 == 5#5 && imm12 == 0#12
  | .base (.sd rs1 _ imm12) =>
    let off := BitVec.signExtend 64 imm12
    (idx == 3 && rs1 == 5#5 && imm12 == 0#12) ||
    (idx == 55 && rs1 == 6#5 && imm12 == 0#12) ||
    (10 ≤ idx && idx != 35 && rs1 == 5#5 && decide (off.toNat ≤ 0x200))
  | .base (.bne rs1 rs2 off) =>
    (idx == 5 && rs1 == 5#5 && rs2 == 6#5 && off == (-8#13)) ||
    (idx == 57 && rs1 == 6#5 && rs2 == 7#5 && off == (-8#13))
  | _ => false

private theorem rrPre62AddrWordOk_all : ∀ k : Fin 62, rrPre62AddrWordOk k.val = true := by
  decide +kernel

private theorem pre62T0Val_ge10 : ∀ k : Fin 62, 10 ≤ k.val → k.val ≠ 35 →
    (match pre62T0Val k.val with
     | some v => decide (0x80001000 ≤ v.toNat) && decide (v.toNat ≤ 0x8000D000)
     | none => false) = true := by
  decide +kernel

private theorem pre62T0Val_step_eq : ∀ k : Fin 62,
    k.val ≠ 0 → k.val ≠ 2 → k.val ≠ 6 → k.val ≠ 11 → k.val ≠ 14 → k.val ≠ 20 →
    k.val ≠ 24 → k.val ≠ 27 → k.val ≠ 34 → k.val ≠ 35 →
    pre62T0Val k.val = pre62T0Val (k.val + 1) := by
  decide +kernel

private theorem rrPre62_addr_step (i : Sample) {m : ClintState} {idx : Nat} (hIdx : idx < 62)
    (hPriv : m.irq.base.privMode = PRIV_M) (hHalt : m.irq.base.halted = false)
    (hMs : m.irq.base.mstatus = 0x0000000A00001800#64) (hMtvec : m.irq.base.mtvec = 0#64)
    (hCfg : m.irq.base.pmpcfg0 = 0#64) (hRom : RRRomLoaded m.irq.base.mem)
    (hPc : m.irq.base.pc = rrPcOf idx) (hNotTr : (stepClint i m).irq.base.trapped = false)
    (hAddr : Pre62AddrInv idx m) :
    (∀ rd rs1 imm, decodeStage3 (rrRomWord idx) = .base (.ld rd rs1 imm) → False) ∧
    (∀ rs1 rs2 imm, decodeStage3 (rrRomWord idx) = .base (.sd rs1 rs2 imm) →
      0x80001000 ≤ (readReg3 m.irq.base rs1 + imm.signExtend 64).toNat ∧
      (readReg3 m.irq.base rs1 + imm.signExtend 64).toNat + 8 < 2 ^ 64) ∧
    (∀ rs1 rs2 imm, decodeStage3 (rrRomWord idx) = .base (.sb rs1 rs2 imm) →
      0x80001000 ≤ (readReg3 m.irq.base rs1 + imm.signExtend 64).toNat) ∧
    (∀ idx', idx' ≤ 62 → (stepClint i m).irq.base.pc = rrPcOf idx' → Pre62AddrInv idx' (stepClint i m)) := by
  have hW := rrPre62AddrWordOk_all ⟨idx, hIdx⟩
  unfold rrPre62AddrWordOk at hW
  have hSafeSd : ∀ rs1 rs2 imm, decodeStage3 (rrRomWord idx) = .base (.sd rs1 rs2 imm) →
      0x80001000 ≤ (readReg3 m.irq.base rs1 + imm.signExtend 64).toNat ∧
      (readReg3 m.irq.base rs1 + imm.signExtend 64).toNat + 8 < 2 ^ 64 := by
    intro rs1 rs2 imm hD; rw [hD] at hW
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hW
    rcases hW with (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨⟨hGe10, hNe35⟩, rfl⟩, hOff⟩
    · have ht0 := hAddr.1 ⟨by omega, by omega⟩
      change 0x80001000 ≤ (m.irq.base.regs 5#5 + BitVec.signExtend 64 0#12).toNat ∧
        (m.irq.base.regs 5#5 + BitVec.signExtend 64 0#12).toNat + 8 < 2 ^ 64
      rw [show BitVec.signExtend 64 0#12 = 0#64 by decide, BitVec.add_zero]; omega
    · have ht1 := hAddr.2.2.2.2.2.2.2.1 ⟨by omega, by omega⟩
      change 0x80001000 ≤ (m.irq.base.regs 6#5 + BitVec.signExtend 64 0#12).toNat ∧
        (m.irq.base.regs 6#5 + BitVec.signExtend 64 0#12).toNat + 8 < 2 ^ 64
      rw [show BitVec.signExtend 64 0#12 = 0#64 by decide, BitVec.add_zero]; omega
    · have hv : 0x80001000 ≤ (m.irq.base.regs 5#5).toNat ∧ (m.irq.base.regs 5#5).toNat ≤ 0x8000D000 := by
        have hP := pre62T0Val_ge10 ⟨idx, hIdx⟩ hGe10 hNe35
        cases hV : pre62T0Val idx with
        | none => rw [hV] at hP; cases hP
        | some v =>
          rw [hV] at hP; simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
          rw [hAddr.2.2.2.2.2.2.1 v hV]; exact hP
      change 0x80001000 ≤ (m.irq.base.regs 5#5 + BitVec.signExtend 64 imm).toNat ∧
        (m.irq.base.regs 5#5 + BitVec.signExtend 64 imm).toNat + 8 < 2 ^ 64
      rw [BitVec.toNat_add]; omega
  have hSafeSb : ∀ rs1 rs2 imm, decodeStage3 (rrRomWord idx) = .base (.sb rs1 rs2 imm) →
      0x80001000 ≤ (readReg3 m.irq.base rs1 + imm.signExtend 64).toNat := by
    intro rs1 rs2 imm hD; rw [hD] at hW
    simp only [Bool.and_eq_true, beq_iff_eq] at hW
    rcases hW with ⟨⟨rfl, rfl⟩, rfl⟩
    have ht0 : m.irq.base.regs 5#5 = 0x80001000#64 := hAddr.2.2.2.2.2.2.1 0x80001000#64 (by decide)
    change 0x80001000 ≤ (m.irq.base.regs 5#5 + BitVec.signExtend 64 0#12).toNat
    rw [ht0]; decide
  refine ⟨(fun rd rs1 imm hD => by rw [hD] at hW; cases hW), hSafeSd, hSafeSb, ?_⟩
  intro idx' hIdx' hPc'
  have hMprv : m.irq.base.mstatus.getLsbD 17 = false := by rw [hMs]; decide
  have hMie : m.irq.base.mstatus.getLsbD 3 = false := by rw [hMs]; decide
  have hTaken := rr_taken_none_of_mie0 m hPriv hMie (m.lines i)
  have hStarts : m.starts i = true := by unfold ClintState.starts; rw [hHalt, hTaken]; rfl
  have hBw : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } =
      { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by unfold bumpWalk; rw [hPriv]; rfl
  have hBd : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } =
      { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
    unfold bumpDataWalk effectivePriv; rw [hPriv, hMprv]; rfl
  have hGate := pmpGate_rrPcOf_of_zero { m.irq.base with mcycle := m.irq.base.mcycle + 1 } hPriv hCfg idx
  have hTrM : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } m.irq.base.pc 4 .exec = .ok (rrPcOf idx) := by
    rw [hPc]; unfold translateStage3
    have hC : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 }.privMode == PRIV_M ||
        satpMode { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.satp == SATP_MODE_BARE) = true := by
      change (m.irq.base.privMode == PRIV_M || _) = true; rw [hPriv]; rfl
    rw [hC]; exact hGate
  have hDram := inDramRange_rrPcOf idx (by omega)
  have hWord := hRom idx (by omega)
  have hSucc := rrPcOf_succ idx
  have hFw : PhysProofISA.Stage3Irq.fetchWord m.irq.base = some (rrRomWord idx) := by
    unfold PhysProofISA.Stage3Irq.fetchWord; rw [hBw, hTrM]; dsimp only; rw [hDram]; simp [hWord]
  have hCa : clintAccess m.irq.base = none := by
    unfold clintAccess; rw [hFw]; dsimp only
    cases hD : decodeStage3 (rrRomWord idx) with
    | base b =>
      rw [hD] at hW
      cases b with
      | sd rs1 rs2 imm =>
        dsimp only [dataAccessOf]; unfold PhysProofISA.Stage3Clint.running; rw [hBw, hBd]
        rw [translateStage3_mmode_dataView { m.irq.base with mcycle := m.irq.base.mcycle + 1 } hPriv hMprv]
        have hRng := hSafeSd rs1 rs2 imm hD
        cases ht : pmpGate { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
            (readReg3 m.irq.base rs1 + imm.signExtend 64) (readReg3 m.irq.base rs1 + imm.signExtend 64) 8 .write with
        | ok pa =>
          have hPaEq : pa = readReg3 m.irq.base rs1 + imm.signExtend 64 := by
            unfold pmpGate at ht; split at ht
            · split at ht <;> cases ht
            · split at ht <;> cases ht; rfl
          subst hPaEq; dsimp only
          have hNc : clintAt (readReg3 m.irq.base rs1 + imm.signExtend 64) 8 = none := by
            unfold clintAt MTIMECMP_ADDR MTIME_ADDR
            have h1 : readReg3 m.irq.base rs1 + imm.signExtend 64 ≠ 0x02004000#64 := fun e => by
              have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
            have h2 : readReg3 m.irq.base rs1 + imm.signExtend 64 ≠ 0x0200BFF8#64 := fun e => by
              have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
            simp [h1, h2]
          rw [hNc]; rfl
        | _ => rfl
      | sb _ _ _ => rfl
      | lui _ _ | auipc _ _ | addi _ _ _ | ori _ _ _ | slli _ _ _ | add _ _ _ | sub _ _ _ | bne _ _ _ => rfl
      | _ => cases hW
    | _ => rw [hD] at hW; cases hW
  have hIa : irqAccess m.irq.base = none := by
    unfold irqAccess; rw [hFw]; dsimp only
    cases hD : decodeStage3 (rrRomWord idx) with
    | base b => rw [hD] at hW; cases b <;> first | cases hW | rfl
    | _ => rw [hD] at hW; cases hW
  have hStep : stepClint i m =
      let st' := s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 }
        (rrRomWord idx) (decodeStage3 (rrRomWord idx))
      { m with irq := { m.irq with base := st' } } := by
    unfold stepClint; rw [hStarts, hCa]; simp only [↓reduceIte]
    have hIrq : stepIrq (m.lines i) m.irq = { m.irq with base := stepStage3 m.irq.base } := by
      unfold stepIrq; rw [hHalt, hTaken]; dsimp only; rw [hIa]; rfl
    rw [hIrq, stepStage3_eq_execBody m.irq.base _ (rrPcOf idx) (rrRomWord idx) hHalt hBw hTrM hDram hWord]
  have hPcInj : ∀ a b, a ≤ 62 → b ≤ 62 → rrPcOf a = rrPcOf b → a = b := fun a b ha hb he => by
    have hN := congrArg BitVec.toNat he; unfold rrPcOf at hN; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hN; omega
  have hNoTrap : ∀ c v, stepClint i m = { m with irq := { m.irq with base := trap3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } c v } } → False := by
    intro c v he; have ht : (stepClint i m).irq.base.trapped = true := by rw [he]; unfold trap3; simp [hMtvec]
    rw [ht] at hNotTr; cases hNotTr
  have hKeepRegs : ∀ (hNext : idx' = idx + 1) (rd : BitVec 5) (val : BitVec 64),
      (∀ r, (stepClint i m).irq.base.regs r = (writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd val).regs r) →
      (rd ≠ 5#5 → idx ≠ 0 → idx ≠ 4 → idx ≠ 5 → idx ≠ 6 → idx ≠ 11 → idx ≠ 14 → idx ≠ 20 → idx ≠ 24 → idx ≠ 27 → idx ≠ 34 → idx ≠ 35 →
       (3 ≤ idx ∧ idx ≤ 5 → rd ≠ 6#5) → (54 ≤ idx ∧ idx ≤ 57 → rd ≠ 6#5) →
       (2 ≤ idx ∧ idx ≤ 6 → rd ≠ 7#5) → (8 ≤ idx ∧ idx ≤ 34 → rd ≠ 7#5) → (55 ≤ idx ∧ idx ≤ 57 → rd ≠ 7#5) →
       idx ≠ 1 → idx ≠ 2 → idx ≠ 7 → idx ≠ 53 → idx ≠ 54 → idx ≠ 56 → idx ≠ 57 →
       Pre62AddrInv idx' (stepClint i m)) := by
    intro hNext rd val hR hN5 h0 h4 h5 h6 h11 h14 h20 h24 h27 h34 h35 hN6a hN6b hN7a hN7b hN7c h1 h2 h7 h53 h54 h56 h57
    subst hNext
    have hr5 : (stepClint i m).irq.base.regs 5#5 = m.irq.base.regs 5#5 := by rw [hR]; exact writeReg3_other_rr _ rd 5#5 val hN5
    refine ⟨(fun h => by rw [hr5]; exact hAddr.1 (by omega)),
            (fun h => by omega),
            (fun h => by omega),
            (fun h => by rw [hR, writeReg3_other_rr _ rd 7#5 val (hN7a (by omega))]; exact hAddr.2.2.2.1 (by omega)),
            (fun h => by rw [hR, writeReg3_other_rr _ rd 6#5 val (hN6a (by omega))]; exact hAddr.2.2.2.2.1 (by omega)),
            (fun h => by rw [hR, writeReg3_other_rr _ rd 7#5 val (hN7b (by omega))]; exact hAddr.2.2.2.2.2.1 (by omega)),
            (fun v hv => by
              rw [hr5]; apply hAddr.2.2.2.2.2.2.1 v
              rw [pre62T0Val_step_eq ⟨idx, hIdx⟩ h0 h2 h6 h11 h14 h20 h24 h27 h34 h35]; exact hv),
            (fun h => by rw [hR, writeReg3_other_rr _ rd 6#5 val (hN6b (by omega))]; exact hAddr.2.2.2.2.2.2.2.1 (by omega)),
            (fun h => by omega),
            (fun h => by rw [hR, writeReg3_other_rr _ rd 7#5 val (hN7c (by omega))]; exact hAddr.2.2.2.2.2.2.2.2.2 (by omega))⟩
  cases hD : decodeStage3 (rrRomWord idx) with
  | base b =>
    rw [hD] at hW hStep
    cases b with
    | lui rd imm20 =>
      unfold s3ExecBody at hStep; dsimp only at hStep
      have hNext : idx' = idx + 1 := hPcInj idx' (idx + 1) hIdx' (by omega) (by rw [← hPc', hStep]; dsimp only; rw [hPc, hSucc])
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hW
      rcases hW with ⟨⟨⟨⟨⟨⟨⟨hN5, hN6a⟩, hN6b⟩, hN7a⟩, hN7b⟩, hN7c⟩, hI1⟩, hI7⟩
      have hR : ∀ r, (stepClint i m).irq.base.regs r = (writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd (BitVec.signExtend 64 (imm20 ++ 0#12))).regs r :=
        fun r => by rw [hStep]
      by_cases h1 : idx = 1
      · subst h1; subst hNext; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hI1; rcases hI1 with ⟨rfl, rfl⟩
        refine ⟨(fun _ => by rw [hR, writeReg3_other_rr _ 7#5 5#5 _ (by decide)]; exact hAddr.1 (by omega)),
                (fun h => by omega), (fun h => by omega),
                (fun _ => by rw [hR]; unfold writeReg3; simp only [show (7#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]; decide),
                (fun h => by omega), (fun h => by omega),
                (fun v hv => by
                  rw [show pre62T0Val (1 + 1) = some 0x80008000#64 by decide] at hv; cases hv
                  rw [hR, writeReg3_other_rr _ 7#5 5#5 _ (by decide)]
                  exact hAddr.2.2.2.2.2.2.1 0x80008000#64 (by decide)),
                (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
      · by_cases h7 : idx = 7
        · subst h7; subst hNext; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hI7; rcases hI7 with ⟨rfl, rfl⟩
          refine ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                  (fun _ => by rw [hR]; unfold writeReg3; simp only [show (7#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]; decide),
                  (fun v hv => by
                    rw [show pre62T0Val (7 + 1) = some 0x80008000#64 by decide] at hv; cases hv
                    rw [hR, writeReg3_other_rr _ 7#5 5#5 _ (by decide)]
                    exact hAddr.2.2.2.2.2.2.1 0x80008000#64 (by decide)),
                  (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
        · have hSpec : idx ≠ 0 ∧ idx ≠ 2 ∧ idx ≠ 4 ∧ idx ≠ 5 ∧ idx ≠ 6 ∧ idx ≠ 11 ∧ idx ≠ 14 ∧ idx ≠ 20 ∧ idx ≠ 24 ∧ idx ≠ 27 ∧ idx ≠ 34 ∧ idx ≠ 35 ∧ idx ≠ 53 ∧ idx ≠ 54 ∧ idx ≠ 56 ∧ idx ≠ 57 := by
            have hK : ∀ j ∈ ([0, 2, 4, 5, 6, 11, 14, 20, 24, 27, 34, 35, 53, 54, 56, 57] : List Nat),
                (match decodeStage3 (rrRomWord j) with | .base (.lui _ _) => false | _ => true) = true := by decide +kernel
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              (intro he; have hj := hK idx (by rw [he]; simp); rw [hD] at hj; cases hj)
          exact hKeepRegs hNext rd _ hR hN5 hSpec.1 hSpec.2.2.1 hSpec.2.2.2.1 hSpec.2.2.2.2.1
            hSpec.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.1
            hSpec.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.1
            (fun h => by simp [h.1, h.2] at hN6a; exact hN6a)
            (fun h => by simp [h.1, h.2] at hN6b; exact hN6b) (fun h => by simp [h.1, h.2] at hN7a; exact hN7a)
            (fun h => by simp [h.1, h.2] at hN7b; exact hN7b) (fun h => by simp [h.1, h.2] at hN7c; exact hN7c)
            h1 hSpec.2.1 h7 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    | auipc rd imm20 =>
      unfold s3ExecBody at hStep; dsimp only at hStep
      have hNext : idx' = idx + 1 := hPcInj idx' (idx + 1) hIdx' (by omega) (by rw [← hPc', hStep]; dsimp only; rw [hPc, hSucc])
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hW
      rcases hW with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
      · subst hNext
        have hVal : (stepClint i m).irq.base.regs 5#5 = 0x80008000#64 := by
          rw [hStep]; dsimp only; rw [hPc]; unfold writeReg3 rrPcOf
          simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]; decide
        refine ⟨(fun _ => by rw [hVal]; decide),
                (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                (fun v hv => by rw [show pre62T0Val (0 + 1) = some 0x80008000#64 by decide] at hv; cases hv; exact hVal),
                (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
      · subst hNext
        have hVal : (stepClint i m).irq.base.regs 5#5 = 0x80001088#64 := by
          rw [hStep]; dsimp only; rw [hPc]; unfold writeReg3 rrPcOf
          simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]; decide
        refine ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                (fun v hv => by rw [show pre62T0Val (34 + 1) = some 0x80001088#64 by decide] at hv; cases hv; exact hVal),
                (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
    | addi rd rs1 imm12 =>
      unfold s3ExecBody at hStep; dsimp only at hStep
      have hNext : idx' = idx + 1 := hPcInj idx' (idx + 1) hIdx' (by omega) (by rw [← hPc', hStep]; dsimp only; rw [hPc, hSucc])
      have hR : ∀ r, (stepClint i m).irq.base.regs r = (writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd
          (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rs1 + BitVec.signExtend 64 imm12)).regs r := fun _ => by rw [hStep]
      by_cases h4 : idx = 4
      · subst h4; subst hNext; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hW
        rcases hW with ⟨⟨rfl, rfl⟩, rfl⟩
        have ht0 := hAddr.1 ⟨by decide, by decide⟩
        refine ⟨(fun h => by omega),
                (fun _ => by
                  rw [hR]; unfold writeReg3; simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                  change 0x80008000 ≤ (m.irq.base.regs 5#5 + BitVec.signExtend 64 8#12).toNat ∧
                    (m.irq.base.regs 5#5 + BitVec.signExtend 64 8#12).toNat ≤ 0x8000E000 ∧
                    (m.irq.base.regs 5#5 + BitVec.signExtend 64 8#12).toNat % 8 = 0
                  rw [show BitVec.signExtend 64 8#12 = 8#64 by decide, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
                (fun h => by omega),
                (fun _ => by rw [hR, writeReg3_other_rr _ 5#5 7#5 _ (by decide)]; exact hAddr.2.2.2.1 (by decide)),
                (fun _ => by rw [hR, writeReg3_other_rr _ 5#5 6#5 _ (by decide)]; exact hAddr.2.2.2.2.1 (by decide)),
                (fun h => by omega), (fun v hv => by rw [show pre62T0Val (4 + 1) = none by decide] at hv; cases hv),
                (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
      · by_cases h35 : idx = 35
        · subst h35; subst hNext; simp only [show (35 == 4) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hW
          rcases hW with ⟨⟨rfl, rfl⟩, rfl⟩
          have ht0 : m.irq.base.regs 5#5 = 0x80001088#64 := hAddr.2.2.2.2.2.2.1 0x80001088#64 (by decide)
          refine ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                  (fun v hv => by
                    rw [show pre62T0Val (35 + 1) = some 0x80001000#64 by decide] at hv; cases hv
                    rw [hR]; unfold writeReg3; simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                    change m.irq.base.regs 5#5 + BitVec.signExtend 64 (-136#12) = 0x80001000#64
                    rw [ht0]; decide),
                  (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
        · by_cases h53 : idx = 53
          · subst h53; subst hNext; simp only [show (53 == 4) = false by decide, show (53 == 35) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hW
            rcases hW with ⟨⟨rfl, rfl⟩, rfl⟩
            have ht0 : m.irq.base.regs 5#5 = 0x80001000#64 := hAddr.2.2.2.2.2.2.1 0x80001000#64 (by decide)
            refine ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                    (fun v hv => by
                      rw [show pre62T0Val (53 + 1) = some 0x80001000#64 by decide] at hv; cases hv
                      rw [hR, writeReg3_other_rr _ 6#5 5#5 _ (by decide)]; exact ht0),
                    (fun _ => by
                      rw [hR]; unfold writeReg3; simp only [show (6#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                      change 0x80001100 ≤ (m.irq.base.regs 5#5 + BitVec.signExtend 64 0x100#12).toNat ∧
                        (m.irq.base.regs 5#5 + BitVec.signExtend 64 0x100#12).toNat < 0x80001300 ∧
                        (m.irq.base.regs 5#5 + BitVec.signExtend 64 0x100#12).toNat % 8 = 0
                      rw [ht0]; decide),
                    (fun h => by omega), (fun h => by omega)⟩
          · by_cases h54 : idx = 54
            · subst h54; subst hNext; simp only [show (54 == 4) = false by decide, show (54 == 35) = false by decide, show (54 == 53) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hW
              rcases hW with ⟨⟨rfl, rfl⟩, rfl⟩
              have ht0 : m.irq.base.regs 5#5 = 0x80001000#64 := hAddr.2.2.2.2.2.2.1 0x80001000#64 (by decide)
              refine ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                      (fun v hv => by
                        rw [show pre62T0Val (54 + 1) = some 0x80001000#64 by decide] at hv; cases hv
                        rw [hR, writeReg3_other_rr _ 7#5 5#5 _ (by decide)]; exact ht0),
                      (fun _ => by rw [hR, writeReg3_other_rr _ 7#5 6#5 _ (by decide)]; exact hAddr.2.2.2.2.2.2.2.1 (by decide)),
                      (fun h => by omega),
                      (fun _ => by
                        rw [hR]; unfold writeReg3; simp only [show (7#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                        change m.irq.base.regs 5#5 + BitVec.signExtend 64 0x300#12 = 0x80001300#64
                        rw [ht0]; decide)⟩
            · by_cases h56 : idx = 56
              · subst h56; subst hNext; simp only [show (56 == 4) = false by decide, show (56 == 35) = false by decide, show (56 == 53) = false by decide, show (56 == 54) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hW
                rcases hW with ⟨⟨rfl, rfl⟩, rfl⟩
                have ht0 : m.irq.base.regs 5#5 = 0x80001000#64 := hAddr.2.2.2.2.2.2.1 0x80001000#64 (by decide)
                have ht1 := hAddr.2.2.2.2.2.2.2.1 ⟨by decide, by decide⟩
                refine ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                        (fun v hv => by
                          rw [show pre62T0Val (56 + 1) = some 0x80001000#64 by decide] at hv; cases hv
                          rw [hR, writeReg3_other_rr _ 6#5 5#5 _ (by decide)]; exact ht0),
                        (fun h => by omega),
                        (fun _ => by
                          rw [hR]; unfold writeReg3; simp only [show (6#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                          change 0x80001100 ≤ (m.irq.base.regs 6#5 + BitVec.signExtend 64 8#12).toNat ∧
                            (m.irq.base.regs 6#5 + BitVec.signExtend 64 8#12).toNat ≤ 0x80001300 ∧
                            (m.irq.base.regs 6#5 + BitVec.signExtend 64 8#12).toNat % 8 = 0
                          rw [show BitVec.signExtend 64 8#12 = 8#64 by decide, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
                        (fun _ => by rw [hR, writeReg3_other_rr _ 6#5 7#5 _ (by decide)]; exact hAddr.2.2.2.2.2.2.2.2.2 (by decide))⟩
              · simp only [show (idx == 4) = false from beq_false_of_ne h4, show (idx == 35) = false from beq_false_of_ne h35,
                  show (idx == 53) = false from beq_false_of_ne h53, show (idx == 54) = false from beq_false_of_ne h54,
                  show (idx == 56) = false from beq_false_of_ne h56, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hW
                have hSpec : idx ≠ 0 ∧ idx ≠ 1 ∧ idx ≠ 2 ∧ idx ≠ 5 ∧ idx ≠ 6 ∧ idx ≠ 7 ∧ idx ≠ 11 ∧ idx ≠ 14 ∧ idx ≠ 20 ∧ idx ≠ 24 ∧ idx ≠ 27 ∧ idx ≠ 34 ∧ idx ≠ 57 := by
                  have hK : ∀ j ∈ ([0, 1, 2, 5, 6, 7, 11, 14, 20, 24, 27, 34, 57] : List Nat),
                      (match decodeStage3 (rrRomWord j) with | .base (.addi _ _ _) => false | _ => true) = true := by decide +kernel
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                    (intro he; have hj := hK idx (by rw [he]; simp); rw [hD] at hj; cases hj)
                exact hKeepRegs hNext rd _ hR hW.1.1 hSpec.1 h4 hSpec.2.2.2.1 hSpec.2.2.2.2.1
                  hSpec.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.1
                  hSpec.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.1 h35
                  (fun h => by have := hW.2; simp [h.1, h.2] at this; exact this)
                  (fun h => by have := hW.2; simp [h.1, h.2] at this; exact this)
                  (fun _ => hW.1.2) (fun _ => hW.1.2) (fun _ => hW.1.2)
                  hSpec.2.1 hSpec.2.2.1 hSpec.2.2.2.2.2.1 h53 h54 h56 hSpec.2.2.2.2.2.2.2.2.2.2.2.2
    | ori rd _ _ | slli rd _ _ =>
      unfold s3ExecBody at hStep; dsimp only at hStep
      have hNext : idx' = idx + 1 := hPcInj idx' (idx + 1) hIdx' (by omega) (by rw [← hPc', hStep]; dsimp only; rw [hPc, hSucc])
      simp only [Bool.and_eq_true, bne_iff_ne] at hW
      have hSpec : idx ≠ 0 ∧ idx ≠ 1 ∧ idx ≠ 2 ∧ idx ≠ 4 ∧ idx ≠ 5 ∧ idx ≠ 6 ∧ idx ≠ 7 ∧ idx ≠ 11 ∧ idx ≠ 14 ∧ idx ≠ 20 ∧ idx ≠ 24 ∧ idx ≠ 27 ∧ idx ≠ 34 ∧ idx ≠ 35 ∧ idx ≠ 53 ∧ idx ≠ 54 ∧ idx ≠ 56 ∧ idx ≠ 57 := by
        have hK : ∀ j ∈ ([0, 1, 2, 4, 5, 6, 7, 11, 14, 20, 24, 27, 34, 35, 53, 54, 56, 57] : List Nat),
            (match decodeStage3 (rrRomWord j) with | .base (.ori _ _ _) | .base (.slli _ _ _) => false | _ => true) = true := by decide +kernel
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (intro he; have hj := hK idx (by rw [he]; simp); rw [hD] at hj; cases hj)
      exact hKeepRegs hNext rd _ (fun _ => by rw [hStep]) hW.1.1 hSpec.1 hSpec.2.2.2.1 hSpec.2.2.2.2.1 hSpec.2.2.2.2.2.1
        hSpec.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.1
        hSpec.2.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (fun h => by have := hW.2; simp [h.1, h.2] at this; exact this)
        (fun h => by have := hW.2; simp [h.1, h.2] at this; exact this)
        (fun _ => hW.1.2) (fun _ => hW.1.2) (fun _ => hW.1.2)
        hSpec.2.1 hSpec.2.2.1 hSpec.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    | add rd rs1 rs2 =>
      unfold s3ExecBody at hStep; dsimp only at hStep
      have hNext : idx' = idx + 1 := hPcInj idx' (idx + 1) hIdx' (by omega) (by rw [← hPc', hStep]; dsimp only; rw [hPc, hSucc])
      have hR : ∀ r, (stepClint i m).irq.base.regs r = (writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd
          (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rs1 + readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rs2)).regs r :=
        fun _ => by rw [hStep]
      by_cases h2 : idx = 2
      · subst h2; subst hNext; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hW
        rcases hW with ⟨⟨rfl, rfl⟩, rfl⟩
        have ht0 : m.irq.base.regs 5#5 = 0x80008000#64 := hAddr.2.2.2.2.2.2.1 0x80008000#64 (by decide)
        have ht2 : m.irq.base.regs 7#5 = 0x6000#64 := hAddr.2.2.2.1 ⟨by decide, by decide⟩
        refine ⟨(fun _ => by rw [hR, writeReg3_other_rr _ 6#5 5#5 _ (by decide), ht0]; decide),
                (fun h => by omega), (fun h => by omega),
                (fun _ => by rw [hR, writeReg3_other_rr _ 6#5 7#5 _ (by decide)]; exact ht2),
                (fun _ => by
                  rw [hR]; unfold writeReg3; simp only [show (6#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                  change m.irq.base.regs 5#5 + m.irq.base.regs 7#5 = 0x8000E000#64
                  rw [ht0, ht2]; decide),
                (fun h => by omega), (fun v hv => by rw [show pre62T0Val (2 + 1) = none by decide] at hv; cases hv),
                (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
      · by_cases hStepT0 : idx = 11 ∨ idx = 14 ∨ idx = 20 ∨ idx = 24 ∨ idx = 27
        · have hCond : (idx == 2) = false := beq_false_of_ne h2
          have hCond2 : (idx == 11 || idx == 14 || idx == 20 || idx == 24 || idx == 27) = true := by
            rcases hStepT0 with rfl | rfl | rfl | rfl | rfl <;> decide
          simp only [hCond, hCond2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hW
          rcases hW with ⟨⟨rfl, rfl⟩, rfl⟩
          subst hNext
          have ht2 : m.irq.base.regs 7#5 = 0x1000#64 := hAddr.2.2.2.2.2.1 (by rcases hStepT0 with rfl | rfl | rfl | rfl | rfl <;> omega)
          rcases hStepT0 with rfl | rfl | rfl | rfl | rfl
          · refine ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                    (fun _ => by rw [hR, writeReg3_other_rr _ 5#5 7#5 _ (by decide)]; exact ht2),
                    (fun v hv => by
                      rw [show pre62T0Val (11 + 1) = some 0x80009000#64 by decide] at hv; cases hv
                      have ht0 := hAddr.2.2.2.2.2.2.1 0x80008000#64 (by decide)
                      rw [hR]; unfold writeReg3; simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                      change m.irq.base.regs 5#5 + m.irq.base.regs 7#5 = 0x80009000#64; rw [ht0, ht2]; decide),
                    (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
          · refine ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                    (fun _ => by rw [hR, writeReg3_other_rr _ 5#5 7#5 _ (by decide)]; exact ht2),
                    (fun v hv => by
                      rw [show pre62T0Val (14 + 1) = some 0x8000A000#64 by decide] at hv; cases hv
                      have ht0 := hAddr.2.2.2.2.2.2.1 0x80009000#64 (by decide)
                      rw [hR]; unfold writeReg3; simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                      change m.irq.base.regs 5#5 + m.irq.base.regs 7#5 = 0x8000A000#64; rw [ht0, ht2]; decide),
                    (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
          · refine ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                    (fun _ => by rw [hR, writeReg3_other_rr _ 5#5 7#5 _ (by decide)]; exact ht2),
                    (fun v hv => by
                      rw [show pre62T0Val (20 + 1) = some 0x8000B000#64 by decide] at hv; cases hv
                      have ht0 := hAddr.2.2.2.2.2.2.1 0x8000A000#64 (by decide)
                      rw [hR]; unfold writeReg3; simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                      change m.irq.base.regs 5#5 + m.irq.base.regs 7#5 = 0x8000B000#64; rw [ht0, ht2]; decide),
                    (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
          · refine ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                    (fun _ => by rw [hR, writeReg3_other_rr _ 5#5 7#5 _ (by decide)]; exact ht2),
                    (fun v hv => by
                      rw [show pre62T0Val (24 + 1) = some 0x8000C000#64 by decide] at hv; cases hv
                      have ht0 := hAddr.2.2.2.2.2.2.1 0x8000B000#64 (by decide)
                      rw [hR]; unfold writeReg3; simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                      change m.irq.base.regs 5#5 + m.irq.base.regs 7#5 = 0x8000C000#64; rw [ht0, ht2]; decide),
                    (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
          · refine ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                    (fun _ => by rw [hR, writeReg3_other_rr _ 5#5 7#5 _ (by decide)]; exact ht2),
                    (fun v hv => by
                      rw [show pre62T0Val (27 + 1) = some 0x8000D000#64 by decide] at hv; cases hv
                      have ht0 := hAddr.2.2.2.2.2.2.1 0x8000C000#64 (by decide)
                      rw [hR]; unfold writeReg3; simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                      change m.irq.base.regs 5#5 + m.irq.base.regs 7#5 = 0x8000D000#64; rw [ht0, ht2]; decide),
                    (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
        · have hCond : (idx == 2) = false := beq_false_of_ne h2
          have hCond2 : (idx == 11 || idx == 14 || idx == 20 || idx == 24 || idx == 27) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
          simp only [hCond, hCond2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hW
          have hSpec : idx ≠ 0 ∧ idx ≠ 1 ∧ idx ≠ 4 ∧ idx ≠ 5 ∧ idx ≠ 6 ∧ idx ≠ 7 ∧ idx ≠ 34 ∧ idx ≠ 35 ∧ idx ≠ 53 ∧ idx ≠ 54 ∧ idx ≠ 56 ∧ idx ≠ 57 := by
            have hK : ∀ j ∈ ([0, 1, 4, 5, 6, 7, 34, 35, 53, 54, 56, 57] : List Nat),
                (match decodeStage3 (rrRomWord j) with | .base (.add _ _ _) => false | _ => true) = true := by decide +kernel
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              (intro he; have hj := hK idx (by rw [he]; simp); rw [hD] at hj; cases hj)
          exact hKeepRegs hNext rd _ hR hW.1.1 hSpec.1 hSpec.2.2.1 hSpec.2.2.2.1 hSpec.2.2.2.2.1
            (by omega) (by omega) (by omega) (by omega) (by omega)
            hSpec.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.1
            (fun h => by have := hW.2; simp [h.1, h.2] at this; exact this)
            (fun h => by have := hW.2; simp [h.1, h.2] at this; exact this)
            (fun _ => hW.1.2) (fun _ => hW.1.2) (fun _ => hW.1.2)
            hSpec.2.1 h2 hSpec.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.1
            hSpec.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2
    | sub rd rs1 rs2 =>
      unfold s3ExecBody at hStep; dsimp only at hStep
      have hNext : idx' = idx + 1 := hPcInj idx' (idx + 1) hIdx' (by omega) (by rw [← hPc', hStep]; dsimp only; rw [hPc, hSucc])
      have hR : ∀ r, (stepClint i m).irq.base.regs r = (writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd
          (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rs1 - readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rs2)).regs r :=
        fun _ => by rw [hStep]
      by_cases h6 : idx = 6
      · subst h6; subst hNext; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hW
        rcases hW with ⟨⟨rfl, rfl⟩, rfl⟩
        have ht0 : m.irq.base.regs 5#5 = 0x8000E000#64 := hAddr.2.2.1 rfl
        have ht2 : m.irq.base.regs 7#5 = 0x6000#64 := hAddr.2.2.2.1 ⟨by decide, by decide⟩
        refine ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                (fun v hv => by
                  rw [show pre62T0Val (6 + 1) = some 0x80008000#64 by decide] at hv; cases hv
                  rw [hR]; unfold writeReg3; simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                  change m.irq.base.regs 5#5 - m.irq.base.regs 7#5 = 0x80008000#64
                  rw [ht0, ht2]; decide),
                (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
      · simp only [show (idx == 6) = false from beq_false_of_ne h6, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hW
        have hSpec : idx ≠ 0 ∧ idx ≠ 1 ∧ idx ≠ 2 ∧ idx ≠ 4 ∧ idx ≠ 5 ∧ idx ≠ 7 ∧ idx ≠ 11 ∧ idx ≠ 14 ∧ idx ≠ 20 ∧ idx ≠ 24 ∧ idx ≠ 27 ∧ idx ≠ 34 ∧ idx ≠ 35 ∧ idx ≠ 53 ∧ idx ≠ 54 ∧ idx ≠ 56 ∧ idx ≠ 57 := by
          have hK : ∀ j ∈ ([0, 1, 2, 4, 5, 7, 11, 14, 20, 24, 27, 34, 35, 53, 54, 56, 57] : List Nat),
              (match decodeStage3 (rrRomWord j) with | .base (.sub _ _ _) => false | _ => true) = true := by decide +kernel
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (intro he; have hj := hK idx (by rw [he]; simp); rw [hD] at hj; cases hj)
        exact hKeepRegs hNext rd _ hR hW.1.1 hSpec.1 hSpec.2.2.2.1 hSpec.2.2.2.2.1 h6
          hSpec.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.1
          hSpec.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.1
          (fun h => by have := hW.2; simp [h.1, h.2] at this; exact this)
          (fun h => by have := hW.2; simp [h.1, h.2] at this; exact this)
          (fun _ => hW.1.2) (fun _ => hW.1.2) (fun _ => hW.1.2)
          hSpec.2.1 hSpec.2.2.1 hSpec.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    | sb rs1 rs2 imm12 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hW; rcases hW with ⟨⟨rfl, rfl⟩, rfl⟩
      generalize hst1 : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 } : Stage3State) = st1 at hStep
      have hBdS : bumpDataWalk st1 = st1 := by rw [← hst1]; exact hBd
      unfold s3ExecBody doStore3 at hStep; dsimp only at hStep; rw [hBdS] at hStep
      cases hTrS : translateStage3 st1.dataView (readReg3 st1 5#5 + BitVec.signExtend 64 0#12) 1 .write with
      | pageFault | accessFault | misaligned =>
        rw [hTrS] at hStep; dsimp only at hStep; rw [← hst1] at hStep; exact absurd hStep (hNoTrap _ _)
      | ok pa =>
        rw [hTrS] at hStep; dsimp only at hStep
        cases hSb : storeBytePhys3 st1 pa ((readReg3 st1 rs2).extractLsb' 0 8) with
        | none =>
          rw [hSb] at hStep; dsimp only at hStep; rw [← hst1] at hStep; exact absurd hStep (hNoTrap _ _)
        | some st2 =>
          have hBase : (stepClint i m).irq.base = { st2 with pc := m.irq.base.pc + 4#64 } := by rw [hStep, hSb]; rfl
          have hR2 : st2.regs = m.irq.base.regs := by
            unfold storeBytePhys3 at hSb
            split at hSb
            · cases hSb; rw [← hst1]
            · split at hSb
              · cases hSb; rw [← hst1]
              · split at hSb
                · cases hSb; rw [← hst1]
                · cases hSb
          have hNext : idx' = 38 := hPcInj idx' 38 hIdx' (by decide) (by rw [← hPc', hBase]; dsimp only; rw [hPc, hSucc])
          subst hNext
          refine ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                  (fun v hv => by
                    rw [show pre62T0Val 38 = some 0x80001000#64 by decide] at hv; cases hv
                    rw [hBase]; dsimp only; rw [hR2]
                    exact hAddr.2.2.2.2.2.2.1 0x80001000#64 (by decide)),
                  (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
    | sd rs1 rs2 imm12 =>
      unfold s3ExecBody doStore3 at hStep; dsimp only at hStep; rw [hBd] at hStep
      cases hTrS : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
          (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rs1 + BitVec.signExtend 64 imm12) 8 .write with
      | pageFault | accessFault | misaligned => rw [hTrS] at hStep; dsimp only at hStep; exact absurd hStep (hNoTrap _ _)
      | ok pa =>
        rw [hTrS] at hStep; dsimp only at hStep
        cases hInD : inDramRange pa 8 with
        | false => rw [hInD] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep; exact absurd hStep (hNoTrap _ _)
        | true =>
          rw [hInD] at hStep; simp only [↓reduceIte] at hStep
          have hNext : idx' = idx + 1 := hPcInj idx' (idx + 1) hIdx' (by omega) (by rw [← hPc', hStep]; dsimp only; rw [hPc, hSucc])
          have hSpec : idx ≠ 0 ∧ idx ≠ 1 ∧ idx ≠ 2 ∧ idx ≠ 4 ∧ idx ≠ 5 ∧ idx ≠ 6 ∧ idx ≠ 7 ∧ idx ≠ 11 ∧ idx ≠ 14 ∧ idx ≠ 20 ∧ idx ≠ 24 ∧ idx ≠ 27 ∧ idx ≠ 34 ∧ idx ≠ 35 ∧ idx ≠ 53 ∧ idx ≠ 54 ∧ idx ≠ 56 ∧ idx ≠ 57 := by
            have hK : ∀ j ∈ ([0, 1, 2, 4, 5, 6, 7, 11, 14, 20, 24, 27, 34, 35, 53, 54, 56, 57] : List Nat),
                (match decodeStage3 (rrRomWord j) with | .base (.sd _ _ _) => false | _ => true) = true := by decide +kernel
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              (intro he; have hj := hK idx (by rw [he]; simp); rw [hD] at hj; cases hj)
          exact hKeepRegs hNext 0#5 0#64 (fun _ => by rw [hStep]; rfl) (by decide) hSpec.1 hSpec.2.2.2.1 hSpec.2.2.2.2.1 hSpec.2.2.2.2.2.1
            hSpec.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.1
            hSpec.2.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
            hSpec.2.1 hSpec.2.2.1 hSpec.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    | bne rs1 rs2 off =>
      unfold s3ExecBody at hStep; dsimp only at hStep
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hW
      rcases hW with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      · have hTgt : m.irq.base.pc + BitVec.signExtend 64 (-8#13) = rrPcOf 3 := by rw [hPc]; unfold rrPcOf; decide
        have hAl : jumpMisaligned (m.irq.base.pc + BitVec.signExtend 64 (-8#13)) = false := by rw [hTgt]; decide
        rw [hAl, hTgt] at hStep; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hStep
        have ht0 := hAddr.2.1 rfl
        have ht1 : m.irq.base.regs 6#5 = 0x8000E000#64 := hAddr.2.2.2.2.1 ⟨by decide, by decide⟩
        have ht2 : m.irq.base.regs 7#5 = 0x6000#64 := hAddr.2.2.2.1 ⟨by decide, by decide⟩
        by_cases hEq : m.irq.base.regs 5#5 = 0x8000E000#64
        · have hB : (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 5#5 !=
              readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 6#5) = false := by
            change (m.irq.base.regs 5#5 != m.irq.base.regs 6#5) = false; rw [hEq, ht1]; decide
          rw [hB] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep
          have hNext : idx' = 6 := hPcInj idx' 6 hIdx' (by decide) (by rw [← hPc', hStep]; dsimp only; rw [hPc, hSucc])
          subst hNext
          refine ⟨(fun h => by omega), (fun h => by omega), (fun _ => by rw [hStep]; exact hEq),
                  (fun _ => by rw [hStep]; exact ht2), (fun h => by omega), (fun h => by omega),
                  (fun v hv => by rw [show pre62T0Val 6 = none by decide] at hv; cases hv),
                  (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
        · have hB : (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 5#5 !=
              readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 6#5) = true := by
            change (m.irq.base.regs 5#5 != m.irq.base.regs 6#5) = true; rw [ht1, bne_iff_ne]; exact hEq
          rw [hB] at hStep; simp only [↓reduceIte] at hStep
          have hNext : idx' = 3 := hPcInj idx' 3 hIdx' (by decide) (by rw [← hPc', hStep])
          subst hNext
          have hLt : (m.irq.base.regs 5#5).toNat < 0x8000E000 := by
            have hNeN : (m.irq.base.regs 5#5).toNat ≠ 0x8000E000 := fun e => hEq (BitVec.eq_of_toNat_eq e)
            omega
          refine ⟨(fun _ => by rw [hStep]; exact ⟨ht0.1, hLt, ht0.2.2⟩),
                  (fun h => by omega), (fun h => by omega),
                  (fun _ => by rw [hStep]; exact ht2), (fun _ => by rw [hStep]; exact ht1),
                  (fun h => by omega), (fun v hv => by rw [show pre62T0Val 3 = none by decide] at hv; cases hv),
                  (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
      · have hTgt : m.irq.base.pc + BitVec.signExtend 64 (-8#13) = rrPcOf 55 := by rw [hPc]; unfold rrPcOf; decide
        have hAl : jumpMisaligned (m.irq.base.pc + BitVec.signExtend 64 (-8#13)) = false := by rw [hTgt]; decide
        rw [hAl, hTgt] at hStep; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hStep
        have ht0 : m.irq.base.regs 5#5 = 0x80001000#64 := hAddr.2.2.2.2.2.2.1 0x80001000#64 (by decide)
        have ht1 := hAddr.2.2.2.2.2.2.2.2.1 rfl
        have ht2 : m.irq.base.regs 7#5 = 0x80001300#64 := hAddr.2.2.2.2.2.2.2.2.2 ⟨by decide, by decide⟩
        by_cases hEq : m.irq.base.regs 6#5 = 0x80001300#64
        · have hB : (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 6#5 !=
              readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 7#5) = false := by
            change (m.irq.base.regs 6#5 != m.irq.base.regs 7#5) = false; rw [hEq, ht2]; decide
          rw [hB] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep
          have hNext : idx' = 58 := hPcInj idx' 58 hIdx' (by decide) (by rw [← hPc', hStep]; dsimp only; rw [hPc, hSucc])
          subst hNext
          refine ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                  (fun v hv => by rw [show pre62T0Val 58 = some 0x80001000#64 by decide] at hv; cases hv; rw [hStep]; exact ht0),
                  (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩
        · have hB : (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 6#5 !=
              readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 7#5) = true := by
            change (m.irq.base.regs 6#5 != m.irq.base.regs 7#5) = true; rw [ht2, bne_iff_ne]; exact hEq
          rw [hB] at hStep; simp only [↓reduceIte] at hStep
          have hNext : idx' = 55 := hPcInj idx' 55 hIdx' (by decide) (by rw [← hPc', hStep])
          subst hNext
          have hLt : (m.irq.base.regs 6#5).toNat < 0x80001300 := by
            have hNeN : (m.irq.base.regs 6#5).toNat ≠ 0x80001300 := fun e => hEq (BitVec.eq_of_toNat_eq e)
            omega
          refine ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
                  (fun v hv => by rw [show pre62T0Val 55 = some 0x80001000#64 by decide] at hv; cases hv; rw [hStep]; exact ht0),
                  (fun _ => by rw [hStep]; exact ⟨ht1.1, hLt, ht1.2.2⟩),
                  (fun h => by omega), (fun _ => by rw [hStep]; exact ht2)⟩
    | _ => cases hW
  | _ => rw [hD] at hW; cases hW

private theorem rr_handler_mut_step (cfg : TlbConfig) (i : Sample) {wIdx : Nat} {s0 : BitVec 64}
    {tlb0 : List HwTlbEntry} {idx : Nat} {mOk mMut : ClintState} {mtOk mtMut : ClintTlbState}
    (hw : wIdx = 98 ∨ wIdx = 252) (h : RRHandlerInv cfg s0 tlb0 idx mOk mtOk)
    (hEqM : ClintEqModWord wIdx mMut mOk) (hEqT : ClintArchEqModWalks mtMut.clint mMut) :
    ClintEqModWord wIdx (stepClint i mMut) (stepClint i mOk) ∧
    ClintArchEqModWalks (stepClintTlb cfg i mtMut).clint (stepClint i mMut) ∧
    (stepClintTlb cfg i mtMut).tlb = (if idx = 252 ∧ wIdx ≠ 252 then [] else mtMut.tlb) := by
  have hMprv : mOk.irq.base.mstatus.getLsbD 17 = false := by rw [h.mstatus]; decide
  have hMie : mOk.irq.base.mstatus.getLsbD 3 = false := by rw [h.mstatus]; decide
  have hInst := rrHandlerInstr_ok ⟨idx - 102, by have := h.idxLo; have := h.idxHi; omega⟩
  rw [show 102 + (idx - 102) = idx by have := h.idxLo; omega] at hInst
  unfold rrHandlerInstrOk at hInst
  have hRes := rr_mmode_step_eqModWord cfg i hw h.idxHi hEqM hEqT h.priv hMprv hMie h.halted h.rom h.pc (.inr h.pmp)
    (fun _ => ⟨fun rd rs1 imm hD => by
      rw [hD] at hInst; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hInst
      rcases hInst.2 with (((⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, hLo⟩, hHi⟩, hOff⟩) | ⟨⟨⟨rfl, hLo⟩, hHi⟩, hOff⟩) | ⟨⟨rfl, h1⟩, rfl⟩)
      · have hT1 : mOk.irq.base.regs 6#5 = 0x0200C000#64 := h.regs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.inr rfl)
        left; change clintAt (mOk.irq.base.regs 6#5 + BitVec.signExtend 64 (-8#12)) 8 ≠ none
        rw [hT1]; decide
      · right
        obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs (.inl ⟨rfl, hLo, hHi, hOff⟩)
        have hVa : readReg3 mOk.irq.base 31#5 + imm.signExtend 64 = 0x80001000#64 + BitVec.ofNat 64 (8 * k.val) := hk
        rw [hVa]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := k.isLt; omega
      · right
        obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs (.inr (.inl ⟨rfl, hLo, hHi, hOff⟩))
        have hVa : readReg3 mOk.irq.base 8#5 + imm.signExtend 64 = 0x80001000#64 + BitVec.ofNat 64 (8 * k.val) := hk
        rw [hVa]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := k.isLt; omega
      · right
        obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs (.inr (.inr ⟨rfl, h1.elim Or.inl (Or.inr ∘ Or.inr), rfl⟩))
        have hVa : readReg3 mOk.irq.base 6#5 + BitVec.signExtend 64 0x088#12 = 0x80001000#64 + BitVec.ofNat 64 (8 * k.val) := hk
        rw [hVa]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := k.isLt; omega,
    fun rs1 rs2 imm hD => by
      rw [hD] at hInst; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hInst
      rcases hInst.2 with (((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, hLo⟩, hHi⟩, hOff⟩) | ⟨⟨⟨rfl, hLo⟩, hHi⟩, hOff⟩) | ⟨⟨rfl, rfl⟩, rfl⟩)
      · have hT0 : mOk.irq.base.regs 5#5 = 0x02004000#64 := h.regs.2.2.2.2.2.2.2.2.2.1 ⟨by omega, by omega⟩
        left; change clintAt (mOk.irq.base.regs 5#5 + BitVec.signExtend 64 0#12) 8 ≠ none
        rw [hT0]; decide
      · right
        obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs (.inl ⟨rfl, hLo, hHi, hOff⟩)
        have hVa : readReg3 mOk.irq.base 31#5 + imm.signExtend 64 = 0x80001000#64 + BitVec.ofNat 64 (8 * k.val) := hk
        rw [hVa]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := k.isLt; omega
      · right
        obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs (.inr (.inl ⟨rfl, by omega, hHi, hOff⟩))
        have hVa : readReg3 mOk.irq.base 8#5 + imm.signExtend 64 = 0x80001000#64 + BitVec.ofNat 64 (8 * k.val) := hk
        rw [hVa]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := k.isLt; omega
      · right
        obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs (.inr (.inr ⟨rfl, .inr (.inl rfl), rfl⟩))
        have hVa : readReg3 mOk.irq.base 6#5 + BitVec.signExtend 64 0x088#12 = 0x80001000#64 + BitVec.ofNat 64 (8 * k.val) := hk
        rw [hVa]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := k.isLt; omega,
    fun rs1 rs2 imm hD => by
      rw [hD] at hInst; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hInst
      rcases hInst with ⟨⟨⟨_, rfl⟩, hRng⟩, rfl⟩
      have hT1 : mOk.irq.base.regs 6#5 = UART0_BASE := h.regs.2.2.2.2.2.2.2.2.2.2.1 hRng
      left; change mOk.irq.base.regs 6#5 + BitVec.signExtend 64 0#12 = UART0_BASE
      rw [hT1]; decide⟩)
  have hNe98 : idx ≠ 98 := by have := h.idxLo; omega
  have hIfEq : ((idx = 98 ∨ idx = 252) ∧ idx ≠ wIdx) ↔ (idx = 252 ∧ wIdx ≠ 252) := by
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 hNe98
      · exact ⟨h1, fun e => h2 (h1.trans e.symm)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨.inr h1, fun e => h2 (e.symm.trans h1)⟩
  refine ⟨hRes.1, hRes.2.1, ?_⟩
  rw [hRes.2.2]
  by_cases hc : (idx = 98 ∨ idx = 252) ∧ idx ≠ wIdx
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true (hIfEq.mp hc))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false (mt hIfEq.mpr hc))]

private theorem rr_handler_mut_refines (cfg : TlbConfig) (n : Nat) (smps : Nat → Sample)
    {wIdx : Nat} (hw : wIdx = 98 ∨ wIdx = 252) {s0 : BitVec 64} {tlb0 : List HwTlbEntry}
    {idx : Nat} {mOk mMut : ClintState} {mtOk mtMut : ClintTlbState}
    (h : RRHandlerInv cfg s0 tlb0 idx mOk mtOk)
    (hNo252 : wIdx = 98 → 253 ≤ idx ∧ idx ≤ 294)
    (hMode : ∀ k, k < n → (runClint k smps mOk).irq.base.privMode = PRIV_M ∧ (runClint k smps mOk).irq.base.halted = false)
    (hEqM : ClintEqModWord wIdx mMut mOk) (hEqT : ClintArchEqModWalks mtMut.clint mMut) :
    ClintEqModWord wIdx (runClint n smps mMut) (runClint n smps mOk) ∧
    ClintArchEqModWalks (runClintTlb cfg n smps mtMut).clint (runClint n smps mMut) ∧
    (runClintTlb cfg n smps mtMut).tlb = mtMut.tlb := by
  induction n generalizing smps idx mOk mMut mtOk mtMut with
  | zero => exact ⟨hEqM, hEqT, rfl⟩
  | succ n ih =>
    obtain ⟨hEq1, hMret, hWfi, hStay⟩ := rr_handler_step cfg (smps 0) h
    obtain ⟨hM1, hT1, hTlb1⟩ := rr_handler_mut_step cfg (smps 0) (wIdx := wIdx) hw h hEqM hEqT
    have hTlbKeep : (stepClintTlb cfg (smps 0) mtMut).tlb = mtMut.tlb := by
      rw [hTlb1]; split
      · rename_i hc; rcases hw with rfl | rfl
        · have := (hNo252 rfl).1; omega
        · exact absurd rfl hc.2
      · rfl
    by_cases h294 : idx = 294
    · obtain ⟨hU, _, _⟩ := hMret h294
      cases n with
      | zero => exact ⟨hM1, hT1, hTlbKeep⟩
      | succ n =>
        have hM := (hMode 1 (by omega)).1
        change (stepClint (smps 0) mOk).irq.base.privMode = PRIV_M at hM
        rw [hU] at hM; cases hM
    · by_cases h304 : idx = 304
      · have hH := hWfi h304
        cases n with
        | zero => exact ⟨hM1, hT1, hTlbKeep⟩
        | succ n =>
          have hM := (hMode 1 (by omega)).2
          change (stepClint (smps 0) mOk).irq.base.halted = false at hM
          rw [hH] at hM; cases hM
      · obtain ⟨idx', hInv'⟩ := hStay h294 h304
        have hNo252' : wIdx = 98 → 253 ≤ idx' ∧ idx' ≤ 294 := by
          intro h98
          have ⟨hGe, hLe⟩ := hNo252 h98
          have hLt294 : idx < 294 := by omega
          have hK253 : ∀ k : Fin 41,
              (match decodeStage3 (rrRomWord (253 + k.val)) with
               | .base (.lui _ _) | .base (.ld _ _ _) | .base (.add _ _ _) | .base (.sd _ _ _)
               | .base (.addi _ _ _) | .base (.csrrw _ _ _) => true
               | _ => false) = true := by decide +kernel
          have hKi := hK253 ⟨idx - 253, by omega⟩
          rw [show 253 + (idx - 253) = idx by omega] at hKi
          have hMprv : mOk.irq.base.mstatus.getLsbD 17 = false := by rw [h.mstatus]; decide
          have hMie : mOk.irq.base.mstatus.getLsbD 3 = false := by rw [h.mstatus]; decide
          have hTaken := rr_taken_none_of_mie0 mOk h.priv hMie (mOk.lines (smps 0))
          have hStarts : mOk.starts (smps 0) = true := by unfold ClintState.starts; rw [h.halted, hTaken]; rfl
          have hBw : bumpWalk { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } =
              { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } := by unfold bumpWalk; rw [h.priv]; rfl
          have hBd : bumpDataWalk { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } =
              { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } := by
            unfold bumpDataWalk effectivePriv; rw [h.priv, hMprv]; rfl
          have hGate := pmpGate_rrPcOf_of_active { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } h.priv h.pmp idx h.idxHi
          have hTrM : translateStage3 { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } mOk.irq.base.pc 4 .exec = .ok (rrPcOf idx) := by
            rw [h.pc]; unfold translateStage3
            have hC : ({ mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.privMode == PRIV_M ||
                satpMode { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.satp == SATP_MODE_BARE) = true := by
              change (mOk.irq.base.privMode == PRIV_M || _) = true; rw [h.priv]; rfl
            rw [hC]; exact hGate
          have hDram := inDramRange_rrPcOf idx h.idxHi
          have hWord := h.rom idx h.idxHi
          have hSucc := rrPcOf_succ idx
          have hFw : PhysProofISA.Stage3Irq.fetchWord mOk.irq.base = some (rrRomWord idx) := by
            unfold PhysProofISA.Stage3Irq.fetchWord; rw [hBw, hTrM]; dsimp only; rw [hDram]; simp [hWord]
          have hInst := rrHandlerInstr_ok ⟨idx - 102, by have := h.idxLo; have := h.idxHi; omega⟩
          rw [show 102 + (idx - 102) = idx by have := h.idxLo; omega] at hInst
          unfold rrHandlerInstrOk at hInst
          have hStepPc : (stepClint (smps 0) mOk).irq.base.pc = rrPcOf (idx + 1) := by
            unfold stepClint; rw [hStarts]; simp only [↓reduceIte]
            cases hCa : clintAccess mOk.irq.base with
            | some x =>
              rcases x with ⟨a, r, p⟩; dsimp only; unfold ClintState.access; dsimp only
              split <;> (cases r <;> (dsimp only [PhysProofISA.Stage3Clint.running]; rw [hBw, hBd, h.pc, hSucc]))
            | none =>
              dsimp only
              have hIrq : stepIrq (mOk.lines (smps 0)) mOk.irq =
                  match irqAccess mOk.irq.base with
                  | some a => mOk.irq.access (mOk.lines (smps 0)) a
                  | none => { mOk.irq with base := stepStage3 mOk.irq.base } := by
                unfold stepIrq; rw [h.halted, hTaken]; rfl
              rw [hIrq]
              cases hIa : irqAccess mOk.irq.base with
              | some a => dsimp only; unfold IrqState.access; dsimp only; rw [h.pc, hSucc]
              | none =>
                dsimp only
                rw [stepStage3_eq_execBody mOk.irq.base _ (rrPcOf idx) (rrRomWord idx) h.halted hBw hTrM hDram hWord]
                cases hD : decodeStage3 (rrRomWord idx) with
                | base b =>
                  rw [hD] at hKi hInst
                  cases b with
                  | lui _ _ | addi _ _ _ | add _ _ _ => unfold s3ExecBody; dsimp only; rw [h.pc, hSucc]
                  | ld rd rs1 imm =>
                    unfold s3ExecBody doLoad3; dsimp only; rw [hBd]
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hInst
                    rcases hInst.2 with (((⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, hLo⟩, hHi⟩, hOff⟩) | ⟨⟨⟨rfl, hLo⟩, hHi⟩, hOff⟩) | ⟨⟨rfl, h1⟩, rfl⟩)
                    · exfalso
                      have hT1 : mOk.irq.base.regs 6#5 = 0x0200C000#64 := h.regs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.inr rfl)
                      have hPg := pmpGate_mmode_clint_ok { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                        (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp
                      have hVa : readReg3 mOk.irq.base 6#5 + BitVec.signExtend 64 (-8#12) = MTIME_ADDR := by
                        change mOk.irq.base.regs 6#5 + _ = _; rw [hT1]; decide
                      unfold clintAccess at hCa; rw [hFw] at hCa; dsimp only at hCa; rw [hD] at hCa
                      dsimp only [dataAccessOf] at hCa; unfold PhysProofISA.Stage3Clint.running at hCa
                      rw [hBw, hBd, hVa, translateStage3_mmode_dataView { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } h.priv hMprv, hPg.1] at hCa
                      dsimp only at hCa; rw [hPg.2.2.1] at hCa; cases hCa
                    · obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs (.inl ⟨rfl, hLo, hHi, hOff⟩)
                      have hPg := pmpGate_mmode_dram8_ok { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                        (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp k .read
                      rw [hk, translateStage3_mmode_dataView { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } h.priv hMprv, hPg.1]; dsimp only
                      rw [hPg.2.1]; simp only [↓reduceIte, h.pc, hSucc]
                    · omega
                    · omega
                  | sd rs1 rs2 imm =>
                    unfold s3ExecBody doStore3; dsimp only; rw [hBd]
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hInst
                    rcases hInst.2 with (((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, hLo⟩, hHi⟩, hOff⟩) | ⟨⟨⟨rfl, hLo⟩, hHi⟩, hOff⟩) | ⟨⟨rfl, rfl⟩, rfl⟩)
                    · exfalso
                      have hT0 : mOk.irq.base.regs 5#5 = 0x02004000#64 := h.regs.2.2.2.2.2.2.2.2.2.1 ⟨by omega, by omega⟩
                      have hPg := pmpGate_mmode_clint_ok { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                        (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp
                      have hVa : readReg3 mOk.irq.base 5#5 + BitVec.signExtend 64 0#12 = MTIMECMP_ADDR := by
                        change mOk.irq.base.regs 5#5 + _ = _; rw [hT0]; decide
                      unfold clintAccess at hCa; rw [hFw] at hCa; dsimp only at hCa; rw [hD] at hCa
                      dsimp only [dataAccessOf] at hCa; unfold PhysProofISA.Stage3Clint.running at hCa
                      rw [hBw, hBd, hVa, translateStage3_mmode_dataView { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } h.priv hMprv, hPg.2.1] at hCa
                      dsimp only at hCa; rw [hPg.2.2.2] at hCa; cases hCa
                    · obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs (.inl ⟨rfl, hLo, hHi, hOff⟩)
                      have hPg := pmpGate_mmode_dram8_ok { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 }.dataView
                        (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp k .write
                      rw [hk, translateStage3_mmode_dataView { mOk.irq.base with mcycle := mOk.irq.base.mcycle + 1 } h.priv hMprv, hPg.1]; dsimp only
                      rw [hPg.2.1]; simp only [↓reduceIte, h.pc, hSucc]
                    · omega
                    · omega
                  | csrrw rd rs1 csr =>
                    unfold s3ExecBody; dsimp only
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hInst
                    rcases hInst.2 with (((((rfl | rfl) | rfl) | rfl) | ⟨⟨rfl, h251⟩, _⟩) | ⟨⟨rfl, _⟩, _⟩)
                    · have hLeg : (mOk.irq.base.privMode < csrPriv mOk.irq.base.mstatus CSR_MSCRATCH || csrReadOnly CSR_MSCRATCH || !csrExists CSR_MSCRATCH) = false := by
                        rw [h.priv, privM_lt_false]; decide
                      rw [hLeg]; simp only [Bool.false_eq_true, ↓reduceIte, h.pc, hSucc]
                    · have hLeg : (mOk.irq.base.privMode < csrPriv mOk.irq.base.mstatus CSR_MCAUSE || csrReadOnly CSR_MCAUSE || !csrExists CSR_MCAUSE) = false := by
                        rw [h.priv, privM_lt_false]; decide
                      rw [hLeg]; simp only [Bool.false_eq_true, ↓reduceIte, h.pc, hSucc]
                    · have hLeg : (mOk.irq.base.privMode < csrPriv mOk.irq.base.mstatus CSR_MTVAL || csrReadOnly CSR_MTVAL || !csrExists CSR_MTVAL) = false := by
                        rw [h.priv, privM_lt_false]; decide
                      rw [hLeg]; simp only [Bool.false_eq_true, ↓reduceIte, h.pc, hSucc]
                    · have hLeg : (mOk.irq.base.privMode < csrPriv mOk.irq.base.mstatus CSR_MEPC || csrReadOnly CSR_MEPC || !csrExists CSR_MEPC) = false := by
                        rw [h.priv, privM_lt_false]; decide
                      rw [hLeg]; simp only [Bool.false_eq_true, ↓reduceIte, h.pc, hSucc]
                    · omega
                    · exfalso
                      unfold irqAccess at hIa; rw [hFw] at hIa; dsimp only at hIa; rw [hD] at hIa
                      dsimp only [csrAccessOf] at hIa; rw [h.priv] at hIa
                      simp only [show (PRIV_M == PRIV_M && (CSR_MIE == CSR_MIE || CSR_MIE == CSR_MIP)) = true by decide, ↓reduceIte] at hIa
                      cases hIa
                  | _ => cases hKi
                | _ => rw [hD] at hKi; cases hKi
          have hN := congrArg BitVec.toNat (hInv'.pc.symm.trans hStepPc)
          unfold rrPcOf at hN; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hN
          have := hInv'.idxHi; omega
        obtain ⟨hMn, hTn, hTlbn⟩ := ih (fun k => smps (k + 1)) hInv' hNo252'
          (fun k hk => hMode (k + 1) (Nat.succ_lt_succ hk)) hM1 hT1
        exact ⟨hMn, hTn, hTlbn.trans hTlbKeep⟩

private theorem boot62Step_mut_sound (cfg : TlbConfig) (i : Sample) {wIdx : Nat}
    (hw : wIdx = 98 ∨ wIdx = 252) {s s' : Boot62Sym} {mOk mMut : ClintState} {mtMut : ClintTlbState}
    (hm : s.Matches mOk) (hs : boot62Step s = some s')
    (hEqM : ClintEqModWord wIdx mMut mOk) (hEqT : ClintArchEqModWalks mtMut.clint mMut) :
    s'.Matches (stepClint i mOk) ∧
    ClintEqModWord wIdx (stepClint i mMut) (stepClint i mOk) ∧
    ClintArchEqModWalks (stepClintTlb cfg i mtMut).clint (stepClint i mMut) ∧
    (stepClintTlb cfg i mtMut).tlb = (if s.pcIdx = 98 ∧ wIdx ≠ 98 then [] else mtMut.tlb) := by
  have hm' := (boot62Step_sound cfg i (mt := mkClintTlbState mOk []) hm hs (clintArchEq_refl mOk) (fun _ => rfl)).1
  rcases hm with ⟨hPriv, hHalt, hRom, hPc, _, _, _, hMs, _, _, hCfg, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
  have hOk : boot62StateOk s = true := by
    unfold boot62Step at hs; cases h : boot62StateOk s; · rw [h] at hs; simp at hs
    · rfl
  unfold boot62StateOk at hOk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hOk
  rcases hOk with ⟨⟨⟨⟨hGe62, hLt102⟩, hMprv⟩, hMie⟩, hPmp⟩
  have hPmpM : mOk.irq.base.pmpcfg0 = 0#64 ∨ stage3PmpActive mOk.irq.base := by
    rcases hPmp with h0 | ⟨⟨⟨⟨⟨⟨⟨⟨hc, ha0⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩, ha7⟩
    · exact .inl (hCfg.trans h0)
    · exact .inr ⟨hCfg.trans hc, hA0.trans ha0, hA1.trans ha1, hA2.trans ha2, hA3.trans ha3,
        hA4.trans ha4, hA5.trans ha5, hA6.trans ha6, hA7.trans ha7⟩
  have hNoLS : ∀ k : Fin 40,
      (match decodeStage3 (rrRomWord (62 + k.val)) with
       | .base (.ld _ _ _) | .base (.sd _ _ _) | .base (.sb _ _ _) => false
       | _ => true) = true := by decide +kernel
  have hK := hNoLS ⟨s.pcIdx - 62, by omega⟩
  rw [show 62 + (s.pcIdx - 62) = s.pcIdx by omega] at hK
  have hStep := rr_mmode_step_eqModWord cfg i hw (by omega) hEqM hEqT hPriv
    (by rw [hMs]; exact hMprv) (by rw [hMs]; exact hMie) hHalt hRom hPc hPmpM
    (fun _ => ⟨(fun _ _ _ hD => by rw [hD] at hK; cases hK),
               (fun _ _ _ hD => by rw [hD] at hK; cases hK),
               (fun _ _ _ hD => by rw [hD] at hK; cases hK)⟩)
  have hIfEq : ((s.pcIdx = 98 ∨ s.pcIdx = 252) ∧ s.pcIdx ≠ wIdx) ↔ (s.pcIdx = 98 ∧ wIdx ≠ 98) := by
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨h1, fun e => h2 (h1.trans e.symm)⟩
      · omega
    · rintro ⟨h1, h2⟩
      exact ⟨.inl h1, fun e => h2 (e.symm.trans h1)⟩
  refine ⟨hm', hStep.1, hStep.2.1, ?_⟩
  rw [hStep.2.2]
  by_cases hc : (s.pcIdx = 98 ∨ s.pcIdx = 252) ∧ s.pcIdx ≠ wIdx
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true (hIfEq.mp hc))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false (mt hIfEq.mpr hc))]

private theorem boot62Step_flushed_of_ne98 {s s' : Boot62Sym} (h98 : s.pcIdx ≠ 98)
    (hs : boot62Step s = some s') : s'.flushed = s.flushed := by
  have hSetFl : ∀ s0 rd v s1, boot62SetReg s0 rd v = some s1 → s1.flushed = s0.flushed := by
    intro s0 rd v s1 h; unfold boot62SetReg at h
    repeat (split at h <;> first | (cases h; rfl) | skip)
    cases h
  have hCsrFl : ∀ s0 csr v s1, boot62WriteCsr s0 csr v = some s1 → s1.flushed = s0.flushed := by
    intro s0 csr v s1; unfold boot62WriteCsr; dsimp only
    cases (csr == CSR_MSTATUS) with | true => simp only [↓reduceIte]; intro h; cases h; rfl | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (csr == CSR_MTVEC) with | true => simp only [↓reduceIte]; intro h; cases h; rfl | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (csr == CSR_MSCRATCH) with | true => simp only [↓reduceIte]; intro h; cases h; rfl | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (csr == CSR_SATP) with | true => simp only [↓reduceIte]; intro h; cases h; rfl | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (csr == CSR_PMPCFG0) with | true => simp only [↓reduceIte]; intro h; cases h; rfl | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (csr == CSR_PMPADDR0) with | true => simp only [↓reduceIte]; intro h; cases h; rfl | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (csr == CSR_PMPADDR1) with | true => simp only [↓reduceIte]; intro h; cases h; rfl | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (csr == CSR_PMPADDR2) with | true => simp only [↓reduceIte]; intro h; cases h; rfl | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (csr == CSR_PMPADDR3) with | true => simp only [↓reduceIte]; intro h; cases h; rfl | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (csr == CSR_PMPADDR4) with | true => simp only [↓reduceIte]; intro h; cases h; rfl | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (csr == CSR_PMPADDR5) with | true => simp only [↓reduceIte]; intro h; cases h; rfl | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (csr == CSR_PMPADDR6) with | true => simp only [↓reduceIte]; intro h; cases h; rfl | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (csr == CSR_PMPADDR7) with | true => simp only [↓reduceIte]; intro h; cases h; rfl | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; intro h; cases h
  unfold boot62Step at hs
  split at hs
  · cases hs
  · dsimp only at hs
    cases hD : decodeStage3 (rrRomWord s.pcIdx) with
    | sfenceVma rs1 rs2 =>
      rw [hD] at hs; dsimp only at hs
      split at hs
      · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact absurd hc.2 h98
      · cases hs
    | base b =>
      rw [hD] at hs
      cases b with
      | lui rd imm20 =>
        dsimp only at hs
        cases h1 : boot62SetReg s rd (BitVec.signExtend 64 (imm20 ++ 0#12)) with
        | none => rw [h1] at hs; cases hs
        | some s0 => rw [h1] at hs; cases hs; exact hSetFl s rd _ s0 h1
      | auipc rd imm20 =>
        dsimp only at hs
        cases h1 : boot62SetReg s rd (rrPcOf s.pcIdx + BitVec.signExtend 64 (imm20 ++ 0#12)) with
        | none => rw [h1] at hs; cases hs
        | some s0 => rw [h1] at hs; cases hs; exact hSetFl s rd _ s0 h1
      | addi rd rs1 imm12 =>
        dsimp only at hs
        cases h1 : boot62GetReg s rs1 with
        | none => rw [h1] at hs; cases hs
        | some v1 =>
          rw [h1] at hs; dsimp only [Option.bind] at hs
          cases h2 : boot62SetReg s rd (v1 + BitVec.signExtend 64 imm12) with
          | none => rw [h2] at hs; cases hs
          | some s0 => rw [h2] at hs; cases hs; exact hSetFl s rd _ s0 h2
      | ori rd rs1 imm12 =>
        dsimp only at hs
        cases h1 : boot62GetReg s rs1 with
        | none => rw [h1] at hs; cases hs
        | some v1 =>
          rw [h1] at hs; dsimp only [Option.bind] at hs
          cases h2 : boot62SetReg s rd (v1 ||| BitVec.signExtend 64 imm12) with
          | none => rw [h2] at hs; cases hs
          | some s0 => rw [h2] at hs; cases hs; exact hSetFl s rd _ s0 h2
      | slli rd rs1 shamt =>
        dsimp only at hs
        cases h1 : boot62GetReg s rs1 with
        | none => rw [h1] at hs; cases hs
        | some v1 =>
          rw [h1] at hs; dsimp only [Option.bind] at hs
          cases h2 : boot62SetReg s rd (v1 <<< shamt.toNat) with
          | none => rw [h2] at hs; cases hs
          | some s0 => rw [h2] at hs; cases hs; exact hSetFl s rd _ s0 h2
      | or rd rs1 rs2 =>
        dsimp only at hs
        cases h1 : boot62GetReg s rs1 with
        | none => rw [h1] at hs; cases hs
        | some v1 =>
          rw [h1] at hs; dsimp only [Option.bind] at hs
          cases h2 : boot62GetReg s rs2 with
          | none => rw [h2] at hs; cases hs
          | some v2 =>
            rw [h2] at hs; dsimp only [Option.bind] at hs
            cases h3 : boot62SetReg s rd (v1 ||| v2) with
            | none => rw [h3] at hs; cases hs
            | some s0 => rw [h3] at hs; cases hs; exact hSetFl s rd _ s0 h3
      | csrrw rd rs1 csr =>
        dsimp only at hs
        split at hs
        · cases h1 : boot62GetReg s rs1 with
          | none => rw [h1] at hs; cases hs
          | some v1 =>
            rw [h1] at hs; dsimp only [Option.bind] at hs
            cases h2 : boot62WriteCsr s csr v1 with
            | none => rw [h2] at hs; cases hs
            | some s0 => rw [h2] at hs; cases hs; exact hCsrFl s csr _ s0 h2
        · cases hs
      | csrrc rd rs1 csr =>
        dsimp only at hs
        split at hs
        · cases h1 : boot62GetReg s rs1 with
          | none => rw [h1] at hs; cases hs
          | some v1 => rw [h1] at hs; cases hs; rfl
        · cases hs
      | jal rd off =>
        dsimp only at hs
        split at hs
        · cases h1 : rrTargetIdx s.pcIdx (BitVec.signExtend 64 off) with
          | none => rw [h1] at hs; cases hs
          | some j => rw [h1] at hs; cases hs; rfl
        · cases hs
      | _ => dsimp only at hs; cases hs
    | _ => rw [hD] at hs; dsimp only at hs; cases hs

private theorem boot62Run_mut_sound (cfg : TlbConfig) (n : Nat) (smps : Nat → Sample)
    {wIdx : Nat} (hw : wIdx = 98 ∨ wIdx = 252) {s s' : Boot62Sym} {mOk mMut : ClintState} {mtMut : ClintTlbState}
    (hm : s.Matches mOk) (hr : boot62Run n s = some s')
    (hEqM : ClintEqModWord wIdx mMut mOk) (hEqT : ClintArchEqModWalks mtMut.clint mMut)
    (hFl : wIdx = 252 → s.flushed = true → mtMut.tlb = []) :
    s'.Matches (runClint n smps mOk) ∧
    ClintEqModWord wIdx (runClint n smps mMut) (runClint n smps mOk) ∧
    ClintArchEqModWalks (runClintTlb cfg n smps mtMut).clint (runClint n smps mMut) ∧
    (wIdx = 98 → (runClintTlb cfg n smps mtMut).tlb = mtMut.tlb) ∧
    (wIdx = 252 → s'.flushed = true → (runClintTlb cfg n smps mtMut).tlb = []) := by
  induction n generalizing smps s mOk mMut mtMut with
  | zero =>
    unfold boot62Run at hr; cases hr
    exact ⟨hm, hEqM, hEqT, fun _ => rfl, hFl⟩
  | succ n ih =>
    unfold boot62Run at hr
    cases hs1 : boot62Step s with
    | none => rw [hs1] at hr; cases hr
    | some s1 =>
      rw [hs1] at hr
      obtain ⟨hm1, hM1, hT1, hTlb1⟩ := boot62Step_mut_sound cfg (smps 0) hw hm hs1 hEqM hEqT
      have hFl1 : wIdx = 252 → s1.flushed = true → (stepClintTlb cfg (smps 0) mtMut).tlb = [] := by
        intro h252 hf1
        rw [hTlb1]
        by_cases h98 : s.pcIdx = 98
        · simp [h98, h252]
        · have hFlEq : s1.flushed = s.flushed := boot62Step_flushed_of_ne98 h98 hs1
          simp only [h98, false_and, ↓reduceIte]
          exact hFl h252 (hFlEq ▸ hf1)
      have hKeep98 : wIdx = 98 → (stepClintTlb cfg (smps 0) mtMut).tlb = mtMut.tlb := by
        intro h98; rw [hTlb1]; simp [h98]
      obtain ⟨hmn, hMn, hTn, h98n, h252n⟩ := ih (fun k => smps (k + 1)) hm1 hr hM1 hT1 hFl1
      exact ⟨hmn, hMn, hTn, fun h98 => (h98n h98).trans (hKeep98 h98), h252n⟩

/-- **Reset-to-User Mutant Boot Simulation (`rr_boot_mut_sim`):**
    for `wIdx ∈ {98, 252}` and any `MemEqModWord wIdx memMut memOk` (`RRRomLoaded memOk`),
    after `RR_BOOT_STEPS = 9546`:
    1. `afterClint RR_BOOT_STEPS memMut` matches `afterClint RR_BOOT_STEPS memOk` modulo ROM word `wIdx`;
    2. `afterClintTlb cfg RR_BOOT_STEPS memMut _ _ initTlb` matches `afterClint RR_BOOT_STEPS memMut`;
    3. if `wIdx = 98` (boot `sfence.vma` replaced by `nop`), `tlb` stays `initTlb` (UNFLUSHED!);
    4. if `wIdx = 252` (switch `sfence.vma` replaced by `nop`), boot's `sfence.vma` at word `98` still flushes `tlb` to `[]`! -/
private theorem rr_boot_mut_sim (cfg : TlbConfig) {wIdx : Nat} (hw : wIdx = 98 ∨ wIdx = 252)
    {memMut memOk : BitVec 64 → BitVec 8} (hMemEq : MemEqModWord wIdx memMut memOk)
    (hRomOk : RRRomLoaded memOk) (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample)
    (initTlb : List HwTlbEntry) :
    ClintEqModWord wIdx (afterClint RR_BOOT_STEPS memMut r0 smps) (afterClint RR_BOOT_STEPS memOk r0 smps) ∧
    ClintArchEqModWalks (afterClintTlb cfg RR_BOOT_STEPS memMut r0 smps initTlb).clint
      (afterClint RR_BOOT_STEPS memMut r0 smps) ∧
    (wIdx = 98 → (afterClintTlb cfg RR_BOOT_STEPS memMut r0 smps initTlb).tlb = initTlb) ∧
    (wIdx = 252 → (afterClintTlb cfg RR_BOOT_STEPS memMut r0 smps initTlb).tlb = []) := by
  have hb := rr_boot_runs memOk hRomOk r0 smps
  dsimp only at hb
  have hPrivBootEnd : (afterClint RR_BOOT_STEPS memOk r0 smps).irq.base.privMode = PRIV_U := by unfold afterClint; exact hb.1
  have hSatpBootEnd : (afterClint RR_BOOT_STEPS memOk r0 smps).irq.base.satp = SATP_DOMA := by unfold afterClint; exact hb.2.2.2.2.2.2.2.2.2.2.2.1
  have hTrBootEnd : (afterClint RR_BOOT_STEPS memOk r0 smps).irq.base.trapped = false := by unfold afterClint; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hModeBoot : ∀ k, k < RR_BOOT_STEPS → (afterClint k memOk r0 smps).irq.base.privMode = PRIV_M ∧ (afterClint k memOk r0 smps).irq.base.halted = false := by
    unfold afterClint; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMemBoot : ∀ k, k ≤ RR_BOOT_STEPS → ∀ a, inRRBootWritable a = false → (afterClint k memOk r0 smps).irq.base.mem a = memOk a := by
    unfold afterClint; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hTrFalse : ∀ k, k ≤ RR_BOOT_STEPS → (afterClint k memOk r0 smps).irq.base.trapped = false := by
    intro k hk
    cases hT : (afterClint k memOk r0 smps).irq.base.trapped
    · rfl
    · have hMono := runClint_trapped_mono (RR_BOOT_STEPS - k) (fun j => smps (k + j)) (afterClint k memOk r0 smps) hT
      have hAdd : runClint (RR_BOOT_STEPS - k) (fun j => smps (k + j)) (afterClint k memOk r0 smps) = afterClint RR_BOOT_STEPS memOk r0 smps := by
        unfold afterClint; rw [← runClint_add, Nat.add_sub_of_le hk]
      rw [hAdd, hTrBootEnd] at hMono; cases hMono
  have hRomAt : ∀ k, k ≤ RR_BOOT_STEPS → RRRomLoaded (afterClint k memOk r0 smps).irq.base.mem := by
    intro k hk i hi
    apply (readU32_congr_rr (n := memOk) fun b hbLt => ?_).trans (hRomOk i hi)
    apply hMemBoot k hk
    have hLt : (rrPcOf i + BitVec.ofNat 64 b).toNat < 0x80001000 := by
      unfold rrPcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    cases hB : inRRBootWritable (rrPcOf i + BitVec.ofNat 64 b)
    · rfl
    · generalize hx : rrPcOf i + BitVec.ofNat 64 b = x at hLt hB
      unfold inRRBootWritable inPtPages PhysProofOS.PreemptStrict.inVaultFixed inMailbox inSchedMeta inCtxAll at hB
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat,
        STAGE3_VAULT_CANARY_ADDR, STAGE3_VAULT_K1_ADDR, STAGE3_VAULT_K2_ADDR] at hB
      rcases hB with (((⟨h1, _⟩ | ((h1 | ⟨h1, _⟩) | ⟨h1, _⟩)) | ⟨h1, _⟩) | ⟨h1, _⟩) | ⟨h1, _⟩
      · omega
      · have := congrArg BitVec.toNat h1; simp only [BitVec.toNat_ofNat] at this; omega
      · omega
      · omega
      · omega
      · omega
      · omega
  let Pre62M (k : Nat) : Prop :=
    let mOk := afterClint k memOk r0 smps
    let mMut := afterClint k memMut r0 smps
    let mtMut := afterClintTlb cfg k memMut r0 smps initTlb
    mOk.irq.base.privMode = PRIV_M ∧ mOk.irq.base.halted = false ∧
    mOk.irq.base.mstatus = 0x0000000A00001800#64 ∧ mOk.irq.base.mtvec = 0#64 ∧
    mOk.irq.base.pmpcfg0 = 0#64 ∧ mOk.irq.base.satp = 0#64 ∧
    (mOk.irq.base.pmpaddr0 = 0#64 ∧ mOk.irq.base.pmpaddr1 = 0#64 ∧
     mOk.irq.base.pmpaddr2 = 0#64 ∧ mOk.irq.base.pmpaddr3 = 0#64 ∧
     mOk.irq.base.pmpaddr4 = 0#64 ∧ mOk.irq.base.pmpaddr5 = 0#64 ∧
     mOk.irq.base.pmpaddr6 = 0#64 ∧ mOk.irq.base.pmpaddr7 = 0#64) ∧
    ClintEqModWord wIdx mMut mOk ∧ ClintArchEqModWalks mtMut.clint mMut ∧ mtMut.tlb = initTlb ∧
    ∃ idx, idx ≤ 62 ∧ mOk.irq.base.pc = rrPcOf idx ∧ Pre62AddrInv idx mOk
  have hPre0 : Pre62M 0 := by
    dsimp only [Pre62M]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨hMemEq, rfl⟩, rfl, rfl, 0, by decide, rfl,
      ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
       (fun h => by omega), (fun v hv => by unfold pre62T0Val at hv; cases hv),
       (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩⟩
  have hPreStep : ∀ k, k ≤ RR_BOOT_STEPS →
      (∀ j, j ≤ k → Pre62M j ∧ (j < k → (afterClint j memOk r0 smps).irq.base.pc ≠ rrPcOf 62)) ∨
      ∃ k62, k62 ≤ k ∧ (afterClint k62 memOk r0 smps).irq.base.pc = rrPcOf 62 ∧ Pre62M k62 := by
    intro k hk
    induction k with
    | zero => left; intro j hj; cases Nat.eq_zero_of_le_zero hj; exact ⟨hPre0, fun h => by omega⟩
    | succ k ih =>
      rcases ih (by omega) with hAll | ⟨k62, hk62, hpc62, hp62⟩
      · have hPk := (hAll k (Nat.le_refl _)).1
        have ⟨hPriv, hHalt, hMs, hMv, hCfg, hSatp, ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩,
          hEqM, hEqT, hTlbK, idx, hIdxLe, hPcK, hAddrK⟩ := hPk
        by_cases hIs62 : idx = 62
        · right; exact ⟨k, by omega, by rw [hPcK, hIs62], hPk⟩
        · have hIdxLt : idx < 62 := by omega
          have hNextOk : afterClint (k + 1) memOk r0 smps = stepClint (smps k) (afterClint k memOk r0 smps) := by
            unfold afterClint; rw [runClint_add]; rfl
          have hNextMut : afterClint (k + 1) memMut r0 smps = stepClint (smps k) (afterClint k memMut r0 smps) := by
            unfold afterClint; rw [runClint_add]; rfl
          have hNextTlb : afterClintTlb cfg (k + 1) memMut r0 smps initTlb = stepClintTlb cfg (smps k) (afterClintTlb cfg k memMut r0 smps initTlb) := by
            rw [afterClintTlb_add]; rfl
          have hNotTr : (stepClint (smps k) (afterClint k memOk r0 smps)).irq.base.trapped = false := by
            rw [← hNextOk]; exact hTrFalse (k + 1) hk
          have hSt := rrPre62_step (smps k) (afterClint k memOk r0 smps) idx hIdxLt hPriv hHalt hMs hMv hCfg hSatp hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7
            (hRomAt k (by omega)) hPcK hNotTr
          have hAddrSt := rrPre62_addr_step (smps k) hIdxLt hPriv hHalt hMs hMv hCfg (hRomAt k (by omega)) hPcK hNotTr hAddrK
          have hMprv : (afterClint k memOk r0 smps).irq.base.mstatus.getLsbD 17 = false := by rw [hMs]; decide
          have hMie : (afterClint k memOk r0 smps).irq.base.mstatus.getLsbD 3 = false := by rw [hMs]; decide
          have hMutSt := rr_mmode_step_eqModWord cfg (smps k) hw (by omega) hEqM hEqT hPriv hMprv hMie hHalt
            (hRomAt k (by omega)) hPcK (.inl hCfg)
            (fun _ => ⟨fun rd rs1 imm hD => absurd hD (hAddrSt.1 rd rs1 imm),
                       fun rs1 rs2 imm hD => .inr (hAddrSt.2.1 rs1 rs2 imm hD),
                       fun rs1 rs2 imm hD => .inr (hAddrSt.2.2.1 rs1 rs2 imm hD)⟩)
          have hTlbNext : (stepClintTlb cfg (smps k) (afterClintTlb cfg k memMut r0 smps initTlb)).tlb = initTlb := by
            rw [hMutSt.2.2]
            have hNc : ¬((idx = 98 ∨ idx = 252) ∧ idx ≠ wIdx) := by omega
            simp only [hNc, ↓reduceIte]; exact hTlbK
          have hNe62 : (afterClint k memOk r0 smps).irq.base.pc ≠ rrPcOf 62 := fun e => by
            rw [hPcK] at e; have hN := congrArg BitVec.toNat e
            unfold rrPcOf at hN; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hN; omega
          obtain ⟨idx', hIdx'Le, hPc'⟩ := hSt.2.2.2.2.2.2.2
          left; intro j hj
          by_cases hje : j = k + 1
          · subst hje
            exact ⟨⟨by rw [hNextOk]; exact hSt.1, by rw [hNextOk]; exact hSt.2.1,
              by rw [hNextOk]; exact hSt.2.2.1, by rw [hNextOk]; exact hSt.2.2.2.1,
              by rw [hNextOk]; exact hSt.2.2.2.2.1, by rw [hNextOk]; exact hSt.2.2.2.2.2.1,
              by rw [hNextOk]; exact hSt.2.2.2.2.2.2.1,
              by rw [hNextMut, hNextOk]; exact hMutSt.1,
              by rw [hNextTlb, hNextMut]; exact hMutSt.2.1,
              by rw [hNextTlb]; exact hTlbNext,
              idx', hIdx'Le, by rw [hNextOk]; exact hPc',
              by rw [hNextOk]; exact hAddrSt.2.2.2 idx' hIdx'Le hPc'⟩, fun h => by omega⟩
          · refine ⟨(hAll j (by omega)).1, fun _ => ?_⟩
            by_cases hjk : j = k
            · subst hjk; exact hNe62
            · exact (hAll j (by omega)).2 (by omega)
      · right; exact ⟨k62, by omega, hpc62, hp62⟩
  obtain ⟨k62, hk62Le, hPc62, ⟨hPriv62, hHalt62, hMs62, hMv62, hCfg62, hSatp62,
      ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩, hEqM62, hEqT62, hTlb62, _⟩⟩ :
      ∃ k62, k62 ≤ RR_BOOT_STEPS ∧ (afterClint k62 memOk r0 smps).irq.base.pc = rrPcOf 62 ∧ Pre62M k62 := by
    rcases hPreStep RR_BOOT_STEPS (Nat.le_refl _) with hAll | hEx
    · have hSatpEnd := (hAll RR_BOOT_STEPS (Nat.le_refl _)).1.2.2.2.2.2.1
      rw [hSatpBootEnd] at hSatpEnd; exact absurd hSatpEnd (by decide)
    · exact hEx
  -- Stage 2: 40 steps `62..101 -> 253`
  have hm62 : boot62Init.Matches (afterClint k62 memOk r0 smps) :=
    ⟨hPriv62, hHalt62, hRomAt k62 hk62Le, hPc62,
     (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
     hMs62, hMv62, hSatp62, hCfg62, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
  obtain ⟨hm253, hEqM253, hEqT253, hTlb253_98, hTlb253_252⟩ :=
    boot62Run_mut_sound cfg 40 (fun j => smps (k62 + j)) hw hm62 boot62Run_40 hEqM62 hEqT62 (fun _ h => by cases h)
  have hk253Le : k62 + 40 ≤ RR_BOOT_STEPS := by
    apply Classical.byContradiction; intro hGt
    have hSub : RR_BOOT_STEPS - k62 < 40 := by omega
    have hSplit : boot62Run 40 boot62Init = (boot62Run (RR_BOOT_STEPS - k62) boot62Init).bind (boot62Run (40 - (RR_BOOT_STEPS - k62))) := by
      have hAdd : ∀ a b s, boot62Run (a + b) s = (boot62Run a s).bind (boot62Run b) := by
        intro a; induction a with
        | zero => intro b s; simp only [Nat.zero_add]; rfl
        | succ a ih => intro b s; rw [Nat.succ_add]; unfold boot62Run; cases boot62Step s with | none => rfl | some s1 => exact ih b s1
      rw [← hAdd (RR_BOOT_STEPS - k62) (40 - (RR_BOOT_STEPS - k62)), Nat.add_sub_of_le (by omega)]
    have h40 := boot62Run_40; rw [hSplit] at h40
    cases hr : boot62Run (RR_BOOT_STEPS - k62) boot62Init with
    | none => rw [hr] at h40; cases h40
    | some s =>
      have hms := (boot62Run_sound cfg (RR_BOOT_STEPS - k62) (fun j => smps (k62 + j))
        (mt := mkClintTlbState (afterClint k62 memOk r0 smps) []) hm62 hr (clintArchEq_refl _) (fun h => by cases h)).1
      have hAdd : runClint (RR_BOOT_STEPS - k62) (fun j => smps (k62 + j)) (afterClint k62 memOk r0 smps) =
          afterClint RR_BOOT_STEPS memOk r0 smps := by unfold afterClint; rw [← runClint_add, Nat.add_sub_of_le hk62Le]
      have hP := hms.1; rw [hAdd, hPrivBootEnd] at hP; cases hP
  -- Stage 3: boot tail `253..294` via `rr_handler_mut_refines`
  have hMOk253 : runClint 40 (fun j => smps (k62 + j)) (afterClint k62 memOk r0 smps) = afterClint (k62 + 40) memOk r0 smps := by
    unfold afterClint; rw [← runClint_add]
  have hMMut253 : runClint 40 (fun j => smps (k62 + j)) (afterClint k62 memMut r0 smps) = afterClint (k62 + 40) memMut r0 smps := by
    unfold afterClint; rw [← runClint_add]
  have hTMut253 : runClintTlb cfg 40 (fun j => smps (k62 + j)) (afterClintTlb cfg k62 memMut r0 smps initTlb) =
      afterClintTlb cfg (k62 + 40) memMut r0 smps initTlb := by rw [← afterClintTlb_add]
  rw [hMOk253] at hm253 hEqM253; rw [hMMut253] at hEqM253 hEqT253; rw [hTMut253] at hEqT253 hTlb253_98 hTlb253_252
  rcases hm253 with ⟨hPriv253, hHalt253, hRom253, hPc253, _, _, hT6_253, hMs253, _, hSatp253, hCfg253,
    hA0', hA1', hA2', hA3', hA4', hA5', hA6', hA7'⟩
  have hInv253 : RRHandlerInv cfg SATP_DOMA [] 253 (afterClint (k62 + 40) memOk r0 smps)
      (mkClintTlbState (afterClint (k62 + 40) memOk r0 smps) []) :=
    { idxLo := by decide, idxHi := by decide, priv := hPriv253, halted := hHalt253, mstatus := hMs253,
      pmp := ⟨hCfg253, hA0', hA1', hA2', hA3', hA4', hA5', hA6', hA7'⟩, rom := hRom253, pc := hPc253,
      regs := ⟨(fun h => by omega), (fun h => by omega), (fun h => by omega),
        (fun h => by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> first | exact .inl (hT6_253 rfl) | omega),
        (fun h => by omega), (fun h => by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega),
        (fun h => by omega), (fun h => by omega), (fun h => by omega), (fun h => by omega),
        (fun h => by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), (fun h => by omega), (fun h => by omega),
        (fun h => by omega), (fun h => by omega), (fun h => by omega)⟩,
      archEq := rfl, tlbOk := .inl (.inl rfl) }
  obtain ⟨hEndM, hEndT, hEndTlb⟩ := rr_handler_mut_refines cfg (RR_BOOT_STEPS - (k62 + 40)) (fun j => smps (k62 + 40 + j)) hw
    hInv253 (fun _ => ⟨by decide, by decide⟩)
    (fun j hj => by
      have hA : runClint j (fun i => smps (k62 + 40 + i)) (afterClint (k62 + 40) memOk r0 smps) = afterClint (k62 + 40 + j) memOk r0 smps := by
        unfold afterClint; rw [← runClint_add]
      rw [hA]; exact hModeBoot (k62 + 40 + j) (by omega))
    hEqM253 hEqT253
  have hEndOk : runClint (RR_BOOT_STEPS - (k62 + 40)) (fun j => smps (k62 + 40 + j)) (afterClint (k62 + 40) memOk r0 smps) =
      afterClint RR_BOOT_STEPS memOk r0 smps := by unfold afterClint; rw [← runClint_add, Nat.add_sub_of_le hk253Le]
  have hEndMut : runClint (RR_BOOT_STEPS - (k62 + 40)) (fun j => smps (k62 + 40 + j)) (afterClint (k62 + 40) memMut r0 smps) =
      afterClint RR_BOOT_STEPS memMut r0 smps := by unfold afterClint; rw [← runClint_add, Nat.add_sub_of_le hk253Le]
  have hEndTlbEq : runClintTlb cfg (RR_BOOT_STEPS - (k62 + 40)) (fun j => smps (k62 + 40 + j)) (afterClintTlb cfg (k62 + 40) memMut r0 smps initTlb) =
      afterClintTlb cfg RR_BOOT_STEPS memMut r0 smps initTlb := by rw [← afterClintTlb_add, Nat.add_sub_of_le hk253Le]
  rw [hEndOk, hEndMut] at hEndM; rw [hEndTlbEq, hEndMut] at hEndT; rw [hEndTlbEq] at hEndTlb
  exact ⟨hEndM, hEndT, fun h98 => hEndTlb.trans ((hTlb253_98 h98).trans hTlb62),
    fun h252 => hEndTlb.trans (hTlb253_252 h252 rfl)⟩

private theorem rrRefUser_walk_pmp_neg :
    sv39WalkStage3 (rrRefUser .A) 0x2000#64 .exec = .ok PTE_DOMA_CODE DOMA_CODE_BASE 0 ∧
    pmpGate (rrRefUser .A) 0x2000#64 DOMA_CODE_BASE 4 .exec = .ok DOMA_CODE_BASE ∧
    pmpGate (rrRefUser .A) 0x2004#64 (DOMA_CODE_BASE + 4#64) 4 .exec = .ok (DOMA_CODE_BASE + 4#64) ∧
    pmpGate (rrRefUser .A) 0x2008#64 (DOMA_CODE_BASE + 8#64) 4 .exec = .ok (DOMA_CODE_BASE + 8#64) ∧
    pmpGate (rrRefUser .A) 0x200C#64 (DOMA_CODE_BASE + 12#64) 4 .exec = .ok (DOMA_CODE_BASE + 12#64) ∧
    sv39WalkStage3 (rrRefUser .A) 0x3000#64 .read = .ok PTE_DOMA_DATA DOMA_DATA_BASE 0 ∧
    pmpGate (rrRefUser .A) 0x3000#64 DOMA_DATA_BASE 8 .read = .ok DOMA_DATA_BASE ∧
    pmpGate (rrRefUser .A) 0x3000#64 DOMB_DATA_BASE 8 .read = .ok DOMB_DATA_BASE ∧
    sv39WalkStage3 (rrRefUser .B) 0x4000#64 .exec = .ok PTE_DOMB_CODE DOMB_CODE_BASE 0 ∧
    pmpGate (rrRefUser .B) 0x4000#64 DOMB_CODE_BASE 4 .exec = .ok DOMB_CODE_BASE ∧
    pmpGate (rrRefUser .B) 0x4004#64 (DOMB_CODE_BASE + 4#64) 4 .exec = .ok (DOMB_CODE_BASE + 4#64) ∧
    sv39WalkStage3 (rrRefUser .B) 0x3000#64 .read = .pageFault ∧
    pmpGate (rrRefUser .B) 0x3000#64 DOMA_DATA_BASE 8 .read = .ok DOMA_DATA_BASE := by
  decide +kernel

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

private theorem rr_writeU64_disj {m : BitVec 64 → BitVec 8} {x a : BitVec 64}
    (h : a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat) (hW : x.toNat + 8 < 2 ^ 64) (v : BitVec 64) :
    writeU64 m x v a = m a := by
  have hNe : ∀ j, j < 8 → a ≠ x + BitVec.ofNat 64 j := fun j hj e => by
    subst e; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega
  have h0 := hNe 0 (by decide); rw [BitVec.add_zero] at h0
  unfold writeU64 writeByte
  simp only [beq_iff_eq, h0, hNe 1 (by decide), hNe 2 (by decide), hNe 3 (by decide),
    hNe 4 (by decide), hNe 5 (by decide), hNe 6 (by decide), hNe 7 (by decide), ↓reduceIte]

private theorem rr_negBoot_step0_lui (cfg : TlbConfig) (smp : Sample) (mt0 : ClintTlbState)
    (hPriv0 : mt0.clint.irq.base.privMode = PRIV_U) (hHalt0 : mt0.clint.irq.base.halted = false)
    (hPc0 : mt0.clint.irq.base.pc = 0x2000#64) (hSatp0 : mt0.clint.irq.base.satp = SATP_DOMA)
    (hMs0 : mt0.clint.irq.base.mstatus = 0x0000000A00000080#64) (hPmp0 : stage3PmpActive mt0.clint.irq.base)
    (hPt0 : ∀ a, inPtPages a = true → mt0.clint.irq.base.mem a = cleanPtMem a)
    (hMie0 : mt0.clint.irq.mie = 128#64) (hSoft0 : mt0.clint.irq.soft = 0#64)
    (hMsip0 : mt0.clint.msip = 0#1) (hOff0 : mt0.clint.offset = 0#64)
    (hUlt0 : BitVec.ult smp.tick mt0.clint.mtimecmp = true)
    (hW0 : readU32 mt0.clint.irq.base.mem DOMA_CODE_BASE = encLui 5#5 3#20)
    (hFind0 : mt0.tlb.find? (hwTlbMatches cfg (satpAsid SATP_DOMA) 0x2000#64) = none) :
    let eA0 : HwTlbEntry := { asid := satpAsid SATP_DOMA, vpn := vaVpn 0x2000#64, level := 0, pte := PTE_DOMA_CODE }
    let mt1 := stepClintTlb cfg smp mt0
    mt1.clint.irq.base.privMode = PRIV_U ∧ mt1.clint.irq.base.halted = false ∧
    mt1.clint.irq.base.pc = 0x2004#64 ∧ mt1.clint.irq.base.satp = SATP_DOMA ∧
    mt1.clint.irq.base.mstatus = 0x0000000A00000080#64 ∧ stage3PmpActive mt1.clint.irq.base ∧
    mt1.clint.irq.base.mem = mt0.clint.irq.base.mem ∧ mt1.clint.irq.base.regs 5#5 = 0x3000#64 ∧
    mt1.clint.irq.mie = 128#64 ∧ mt1.clint.irq.soft = 0#64 ∧
    mt1.clint.msip = 0#1 ∧ mt1.clint.offset = 0#64 ∧ mt1.clint.mtimecmp = mt0.clint.mtimecmp ∧
    mt1.tlb = eA0 :: mt0.tlb ∧ mt1.tlbHits = mt0.tlbHits := by
  dsimp only
  have hTaken0 : mt0.clint.irq.taken (mt0.clint.lines smp) = none := rr_umode_taken_none_tlb hMie0 hSoft0 hMsip0 hOff0 hUlt0
  have hStarts0 : mt0.clint.starts smp = true := by unfold ClintState.starts; rw [hHalt0, hTaken0]; rfl
  let eA0 : HwTlbEntry := { asid := satpAsid SATP_DOMA, vpn := vaVpn 0x2000#64, level := 0, pte := PTE_DOMA_CODE }
  let m0 : Stage3TlbState := { base := { mt0.clint.irq.base with mcycle := mt0.clint.irq.base.mcycle + 1 }, tlb := mt0.tlb, tlbHits := mt0.tlbHits }
  have hTr0 : translateStage3Tlb cfg m0 mt0.clint.irq.base.pc 4 .exec =
      (.ok DOMA_CODE_BASE, { m0 with base := { m0.base with mmuWalks := m0.base.mmuWalks + 1 }, tlb := eA0 :: mt0.tlb }) := by
    rw [hPc0]; unfold translateStage3Tlb
    have hP0 : (m0.base.privMode == PRIV_M || satpMode m0.base.satp == SATP_MODE_BARE) = false := by
      change (mt0.clint.irq.base.privMode == PRIV_M || satpMode mt0.clint.irq.base.satp == SATP_MODE_BARE) = false
      rw [hPriv0, hSatp0]; decide
    have hSv0 : (satpMode m0.base.satp != SATP_MODE_SV39) = false := by
      change (satpMode mt0.clint.irq.base.satp != SATP_MODE_SV39) = false; rw [hSatp0]; decide
    have hWalk0 : sv39WalkStage3 m0.base 0x2000#64 .exec = .ok PTE_DOMA_CODE DOMA_CODE_BASE 0 := by
      rw [sv39WalkStage3_eq_ref (d := .A) (st := m0.base) hPriv0 hSatp0 hMs0 hPmp0 hPt0 (by decide) (by decide) (by decide)]
      exact rrRefUser_walk_pmp_neg.1
    have hPmp0Ok : pmpGate m0.base 0x2000#64 DOMA_CODE_BASE 4 .exec = .ok DOMA_CODE_BASE := by
      rw [pmpGate_eq_ref (d := .A) (st := m0.base) hPriv0 hSatp0 hPmp0]; exact rrRefUser_walk_pmp_neg.2.1
    rw [hP0, hSv0, show (!isCanonicalSv39 0x2000#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hSatp0' : m0.base.satp = SATP_DOMA := hSatp0
    rw [hSatp0', hFind0]; dsimp only; rw [hWalk0]; dsimp only; rw [hPmp0Ok]
  have hDec0 : decodeStage3 (encLui 5#5 3#20) = .base (.lui 5#5 3#20) := by decide
  have hCa0 : clintAccessTlb cfg mt0 = none := by
    unfold clintAccessTlb; dsimp only
    change (let (fRes, mFetch) := translateStage3Tlb cfg m0 mt0.clint.irq.base.pc 4 .exec; _) = none
    rw [hTr0]; dsimp only; rw [show (!inDramRange DOMA_CODE_BASE 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (match dataAccessOf mt0.clint.irq.base (decodeStage3 (readU32 mt0.clint.irq.base.mem DOMA_CODE_BASE)) with | _ => _) = none
    rw [hW0, hDec0]; rfl
  have hMt1Eq : stepClintTlb cfg smp mt0 =
      { clint := { mt0.clint with irq := { mt0.clint.irq with base :=
          { writeReg3 { m0.base with mmuWalks := m0.base.mmuWalks + 1 } 5#5 0x3000#64 with pc := 0x2004#64 } } }
      , tlb := eA0 :: mt0.tlb, tlbHits := mt0.tlbHits } := by
    unfold stepClintTlb; rw [hStarts0, hCa0]; simp only [↓reduceIte]
    have hIrq0 : stepIrqTlb cfg (mt0.clint.lines smp) mt0 =
        let next := stepStage3Tlb cfg mt0.toStage3Tlb
        { clint := { mt0.clint with irq := { mt0.clint.irq with base := next.base } }
        , tlb := next.tlb, tlbHits := next.tlbHits } := by
      unfold stepIrqTlb; rw [hHalt0, hTaken0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [rr_umode_irqAccessTlb_none cfg mt0.toStage3Tlb hPriv0]
    have hStep0 : stepStage3Tlb cfg mt0.toStage3Tlb =
        { base := { writeReg3 { m0.base with mmuWalks := m0.base.mmuWalks + 1 } 5#5 0x3000#64 with pc := 0x2004#64 }
        , tlb := eA0 :: mt0.tlb, tlbHits := mt0.tlbHits } := by
      unfold stepStage3Tlb ClintTlbState.toStage3Tlb
      have hStop0 : mt0.clint.irq.base.stopped = false := by unfold Stage3State.stopped; exact hHalt0
      rw [hStop0]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (let (fRes, mFetch) := translateStage3Tlb cfg m0 mt0.clint.irq.base.pc 4 .exec; _) = _
      rw [hTr0]; dsimp only; rw [show (!inDramRange DOMA_CODE_BASE 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (let word := readU32 mt0.clint.irq.base.mem DOMA_CODE_BASE; _) = _
      rw [hW0, hDec0]; dsimp only [s3ExecBody]
      rw [show mt0.clint.irq.base.pc + 4#64 = 0x2004#64 by rw [hPc0]; decide,
          show BitVec.signExtend 64 ((3#20) ++ 0#12) = 0x3000#64 by decide]
    rw [hIrq0, hStep0]
  obtain ⟨hWpriv, hWms, _, hWsatp, hWcfg, hWa0, hWa1, hWa2, hWa3, hWa4, hWa5, hWa6, hWa7, hWhalt, hWmem⟩ :=
    writeReg3_fields { m0.base with mmuWalks := m0.base.mmuWalks + 1 } 5#5 0x3000#64
  rw [hMt1Eq]; dsimp only
  refine ⟨hWpriv.trans hPriv0, hWhalt.trans hHalt0, rfl, hWsatp.trans hSatp0, hWms.trans hMs0,
    ⟨hWcfg.trans hPmp0.1, hWa0.trans hPmp0.2.1, hWa1.trans hPmp0.2.2.1,
     hWa2.trans hPmp0.2.2.2.1, hWa3.trans hPmp0.2.2.2.2.1, hWa4.trans hPmp0.2.2.2.2.2.1,
     hWa5.trans hPmp0.2.2.2.2.2.2.1, hWa6.trans hPmp0.2.2.2.2.2.2.2.1, hWa7.trans hPmp0.2.2.2.2.2.2.2.2⟩,
    hWmem, ?_, hMie0, hSoft0, hMsip0, hOff0, rfl, rfl, rfl⟩
  unfold writeReg3; simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]

private theorem rr_negBoot_step1_ld (smp : Sample) (mt1 : ClintTlbState) (isStale : Bool) (val : BitVec 64)
    (hPriv1 : mt1.clint.irq.base.privMode = PRIV_U) (hHalt1 : mt1.clint.irq.base.halted = false)
    (hPc1 : mt1.clint.irq.base.pc = 0x2004#64) (hSatp1 : mt1.clint.irq.base.satp = SATP_DOMA)
    (hMs1 : mt1.clint.irq.base.mstatus = 0x0000000A00000080#64) (hPmp1 : stage3PmpActive mt1.clint.irq.base)
    (hPt1 : ∀ a, inPtPages a = true → mt1.clint.irq.base.mem a = cleanPtMem a)
    (hT0_1 : mt1.clint.irq.base.regs 5#5 = 0x3000#64)
    (hMie1 : mt1.clint.irq.mie = 128#64) (hSoft1 : mt1.clint.irq.soft = 0#64)
    (hMsip1 : mt1.clint.msip = 0#1) (hOff1 : mt1.clint.offset = 0#64)
    (hUlt1 : BitVec.ult smp.tick mt1.clint.mtimecmp = true)
    (hW1 : readU32 mt1.clint.irq.base.mem (DOMA_CODE_BASE + 4#64) = encLd 11#5 5#5 0#12)
    (hDA : readU64 mt1.clint.irq.base.mem DOMA_DATA_BASE = 0#64)
    (hDB : readU64 mt1.clint.irq.base.mem DOMB_DATA_BASE = val)
    (hTlb1 : mt1.tlb = { asid := satpAsid SATP_DOMA, vpn := vaVpn 0x2000#64, level := 0, pte := PTE_DOMA_CODE } ::
      (if isStale then staleAsid1DomBTlb else [])) :
    let mt2 := stepClintTlb rrCfgAsid16 smp mt1
    RRRunningTlb .A mt2 ∧
    (isStale = true → mt2.tlbHits > 0 ∧ mt2.clint.irq.base.regs 11#5 = val) ∧
    (isStale = false → mt2.clint.irq.base.regs 11#5 = 0#64) := by
  dsimp only
  let eA0 : HwTlbEntry := { asid := satpAsid SATP_DOMA, vpn := vaVpn 0x2000#64, level := 0, pte := PTE_DOMA_CODE }
  have hTaken1 : mt1.clint.irq.taken (mt1.clint.lines smp) = none :=
    rr_umode_taken_none_tlb hMie1 hSoft1 hMsip1 hOff1 hUlt1
  have hStarts1 : mt1.clint.starts smp = true := by unfold ClintState.starts; rw [hHalt1, hTaken1]; rfl
  let m1_0 : Stage3TlbState := { base := { mt1.clint.irq.base with mcycle := mt1.clint.irq.base.mcycle + 1 }, tlb := mt1.tlb, tlbHits := mt1.tlbHits }
  have hTr1 : translateStage3Tlb rrCfgAsid16 m1_0 mt1.clint.irq.base.pc 4 .exec =
      (.ok (DOMA_CODE_BASE + 4#64), { m1_0 with tlbHits := m1_0.tlbHits + 1 }) := by
    rw [hPc1]; unfold translateStage3Tlb
    have hP1 : (m1_0.base.privMode == PRIV_M || satpMode m1_0.base.satp == SATP_MODE_BARE) = false := by
      change (mt1.clint.irq.base.privMode == PRIV_M || satpMode mt1.clint.irq.base.satp == SATP_MODE_BARE) = false
      rw [hPriv1, hSatp1]; decide
    have hSv1 : (satpMode m1_0.base.satp != SATP_MODE_SV39) = false := by
      change (satpMode mt1.clint.irq.base.satp != SATP_MODE_SV39) = false; rw [hSatp1]; decide
    have hAllow1 : (!pteAllowsHw m1_0.base.privMode m1_0.base.mstatus eA0.pte .exec) = false := by
      change (!pteAllowsHw mt1.clint.irq.base.privMode mt1.clint.irq.base.mstatus PTE_DOMA_CODE .exec) = false
      rw [hPriv1, hMs1]; decide
    have hPmp1Ok : pmpGate m1_0.base 0x2004#64 (DOMA_CODE_BASE + 4#64) 4 .exec = .ok (DOMA_CODE_BASE + 4#64) := by
      rw [pmpGate_eq_ref (d := .A) (st := m1_0.base) hPriv1 hSatp1 hPmp1]; exact rrRefUser_walk_pmp_neg.2.2.1
    rw [hP1, hSv1, show (!isCanonicalSv39 0x2004#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hTlb1' : m1_0.tlb = eA0 :: (if isStale then staleAsid1DomBTlb else []) := hTlb1
    have hSatp1' : m1_0.base.satp = SATP_DOMA := hSatp1
    rw [hTlb1', hSatp1']; dsimp only [List.find?]
    rw [show hwTlbMatches rrCfgAsid16 (satpAsid SATP_DOMA) 0x2004#64 eA0 = true by decide]; dsimp only
    rw [hAllow1]; simp only [Bool.false_eq_true, ↓reduceIte,
      show leafPaOfLevel eA0.pte 0x2004#64 eA0.level = DOMA_CODE_BASE + 4#64 by decide, hPmp1Ok]
  have hDec1 : decodeStage3 (encLd 11#5 5#5 0#12) = .base (.ld 11#5 5#5 0#12) := by decide
  let mF1 : Stage3TlbState := { m1_0 with tlbHits := m1_0.tlbHits + 1 }
  have hDv1 : mF1.base.dataView = mF1.base := by
    unfold Stage3State.dataView effectivePriv
    have hCond : (mF1.base.privMode == PRIV_M && mF1.base.mstatus.getLsbD 17) = false := by
      change (mt1.clint.irq.base.privMode == PRIV_M && _) = false; rw [hPriv1]; rfl
    rw [hCond]; rfl
  have hDataVa : readReg3 mt1.clint.irq.base 5#5 + BitVec.signExtend 64 0#12 = 0x3000#64 := by
    change mt1.clint.irq.base.regs 5#5 + _ = _; rw [hT0_1]; decide
  cases isStale with
  | true =>
    have hTd : translateDataTlb rrCfgAsid16 mF1 0x3000#64 8 .read =
        (.ok DOMB_DATA_BASE, { mF1 with tlbHits := mF1.tlbHits + 1 }) := by
      unfold translateDataTlb; rw [hDv1]; dsimp only; unfold translateStage3Tlb
      have hP : (mF1.base.privMode == PRIV_M || satpMode mF1.base.satp == SATP_MODE_BARE) = false := by
        change (mt1.clint.irq.base.privMode == PRIV_M || satpMode mt1.clint.irq.base.satp == SATP_MODE_BARE) = false
        rw [hPriv1, hSatp1]; decide
      have hSv : (satpMode mF1.base.satp != SATP_MODE_SV39) = false := by
        change (satpMode mt1.clint.irq.base.satp != SATP_MODE_SV39) = false; rw [hSatp1]; decide
      rw [hP, hSv, show (!isCanonicalSv39 0x3000#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hTlbF : mF1.tlb = eA0 :: staleAsid1DomBTlb := hTlb1
      have hSatpF : mF1.base.satp = SATP_DOMA := hSatp1
      rw [hTlbF, hSatpF]
      have hFindS : (eA0 :: staleAsid1DomBTlb).find? (hwTlbMatches rrCfgAsid16 (satpAsid SATP_DOMA) 0x3000#64) =
          some { asid := 1#16, vpn := vaVpn 0x3000#64, level := 0, pte := PTE_DOMB_DATA } := by decide
      rw [hFindS]; dsimp only
      have hAl : (!pteAllowsHw mF1.base.privMode mF1.base.mstatus PTE_DOMB_DATA .read) = false := by
        change (!pteAllowsHw mt1.clint.irq.base.privMode mt1.clint.irq.base.mstatus PTE_DOMB_DATA .read) = false
        rw [hPriv1, hMs1]; decide
      have hPg : pmpGate mF1.base 0x3000#64 DOMB_DATA_BASE 8 .read = .ok DOMB_DATA_BASE := by
        rw [pmpGate_eq_ref (d := .A) (st := mF1.base) hPriv1 hSatp1 hPmp1]; exact rrRefUser_walk_pmp_neg.2.2.2.2.2.2.2.1
      rw [hAl]; simp only [Bool.false_eq_true, ↓reduceIte,
        show leafPaOfLevel PTE_DOMB_DATA 0x3000#64 0 = DOMB_DATA_BASE by decide, hPg]
    have hCa1 : clintAccessTlb rrCfgAsid16 mt1 = none := by
      unfold clintAccessTlb; dsimp only
      change (let (fRes, mFetch) := translateStage3Tlb rrCfgAsid16 m1_0 mt1.clint.irq.base.pc 4 .exec; _) = none
      rw [hTr1]; dsimp only; rw [show (!inDramRange (DOMA_CODE_BASE + 4#64) 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (match dataAccessOf mt1.clint.irq.base (decodeStage3 (readU32 mt1.clint.irq.base.mem (DOMA_CODE_BASE + 4#64))) with | _ => _) = none
      rw [hW1, hDec1]; dsimp only [dataAccessOf]
      change (let (dRes, mData) := translateDataTlb rrCfgAsid16 mF1 (readReg3 mt1.clint.irq.base 5#5 + BitVec.signExtend 64 0#12) 8 .read; _) = none
      rw [hDataVa, hTd]; dsimp only; rw [show clintAt DOMB_DATA_BASE 8 = none by decide]; rfl
    have hStep1 : stepClintTlb rrCfgAsid16 smp mt1 =
        { clint := { mt1.clint with irq := { mt1.clint.irq with base :=
            { writeReg3 mF1.base 11#5 val with pc := 0x2008#64 } } }
        , tlb := mF1.tlb, tlbHits := mF1.tlbHits + 1 } := by
      unfold stepClintTlb; rw [hStarts1, hCa1]; simp only [↓reduceIte]
      have hIrq1 : stepIrqTlb rrCfgAsid16 (mt1.clint.lines smp) mt1 =
          let next := stepStage3Tlb rrCfgAsid16 mt1.toStage3Tlb
          { clint := { mt1.clint with irq := { mt1.clint.irq with base := next.base } }
          , tlb := next.tlb, tlbHits := next.tlbHits } := by
        unfold stepIrqTlb; rw [hHalt1, hTaken1]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [rr_umode_irqAccessTlb_none rrCfgAsid16 mt1.toStage3Tlb hPriv1]
      have hS1 : stepStage3Tlb rrCfgAsid16 mt1.toStage3Tlb =
          { base := { writeReg3 mF1.base 11#5 val with pc := 0x2008#64 }, tlb := mF1.tlb, tlbHits := mF1.tlbHits + 1 } := by
        unfold stepStage3Tlb ClintTlbState.toStage3Tlb
        have hStop1 : mt1.clint.irq.base.stopped = false := by unfold Stage3State.stopped; exact hHalt1
        rw [hStop1]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (let (fRes, mFetch) := translateStage3Tlb rrCfgAsid16 m1_0 mt1.clint.irq.base.pc 4 .exec; _) = _
        rw [hTr1]; dsimp only; rw [show (!inDramRange (DOMA_CODE_BASE + 4#64) 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (let word := readU32 mt1.clint.irq.base.mem (DOMA_CODE_BASE + 4#64); _) = _
        rw [hW1, hDec1]; dsimp only; unfold doLoad3Tlb
        have hVa1 : readReg3 mF1.base 5#5 + BitVec.signExtend 64 0#12 = 0x3000#64 := hDataVa
        rw [hVa1, hTd]; dsimp only; rw [show inDramRange DOMB_DATA_BASE 8 = true by decide]; simp only [↓reduceIte]
        have hRd : readU64 mF1.base.mem DOMB_DATA_BASE = val := hDB
        rw [hRd, show mt1.clint.irq.base.pc + 4#64 = 0x2008#64 by rw [hPc1]; decide]
      rw [hIrq1, hS1]
    rw [hStep1]
    have hWf2 := writeReg3_fields mF1.base 11#5 val
    exact ⟨⟨hWf2.1.trans hPriv1, hWf2.2.2.2.1.trans hSatp1⟩,
      (fun _ => ⟨Nat.succ_pos _, by
        simp only [writeReg3, show (11#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]⟩),
      (fun h => by cases h)⟩
  | false =>
    let eAD : HwTlbEntry := { asid := satpAsid SATP_DOMA, vpn := vaVpn 0x3000#64, level := 0, pte := PTE_DOMA_DATA }
    have hTd : translateDataTlb rrCfgAsid16 mF1 0x3000#64 8 .read =
        (.ok DOMA_DATA_BASE, { mF1 with base := { mF1.base with mmuWalks := mF1.base.mmuWalks + 1 }, tlb := eAD :: mF1.tlb }) := by
      unfold translateDataTlb; rw [hDv1]; dsimp only; unfold translateStage3Tlb
      have hP : (mF1.base.privMode == PRIV_M || satpMode mF1.base.satp == SATP_MODE_BARE) = false := by
        change (mt1.clint.irq.base.privMode == PRIV_M || satpMode mt1.clint.irq.base.satp == SATP_MODE_BARE) = false
        rw [hPriv1, hSatp1]; decide
      have hSv : (satpMode mF1.base.satp != SATP_MODE_SV39) = false := by
        change (satpMode mt1.clint.irq.base.satp != SATP_MODE_SV39) = false; rw [hSatp1]; decide
      rw [hP, hSv, show (!isCanonicalSv39 0x3000#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hTlbF : mF1.tlb = [eA0] := hTlb1
      have hSatpF : mF1.base.satp = SATP_DOMA := hSatp1
      rw [hTlbF, hSatpF]
      have hFindN : [eA0].find? (hwTlbMatches rrCfgAsid16 (satpAsid SATP_DOMA) 0x3000#64) = none := by decide
      rw [hFindN]; dsimp only
      have hW : sv39WalkStage3 mF1.base 0x3000#64 .read = .ok PTE_DOMA_DATA DOMA_DATA_BASE 0 := by
        rw [sv39WalkStage3_eq_ref (d := .A) (st := mF1.base) hPriv1 hSatp1 hMs1 hPmp1 hPt1 (by decide) (by decide) (by decide)]
        exact rrRefUser_walk_pmp_neg.2.2.2.2.2.1
      have hPg : pmpGate mF1.base 0x3000#64 DOMA_DATA_BASE 8 .read = .ok DOMA_DATA_BASE := by
        rw [pmpGate_eq_ref (d := .A) (st := mF1.base) hPriv1 hSatp1 hPmp1]; exact rrRefUser_walk_pmp_neg.2.2.2.2.2.2.1
      rw [hW]; dsimp only; rw [hPg, ← hTlbF]
    have hCa1 : clintAccessTlb rrCfgAsid16 mt1 = none := by
      unfold clintAccessTlb; dsimp only
      change (let (fRes, mFetch) := translateStage3Tlb rrCfgAsid16 m1_0 mt1.clint.irq.base.pc 4 .exec; _) = none
      rw [hTr1]; dsimp only; rw [show (!inDramRange (DOMA_CODE_BASE + 4#64) 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (match dataAccessOf mt1.clint.irq.base (decodeStage3 (readU32 mt1.clint.irq.base.mem (DOMA_CODE_BASE + 4#64))) with | _ => _) = none
      rw [hW1, hDec1]; dsimp only [dataAccessOf]
      change (let (dRes, mData) := translateDataTlb rrCfgAsid16 mF1 (readReg3 mt1.clint.irq.base 5#5 + BitVec.signExtend 64 0#12) 8 .read; _) = none
      rw [hDataVa, hTd]; dsimp only; rw [show clintAt DOMA_DATA_BASE 8 = none by decide]; rfl
    have hStep1 : stepClintTlb rrCfgAsid16 smp mt1 =
        { clint := { mt1.clint with irq := { mt1.clint.irq with base :=
            { writeReg3 { mF1.base with mmuWalks := mF1.base.mmuWalks + 1 } 11#5 0#64 with pc := 0x2008#64 } } }
        , tlb := eAD :: mF1.tlb, tlbHits := mF1.tlbHits } := by
      unfold stepClintTlb; rw [hStarts1, hCa1]; simp only [↓reduceIte]
      have hIrq1 : stepIrqTlb rrCfgAsid16 (mt1.clint.lines smp) mt1 =
          let next := stepStage3Tlb rrCfgAsid16 mt1.toStage3Tlb
          { clint := { mt1.clint with irq := { mt1.clint.irq with base := next.base } }
          , tlb := next.tlb, tlbHits := next.tlbHits } := by
        unfold stepIrqTlb; rw [hHalt1, hTaken1]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [rr_umode_irqAccessTlb_none rrCfgAsid16 mt1.toStage3Tlb hPriv1]
      have hS1 : stepStage3Tlb rrCfgAsid16 mt1.toStage3Tlb =
          { base := { writeReg3 { mF1.base with mmuWalks := mF1.base.mmuWalks + 1 } 11#5 0#64 with pc := 0x2008#64 }
          , tlb := eAD :: mF1.tlb, tlbHits := mF1.tlbHits } := by
        unfold stepStage3Tlb ClintTlbState.toStage3Tlb
        have hStop1 : mt1.clint.irq.base.stopped = false := by unfold Stage3State.stopped; exact hHalt1
        rw [hStop1]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (let (fRes, mFetch) := translateStage3Tlb rrCfgAsid16 m1_0 mt1.clint.irq.base.pc 4 .exec; _) = _
        rw [hTr1]; dsimp only; rw [show (!inDramRange (DOMA_CODE_BASE + 4#64) 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (let word := readU32 mt1.clint.irq.base.mem (DOMA_CODE_BASE + 4#64); _) = _
        rw [hW1, hDec1]; dsimp only; unfold doLoad3Tlb
        have hVa1 : readReg3 mF1.base 5#5 + BitVec.signExtend 64 0#12 = 0x3000#64 := hDataVa
        rw [hVa1, hTd]; dsimp only; rw [show inDramRange DOMA_DATA_BASE 8 = true by decide]; simp only [↓reduceIte]
        have hRd : readU64 { mF1.base with mmuWalks := mF1.base.mmuWalks + 1 }.mem DOMA_DATA_BASE = 0#64 := hDA
        rw [hRd, show mt1.clint.irq.base.pc + 4#64 = 0x2008#64 by rw [hPc1]; decide]
      rw [hIrq1, hS1]
    rw [hStep1]
    have hWf2 := writeReg3_fields { mF1.base with mmuWalks := mF1.base.mmuWalks + 1 } 11#5 0#64
    exact ⟨⟨hWf2.1.trans hPriv1, hWf2.2.2.2.1.trans hSatp1⟩,
      (fun h => by cases h),
      (fun _ => by
        simp only [writeReg3, show (11#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true])⟩

private theorem rr_loadWordListByte_none_ge {base addr : BitVec 64} {ws : List (BitVec 32)}
    (h1 : base.toNat + 4 * ws.length ≤ addr.toNat) (h2 : base.toNat ≤ addr.toNat) :
    loadWordListByte base ws addr = none := by
  unfold loadWordListByte; split
  · rfl
  · have hsub : (addr - base).toNat = addr.toNat - base.toNat :=
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h2)
    dsimp only; rw [hsub, List.getElem?_eq_none (by omega)]

private theorem rr_loadWordListByte_none_lt {base addr : BitVec 64} {ws : List (BitVec 32)}
    (h : addr.toNat < base.toNat) : loadWordListByte base ws addr = none := by
  unfold loadWordListByte
  have hLt : addr < base := by rw [BitVec.lt_def]; exact h
  simp only [hLt, ↓reduceIte]

private theorem rr_negBoot_mem (val : BitVec 64) :
    let baseMut := rrOverlayCustomRom bootStage3RoundRobinNoBootSfenceRom negBootDomA [] (fun _ => 0#8)
    let memMut := writeU64 baseMut DOMB_DATA_BASE val
    let baseOk := rrOverlayPrograms negBootDomA [] (fun _ => 0#8)
    let memOk := writeU64 baseOk DOMB_DATA_BASE val
    RRRomLoaded memOk ∧ MemEqModWord 98 memMut memOk ∧
    readU32 memOk DOMA_CODE_BASE = encLui 5#5 3#20 ∧
    readU32 memOk (DOMA_CODE_BASE + 4#64) = encLd 11#5 5#5 0#12 ∧
    readU64 memOk DOMB_DATA_BASE = val ∧ readU64 memOk DOMA_DATA_BASE = 0#64 := by
  dsimp only
  let baseMut := rrOverlayCustomRom bootStage3RoundRobinNoBootSfenceRom negBootDomA [] (fun _ => 0#8)
  let memMut := writeU64 baseMut DOMB_DATA_BASE val
  let baseOk := rrOverlayPrograms negBootDomA [] (fun _ => 0#8)
  let memOk := writeU64 baseOk DOMB_DATA_BASE val
  refine ⟨?_, ?_, ?_, ?_, PhysProofOS.Isolation.readU64_on baseOk DOMB_DATA_BASE val, ?_⟩
  · intro i hi
    refine (readU32_congr_rr (n := baseOk) fun j hj => ?_).trans (rrOverlayPrograms_romLoaded negBootDomA [] (fun _ => 0#8) i hi)
    exact rr_writeU64_disj (.inl (by unfold rrPcOf DOMB_DATA_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide) val
  · exact memEqModWord_writeU64_ge (by decide) (memEqModWord_overlay 98 (by decide) negBootDomA [] (fun _ => 0#8))
      (by decide) (by decide) val
  · have h0 := rrOverlayPrograms_domA_word (a := negBootDomA) (b := []) (bg := fun _ => 0#8) (i := 0) (by decide) (by decide)
    rw [BitVec.add_zero] at h0
    refine (readU32_congr_rr (n := baseOk) fun j hj => ?_).trans h0
    exact rr_writeU64_disj (.inl (by unfold DOMA_CODE_BASE DOMB_DATA_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide) val
  · have h1 := rrOverlayPrograms_domA_word (a := negBootDomA) (b := []) (bg := fun _ => 0#8) (i := 1) (by decide) (by decide)
    refine (readU32_congr_rr (n := baseOk) fun j hj => ?_).trans h1
    exact rr_writeU64_disj (.inl (by unfold DOMA_CODE_BASE DOMB_DATA_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide) val
  · have hZ : readU64 (fun _ => 0#8) DOMA_DATA_BASE = 0#64 := by unfold readU64; decide
    refine (readU64_congr_rr (n := fun _ => 0#8) fun j hj => ?_).trans hZ
    rw [rr_writeU64_disj (.inl (by unfold DOMA_DATA_BASE DOMB_DATA_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide)]
    have hAddr : (DOMA_DATA_BASE + BitVec.ofNat 64 j).toNat = 0x80003000 + j := by
      unfold DOMA_DATA_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    unfold rrOverlayPrograms
    rw [rr_loadWordListByte_none_ge (by rw [rrRom_length, hAddr]; unfold MROM_BASE; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [hAddr]; unfold MROM_BASE; simp only [BitVec.toNat_ofNat]; omega),
        rr_loadWordListByte_none_ge (by rw [hAddr]; unfold DOMA_CODE_BASE negBootDomA; simp only [BitVec.toNat_ofNat, List.length_cons, List.length_nil]; omega)
          (by rw [hAddr]; unfold DOMA_CODE_BASE; simp only [BitVec.toNat_ofNat]; omega),
        rr_loadWordListByte_none_lt (by rw [hAddr]; unfold DOMB_CODE_BASE; simp only [BitVec.toNat_ofNat]; omega)]

private theorem rr_negBoot_run_core (memMut memOk : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (val : BitVec 64)
    (hS : ValidSchedule smps) (hRomOk : RRRomLoaded memOk) (hMemEq : MemEqModWord 98 memMut memOk)
    (hA0_ok : readU32 memOk DOMA_CODE_BASE = encLui 5#5 3#20)
    (hA1_ok : readU32 memOk (DOMA_CODE_BASE + 4#64) = encLd 11#5 5#5 0#12)
    (hDomB_ok : readU64 memOk DOMB_DATA_BASE = val) (hDomA_ok : readU64 memOk DOMA_DATA_BASE = 0#64)
    (k0 : Nat) (hk0Eq : k0 = RR_BOOT_STEPS) :
    let sMut := afterClintTlb rrCfgAsid16 (k0 + 2) memMut r0 smps staleAsid1DomBTlb
    let sOk := afterClintTlb rrCfgAsid16 (k0 + 2) memOk r0 smps staleAsid1DomBTlb
    RRRunningTlb .A sMut ∧ sMut.tlbHits > 0 ∧ sMut.clint.irq.base.regs 11#5 = val ∧
    RRRunningTlb .A sOk ∧ sOk.clint.irq.base.regs 11#5 = 0#64 := by
  dsimp only
  have hk0Val : k0 = 9546 := hk0Eq
  have hb := rr_boot_userA memOk hRomOk r0 smps
  rw [← hk0Eq] at hb
  have hSim := rr_boot_mut_sim rrCfgAsid16 (wIdx := 98) (.inl rfl) hMemEq hRomOk r0 smps staleAsid1DomBTlb
  have hBootOk := roundRobinTlb_boot_refines rrCfgAsid16 memOk hRomOk r0 smps staleAsid1DomBTlb
  rw [← hk0Eq] at hSim hBootOk
  have hUlt0 : BitVec.ult (smps k0).tick ((smps RR_BOOT_ARM_STEP).tick + RR_QUANTUM) = true :=
    rr_validSchedule_fresh hS (by unfold RR_BOOT_ARM_STEP; omega) (by unfold RR_BOOT_ARM_STEP; omega) (by omega)
  have hUlt1 : BitVec.ult (smps (k0 + 1)).tick ((smps RR_BOOT_ARM_STEP).tick + RR_QUANTUM) = true :=
    rr_validSchedule_fresh hS (by unfold RR_BOOT_ARM_STEP; omega) (by unfold RR_BOOT_ARM_STEP; omega) (by omega)
  obtain ⟨mOk0, hmOk0⟩ : ∃ x, x = afterClint k0 memOk r0 smps := ⟨_, rfl⟩
  obtain ⟨mMut0, hmMut0⟩ : ∃ x, x = afterClint k0 memMut r0 smps := ⟨_, rfl⟩
  obtain ⟨mtMut0, hmtMut0⟩ : ∃ x, x = afterClintTlb rrCfgAsid16 k0 memMut r0 smps staleAsid1DomBTlb := ⟨_, rfl⟩
  obtain ⟨mtOk0, hmtOk0⟩ : ∃ x, x = afterClintTlb rrCfgAsid16 k0 memOk r0 smps staleAsid1DomBTlb := ⟨_, rfl⟩
  have hBootOk0 := hBootOk.1 k0 (Nat.le_refl _)
  have hBootOkTlb := hBootOk.2
  rw [← hmOk0] at hb hSim hBootOk0
  rw [← hmMut0, ← hmtMut0] at hSim
  rw [← hmtOk0] at hBootOk0 hBootOkTlb
  have hAt2Mut : afterClintTlb rrCfgAsid16 (k0 + 2) memMut r0 smps staleAsid1DomBTlb =
      stepClintTlb rrCfgAsid16 (smps (k0 + 1)) (stepClintTlb rrCfgAsid16 (smps k0) mtMut0) := by
    rw [hmtMut0, afterClintTlb_add]; rfl
  have hAt2Ok : afterClintTlb rrCfgAsid16 (k0 + 2) memOk r0 smps staleAsid1DomBTlb =
      stepClintTlb rrCfgAsid16 (smps (k0 + 1)) (stepClintTlb rrCfgAsid16 (smps k0) mtOk0) := by
    rw [hmtOk0, afterClintTlb_add]; rfl
  have hMutW := clintEqModWord_with hSim.1
  have hMutT := clintArchEq_with (clintArchEq_symm hSim.2.1)
  have hBootOkEq := clintArchEq_with (clintArchEq_symm hBootOk0)
  have hMemPostOk : ∀ a, inRRBootWritable a = false → mOk0.irq.base.mem a = memOk a := by
    rw [hmOk0]; exact hb.2.2.2.2.2.2.2.2.2.2 k0 (Nat.le_refl _)
  have hW0_ok : readU32 mOk0.irq.base.mem DOMA_CODE_BASE = encLui 5#5 3#20 := by
    refine (readU32_congr_rr fun j hj => hMemPostOk _ ?_).trans hA0_ok
    have hK : ∀ jj : Fin 4, inRRBootWritable (DOMA_CODE_BASE + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hW1_ok : readU32 mOk0.irq.base.mem (DOMA_CODE_BASE + 4#64) = encLd 11#5 5#5 0#12 := by
    refine (readU32_congr_rr fun j hj => hMemPostOk _ ?_).trans hA1_ok
    have hK : ∀ jj : Fin 4, inRRBootWritable (DOMA_CODE_BASE + 4#64 + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hDA_ok : readU64 mOk0.irq.base.mem DOMA_DATA_BASE = 0#64 := by
    refine (readU64_congr_rr fun j hj => hMemPostOk _ ?_).trans hDomA_ok
    have hK : ∀ jj : Fin 8, inRRBootWritable (DOMA_DATA_BASE + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hDB_ok : readU64 mOk0.irq.base.mem DOMB_DATA_BASE = val := by
    refine (readU64_congr_rr fun j hj => hMemPostOk _ ?_).trans hDomB_ok
    have hK : ∀ jj : Fin 8, inRRBootWritable (DOMB_DATA_BASE + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hMut0_pt : ∀ a, inPtPages a = true → mtMut0.clint.irq.base.mem a = cleanPtMem a := by
    intro a ha; rw [clintArchEq_mem hSim.2.1]
    refine (memEqModWord_outside_rom (by decide) hSim.1.1 (.inr ?_)).trans (hb.1.pt a ha)
    unfold inPtPages at ha; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha; omega
  have hMut0_w0 : readU32 mtMut0.clint.irq.base.mem DOMA_CODE_BASE = encLui 5#5 3#20 := by
    rw [clintArchEq_mem hSim.2.1]
    refine (readU32_congr_rr fun j hj => memEqModWord_outside_rom (by decide) hSim.1.1 (.inr ?_)).trans hW0_ok
    unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hMut0_w1 : readU32 mtMut0.clint.irq.base.mem (DOMA_CODE_BASE + 4#64) = encLd 11#5 5#5 0#12 := by
    rw [clintArchEq_mem hSim.2.1]
    refine (readU32_congr_rr fun j hj => memEqModWord_outside_rom (by decide) hSim.1.1 (.inr ?_)).trans hW1_ok
    unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hMut0_da : readU64 mtMut0.clint.irq.base.mem DOMA_DATA_BASE = 0#64 := by
    rw [clintArchEq_mem hSim.2.1]; exact (memEqModWord_readU64_ge (by decide) hSim.1.1 (by decide) (by decide)).trans hDA_ok
  have hMut0_db : readU64 mtMut0.clint.irq.base.mem DOMB_DATA_BASE = val := by
    rw [clintArchEq_mem hSim.2.1]; exact (memEqModWord_readU64_ge (by decide) hSim.1.1 (by decide) (by decide)).trans hDB_ok
  obtain ⟨mtMut1, hmtMut1⟩ : ∃ x, x = stepClintTlb rrCfgAsid16 (smps k0) mtMut0 := ⟨_, rfl⟩
  have hMut1 := rr_negBoot_step0_lui rrCfgAsid16 (smps k0) mtMut0
    (by rw [hMutT, hMutW]; exact hb.1.priv) (by rw [hMutT, hMutW]; exact hb.1.running.1)
    (by rw [hMutT, hMutW]; exact hb.2.1) (by rw [hMutT, hMutW]; exact hb.1.satp)
    (by rw [hMutT, hMutW]; exact hb.1.mstatus) (by rw [hMutT, hMutW]; exact hb.1.pmp)
    hMut0_pt (by rw [hMutT, hMutW]; exact hb.1.mie) (by rw [hMutT, hMutW]; exact hb.1.soft)
    (by rw [hMutT, hMutW]; exact hb.1.msip) (by rw [hMutT, hMutW]; exact hb.1.offset)
    (by rw [hMutT, hMutW, hb.2.2.2.2.2.2.2.2.1]; exact hUlt0)
    hMut0_w0 (by rw [hSim.2.2.1 rfl]; decide)
  rw [← hmtMut1] at hMut1
  have hMut2 := rr_negBoot_step1_ld (smps (k0 + 1)) mtMut1 true val
    hMut1.1 hMut1.2.1 hMut1.2.2.1 hMut1.2.2.2.1 hMut1.2.2.2.2.1 hMut1.2.2.2.2.2.1
    (fun a ha => by rw [hMut1.2.2.2.2.2.2.1]; exact hMut0_pt a ha) hMut1.2.2.2.2.2.2.2.1
    hMut1.2.2.2.2.2.2.2.2.1 hMut1.2.2.2.2.2.2.2.2.2.1 hMut1.2.2.2.2.2.2.2.2.2.2.1
    hMut1.2.2.2.2.2.2.2.2.2.2.2.1
    (by rw [hMut1.2.2.2.2.2.2.2.2.2.2.2.2.1, hMutT, hMutW, hb.2.2.2.2.2.2.2.2.1]; exact hUlt1)
    (by rw [hMut1.2.2.2.2.2.2.1]; exact hMut0_w1) (by rw [hMut1.2.2.2.2.2.2.1]; exact hMut0_da)
    (by rw [hMut1.2.2.2.2.2.2.1]; exact hMut0_db)
    (by rw [hMut1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSim.2.2.1 rfl]; rfl)
  obtain ⟨mtOk1, hmtOk1⟩ : ∃ x, x = stepClintTlb rrCfgAsid16 (smps k0) mtOk0 := ⟨_, rfl⟩
  have hOk1 := rr_negBoot_step0_lui rrCfgAsid16 (smps k0) mtOk0
    (by rw [hBootOkEq]; exact hb.1.priv) (by rw [hBootOkEq]; exact hb.1.running.1)
    (by rw [hBootOkEq]; exact hb.2.1) (by rw [hBootOkEq]; exact hb.1.satp)
    (by rw [hBootOkEq]; exact hb.1.mstatus) (by rw [hBootOkEq]; exact hb.1.pmp)
    (by rw [hBootOkEq]; exact hb.1.pt) (by rw [hBootOkEq]; exact hb.1.mie) (by rw [hBootOkEq]; exact hb.1.soft)
    (by rw [hBootOkEq]; exact hb.1.msip) (by rw [hBootOkEq]; exact hb.1.offset)
    (by rw [hBootOkEq, hb.2.2.2.2.2.2.2.2.1]; exact hUlt0)
    (by rw [hBootOkEq]; exact hW0_ok) (by rw [hBootOkTlb]; rfl)
  rw [← hmtOk1] at hOk1
  have hOk2 := rr_negBoot_step1_ld (smps (k0 + 1)) mtOk1 false val
    hOk1.1 hOk1.2.1 hOk1.2.2.1 hOk1.2.2.2.1 hOk1.2.2.2.2.1 hOk1.2.2.2.2.2.1
    (fun a ha => by rw [hOk1.2.2.2.2.2.2.1, hBootOkEq]; exact hb.1.pt a ha) hOk1.2.2.2.2.2.2.2.1
    hOk1.2.2.2.2.2.2.2.2.1 hOk1.2.2.2.2.2.2.2.2.2.1 hOk1.2.2.2.2.2.2.2.2.2.2.1
    hOk1.2.2.2.2.2.2.2.2.2.2.2.1
    (by rw [hOk1.2.2.2.2.2.2.2.2.2.2.2.2.1, hBootOkEq, hb.2.2.2.2.2.2.2.2.1]; exact hUlt1)
    (by rw [hOk1.2.2.2.2.2.2.1, hBootOkEq]; exact hW1_ok) (by rw [hOk1.2.2.2.2.2.2.1, hBootOkEq]; exact hDA_ok)
    (by rw [hOk1.2.2.2.2.2.2.1, hBootOkEq]; exact hDB_ok)
    (by rw [hOk1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hBootOkTlb]; rfl)
  rw [hAt2Mut, hAt2Ok, ← hmtMut1, ← hmtOk1]
  exact ⟨hMut2.1, (hMut2.2.1 rfl).1, (hMut2.2.1 rfl).2, hOk2.1, hOk2.2.2 rfl⟩

private theorem rr_negBoot_run (r0 : BitVec 5 → BitVec 64) (ext : Nat → BitVec 1) (val : BitVec 64) :
    let smps := rrWitnessSchedule ext
    let baseMut := rrOverlayCustomRom bootStage3RoundRobinNoBootSfenceRom negBootDomA [] (fun _ => 0#8)
    let memMut := writeU64 baseMut DOMB_DATA_BASE val
    let baseOk := rrOverlayPrograms negBootDomA [] (fun _ => 0#8)
    let memOk := writeU64 baseOk DOMB_DATA_BASE val
    let sMut := afterClintTlb rrCfgAsid16 (RR_BOOT_STEPS + 2) memMut r0 smps staleAsid1DomBTlb
    let sOk := afterClintTlb rrCfgAsid16 (RR_BOOT_STEPS + 2) memOk r0 smps staleAsid1DomBTlb
    RRRunningTlb .A sMut ∧ sMut.tlbHits > 0 ∧ sMut.clint.irq.base.regs 11#5 = val ∧
    RRRunningTlb .A sOk ∧ sOk.clint.irq.base.regs 11#5 = 0#64 := by
  obtain ⟨hRom, hEq, hA0, hA1, hDB, hDA⟩ := rr_negBoot_mem val
  exact rr_negBoot_run_core _ _ r0 (rrWitnessSchedule ext) val (rrWitnessSchedule_valid ext)
    hRom hEq hA0 hA1 hDB hDA RR_BOOT_STEPS rfl

private theorem rr_negSwitch_mem (val : BitVec 64) :
    let baseMut := rrOverlayCustomRom bootStage3RoundRobinNoSwitchSfenceRom negSwitchDomA negSwitchDomB (fun _ => 0#8)
    let memMut := writeU64 baseMut DOMA_DATA_BASE val
    let baseOk := rrOverlayPrograms negSwitchDomA negSwitchDomB (fun _ => 0#8)
    let memOk := writeU64 baseOk DOMA_DATA_BASE val
    RRRomLoaded memOk ∧ MemEqModWord 252 memMut memOk ∧
    readU32 memOk DOMA_CODE_BASE = encLui 5#5 3#20 ∧
    readU32 memOk (DOMA_CODE_BASE + 4#64) = encLd 10#5 5#5 0#12 ∧
    readU32 memOk (DOMA_CODE_BASE + 8#64) = encAddi 17#5 0#5 5#12 ∧
    readU32 memOk (DOMA_CODE_BASE + 12#64) = encEcall ∧
    readU32 memOk DOMB_CODE_BASE = encLui 5#5 3#20 ∧
    readU32 memOk (DOMB_CODE_BASE + 4#64) = encLd 11#5 5#5 0#12 ∧
    readU64 memOk DOMA_DATA_BASE = val := by
  dsimp only
  let baseOk := rrOverlayPrograms negSwitchDomA negSwitchDomB (fun _ => 0#8)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, PhysProofOS.Isolation.readU64_on baseOk DOMA_DATA_BASE val⟩
  · intro i hi
    refine (readU32_congr_rr (n := baseOk) fun j hj => ?_).trans (rrOverlayPrograms_romLoaded negSwitchDomA negSwitchDomB (fun _ => 0#8) i hi)
    exact rr_writeU64_disj (.inl (by unfold rrPcOf DOMA_DATA_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide) val
  · exact memEqModWord_writeU64_ge (by decide) (memEqModWord_overlay 252 (by decide) negSwitchDomA negSwitchDomB (fun _ => 0#8))
      (by decide) (by decide) val
  · have h0 := rrOverlayPrograms_domA_word (a := negSwitchDomA) (b := negSwitchDomB) (bg := fun _ => 0#8) (i := 0) (by decide) (by decide)
    rw [BitVec.add_zero] at h0
    refine (readU32_congr_rr (n := baseOk) fun j hj => ?_).trans h0
    exact rr_writeU64_disj (.inl (by unfold DOMA_CODE_BASE DOMA_DATA_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide) val
  · have h1 := rrOverlayPrograms_domA_word (a := negSwitchDomA) (b := negSwitchDomB) (bg := fun _ => 0#8) (i := 1) (by decide) (by decide)
    refine (readU32_congr_rr (n := baseOk) fun j hj => ?_).trans h1
    exact rr_writeU64_disj (.inl (by unfold DOMA_CODE_BASE DOMA_DATA_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide) val
  · have h2 := rrOverlayPrograms_domA_word (a := negSwitchDomA) (b := negSwitchDomB) (bg := fun _ => 0#8) (i := 2) (by decide) (by decide)
    refine (readU32_congr_rr (n := baseOk) fun j hj => ?_).trans h2
    exact rr_writeU64_disj (.inl (by unfold DOMA_CODE_BASE DOMA_DATA_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide) val
  · have h3 := rrOverlayPrograms_domA_word (a := negSwitchDomA) (b := negSwitchDomB) (bg := fun _ => 0#8) (i := 3) (by decide) (by decide)
    refine (readU32_congr_rr (n := baseOk) fun j hj => ?_).trans h3
    exact rr_writeU64_disj (.inl (by unfold DOMA_CODE_BASE DOMA_DATA_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide) val
  · have h0 := rrOverlayPrograms_domB_word (a := negSwitchDomA) (b := negSwitchDomB) (bg := fun _ => 0#8) (i := 0) (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h0
    refine (readU32_congr_rr (n := baseOk) fun j hj => ?_).trans h0
    exact rr_writeU64_disj (.inr (by unfold DOMB_CODE_BASE DOMA_DATA_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide) val
  · have h1 := rrOverlayPrograms_domB_word (a := negSwitchDomA) (b := negSwitchDomB) (bg := fun _ => 0#8) (i := 1) (by decide) (by decide) (by decide)
    refine (readU32_congr_rr (n := baseOk) fun j hj => ?_).trans h1
    exact rr_writeU64_disj (.inr (by unfold DOMB_CODE_BASE DOMA_DATA_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide) val

private theorem rr_stepClintTlb_coherence_lift (cfg : TlbConfig) (d : Dom) (i : Sample)
    {mt : ClintTlbState} {m : ClintState}
    (hCoh : tlbCoherent3 cfg mt.clint.irq.base mt.tlb) (hArch : ClintArchEqModWalks mt.clint m)
    (hSatp0 : mt.clint.irq.base.satp = d.satp) (hPmp0 : stage3PmpActive mt.clint.irq.base)
    (hPt0 : ∀ a, inPtPages a = true → mt.clint.irq.base.mem a = cleanPtMem a)
    (hMem1 : (stepClintTlb cfg i mt).clint.irq.base.mem = mt.clint.irq.base.mem)
    (hSatp1 : (stepClintTlb cfg i mt).clint.irq.base.satp = d.satp)
    (hPmp1 : stage3PmpActive (stepClintTlb cfg i mt).clint.irq.base) :
    ClintArchEqModWalks (stepClintTlb cfg i mt).clint (stepClint i m) ∧
    tlbCoherent3 cfg (stepClintTlb cfg i mt).clint.irq.base (stepClintTlb cfg i mt).tlb := by
  have hRef := stepClintTlb_refines_stepClint_of_coherent cfg i mt hCoh
  have hArch1 := clintArchEq_trans hRef (stepClint_archEqModWalks i hArch)
  have hSatpStep : (stepClint i mt.clint).irq.base.satp = mt.clint.irq.base.satp := by
    rw [← clintArchEq_satp hRef, hSatp1, hSatp0]
  have hPmpStep : stage3PmpActive (stepClint i mt.clint).irq.base := by
    have hW := clintArchEq_with hRef; rw [hW]; exact hPmp1
  have hWalkEq : ∀ va, isCanonicalSv39 va = true →
      sv39WalkCore (stepClint i mt.clint).irq.base.mem (stepClint i mt.clint).irq.base.satp va
        (fun a => pmpAllow8Range (stepClint i mt.clint).irq.base PRIV_S a 8 PMP_R && inDramRange a 8) (fun _ => true) =
      sv39WalkCore mt.clint.irq.base.mem mt.clint.irq.base.satp va
        (fun a => pmpAllow8Range mt.clint.irq.base PRIV_S a 8 PMP_R && inDramRange a 8) (fun _ => true) := fun va _ =>
    sv39WalkCore_eq_of_cleanPt (d := d) (by rw [← clintArchEq_satp hRef]; exact hSatp1) hSatp0 hPmpStep hPmp0
      (fun a ha => by rw [← clintArchEq_mem hRef, hMem1]; exact hPt0 a ha) hPt0 va
  exact ⟨hArch1, stepClintTlb_preserves_coherent cfg i mt hCoh hSatpStep hWalkEq⟩

private def rrEA0 : HwTlbEntry :=
  { asid := satpAsid SATP_DOMA, vpn := vaVpn 0x2000#64, level := 0, pte := PTE_DOMA_CODE }

private def rrEAD : HwTlbEntry :=
  { asid := satpAsid SATP_DOMA, vpn := vaVpn 0x3000#64, level := 0, pte := PTE_DOMA_DATA }

private def rrEB0 : HwTlbEntry :=
  { asid := satpAsid SATP_DOMB, vpn := vaVpn 0x4000#64, level := 0, pte := PTE_DOMB_CODE }

private theorem rr_negSwitch_domA_step0_eq (smp : Sample) (mt0 : ClintTlbState)
    (hPriv0 : mt0.clint.irq.base.privMode = PRIV_U) (hHalt0 : mt0.clint.irq.base.halted = false)
    (hPc0 : mt0.clint.irq.base.pc = 0x2000#64) (hSatp0 : mt0.clint.irq.base.satp = SATP_DOMA)
    (hMs0 : mt0.clint.irq.base.mstatus = 0x0000000A00000080#64) (hPmp0 : stage3PmpActive mt0.clint.irq.base)
    (hPt0 : ∀ a, inPtPages a = true → mt0.clint.irq.base.mem a = cleanPtMem a)
    (hMie0 : mt0.clint.irq.mie = 128#64) (hSoft0 : mt0.clint.irq.soft = 0#64)
    (hMsip0 : mt0.clint.msip = 0#1) (hOff0 : mt0.clint.offset = 0#64)
    (hUlt0 : BitVec.ult smp.tick mt0.clint.mtimecmp = true)
    (hW0 : readU32 mt0.clint.irq.base.mem DOMA_CODE_BASE = encLui 5#5 3#20)
    (hTlb0 : mt0.tlb = []) :
    stepClintTlb rrCfgUntagged smp mt0 =
      { clint := { mt0.clint with irq := { mt0.clint.irq with base :=
          { (writeReg3 { mt0.clint.irq.base with
                          mcycle := mt0.clint.irq.base.mcycle + 1,
                          mmuWalks := mt0.clint.irq.base.mmuWalks + 1 } 5#5 0x3000#64) with pc := 0x2004#64 } } },
        tlb := [rrEA0], tlbHits := mt0.tlbHits } := by
  have hTaken0 : mt0.clint.irq.taken (mt0.clint.lines smp) = none := rr_umode_taken_none_tlb hMie0 hSoft0 hMsip0 hOff0 hUlt0
  have hStarts0 : mt0.clint.starts smp = true := by unfold ClintState.starts; rw [hHalt0, hTaken0]; rfl
  let m0 : Stage3TlbState := { base := { mt0.clint.irq.base with mcycle := mt0.clint.irq.base.mcycle + 1 }, tlb := mt0.tlb, tlbHits := mt0.tlbHits }
  have hTr0 : translateStage3Tlb rrCfgUntagged m0 mt0.clint.irq.base.pc 4 .exec =
      (.ok DOMA_CODE_BASE, { m0 with base := { m0.base with mmuWalks := m0.base.mmuWalks + 1 }, tlb := [rrEA0] }) := by
    rw [hPc0]; unfold translateStage3Tlb
    have hP0 : (m0.base.privMode == PRIV_M || satpMode m0.base.satp == SATP_MODE_BARE) = false := by
      change (mt0.clint.irq.base.privMode == PRIV_M || satpMode mt0.clint.irq.base.satp == SATP_MODE_BARE) = false
      rw [hPriv0, hSatp0]; decide
    have hSv0 : (satpMode m0.base.satp != SATP_MODE_SV39) = false := by
      change (satpMode mt0.clint.irq.base.satp != SATP_MODE_SV39) = false; rw [hSatp0]; decide
    have hWalk0 : sv39WalkStage3 m0.base 0x2000#64 .exec = .ok PTE_DOMA_CODE DOMA_CODE_BASE 0 := by
      rw [sv39WalkStage3_eq_ref (d := .A) (st := m0.base) hPriv0 hSatp0 hMs0 hPmp0 hPt0 (by decide) (by decide) (by decide)]
      exact rrRefUser_walk_pmp_neg.1
    have hPmp0Ok : pmpGate m0.base 0x2000#64 DOMA_CODE_BASE 4 .exec = .ok DOMA_CODE_BASE := by
      rw [pmpGate_eq_ref (d := .A) (st := m0.base) hPriv0 hSatp0 hPmp0]; exact rrRefUser_walk_pmp_neg.2.1
    rw [hP0, hSv0, show (!isCanonicalSv39 0x2000#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hT0 : m0.tlb = [] := hTlb0
    have hS0 : m0.base.satp = SATP_DOMA := hSatp0
    rw [hT0, hS0]; dsimp only [List.find?]; rw [hWalk0]; dsimp only; rw [hPmp0Ok]; rfl
  have hDec0 : decodeStage3 (encLui 5#5 3#20) = .base (.lui 5#5 3#20) := by decide
  have hCa0 : clintAccessTlb rrCfgUntagged mt0 = none := by
    unfold clintAccessTlb; dsimp only
    change (let (fRes, mFetch) := translateStage3Tlb rrCfgUntagged m0 mt0.clint.irq.base.pc 4 .exec; _) = none
    rw [hTr0]; dsimp only; rw [show (!inDramRange DOMA_CODE_BASE 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (match dataAccessOf mt0.clint.irq.base (decodeStage3 (readU32 mt0.clint.irq.base.mem DOMA_CODE_BASE)) with | _ => _) = none
    rw [hW0, hDec0]; rfl
  unfold stepClintTlb; rw [hStarts0, hCa0]; simp only [↓reduceIte]
  have hIrq0 : stepIrqTlb rrCfgUntagged (mt0.clint.lines smp) mt0 =
      let next := stepStage3Tlb rrCfgUntagged mt0.toStage3Tlb
      { clint := { mt0.clint with irq := { mt0.clint.irq with base := next.base } }
      , tlb := next.tlb, tlbHits := next.tlbHits } := by
    unfold stepIrqTlb; rw [hHalt0, hTaken0]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [rr_umode_irqAccessTlb_none rrCfgUntagged mt0.toStage3Tlb hPriv0]
  have hStep0 : stepStage3Tlb rrCfgUntagged mt0.toStage3Tlb =
      { base := { (writeReg3 { m0.base with mmuWalks := m0.base.mmuWalks + 1 } 5#5 0x3000#64) with pc := 0x2004#64 },
        tlb := [rrEA0], tlbHits := mt0.tlbHits } := by
    unfold stepStage3Tlb ClintTlbState.toStage3Tlb
    have hStop0 : mt0.clint.irq.base.stopped = false := by unfold Stage3State.stopped; exact hHalt0
    rw [hStop0]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (let (fRes, mFetch) := translateStage3Tlb rrCfgUntagged m0 mt0.clint.irq.base.pc 4 .exec; _) = _
    rw [hTr0]; dsimp only; rw [show (!inDramRange DOMA_CODE_BASE 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (let word := readU32 mt0.clint.irq.base.mem DOMA_CODE_BASE; _) = _
    rw [hW0, hDec0]; dsimp only [s3ExecBody]
    rw [show mt0.clint.irq.base.pc + 4#64 = 0x2004#64 by rw [hPc0]; decide,
        show BitVec.signExtend 64 ((3#20) ++ 0#12) = 0x3000#64 by decide]
  rw [hIrq0, hStep0]

private theorem rr_negSwitch_domA_step1_eq (smp : Sample) (mt1 : ClintTlbState) (val : BitVec 64)
    (hPriv1 : mt1.clint.irq.base.privMode = PRIV_U) (hHalt1 : mt1.clint.irq.base.halted = false)
    (hPc1 : mt1.clint.irq.base.pc = 0x2004#64) (hSatp1 : mt1.clint.irq.base.satp = SATP_DOMA)
    (hMs1 : mt1.clint.irq.base.mstatus = 0x0000000A00000080#64) (hPmp1 : stage3PmpActive mt1.clint.irq.base)
    (hPt1 : ∀ a, inPtPages a = true → mt1.clint.irq.base.mem a = cleanPtMem a)
    (hT0_1 : mt1.clint.irq.base.regs 5#5 = 0x3000#64)
    (hMie1 : mt1.clint.irq.mie = 128#64) (hSoft1 : mt1.clint.irq.soft = 0#64)
    (hMsip1 : mt1.clint.msip = 0#1) (hOff1 : mt1.clint.offset = 0#64)
    (hUlt1 : BitVec.ult smp.tick mt1.clint.mtimecmp = true)
    (hW1 : readU32 mt1.clint.irq.base.mem (DOMA_CODE_BASE + 4#64) = encLd 10#5 5#5 0#12)
    (hDA : readU64 mt1.clint.irq.base.mem DOMA_DATA_BASE = val)
    (hTlb1 : mt1.tlb = [rrEA0]) :
    stepClintTlb rrCfgUntagged smp mt1 =
      { clint := { mt1.clint with irq := { mt1.clint.irq with base :=
          { (writeReg3 { mt1.clint.irq.base with
                          mcycle := mt1.clint.irq.base.mcycle + 1,
                          mmuWalks := mt1.clint.irq.base.mmuWalks + 1 } 10#5 val) with pc := 0x2008#64 } } },
        tlb := [rrEAD, rrEA0], tlbHits := mt1.tlbHits + 1 } := by
  have hTaken1 : mt1.clint.irq.taken (mt1.clint.lines smp) = none := rr_umode_taken_none_tlb hMie1 hSoft1 hMsip1 hOff1 hUlt1
  have hStarts1 : mt1.clint.starts smp = true := by unfold ClintState.starts; rw [hHalt1, hTaken1]; rfl
  let m1_0 : Stage3TlbState := { base := { mt1.clint.irq.base with mcycle := mt1.clint.irq.base.mcycle + 1 }, tlb := mt1.tlb, tlbHits := mt1.tlbHits }
  have hTr1 : translateStage3Tlb rrCfgUntagged m1_0 mt1.clint.irq.base.pc 4 .exec =
      (.ok (DOMA_CODE_BASE + 4#64), { m1_0 with tlbHits := m1_0.tlbHits + 1 }) := by
    rw [hPc1]; unfold translateStage3Tlb
    have hP1 : (m1_0.base.privMode == PRIV_M || satpMode m1_0.base.satp == SATP_MODE_BARE) = false := by
      change (mt1.clint.irq.base.privMode == PRIV_M || satpMode mt1.clint.irq.base.satp == SATP_MODE_BARE) = false
      rw [hPriv1, hSatp1]; decide
    have hSv1 : (satpMode m1_0.base.satp != SATP_MODE_SV39) = false := by
      change (satpMode mt1.clint.irq.base.satp != SATP_MODE_SV39) = false; rw [hSatp1]; decide
    have hAllow1 : (!pteAllowsHw m1_0.base.privMode m1_0.base.mstatus rrEA0.pte .exec) = false := by
      change (!pteAllowsHw mt1.clint.irq.base.privMode mt1.clint.irq.base.mstatus PTE_DOMA_CODE .exec) = false
      rw [hPriv1, hMs1]; decide
    have hPmp1Ok : pmpGate m1_0.base 0x2004#64 (DOMA_CODE_BASE + 4#64) 4 .exec = .ok (DOMA_CODE_BASE + 4#64) := by
      rw [pmpGate_eq_ref (d := .A) (st := m1_0.base) hPriv1 hSatp1 hPmp1]; exact rrRefUser_walk_pmp_neg.2.2.1
    rw [hP1, hSv1, show (!isCanonicalSv39 0x2004#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hT1 : m1_0.tlb = [rrEA0] := hTlb1
    have hS1 : m1_0.base.satp = SATP_DOMA := hSatp1
    rw [hT1, hS1]; rw [show [rrEA0].find? (hwTlbMatches rrCfgUntagged (satpAsid SATP_DOMA) 0x2004#64) = some rrEA0 by decide]
    dsimp only; rw [hAllow1]; simp only [Bool.false_eq_true, ↓reduceIte,
      show leafPaOfLevel rrEA0.pte 0x2004#64 rrEA0.level = DOMA_CODE_BASE + 4#64 by decide, hPmp1Ok]
  have hDec1 : decodeStage3 (encLd 10#5 5#5 0#12) = .base (.ld 10#5 5#5 0#12) := by decide
  let mF1 : Stage3TlbState := { m1_0 with tlbHits := m1_0.tlbHits + 1 }
  have hDv1 : mF1.base.dataView = mF1.base := by
    unfold Stage3State.dataView effectivePriv
    have hC : (mF1.base.privMode == PRIV_M && mF1.base.mstatus.getLsbD 17) = false := by
      change (mt1.clint.irq.base.privMode == PRIV_M && _) = false; rw [hPriv1]; rfl
    rw [hC]; rfl
  have hDataVa : readReg3 mt1.clint.irq.base 5#5 + BitVec.signExtend 64 0#12 = 0x3000#64 := by
    change mt1.clint.irq.base.regs 5#5 + _ = _; rw [hT0_1]; decide
  have hTd : translateDataTlb rrCfgUntagged mF1 0x3000#64 8 .read =
      (.ok DOMA_DATA_BASE, { mF1 with base := { mF1.base with mmuWalks := mF1.base.mmuWalks + 1 }, tlb := [rrEAD, rrEA0] }) := by
    unfold translateDataTlb; rw [hDv1]; dsimp only; unfold translateStage3Tlb
    have hP : (mF1.base.privMode == PRIV_M || satpMode mF1.base.satp == SATP_MODE_BARE) = false := by
      change (mt1.clint.irq.base.privMode == PRIV_M || satpMode mt1.clint.irq.base.satp == SATP_MODE_BARE) = false
      rw [hPriv1, hSatp1]; decide
    have hSv : (satpMode mF1.base.satp != SATP_MODE_SV39) = false := by
      change (satpMode mt1.clint.irq.base.satp != SATP_MODE_SV39) = false; rw [hSatp1]; decide
    rw [hP, hSv, show (!isCanonicalSv39 0x3000#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hT1 : mF1.tlb = [rrEA0] := hTlb1
    have hS1 : mF1.base.satp = SATP_DOMA := hSatp1
    rw [hT1, hS1]; rw [show [rrEA0].find? (hwTlbMatches rrCfgUntagged (satpAsid SATP_DOMA) 0x3000#64) = none by decide]
    dsimp only
    have hW : sv39WalkStage3 mF1.base 0x3000#64 .read = .ok PTE_DOMA_DATA DOMA_DATA_BASE 0 := by
      rw [sv39WalkStage3_eq_ref (d := .A) (st := mF1.base) hPriv1 hSatp1 hMs1 hPmp1 hPt1 (by decide) (by decide) (by decide)]
      exact rrRefUser_walk_pmp_neg.2.2.2.2.2.1
    have hPg : pmpGate mF1.base 0x3000#64 DOMA_DATA_BASE 8 .read = .ok DOMA_DATA_BASE := by
      rw [pmpGate_eq_ref (d := .A) (st := mF1.base) hPriv1 hSatp1 hPmp1]; exact rrRefUser_walk_pmp_neg.2.2.2.2.2.2.1
    rw [hW]; dsimp only; rw [hPg]; rfl
  have hCa1 : clintAccessTlb rrCfgUntagged mt1 = none := by
    unfold clintAccessTlb; dsimp only
    change (let (fRes, mFetch) := translateStage3Tlb rrCfgUntagged m1_0 mt1.clint.irq.base.pc 4 .exec; _) = none
    rw [hTr1]; dsimp only; rw [show (!inDramRange (DOMA_CODE_BASE + 4#64) 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (match dataAccessOf mt1.clint.irq.base (decodeStage3 (readU32 mt1.clint.irq.base.mem (DOMA_CODE_BASE + 4#64))) with | _ => _) = none
    rw [hW1, hDec1]; dsimp only [dataAccessOf]
    change (let (dRes, mData) := translateDataTlb rrCfgUntagged mF1 (readReg3 mt1.clint.irq.base 5#5 + BitVec.signExtend 64 0#12) 8 .read; _) = none
    rw [hDataVa, hTd]; dsimp only; rw [show clintAt DOMA_DATA_BASE 8 = none by decide]; rfl
  unfold stepClintTlb; rw [hStarts1, hCa1]; simp only [↓reduceIte]
  have hIrq1 : stepIrqTlb rrCfgUntagged (mt1.clint.lines smp) mt1 =
      let next := stepStage3Tlb rrCfgUntagged mt1.toStage3Tlb
      { clint := { mt1.clint with irq := { mt1.clint.irq with base := next.base } }
      , tlb := next.tlb, tlbHits := next.tlbHits } := by
    unfold stepIrqTlb; rw [hHalt1, hTaken1]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [rr_umode_irqAccessTlb_none rrCfgUntagged mt1.toStage3Tlb hPriv1]
  have hS1 : stepStage3Tlb rrCfgUntagged mt1.toStage3Tlb =
      { base := { (writeReg3 { mF1.base with mmuWalks := mF1.base.mmuWalks + 1 } 10#5 val) with pc := 0x2008#64 },
        tlb := [rrEAD, rrEA0], tlbHits := mt1.tlbHits + 1 } := by
    unfold stepStage3Tlb ClintTlbState.toStage3Tlb
    have hStop1 : mt1.clint.irq.base.stopped = false := by unfold Stage3State.stopped; exact hHalt1
    rw [hStop1]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (let (fRes, mFetch) := translateStage3Tlb rrCfgUntagged m1_0 mt1.clint.irq.base.pc 4 .exec; _) = _
    rw [hTr1]; dsimp only; rw [show (!inDramRange (DOMA_CODE_BASE + 4#64) 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (let word := readU32 mt1.clint.irq.base.mem (DOMA_CODE_BASE + 4#64); _) = _
    rw [hW1, hDec1]; dsimp only; unfold doLoad3Tlb
    have hVa1 : readReg3 mF1.base 5#5 + BitVec.signExtend 64 0#12 = 0x3000#64 := hDataVa
    rw [hVa1, hTd]; dsimp only; rw [show inDramRange DOMA_DATA_BASE 8 = true by decide]; simp only [↓reduceIte]
    have hRd : readU64 { mF1.base with mmuWalks := mF1.base.mmuWalks + 1 }.mem DOMA_DATA_BASE = val := hDA
    rw [hRd, show mt1.clint.irq.base.pc + 4#64 = 0x2008#64 by rw [hPc1]; decide]
  rw [hIrq1, hS1]

private theorem rr_negSwitch_domA_step2_eq (smp : Sample) (mt2 : ClintTlbState)
    (hPriv2 : mt2.clint.irq.base.privMode = PRIV_U) (hHalt2 : mt2.clint.irq.base.halted = false)
    (hPc2 : mt2.clint.irq.base.pc = 0x2008#64) (hSatp2 : mt2.clint.irq.base.satp = SATP_DOMA)
    (hMs2 : mt2.clint.irq.base.mstatus = 0x0000000A00000080#64) (hPmp2 : stage3PmpActive mt2.clint.irq.base)
    (hMie2 : mt2.clint.irq.mie = 128#64) (hSoft2 : mt2.clint.irq.soft = 0#64)
    (hMsip2 : mt2.clint.msip = 0#1) (hOff2 : mt2.clint.offset = 0#64)
    (hUlt2 : BitVec.ult smp.tick mt2.clint.mtimecmp = true)
    (hW2 : readU32 mt2.clint.irq.base.mem (DOMA_CODE_BASE + 8#64) = encAddi 17#5 0#5 5#12)
    (hTlb2 : mt2.tlb = [rrEAD, rrEA0]) :
    stepClintTlb rrCfgUntagged smp mt2 =
      { clint := { mt2.clint with irq := { mt2.clint.irq with base :=
          { writeReg3 { mt2.clint.irq.base with mcycle := mt2.clint.irq.base.mcycle + 1 } 17#5 5#64 with pc := 0x200C#64 } } }
      , tlb := [rrEAD, rrEA0], tlbHits := mt2.tlbHits + 1 } := by
  have hTaken2 : mt2.clint.irq.taken (mt2.clint.lines smp) = none := rr_umode_taken_none_tlb hMie2 hSoft2 hMsip2 hOff2 hUlt2
  have hStarts2 : mt2.clint.starts smp = true := by unfold ClintState.starts; rw [hHalt2, hTaken2]; rfl
  let m2_0 : Stage3TlbState := { base := { mt2.clint.irq.base with mcycle := mt2.clint.irq.base.mcycle + 1 }, tlb := mt2.tlb, tlbHits := mt2.tlbHits }
  have hTr2 : translateStage3Tlb rrCfgUntagged m2_0 mt2.clint.irq.base.pc 4 .exec =
      (.ok (DOMA_CODE_BASE + 8#64), { m2_0 with tlbHits := m2_0.tlbHits + 1 }) := by
    rw [hPc2]; unfold translateStage3Tlb
    have hP2 : (m2_0.base.privMode == PRIV_M || satpMode m2_0.base.satp == SATP_MODE_BARE) = false := by
      change (mt2.clint.irq.base.privMode == PRIV_M || satpMode mt2.clint.irq.base.satp == SATP_MODE_BARE) = false
      rw [hPriv2, hSatp2]; decide
    have hSv2 : (satpMode m2_0.base.satp != SATP_MODE_SV39) = false := by
      change (satpMode mt2.clint.irq.base.satp != SATP_MODE_SV39) = false; rw [hSatp2]; decide
    have hAllow2 : (!pteAllowsHw m2_0.base.privMode m2_0.base.mstatus rrEA0.pte .exec) = false := by
      change (!pteAllowsHw mt2.clint.irq.base.privMode mt2.clint.irq.base.mstatus PTE_DOMA_CODE .exec) = false
      rw [hPriv2, hMs2]; decide
    have hPmp2Ok : pmpGate m2_0.base 0x2008#64 (DOMA_CODE_BASE + 8#64) 4 .exec = .ok (DOMA_CODE_BASE + 8#64) := by
      rw [pmpGate_eq_ref (d := .A) (st := m2_0.base) hPriv2 hSatp2 hPmp2]; exact rrRefUser_walk_pmp_neg.2.2.2.1
    rw [hP2, hSv2, show (!isCanonicalSv39 0x2008#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hT2 : m2_0.tlb = [rrEAD, rrEA0] := hTlb2
    have hS2 : m2_0.base.satp = SATP_DOMA := hSatp2
    rw [hT2, hS2]; rw [show [rrEAD, rrEA0].find? (hwTlbMatches rrCfgUntagged (satpAsid SATP_DOMA) 0x2008#64) = some rrEA0 by decide]
    dsimp only; rw [hAllow2]; simp only [Bool.false_eq_true, ↓reduceIte,
      show leafPaOfLevel rrEA0.pte 0x2008#64 rrEA0.level = DOMA_CODE_BASE + 8#64 by decide, hPmp2Ok]
  have hDec2 : decodeStage3 (encAddi 17#5 0#5 5#12) = .base (.addi 17#5 0#5 5#12) := by decide
  have hCa2 : clintAccessTlb rrCfgUntagged mt2 = none := by
    unfold clintAccessTlb; dsimp only
    change (let (fRes, mFetch) := translateStage3Tlb rrCfgUntagged m2_0 mt2.clint.irq.base.pc 4 .exec; _) = none
    rw [hTr2]; dsimp only; rw [show (!inDramRange (DOMA_CODE_BASE + 8#64) 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (match dataAccessOf mt2.clint.irq.base (decodeStage3 (readU32 mt2.clint.irq.base.mem (DOMA_CODE_BASE + 8#64))) with | _ => _) = none
    rw [hW2, hDec2]; rfl
  unfold stepClintTlb; rw [hStarts2, hCa2]; simp only [↓reduceIte]
  have hIrq2 : stepIrqTlb rrCfgUntagged (mt2.clint.lines smp) mt2 =
      let next := stepStage3Tlb rrCfgUntagged mt2.toStage3Tlb
      { clint := { mt2.clint with irq := { mt2.clint.irq with base := next.base } }
      , tlb := next.tlb, tlbHits := next.tlbHits } := by
    unfold stepIrqTlb; rw [hHalt2, hTaken2]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [rr_umode_irqAccessTlb_none rrCfgUntagged mt2.toStage3Tlb hPriv2]
  have hS2 : stepStage3Tlb rrCfgUntagged mt2.toStage3Tlb =
      { base := { writeReg3 m2_0.base 17#5 5#64 with pc := 0x200C#64 }
      , tlb := [rrEAD, rrEA0], tlbHits := mt2.tlbHits + 1 } := by
    unfold stepStage3Tlb ClintTlbState.toStage3Tlb
    have hStop2 : mt2.clint.irq.base.stopped = false := by unfold Stage3State.stopped; exact hHalt2
    rw [hStop2]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (let (fRes, mFetch) := translateStage3Tlb rrCfgUntagged m2_0 mt2.clint.irq.base.pc 4 .exec; _) = _
    rw [hTr2]; dsimp only; rw [show (!inDramRange (DOMA_CODE_BASE + 8#64) 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (let word := readU32 mt2.clint.irq.base.mem (DOMA_CODE_BASE + 8#64); _) = _
    rw [hW2, hDec2]; dsimp only [s3ExecBody]
    have hR0 : readReg3 m2_0.base 0#5 + BitVec.signExtend 64 5#12 = 5#64 := by
      unfold readReg3; simp only [beq_self_eq_true, ↓reduceIte]; decide
    have hT2' : m2_0.tlb = [rrEAD, rrEA0] := hTlb2
    rw [hR0, show mt2.clint.irq.base.pc + 4#64 = 0x200C#64 by rw [hPc2]; decide, hT2']
  rw [hIrq2, hS2]

private theorem rr_negSwitch_domA_step3_eq (smp : Sample) (mt3 : ClintTlbState)
    (hPriv3 : mt3.clint.irq.base.privMode = PRIV_U) (hHalt3 : mt3.clint.irq.base.halted = false)
    (hPc3 : mt3.clint.irq.base.pc = 0x200C#64) (hSatp3 : mt3.clint.irq.base.satp = SATP_DOMA)
    (hMs3 : mt3.clint.irq.base.mstatus = 0x0000000A00000080#64)
    (hMtvec3 : mt3.clint.irq.base.mtvec = RR_TRAP_HANDLER_PC)
    (hPmp3 : stage3PmpActive mt3.clint.irq.base)
    (hMie3 : mt3.clint.irq.mie = 128#64) (hSoft3 : mt3.clint.irq.soft = 0#64)
    (hMsip3 : mt3.clint.msip = 0#1) (hOff3 : mt3.clint.offset = 0#64)
    (hUlt3 : BitVec.ult smp.tick mt3.clint.mtimecmp = true)
    (hW3 : readU32 mt3.clint.irq.base.mem (DOMA_CODE_BASE + 12#64) = encEcall)
    (hTlb3 : mt3.tlb = [rrEAD, rrEA0]) :
    stepClintTlb rrCfgUntagged smp mt3 =
      { clint := { mt3.clint with irq := { mt3.clint.irq with base :=
          { mt3.clint.irq.base with
              mcycle := mt3.clint.irq.base.mcycle + 1,
              mepc := 0x200C#64, mcause := CAUSE_ECALL_U, mtval := 0#64,
              aux := { mt3.clint.irq.base.aux with instretOff := mt3.clint.irq.base.aux.instretOff - 1#64 },
              privMode := PRIV_M, mstatus := 0x0000000A00000000#64, pc := RR_TRAP_HANDLER_PC } } }
      , tlb := [rrEAD, rrEA0], tlbHits := mt3.tlbHits + 1 } := by
  have hTaken3 : mt3.clint.irq.taken (mt3.clint.lines smp) = none := rr_umode_taken_none_tlb hMie3 hSoft3 hMsip3 hOff3 hUlt3
  have hStarts3 : mt3.clint.starts smp = true := by unfold ClintState.starts; rw [hHalt3, hTaken3]; rfl
  let m3_0 : Stage3TlbState := { base := { mt3.clint.irq.base with mcycle := mt3.clint.irq.base.mcycle + 1 }, tlb := mt3.tlb, tlbHits := mt3.tlbHits }
  have hTr3 : translateStage3Tlb rrCfgUntagged m3_0 mt3.clint.irq.base.pc 4 .exec =
      (.ok (DOMA_CODE_BASE + 12#64), { m3_0 with tlbHits := m3_0.tlbHits + 1 }) := by
    rw [hPc3]; unfold translateStage3Tlb
    have hP3 : (m3_0.base.privMode == PRIV_M || satpMode m3_0.base.satp == SATP_MODE_BARE) = false := by
      change (mt3.clint.irq.base.privMode == PRIV_M || satpMode mt3.clint.irq.base.satp == SATP_MODE_BARE) = false
      rw [hPriv3, hSatp3]; decide
    have hSv3 : (satpMode m3_0.base.satp != SATP_MODE_SV39) = false := by
      change (satpMode mt3.clint.irq.base.satp != SATP_MODE_SV39) = false; rw [hSatp3]; decide
    have hAllow3 : (!pteAllowsHw m3_0.base.privMode m3_0.base.mstatus rrEA0.pte .exec) = false := by
      change (!pteAllowsHw mt3.clint.irq.base.privMode mt3.clint.irq.base.mstatus PTE_DOMA_CODE .exec) = false
      rw [hPriv3, hMs3]; decide
    have hPmp3Ok : pmpGate m3_0.base 0x200C#64 (DOMA_CODE_BASE + 12#64) 4 .exec = .ok (DOMA_CODE_BASE + 12#64) := by
      rw [pmpGate_eq_ref (d := .A) (st := m3_0.base) hPriv3 hSatp3 hPmp3]; exact rrRefUser_walk_pmp_neg.2.2.2.2.1
    rw [hP3, hSv3, show (!isCanonicalSv39 0x200C#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hT3 : m3_0.tlb = [rrEAD, rrEA0] := hTlb3
    have hS3 : m3_0.base.satp = SATP_DOMA := hSatp3
    rw [hT3, hS3]; rw [show [rrEAD, rrEA0].find? (hwTlbMatches rrCfgUntagged (satpAsid SATP_DOMA) 0x200C#64) = some rrEA0 by decide]
    dsimp only; rw [hAllow3]; simp only [Bool.false_eq_true, ↓reduceIte,
      show leafPaOfLevel rrEA0.pte 0x200C#64 rrEA0.level = DOMA_CODE_BASE + 12#64 by decide, hPmp3Ok]
  have hDec3 : decodeStage3 encEcall = .base .ecall := by decide
  have hCa3 : clintAccessTlb rrCfgUntagged mt3 = none := by
    unfold clintAccessTlb; dsimp only
    change (let (fRes, mFetch) := translateStage3Tlb rrCfgUntagged m3_0 mt3.clint.irq.base.pc 4 .exec; _) = none
    rw [hTr3]; dsimp only; rw [show (!inDramRange (DOMA_CODE_BASE + 12#64) 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (match dataAccessOf mt3.clint.irq.base (decodeStage3 (readU32 mt3.clint.irq.base.mem (DOMA_CODE_BASE + 12#64))) with | _ => _) = none
    rw [hW3, hDec3]; rfl
  unfold stepClintTlb; rw [hStarts3, hCa3]; simp only [↓reduceIte]
  have hIrq3 : stepIrqTlb rrCfgUntagged (mt3.clint.lines smp) mt3 =
      let next := stepStage3Tlb rrCfgUntagged mt3.toStage3Tlb
      { clint := { mt3.clint with irq := { mt3.clint.irq with base := next.base } }
      , tlb := next.tlb, tlbHits := next.tlbHits } := by
    unfold stepIrqTlb; rw [hHalt3, hTaken3]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [rr_umode_irqAccessTlb_none rrCfgUntagged mt3.toStage3Tlb hPriv3]
  have hS3 : stepStage3Tlb rrCfgUntagged mt3.toStage3Tlb =
      { base := { mt3.clint.irq.base with
          mcycle := mt3.clint.irq.base.mcycle + 1,
          mepc := 0x200C#64, mcause := CAUSE_ECALL_U, mtval := 0#64,
          aux := { mt3.clint.irq.base.aux with instretOff := mt3.clint.irq.base.aux.instretOff - 1#64 },
          privMode := PRIV_M, mstatus := 0x0000000A00000000#64, pc := RR_TRAP_HANDLER_PC }
      , tlb := [rrEAD, rrEA0], tlbHits := mt3.tlbHits + 1 } := by
    unfold stepStage3Tlb ClintTlbState.toStage3Tlb
    have hStop3 : mt3.clint.irq.base.stopped = false := by unfold Stage3State.stopped; exact hHalt3
    rw [hStop3]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (let (fRes, mFetch) := translateStage3Tlb rrCfgUntagged m3_0 mt3.clint.irq.base.pc 4 .exec; _) = _
    rw [hTr3]; dsimp only; rw [show (!inDramRange (DOMA_CODE_BASE + 12#64) 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (let word := readU32 mt3.clint.irq.base.mem (DOMA_CODE_BASE + 12#64); _) = _
    rw [hW3, hDec3]; dsimp only [s3ExecBody]; unfold trap3
    have hCause : (if m3_0.base.privMode == PRIV_U then CAUSE_ECALL_U else if m3_0.base.privMode == PRIV_S then CAUSE_ECALL_S else CAUSE_ECALL_M) = CAUSE_ECALL_U := by
      change (if mt3.clint.irq.base.privMode == PRIV_U then _ else if mt3.clint.irq.base.privMode == PRIV_S then _ else _) = _
      rw [hPriv3]; decide
    have hMsT : mstatusTrap m3_0.base.mstatus m3_0.base.privMode = 0x0000000A00000000#64 := by
      change mstatusTrap mt3.clint.irq.base.mstatus mt3.clint.irq.base.privMode = _
      rw [hMs3, hPriv3]; decide
    have hPcT : m3_0.base.mtvec &&& ~~~3#64 = RR_TRAP_HANDLER_PC := by
      change mt3.clint.irq.base.mtvec &&& ~~~3#64 = _; rw [hMtvec3]; decide
    have hTvNe : (m3_0.base.mtvec != 0#64) = true := by
      change (mt3.clint.irq.base.mtvec != 0#64) = true; rw [hMtvec3]; decide
    have hEpcT : m3_0.base.pc = 0x200C#64 := hPc3
    have hT3' : m3_0.tlb = [rrEAD, rrEA0] := hTlb3
    rw [hCause, hMsT, hPcT, hTvNe, hEpcT, hT3']; simp only [↓reduceIte]; rfl
  rw [hIrq3, hS3]

private def negSwitchDomARegs (val : BitVec 64) (r : BitVec 5) : BitVec 64 :=
  if r == 17#5 then 5#64 else if r == 10#5 then val else if r == 5#5 then 0x3000#64 else 0#64

private theorem rr_negSwitch_domA_4steps (smps : Nat → Sample) (mt0 : ClintTlbState) (m0 : ClintState) (val : BitVec 64)
    (hArch0 : ClintArchEqModWalks mt0.clint m0) (hTlb0 : mt0.tlb = [])
    (hPriv0 : mt0.clint.irq.base.privMode = PRIV_U) (hHalt0 : mt0.clint.irq.base.halted = false)
    (hPc0 : mt0.clint.irq.base.pc = 0x2000#64) (hRegs0 : ∀ r, mt0.clint.irq.base.regs r = 0#64)
    (hSatp0 : mt0.clint.irq.base.satp = SATP_DOMA)
    (hMs0 : mt0.clint.irq.base.mstatus = 0x0000000A00000080#64)
    (hMtvec0 : mt0.clint.irq.base.mtvec = RR_TRAP_HANDLER_PC)
    (hPmp0 : stage3PmpActive mt0.clint.irq.base)
    (hPt0 : ∀ a, inPtPages a = true → mt0.clint.irq.base.mem a = cleanPtMem a)
    (hMie0 : mt0.clint.irq.mie = 128#64) (hSoft0 : mt0.clint.irq.soft = 0#64)
    (hMsip0 : mt0.clint.msip = 0#1) (hOff0 : mt0.clint.offset = 0#64)
    (hUlt0 : BitVec.ult (smps 0).tick mt0.clint.mtimecmp = true)
    (hUlt1 : BitVec.ult (smps 1).tick mt0.clint.mtimecmp = true)
    (hUlt2 : BitVec.ult (smps 2).tick mt0.clint.mtimecmp = true)
    (hUlt3 : BitVec.ult (smps 3).tick mt0.clint.mtimecmp = true)
    (hW0 : readU32 mt0.clint.irq.base.mem DOMA_CODE_BASE = encLui 5#5 3#20)
    (hW1 : readU32 mt0.clint.irq.base.mem (DOMA_CODE_BASE + 4#64) = encLd 10#5 5#5 0#12)
    (hW2 : readU32 mt0.clint.irq.base.mem (DOMA_CODE_BASE + 8#64) = encAddi 17#5 0#5 5#12)
    (hW3 : readU32 mt0.clint.irq.base.mem (DOMA_CODE_BASE + 12#64) = encEcall)
    (hDA : readU64 mt0.clint.irq.base.mem DOMA_DATA_BASE = val) :
    let mt4 := runClintTlb rrCfgUntagged 4 smps mt0
    mt4 = { clint := { mt0.clint with irq := { mt0.clint.irq with base :=
        { mt0.clint.irq.base with
            pc := RR_TRAP_HANDLER_PC, regs := negSwitchDomARegs val,
            mcycle := mt0.clint.irq.base.mcycle + 4,
            mmuWalks := mt0.clint.irq.base.mmuWalks + 2,
            mepc := 0x200C#64, mcause := CAUSE_ECALL_U, mtval := 0#64,
            aux := { mt0.clint.irq.base.aux with instretOff := mt0.clint.irq.base.aux.instretOff - 1#64 },
            privMode := PRIV_M, mstatus := 0x0000000A00000000#64 } } },
            tlb := [rrEAD, rrEA0], tlbHits := mt0.tlbHits + 3 } ∧
    ClintArchEqModWalks mt4.clint (runClint 4 smps m0) ∧
    (runClint 1 smps m0).irq.base.privMode = PRIV_U ∧
    (runClint 2 smps m0).irq.base.privMode = PRIV_U ∧
    (runClint 3 smps m0).irq.base.privMode = PRIV_U := by
  dsimp only
  have hCoh0 : tlbCoherent3 rrCfgUntagged mt0.clint.irq.base mt0.tlb := by rw [hTlb0]; intro _ _ he; cases he
  obtain ⟨mt1, hmt1⟩ : ∃ x, x = stepClintTlb rrCfgUntagged (smps 0) mt0 := ⟨_, rfl⟩
  have hS0 := rr_negSwitch_domA_step0_eq (smps 0) mt0 hPriv0 hHalt0 hPc0 hSatp0 hMs0 hPmp0 hPt0 hMie0 hSoft0 hMsip0 hOff0 hUlt0 hW0 hTlb0
  have hWr0 := writeReg3_fields { mt0.clint.irq.base with mcycle := mt0.clint.irq.base.mcycle + 1, mmuWalks := mt0.clint.irq.base.mmuWalks + 1 } 5#5 0x3000#64
  have hPmp1 : stage3PmpActive mt1.clint.irq.base := by
    rw [hmt1, hS0]; exact ⟨hWr0.2.2.2.2.1.trans hPmp0.1, hWr0.2.2.2.2.2.1.trans hPmp0.2.1, hWr0.2.2.2.2.2.2.1.trans hPmp0.2.2.1,
      hWr0.2.2.2.2.2.2.2.1.trans hPmp0.2.2.2.1, hWr0.2.2.2.2.2.2.2.2.1.trans hPmp0.2.2.2.2.1,
      hWr0.2.2.2.2.2.2.2.2.2.1.trans hPmp0.2.2.2.2.2.1, hWr0.2.2.2.2.2.2.2.2.2.2.1.trans hPmp0.2.2.2.2.2.2.1,
      hWr0.2.2.2.2.2.2.2.2.2.2.2.1.trans hPmp0.2.2.2.2.2.2.2.1, hWr0.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hPmp0.2.2.2.2.2.2.2.2⟩
  obtain ⟨hArch1, hCoh1⟩ := rr_stepClintTlb_coherence_lift rrCfgUntagged .A (smps 0) hCoh0 hArch0 hSatp0 hPmp0 hPt0
    (by rw [hS0]; exact hWr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (by rw [hS0]; exact hWr0.2.2.2.1.trans hSatp0) (by rw [← hmt1]; exact hPmp1)
  rw [← hmt1] at hArch1 hCoh1
  have hPriv1 : mt1.clint.irq.base.privMode = PRIV_U := by rw [hmt1, hS0]; exact hWr0.1.trans hPriv0
  have hHalt1 : mt1.clint.irq.base.halted = false := by rw [hmt1, hS0]; exact hWr0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hHalt0
  have hSatp1 : mt1.clint.irq.base.satp = SATP_DOMA := by rw [hmt1, hS0]; exact hWr0.2.2.2.1.trans hSatp0
  have hMs1 : mt1.clint.irq.base.mstatus = 0x0000000A00000080#64 := by rw [hmt1, hS0]; exact hWr0.2.1.trans hMs0
  have hMem1 : mt1.clint.irq.base.mem = mt0.clint.irq.base.mem := by rw [hmt1, hS0]; exact hWr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hT0_1 : mt1.clint.irq.base.regs 5#5 = 0x3000#64 := by
    rw [hmt1, hS0]; unfold writeReg3; simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  obtain ⟨mt2, hmt2⟩ : ∃ x, x = stepClintTlb rrCfgUntagged (smps 1) mt1 := ⟨_, rfl⟩
  have hS1 := rr_negSwitch_domA_step1_eq (smps 1) mt1 val hPriv1 hHalt1 (by rw [hmt1, hS0]) hSatp1 hMs1 hPmp1
    (fun a ha => by rw [hMem1]; exact hPt0 a ha) hT0_1
    (by rw [hmt1, hS0]; exact hMie0) (by rw [hmt1, hS0]; exact hSoft0) (by rw [hmt1, hS0]; exact hMsip0)
    (by rw [hmt1, hS0]; exact hOff0) (by rw [hmt1, hS0]; exact hUlt1)
    (by rw [hMem1]; exact hW1) (by rw [hMem1]; exact hDA) (by rw [hmt1, hS0])
  have hWr1 := writeReg3_fields { mt1.clint.irq.base with mcycle := mt1.clint.irq.base.mcycle + 1, mmuWalks := mt1.clint.irq.base.mmuWalks + 1 } 10#5 val
  have hPmp2 : stage3PmpActive mt2.clint.irq.base := by
    rw [hmt2, hS1]; exact ⟨hWr1.2.2.2.2.1.trans hPmp1.1, hWr1.2.2.2.2.2.1.trans hPmp1.2.1, hWr1.2.2.2.2.2.2.1.trans hPmp1.2.2.1,
      hWr1.2.2.2.2.2.2.2.1.trans hPmp1.2.2.2.1, hWr1.2.2.2.2.2.2.2.2.1.trans hPmp1.2.2.2.2.1,
      hWr1.2.2.2.2.2.2.2.2.2.1.trans hPmp1.2.2.2.2.2.1, hWr1.2.2.2.2.2.2.2.2.2.2.1.trans hPmp1.2.2.2.2.2.2.1,
      hWr1.2.2.2.2.2.2.2.2.2.2.2.1.trans hPmp1.2.2.2.2.2.2.2.1, hWr1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hPmp1.2.2.2.2.2.2.2.2⟩
  obtain ⟨hArch2, hCoh2⟩ := rr_stepClintTlb_coherence_lift rrCfgUntagged .A (smps 1) hCoh1 hArch1 hSatp1 hPmp1
    (fun a ha => by rw [hMem1]; exact hPt0 a ha)
    (by rw [hS1]; exact hWr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (by rw [hS1]; exact hWr1.2.2.2.1.trans hSatp1) (by rw [← hmt2]; exact hPmp2)
  rw [← hmt2] at hArch2 hCoh2
  have hPriv2 : mt2.clint.irq.base.privMode = PRIV_U := by rw [hmt2, hS1]; exact hWr1.1.trans hPriv1
  have hHalt2 : mt2.clint.irq.base.halted = false := by rw [hmt2, hS1]; exact hWr1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hHalt1
  have hSatp2 : mt2.clint.irq.base.satp = SATP_DOMA := by rw [hmt2, hS1]; exact hWr1.2.2.2.1.trans hSatp1
  have hMs2 : mt2.clint.irq.base.mstatus = 0x0000000A00000080#64 := by rw [hmt2, hS1]; exact hWr1.2.1.trans hMs1
  have hMem2 : mt2.clint.irq.base.mem = mt0.clint.irq.base.mem := by rw [hmt2, hS1]; exact hWr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hMem1
  obtain ⟨mt3, hmt3⟩ : ∃ x, x = stepClintTlb rrCfgUntagged (smps 2) mt2 := ⟨_, rfl⟩
  have hS2 := rr_negSwitch_domA_step2_eq (smps 2) mt2 hPriv2 hHalt2 (by rw [hmt2, hS1]) hSatp2 hMs2 hPmp2
    (by rw [hmt2, hS1, hmt1, hS0]; exact hMie0) (by rw [hmt2, hS1, hmt1, hS0]; exact hSoft0)
    (by rw [hmt2, hS1, hmt1, hS0]; exact hMsip0) (by rw [hmt2, hS1, hmt1, hS0]; exact hOff0)
    (by rw [hmt2, hS1, hmt1, hS0]; exact hUlt2) (by rw [hMem2]; exact hW2) (by rw [hmt2, hS1])
  have hWr2 := writeReg3_fields { mt2.clint.irq.base with mcycle := mt2.clint.irq.base.mcycle + 1 } 17#5 5#64
  have hPmp3 : stage3PmpActive mt3.clint.irq.base := by
    rw [hmt3, hS2]; exact ⟨hWr2.2.2.2.2.1.trans hPmp2.1, hWr2.2.2.2.2.2.1.trans hPmp2.2.1, hWr2.2.2.2.2.2.2.1.trans hPmp2.2.2.1,
      hWr2.2.2.2.2.2.2.2.1.trans hPmp2.2.2.2.1, hWr2.2.2.2.2.2.2.2.2.1.trans hPmp2.2.2.2.2.1,
      hWr2.2.2.2.2.2.2.2.2.2.1.trans hPmp2.2.2.2.2.2.1, hWr2.2.2.2.2.2.2.2.2.2.2.1.trans hPmp2.2.2.2.2.2.2.1,
      hWr2.2.2.2.2.2.2.2.2.2.2.2.1.trans hPmp2.2.2.2.2.2.2.2.1, hWr2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hPmp2.2.2.2.2.2.2.2.2⟩
  obtain ⟨hArch3, hCoh3⟩ := rr_stepClintTlb_coherence_lift rrCfgUntagged .A (smps 2) hCoh2 hArch2 hSatp2 hPmp2
    (fun a ha => by rw [hMem2]; exact hPt0 a ha)
    (by rw [hS2]; exact hWr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (by rw [hS2]; exact hWr2.2.2.2.1.trans hSatp2) (by rw [← hmt3]; exact hPmp3)
  rw [← hmt3] at hArch3 hCoh3
  have hPriv3 : mt3.clint.irq.base.privMode = PRIV_U := by rw [hmt3, hS2]; exact hWr2.1.trans hPriv2
  have hHalt3 : mt3.clint.irq.base.halted = false := by rw [hmt3, hS2]; exact hWr2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hHalt2
  have hSatp3 : mt3.clint.irq.base.satp = SATP_DOMA := by rw [hmt3, hS2]; exact hWr2.2.2.2.1.trans hSatp2
  have hMs3 : mt3.clint.irq.base.mstatus = 0x0000000A00000080#64 := by rw [hmt3, hS2]; exact hWr2.2.1.trans hMs2
  have hMtvec3 : mt3.clint.irq.base.mtvec = RR_TRAP_HANDLER_PC := by
    rw [hmt3, hS2]; exact hWr2.2.2.1.trans (by rw [hmt2, hS1]; exact hWr1.2.2.1.trans (by rw [hmt1, hS0]; exact hWr0.2.2.1.trans hMtvec0))
  have hMem3 : mt3.clint.irq.base.mem = mt0.clint.irq.base.mem := by rw [hmt3, hS2]; exact hWr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hMem2
  have hS3 := rr_negSwitch_domA_step3_eq (smps 3) mt3 hPriv3 hHalt3 (by rw [hmt3, hS2]) hSatp3 hMs3 hMtvec3 hPmp3
    (by rw [hmt3, hS2, hmt2, hS1, hmt1, hS0]; exact hMie0) (by rw [hmt3, hS2, hmt2, hS1, hmt1, hS0]; exact hSoft0)
    (by rw [hmt3, hS2, hmt2, hS1, hmt1, hS0]; exact hMsip0) (by rw [hmt3, hS2, hmt2, hS1, hmt1, hS0]; exact hOff0)
    (by rw [hmt3, hS2, hmt2, hS1, hmt1, hS0]; exact hUlt3) (by rw [hMem3]; exact hW3) (by rw [hmt3, hS2])
  have hArch4 : ClintArchEqModWalks (stepClintTlb rrCfgUntagged (smps 3) mt3).clint
      (stepClint (smps 3) (stepClint (smps 2) (stepClint (smps 1) (stepClint (smps 0) m0)))) :=
    clintArchEq_trans (stepClintTlb_refines_stepClint_of_coherent rrCfgUntagged (smps 3) mt3 hCoh3)
      (stepClint_archEqModWalks (smps 3) hArch3)
  have hRun4T : runClintTlb rrCfgUntagged 4 smps mt0 = stepClintTlb rrCfgUntagged (smps 3) mt3 := by
    change stepClintTlb rrCfgUntagged (smps 3) (stepClintTlb rrCfgUntagged (smps 2)
      (stepClintTlb rrCfgUntagged (smps 1) (stepClintTlb rrCfgUntagged (smps 0) mt0))) = _
    rw [← hmt1, ← hmt2, ← hmt3]
  have hRun4M : runClint 4 smps m0 = stepClint (smps 3) (stepClint (smps 2) (stepClint (smps 1) (stepClint (smps 0) m0))) := rfl
  have hEq4 : runClintTlb rrCfgUntagged 4 smps mt0 =
      { clint := { mt0.clint with irq := { mt0.clint.irq with base :=
          { mt0.clint.irq.base with
              pc := RR_TRAP_HANDLER_PC, regs := negSwitchDomARegs val,
              mcycle := mt0.clint.irq.base.mcycle + 4,
              mmuWalks := mt0.clint.irq.base.mmuWalks + 2,
              mepc := 0x200C#64, mcause := CAUSE_ECALL_U, mtval := 0#64,
              aux := { mt0.clint.irq.base.aux with instretOff := mt0.clint.irq.base.aux.instretOff - 1#64 },
              privMode := PRIV_M, mstatus := 0x0000000A00000000#64 } } },
            tlb := [rrEAD, rrEA0], tlbHits := mt0.tlbHits + 3 } := by
    rw [hRun4T, hS3, hmt3, hS2, hmt2, hS1, hmt1, hS0]
    unfold writeReg3
    simp only [show (17#5 == 0#5) = false by decide, show (10#5 == 0#5) = false by decide,
      show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
    congr 1; congr 1; congr 1; congr 1
    <;> first
      | omega
      | (funext r; unfold negSwitchDomARegs
         by_cases h17 : (r == 17#5) = true
         · simp only [h17, ↓reduceIte]
         · by_cases h10 : (r == 10#5) = true
           · simp only [h17, h10, ↓reduceIte]
           · by_cases h5 : (r == 5#5) = true
             · simp only [h17, h10, h5, ↓reduceIte]
             · simp only [h17, h10, h5]; exact hRegs0 r)
  refine ⟨hEq4, by rw [hRun4T, hRun4M]; exact hArch4,
    by change (stepClint (smps 0) m0).irq.base.privMode = PRIV_U; rw [← clintArchEq_priv hArch1]; exact hPriv1,
    by change (stepClint (smps 1) (stepClint (smps 0) m0)).irq.base.privMode = PRIV_U; rw [← clintArchEq_priv hArch2]; exact hPriv2,
    by change (stepClint (smps 2) (stepClint (smps 1) (stepClint (smps 0) m0))).irq.base.privMode = PRIV_U; rw [← clintArchEq_priv hArch3]; exact hPriv3⟩

private def inA0S3DomASlots (a : BitVec 64) : Bool :=
  (0x80001150#64 <= a && a < 0x80001158#64) ||
  (0x80001198#64 <= a && a < 0x800011A0#64) ||
  (0x80001250#64 <= a && a < 0x80001258#64) ||
  (0x80001298#64 <= a && a < 0x800012A0#64) ||
  (0x80003000#64 <= a && a < 0x80003008#64)

private def SameExceptA0S3DomA (m1 m2 : ClintState) : Prop :=
  (∀ r, r ≠ 10#5 → r ≠ 19#5 → m1.irq.base.regs r = m2.irq.base.regs r) ∧
  (∀ a, inA0S3DomASlots a = false → m1.irq.base.mem a = m2.irq.base.mem a) ∧
  m1.irq.base.aux.mscratch = m2.irq.base.aux.mscratch ∧
  m1 = { m2 with irq := { m2.irq with base := { m2.irq.base with
    regs := m1.irq.base.regs, mem := m1.irq.base.mem,
    mcycle := m1.irq.base.mcycle, mmuWalks := m1.irq.base.mmuWalks, aux := m1.irq.base.aux } } }

private def inNoSatpSet (idx : Nat) : Bool :=
  (155 <= idx && idx <= 205) || (261 <= idx && idx <= 294) || (306 <= idx && idx <= 321)

private def rrNextTargetsOk (idx : Nat) : Bool :=
  let noSatp := inNoSatpSet idx
  let inHalt := 295 <= idx && idx <= 305
  let inPost := 252 <= idx && idx <= 293
  let targetOk (j : Nat) : Bool :=
    (!noSatp || inNoSatpSet j) && (!inHalt || (295 <= j && j <= 305)) && (!inPost || j == idx + 1)
  match decodeStage3 (rrRomWord idx) with
  | .base .mret => idx == 294
  | .base .wfi => idx == 304
  | .base (.csrrw _ _ csr) => decide (csr = CSR_SATP → idx = 251) && targetOk (idx + 1)
  | .base (.beq _ _ off) | .base (.bne _ _ off) | .base (.blt _ _ off) | .base (.bltu _ _ off) =>
    match rrTargetIdx idx (BitVec.signExtend 64 off) with
    | some j => targetOk (idx + 1) && targetOk j
    | none => false
  | .base (.jal _ off) =>
    match rrTargetIdx idx (BitVec.signExtend 64 off) with
    | some j => targetOk j
    | none => false
  | .base (.jalr _ _ _) => idx == 321 && targetOk 171 && targetOk 185
  | _ => targetOk (idx + 1)

private theorem rrNextTargets_ok : ∀ k : Fin 220, rrNextTargetsOk (102 + k.val) = true := by
  decide +kernel

private theorem rrHandlerEdgeOk_lt {idx j : Nat} {rd : BitVec 5} (h : rrHandlerEdgeOk idx j rd = true) : j < 322 := by
  unfold rrHandlerEdgeOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

private theorem jumpMisaligned_rrPcOf : ∀ j : Fin 322, jumpMisaligned (rrPcOf j.val) = false := by
  decide +kernel

private theorem rr_handler_step_pc_satp {cfg : TlbConfig} {s0 : BitVec 64} {tlb0 : List HwTlbEntry}
    {idx idx' : Nat} {m : ClintState} {mt : ClintTlbState} (i : Sample)
    (h : RRHandlerInv cfg s0 tlb0 idx m mt) (hNe294 : idx ≠ 294) (hNe304 : idx ≠ 304)
    (h' : RRHandlerInv cfg s0 tlb0 idx' (stepClint i m) (stepClintTlb cfg i mt)) :
    (idx ≠ 251 → (stepClint i m).irq.base.satp = m.irq.base.satp) ∧
    (inNoSatpSet idx = true → inNoSatpSet idx' = true) ∧
    ((295 ≤ idx ∧ idx ≤ 305) → 295 ≤ idx' ∧ idx' ≤ 305) ∧
    ((252 ≤ idx ∧ idx ≤ 293) → idx' = idx + 1) := by
  have hT := rrNextTargets_ok ⟨idx - 102, by have := h.idxLo; have := h.idxHi; omega⟩
  rw [show 102 + (idx - 102) = idx by have := h.idxLo; omega] at hT
  have hMprv : m.irq.base.mstatus.getLsbD 17 = false := by rw [h.mstatus]; decide
  have hMie : m.irq.base.mstatus.getLsbD 3 = false := by rw [h.mstatus]; decide
  have hTaken := rr_taken_none_of_mie0 m h.priv hMie (m.lines i)
  have hStarts : m.starts i = true := by unfold ClintState.starts; rw [h.halted, hTaken]; rfl
  have hBw : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
    unfold bumpWalk; rw [h.priv]; rfl
  have hBd : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
    unfold bumpDataWalk effectivePriv; rw [h.priv, hMprv]; rfl
  have hGate := pmpGate_rrPcOf_of_active { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv h.pmp idx h.idxHi
  have hTrM : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } m.irq.base.pc 4 .exec = .ok (rrPcOf idx) := by
    rw [h.pc]; unfold translateStage3
    have hC : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 }.privMode == PRIV_M ||
        satpMode { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.satp == SATP_MODE_BARE) = true := by
      change (m.irq.base.privMode == PRIV_M || _) = true; rw [h.priv]; rfl
    rw [hC]; exact hGate
  have hDram := inDramRange_rrPcOf idx h.idxHi
  have hWord := h.rom idx h.idxHi
  have hSucc := rrPcOf_succ idx
  have hFw : PhysProofISA.Stage3Irq.fetchWord m.irq.base = some (rrRomWord idx) := by
    unfold PhysProofISA.Stage3Irq.fetchWord; rw [hBw, hTrM]; dsimp only; rw [hDram]; simp [hWord]
  have hInst := rrHandlerInstr_ok ⟨idx - 102, by have := h.idxLo; have := h.idxHi; omega⟩
  rw [show 102 + (idx - 102) = idx by have := h.idxLo; omega] at hInst
  unfold rrHandlerInstrOk at hInst; unfold rrNextTargetsOk at hT
  have hPcInj : ∀ j, j < 322 → (stepClint i m).irq.base.pc = rrPcOf j → idx' = j := fun j hj hEq => by
    have hN := congrArg BitVec.toNat (h'.pc.symm.trans hEq)
    unfold rrPcOf at hN; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hN; have := h'.idxHi; omega
  have hTargetOf : ∀ j,
      ((!inNoSatpSet idx || inNoSatpSet j) && (!(295 <= idx && idx <= 305) || (295 <= j && j <= 305)) &&
       (!(252 <= idx && idx <= 293) || j == idx + 1)) = true → idx' = j →
      (inNoSatpSet idx = true → inNoSatpSet idx' = true) ∧
      ((295 ≤ idx ∧ idx ≤ 305) → 295 ≤ idx' ∧ idx' ≤ 305) ∧
      ((252 ≤ idx ∧ idx ≤ 293) → idx' = idx + 1) := by
    intro j hj hEq; subst hEq
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq] at hj
    refine ⟨fun h1 => hj.1.1.elim (fun hF => absurd h1 (by rw [hF]; decide)) id,
      fun h1 => hj.1.2.elim (fun hF => by omega) id,
      fun h1 => hj.2.elim (fun hF => by omega) id⟩
  have hNotSatpCsr : ∀ st c v, c ≠ CSR_SATP → (writeCsr3 st c v).satp = st.satp := by
    intro st c v hc; unfold writeCsr3; dsimp only
    cases (c == CSR_MSTATUS) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_MTVEC) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_MEPC) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_MCAUSE) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_MTVAL) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPCFG0) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR0) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 st.pmpcfg0 ⟨0, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR1) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 st.pmpcfg0 ⟨1, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR2) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 st.pmpcfg0 ⟨2, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR3) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 st.pmpcfg0 ⟨3, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR4) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 st.pmpcfg0 ⟨4, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR5) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 st.pmpcfg0 ⟨5, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR6) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 st.pmpcfg0 ⟨6, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_PMPADDR7) with | true => simp only [↓reduceIte]; (cases pmpAddrLocked8 st.pmpcfg0 ⟨7, by decide⟩ with | true => simp only [↓reduceIte] | false => simp only [Bool.false_eq_true, ↓reduceIte]) | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (c == CSR_SATP) = false from beq_false_of_ne hc]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases (c == CSR_SSTATUS) with | true => simp only [↓reduceIte] | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
  have hStepUnfold : ∀ (hCa : clintAccess m.irq.base = none) (hIa : irqAccess m.irq.base = none),
      stepClint i m = { m with irq := { m.irq with base :=
        (s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord idx) (decodeStage3 (rrRomWord idx))) } } := by
    intro hCa hIa; unfold stepClint; rw [hStarts, hCa]; simp only [↓reduceIte]
    have hIrq : stepIrq (m.lines i) m.irq = { m.irq with base := stepStage3 m.irq.base } := by
      unfold stepIrq; rw [h.halted, hTaken, hIa]; rfl
    rw [hIrq, stepStage3_eq_execBody m.irq.base _ (rrPcOf idx) (rrRomWord idx) h.halted hBw hTrM hDram hWord]
  cases hCa : clintAccess m.irq.base with
  | some x =>
    rcases x with ⟨a, r, p⟩
    have hStep : stepClint i m = m.access i a r p := by unfold stepClint; rw [hStarts, hCa]; rfl
    have hSatpEq : (stepClint i m).irq.base.satp = m.irq.base.satp := by
      rw [hStep]; unfold ClintState.access; dsimp only
      split
      · cases r <;> (dsimp only [PhysProofISA.Stage3Clint.running]; rw [hBw, hBd])
      · dsimp only [PhysProofISA.Stage3Clint.running]; rw [hBw, hBd]; unfold writeReg3; split <;> rfl
    have hPcEq : (stepClint i m).irq.base.pc = rrPcOf (idx + 1) := by
      rw [hStep]; unfold ClintState.access; dsimp only
      split
      · cases r <;> (dsimp only [PhysProofISA.Stage3Clint.running]; rw [hBw, hBd, h.pc, hSucc])
      · dsimp only [PhysProofISA.Stage3Clint.running]; rw [hBw, hBd, h.pc, hSucc]
    have hBoth : idx + 1 < 322 ∧
        ((!inNoSatpSet idx || inNoSatpSet (idx + 1)) && (!(295 <= idx && idx <= 305) || (295 <= idx + 1 && idx + 1 <= 305)) &&
         (!(252 <= idx && idx <= 293) || (idx + 1) == idx + 1)) = true := by
      unfold clintAccess at hCa; rw [hFw] at hCa; dsimp only at hCa
      cases hD : decodeStage3 (rrRomWord idx) with
      | base b =>
        rw [hD] at hInst hCa hT
        cases b with
        | ld _ _ _ | sd _ _ _ =>
          simp only [Bool.and_eq_true] at hInst
          exact ⟨rrHandlerEdgeOk_lt hInst.1, hT⟩
        | sb _ _ _ => cases hCa
        | _ => first | cases hCa | cases hInst
      | _ => rw [hD] at hCa; cases hCa
    exact ⟨fun _ => hSatpEq, hTargetOf (idx + 1) hBoth.2 (hPcInj (idx + 1) hBoth.1 hPcEq)⟩
  | none =>
    cases hIa : irqAccess m.irq.base with
    | some a =>
      have hStep : stepClint i m = { m with irq := m.irq.access (m.lines i) a } := by
        unfold stepClint; rw [hStarts, hCa]; simp only [↓reduceIte]
        unfold stepIrq; rw [h.halted, hTaken, hIa]; rfl
      have hSatpEq : (stepClint i m).irq.base.satp = m.irq.base.satp := by
        rw [hStep]; unfold IrqState.access; dsimp only; unfold writeReg3; split <;> rfl
      have hPcEq : (stepClint i m).irq.base.pc = rrPcOf (idx + 1) := by
        rw [hStep]; unfold IrqState.access; dsimp only; rw [h.pc, hSucc]
      have hD2 : ∃ rd rs1, decodeStage3 (rrRomWord idx) = .base (.csrrw rd rs1 CSR_MIE) ∧ idx + 1 < 322 := by
        unfold irqAccess at hIa; rw [hFw] at hIa; dsimp only at hIa
        cases hD : decodeStage3 (rrRomWord idx) with
        | base b =>
          rw [hD] at hIa hInst
          cases b with
          | csrrw rd rs1 csr =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hInst
            have hLt : idx + 1 < 322 := rrHandlerEdgeOk_lt hInst.1
            rcases hInst.2 with (((((rfl | rfl) | rfl) | rfl) | ⟨⟨rfl, _⟩, _⟩) | ⟨⟨rfl, _⟩, _⟩)
            · dsimp only [csrAccessOf] at hIa; rw [show (CSR_MSCRATCH == CSR_MIE) = false by decide, show (CSR_MSCRATCH == CSR_MIP) = false by decide] at hIa; simp at hIa
            · dsimp only [csrAccessOf] at hIa; rw [show (CSR_MCAUSE == CSR_MIE) = false by decide, show (CSR_MCAUSE == CSR_MIP) = false by decide] at hIa; simp at hIa
            · dsimp only [csrAccessOf] at hIa; rw [show (CSR_MTVAL == CSR_MIE) = false by decide, show (CSR_MTVAL == CSR_MIP) = false by decide] at hIa; simp at hIa
            · dsimp only [csrAccessOf] at hIa; rw [show (CSR_MEPC == CSR_MIE) = false by decide, show (CSR_MEPC == CSR_MIP) = false by decide] at hIa; simp at hIa
            · dsimp only [csrAccessOf] at hIa; rw [show (CSR_SATP == CSR_MIE) = false by decide, show (CSR_SATP == CSR_MIP) = false by decide] at hIa; simp at hIa
            · exact ⟨rd, rs1, rfl, hLt⟩
          | csrrs _ _ csr =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hInst
            rcases hInst.2 with (rfl | rfl) | rfl
            · dsimp only [csrAccessOf] at hIa; rw [show (CSR_SATP == CSR_MIE) = false by decide, show (CSR_SATP == CSR_MIP) = false by decide] at hIa; simp at hIa
            · dsimp only [csrAccessOf] at hIa; rw [show (CSR_MEPC == CSR_MIE) = false by decide, show (CSR_MEPC == CSR_MIP) = false by decide] at hIa; simp at hIa
            · dsimp only [csrAccessOf] at hIa; rw [show (CSR_MCAUSE == CSR_MIE) = false by decide, show (CSR_MCAUSE == CSR_MIP) = false by decide] at hIa; simp at hIa
          | _ => first | cases hIa | cases hInst
        | _ => rw [hD] at hIa; cases hIa
      rcases hD2 with ⟨rd, rs1, hD, hLt⟩
      rw [hD] at hT; dsimp only at hT
      have hT2 := (Bool.and_eq_true _ _).mp hT |>.2
      exact ⟨fun _ => hSatpEq, hTargetOf (idx + 1) hT2 (hPcInj (idx + 1) hLt hPcEq)⟩
    | none =>
      have hStep := hStepUnfold hCa hIa
      cases hD : decodeStage3 (rrRomWord idx) with
      | sfenceVma rs1 rs2 =>
        rw [hD] at hStep hInst hT; dsimp only at hT; simp only [Bool.and_eq_true, beq_iff_eq] at hInst
        unfold s3ExecBody sfenceIllegal at hStep; dsimp only at hStep
        rw [h.priv, show (PRIV_M == PRIV_U) = false by decide, show (PRIV_M == PRIV_S) = false by decide] at hStep
        simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, h.pc, hSucc] at hStep
        exact ⟨fun _ => by rw [hStep], hTargetOf (idx + 1) hT (hPcInj (idx + 1) (rrHandlerEdgeOk_lt hInst.2) (by rw [hStep]))⟩
      | mul rd _ _ | mulhu rd _ _ =>
        rw [hD] at hStep hInst hT; dsimp only at hT; simp only [Bool.and_eq_true] at hInst
        unfold s3ExecBody at hStep; rw [h.pc, hSucc] at hStep
        exact ⟨fun _ => by rw [hStep]; dsimp only; unfold writeReg3; split <;> rfl,
          hTargetOf (idx + 1) hT (hPcInj (idx + 1) (rrHandlerEdgeOk_lt hInst.1) (by rw [hStep]))⟩
      | base b =>
        rw [hD] at hStep hInst hT; dsimp only at hT
        cases b with
        | lui rd _ | auipc rd _ | addi rd _ _ | ori rd _ _ | andi rd _ _ | slli rd _ _ | srli rd _ _
        | add rd _ _ | sub rd _ _ | xor rd _ _ | or rd _ _ | and rd _ _ =>
          unfold s3ExecBody at hStep; rw [h.pc, hSucc] at hStep
          exact ⟨fun _ => by rw [hStep]; dsimp only; unfold writeReg3; split <;> rfl,
            hTargetOf (idx + 1) hT (hPcInj (idx + 1) (rrHandlerEdgeOk_lt hInst) (by rw [hStep]))⟩
        | beq rs1 rs2 off | bne rs1 rs2 off | blt rs1 rs2 off | bltu rs1 rs2 off =>
          dsimp only at hT hInst
          cases hTg : rrTargetIdx idx (BitVec.signExtend 64 off) with
          | none => rw [hTg] at hT; cases hT
          | some j =>
            rw [hTg] at hT hInst; simp only [Bool.and_eq_true] at hInst
            have hTp := (Bool.and_eq_true _ _).mp hT
            have hTgtPc := rrTargetIdx_eq hTg
            have hJm := jumpMisaligned_rrPcOf ⟨j, hTgtPc.1⟩
            unfold s3ExecBody at hStep; dsimp only at hStep
            rw [h.pc, hSucc, hTgtPc.2.1, hJm, Bool.and_false] at hStep
            simp only [Bool.false_eq_true, ↓reduceIte] at hStep
            refine ⟨fun _ => by rw [hStep], ?_⟩
            by_cases hBr : (stepClint i m).irq.base.pc = rrPcOf j
            · exact hTargetOf j hTp.2 (hPcInj j hTgtPc.1 hBr)
            · have hFt : (stepClint i m).irq.base.pc = rrPcOf (idx + 1) := by
                rw [hStep] at hBr ⊢; dsimp only at hBr ⊢
                split
                · rename_i hc; rw [hc] at hBr; simp only [↓reduceIte] at hBr; exact absurd trivial hBr
                · rfl
              exact hTargetOf (idx + 1) hTp.1 (hPcInj (idx + 1) (rrHandlerEdgeOk_lt hInst.1) hFt)
        | jal rd off =>
          dsimp only at hT
          cases hTg : rrTargetIdx idx (BitVec.signExtend 64 off) with
          | none => rw [hTg] at hT; cases hT
          | some j =>
            rw [hTg] at hT
            have hTgtPc := rrTargetIdx_eq hTg
            have hJm := jumpMisaligned_rrPcOf ⟨j, hTgtPc.1⟩
            unfold s3ExecBody at hStep; dsimp only at hStep
            rw [h.pc, hTgtPc.2.1, hJm] at hStep
            simp only [Bool.false_eq_true, ↓reduceIte] at hStep
            exact ⟨fun _ => by rw [hStep]; dsimp only; unfold writeReg3; split <;> rfl,
              hTargetOf j hT (hPcInj j hTgtPc.1 (by rw [hStep]))⟩
        | jalr rd rs1 imm =>
          dsimp only at hT
          simp only [Bool.and_eq_true, beq_iff_eq] at hInst
          rcases hInst with ⟨⟨⟨⟨⟨h321, rfl⟩, rfl⟩, rfl⟩, _⟩, _⟩; subst h321
          have hT1 := (Bool.and_eq_true _ _).mp hT
          have hT0 := (Bool.and_eq_true _ _).mp hT1.1
          have hRa : m.irq.base.regs 1#5 = rrPcOf 171 ∨ m.irq.base.regs 1#5 = rrPcOf 185 := h.regs.2.2.2.2.2.2.2.1 ⟨by omega, by omega⟩
          unfold s3ExecBody at hStep; dsimp only at hStep
          rcases hRa with hRa | hRa
          · have hTgt : (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 1#5 + BitVec.signExtend 64 0#12) &&& ~~~1#64 = rrPcOf 171 := by
              unfold readReg3; simp only [show (1#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hRa]; decide
            rw [hTgt, show jumpMisaligned (rrPcOf 171) = false by decide] at hStep
            simp only [Bool.false_eq_true, ↓reduceIte] at hStep
            exact ⟨fun _ => by rw [hStep]; dsimp only; unfold writeReg3; split <;> rfl,
              hTargetOf 171 hT0.2 (hPcInj 171 (by decide) (by rw [hStep]))⟩
          · have hTgt : (readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 1#5 + BitVec.signExtend 64 0#12) &&& ~~~1#64 = rrPcOf 185 := by
              unfold readReg3; simp only [show (1#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hRa]; decide
            rw [hTgt, show jumpMisaligned (rrPcOf 185) = false by decide] at hStep
            simp only [Bool.false_eq_true, ↓reduceIte] at hStep
            exact ⟨fun _ => by rw [hStep]; dsimp only; unfold writeReg3; split <;> rfl,
              hTargetOf 185 hT1.2 (hPcInj 185 (by decide) (by rw [hStep]))⟩
        | ld rd rs1 imm =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hInst
          have hLt : idx + 1 < 322 := rrHandlerEdgeOk_lt hInst.1
          unfold s3ExecBody doLoad3 at hStep; dsimp only at hStep; rw [hBd] at hStep
          rcases hInst.2 with (((⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, hLo⟩, hHi⟩, hOff⟩) | ⟨⟨⟨rfl, hLo⟩, hHi⟩, hOff⟩) | ⟨⟨rfl, h1⟩, rfl⟩)
          · exfalso
            have hT1 : m.irq.base.regs 6#5 = 0x0200C000#64 := h.regs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.inr rfl)
            have hPg := pmpGate_mmode_clint_ok { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
              (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp
            have hVa : readReg3 m.irq.base 6#5 + BitVec.signExtend 64 (-8#12) = MTIME_ADDR := by
              change m.irq.base.regs 6#5 + _ = _; rw [hT1]; decide
            unfold clintAccess at hCa; rw [hFw] at hCa; dsimp only at hCa; rw [hD] at hCa
            dsimp only [dataAccessOf] at hCa; unfold PhysProofISA.Stage3Clint.running at hCa
            rw [hBw, hBd, hVa, translateStage3_mmode_dataView { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv hMprv, hPg.1] at hCa
            dsimp only at hCa; rw [hPg.2.2.1] at hCa; cases hCa
          · obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs (.inl ⟨rfl, hLo, hHi, hOff⟩)
            have hPg := pmpGate_mmode_dram8_ok { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
              (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp k .read
            rw [hk, translateStage3_mmode_dataView { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv hMprv, hPg.1] at hStep
            dsimp only at hStep; rw [hPg.2.1] at hStep; simp only [↓reduceIte, h.pc, hSucc] at hStep
            exact ⟨fun _ => by rw [hStep]; dsimp only; unfold writeReg3; split <;> rfl, hTargetOf (idx + 1) hT (hPcInj (idx + 1) hLt (by rw [hStep]))⟩
          · obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs (.inr (.inl ⟨rfl, hLo, hHi, hOff⟩))
            have hPg := pmpGate_mmode_dram8_ok { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
              (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp k .read
            rw [hk, translateStage3_mmode_dataView { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv hMprv, hPg.1] at hStep
            dsimp only at hStep; rw [hPg.2.1] at hStep; simp only [↓reduceIte, h.pc, hSucc] at hStep
            exact ⟨fun _ => by rw [hStep]; dsimp only; unfold writeReg3; split <;> rfl, hTargetOf (idx + 1) hT (hPcInj (idx + 1) hLt (by rw [hStep]))⟩
          · obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs (.inr (.inr ⟨rfl, h1.elim Or.inl (Or.inr ∘ Or.inr), rfl⟩))
            have hPg := pmpGate_mmode_dram8_ok { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
              (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp k .read
            rw [hk, translateStage3_mmode_dataView { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv hMprv, hPg.1] at hStep
            dsimp only at hStep; rw [hPg.2.1] at hStep; simp only [↓reduceIte, h.pc, hSucc] at hStep
            exact ⟨fun _ => by rw [hStep]; dsimp only; unfold writeReg3; split <;> rfl, hTargetOf (idx + 1) hT (hPcInj (idx + 1) hLt (by rw [hStep]))⟩
        | sd rs1 rs2 imm =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hInst
          have hLt : idx + 1 < 322 := rrHandlerEdgeOk_lt hInst.1
          unfold s3ExecBody doStore3 at hStep; dsimp only at hStep; rw [hBd] at hStep
          rcases hInst.2 with (((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, hLo⟩, hHi⟩, hOff⟩) | ⟨⟨⟨rfl, hLo⟩, hHi⟩, hOff⟩) | ⟨⟨rfl, hIdx225⟩, rfl⟩)
          · exfalso
            have hT0 : m.irq.base.regs 5#5 = 0x02004000#64 := h.regs.2.2.2.2.2.2.2.2.2.1 ⟨by omega, by omega⟩
            have hPg := pmpGate_mmode_clint_ok { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
              (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp
            have hVa : readReg3 m.irq.base 5#5 + BitVec.signExtend 64 0#12 = MTIMECMP_ADDR := by
              change m.irq.base.regs 5#5 + _ = _; rw [hT0]; decide
            unfold clintAccess at hCa; rw [hFw] at hCa; dsimp only at hCa; rw [hD] at hCa
            dsimp only [dataAccessOf] at hCa; unfold PhysProofISA.Stage3Clint.running at hCa
            rw [hBw, hBd, hVa, translateStage3_mmode_dataView { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv hMprv, hPg.2.1] at hCa
            dsimp only at hCa; rw [hPg.2.2.2] at hCa; cases hCa
          · obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs (.inl ⟨rfl, hLo, hHi, hOff⟩)
            have hPg := pmpGate_mmode_dram8_ok { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
              (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp k .write
            rw [hk, translateStage3_mmode_dataView { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv hMprv, hPg.1] at hStep
            dsimp only at hStep; rw [hPg.2.1] at hStep; simp only [↓reduceIte, h.pc, hSucc] at hStep
            exact ⟨fun _ => by rw [hStep], hTargetOf (idx + 1) hT (hPcInj (idx + 1) hLt (by rw [hStep]))⟩
          · obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs (.inr (.inl ⟨rfl, by omega, hHi, hOff⟩))
            have hPg := pmpGate_mmode_dram8_ok { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
              (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp k .write
            rw [hk, translateStage3_mmode_dataView { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv hMprv, hPg.1] at hStep
            dsimp only at hStep; rw [hPg.2.1] at hStep; simp only [↓reduceIte, h.pc, hSucc] at hStep
            exact ⟨fun _ => by rw [hStep], hTargetOf (idx + 1) hT (hPcInj (idx + 1) hLt (by rw [hStep]))⟩
          · obtain ⟨k, hk⟩ := rr_dram8_of_addr h.regs (.inr (.inr ⟨rfl, .inr (.inl hIdx225), rfl⟩))
            have hPg := pmpGate_mmode_dram8_ok { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
              (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp k .write
            rw [hk, translateStage3_mmode_dataView { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv hMprv, hPg.1] at hStep
            dsimp only at hStep; rw [hPg.2.1] at hStep; simp only [↓reduceIte, h.pc, hSucc] at hStep
            exact ⟨fun _ => by rw [hStep], hTargetOf (idx + 1) hT (hPcInj (idx + 1) hLt (by rw [hStep]))⟩
        | sb rs1 rs2 imm =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hInst
          have hLt : idx + 1 < 322 := rrHandlerEdgeOk_lt hInst.1.1.1
          rcases hInst with ⟨⟨⟨_, rfl⟩, hRng⟩, rfl⟩
          have hT1 : m.irq.base.regs 6#5 = UART0_BASE := h.regs.2.2.2.2.2.2.2.2.2.2.1 hRng
          have hVa : readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 6#5 + BitVec.signExtend 64 0#12 = UART0_BASE := by
            change m.irq.base.regs 6#5 + _ = _; rw [hT1]; decide
          have hPg := pmpGate_mmode_uart_ok { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.dataView
            (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv]; rfl) h.pmp
          unfold s3ExecBody doStore3 at hStep; dsimp only at hStep; rw [hBd, hVa,
            translateStage3_mmode_dataView { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv hMprv, hPg.1] at hStep
          dsimp only at hStep; unfold storeBytePhys3 at hStep
          simp only [show (UART0_BASE == UART0_BASE) = true by decide, ↓reduceIte, h.pc, hSucc] at hStep
          exact ⟨fun _ => by rw [hStep], hTargetOf (idx + 1) hT (hPcInj (idx + 1) hLt (by rw [hStep]))⟩
        | csrrw rd rs1 csr =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hInst
          have hTcs := (Bool.and_eq_true _ _).mp hT
          have hTcs1 : csr = CSR_SATP → idx = 251 := of_decide_eq_true hTcs.1
          have hLt : idx + 1 < 322 := rrHandlerEdgeOk_lt hInst.1
          unfold s3ExecBody at hStep; dsimp only at hStep
          have hLeg : ∀ c, csrReadOnly c = false → csrExists c = true →
              (m.irq.base.privMode < csrPriv m.irq.base.mstatus c || csrReadOnly c || !csrExists c) = false := fun c hro hex => by
            rw [h.priv, privM_lt_false, hro, hex]; decide
          have hC : csrReadOnly csr = false ∧ csrExists csr = true := by
            rcases hInst.2 with (((((rfl | rfl) | rfl) | rfl) | ⟨⟨rfl, _⟩, _⟩) | ⟨⟨rfl, _⟩, _⟩) <;> decide
          rw [hLeg csr hC.1 hC.2] at hStep; simp only [Bool.false_eq_true, ↓reduceIte, h.pc, hSucc] at hStep
          exact ⟨fun hNe251 => by
            have hCsrNe : csr ≠ CSR_SATP := fun e => hNe251 (hTcs1 e)
            rw [hStep]; dsimp only; rw [hNotSatpCsr _ csr _ hCsrNe]; unfold writeReg3; split <;> rfl,
            hTargetOf (idx + 1) hTcs.2 (hPcInj (idx + 1) hLt (by rw [hStep]))⟩
        | csrrs rd rs1 csr =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hInst
          have hLt : idx + 1 < 322 := rrHandlerEdgeOk_lt hInst.1.1
          have hRs1 : rs1 = 0#5 := hInst.1.2; subst hRs1
          unfold s3ExecBody at hStep; dsimp only at hStep
          rcases hInst.2 with (rfl | rfl) | rfl <;>
            (rw [show (m.irq.base.privMode < csrPriv m.irq.base.mstatus _ || (0#5 != 0#5 && csrReadOnly _) || !csrExists _) = false by
              rw [h.priv, privM_lt_false]; decide] at hStep;
             simp only [Bool.false_eq_true, ↓reduceIte, show (0#5 != 0#5) = false by decide, h.pc, hSucc] at hStep;
             exact ⟨fun _ => by rw [hStep]; dsimp only; unfold writeReg3; split <;> rfl,
               hTargetOf (idx + 1) hT (hPcInj (idx + 1) hLt (by rw [hStep]))⟩)
        | mret => simp only [beq_iff_eq] at hT; exact absurd hT hNe294
        | wfi => simp only [beq_iff_eq] at hT; exact absurd hT hNe304
        | _ => cases hInst
      | _ => rw [hD] at hInst; cases hInst

private theorem rr_noSatpSet_stays {cfg : TlbConfig} {s0 : BitVec 64} {tlb0 : List HwTlbEntry}
    (n : Nat) (smps : Nat → Sample) {idx : Nat} {m : ClintState} {mt : ClintTlbState}
    (h : RRHandlerInv cfg s0 tlb0 idx m mt) (hIn : inNoSatpSet idx = true)
    (hSatp : m.irq.base.satp = SATP_DOMA)
    (hMode : ∀ k, k < n → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) :
    (runClint n smps m).irq.base.satp = SATP_DOMA := by
  induction n generalizing smps idx m mt with
  | zero => exact hSatp
  | succ n ih =>
    obtain ⟨_, hMret, _, hStay⟩ := rr_handler_step cfg (smps 0) h
    have hNe304 : idx ≠ 304 := fun e => by subst e; cases hIn
    have hNe251 : idx ≠ 251 := fun e => by subst e; cases hIn
    by_cases h294 : idx = 294
    · obtain ⟨hU, _, _⟩ := hMret h294
      cases n with
      | zero =>
        have hSatp1 : (stepClint (smps 0) m).irq.base.satp = m.irq.base.satp := by
          have hMprv : m.irq.base.mstatus.getLsbD 17 = false := by rw [h.mstatus]; decide
          have hMie : m.irq.base.mstatus.getLsbD 3 = false := by rw [h.mstatus]; decide
          have hTaken := rr_taken_none_of_mie0 m h.priv hMie (m.lines (smps 0))
          have hStarts : m.starts (smps 0) = true := by unfold ClintState.starts; rw [h.halted, hTaken]; rfl
          have hBw : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
            unfold bumpWalk; rw [h.priv]; rfl
          have hGate := pmpGate_rrPcOf_of_active { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv h.pmp 294 (by decide)
          have hTrM : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } m.irq.base.pc 4 .exec = .ok (rrPcOf 294) := by
            rw [h.pc, h294]; unfold translateStage3
            have hC : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 }.privMode == PRIV_M ||
                satpMode { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.satp == SATP_MODE_BARE) = true := by
              change (m.irq.base.privMode == PRIV_M || _) = true; rw [h.priv]; rfl
            rw [hC]; exact hGate
          have hFw : PhysProofISA.Stage3Irq.fetchWord m.irq.base = some (rrRomWord 294) := by
            unfold PhysProofISA.Stage3Irq.fetchWord; rw [hBw, hTrM]; dsimp only
            rw [inDramRange_rrPcOf 294 (by decide)]; simp [h.rom 294 (by decide)]
          have hD294 : decodeStage3 (rrRomWord 294) = .base .mret := by decide +kernel
          have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD294]; rfl
          have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD294]; rfl
          unfold stepClint; rw [hStarts, hCa]; simp only [↓reduceIte]
          have hIrq : stepIrq (m.lines (smps 0)) m.irq = { m.irq with base := stepStage3 m.irq.base } := by
            unfold stepIrq; rw [h.halted, hTaken, hIa]; rfl
          rw [hIrq, stepStage3_eq_execBody m.irq.base _ (rrPcOf 294) (rrRomWord 294) h.halted hBw hTrM
            (inDramRange_rrPcOf 294 (by decide)) (h.rom 294 (by decide)), hD294]
          unfold s3ExecBody; rw [h.priv]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact hSatp1.trans hSatp
      | succ n =>
        have hM := (hMode 1 (by omega)).1; change (stepClint (smps 0) m).irq.base.privMode = PRIV_M at hM
        rw [hU] at hM; cases hM
    · obtain ⟨idx', hInv'⟩ := hStay h294 hNe304
      obtain ⟨hSatp1, hIn', _, _⟩ := rr_handler_step_pc_satp (smps 0) h h294 hNe304 hInv'
      exact ih (fun k => smps (k + 1)) hInv' (hIn' hIn) ((hSatp1 hNe251).trans hSatp)
        (fun k hk => hMode (k + 1) (Nat.succ_lt_succ hk))

private theorem rr_haltSet_stays {cfg : TlbConfig} {s0 : BitVec 64} {tlb0 : List HwTlbEntry}
    (n : Nat) (smps : Nat → Sample) {idx : Nat} {m : ClintState} {mt : ClintTlbState}
    (h : RRHandlerInv cfg s0 tlb0 idx m mt) (hIn : 295 ≤ idx ∧ idx ≤ 305)
    (hMode : ∀ k, k < n → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) :
    (runClint n smps m).irq.base.privMode = PRIV_M := by
  induction n generalizing smps idx m mt with
  | zero => exact h.priv
  | succ n ih =>
    obtain ⟨_, _, hWfi, hStay⟩ := rr_handler_step cfg (smps 0) h
    have hNe294 : idx ≠ 294 := by omega
    by_cases h304 : idx = 304
    · have hH := hWfi h304
      cases n with
      | zero =>
        have hMie : m.irq.base.mstatus.getLsbD 3 = false := by rw [h.mstatus]; decide
        have hTaken := rr_taken_none_of_mie0 m h.priv hMie (m.lines (smps 0))
        have hStarts : m.starts (smps 0) = true := by unfold ClintState.starts; rw [h.halted, hTaken]; rfl
        have hBw : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
          unfold bumpWalk; rw [h.priv]; rfl
        have hGate := pmpGate_rrPcOf_of_active { m.irq.base with mcycle := m.irq.base.mcycle + 1 } h.priv h.pmp 304 (by decide)
        have hTrM : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } m.irq.base.pc 4 .exec = .ok (rrPcOf 304) := by
          rw [h.pc, h304]; unfold translateStage3
          have hC : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 }.privMode == PRIV_M ||
              satpMode { m.irq.base with mcycle := m.irq.base.mcycle + 1 }.satp == SATP_MODE_BARE) = true := by
            change (m.irq.base.privMode == PRIV_M || _) = true; rw [h.priv]; rfl
          rw [hC]; exact hGate
        have hFw : PhysProofISA.Stage3Irq.fetchWord m.irq.base = some (rrRomWord 304) := by
          unfold PhysProofISA.Stage3Irq.fetchWord; rw [hBw, hTrM]; dsimp only
          rw [inDramRange_rrPcOf 304 (by decide)]; simp [h.rom 304 (by decide)]
        have hD304 : decodeStage3 (rrRomWord 304) = .base .wfi := by decide +kernel
        have hCa : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD304]; rfl
        have hIa : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hD304]; rfl
        change (stepClint (smps 0) m).irq.base.privMode = PRIV_M
        unfold stepClint; rw [hStarts, hCa]; simp only [↓reduceIte]
        have hIrq : stepIrq (m.lines (smps 0)) m.irq = { m.irq with base := stepStage3 m.irq.base } := by
          unfold stepIrq; rw [h.halted, hTaken, hIa]; rfl
        rw [hIrq, stepStage3_eq_execBody m.irq.base _ (rrPcOf 304) (rrRomWord 304) h.halted hBw hTrM
          (inDramRange_rrPcOf 304 (by decide)) (h.rom 304 (by decide)), hD304]
        unfold s3ExecBody
        have hWfiOk : wfiIllegal m.irq.base.privMode m.irq.base.mstatus = false := by
          unfold wfiIllegal; rw [h.priv, show (PRIV_M == PRIV_U) = false by decide, show (PRIV_M == PRIV_S) = false by decide]; rfl
        rw [hWfiOk]; simp only [Bool.false_eq_true, ↓reduceIte]; exact h.priv
      | succ n =>
        have hM := (hMode 1 (by omega)).2; change (stepClint (smps 0) m).irq.base.halted = false at hM
        rw [hH] at hM; cases hM
    · obtain ⟨idx', hInv'⟩ := hStay hNe294 h304
      obtain ⟨_, _, hH', _⟩ := rr_handler_step_pc_satp (smps 0) h hNe294 h304 hInv'
      exact ih (fun k => smps (k + 1)) hInv' (hH' hIn) (fun k hk => hMode (k + 1) (Nat.succ_lt_succ hk))

private def rrCleanHandlerWordOk (idx : Nat) : Bool :=
  if !((102 <= idx && idx <= 154) || (206 <= idx && idx <= 294)) then true
  else
    let noAS (r : BitVec 5) : Bool := r != 10#5 && r != 19#5
    match decodeStage3 (rrRomWord idx) with
    | .sfenceVma _ _ => true
    | .base (.lui _ _) | .base (.auipc _ _) | .base (.jal _ _) | .base .mret => true
    | .base (.addi _ rs1 _) | .base (.ori _ rs1 _) | .base (.andi _ rs1 _) | .base (.slli _ rs1 _)
    | .base (.csrrw _ rs1 _) | .base (.csrrs _ rs1 _) => noAS rs1
    | .base (.add _ rs1 rs2) | .base (.sub _ rs1 rs2) | .base (.or _ rs1 rs2)
    | .base (.beq rs1 rs2 _) | .base (.bne rs1 rs2 _) | .base (.blt rs1 rs2 _) => noAS rs1 && noAS rs2
    | .base (.ld rd rs1 imm) =>
      noAS rs1 &&
      (rd == 10#5 || rd == 19#5 ||
       (idx == 256 && rs1 == 6#5 && imm == (-8#12)) ||
       (rs1 == 31#5 && 111 <= idx && idx <= 293 && rrDram8OffOk imm && imm != 0x050#12 && imm != 0x098#12) ||
       (rs1 == 8#5 && 146 <= idx && idx <= 252 && rrS0OffOk imm) ||
       (rs1 == 6#5 && (idx == 212 || idx == 231) && imm == 0x088#12))
    | .base (.sd rs1 rs2 imm) =>
      noAS rs1 &&
      ((rs2 == 10#5 && idx == 120 && rs1 == 31#5 && imm == 0x050#12) ||
       (rs2 == 19#5 && idx == 129 && rs1 == 31#5 && imm == 0x098#12) ||
       noAS rs2)
    | _ => false

private theorem rrCleanHandlerWord_ok : ∀ k : Fin 220, rrCleanHandlerWordOk (102 + k.val) = true := by
  decide +kernel

private theorem pmpGate_eq_of_mmode_pmp {st1 st2 : Stage3State}
    (hp1 : st1.privMode = PRIV_M) (hp2 : st2.privMode = PRIV_M)
    (h1 : stage3PmpActive st1) (h2 : stage3PmpActive st2)
    (va pa : BitVec 64) (w : Nat) (acc : MemAccess) :
    pmpGate st1 va pa w acc = pmpGate st2 va pa w acc := by
  have hAllow : ∀ a m, pmpAllow8 st1 PRIV_M a m = pmpAllow8 st2 PRIV_M a m := fun a m => by
    unfold pmpAllow8
    rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2,
        h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2]
  have hSplit : ∀ b, pmpSplitsDword8 st1 b = pmpSplitsDword8 st2 b := fun b => by
    unfold pmpSplitsDword8
    rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2,
        h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2]
  have hRange : pmpAllow8Range st1 PRIV_M pa w (accessToPmpMask acc) =
      pmpAllow8Range st2 PRIV_M pa w (accessToPmpMask acc) := by
    unfold pmpAllow8Range; split <;> simp only [hAllow, hSplit]
  unfold pmpGate crossesPageSv39; rw [hp1, hp2]
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hRange]

private theorem accessFaultAddr3_eq_of_mmode_pmp {st1 st2 : Stage3State}
    (hp1 : st1.privMode = PRIV_M) (hp2 : st2.privMode = PRIV_M)
    (h1 : stage3PmpActive st1) (h2 : stage3PmpActive st2)
    (va : BitVec 64) (w : Nat) (acc : MemAccess) :
    accessFaultAddr3 st1 va w acc = accessFaultAddr3 st2 va w acc := by
  have hTr1 : translateStage3 st1 va 1 acc = translateStage3 st2 va 1 acc := by
    unfold translateStage3; rw [hp1, hp2]; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
    exact pmpGate_eq_of_mmode_pmp hp1 hp2 h1 h2 va va 1 acc
  have hAllow : (fun a => pmpAllow8 st1 st1.privMode a (accessToPmpMask acc)) =
      (fun a => pmpAllow8 st2 st2.privMode a (accessToPmpMask acc)) := by
    funext a; unfold pmpAllow8; rw [hp1, hp2,
      h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2,
      h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2]
  unfold accessFaultAddr3; rw [hTr1, hAllow]

private theorem rr_writeByte_congr_pt {m1 m2 : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : m1 a = m2 a) (base : BitVec 64) (v : BitVec 8) : writeByte m1 base v a = writeByte m2 base v a := by
  unfold writeByte
  split
  · rfl
  · exact h

private theorem rr_writeU64_congr_pt {m1 m2 : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : m1 a = m2 a) (base v : BitVec 64) : writeU64 m1 base v a = writeU64 m2 base v a := by
  unfold writeU64
  exact rr_writeByte_congr_pt (rr_writeByte_congr_pt (rr_writeByte_congr_pt (rr_writeByte_congr_pt
    (rr_writeByte_congr_pt (rr_writeByte_congr_pt (rr_writeByte_congr_pt (rr_writeByte_congr_pt h _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _

private theorem rr_bootInitMem_congr_pt {m1 m2 : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : m1 a = m2 a) : rrBootInitMem m1 a = rrBootInitMem m2 a := by
  unfold rrBootInitMem PhysProofOS.PreemptStrict.bootVaultMem PhysProofOS.PreemptStrict.bootPtBMem
    PhysProofOS.PreemptStrict.bootPtAMem rrZeroPtAndCtx
  apply rr_writeU64_congr_pt; apply rr_writeU64_congr_pt; apply rr_writeU64_congr_pt
  apply rr_writeU64_congr_pt; apply rr_writeU64_congr_pt; apply rr_writeU64_congr_pt
  apply rr_writeU64_congr_pt; apply rr_writeU64_congr_pt; apply rr_writeU64_congr_pt
  apply rr_writeU64_congr_pt; apply rr_writeByte_congr_pt
  apply rr_writeU64_congr_pt; apply rr_writeU64_congr_pt; apply rr_writeU64_congr_pt
  apply rr_writeU64_congr_pt; apply rr_writeU64_congr_pt
  apply rr_writeU64_congr_pt; apply rr_writeU64_congr_pt; apply rr_writeU64_congr_pt
  apply rr_writeU64_congr_pt
  split
  · rfl
  · exact h

private theorem readCsr3_mscratch (st : Stage3State) : readCsr3 st CSR_MSCRATCH = st.aux.mscratch := rfl
private theorem writeCsr3_mscratch (st : Stage3State) (v : BitVec 64) :
    writeCsr3 st CSR_MSCRATCH v = { st with aux := { st.aux with mscratch := v } } := rfl
private theorem writeCsr3_mcause (st : Stage3State) (v : BitVec 64) :
    writeCsr3 st CSR_MCAUSE v = { st with mcause := v } := rfl
private theorem writeCsr3_mtval (st : Stage3State) (v : BitVec 64) :
    writeCsr3 st CSR_MTVAL v = { st with mtval := v } := rfl
private theorem writeCsr3_mepc (st : Stage3State) (v : BitVec 64) :
    writeCsr3 st CSR_MEPC v = { st with mepc := legalEpc v } := rfl
private theorem writeCsr3_satp (st : Stage3State) (v : BitVec 64) :
    writeCsr3 st CSR_SATP v = { st with satp := legalSatp st.satp v } := rfl

private theorem rr_same_trap3 {m1 m2 : ClintState} (hSame : SameExceptA0S3DomA m1 m2)
    (c : BitVec 64) {t1 t2 : BitVec 64} (ht : t1 = t2) :
    SameExceptA0S3DomA
      { m1 with irq := { m1.irq with base := trap3 { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } c t1 } }
      { m2 with irq := { m2.irq with base := trap3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } c t2 } } := by
  subst ht
  obtain ⟨hRegs, hMem, hMsc, hStruct⟩ := hSame
  have hMtvec : m1.irq.base.mtvec = m2.irq.base.mtvec := by rw [hStruct]
  unfold trap3; dsimp only; rw [hMtvec]
  cases (m2.irq.base.mtvec != 0#64) with
  | true =>
    simp only [↓reduceIte]
    exact ⟨hRegs, hMem, hMsc, by rw [hStruct]⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hRegs, hMem, hMsc, by rw [hStruct]⟩

private theorem rr_same_wreg {m1 m2 : ClintState} (hSame : SameExceptA0S3DomA m1 m2)
    (rd : BitVec 5) {v1 v2 pc1 pc2 : BitVec 64} (hv : v1 = v2) (hpc : pc1 = pc2) :
    SameExceptA0S3DomA
      { m1 with irq := { m1.irq with base := { writeReg3 { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } rd v1 with pc := pc1 } } }
      { m2 with irq := { m2.irq with base := { writeReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } rd v2 with pc := pc2 } } } := by
  subst hv; subst hpc
  obtain ⟨hRegs, hMem, hMsc, hStruct⟩ := hSame
  refine ⟨fun r h10 h19 => ?_, by dsimp only; unfold writeReg3; split <;> exact hMem,
    by dsimp only; unfold writeReg3; split <;> exact hMsc, ?_⟩
  · dsimp only; unfold writeReg3; split
    · exact hRegs r h10 h19
    · dsimp only; split
      · rfl
      · exact hRegs r h10 h19
  · rw [hStruct]; unfold writeReg3; split <;> rfl

private theorem rr_sysExit_step_same {cfg : TlbConfig} {s0 : BitVec 64} {tlb0 : List HwTlbEntry}
    {idx : Nat} {m1 m2 : ClintState} {mt1 : ClintTlbState} (i : Sample)
    (h : RRHandlerInv cfg s0 tlb0 idx m1 mt1)
    (hClean : (102 ≤ idx ∧ idx ≤ 154) ∨ (206 ≤ idx ∧ idx ≤ 294))
    (hSame : SameExceptA0S3DomA m1 m2) :
    SameExceptA0S3DomA (stepClint i m1) (stepClint i m2) := by
  have hCw := rrCleanHandlerWord_ok ⟨idx - 102, by have := h.idxLo; have := h.idxHi; omega⟩
  rw [show 102 + (idx - 102) = idx by have := h.idxLo; omega] at hCw
  unfold rrCleanHandlerWordOk at hCw
  have hInC : ((102 <= idx && idx <= 154) || (206 <= idx && idx <= 294)) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact hClean
  rw [hInC] at hCw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCw
  obtain ⟨hRegs, hMem, hMsc, hStruct⟩ := hSame
  have hMprv1 : m1.irq.base.mstatus.getLsbD 17 = false := by rw [h.mstatus]; decide
  have hMie1 : m1.irq.base.mstatus.getLsbD 3 = false := by rw [h.mstatus]; decide
  have hPriv2 : m2.irq.base.privMode = PRIV_M := by have := h.priv; rw [hStruct] at this; exact this
  have hHalt2 : m2.irq.base.halted = false := by have := h.halted; rw [hStruct] at this; exact this
  have hMs2 : m2.irq.base.mstatus = 0x0000000A00000000#64 := by have := h.mstatus; rw [hStruct] at this; exact this
  have hMprv2 : m2.irq.base.mstatus.getLsbD 17 = false := by rw [hMs2]; decide
  have hMie2 : m2.irq.base.mstatus.getLsbD 3 = false := by rw [hMs2]; decide
  have hPc2 : m2.irq.base.pc = rrPcOf idx := by have := h.pc; rw [hStruct] at this; exact this
  have hPmp2 : stage3PmpActive m2.irq.base := by have := h.pmp; rw [hStruct] at this; exact this
  have hRom2 : RRRomLoaded m2.irq.base.mem := fun j hj => by
    refine (readU32_congr_rr (n := m1.irq.base.mem) fun b hb => (hMem _ ?_).symm).trans (h.rom j hj)
    unfold inA0S3DomASlots rrPcOf; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hTaken1 := rr_taken_none_of_mie0 m1 h.priv hMie1 (m1.lines i)
  have hTaken2 := rr_taken_none_of_mie0 m2 hPriv2 hMie2 (m2.lines i)
  have hStarts1 : m1.starts i = true := by unfold ClintState.starts; rw [h.halted, hTaken1]; rfl
  have hStarts2 : m2.starts i = true := by unfold ClintState.starts; rw [hHalt2, hTaken2]; rfl
  have hBw1 : bumpWalk { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } = { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } := by
    unfold bumpWalk; rw [h.priv]; rfl
  have hBw2 : bumpWalk { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } = { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } := by
    unfold bumpWalk; rw [hPriv2]; rfl
  have hBd1 : bumpDataWalk { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } = { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } := by
    unfold bumpDataWalk effectivePriv; rw [h.priv, hMprv1]; rfl
  have hBd2 : bumpDataWalk { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } = { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } := by
    unfold bumpDataWalk effectivePriv; rw [hPriv2, hMprv2]; rfl
  have hTr1 : translateStage3 { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } m1.irq.base.pc 4 .exec = .ok (rrPcOf idx) := by
    rw [h.pc]; unfold translateStage3
    have hC : ({ m1.irq.base with mcycle := m1.irq.base.mcycle + 1 }.privMode == PRIV_M ||
        satpMode { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 }.satp == SATP_MODE_BARE) = true := by
      change (m1.irq.base.privMode == PRIV_M || _) = true; rw [h.priv]; rfl
    rw [hC]; exact pmpGate_rrPcOf_of_active { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } h.priv h.pmp idx h.idxHi
  have hTr2 : translateStage3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } m2.irq.base.pc 4 .exec = .ok (rrPcOf idx) := by
    rw [hPc2]; unfold translateStage3
    have hC : ({ m2.irq.base with mcycle := m2.irq.base.mcycle + 1 }.privMode == PRIV_M ||
        satpMode { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 }.satp == SATP_MODE_BARE) = true := by
      change (m2.irq.base.privMode == PRIV_M || _) = true; rw [hPriv2]; rfl
    rw [hC]; exact pmpGate_rrPcOf_of_active { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } hPriv2 hPmp2 idx h.idxHi
  have hDram := inDramRange_rrPcOf idx h.idxHi
  have hFw1 : PhysProofISA.Stage3Irq.fetchWord m1.irq.base = some (rrRomWord idx) := by
    unfold PhysProofISA.Stage3Irq.fetchWord; rw [hBw1, hTr1]; dsimp only; rw [hDram]; simp [h.rom idx h.idxHi]
  have hFw2 : PhysProofISA.Stage3Irq.fetchWord m2.irq.base = some (rrRomWord idx) := by
    unfold PhysProofISA.Stage3Irq.fetchWord; rw [hBw2, hTr2]; dsimp only; rw [hDram]; simp [hRom2 idx h.idxHi]
  have hReadRegEq : ∀ r, r ≠ 10#5 → r ≠ 19#5 →
      readReg3 { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } r =
      readReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } r := fun r h10 h19 => by
    unfold readReg3; dsimp only
    split
    · rfl
    · exact hRegs r h10 h19
  have hReadRegEq' : ∀ r, r ≠ 10#5 → r ≠ 19#5 → readReg3 m1.irq.base r = readReg3 m2.irq.base r := fun r h10 h19 => by
    unfold readReg3
    split
    · rfl
    · exact hRegs r h10 h19
  have hWRegSame : ∀ (st1 st2 : Stage3State) rd v,
      (∀ r, r ≠ 10#5 → r ≠ 19#5 → st1.regs r = st2.regs r) →
      (∀ r, r ≠ 10#5 → r ≠ 19#5 → (writeReg3 st1 rd v).regs r = (writeReg3 st2 rd v).regs r) := fun st1 st2 rd v hr r h10 h19 => by
    unfold writeReg3
    split
    · exact hr r h10 h19
    · dsimp only
      split
      · rfl
      · exact hr r h10 h19
  have hDvPriv1 : { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 }.dataView.privMode = PRIV_M := by
    unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv1]; rfl
  have hDvPriv2 : { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 }.dataView.privMode = PRIV_M := by
    unfold Stage3State.dataView effectivePriv; rw [hPriv2, hMprv2]; rfl
  have hDvPmp1 : stage3PmpActive { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 }.dataView := h.pmp
  have hDvPmp2 : stage3PmpActive { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 }.dataView := hPmp2
  have hCaEq : clintAccess m1.irq.base = clintAccess m2.irq.base := by
    unfold clintAccess; rw [hFw1, hFw2]; dsimp only
    cases hD : decodeStage3 (rrRomWord idx) with
    | base b =>
      rw [hD] at hCw
      cases b with
      | ld rd rs1 imm =>
        simp only [Bool.and_eq_true, bne_iff_ne] at hCw
        dsimp only [dataAccessOf]; unfold PhysProofISA.Stage3Clint.running
        rw [hBw1, hBw2, hBd1, hBd2, hReadRegEq' rs1 hCw.1.1 hCw.1.2,
          translateStage3_mmode_dataView { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } h.priv hMprv1,
          translateStage3_mmode_dataView { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } hPriv2 hMprv2,
          pmpGate_eq_of_mmode_pmp hDvPriv1 hDvPriv2 hDvPmp1 hDvPmp2]
      | sd rs1 rs2 imm =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hCw
        dsimp only [dataAccessOf]; unfold PhysProofISA.Stage3Clint.running
        rw [hBw1, hBw2, hBd1, hBd2, hReadRegEq' rs1 hCw.1.1 hCw.1.2,
          translateStage3_mmode_dataView { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } h.priv hMprv1,
          translateStage3_mmode_dataView { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } hPriv2 hMprv2]
        rcases hCw.2 with (⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨h10, h19⟩
        · have hT6 : m1.irq.base.regs 31#5 = RR_CTX_A_BASE ∨ m1.irq.base.regs 31#5 = RR_CTX_B_BASE :=
            h.regs.2.2.2.1 (.inl ⟨by omega, by omega⟩)
          have hVa : readReg3 m2.irq.base 31#5 + BitVec.signExtend 64 0x050#12 = 0x80001150#64 ∨
              readReg3 m2.irq.base 31#5 + BitVec.signExtend 64 0x050#12 = 0x80001250#64 := by
            rw [← hReadRegEq' 31#5 (by decide) (by decide)]
            unfold readReg3; simp only [show (31#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
            rcases hT6 with hT6 | hT6
            · left; rw [hT6]; decide
            · right; rw [hT6]; decide
          rcases hVa with hVa | hVa
          · have hP1 := pmpGate_mmode_dram8_ok _ hDvPriv1 hDvPmp1 ⟨42, by decide⟩ .write
            have hP2 := pmpGate_mmode_dram8_ok _ hDvPriv2 hDvPmp2 ⟨42, by decide⟩ .write
            dsimp only at hP1 hP2; rw [show (0x80001000#64 + BitVec.ofNat 64 (8 * 42)) = 0x80001150#64 by decide] at hP1 hP2
            rw [hVa, hP1.1, hP2.1]; dsimp only; rw [hP1.2.2]; rfl
          · have hP1 := pmpGate_mmode_dram8_ok _ hDvPriv1 hDvPmp1 ⟨74, by decide⟩ .write
            have hP2 := pmpGate_mmode_dram8_ok _ hDvPriv2 hDvPmp2 ⟨74, by decide⟩ .write
            dsimp only at hP1 hP2; rw [show (0x80001000#64 + BitVec.ofNat 64 (8 * 74)) = 0x80001250#64 by decide] at hP1 hP2
            rw [hVa, hP1.1, hP2.1]; dsimp only; rw [hP1.2.2]; rfl
        · have hT6 : m1.irq.base.regs 31#5 = RR_CTX_A_BASE ∨ m1.irq.base.regs 31#5 = RR_CTX_B_BASE :=
            h.regs.2.2.2.1 (.inl ⟨by omega, by omega⟩)
          have hVa : readReg3 m2.irq.base 31#5 + BitVec.signExtend 64 0x098#12 = 0x80001198#64 ∨
              readReg3 m2.irq.base 31#5 + BitVec.signExtend 64 0x098#12 = 0x80001298#64 := by
            rw [← hReadRegEq' 31#5 (by decide) (by decide)]
            unfold readReg3; simp only [show (31#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
            rcases hT6 with hT6 | hT6
            · left; rw [hT6]; decide
            · right; rw [hT6]; decide
          rcases hVa with hVa | hVa
          · have hP1 := pmpGate_mmode_dram8_ok _ hDvPriv1 hDvPmp1 ⟨51, by decide⟩ .write
            have hP2 := pmpGate_mmode_dram8_ok _ hDvPriv2 hDvPmp2 ⟨51, by decide⟩ .write
            dsimp only at hP1 hP2; rw [show (0x80001000#64 + BitVec.ofNat 64 (8 * 51)) = 0x80001198#64 by decide] at hP1 hP2
            rw [hVa, hP1.1, hP2.1]; dsimp only; rw [hP1.2.2]; rfl
          · have hP1 := pmpGate_mmode_dram8_ok _ hDvPriv1 hDvPmp1 ⟨83, by decide⟩ .write
            have hP2 := pmpGate_mmode_dram8_ok _ hDvPriv2 hDvPmp2 ⟨83, by decide⟩ .write
            dsimp only at hP1 hP2; rw [show (0x80001000#64 + BitVec.ofNat 64 (8 * 83)) = 0x80001298#64 by decide] at hP1 hP2
            rw [hVa, hP1.1, hP2.1]; dsimp only; rw [hP1.2.2]; rfl
        · rw [hReadRegEq' rs2 h10 h19, pmpGate_eq_of_mmode_pmp hDvPriv1 hDvPriv2 hDvPmp1 hDvPmp2]
      | _ => first | (dsimp only at hCw; exact absurd hCw (by decide)) | dsimp only [dataAccessOf]
    | _ => first | (dsimp only at hCw; exact absurd hCw (by decide)) | dsimp only [dataAccessOf]
  have hIaEq : irqAccess m1.irq.base = irqAccess m2.irq.base := by
    unfold irqAccess; rw [hFw1, hFw2]; dsimp only
    cases hD : decodeStage3 (rrRomWord idx) with
    | base b =>
      rw [hD] at hCw
      cases b with
      | csrrw _ rs1 _ | csrrs _ rs1 _ =>
        simp only [Bool.and_eq_true, bne_iff_ne] at hCw
        dsimp only [csrAccessOf]; rw [hReadRegEq' rs1 hCw.1 hCw.2, h.priv, hPriv2]
      | _ => first | (dsimp only at hCw; exact absurd hCw (by decide)) | dsimp only [csrAccessOf]
    | _ => first | (dsimp only at hCw; exact absurd hCw (by decide)) | dsimp only [csrAccessOf]
  unfold stepClint; rw [hStarts1, hStarts2, hCaEq]; simp only [↓reduceIte]
  cases hCa : clintAccess m2.irq.base with
  | some x =>
    rcases x with ⟨a, r, p⟩; dsimp only; unfold ClintState.access; dsimp only
    have hRead : m1.read i r = m2.read i r := by rw [hStruct]; rfl
    rw [hRead]; dsimp only [PhysProofISA.Stage3Clint.running]; rw [hBw1, hBw2, hBd1, hBd2]
    split
    · cases r <;> exact ⟨hRegs, hMem, hMsc, by rw [hStruct]; rfl⟩
    · exact rr_same_wreg ⟨hRegs, hMem, hMsc, hStruct⟩ a.rd rfl (by rw [h.pc, hPc2])
  | none =>
    dsimp only
    have hIrq1 : stepIrq (m1.lines i) m1.irq = match irqAccess m1.irq.base with
        | some a => m1.irq.access (m1.lines i) a
        | none => { m1.irq with base := stepStage3 m1.irq.base } := by unfold stepIrq; rw [h.halted, hTaken1]; rfl
    have hIrq2 : stepIrq (m2.lines i) m2.irq = match irqAccess m2.irq.base with
        | some a => m2.irq.access (m2.lines i) a
        | none => { m2.irq with base := stepStage3 m2.irq.base } := by unfold stepIrq; rw [hHalt2, hTaken2]; rfl
    rw [hIrq1, hIrq2, hIaEq]
    cases hIa : irqAccess m2.irq.base with
    | some a =>
      dsimp only; unfold IrqState.access; dsimp only
      have hLines : m1.lines i = m2.lines i := by rw [hStruct]; rfl
      have hRead : m1.irq.read (m2.lines i) a = m2.irq.read (m2.lines i) a := by rw [hStruct]; rfl
      rw [hLines, hRead]
      refine ⟨hWRegSame _ _ a.rd _ hRegs, by dsimp only; unfold writeReg3; split <;> exact hMem,
        by dsimp only; unfold writeReg3; split <;> exact hMsc, ?_⟩
      rw [hStruct]; unfold writeReg3; split <;> rfl
    | none =>
      dsimp only
      rw [stepStage3_eq_execBody m1.irq.base _ (rrPcOf idx) (rrRomWord idx) h.halted hBw1 hTr1 hDram (h.rom idx h.idxHi),
          stepStage3_eq_execBody m2.irq.base _ (rrPcOf idx) (rrRomWord idx) hHalt2 hBw2 hTr2 hDram (hRom2 idx h.idxHi)]
      cases hD : decodeStage3 (rrRomWord idx) with
      | sfenceVma _ _ =>
        unfold s3ExecBody sfenceIllegal; dsimp only
        rw [h.priv, hPriv2, show (PRIV_M == PRIV_U) = false by decide, show (PRIV_M == PRIV_S) = false by decide]
        simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hRegs, hMem, hMsc, by rw [hStruct]⟩
      | base b =>
        rw [hD] at hCw
        cases b with
        | lui rd _ =>
          unfold s3ExecBody; dsimp only
          exact rr_same_wreg ⟨hRegs, hMem, hMsc, hStruct⟩ rd rfl (by rw [h.pc, hPc2])
        | auipc rd _ =>
          unfold s3ExecBody; dsimp only
          exact rr_same_wreg ⟨hRegs, hMem, hMsc, hStruct⟩ rd (by rw [h.pc, hPc2]) (by rw [h.pc, hPc2])
        | jal rd off =>
          unfold s3ExecBody; dsimp only
          have hTgt : m1.irq.base.pc + off.signExtend 64 = m2.irq.base.pc + off.signExtend 64 := by rw [h.pc, hPc2]
          have hJmEq : jumpMisaligned (m1.irq.base.pc + off.signExtend 64) = jumpMisaligned (m2.irq.base.pc + off.signExtend 64) := by rw [hTgt]
          rw [hJmEq]
          split
          · exact rr_same_trap3 ⟨hRegs, hMem, hMsc, hStruct⟩ _ hTgt
          · exact rr_same_wreg ⟨hRegs, hMem, hMsc, hStruct⟩ rd (by rw [h.pc, hPc2]) hTgt
        | addi rd rs1 _ | ori rd rs1 _ | andi rd rs1 _ | slli rd rs1 _ =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hCw
          unfold s3ExecBody; dsimp only; rw [hReadRegEq rs1 hCw.1 hCw.2]
          exact rr_same_wreg ⟨hRegs, hMem, hMsc, hStruct⟩ rd rfl (by rw [h.pc, hPc2])
        | add rd rs1 rs2 | sub rd rs1 rs2 | or rd rs1 rs2 =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hCw
          unfold s3ExecBody; dsimp only; rw [hReadRegEq rs1 hCw.1.1 hCw.1.2, hReadRegEq rs2 hCw.2.1 hCw.2.2]
          exact rr_same_wreg ⟨hRegs, hMem, hMsc, hStruct⟩ rd rfl (by rw [h.pc, hPc2])
        | beq rs1 rs2 off | bne rs1 rs2 off | blt rs1 rs2 off =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hCw
          unfold s3ExecBody; dsimp only; rw [hReadRegEq rs1 hCw.1.1 hCw.1.2, hReadRegEq rs2 hCw.2.1 hCw.2.2]
          have hTgt : m1.irq.base.pc + off.signExtend 64 = m2.irq.base.pc + off.signExtend 64 := by rw [h.pc, hPc2]
          have hJmEq : jumpMisaligned (m1.irq.base.pc + off.signExtend 64) = jumpMisaligned (m2.irq.base.pc + off.signExtend 64) := by rw [hTgt]
          rw [hJmEq]
          split
          · exact rr_same_trap3 ⟨hRegs, hMem, hMsc, hStruct⟩ _ hTgt
          · exact ⟨hRegs, hMem, hMsc, by rw [hStruct]⟩
        | mret =>
          unfold s3ExecBody; dsimp only; rw [h.priv, hPriv2]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hRegs, hMem, hMsc, by rw [hStruct]⟩
        | csrrw rd rs1 csr =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hCw
          unfold s3ExecBody; dsimp only; rw [hReadRegEq rs1 hCw.1 hCw.2]
          have hInst := rrHandlerInstr_ok ⟨idx - 102, by have := h.idxLo; have := h.idxHi; omega⟩
          rw [show 102 + (idx - 102) = idx by have := h.idxLo; omega] at hInst
          unfold rrHandlerInstrOk at hInst; rw [hD] at hInst
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hInst
          have hNotMie : csr ≠ CSR_MIE := fun e => by
            subst e; rw [← hIaEq] at hIa; unfold irqAccess at hIa; rw [hFw1] at hIa; dsimp only at hIa
            rw [hD] at hIa; dsimp only [csrAccessOf] at hIa; rw [h.priv] at hIa
            simp only [show (PRIV_M == PRIV_M && (CSR_MIE == CSR_MIE || CSR_MIE == CSR_MIP)) = true by decide, ↓reduceIte] at hIa
            cases hIa
          have hLeg2 : (m2.irq.base.privMode < csrPriv m2.irq.base.mstatus csr || csrReadOnly csr || !csrExists csr) = false := by
            rcases hInst.2 with (((((rfl | rfl) | rfl) | rfl) | ⟨⟨rfl, _⟩, _⟩) | ⟨⟨rfl, _⟩, _⟩) <;> (rw [hPriv2, privM_lt_false]; decide)
          have hLeg1 : (m1.irq.base.privMode < csrPriv m1.irq.base.mstatus csr || csrReadOnly csr || !csrExists csr) = false := by
            rw [hStruct]; exact hLeg2
          rw [hLeg1, hLeg2]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hCsrR : readCsr3 { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } csr =
              readCsr3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } csr := by
            rcases hInst.2 with (((((rfl | rfl) | rfl) | rfl) | ⟨⟨rfl, _⟩, _⟩) | ⟨⟨rfl, _⟩, _⟩)
            · rw [readCsr3_mscratch, readCsr3_mscratch]; exact hMsc
            · unfold readCsr3; rw [hStruct]; rfl
            · unfold readCsr3; rw [hStruct]; rfl
            · unfold readCsr3; rw [hStruct]; rfl
            · unfold readCsr3; rw [hStruct]; rfl
            · exact absurd rfl hNotMie
          rw [hCsrR]
          rcases hInst.2 with (((((rfl | rfl) | rfl) | rfl) | ⟨⟨rfl, _⟩, _⟩) | ⟨⟨rfl, _⟩, _⟩)
          · rw [writeCsr3_mscratch, writeCsr3_mscratch]
            exact ⟨hWRegSame _ _ rd _ hRegs, by dsimp only; unfold writeReg3; split <;> exact hMem,
              by dsimp only, by rw [hStruct]; unfold writeReg3; split <;> rfl⟩
          · rw [writeCsr3_mcause, writeCsr3_mcause]
            exact ⟨hWRegSame _ _ rd _ hRegs, by dsimp only; unfold writeReg3; split <;> exact hMem,
              by dsimp only; unfold writeReg3; split <;> exact hMsc, by rw [hStruct]; unfold writeReg3; split <;> rfl⟩
          · rw [writeCsr3_mtval, writeCsr3_mtval]
            exact ⟨hWRegSame _ _ rd _ hRegs, by dsimp only; unfold writeReg3; split <;> exact hMem,
              by dsimp only; unfold writeReg3; split <;> exact hMsc, by rw [hStruct]; unfold writeReg3; split <;> rfl⟩
          · rw [writeCsr3_mepc, writeCsr3_mepc]
            exact ⟨hWRegSame _ _ rd _ hRegs, by dsimp only; unfold writeReg3; split <;> exact hMem,
              by dsimp only; unfold writeReg3; split <;> exact hMsc, by rw [hStruct]; unfold writeReg3; split <;> rfl⟩
          · rw [writeCsr3_satp, writeCsr3_satp]
            exact ⟨hWRegSame _ _ rd _ hRegs, by dsimp only; unfold writeReg3; split <;> exact hMem,
              by dsimp only; unfold writeReg3; split <;> exact hMsc, by rw [hStruct]; unfold writeReg3; split <;> rfl⟩
          · exact absurd rfl hNotMie
        | csrrs rd rs1 csr =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hCw
          unfold s3ExecBody; dsimp only; rw [hReadRegEq rs1 hCw.1 hCw.2]
          have hInst := rrHandlerInstr_ok ⟨idx - 102, by have := h.idxLo; have := h.idxHi; omega⟩
          rw [show 102 + (idx - 102) = idx by have := h.idxLo; omega] at hInst
          unfold rrHandlerInstrOk at hInst; rw [hD] at hInst
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hInst
          have hRs1 : rs1 = 0#5 := hInst.1.2
          subst hRs1
          have hLeg : (m2.irq.base.privMode < csrPriv m2.irq.base.mstatus csr || (0#5 != 0#5 && csrReadOnly csr) || !csrExists csr) = false := by
            rcases hInst.2 with (rfl | rfl) | rfl <;> (rw [hPriv2, privM_lt_false]; decide)
          have hLeg1 : (m1.irq.base.privMode < csrPriv m1.irq.base.mstatus csr || (0#5 != 0#5 && csrReadOnly csr) || !csrExists csr) = false := by
            rw [hStruct]; exact hLeg
          rw [hLeg, hLeg1]; simp only [Bool.false_eq_true, ↓reduceIte, show (0#5 != 0#5) = false by decide]
          have hCsrR : readCsr3 { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } csr =
              readCsr3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } csr := by
            rcases hInst.2 with (rfl | rfl) | rfl <;> (unfold readCsr3; rw [hStruct]; rfl)
          rw [hCsrR]
          exact rr_same_wreg ⟨hRegs, hMem, hMsc, hStruct⟩ rd rfl (by rw [h.pc, hPc2])
        | ld rd rs1 imm =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hCw
          unfold s3ExecBody doLoad3; dsimp only; rw [hBd1, hBd2, hReadRegEq rs1 hCw.1.1 hCw.1.2]
          have hTrEq : translateStage3 { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 }.dataView
              (readReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .read =
              translateStage3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 }.dataView
              (readReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .read := by
            rw [translateStage3_mmode_dataView { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } h.priv hMprv1,
                translateStage3_mmode_dataView { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } hPriv2 hMprv2]
            exact pmpGate_eq_of_mmode_pmp hDvPriv1 hDvPriv2 hDvPmp1 hDvPmp2 _ _ 8 .read
          rw [hTrEq]
          cases hTr : translateStage3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 }.dataView
              (readReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .read with
          | pageFault | misaligned => exact rr_same_trap3 ⟨hRegs, hMem, hMsc, hStruct⟩ _ rfl
          | accessFault =>
            dsimp only
            have hAfa := accessFaultAddr3_eq_of_mmode_pmp hDvPriv1 hDvPriv2 hDvPmp1 hDvPmp2
              (readReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .read
            exact rr_same_trap3 ⟨hRegs, hMem, hMsc, hStruct⟩ _ hAfa
          | ok pa =>
            dsimp only
            change SameExceptA0S3DomA
              { m1 with irq := { m1.irq with base :=
                  (if inDramRange pa 8 then
                    { writeReg3 { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } rd (readU64 m1.irq.base.mem pa) with pc := m1.irq.base.pc + 4#64 }
                  else trap3 { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } CAUSE_LOAD_FAULT (readReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } rs1 + imm.signExtend 64)) } }
              { m2 with irq := { m2.irq with base :=
                  (if inDramRange pa 8 then
                    { writeReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } rd (readU64 m2.irq.base.mem pa) with pc := m2.irq.base.pc + 4#64 }
                  else trap3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } CAUSE_LOAD_FAULT (readReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } rs1 + imm.signExtend 64)) } }
            cases inDramRange pa 8 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact rr_same_trap3 ⟨hRegs, hMem, hMsc, hStruct⟩ _ rfl
            | true =>
              simp only [↓reduceIte]
              have hPaEq : pa = readReg3 { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } rs1 + imm.signExtend 64 := by
                rw [← hTrEq, ← hReadRegEq rs1 hCw.1.1 hCw.1.2,
                  translateStage3_mmode_dataView { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } h.priv hMprv1] at hTr
                exact (pmpGate_eq_ok_implies _ _ _ _ _ _ hTr).1
              rcases hCw.2 with (((((rfl | rfl) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨⟨⟨⟨rfl, hLo⟩, hHi⟩, hOff⟩, hNe50⟩, hNe98⟩) | ⟨⟨⟨rfl, hLo⟩, hHi⟩, hOff⟩) | ⟨⟨rfl, hIdx⟩, rfl⟩)
              · refine ⟨fun r h10 h19 => by
                  dsimp only; unfold writeReg3; simp only [show (10#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte,
                    beq_false_of_ne h10]; exact hRegs r h10 h19,
                  by dsimp only; unfold writeReg3; split <;> exact hMem,
                  by dsimp only; unfold writeReg3; split <;> exact hMsc, by rw [hStruct]; unfold writeReg3; split <;> rfl⟩
              · refine ⟨fun r h10 h19 => by
                  dsimp only; unfold writeReg3; simp only [show (19#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte,
                    beq_false_of_ne h19]; exact hRegs r h10 h19,
                  by dsimp only; unfold writeReg3; split <;> exact hMem,
                  by dsimp only; unfold writeReg3; split <;> exact hMsc, by rw [hStruct]; unfold writeReg3; split <;> rfl⟩
              · exfalso
                have hT1 : m1.irq.base.regs 6#5 = 0x0200C000#64 := h.regs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.inr rfl)
                have hPg := pmpGate_mmode_clint_ok { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 }.dataView
                  (by unfold Stage3State.dataView effectivePriv; rw [h.priv, hMprv1]; rfl) h.pmp
                have hVa : readReg3 m1.irq.base 6#5 + BitVec.signExtend 64 (-8#12) = MTIME_ADDR := by
                  unfold readReg3; simp only [show (6#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hT1]; decide
                rw [← hCaEq] at hCa; unfold clintAccess at hCa; rw [hFw1] at hCa; dsimp only at hCa; rw [hD] at hCa
                dsimp only [dataAccessOf] at hCa; unfold PhysProofISA.Stage3Clint.running at hCa
                rw [hBw1, hBd1, hVa, translateStage3_mmode_dataView { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } h.priv hMprv1, hPg.1] at hCa
                dsimp only at hCa; rw [hPg.2.2.1] at hCa; cases hCa
              · have hValEq : readU64 m1.irq.base.mem pa = readU64 m2.irq.base.mem pa := by
                  refine readU64_congr_rr fun j hj => hMem _ ?_
                  have hT6 : m1.irq.base.regs 31#5 = RR_CTX_A_BASE ∨ m1.irq.base.regs 31#5 = RR_CTX_B_BASE :=
                    h.regs.2.2.2.1 (.inl ⟨hLo, hHi⟩)
                  unfold rrDram8OffOk at hOff; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hOff
                  have hSign : BitVec.signExtend 64 imm = BitVec.ofNat 64 imm.toNat := by
                    rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not]; omega)]
                    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                  have hNe50N : imm.toNat ≠ 0x50 := fun e => hNe50 (BitVec.eq_of_toNat_eq e)
                  have hNe98N : imm.toNat ≠ 0x98 := fun e => hNe98 (BitVec.eq_of_toNat_eq e)
                  have hPaNat : (pa + BitVec.ofNat 64 j).toNat = (m1.irq.base.regs 31#5).toNat + imm.toNat + j := by
                    rw [hPaEq]; unfold readReg3
                    simp only [show (31#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hSign]
                    rcases hT6 with hT6 | hT6
                    · rw [hT6]; unfold RR_CTX_A_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                    · rw [hT6]; unfold RR_CTX_B_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                  unfold inA0S3DomASlots; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
                  rcases hT6 with hT6 | hT6
                  · rw [hT6] at hPaNat; unfold RR_CTX_A_BASE at hPaNat; simp only [BitVec.toNat_ofNat] at hPaNat; omega
                  · rw [hT6] at hPaNat; unfold RR_CTX_B_BASE at hPaNat; simp only [BitVec.toNat_ofNat] at hPaNat; omega
                exact rr_same_wreg ⟨hRegs, hMem, hMsc, hStruct⟩ rd hValEq (by rw [h.pc, hPc2])
              · have hValEq : readU64 m1.irq.base.mem pa = readU64 m2.irq.base.mem pa := by
                  refine readU64_congr_rr fun j hj => hMem _ ?_
                  have hS0 : m1.irq.base.regs 8#5 = 0x80001000#64 := h.regs.2.2.2.2.1 (.inl ⟨hLo, hHi⟩)
                  have hImmLt : imm.toNat ≤ 0x98 ∧ BitVec.signExtend 64 imm = BitVec.ofNat 64 imm.toNat := by
                    unfold rrS0OffOk at hOff; simp only [Bool.or_eq_true, beq_iff_eq] at hOff
                    rcases hOff with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> exact ⟨by decide, by decide⟩
                  have hPaNat : (pa + BitVec.ofNat 64 j).toNat = 0x80001000 + imm.toNat + j := by
                    rw [hPaEq]; unfold readReg3
                    simp only [show (8#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hS0, hImmLt.2, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                  unfold inA0S3DomASlots; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]; omega
                exact rr_same_wreg ⟨hRegs, hMem, hMsc, hStruct⟩ rd hValEq (by rw [h.pc, hPc2])
              · have hValEq : readU64 m1.irq.base.mem pa = readU64 m2.irq.base.mem pa := by
                  refine readU64_congr_rr fun j hj => hMem _ ?_
                  have hT1 : m1.irq.base.regs 6#5 = 0x80001000#64 ∨ m1.irq.base.regs 6#5 = 0x80001008#64 :=
                    h.regs.2.2.2.2.2.2.2.2.2.2.2.2.1 (hIdx.elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inr))
                  have hPaNat : (pa + BitVec.ofNat 64 j).toNat = 0x80001088 + j ∨ (pa + BitVec.ofNat 64 j).toNat = 0x80001090 + j := by
                    rw [hPaEq]; unfold readReg3
                    simp only [show (6#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
                    rcases hT1 with hT1 | hT1
                    · left; rw [hT1, show BitVec.signExtend 64 0x088#12 = 0x88#64 by decide]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                    · right; rw [hT1, show BitVec.signExtend 64 0x088#12 = 0x88#64 by decide]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                  unfold inA0S3DomASlots; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
                  rcases hPaNat with hP | hP <;> omega
                exact rr_same_wreg ⟨hRegs, hMem, hMsc, hStruct⟩ rd hValEq (by rw [h.pc, hPc2])
        | sd rs1 rs2 imm =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hCw
          unfold s3ExecBody doStore3; dsimp only; rw [hBd1, hBd2, hReadRegEq rs1 hCw.1.1 hCw.1.2]
          have hTrEq : translateStage3 { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 }.dataView
              (readReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .write =
              translateStage3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 }.dataView
              (readReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .write := by
            rw [translateStage3_mmode_dataView { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } h.priv hMprv1,
                translateStage3_mmode_dataView { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } hPriv2 hMprv2]
            exact pmpGate_eq_of_mmode_pmp hDvPriv1 hDvPriv2 hDvPmp1 hDvPmp2 _ _ 8 .write
          rw [hTrEq]
          cases hTr : translateStage3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 }.dataView
              (readReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .write with
          | pageFault | misaligned => exact rr_same_trap3 ⟨hRegs, hMem, hMsc, hStruct⟩ _ rfl
          | accessFault =>
            dsimp only
            have hAfa := accessFaultAddr3_eq_of_mmode_pmp hDvPriv1 hDvPriv2 hDvPmp1 hDvPmp2
              (readReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } rs1 + imm.signExtend 64) 8 .write
            exact rr_same_trap3 ⟨hRegs, hMem, hMsc, hStruct⟩ _ hAfa
          | ok pa =>
            dsimp only
            change SameExceptA0S3DomA
              { m1 with irq := { m1.irq with base :=
                  (if inDramRange pa 8 then
                    { m1.irq.base with mcycle := m1.irq.base.mcycle + 1, mem := writeU64 m1.irq.base.mem pa (readReg3 { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } rs2), pc := m1.irq.base.pc + 4#64 }
                  else trap3 { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } CAUSE_STORE_FAULT (readReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } rs1 + imm.signExtend 64)) } }
              { m2 with irq := { m2.irq with base :=
                  (if inDramRange pa 8 then
                    { m2.irq.base with mcycle := m2.irq.base.mcycle + 1, mem := writeU64 m2.irq.base.mem pa (readReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } rs2), pc := m2.irq.base.pc + 4#64 }
                  else trap3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } CAUSE_STORE_FAULT (readReg3 { m2.irq.base with mcycle := m2.irq.base.mcycle + 1 } rs1 + imm.signExtend 64)) } }
            cases inDramRange pa 8 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact rr_same_trap3 ⟨hRegs, hMem, hMsc, hStruct⟩ _ rfl
            | true =>
              simp only [↓reduceIte]
              have hPaEq : pa = readReg3 { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } rs1 + imm.signExtend 64 := by
                rw [← hTrEq, ← hReadRegEq rs1 hCw.1.1 hCw.1.2,
                  translateStage3_mmode_dataView { m1.irq.base with mcycle := m1.irq.base.mcycle + 1 } h.priv hMprv1] at hTr
                exact (pmpGate_eq_ok_implies _ _ _ _ _ _ hTr).1
              rcases hCw.2 with (⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨h10, h19⟩
              · have hT6 : m1.irq.base.regs 31#5 = RR_CTX_A_BASE ∨ m1.irq.base.regs 31#5 = RR_CTX_B_BASE :=
                  h.regs.2.2.2.1 (.inl ⟨by omega, by omega⟩)
                have hPaIn : pa = 0x80001150#64 ∨ pa = 0x80001250#64 := by
                  rw [hPaEq]; unfold readReg3; simp only [show (31#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
                  rcases hT6 with hT6 | hT6
                  · left; rw [hT6]; decide
                  · right; rw [hT6]; decide
                refine ⟨hRegs, fun a ha => ?_, hMsc, by rw [hStruct]⟩
                have hDisj : a.toNat < pa.toNat ∨ pa.toNat + 8 ≤ a.toNat := by
                  unfold inA0S3DomASlots at ha
                  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at ha
                  rcases hPaIn with rfl | rfl <;> (simp only [BitVec.toNat_ofNat]; omega)
                have hW : pa.toNat + 8 < 2 ^ 64 := by rcases hPaIn with rfl | rfl <;> decide
                dsimp only; rw [rr_writeU64_disj hDisj hW, rr_writeU64_disj hDisj hW]; exact hMem a ha
              · have hT6 : m1.irq.base.regs 31#5 = RR_CTX_A_BASE ∨ m1.irq.base.regs 31#5 = RR_CTX_B_BASE :=
                  h.regs.2.2.2.1 (.inl ⟨by omega, by omega⟩)
                have hPaIn : pa = 0x80001198#64 ∨ pa = 0x80001298#64 := by
                  rw [hPaEq]; unfold readReg3; simp only [show (31#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
                  rcases hT6 with hT6 | hT6
                  · left; rw [hT6]; decide
                  · right; rw [hT6]; decide
                refine ⟨hRegs, fun a ha => ?_, hMsc, by rw [hStruct]⟩
                have hDisj : a.toNat < pa.toNat ∨ pa.toNat + 8 ≤ a.toNat := by
                  unfold inA0S3DomASlots at ha
                  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at ha
                  rcases hPaIn with rfl | rfl <;> (simp only [BitVec.toNat_ofNat]; omega)
                have hW : pa.toNat + 8 < 2 ^ 64 := by rcases hPaIn with rfl | rfl <;> decide
                dsimp only; rw [rr_writeU64_disj hDisj hW, rr_writeU64_disj hDisj hW]; exact hMem a ha
              · rw [hReadRegEq rs2 h10 h19]
                exact ⟨hRegs, fun a ha => rr_writeU64_congr_pt (hMem a ha) pa _, hMsc, by rw [hStruct]⟩
        | _ => dsimp only at hCw; cases hCw
      | _ => rw [hD] at hCw; dsimp only at hCw; cases hCw

private theorem rr_sysExit_same_steps (smps : Nat → Sample) {m1 m2 : ClintState} {n1 n2 : Nat}
    (ht1 : RRTrapState .A m1)
    (ho1 : RROutcome .A m1 n1 smps (.switchOther true))
    (ho2 : RROutcome .A m2 n2 smps (.switchOther true))
    (hSame0 : SameExceptA0S3DomA m1 m2) :
    n2 = n1 := by
  have hInv0 : RRHandlerInv rrCfgUntagged SATP_DOMA [] 102 m1 (mkClintTlbState m1 []) :=
    { idxLo := by decide, idxHi := by decide, priv := ht1.priv, halted := ht1.running.1,
      mstatus := ht1.mstatus, pmp := ht1.pmp, rom := ht1.rom, pc := ht1.pc,
      regs := ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        fun _ => .inl ht1.curDom, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩,
      archEq := rfl, tlbOk := .inl (.inl rfl) }
  have hInvStep : ∀ i, i ≤ n1 →
      SameExceptA0S3DomA (runClint i smps m1) (runClint i smps m2) ∧
      (i < n1 → ∃ idx, RRHandlerInv rrCfgUntagged SATP_DOMA [] idx (runClint i smps m1)
        (runClintTlb rrCfgUntagged i smps (mkClintTlbState m1 [])) ∧
        ((102 ≤ idx ∧ idx ≤ 154) ∨ (206 ≤ idx ∧ idx ≤ 294)) ∧
        (idx ≤ 251 → (runClint i smps m1).irq.base.satp = SATP_DOMA)) := by
    intro i hi
    induction i with
    | zero => exact ⟨hSame0, fun _ => ⟨102, hInv0, .inl ⟨by omega, by omega⟩, fun _ => ht1.satp⟩⟩
    | succ i ih =>
      obtain ⟨hSi, hEx⟩ := ih (Nat.le_of_lt hi)
      obtain ⟨idx, hInvi, hCleani, hSatpi⟩ := hEx hi
      have hStepM1 : runClint (i + 1) smps m1 = stepClint (smps i) (runClint i smps m1) := by rw [runClint_add]; rfl
      have hStepM2 : runClint (i + 1) smps m2 = stepClint (smps i) (runClint i smps m2) := by rw [runClint_add]; rfl
      have hStepT1 : runClintTlb rrCfgUntagged (i + 1) smps (mkClintTlbState m1 []) =
          stepClintTlb rrCfgUntagged (smps i) (runClintTlb rrCfgUntagged i smps (mkClintTlbState m1 [])) := by
        rw [runClintTlb_add]; rfl
      have hSi1 : SameExceptA0S3DomA (runClint (i + 1) smps m1) (runClint (i + 1) smps m2) := by
        rw [hStepM1, hStepM2]; exact rr_sysExit_step_same (smps i) hInvi hCleani hSi
      refine ⟨hSi1, fun hLt1 => ?_⟩
      obtain ⟨_, hMret, hWfi, hStay⟩ := rr_handler_step rrCfgUntagged (smps i) hInvi
      have hNe294 : idx ≠ 294 := fun e => by
        have hU := (hMret e).1; have hM := (ho1.mode (i + 1) hLt1).1
        rw [hStepM1, hU] at hM; cases hM
      have hNe304 : idx ≠ 304 := by omega
      obtain ⟨idx', hInv'⟩ := hStay hNe294 hNe304
      rw [← hStepM1, ← hStepT1] at hInv'
      obtain ⟨hSatp1, _, _, hPost⟩ := rr_handler_step_pc_satp (smps i) hInvi hNe294 hNe304 (by rw [← hStepM1, ← hStepT1]; exact hInv')
      have hIdx251Step : idx = 251 → idx' = 252 := fun e => by
        subst e
        have hMie := (by rw [hInvi.mstatus]; decide : (runClint i smps m1).irq.base.mstatus.getLsbD 3 = false)
        have hTk := rr_taken_none_of_mie0 _ hInvi.priv hMie ((runClint i smps m1).lines (smps i))
        have hSt : (runClint i smps m1).starts (smps i) = true := by unfold ClintState.starts; rw [hInvi.halted, hTk]; rfl
        have hBw : bumpWalk { (runClint i smps m1).irq.base with mcycle := (runClint i smps m1).irq.base.mcycle + 1 } =
            { (runClint i smps m1).irq.base with mcycle := (runClint i smps m1).irq.base.mcycle + 1 } := by
          unfold bumpWalk; rw [hInvi.priv]; rfl
        have hTr : translateStage3 { (runClint i smps m1).irq.base with mcycle := (runClint i smps m1).irq.base.mcycle + 1 }
            (runClint i smps m1).irq.base.pc 4 .exec = .ok (rrPcOf 251) := by
          rw [hInvi.pc]; unfold translateStage3
          have hC : ({ (runClint i smps m1).irq.base with mcycle := (runClint i smps m1).irq.base.mcycle + 1 }.privMode == PRIV_M ||
              satpMode { (runClint i smps m1).irq.base with mcycle := (runClint i smps m1).irq.base.mcycle + 1 }.satp == SATP_MODE_BARE) = true := by
            change ((runClint i smps m1).irq.base.privMode == PRIV_M || _) = true; rw [hInvi.priv]; rfl
          rw [hC]; exact pmpGate_rrPcOf_of_active _ hInvi.priv hInvi.pmp 251 (by decide)
        have hFw : PhysProofISA.Stage3Irq.fetchWord (runClint i smps m1).irq.base = some (rrRomWord 251) := by
          unfold PhysProofISA.Stage3Irq.fetchWord; rw [hBw, hTr]; dsimp only
          rw [inDramRange_rrPcOf 251 (by decide)]; simp [hInvi.rom 251 (by decide)]
        have hD251 : decodeStage3 (rrRomWord 251) = .base (.csrrw 0#5 5#5 CSR_SATP) := by decide +kernel
        have hCa : clintAccess (runClint i smps m1).irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hD251]; rfl
        have hIa : irqAccess (runClint i smps m1).irq.base = none := by
          unfold irqAccess; rw [hFw]; dsimp only; rw [hD251]; dsimp only [csrAccessOf]
          rw [show (CSR_SATP == CSR_MIE) = false by decide, show (CSR_SATP == CSR_MIP) = false by decide]; simp
        have hN : (stepClint (smps i) (runClint i smps m1)).irq.base.pc = rrPcOf 252 := by
          unfold stepClint; rw [hSt, hCa]; simp only [↓reduceIte]
          have hIrq : stepIrq ((runClint i smps m1).lines (smps i)) (runClint i smps m1).irq =
              { (runClint i smps m1).irq with base := stepStage3 (runClint i smps m1).irq.base } := by
            unfold stepIrq; rw [hInvi.halted, hTk, hIa]; rfl
          rw [hIrq, stepStage3_eq_execBody _ _ (rrPcOf 251) (rrRomWord 251) hInvi.halted hBw hTr
            (inDramRange_rrPcOf 251 (by decide)) (hInvi.rom 251 (by decide)), hD251]
          unfold s3ExecBody; dsimp only
          rw [show ((runClint i smps m1).irq.base.privMode < csrPriv (runClint i smps m1).irq.base.mstatus CSR_SATP ||
              csrReadOnly CSR_SATP || !csrExists CSR_SATP) = false by rw [hInvi.priv, privM_lt_false]; decide]
          simp only [Bool.false_eq_true, ↓reduceIte, hInvi.pc, rrPcOf_succ]
        have hN' : (runClint (i + 1) smps m1).irq.base.pc = rrPcOf 252 := by rw [hStepM1]; exact hN
        have hEq := congrArg BitVec.toNat (hInv'.pc.symm.trans hN')
        unfold rrPcOf at hEq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hEq; have := hInv'.idxHi; omega
      have hSatp' : idx' ≤ 251 → (runClint (i + 1) smps m1).irq.base.satp = SATP_DOMA := by
        intro hLe251
        by_cases h252 : 252 ≤ idx ∧ idx ≤ 293
        · have := hPost h252; omega
        · have hIdxLe251 : idx ≤ 251 := by omega
          have hNe251 : idx ≠ 251 := fun e => by have := hIdx251Step e; omega
          rw [hStepM1]; exact (hSatp1 hNe251).trans (hSatpi hIdxLe251)
      have hClean' : (102 ≤ idx' ∧ idx' ≤ 154) ∨ (206 ≤ idx' ∧ idx' ≤ 294) := by
        have hLo' := hInv'.idxLo; have hHi' := hInv'.idxHi
        have hModeRem : ∀ k, k < n1 - (i + 1) →
            (runClint k (fun j => smps (i + 1 + j)) (runClint (i + 1) smps m1)).irq.base.privMode = PRIV_M ∧
            (runClint k (fun j => smps (i + 1 + j)) (runClint (i + 1) smps m1)).irq.base.halted = false := fun k hk => by
          rw [← runClint_add]; exact ho1.mode (i + 1 + k) (by omega)
        have hEndEq : runClint (n1 - (i + 1)) (fun j => smps (i + 1 + j)) (runClint (i + 1) smps m1) = runClint n1 smps m1 := by
          rw [← runClint_add, Nat.add_sub_of_le (Nat.le_of_lt hLt1)]
        by_cases hInH : 295 ≤ idx' ∧ idx' ≤ 305
        · exfalso
          have hP := rr_haltSet_stays (n1 - (i + 1)) (fun j => smps (i + 1 + j)) hInv' hInH hModeRem
          rw [hEndEq, ho1.post.1] at hP; cases hP
        · by_cases hInI : (155 ≤ idx' ∧ idx' ≤ 205) ∨ (306 ≤ idx' ∧ idx' ≤ 321)
          · exfalso
            have hInNs : inNoSatpSet idx' = true := by
              unfold inNoSatpSet; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              exact hInI.elim (fun h1 => .inl (.inl h1)) Or.inr
            have hS1' : (runClint (i + 1) smps m1).irq.base.satp = SATP_DOMA := by
              by_cases hLe : idx' ≤ 251
              · exact hSatp' hLe
              · by_cases h252 : 252 ≤ idx ∧ idx ≤ 293
                · have := hPost h252; omega
                · have hNe251 : idx ≠ 251 := fun e => by have := hIdx251Step e; omega
                  rw [hStepM1]; exact (hSatp1 hNe251).trans (hSatpi (by omega))
            have hS := rr_noSatpSet_stays (n1 - (i + 1)) (fun j => smps (i + 1 + j)) hInv' hInNs hS1' hModeRem
            rw [hEndEq, ho1.post.2.2.1] at hS; exact absurd hS (by decide)
          · omega
      exact ⟨idx', hInv', hClean', hSatp'⟩
  have hLe : n2 ≤ n1 := by
    apply Classical.byContradiction; intro hGt
    have hM2 := (ho2.mode n1 (by omega)).1
    have hS := (hInvStep n1 (Nat.le_refl _)).1.2.2.2
    have hU1 : (runClint n1 smps m1).irq.base.privMode = PRIV_U := ho1.post.1
    rw [hS] at hU1; rw [hM2] at hU1; cases hU1
  have hGe : n1 ≤ n2 := by
    apply Classical.byContradiction; intro hLt
    have hM1 := (ho1.mode n2 (by omega)).1
    have hS := (hInvStep n2 (Nat.le_of_lt (by omega))).1.2.2.2
    have hU2 : (runClint n2 smps m2).irq.base.privMode = PRIV_U := ho2.post.1
    rw [hS] at hM1; rw [hU2] at hM1; cases hM1
  omega

private theorem rr_negSwitch_domB_step0_eq (smp : Sample) (mt0 : ClintTlbState) (isMut : Bool)
    (hPriv0 : mt0.clint.irq.base.privMode = PRIV_U) (hHalt0 : mt0.clint.irq.base.halted = false)
    (hPc0 : mt0.clint.irq.base.pc = 0x4000#64) (hSatp0 : mt0.clint.irq.base.satp = SATP_DOMB)
    (hMs0 : mt0.clint.irq.base.mstatus = 0x0000000A00000080#64) (hPmp0 : stage3PmpActive mt0.clint.irq.base)
    (hPt0 : ∀ a, inPtPages a = true → mt0.clint.irq.base.mem a = cleanPtMem a)
    (hMie0 : mt0.clint.irq.mie = 128#64) (hSoft0 : mt0.clint.irq.soft = 0#64)
    (hMsip0 : mt0.clint.msip = 0#1) (hOff0 : mt0.clint.offset = 0#64)
    (hUlt0 : BitVec.ult smp.tick mt0.clint.mtimecmp = true)
    (hW0 : readU32 mt0.clint.irq.base.mem DOMB_CODE_BASE = encLui 5#5 3#20)
    (hTlb0 : mt0.tlb = if isMut then [rrEAD, rrEA0] else []) :
    stepClintTlb rrCfgUntagged smp mt0 =
      { clint := { mt0.clint with irq := { mt0.clint.irq with base :=
          { (writeReg3 { mt0.clint.irq.base with
                          mcycle := mt0.clint.irq.base.mcycle + 1,
                          mmuWalks := mt0.clint.irq.base.mmuWalks + 1 } 5#5 0x3000#64) with pc := 0x4004#64 } } },
        tlb := rrEB0 :: (if isMut then [rrEAD, rrEA0] else []), tlbHits := mt0.tlbHits } := by
  have hTaken0 : mt0.clint.irq.taken (mt0.clint.lines smp) = none := rr_umode_taken_none_tlb hMie0 hSoft0 hMsip0 hOff0 hUlt0
  have hStarts0 : mt0.clint.starts smp = true := by unfold ClintState.starts; rw [hHalt0, hTaken0]; rfl
  let m0 : Stage3TlbState := { base := { mt0.clint.irq.base with mcycle := mt0.clint.irq.base.mcycle + 1 }, tlb := mt0.tlb, tlbHits := mt0.tlbHits }
  have hFind : (if isMut then [rrEAD, rrEA0] else []).find? (hwTlbMatches rrCfgUntagged (satpAsid SATP_DOMB) 0x4000#64) = none := by
    cases isMut <;> decide
  have hTr0 : translateStage3Tlb rrCfgUntagged m0 mt0.clint.irq.base.pc 4 .exec =
      (.ok DOMB_CODE_BASE, { m0 with base := { m0.base with mmuWalks := m0.base.mmuWalks + 1 }, tlb := rrEB0 :: (if isMut then [rrEAD, rrEA0] else []) }) := by
    rw [hPc0]; unfold translateStage3Tlb
    have hP0 : (m0.base.privMode == PRIV_M || satpMode m0.base.satp == SATP_MODE_BARE) = false := by
      change (mt0.clint.irq.base.privMode == PRIV_M || satpMode mt0.clint.irq.base.satp == SATP_MODE_BARE) = false
      rw [hPriv0, hSatp0]; decide
    have hSv0 : (satpMode m0.base.satp != SATP_MODE_SV39) = false := by
      change (satpMode mt0.clint.irq.base.satp != SATP_MODE_SV39) = false; rw [hSatp0]; decide
    have hWalk0 : sv39WalkStage3 m0.base 0x4000#64 .exec = .ok PTE_DOMB_CODE DOMB_CODE_BASE 0 := by
      rw [sv39WalkStage3_eq_ref (d := .B) (st := m0.base) hPriv0 hSatp0 hMs0 hPmp0 hPt0 (by decide) (by decide) (by decide)]
      exact rrRefUser_walk_pmp_neg.2.2.2.2.2.2.2.2.1
    have hPmp0Ok : pmpGate m0.base 0x4000#64 DOMB_CODE_BASE 4 .exec = .ok DOMB_CODE_BASE := by
      rw [pmpGate_eq_ref (d := .B) (st := m0.base) hPriv0 hSatp0 hPmp0]; exact rrRefUser_walk_pmp_neg.2.2.2.2.2.2.2.2.2.1
    rw [hP0, hSv0, show (!isCanonicalSv39 0x4000#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hT0 : m0.tlb = if isMut then [rrEAD, rrEA0] else [] := hTlb0
    have hS0 : m0.base.satp = SATP_DOMB := hSatp0
    rw [hT0, hS0, hFind]; dsimp only; rw [hWalk0]; dsimp only; rw [hPmp0Ok]; rfl
  have hDec0 : decodeStage3 (encLui 5#5 3#20) = .base (.lui 5#5 3#20) := by decide
  have hCa0 : clintAccessTlb rrCfgUntagged mt0 = none := by
    unfold clintAccessTlb; dsimp only
    change (let (fRes, mFetch) := translateStage3Tlb rrCfgUntagged m0 mt0.clint.irq.base.pc 4 .exec; _) = none
    rw [hTr0]; dsimp only; rw [show (!inDramRange DOMB_CODE_BASE 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (match dataAccessOf mt0.clint.irq.base (decodeStage3 (readU32 mt0.clint.irq.base.mem DOMB_CODE_BASE)) with | _ => _) = none
    rw [hW0, hDec0]; rfl
  unfold stepClintTlb; rw [hStarts0, hCa0]; simp only [↓reduceIte]
  have hIrq0 : stepIrqTlb rrCfgUntagged (mt0.clint.lines smp) mt0 =
      let next := stepStage3Tlb rrCfgUntagged mt0.toStage3Tlb
      { clint := { mt0.clint with irq := { mt0.clint.irq with base := next.base } }
      , tlb := next.tlb, tlbHits := next.tlbHits } := by
    unfold stepIrqTlb; rw [hHalt0, hTaken0]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [rr_umode_irqAccessTlb_none rrCfgUntagged mt0.toStage3Tlb hPriv0]
  have hStep0 : stepStage3Tlb rrCfgUntagged mt0.toStage3Tlb =
      { base := { (writeReg3 { m0.base with mmuWalks := m0.base.mmuWalks + 1 } 5#5 0x3000#64) with pc := 0x4004#64 },
        tlb := rrEB0 :: (if isMut then [rrEAD, rrEA0] else []), tlbHits := mt0.tlbHits } := by
    unfold stepStage3Tlb ClintTlbState.toStage3Tlb
    have hStop0 : mt0.clint.irq.base.stopped = false := by unfold Stage3State.stopped; exact hHalt0
    rw [hStop0]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (let (fRes, mFetch) := translateStage3Tlb rrCfgUntagged m0 mt0.clint.irq.base.pc 4 .exec; _) = _
    rw [hTr0]; dsimp only; rw [show (!inDramRange DOMB_CODE_BASE 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (let word := readU32 mt0.clint.irq.base.mem DOMB_CODE_BASE; _) = _
    rw [hW0, hDec0]; dsimp only [s3ExecBody]
    rw [show mt0.clint.irq.base.pc + 4#64 = 0x4004#64 by rw [hPc0]; decide,
        show BitVec.signExtend 64 ((3#20) ++ 0#12) = 0x3000#64 by decide]
  rw [hIrq0, hStep0]

private theorem rr_negSwitch_domB_step1_res (smp : Sample) (mt1 : ClintTlbState) (isMut : Bool) (val : BitVec 64)
    (hPriv1 : mt1.clint.irq.base.privMode = PRIV_U) (hHalt1 : mt1.clint.irq.base.halted = false)
    (hPc1 : mt1.clint.irq.base.pc = 0x4004#64) (hSatp1 : mt1.clint.irq.base.satp = SATP_DOMB)
    (hMs1 : mt1.clint.irq.base.mstatus = 0x0000000A00000080#64) (hPmp1 : stage3PmpActive mt1.clint.irq.base)
    (hPt1 : ∀ a, inPtPages a = true → mt1.clint.irq.base.mem a = cleanPtMem a)
    (hT0_1 : mt1.clint.irq.base.regs 5#5 = 0x3000#64) (hA1_1 : mt1.clint.irq.base.regs 11#5 = 0#64)
    (hMie1 : mt1.clint.irq.mie = 128#64) (hSoft1 : mt1.clint.irq.soft = 0#64)
    (hMsip1 : mt1.clint.msip = 0#1) (hOff1 : mt1.clint.offset = 0#64)
    (hUlt1 : BitVec.ult smp.tick mt1.clint.mtimecmp = true)
    (hW1 : readU32 mt1.clint.irq.base.mem (DOMB_CODE_BASE + 4#64) = encLd 11#5 5#5 0#12)
    (hDA : readU64 mt1.clint.irq.base.mem DOMA_DATA_BASE = val)
    (hTlb1 : mt1.tlb = rrEB0 :: (if isMut then [rrEAD, rrEA0] else [])) :
    let mt2 := stepClintTlb rrCfgUntagged smp mt1
    (isMut = true → RRRunningTlb .B mt2 ∧ mt2.tlbHits > 0 ∧
      mt2.clint.irq.base.mem = mt1.clint.irq.base.mem ∧ mt2.clint.irq.base.regs 11#5 = val) ∧
    (isMut = false → mt2.clint.irq.base.mcause = CAUSE_LOAD_PAGE_FAULT ∧
      mt2.clint.irq.base.mtval = 0x3000#64 ∧ mt2.clint.irq.base.regs 11#5 = 0#64) := by
  dsimp only
  have hTaken1 : mt1.clint.irq.taken (mt1.clint.lines smp) = none := rr_umode_taken_none_tlb hMie1 hSoft1 hMsip1 hOff1 hUlt1
  have hStarts1 : mt1.clint.starts smp = true := by unfold ClintState.starts; rw [hHalt1, hTaken1]; rfl
  let m1_0 : Stage3TlbState := { base := { mt1.clint.irq.base with mcycle := mt1.clint.irq.base.mcycle + 1 }, tlb := mt1.tlb, tlbHits := mt1.tlbHits }
  have hTr1 : translateStage3Tlb rrCfgUntagged m1_0 mt1.clint.irq.base.pc 4 .exec =
      (.ok (DOMB_CODE_BASE + 4#64), { m1_0 with tlbHits := m1_0.tlbHits + 1 }) := by
    rw [hPc1]; unfold translateStage3Tlb
    have hP1 : (m1_0.base.privMode == PRIV_M || satpMode m1_0.base.satp == SATP_MODE_BARE) = false := by
      change (mt1.clint.irq.base.privMode == PRIV_M || satpMode mt1.clint.irq.base.satp == SATP_MODE_BARE) = false
      rw [hPriv1, hSatp1]; decide
    have hSv1 : (satpMode m1_0.base.satp != SATP_MODE_SV39) = false := by
      change (satpMode mt1.clint.irq.base.satp != SATP_MODE_SV39) = false; rw [hSatp1]; decide
    have hAllow1 : (!pteAllowsHw m1_0.base.privMode m1_0.base.mstatus rrEB0.pte .exec) = false := by
      change (!pteAllowsHw mt1.clint.irq.base.privMode mt1.clint.irq.base.mstatus PTE_DOMB_CODE .exec) = false
      rw [hPriv1, hMs1]; decide
    have hPmp1Ok : pmpGate m1_0.base 0x4004#64 (DOMB_CODE_BASE + 4#64) 4 .exec = .ok (DOMB_CODE_BASE + 4#64) := by
      rw [pmpGate_eq_ref (d := .B) (st := m1_0.base) hPriv1 hSatp1 hPmp1]; exact rrRefUser_walk_pmp_neg.2.2.2.2.2.2.2.2.2.2.1
    rw [hP1, hSv1, show (!isCanonicalSv39 0x4004#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hT1 : m1_0.tlb = rrEB0 :: (if isMut then [rrEAD, rrEA0] else []) := hTlb1
    have hS1 : m1_0.base.satp = SATP_DOMB := hSatp1
    rw [hT1, hS1]; dsimp only [List.find?]
    rw [show hwTlbMatches rrCfgUntagged (satpAsid SATP_DOMB) 0x4004#64 rrEB0 = true by decide]; dsimp only
    rw [hAllow1]; simp only [Bool.false_eq_true, ↓reduceIte,
      show leafPaOfLevel rrEB0.pte 0x4004#64 rrEB0.level = DOMB_CODE_BASE + 4#64 by decide, hPmp1Ok]
  have hDec1 : decodeStage3 (encLd 11#5 5#5 0#12) = .base (.ld 11#5 5#5 0#12) := by decide
  let mF1 : Stage3TlbState := { m1_0 with tlbHits := m1_0.tlbHits + 1 }
  have hDv1 : mF1.base.dataView = mF1.base := by
    unfold Stage3State.dataView effectivePriv
    have hC : (mF1.base.privMode == PRIV_M && mF1.base.mstatus.getLsbD 17) = false := by
      change (mt1.clint.irq.base.privMode == PRIV_M && _) = false; rw [hPriv1]; rfl
    rw [hC]; rfl
  have hDataVa : readReg3 mt1.clint.irq.base 5#5 + BitVec.signExtend 64 0#12 = 0x3000#64 := by
    change mt1.clint.irq.base.regs 5#5 + _ = _; rw [hT0_1]; decide
  cases isMut with
  | true =>
    have hTd : translateDataTlb rrCfgUntagged mF1 0x3000#64 8 .read =
        (.ok DOMA_DATA_BASE, { mF1 with tlbHits := mF1.tlbHits + 1 }) := by
      unfold translateDataTlb; rw [hDv1]; dsimp only; unfold translateStage3Tlb
      have hP : (mF1.base.privMode == PRIV_M || satpMode mF1.base.satp == SATP_MODE_BARE) = false := by
        change (mt1.clint.irq.base.privMode == PRIV_M || satpMode mt1.clint.irq.base.satp == SATP_MODE_BARE) = false
        rw [hPriv1, hSatp1]; decide
      have hSv : (satpMode mF1.base.satp != SATP_MODE_SV39) = false := by
        change (satpMode mt1.clint.irq.base.satp != SATP_MODE_SV39) = false; rw [hSatp1]; decide
      rw [hP, hSv, show (!isCanonicalSv39 0x3000#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hTlbF : mF1.tlb = [rrEB0, rrEAD, rrEA0] := hTlb1
      have hSatpF : mF1.base.satp = SATP_DOMB := hSatp1
      rw [hTlbF, hSatpF]
      rw [show [rrEB0, rrEAD, rrEA0].find? (hwTlbMatches rrCfgUntagged (satpAsid SATP_DOMB) 0x3000#64) = some rrEAD by decide]
      dsimp only
      have hAl : (!pteAllowsHw mF1.base.privMode mF1.base.mstatus rrEAD.pte .read) = false := by
        change (!pteAllowsHw mt1.clint.irq.base.privMode mt1.clint.irq.base.mstatus PTE_DOMA_DATA .read) = false
        rw [hPriv1, hMs1]; decide
      have hPg : pmpGate mF1.base 0x3000#64 DOMA_DATA_BASE 8 .read = .ok DOMA_DATA_BASE := by
        rw [pmpGate_eq_ref (d := .B) (st := mF1.base) hPriv1 hSatp1 hPmp1]; exact rrRefUser_walk_pmp_neg.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hAl]; simp only [Bool.false_eq_true, ↓reduceIte,
        show leafPaOfLevel rrEAD.pte 0x3000#64 rrEAD.level = DOMA_DATA_BASE by decide, hPg]
    have hCa1 : clintAccessTlb rrCfgUntagged mt1 = none := by
      unfold clintAccessTlb; dsimp only
      change (let (fRes, mFetch) := translateStage3Tlb rrCfgUntagged m1_0 mt1.clint.irq.base.pc 4 .exec; _) = none
      rw [hTr1]; dsimp only; rw [show (!inDramRange (DOMB_CODE_BASE + 4#64) 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (match dataAccessOf mt1.clint.irq.base (decodeStage3 (readU32 mt1.clint.irq.base.mem (DOMB_CODE_BASE + 4#64))) with | _ => _) = none
      rw [hW1, hDec1]; dsimp only [dataAccessOf]
      change (let (dRes, mData) := translateDataTlb rrCfgUntagged mF1 (readReg3 mt1.clint.irq.base 5#5 + BitVec.signExtend 64 0#12) 8 .read; _) = none
      rw [hDataVa, hTd]; dsimp only; rw [show clintAt DOMA_DATA_BASE 8 = none by decide]; rfl
    have hStep1 : stepClintTlb rrCfgUntagged smp mt1 =
        { clint := { mt1.clint with irq := { mt1.clint.irq with base :=
            { writeReg3 mF1.base 11#5 val with pc := 0x4008#64 } } }
        , tlb := mF1.tlb, tlbHits := mF1.tlbHits + 1 } := by
      unfold stepClintTlb; rw [hStarts1, hCa1]; simp only [↓reduceIte]
      have hIrq1 : stepIrqTlb rrCfgUntagged (mt1.clint.lines smp) mt1 =
          let next := stepStage3Tlb rrCfgUntagged mt1.toStage3Tlb
          { clint := { mt1.clint with irq := { mt1.clint.irq with base := next.base } }
          , tlb := next.tlb, tlbHits := next.tlbHits } := by
        unfold stepIrqTlb; rw [hHalt1, hTaken1]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [rr_umode_irqAccessTlb_none rrCfgUntagged mt1.toStage3Tlb hPriv1]
      have hS1 : stepStage3Tlb rrCfgUntagged mt1.toStage3Tlb =
          { base := { writeReg3 mF1.base 11#5 val with pc := 0x4008#64 }, tlb := mF1.tlb, tlbHits := mF1.tlbHits + 1 } := by
        unfold stepStage3Tlb ClintTlbState.toStage3Tlb
        have hStop1 : mt1.clint.irq.base.stopped = false := by unfold Stage3State.stopped; exact hHalt1
        rw [hStop1]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (let (fRes, mFetch) := translateStage3Tlb rrCfgUntagged m1_0 mt1.clint.irq.base.pc 4 .exec; _) = _
        rw [hTr1]; dsimp only; rw [show (!inDramRange (DOMB_CODE_BASE + 4#64) 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (let word := readU32 mt1.clint.irq.base.mem (DOMB_CODE_BASE + 4#64); _) = _
        rw [hW1, hDec1]; dsimp only; unfold doLoad3Tlb
        have hVa1 : readReg3 mF1.base 5#5 + BitVec.signExtend 64 0#12 = 0x3000#64 := hDataVa
        rw [hVa1, hTd]; dsimp only; rw [show inDramRange DOMA_DATA_BASE 8 = true by decide]; simp only [↓reduceIte]
        have hRd : readU64 mF1.base.mem DOMA_DATA_BASE = val := hDA
        rw [hRd, show mt1.clint.irq.base.pc + 4#64 = 0x4008#64 by rw [hPc1]; decide]
      rw [hIrq1, hS1]
    rw [hStep1]
    have hWf := writeReg3_fields mF1.base 11#5 val
    exact ⟨fun _ => ⟨⟨hWf.1.trans hPriv1, hWf.2.2.2.1.trans hSatp1⟩, Nat.succ_pos _,
        hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        by simp only [writeReg3, show (11#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]⟩,
      fun h => by cases h⟩
  | false =>
    have hTd : translateDataTlb rrCfgUntagged mF1 0x3000#64 8 .read =
        (.pageFault, { mF1 with base := { mF1.base with mmuWalks := mF1.base.mmuWalks + 1 } }) := by
      unfold translateDataTlb; rw [hDv1]; dsimp only; unfold translateStage3Tlb
      have hP : (mF1.base.privMode == PRIV_M || satpMode mF1.base.satp == SATP_MODE_BARE) = false := by
        change (mt1.clint.irq.base.privMode == PRIV_M || satpMode mt1.clint.irq.base.satp == SATP_MODE_BARE) = false
        rw [hPriv1, hSatp1]; decide
      have hSv : (satpMode mF1.base.satp != SATP_MODE_SV39) = false := by
        change (satpMode mt1.clint.irq.base.satp != SATP_MODE_SV39) = false; rw [hSatp1]; decide
      rw [hP, hSv, show (!isCanonicalSv39 0x3000#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hTlbF : mF1.tlb = [rrEB0] := hTlb1
      have hSatpF : mF1.base.satp = SATP_DOMB := hSatp1
      rw [hTlbF, hSatpF]
      rw [show [rrEB0].find? (hwTlbMatches rrCfgUntagged (satpAsid SATP_DOMB) 0x3000#64) = none by decide]
      dsimp only
      have hW : sv39WalkStage3 mF1.base 0x3000#64 .read = .pageFault := by
        rw [sv39WalkStage3_eq_ref (d := .B) (st := mF1.base) hPriv1 hSatp1 hMs1 hPmp1 hPt1 (by decide) (by decide) (by decide)]
        exact rrRefUser_walk_pmp_neg.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hW]
    have hCa1 : clintAccessTlb rrCfgUntagged mt1 = none := by
      unfold clintAccessTlb; dsimp only
      change (let (fRes, mFetch) := translateStage3Tlb rrCfgUntagged m1_0 mt1.clint.irq.base.pc 4 .exec; _) = none
      rw [hTr1]; dsimp only; rw [show (!inDramRange (DOMB_CODE_BASE + 4#64) 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (match dataAccessOf mt1.clint.irq.base (decodeStage3 (readU32 mt1.clint.irq.base.mem (DOMB_CODE_BASE + 4#64))) with | _ => _) = none
      rw [hW1, hDec1]; dsimp only [dataAccessOf]
      change (let (dRes, mData) := translateDataTlb rrCfgUntagged mF1 (readReg3 mt1.clint.irq.base 5#5 + BitVec.signExtend 64 0#12) 8 .read; _) = none
      rw [hDataVa, hTd]
    have hStep1 : stepClintTlb rrCfgUntagged smp mt1 =
        { clint := { mt1.clint with irq := { mt1.clint.irq with base :=
            (trap3 { mF1.base with mmuWalks := mF1.base.mmuWalks + 1 } CAUSE_LOAD_PAGE_FAULT 0x3000#64) } },
          tlb := mF1.tlb, tlbHits := mF1.tlbHits } := by
      unfold stepClintTlb; rw [hStarts1, hCa1]; simp only [↓reduceIte]
      have hIrq1 : stepIrqTlb rrCfgUntagged (mt1.clint.lines smp) mt1 =
          let next := stepStage3Tlb rrCfgUntagged mt1.toStage3Tlb
          { clint := { mt1.clint with irq := { mt1.clint.irq with base := next.base } },
            tlb := next.tlb, tlbHits := next.tlbHits } := by
        unfold stepIrqTlb; rw [hHalt1, hTaken1]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [rr_umode_irqAccessTlb_none rrCfgUntagged mt1.toStage3Tlb hPriv1]
      have hS1 : stepStage3Tlb rrCfgUntagged mt1.toStage3Tlb =
          { base := (trap3 { mF1.base with mmuWalks := mF1.base.mmuWalks + 1 } CAUSE_LOAD_PAGE_FAULT 0x3000#64),
            tlb := mF1.tlb, tlbHits := mF1.tlbHits } := by
        unfold stepStage3Tlb ClintTlbState.toStage3Tlb
        have hStop1 : mt1.clint.irq.base.stopped = false := by unfold Stage3State.stopped; exact hHalt1
        rw [hStop1]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (let (fRes, mFetch) := translateStage3Tlb rrCfgUntagged m1_0 mt1.clint.irq.base.pc 4 .exec; _) = _
        rw [hTr1]; dsimp only; rw [show (!inDramRange (DOMB_CODE_BASE + 4#64) 4) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (let word := readU32 mt1.clint.irq.base.mem (DOMB_CODE_BASE + 4#64); _) = _
        rw [hW1, hDec1]; dsimp only; unfold doLoad3Tlb
        have hVa1 : readReg3 mF1.base 5#5 + BitVec.signExtend 64 0#12 = 0x3000#64 := hDataVa
        rw [hVa1, hTd]
      rw [hIrq1, hS1]
    rw [hStep1]
    exact ⟨fun h => absurd h (by decide), fun _ => by
      dsimp only; unfold trap3; split <;> exact ⟨rfl, rfl, hA1_1⟩⟩

private theorem rr_negSwitch_run_one (memMut memOk : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (val : BitVec 64)
    (hS : ValidSchedule smps) (hRomOk : RRRomLoaded memOk) (hMemEq : MemEqModWord 252 memMut memOk)
    (hA0 : readU32 memOk DOMA_CODE_BASE = encLui 5#5 3#20)
    (hA1 : readU32 memOk (DOMA_CODE_BASE + 4#64) = encLd 10#5 5#5 0#12)
    (hA2 : readU32 memOk (DOMA_CODE_BASE + 8#64) = encAddi 17#5 0#5 5#12)
    (hA3 : readU32 memOk (DOMA_CODE_BASE + 12#64) = encEcall)
    (hB0 : readU32 memOk DOMB_CODE_BASE = encLui 5#5 3#20)
    (hB1 : readU32 memOk (DOMB_CODE_BASE + 4#64) = encLd 11#5 5#5 0#12)
    (hDA : readU64 memOk DOMA_DATA_BASE = val)
    (k0 : Nat) (hk0Eq : k0 = RR_BOOT_STEPS) :
    let mOkTrap := afterClint (k0 + 4) memOk r0 smps
    RRTrapState .A mOkTrap ∧
    (∃ n, 0 < n ∧ n ≤ 132 ∧ RROutcome .A mOkTrap n (fun i => smps (k0 + 4 + i)) (.switchOther true) ∧
      (let kObs := k0 + 4 + n + 2
       let sMut := afterClintTlb rrCfgUntagged kObs memMut r0 smps []
       RRRunningTlb .B sMut ∧ sMut.tlbHits > 0 ∧
       readU64 sMut.clint.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧
       sMut.clint.irq.base.regs 11#5 = val ∧
       (afterClint kObs memMut r0 smps).irq.base.mcause = CAUSE_LOAD_PAGE_FAULT ∧
       (afterClint kObs memMut r0 smps).irq.base.mtval = 0x3000#64 ∧
       (afterClint kObs memMut r0 smps).irq.base.regs 11#5 = 0#64 ∧
       (afterClintTlb rrCfgUntagged kObs memOk r0 smps []).clint.irq.base.mcause = CAUSE_LOAD_PAGE_FAULT ∧
       (afterClintTlb rrCfgUntagged kObs memOk r0 smps []).clint.irq.base.mtval = 0x3000#64 ∧
       (afterClintTlb rrCfgUntagged kObs memOk r0 smps []).clint.irq.base.regs 11#5 = 0#64)) ∧
    (mOkTrap = { (afterClint k0 memOk r0 smps) with irq := { (afterClint k0 memOk r0 smps).irq with base :=
        { (afterClint k0 memOk r0 smps).irq.base with
            pc := RR_TRAP_HANDLER_PC, regs := negSwitchDomARegs val,
            mcycle := (afterClint k0 memOk r0 smps).irq.base.mcycle + 4,
            mmuWalks := mOkTrap.irq.base.mmuWalks,
            mepc := 0x200C#64, mcause := CAUSE_ECALL_U, mtval := 0#64,
            aux := { (afterClint k0 memOk r0 smps).irq.base.aux with instretOff := (afterClint k0 memOk r0 smps).irq.base.aux.instretOff - 1#64 },
            privMode := PRIV_M, mstatus := 0x0000000A00000000#64 } } }) := by
  dsimp only
  have hk0Val : k0 = 9546 := hk0Eq
  have hb := rr_boot_userA memOk hRomOk r0 smps
  rw [← hk0Eq] at hb
  have hSim := rr_boot_mut_sim rrCfgUntagged (wIdx := 252) (.inr rfl) hMemEq hRomOk r0 smps []
  have hBootOk := roundRobinTlb_boot_refines rrCfgUntagged memOk hRomOk r0 smps []
  rw [← hk0Eq] at hSim hBootOk
  obtain ⟨mOk0, hmOk0⟩ : ∃ x, x = afterClint k0 memOk r0 smps := ⟨_, rfl⟩
  obtain ⟨mMut0, hmMut0⟩ : ∃ x, x = afterClint k0 memMut r0 smps := ⟨_, rfl⟩
  obtain ⟨mtMut0, hmtMut0⟩ : ∃ x, x = afterClintTlb rrCfgUntagged k0 memMut r0 smps [] := ⟨_, rfl⟩
  obtain ⟨mtOk0, hmtOk0⟩ : ∃ x, x = afterClintTlb rrCfgUntagged k0 memOk r0 smps [] := ⟨_, rfl⟩
  have hBootOk0 := hBootOk.1 k0 (Nat.le_refl _)
  have hBootOkTlb := hBootOk.2
  rw [← hmOk0] at hb hSim hBootOk0
  rw [← hmMut0, ← hmtMut0] at hSim
  rw [← hmtOk0] at hBootOk0 hBootOkTlb
  have hMutW := clintEqModWord_with hSim.1
  have hMutT := clintArchEq_with (clintArchEq_symm hSim.2.1)
  have hBootOkEq := clintArchEq_with (clintArchEq_symm hBootOk0)
  have hMutTlb0 : mtMut0.tlb = [] := hSim.2.2.2 rfl
  have hUltA : ∀ j, j < 4 → BitVec.ult (smps (k0 + j)).tick ((smps RR_BOOT_ARM_STEP).tick + RR_QUANTUM) = true := fun j hj =>
    rr_validSchedule_fresh hS (by unfold RR_BOOT_ARM_STEP; omega) (by unfold RR_BOOT_ARM_STEP; omega) (by omega)
  have hMemPostOk : ∀ a, inRRBootWritable a = false → mOk0.irq.base.mem a = memOk a := by
    rw [hmOk0]; exact hb.2.2.2.2.2.2.2.2.2.2 k0 (Nat.le_refl _)
  have hW0_ok : readU32 mOk0.irq.base.mem DOMA_CODE_BASE = encLui 5#5 3#20 := by
    refine (readU32_congr_rr fun j hj => hMemPostOk _ ?_).trans hA0
    have hK : ∀ jj : Fin 4, inRRBootWritable (DOMA_CODE_BASE + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hW1_ok : readU32 mOk0.irq.base.mem (DOMA_CODE_BASE + 4#64) = encLd 10#5 5#5 0#12 := by
    refine (readU32_congr_rr fun j hj => hMemPostOk _ ?_).trans hA1
    have hK : ∀ jj : Fin 4, inRRBootWritable (DOMA_CODE_BASE + 4#64 + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hW2_ok : readU32 mOk0.irq.base.mem (DOMA_CODE_BASE + 8#64) = encAddi 17#5 0#5 5#12 := by
    refine (readU32_congr_rr fun j hj => hMemPostOk _ ?_).trans hA2
    have hK : ∀ jj : Fin 4, inRRBootWritable (DOMA_CODE_BASE + 8#64 + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hW3_ok : readU32 mOk0.irq.base.mem (DOMA_CODE_BASE + 12#64) = encEcall := by
    refine (readU32_congr_rr fun j hj => hMemPostOk _ ?_).trans hA3
    have hK : ∀ jj : Fin 4, inRRBootWritable (DOMA_CODE_BASE + 12#64 + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hB0_ok : readU32 mOk0.irq.base.mem DOMB_CODE_BASE = encLui 5#5 3#20 := by
    refine (readU32_congr_rr fun j hj => hMemPostOk _ ?_).trans hB0
    have hK : ∀ jj : Fin 4, inRRBootWritable (DOMB_CODE_BASE + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hB1_ok : readU32 mOk0.irq.base.mem (DOMB_CODE_BASE + 4#64) = encLd 11#5 5#5 0#12 := by
    refine (readU32_congr_rr fun j hj => hMemPostOk _ ?_).trans hB1
    have hK : ∀ jj : Fin 4, inRRBootWritable (DOMB_CODE_BASE + 4#64 + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hDA_ok : readU64 mOk0.irq.base.mem DOMA_DATA_BASE = val := by
    refine (readU64_congr_rr fun j hj => hMemPostOk _ ?_).trans hDA
    have hK : ∀ jj : Fin 8, inRRBootWritable (DOMA_DATA_BASE + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hMut0_pt : ∀ a, inPtPages a = true → mtMut0.clint.irq.base.mem a = cleanPtMem a := by
    intro a ha; rw [clintArchEq_mem hSim.2.1]
    refine (memEqModWord_outside_rom (by decide) hSim.1.1 (.inr ?_)).trans (hb.1.pt a ha)
    unfold inPtPages at ha; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha; omega
  have hMut0_w : ∀ addr, 0x80001000 ≤ addr.toNat → addr.toNat + 4 < 2 ^ 64 →
      readU32 mtMut0.clint.irq.base.mem addr = readU32 mOk0.irq.base.mem addr := fun addr h1 h2 => by
    rw [clintArchEq_mem hSim.2.1]
    refine readU32_congr_rr fun j hj => memEqModWord_outside_rom (by decide) hSim.1.1 (.inr ?_)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hMut0_da : readU64 mtMut0.clint.irq.base.mem DOMA_DATA_BASE = val := by
    rw [clintArchEq_mem hSim.2.1]; exact (memEqModWord_readU64_ge (by decide) hSim.1.1 (by decide) (by decide)).trans hDA_ok
  -- Domain A 4 steps on intact (`mtOk0`, `mOk0`) and mutant (`mtMut0`, `mMut0`)
  obtain ⟨hOk4Eq, hOk4Arch, hOkP1, hOkP2, hOkP3⟩ := rr_negSwitch_domA_4steps (fun j => smps (k0 + j)) mtOk0 mOk0 val
    hBootOk0 hBootOkTlb (by rw [hBootOkEq]; exact hb.1.priv) (by rw [hBootOkEq]; exact hb.1.running.1)
    (by rw [hBootOkEq]; exact hb.2.1) (by intro r; rw [hBootOkEq]; exact hb.2.2.1 r)
    (by rw [hBootOkEq]; exact hb.1.satp) (by rw [hBootOkEq]; exact hb.1.mstatus)
    (by rw [hBootOkEq]; exact hb.1.mtvec) (by rw [hBootOkEq]; exact hb.1.pmp)
    (by rw [hBootOkEq]; exact hb.1.pt) (by rw [hBootOkEq]; exact hb.1.mie) (by rw [hBootOkEq]; exact hb.1.soft)
    (by rw [hBootOkEq]; exact hb.1.msip) (by rw [hBootOkEq]; exact hb.1.offset)
    (by rw [hBootOkEq, hb.2.2.2.2.2.2.2.2.1]; exact hUltA 0 (by decide))
    (by rw [hBootOkEq, hb.2.2.2.2.2.2.2.2.1]; exact hUltA 1 (by decide))
    (by rw [hBootOkEq, hb.2.2.2.2.2.2.2.2.1]; exact hUltA 2 (by decide))
    (by rw [hBootOkEq, hb.2.2.2.2.2.2.2.2.1]; exact hUltA 3 (by decide))
    (by rw [hBootOkEq]; exact hW0_ok) (by rw [hBootOkEq]; exact hW1_ok)
    (by rw [hBootOkEq]; exact hW2_ok) (by rw [hBootOkEq]; exact hW3_ok) (by rw [hBootOkEq]; exact hDA_ok)
  obtain ⟨hMut4Eq, hMut4Arch, _, _, _⟩ := rr_negSwitch_domA_4steps (fun j => smps (k0 + j)) mtMut0 mMut0 val
    hSim.2.1 hMutTlb0 (by rw [hMutT, hMutW]; exact hb.1.priv) (by rw [hMutT, hMutW]; exact hb.1.running.1)
    (by rw [hMutT, hMutW]; exact hb.2.1) (by intro r; rw [hMutT, hMutW]; exact hb.2.2.1 r)
    (by rw [hMutT, hMutW]; exact hb.1.satp) (by rw [hMutT, hMutW]; exact hb.1.mstatus)
    (by rw [hMutT, hMutW]; exact hb.1.mtvec) (by rw [hMutT, hMutW]; exact hb.1.pmp)
    hMut0_pt (by rw [hMutT, hMutW]; exact hb.1.mie) (by rw [hMutT, hMutW]; exact hb.1.soft)
    (by rw [hMutT, hMutW]; exact hb.1.msip) (by rw [hMutT, hMutW]; exact hb.1.offset)
    (by rw [hMutT, hMutW, hb.2.2.2.2.2.2.2.2.1]; exact hUltA 0 (by decide))
    (by rw [hMutT, hMutW, hb.2.2.2.2.2.2.2.2.1]; exact hUltA 1 (by decide))
    (by rw [hMutT, hMutW, hb.2.2.2.2.2.2.2.2.1]; exact hUltA 2 (by decide))
    (by rw [hMutT, hMutW, hb.2.2.2.2.2.2.2.2.1]; exact hUltA 3 (by decide))
    ((hMut0_w _ (by decide) (by decide)).trans hW0_ok) ((hMut0_w _ (by decide) (by decide)).trans hW1_ok)
    ((hMut0_w _ (by decide) (by decide)).trans hW2_ok) ((hMut0_w _ (by decide) (by decide)).trans hW3_ok) hMut0_da
  obtain ⟨mOkTrap, hmOkTrap⟩ : ∃ x, x = afterClint (k0 + 4) memOk r0 smps := ⟨_, rfl⟩
  obtain ⟨mMutTrap, hmMutTrap⟩ : ∃ x, x = afterClint (k0 + 4) memMut r0 smps := ⟨_, rfl⟩
  obtain ⟨mtMutTrap, hmtMutTrap⟩ : ∃ x, x = afterClintTlb rrCfgUntagged (k0 + 4) memMut r0 smps [] := ⟨_, rfl⟩
  have hRun4Ok : runClint 4 (fun j => smps (k0 + j)) mOk0 = mOkTrap := by
    rw [hmOk0, hmOkTrap]; unfold afterClint; rw [← runClint_add]
  have hRun4Mut : runClint 4 (fun j => smps (k0 + j)) mMut0 = mMutTrap := by
    rw [hmMut0, hmMutTrap]; unfold afterClint; rw [← runClint_add]
  have hRun4MutT : runClintTlb rrCfgUntagged 4 (fun j => smps (k0 + j)) mtMut0 = mtMutTrap := by
    rw [hmtMut0, hmtMutTrap]; rw [← afterClintTlb_add]
  rw [hRun4Ok] at hOk4Arch; rw [hRun4Mut, hRun4MutT] at hMut4Arch; rw [hRun4MutT] at hMut4Eq
  have hOkTrapForm : mOkTrap = { mOk0 with irq := { mOk0.irq with base :=
      { mOk0.irq.base with
          pc := RR_TRAP_HANDLER_PC, regs := negSwitchDomARegs val,
          mcycle := mOk0.irq.base.mcycle + 4, mmuWalks := mOkTrap.irq.base.mmuWalks,
          mepc := 0x200C#64, mcause := CAUSE_ECALL_U, mtval := 0#64,
          aux := { mOk0.irq.base.aux with instretOff := mOk0.irq.base.aux.instretOff - 1#64 },
          privMode := PRIV_M, mstatus := 0x0000000A00000000#64 } } } := by
    have hW := clintArchEq_with hOk4Arch; rw [hOk4Eq, hBootOkEq] at hW; exact hW
  have hMutTrapForm : mMutTrap = { mMut0 with irq := { mMut0.irq with base :=
      { mMut0.irq.base with
          pc := RR_TRAP_HANDLER_PC, regs := negSwitchDomARegs val,
          mcycle := mMut0.irq.base.mcycle + 4, mmuWalks := mMutTrap.irq.base.mmuWalks,
          mepc := 0x200C#64, mcause := CAUSE_ECALL_U, mtval := 0#64,
          aux := { mMut0.irq.base.aux with instretOff := mMut0.irq.base.aux.instretOff - 1#64 },
          privMode := PRIV_M, mstatus := 0x0000000A00000000#64 } } } := by
    have hW := clintArchEq_with hMut4Arch; rw [hMut4Eq, hMutT] at hW; exact hW
  have hEqMTrap : ClintEqModWord 252 mMutTrap mOkTrap :=
    ⟨by rw [hMutTrapForm, hOkTrapForm]; exact hSim.1.1,
     by rw [hMutTrapForm, hOkTrapForm, hMutW]; rfl⟩
  -- Wait: let's check `RRTrapState .A mOkTrap`
  have hU1 : RRUserState .A (runClint 1 (fun j => smps (k0 + j)) mOk0) := by
    rcases (rr_stepUser hb.1 (smps k0)).1 with h | h
    · exact h
    · have hp := h.priv; change (runClint 1 (fun j => smps (k0 + j)) mOk0).irq.base.privMode = PRIV_M at hp
      rw [hOkP1] at hp; cases hp
  have hU2 : RRUserState .A (runClint 2 (fun j => smps (k0 + j)) mOk0) := by
    rcases (rr_stepUser hU1 (smps (k0 + 1))).1 with h | h
    · exact h
    · have hp := h.priv; change (runClint 2 (fun j => smps (k0 + j)) mOk0).irq.base.privMode = PRIV_M at hp
      rw [hOkP2] at hp; cases hp
  have hU3 : RRUserState .A (runClint 3 (fun j => smps (k0 + j)) mOk0) := by
    rcases (rr_stepUser hU2 (smps (k0 + 2))).1 with h | h
    · exact h
    · have hp := h.priv; change (runClint 3 (fun j => smps (k0 + j)) mOk0).irq.base.privMode = PRIV_M at hp
      rw [hOkP3] at hp; cases hp
  have htOk : RRTrapState .A mOkTrap := by
    rcases (rr_stepUser hU3 (smps (k0 + 3))).1 with h | h
    · have hp := h.priv; change (runClint 4 (fun j => smps (k0 + j)) mOk0).irq.base.privMode = PRIV_U at hp
      rw [hRun4Ok, hOkTrapForm] at hp; cases hp
    · rw [← hRun4Ok]; exact h
  -- Stage 3: `SYS_EXIT` handler on `mOkTrap`
  obtain ⟨n, kind, ho, hPost, _, hExit, _, _, _, _⟩ := rr_trap_handles htOk (fun i => smps (k0 + 4 + i))
  have hBootVault := rrBootInitMem_vault_sched_ctx memOk
  have hExB0 : readU64 mOkTrap.irq.base.mem (exitedAddr Dom.A.other) = 0#64 := by
    rw [hOkTrapForm, hb.2.2.2.1]; exact hBootVault.2.2.2.2.2.2.2.1
  have hTag0 : readU64 mOkTrap.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
    rw [hOkTrapForm, hb.2.2.2.1]; exact hBootVault.2.2.2.2.1
  have hKind : kind = .switchOther true := by
    have hE := hExit (by rw [hOkTrapForm]) (by rw [hOkTrapForm]; unfold negSwitchDomARegs; simp only [beq_self_eq_true, ↓reduceIte]; rfl)
    rw [hExB0] at hE; simp only [↓reduceIte] at hE; exact hE
  subst hKind
  -- Mutant handler lift (`wIdx = 252`)
  have hInv102 : RRHandlerInv rrCfgUntagged SATP_DOMA [] 102 mOkTrap (mkClintTlbState mOkTrap []) :=
    { idxLo := by decide, idxHi := by decide, priv := htOk.priv, halted := htOk.running.1,
      mstatus := htOk.mstatus, pmp := htOk.pmp, rom := htOk.rom, pc := htOk.pc,
      regs := ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        fun _ => .inl htOk.curDom, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩,
      archEq := rfl, tlbOk := .inl (.inl rfl) }
  obtain ⟨hEqMB, hEqTB, hTlbB⟩ := rr_handler_mut_refines rrCfgUntagged n (fun i => smps (k0 + 4 + i)) (wIdx := 252)
    (.inr rfl) hInv102 (fun h => by cases h) ho.mode hEqMTrap hMut4Arch
  obtain ⟨mOkB, hmOkB⟩ : ∃ x, x = afterClint (k0 + 4 + n) memOk r0 smps := ⟨_, rfl⟩
  obtain ⟨mMutB, hmMutB⟩ : ∃ x, x = afterClint (k0 + 4 + n) memMut r0 smps := ⟨_, rfl⟩
  obtain ⟨mtMutB, hmtMutB⟩ : ∃ x, x = afterClintTlb rrCfgUntagged (k0 + 4 + n) memMut r0 smps [] := ⟨_, rfl⟩
  have hRunOkB : runClint n (fun i => smps (k0 + 4 + i)) mOkTrap = mOkB := by
    rw [hmOkTrap, hmOkB]; unfold afterClint; rw [← runClint_add]
  have hRunMutB : runClint n (fun i => smps (k0 + 4 + i)) mMutTrap = mMutB := by
    rw [hmMutTrap, hmMutB]; unfold afterClint; rw [← runClint_add]
  have hRunMutTB : runClintTlb rrCfgUntagged n (fun i => smps (k0 + 4 + i)) mtMutTrap = mtMutB := by
    rw [hmtMutTrap, hmtMutB, ← afterClintTlb_add]
  rw [hRunOkB, hRunMutB] at hEqMB; rw [hRunMutTB, hRunMutB] at hEqTB; rw [hRunMutTB] at hTlbB
  have hTlbMutB : mtMutB.tlb = [rrEAD, rrEA0] := by rw [hTlbB, hMut4Eq]
  have hPostB := ho.post; dsimp only at hPostB; rw [hRunOkB] at hPostB hPost
  have hUb : RRUserState .B mOkB := hPost.1
  have hPcB : mOkB.irq.base.pc = 0x4000#64 := by
    rw [hPostB.2.2.2.2.2.1, hOkTrapForm, hb.2.2.2.1]
    change legalEpc (ctxPc (rrBootInitMem memOk) .B) = 0x4000#64
    rw [hBootVault.2.2.2.2.2.2.2.2.2.2.1]; decide
  have hA1B : mOkB.irq.base.regs 11#5 = 0#64 := by
    rw [hPostB.2.2.2.2.2.2.1, hOkTrapForm, hb.2.2.2.1, hBootVault.2.2.2.2.2.2.2.2.2.2.2]
  have hCmpB : mOkB.mtimecmp = (smps (k0 + 4 + (n - 39))).tick + RR_QUANTUM := by
    rw [hPostB.2.2.2.2.2.2.2.2.2.2.2, htOk.offset]; simp only [BitVec.add_zero]
  have hUltB0 : BitVec.ult (smps (k0 + 4 + n)).tick mOkB.mtimecmp = true := by
    rw [hCmpB]; have hBnd := ho.bound
    exact rr_validSchedule_fresh hS (by omega) (by omega) (by omega)
  have hUltB1 : BitVec.ult (smps (k0 + 4 + n + 1)).tick mOkB.mtimecmp = true := by
    rw [hCmpB]; have hBnd := ho.bound
    exact rr_validSchedule_fresh hS (by omega) (by omega) (by omega)
  have hOutB : ∀ a, inRRRunWritable .A a = false → mOkB.irq.base.mem a = mOk0.irq.base.mem a := fun a ha => by
    rw [← hRunOkB]; refine (ho.outMem n (Nat.le_refl _) a ha).trans ?_; rw [hOkTrapForm]
  have hB0_B : readU32 mOkB.irq.base.mem DOMB_CODE_BASE = encLui 5#5 3#20 := by
    refine (readU32_congr_rr fun j hj => hOutB _ ?_).trans hB0_ok
    have hK : ∀ jj : Fin 4, inRRRunWritable .A (DOMB_CODE_BASE + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hB1_B : readU32 mOkB.irq.base.mem (DOMB_CODE_BASE + 4#64) = encLd 11#5 5#5 0#12 := by
    refine (readU32_congr_rr fun j hj => hOutB _ ?_).trans hB1_ok
    have hK : ∀ jj : Fin 4, inRRRunWritable .A (DOMB_CODE_BASE + 4#64 + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hDA_B : readU64 mOkB.irq.base.mem DOMA_DATA_BASE = val := by
    refine (readU64_congr_rr fun j hj => hOutB _ ?_).trans hDA_ok
    have hK : ∀ jj : Fin 8, inRRRunWritable .A (DOMA_DATA_BASE + BitVec.ofNat 64 jj.val) = false := by decide +kernel
    exact hK ⟨j, hj⟩
  have hTagB : readU64 mOkB.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
    rw [hPostB.2.2.2.2.1]
    refine (readU64_congr_rr fun j hj => ?_).trans hTag0
    have hD1 : (STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j).toNat < RR_SWITCH_COUNT_ADDR.toNat ∨
        RR_SWITCH_COUNT_ADDR.toNat + 8 ≤ (STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j).toNat := by
      unfold STAGE3_IPC_TAG_ADDR RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hD2 : (STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j).toNat < RR_CUR_DOM_ADDR.toNat ∨
        RR_CUR_DOM_ADDR.toNat + 8 ≤ (STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j).toNat := by
      unfold STAGE3_IPC_TAG_ADDR RR_CUR_DOM_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hD3 : (STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j).toNat < RR_EXITED_A_ADDR.toNat ∨
        RR_EXITED_A_ADDR.toNat + 8 ≤ (STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j).toNat := by
      unfold STAGE3_IPC_TAG_ADDR RR_EXITED_A_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hCtx : inCtx .A (STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j) = false := by
      have hK : ∀ jj : Fin 8, inCtx .A (STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 jj.val) = false := by decide +kernel
      exact hK ⟨j, hj⟩
    rw [rr_writeU64_disj hD1 (by decide), rr_writeU64_disj hD2 (by decide)]
    simp only [↓reduceIte]
    rw [rr_writeU64_disj hD3 (by decide), writeCtx_outside _ .A _ _ hCtx]
  -- Stage 4: Domain B 2 steps (`kB -> kB + 2`)
  -- (a) Mutant + TLB (`mtMutB` with `tlb = [rrEAD, rrEA0]`)
  have hMutBW := clintEqModWord_with hEqMB
  have hMutBT := clintArchEq_with (clintArchEq_symm hEqTB)
  have hMutB_pt : ∀ a, inPtPages a = true → mtMutB.clint.irq.base.mem a = cleanPtMem a := fun a ha => by
    rw [clintArchEq_mem hEqTB]
    refine (memEqModWord_outside_rom (by decide) hEqMB.1 (.inr ?_)).trans (hUb.pt a ha)
    unfold inPtPages at ha; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha; omega
  have hMutB_b0 : readU32 mtMutB.clint.irq.base.mem DOMB_CODE_BASE = encLui 5#5 3#20 := by
    rw [clintArchEq_mem hEqTB]
    refine (readU32_congr_rr fun j hj => memEqModWord_outside_rom (by decide) hEqMB.1 (.inr ?_)).trans hB0_B
    unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hMutB_b1 : readU32 mtMutB.clint.irq.base.mem (DOMB_CODE_BASE + 4#64) = encLd 11#5 5#5 0#12 := by
    rw [clintArchEq_mem hEqTB]
    refine (readU32_congr_rr fun j hj => memEqModWord_outside_rom (by decide) hEqMB.1 (.inr ?_)).trans hB1_B
    unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hMutB_da : readU64 mtMutB.clint.irq.base.mem DOMA_DATA_BASE = val := by
    rw [clintArchEq_mem hEqTB]; exact (memEqModWord_readU64_ge (by decide) hEqMB.1 (by decide) (by decide)).trans hDA_B
  have hMutB_tag : readU64 mtMutB.clint.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
    rw [clintArchEq_mem hEqTB]; exact (memEqModWord_readU64_ge (by decide) hEqMB.1 (by decide) (by decide)).trans hTagB
  obtain ⟨mtMutB1, hmtMutB1⟩ : ∃ x, x = stepClintTlb rrCfgUntagged (smps (k0 + 4 + n)) mtMutB := ⟨_, rfl⟩
  have hMutBS0 := rr_negSwitch_domB_step0_eq (smps (k0 + 4 + n)) mtMutB true
    (by rw [hMutBT, hMutBW]; exact hUb.priv) (by rw [hMutBT, hMutBW]; exact hUb.running.1)
    (by rw [hMutBT, hMutBW]; exact hPcB) (by rw [hMutBT, hMutBW]; exact hUb.satp)
    (by rw [hMutBT, hMutBW]; exact hUb.mstatus) (by rw [hMutBT, hMutBW]; exact hUb.pmp)
    hMutB_pt (by rw [hMutBT, hMutBW]; exact hUb.mie) (by rw [hMutBT, hMutBW]; exact hUb.soft)
    (by rw [hMutBT, hMutBW]; exact hUb.msip) (by rw [hMutBT, hMutBW]; exact hUb.offset)
    (by rw [hMutBT, hMutBW]; exact hUltB0) hMutB_b0 hTlbMutB
  have hWrB := writeReg3_fields { mtMutB.clint.irq.base with mcycle := mtMutB.clint.irq.base.mcycle + 1, mmuWalks := mtMutB.clint.irq.base.mmuWalks + 1 } 5#5 0x3000#64
  have hMutBS1 := rr_negSwitch_domB_step1_res (smps (k0 + 4 + n + 1)) mtMutB1 true val
    (by rw [hmtMutB1, hMutBS0]; exact hWrB.1.trans (by rw [hMutBT, hMutBW]; exact hUb.priv))
    (by rw [hmtMutB1, hMutBS0]; exact hWrB.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [hMutBT, hMutBW]; exact hUb.running.1))
    (by rw [hmtMutB1, hMutBS0])
    (by rw [hmtMutB1, hMutBS0]; exact hWrB.2.2.2.1.trans (by rw [hMutBT, hMutBW]; exact hUb.satp))
    (by rw [hmtMutB1, hMutBS0]; exact hWrB.2.1.trans (by rw [hMutBT, hMutBW]; exact hUb.mstatus))
    (by rw [hmtMutB1, hMutBS0]; have hP := (by rw [hMutBT, hMutBW]; exact hUb.pmp : stage3PmpActive mtMutB.clint.irq.base)
        exact ⟨hWrB.2.2.2.2.1.trans hP.1, hWrB.2.2.2.2.2.1.trans hP.2.1, hWrB.2.2.2.2.2.2.1.trans hP.2.2.1,
          hWrB.2.2.2.2.2.2.2.1.trans hP.2.2.2.1, hWrB.2.2.2.2.2.2.2.2.1.trans hP.2.2.2.2.1,
          hWrB.2.2.2.2.2.2.2.2.2.1.trans hP.2.2.2.2.2.1, hWrB.2.2.2.2.2.2.2.2.2.2.1.trans hP.2.2.2.2.2.2.1,
          hWrB.2.2.2.2.2.2.2.2.2.2.2.1.trans hP.2.2.2.2.2.2.2.1, hWrB.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hP.2.2.2.2.2.2.2.2⟩)
    (fun a ha => by rw [hmtMutB1, hMutBS0, hWrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hMutB_pt a ha)
    (by rw [hmtMutB1, hMutBS0]; unfold writeReg3; simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true])
    (by rw [hmtMutB1, hMutBS0, writeReg3_other_rr _ 5#5 11#5 _ (by decide), hMutBT, hMutBW]; exact hA1B)
    (by rw [hmtMutB1, hMutBS0, hMutBT, hMutBW]; exact hUb.mie)
    (by rw [hmtMutB1, hMutBS0, hMutBT, hMutBW]; exact hUb.soft)
    (by rw [hmtMutB1, hMutBS0, hMutBT, hMutBW]; exact hUb.msip)
    (by rw [hmtMutB1, hMutBS0, hMutBT, hMutBW]; exact hUb.offset)
    (by rw [hmtMutB1, hMutBS0, hMutBT, hMutBW]; exact hUltB1)
    (by rw [hmtMutB1, hMutBS0, hWrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hMutB_b1)
    (by rw [hmtMutB1, hMutBS0, hWrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hMutB_da)
    (by rw [hmtMutB1, hMutBS0])
  -- (b) Helper for empty-TLB Domain B 2 steps -> faults cleanly on `stepClint` (covers BOTH `mMutB` and `mOkB`!)
  have hFault2 : ∀ (mB : ClintState),
      mB.irq.base.privMode = PRIV_U → mB.irq.base.halted = false → mB.irq.base.pc = 0x4000#64 →
      mB.irq.base.satp = SATP_DOMB → mB.irq.base.mstatus = 0x0000000A00000080#64 →
      stage3PmpActive mB.irq.base → (∀ a, inPtPages a = true → mB.irq.base.mem a = cleanPtMem a) →
      mB.irq.base.regs 11#5 = 0#64 → mB.irq.mie = 128#64 → mB.irq.soft = 0#64 →
      mB.msip = 0#1 → mB.offset = 0#64 →
      BitVec.ult (smps (k0 + 4 + n)).tick mB.mtimecmp = true →
      BitVec.ult (smps (k0 + 4 + n + 1)).tick mB.mtimecmp = true →
      readU32 mB.irq.base.mem DOMB_CODE_BASE = encLui 5#5 3#20 →
      readU32 mB.irq.base.mem (DOMB_CODE_BASE + 4#64) = encLd 11#5 5#5 0#12 →
      readU64 mB.irq.base.mem DOMA_DATA_BASE = val →
      (runClint 2 (fun j => smps (k0 + 4 + n + j)) mB).irq.base.mcause = CAUSE_LOAD_PAGE_FAULT ∧
      (runClint 2 (fun j => smps (k0 + 4 + n + j)) mB).irq.base.mtval = 0x3000#64 ∧
      (runClint 2 (fun j => smps (k0 + 4 + n + j)) mB).irq.base.regs 11#5 = 0#64 := by
    intro mB hP hH hPc hSatp hMs hPmp hPt hA1' hMie hSoft hMsip hOff hU0 hU1 hW0' hW1' hDA'
    let mt0 := mkClintTlbState mB []
    have hCoh0 : tlbCoherent3 rrCfgUntagged mt0.clint.irq.base mt0.tlb := fun _ _ he => by cases he
    obtain ⟨mt1, hmt1⟩ : ∃ x, x = stepClintTlb rrCfgUntagged (smps (k0 + 4 + n)) mt0 := ⟨_, rfl⟩
    have hS0 := rr_negSwitch_domB_step0_eq (smps (k0 + 4 + n)) mt0 false hP hH hPc hSatp hMs hPmp hPt hMie hSoft hMsip hOff hU0 hW0' rfl
    have hWr := writeReg3_fields { mt0.clint.irq.base with mcycle := mt0.clint.irq.base.mcycle + 1, mmuWalks := mt0.clint.irq.base.mmuWalks + 1 } 5#5 0x3000#64
    have hPmp1 : stage3PmpActive mt1.clint.irq.base := by
      rw [hmt1, hS0]; exact ⟨hWr.2.2.2.2.1.trans hPmp.1, hWr.2.2.2.2.2.1.trans hPmp.2.1, hWr.2.2.2.2.2.2.1.trans hPmp.2.2.1,
        hWr.2.2.2.2.2.2.2.1.trans hPmp.2.2.2.1, hWr.2.2.2.2.2.2.2.2.1.trans hPmp.2.2.2.2.1,
        hWr.2.2.2.2.2.2.2.2.2.1.trans hPmp.2.2.2.2.2.1, hWr.2.2.2.2.2.2.2.2.2.2.1.trans hPmp.2.2.2.2.2.2.1,
        hWr.2.2.2.2.2.2.2.2.2.2.2.1.trans hPmp.2.2.2.2.2.2.2.1, hWr.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hPmp.2.2.2.2.2.2.2.2⟩
    obtain ⟨hArch1, hCoh1⟩ := rr_stepClintTlb_coherence_lift rrCfgUntagged .B (smps (k0 + 4 + n)) hCoh0 (clintArchEq_refl mB)
      hSatp hPmp hPt (by rw [hS0]; exact hWr.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (by rw [hS0]; exact hWr.2.2.2.1.trans hSatp) (by rw [← hmt1]; exact hPmp1)
    rw [← hmt1] at hArch1 hCoh1
    have hS1 := (rr_negSwitch_domB_step1_res (smps (k0 + 4 + n + 1)) mt1 false val
      (by rw [hmt1, hS0]; exact hWr.1.trans hP) (by rw [hmt1, hS0]; exact hWr.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hH)
      (by rw [hmt1, hS0]) (by rw [hmt1, hS0]; exact hWr.2.2.2.1.trans hSatp) (by rw [hmt1, hS0]; exact hWr.2.1.trans hMs)
      hPmp1 (fun a ha => by rw [hmt1, hS0, hWr.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hPt a ha)
      (by rw [hmt1, hS0]; unfold writeReg3; simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true])
      (by rw [hmt1, hS0, writeReg3_other_rr _ 5#5 11#5 _ (by decide)]; exact hA1')
      (by rw [hmt1, hS0]; exact hMie) (by rw [hmt1, hS0]; exact hSoft) (by rw [hmt1, hS0]; exact hMsip)
      (by rw [hmt1, hS0]; exact hOff) (by rw [hmt1, hS0]; exact hU1)
      (by rw [hmt1, hS0, hWr.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hW1')
      (by rw [hmt1, hS0, hWr.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hDA') (by rw [hmt1, hS0])).2 rfl
    have hArch2 : ClintArchEqModWalks (stepClintTlb rrCfgUntagged (smps (k0 + 4 + n + 1)) mt1).clint
        (runClint 2 (fun j => smps (k0 + 4 + n + j)) mB) :=
      clintArchEq_trans (stepClintTlb_refines_stepClint_of_coherent rrCfgUntagged (smps (k0 + 4 + n + 1)) mt1 hCoh1)
        (stepClint_archEqModWalks (smps (k0 + 4 + n + 1)) hArch1)
    exact ⟨by rw [← clintArchEq_mcause hArch2]; exact hS1.1,
      by rw [← clintArchEq_mtval hArch2]; exact hS1.2.1,
      by rw [← clintArchEq_regs hArch2]; exact hS1.2.2⟩
  have hFaultMut := hFault2 mMutB (by rw [hMutBW]; exact hUb.priv) (by rw [hMutBW]; exact hUb.running.1)
    (by rw [hMutBW]; exact hPcB) (by rw [hMutBW]; exact hUb.satp) (by rw [hMutBW]; exact hUb.mstatus)
    (by rw [hMutBW]; exact hUb.pmp) (fun a ha => by rw [← clintArchEq_mem hEqTB]; exact hMutB_pt a ha)
    (by rw [hMutBW]; exact hA1B) (by rw [hMutBW]; exact hUb.mie) (by rw [hMutBW]; exact hUb.soft)
    (by rw [hMutBW]; exact hUb.msip) (by rw [hMutBW]; exact hUb.offset)
    (by rw [hMutBW]; exact hUltB0) (by rw [hMutBW]; exact hUltB1)
    (by rw [← clintArchEq_mem hEqTB]; exact hMutB_b0) (by rw [← clintArchEq_mem hEqTB]; exact hMutB_b1)
    (by rw [← clintArchEq_mem hEqTB]; exact hMutB_da)
  have hFaultOk := hFault2 mOkB hUb.priv hUb.running.1 hPcB hUb.satp hUb.mstatus hUb.pmp hUb.pt
    hA1B hUb.mie hUb.soft hUb.msip hUb.offset hUltB0 hUltB1 hB0_B hB1_B hDA_B
  have hRefOkObs := (roundRobinTlb_refines_clint rrCfgUntagged memOk hRomOk r0 smps [] (k0 + 4 + n + 2)).1
  have hAtObsMutT : afterClintTlb rrCfgUntagged (k0 + 4 + n + 2) memMut r0 smps [] =
      stepClintTlb rrCfgUntagged (smps (k0 + 4 + n + 1)) mtMutB1 := by
    rw [hmtMutB1, hmtMutB, afterClintTlb_add]; rfl
  have hAtObsMutM : afterClint (k0 + 4 + n + 2) memMut r0 smps =
      runClint 2 (fun j => smps (k0 + 4 + n + j)) mMutB := by
    rw [hmMutB]; unfold afterClint; rw [runClint_add]
  have hAtObsOkM : afterClint (k0 + 4 + n + 2) memOk r0 smps =
      runClint 2 (fun j => smps (k0 + 4 + n + j)) mOkB := by
    rw [hmOkB]; unfold afterClint; rw [runClint_add]
  obtain ⟨hMB_run, hMB_hits, hMB_mem, hMB_a1⟩ := hMutBS1.1 rfl
  refine ⟨by rw [← hmOkTrap]; exact htOk, ⟨n, ho.pos, ho.bound, by rw [← hmOkTrap]; exact ho, ?_⟩,
    by rw [← hmOk0, ← hmOkTrap]; exact hOkTrapForm⟩
  refine ⟨by rw [hAtObsMutT]; exact hMB_run, by rw [hAtObsMutT]; exact hMB_hits,
    by rw [hAtObsMutT, hMB_mem, hmtMutB1, hMutBS0, hWrB.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hMutB_tag,
    by rw [hAtObsMutT]; exact hMB_a1,
    by rw [hAtObsMutM]; exact hFaultMut.1, by rw [hAtObsMutM]; exact hFaultMut.2.1, by rw [hAtObsMutM]; exact hFaultMut.2.2,
    by rw [clintArchEq_mcause hRefOkObs, hAtObsOkM]; exact hFaultOk.1,
    by rw [clintArchEq_mtval hRefOkObs, hAtObsOkM]; exact hFaultOk.2.1,
    by rw [clintArchEq_regs hRefOkObs, hAtObsOkM]; exact hFaultOk.2.2⟩

private theorem rr_negSwitch_core (memMut1 memMut2 memOk1 memOk2 : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (k0 : Nat) (hk0Eq : k0 = RR_BOOT_STEPS)
    (hS : ValidSchedule smps)
    (hRom1 : RRRomLoaded memOk1) (hEq1 : MemEqModWord 252 memMut1 memOk1)
    (hA0_1 : readU32 memOk1 DOMA_CODE_BASE = encLui 5#5 3#20)
    (hA1_1 : readU32 memOk1 (DOMA_CODE_BASE + 4#64) = encLd 10#5 5#5 0#12)
    (hA2_1 : readU32 memOk1 (DOMA_CODE_BASE + 8#64) = encAddi 17#5 0#5 5#12)
    (hA3_1 : readU32 memOk1 (DOMA_CODE_BASE + 12#64) = encEcall)
    (hB0_1 : readU32 memOk1 DOMB_CODE_BASE = encLui 5#5 3#20)
    (hB1_1 : readU32 memOk1 (DOMB_CODE_BASE + 4#64) = encLd 11#5 5#5 0#12)
    (hDA_1 : readU64 memOk1 DOMA_DATA_BASE = 0x1111222233334444#64)
    (hRom2 : RRRomLoaded memOk2) (hEq2 : MemEqModWord 252 memMut2 memOk2)
    (hA0_2 : readU32 memOk2 DOMA_CODE_BASE = encLui 5#5 3#20)
    (hA1_2 : readU32 memOk2 (DOMA_CODE_BASE + 4#64) = encLd 10#5 5#5 0#12)
    (hA2_2 : readU32 memOk2 (DOMA_CODE_BASE + 8#64) = encAddi 17#5 0#5 5#12)
    (hA3_2 : readU32 memOk2 (DOMA_CODE_BASE + 12#64) = encEcall)
    (hB0_2 : readU32 memOk2 DOMB_CODE_BASE = encLui 5#5 3#20)
    (hB1_2 : readU32 memOk2 (DOMB_CODE_BASE + 4#64) = encLd 11#5 5#5 0#12)
    (hDA_2 : readU64 memOk2 DOMA_DATA_BASE = 0x5555666677778888#64)
    (hAgreeOk : ∀ a, inA0S3DomASlots a = false → memOk1 a = memOk2 a) :
    ∃ kObs, k0 < kObs ∧
      (let s1 := afterClintTlb rrCfgUntagged kObs memMut1 r0 smps []
       let s2 := afterClintTlb rrCfgUntagged kObs memMut2 r0 smps []
       RRRunningTlb .B s1 ∧ RRRunningTlb .B s2 ∧
       s1.tlbHits > 0 ∧ s2.tlbHits > 0 ∧
       readU64 s1.clint.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧
       readU64 s2.clint.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧
       s1.clint.irq.base.regs 11#5 = 0x1111222233334444#64 ∧
       s2.clint.irq.base.regs 11#5 = 0x5555666677778888#64 ∧
       s1.clint.irq.base.regs 11#5 ≠ s2.clint.irq.base.regs 11#5) ∧
      ((afterClint kObs memMut1 r0 smps).irq.base.mcause = CAUSE_LOAD_PAGE_FAULT ∧
       (afterClint kObs memMut1 r0 smps).irq.base.mtval = 0x3000#64 ∧
       (afterClint kObs memMut1 r0 smps).irq.base.regs 11#5 = 0#64 ∧
       (afterClint kObs memMut2 r0 smps).irq.base.mcause = CAUSE_LOAD_PAGE_FAULT ∧
       (afterClint kObs memMut2 r0 smps).irq.base.mtval = 0x3000#64 ∧
       (afterClint kObs memMut2 r0 smps).irq.base.regs 11#5 = 0#64) ∧
      ((afterClintTlb rrCfgUntagged kObs memOk1 r0 smps []).clint.irq.base.mcause = CAUSE_LOAD_PAGE_FAULT ∧
       (afterClintTlb rrCfgUntagged kObs memOk1 r0 smps []).clint.irq.base.mtval = 0x3000#64 ∧
       (afterClintTlb rrCfgUntagged kObs memOk1 r0 smps []).clint.irq.base.regs 11#5 = 0#64 ∧
       (afterClintTlb rrCfgUntagged kObs memOk2 r0 smps []).clint.irq.base.mcause = CAUSE_LOAD_PAGE_FAULT ∧
       (afterClintTlb rrCfgUntagged kObs memOk2 r0 smps []).clint.irq.base.mtval = 0x3000#64 ∧
       (afterClintTlb rrCfgUntagged kObs memOk2 r0 smps []).clint.irq.base.regs 11#5 = 0#64) := by
  dsimp only
  obtain ⟨ht1, ⟨n1, _, _, ho1, hRes1⟩, hForm1⟩ := rr_negSwitch_run_one memMut1 memOk1 r0 smps 0x1111222233334444#64
    hS hRom1 hEq1 hA0_1 hA1_1 hA2_1 hA3_1 hB0_1 hB1_1 hDA_1 k0 hk0Eq
  obtain ⟨ht2, ⟨n2, _, _, ho2, hRes2⟩, hForm2⟩ := rr_negSwitch_run_one memMut2 memOk2 r0 smps 0x5555666677778888#64
    hS hRom2 hEq2 hA0_2 hA1_2 hA2_2 hA3_2 hB0_2 hB1_2 hDA_2 k0 hk0Eq
  have hBoot1 := rr_boot_userA memOk1 hRom1 r0 smps
  have hBoot2 := rr_boot_userA memOk2 hRom2 r0 smps
  rw [← hk0Eq] at hBoot1 hBoot2
  obtain ⟨m1_0, hm1_0⟩ : ∃ x, x = afterClint k0 memOk1 r0 smps := ⟨_, rfl⟩
  obtain ⟨m2_0, hm2_0⟩ : ∃ x, x = afterClint k0 memOk2 r0 smps := ⟨_, rfl⟩
  rw [← hm1_0] at hBoot1 hForm1
  rw [← hm2_0] at hBoot2 hForm2
  have hSame0 : SameExceptA0S3DomA (afterClint (k0 + 4) memOk1 r0 smps) (afterClint (k0 + 4) memOk2 r0 smps) := by
    have hMemBootEq : ∀ a, inA0S3DomASlots a = false →
        m1_0.irq.base.mem a = m2_0.irq.base.mem a := fun a ha => by
      rw [hBoot1.2.2.2.1, hBoot2.2.2.2.1]
      exact rr_bootInitMem_congr_pt (hAgreeOk a ha)
    have hBootEqStruct :
        m1_0 =
        { m2_0 with
          irq := { m2_0.irq with
            base := { m2_0.irq.base with
              mem := m1_0.irq.base.mem,
              mcycle := m1_0.irq.base.mcycle,
              mmuWalks := m1_0.irq.base.mmuWalks,
              aux := m1_0.irq.base.aux } } } := by
      cases m1_0 with
      | mk i1 ms1 mc1 o1 =>
      cases m2_0 with
      | mk i2 ms2 mc2 o2 =>
      cases i1 with | mk b1 mie1 s1 =>
      cases i2 with | mk b2 mie2 s2 =>
      cases b1; cases b2
      dsimp only at hBoot1 hBoot2 ⊢
      have hPcE : _ = _ := hBoot1.2.1.trans hBoot2.2.1.symm
      have hRgE : _ = _ := funext fun r => (hBoot1.2.2.1 r).trans (hBoot2.2.2.1 r).symm
      have hP0 := hBoot1.1.pmp; have hP2 := hBoot2.1.pmp
      have hCfgE := hP0.1.trans hP2.1.symm
      have hA0E := hP0.2.1.trans hP2.2.1.symm
      have hA1E := hP0.2.2.1.trans hP2.2.2.1.symm
      have hA2E := hP0.2.2.2.1.trans hP2.2.2.2.1.symm
      have hA3E := hP0.2.2.2.2.1.trans hP2.2.2.2.2.1.symm
      have hA4E := hP0.2.2.2.2.2.1.trans hP2.2.2.2.2.2.1.symm
      have hA5E := hP0.2.2.2.2.2.2.1.trans hP2.2.2.2.2.2.2.1.symm
      have hA6E := hP0.2.2.2.2.2.2.2.1.trans hP2.2.2.2.2.2.2.2.1.symm
      have hA7E := hP0.2.2.2.2.2.2.2.2.trans hP2.2.2.2.2.2.2.2.2.symm
      have hMsE := hBoot1.1.mstatus.trans hBoot2.1.mstatus.symm
      have hTvE := hBoot1.1.mtvec.trans hBoot2.1.mtvec.symm
      have hEpE := hBoot1.2.2.2.2.2.1.trans hBoot2.2.2.2.2.2.1.symm
      have hCaE := hBoot1.2.2.2.2.2.2.1.trans hBoot2.2.2.2.2.2.2.1.symm
      have hVaE := hBoot1.2.2.2.2.2.2.2.1.trans hBoot2.2.2.2.2.2.2.2.1.symm
      have hSaE := hBoot1.1.satp.trans hBoot2.1.satp.symm
      have hPrE := hBoot1.1.priv.trans hBoot2.1.priv.symm
      have hUaE := hBoot1.2.2.2.2.1.trans hBoot2.2.2.2.2.1.symm
      have hHaE := hBoot1.1.running.1.trans hBoot2.1.running.1.symm
      have hTrE := hBoot1.1.running.2.trans hBoot2.1.running.2.symm
      have hMieE := hBoot1.1.mie.trans hBoot2.1.mie.symm
      have hSoE := hBoot1.1.soft.trans hBoot2.1.soft.symm
      have hMpE := hBoot1.1.msip.trans hBoot2.1.msip.symm
      have hCmE := hBoot1.2.2.2.2.2.2.2.2.1.trans hBoot2.2.2.2.2.2.2.2.2.1.symm
      have hOfE := hBoot1.1.offset.trans hBoot2.1.offset.symm
      subst hPcE hRgE hCfgE hA0E hA1E hA2E hA3E hA4E hA5E hA6E hA7E hMsE hTvE hEpE hCaE hVaE hSaE hPrE hUaE hHaE hTrE hMieE hSoE hMpE hCmE hOfE
      rfl
    rw [hForm1, hForm2]
    refine ⟨fun r h10 _ => by
        dsimp only; unfold negSwitchDomARegs
        simp only [beq_false_of_ne h10, Bool.false_eq_true, ↓reduceIte],
      hMemBootEq, by dsimp only; exact hBoot1.1.mscratch.trans hBoot2.1.mscratch.symm, ?_⟩
    rw [hBootEqStruct]
  have hN : n2 = n1 := rr_sysExit_same_steps (fun i => smps (k0 + 4 + i)) ht1 ho1 ho2 hSame0
  rw [hN] at hRes2
  refine ⟨k0 + 4 + n1 + 2, by omega,
    ⟨hRes1.1, hRes2.1, hRes1.2.1, hRes2.2.1, hRes1.2.2.1, hRes2.2.2.1, hRes1.2.2.2.1, hRes2.2.2.2.1,
     by rw [hRes1.2.2.2.1, hRes2.2.2.2.1]; decide⟩,
    ⟨hRes1.2.2.2.2.1, hRes1.2.2.2.2.2.1, hRes1.2.2.2.2.2.2.1,
     hRes2.2.2.2.2.1, hRes2.2.2.2.2.2.1, hRes2.2.2.2.2.2.2.1⟩,
    ⟨hRes1.2.2.2.2.2.2.2.1, hRes1.2.2.2.2.2.2.2.2.1, hRes1.2.2.2.2.2.2.2.2.2,
     hRes2.2.2.2.2.2.2.2.1, hRes2.2.2.2.2.2.2.2.2.1, hRes2.2.2.2.2.2.2.2.2.2⟩⟩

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
  dsimp only
  have hAgreeB : ∀ a, Dom.B.own a = true →
      writeU64 (rrOverlayCustomRom bootStage3RoundRobinNoSwitchSfenceRom negSwitchDomA negSwitchDomB (fun _ => 0#8)) DOMA_DATA_BASE 0x1111222233334444#64 a =
      writeU64 (rrOverlayCustomRom bootStage3RoundRobinNoSwitchSfenceRom negSwitchDomA negSwitchDomB (fun _ => 0#8)) DOMA_DATA_BASE 0x5555666677778888#64 a := by
    intro a ha
    have hDisj : a.toNat < DOMA_DATA_BASE.toNat ∨ DOMA_DATA_BASE.toNat + 8 ≤ a.toNat := by
      unfold Dom.own Dom.code Dom.data inDomBCode inDomBData at ha; unfold DOMA_DATA_BASE
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha ⊢
      omega
    rw [rr_writeU64_disj hDisj (by decide), rr_writeU64_disj hDisj (by decide)]
  have hAgreeOk : ∀ a, inA0S3DomASlots a = false →
      writeU64 (rrOverlayPrograms negSwitchDomA negSwitchDomB (fun _ => 0#8)) DOMA_DATA_BASE 0x1111222233334444#64 a =
      writeU64 (rrOverlayPrograms negSwitchDomA negSwitchDomB (fun _ => 0#8)) DOMA_DATA_BASE 0x5555666677778888#64 a := by
    intro a ha
    have hDisj : a.toNat < DOMA_DATA_BASE.toNat ∨ DOMA_DATA_BASE.toNat + 8 ≤ a.toNat := by
      unfold inA0S3DomASlots at ha; unfold DOMA_DATA_BASE
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at ha ⊢
      omega
    rw [rr_writeU64_disj hDisj (by decide), rr_writeU64_disj hDisj (by decide)]
  obtain ⟨hRom1, hEq1, hA0_1, hA1_1, hA2_1, hA3_1, hB0_1, hB1_1, hDA_1⟩ := rr_negSwitch_mem 0x1111222233334444#64
  obtain ⟨hRom2, hEq2, hA0_2, hA1_2, hA2_2, hA3_2, hB0_2, hB1_2, hDA_2⟩ := rr_negSwitch_mem 0x5555666677778888#64
  exact ⟨hAgreeB, rr_negSwitch_core _ _ _ _ r0 (rrWitnessSchedule ext) RR_BOOT_STEPS rfl (rrWitnessSchedule_valid ext)
    hRom1 hEq1 hA0_1 hA1_1 hA2_1 hA3_1 hB0_1 hB1_1 hDA_1
    hRom2 hEq2 hA0_2 hA1_2 hA2_2 hA3_2 hB0_2 hB1_2 hDA_2 hAgreeOk⟩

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
  dsimp only
  have hAgreeA : ∀ a, Dom.A.own a = true →
      writeU64 (rrOverlayCustomRom bootStage3RoundRobinNoBootSfenceRom negBootDomA [] (fun _ => 0#8)) DOMB_DATA_BASE 0xAAAABBBBCCCCDDDD#64 a =
      writeU64 (rrOverlayCustomRom bootStage3RoundRobinNoBootSfenceRom negBootDomA [] (fun _ => 0#8)) DOMB_DATA_BASE 0x123456789ABCDEF0#64 a := by
    intro a ha
    have hDisj : a.toNat < DOMB_DATA_BASE.toNat ∨ DOMB_DATA_BASE.toNat + 8 ≤ a.toNat := by
      unfold Dom.own Dom.code Dom.data inDomACode inDomAData at ha; unfold DOMB_DATA_BASE
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha ⊢
      omega
    rw [rr_writeU64_disj hDisj (by decide), rr_writeU64_disj hDisj (by decide)]
  obtain ⟨hR1, hH1, hV1, hOkR1, hOkV1⟩ := rr_negBoot_run r0 ext 0xAAAABBBBCCCCDDDD#64
  obtain ⟨hR2, hH2, hV2, hOkR2, hOkV2⟩ := rr_negBoot_run r0 ext 0x123456789ABCDEF0#64
  exact ⟨hAgreeA, ⟨hR1, hR2, hH1, hH2, hV1, hV2, by rw [hV1, hV2]; decide⟩, ⟨hOkR1, hOkR2, hOkV1, hOkV2⟩⟩

end PhysProofOS.RoundRobinTlb
