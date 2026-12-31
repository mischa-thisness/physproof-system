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
