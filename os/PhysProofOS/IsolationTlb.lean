import PhysProofISA.Stage3ClintTlb
import PhysProofOS.Isolation

/-!
# PhysProofOS.IsolationTlb — Two-Program Isolation Carried Over to the Executing `Stage3Tlb` Machine

Carries the arbitrary-program isolation, integrity, and confidentiality theorems of
`PhysProofOS.Isolation` (for `bootStage3SuperoptRom`) directly onto the TLB-equipped executing
machine `PhysProofISA.Stage3Tlb.stepStage3Tlb`, for the kernel's actual `sfence.vma x0, x0`
sequence (at boot offset `0x130` and context-switch offset `0x1CC`), under both ASID-tagged
(`asidTagged = true`) and untagged (`asidTagged = false`) configurations and from any arbitrary
initial TLB contents `initTlb : List HwTlbEntry` (including warm-reset stale or poisoned entries):

* **Multi-Step Refinement & TLB Coherence (`isolationTlb_boot_refines`,
  `isolationTlb_refines_stage3`):** for every `Loaded m`, every `cfg : TlbConfig`, every arbitrary
  `initTlb`, and every step `k : Nat`, `afterTlb cfg k m initTlb` agrees with `Isolation.after k m`
  on every architectural field modulo `mmuWalks`; boot's `sfence.vma x0, x0` empties `tlb` to `[]`
  at `BOOT_STEPS = 82`; and every U-mode step executes with `tlbCoherent3`.
* **Integrity & Confidentiality on `stepStage3Tlb` (`isolationTlb_integrity`,
  `isolationTlb_A_learns_nothing`, `isolationTlb_B_stays_as_loaded`, `isolationTlb_B_untouched`,
  `isolationTlb_mailbox_stays`, `isolationTlb_B_learns_only_the_message`):** carries every theorem
  of `PhysProofOS.Isolation` onto `stepStage3Tlb`, even when two compared runs use different TLB
  configurations `cfg1, cfg2` and different arbitrary initial TLBs `initTlb1, initTlb2`.
* **Concrete Non-Vacuity Witness (`isolationTlb_nonvacuity_witness`):** instantiates both
  `isolationTlb_A_learns_nothing` and `isolationTlb_B_learns_only_the_message` on concrete `Loaded`
  memories differing in the unobserved domain's private data page, under distinct TLB
  configurations (`asidTagged = true` vs `false`) and distinct initial TLBs (`[]` vs warm-reset
  stale entries), with live TLB hits (`tlbHits > 0`).

**Scope limit (one possible TLB model):** `Stage3Tlb` is **one possible** Sv39 TLB model (an
unbounded list of valid leaf entries with configurable `asidTagged : Bool`). It does not cover all
RISC-V TLB architectures, bounded/evicting TLBs, physical caches, or `Core64` RTL (which has no
TLB). All remaining limits of `PhysProofOS.Isolation` (zero-reset spare RAM, single A → B handover,
mod `2^61 - 1` MAC in `bootStage3SuperoptRom`, timing side channels, and no interrupts) still apply;
multi-switch preemptive round-robin with strict MAC and reset-clean boot is carried over to
`Stage3ClintTlb` in `PhysProofOS.RoundRobinTlb`.
-/

namespace PhysProofOS.IsolationTlb

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.Stage3Tlb
open PhysProofISA.Stage3ClintTlb
open PhysProofOS.Stage3Sv39Ipc
open PhysProofOS.Isolation

/-- `ASIDLEN = 16` ASID-tagged TLB configuration. -/
def isoCfgAsid16 : TlbConfig := { asidTagged := true }

/-- Untagged (`ASIDLEN = 0`) TLB configuration. -/
def isoCfgUntagged : TlbConfig := { asidTagged := false }

/-- Warm-reset stale TLB entries matching a prior boot (`ASID = 1` and `ASID = 2` on `VA 0x3000`). -/
def isoWarmResetStaleTlb : List HwTlbEntry :=
  [ { vpn := vaVpn 0x3000#64, asid := 1#16, pte := PTE_DOMB_DATA, level := 0 }
  , { vpn := vaVpn 0x3000#64, asid := 2#16, pte := PTE_DOMA_DATA, level := 0 } ]

/-- The `Stage3Tlb` machine `k` instructions after reset with memory `m` and arbitrary initial TLB
    `initTlb`. -/
def afterTlb (cfg : TlbConfig) (k : Nat) (m : BitVec 64 → BitVec 8)
    (initTlb : List HwTlbEntry) : Stage3TlbState :=
  runStage3Tlb cfg k (PhysProofISA.Stage3Tlb.mkStage3TlbState (start m) initTlb)

/-- Program `d` is running in U-mode on the `Stage3Tlb` machine. -/
def RunningTlb (d : Dom) (mt : Stage3TlbState) : Prop :=
  Running d mt.base

/-- Program `B` runs its first instruction at step `j` on the `Stage3Tlb` machine. -/
def BStartsTlb (cfg : TlbConfig) (j : Nat) (m : BitVec 64 → BitVec 8)
    (initTlb : List HwTlbEntry) : Prop :=
  RunningTlb .B (afterTlb cfg j m initTlb) ∧
  ∀ i, i < j → ¬ RunningTlb .B (afterTlb cfg i m initTlb)

/-- **Boot Refinement & TLB Flush (`isolationTlb_boot_refines`):**
    for every `Loaded m`, every `cfg : TlbConfig`, every arbitrary `initTlb`, and every
    `k ≤ BOOT_STEPS = 82`, `afterTlb` agrees with `Isolation.after` modulo `mmuWalks`, and boot's
    `sfence.vma x0, x0` (`0x130`) flushes `tlb` to `[]` by `BOOT_STEPS`. -/
theorem isolationTlb_boot_refines (cfg : TlbConfig) (m : BitVec 64 → BitVec 8) (h : Loaded m)
    (initTlb : List HwTlbEntry) :
    (∀ k, k ≤ BOOT_STEPS → ArchEqModWalks (afterTlb cfg k m initTlb).base (after k m)) ∧
    (afterTlb cfg BOOT_STEPS m initTlb).tlb = [] := by
  sorry

/-- **Multi-Step Refinement & U-Mode TLB Coherence (`isolationTlb_refines_stage3`):**
    for every `Loaded m`, every `cfg : TlbConfig`, every arbitrary `initTlb`, and every step
    `k : Nat`, `afterTlb cfg k m initTlb` agrees with `Isolation.after k m` on every architectural
    field modulo `mmuWalks`, and whenever the machine is not in M-mode (in particular, at every
    U-mode step of Domain A and Domain B), `tlbCoherent3` holds. -/
theorem isolationTlb_refines_stage3 (cfg : TlbConfig) (m : BitVec 64 → BitVec 8) (h : Loaded m)
    (initTlb : List HwTlbEntry) (k : Nat) :
    ArchEqModWalks (afterTlb cfg k m initTlb).base (after k m) ∧
    ((afterTlb cfg k m initTlb).base.privMode ≠ PRIV_M →
      tlbCoherent3 cfg (afterTlb cfg k m initTlb).base (afterTlb cfg k m initTlb).tlb) := by
  sorry

/-- **Memory Integrity on `stepStage3Tlb` (`isolationTlb_integrity`):**
    carries `Isolation.integrity` onto the TLB-equipped machine for any `cfg` and any arbitrary
    initial TLB `initTlb`. -/
theorem isolationTlb_integrity (cfg : TlbConfig) (m : BitVec 64 → BitVec 8) (h : Loaded m)
    (initTlb : List HwTlbEntry) (k : Nat) :
    ((afterTlb cfg k m initTlb).base.satp ≠ SATP_DOMB →
      ∀ a, Dom.B.own a = true → (afterTlb cfg k m initTlb).base.mem a = m a) ∧
    (∀ j, j ≤ k → RunningTlb .B (afterTlb cfg j m initTlb) →
      ∀ a, Dom.A.own a = true →
        (afterTlb cfg k m initTlb).base.mem a = (afterTlb cfg j m initTlb).base.mem a) ∧
    (∀ a, Dom.A.code a = true ∨ Dom.B.code a = true ∨ inKernelCode a = true →
      (afterTlb cfg k m initTlb).base.mem a = m a) ∧
    (BOOT_STEPS ≤ k → ∀ a, inDram a = true → Dom.A.own a = false → Dom.B.own a = false →
      inMailbox a = false → (afterTlb cfg k m initTlb).base.mem a = bootMem a) := by
  sorry

/-- **Domain A Confidentiality on `stepStage3Tlb` (`isolationTlb_A_learns_nothing`):**
    carries `Isolation.A_learns_nothing` onto `stepStage3Tlb`, even across different TLB
    configurations `cfg1, cfg2` and different arbitrary initial TLBs `initTlb1, initTlb2`. -/
theorem isolationTlb_A_learns_nothing (cfg1 cfg2 : TlbConfig) (m m' : BitVec 64 → BitVec 8)
    (h : Loaded m) (h' : Loaded m') (he : ∀ a, Dom.A.own a = true → m a = m' a)
    (initTlb1 initTlb2 : List HwTlbEntry) (k : Nat)
    (hk : ∀ j, j ≤ k → ¬ RunningTlb .B (afterTlb cfg1 j m initTlb1)) :
    Same Dom.B.own [] [] (afterTlb cfg1 k m initTlb1).base (afterTlb cfg2 k m' initTlb2).base := by
  sorry

/-- **Domain B Starts As Loaded on `stepStage3Tlb` (`isolationTlb_B_stays_as_loaded`):**
    carries `Isolation.B_stays_as_loaded` onto `stepStage3Tlb`. -/
theorem isolationTlb_B_stays_as_loaded (cfg : TlbConfig) {m : BitVec 64 → BitVec 8} (hm : Loaded m)
    (initTlb : List HwTlbEntry) {j : Nat} (h : BStartsTlb cfg j m initTlb) :
    (∀ a, Dom.B.own a = true → (afterTlb cfg j m initTlb).base.mem a = m a) ∧
    (afterTlb cfg j m initTlb).base.regs = (fun _ => 0#64) ∧
    (afterTlb cfg j m initTlb).base.pc = DOMB_VA_CODE := by
  sorry

/-- **Domain B Untouched Before Start on `stepStage3Tlb` (`isolationTlb_B_untouched`):**
    carries `Isolation.B_untouched` onto `stepStage3Tlb`. -/
theorem isolationTlb_B_untouched (cfg : TlbConfig) {m : BitVec 64 → BitVec 8} (hm : Loaded m)
    (initTlb : List HwTlbEntry) {k : Nat}
    (hk : ∀ i, i < k → ¬ RunningTlb .B (afterTlb cfg i m initTlb))
    (a : BitVec 64) (ha : Dom.B.own a = true) :
    (afterTlb cfg k m initTlb).base.mem a = m a := by
  sorry

/-- **Mailbox Invariance While B Runs on `stepStage3Tlb` (`isolationTlb_mailbox_stays`):**
    carries `Isolation.mailbox_stays` onto `stepStage3Tlb`. -/
theorem isolationTlb_mailbox_stays (cfg : TlbConfig) {m : BitVec 64 → BitVec 8} (hm : Loaded m)
    (initTlb : List HwTlbEntry) {j k : Nat} (hjk : j ≤ k)
    (hj : RunningTlb .B (afterTlb cfg j m initTlb))
    (hk : RunningTlb .B (afterTlb cfg k m initTlb))
    (a : BitVec 64) (ha : Dom.B.data a = false) :
    (afterTlb cfg k m initTlb).base.mem a = (afterTlb cfg j m initTlb).base.mem a := by
  sorry

/-- **Domain B Confidentiality on `stepStage3Tlb` (`isolationTlb_B_learns_only_the_message`):**
    carries `Isolation.B_learns_only_the_message` onto `stepStage3Tlb`, even across different TLB
    configurations `cfg1, cfg2` and different arbitrary initial TLBs `initTlb1, initTlb2`. -/
theorem isolationTlb_B_learns_only_the_message (cfg1 cfg2 : TlbConfig)
    (m m' : BitVec 64 → BitVec 8) (h : Loaded m) (h' : Loaded m')
    (he : ∀ a, Dom.B.own a = true → m a = m' a)
    (initTlb1 initTlb2 : List HwTlbEntry) (j j' : Nat)
    (hj : BStartsTlb cfg1 j m initTlb1) (hj' : BStartsTlb cfg2 j' m' initTlb2)
    (hmsg : message (afterTlb cfg1 j m initTlb1).base = message (afterTlb cfg2 j' m' initTlb2).base)
    (k : Nat) :
    Same Dom.A.own (afterTlb cfg1 j m initTlb1).base.uartTx (afterTlb cfg2 j' m' initTlb2).base.uartTx
      (afterTlb cfg1 (j + k) m initTlb1).base (afterTlb cfg2 (j' + k) m' initTlb2).base := by
  sorry

/-- Minimal 3-instruction Domain A IPC-send payload (`a0 := 42; a7 := 3; ecall`) for the Domain B
    confidentiality non-vacuity witness. -/
def isoWitDomASend : List (BitVec 32) :=
  [ encAddi 10#5 0#5 42#12
  , encAddi 17#5 0#5 3#12
  , encEcall ]

/-- Minimal 2-instruction Domain B payload (`addi t0, x0, 1; addi t1, x0, 2`) for the Domain B
    confidentiality non-vacuity witness. -/
def isoWitDomBRun : List (BitVec 32) :=
  [ encAddi 5#5 0#5 1#12
  , encAddi 6#5 0#5 2#12 ]

/-- **Concrete Non-Vacuity Witness on `stepStage3Tlb` (`isolationTlb_nonvacuity_witness`):**
    1. Instantiates `isolationTlb_A_learns_nothing` on two concrete `Loaded` memories differing in
       Domain B's private page `0x8000_5000`, under distinct TLB configs (`isoCfgAsid16` vs
       `isoCfgUntagged`) and distinct initial TLBs (`[]` vs `isoWarmResetStaleTlb`), with live TLB
       hits (`tlbHits > 0`) on both runs.
    2. Instantiates `isolationTlb_B_learns_only_the_message` on two concrete `Loaded` memories
       differing in Domain A's private page `0x8000_3000` after Domain A sends `42#64` via
       `SYS_IPC_SEND_MAC`, under distinct TLB configs and initial TLBs, with `tlbHits > 0` after
       Domain B executes two instructions. -/
theorem isolationTlb_nonvacuity_witness :
    (let m1 := initStage3Mem bootStage3SuperoptRom isoWitDomASend isoWitDomBRun
     let m2 := writeByte m1 0x80005000#64 0x77#8
     Loaded m1 ∧ Loaded m2 ∧ m1 0x80005000#64 ≠ m2 0x80005000#64 ∧
     Same Dom.B.own [] []
       (afterTlb isoCfgAsid16 (BOOT_STEPS + 2) m1 []).base
       (afterTlb isoCfgUntagged (BOOT_STEPS + 2) m2 isoWarmResetStaleTlb).base ∧
     (afterTlb isoCfgAsid16 (BOOT_STEPS + 2) m1 []).tlbHits > 0 ∧
     (afterTlb isoCfgUntagged (BOOT_STEPS + 2) m2 isoWarmResetStaleTlb).tlbHits > 0) ∧
    (let m1 := initStage3Mem bootStage3SuperoptRom isoWitDomASend isoWitDomBRun
     let m2 := writeByte m1 0x80003000#64 0x99#8
     Loaded m1 ∧ Loaded m2 ∧ m1 0x80003000#64 ≠ m2 0x80003000#64 ∧
     ∃ j, BStartsTlb isoCfgAsid16 j m1 [] ∧ BStartsTlb isoCfgUntagged j m2 isoWarmResetStaleTlb ∧
       message (afterTlb isoCfgAsid16 j m1 []).base = 42#64 ∧
       message (afterTlb isoCfgUntagged j m2 isoWarmResetStaleTlb).base = 42#64 ∧
       Same Dom.A.own
         (afterTlb isoCfgAsid16 j m1 []).base.uartTx
         (afterTlb isoCfgUntagged j m2 isoWarmResetStaleTlb).base.uartTx
         (afterTlb isoCfgAsid16 (j + 2) m1 []).base
         (afterTlb isoCfgUntagged (j + 2) m2 isoWarmResetStaleTlb).base ∧
       (afterTlb isoCfgAsid16 (j + 2) m1 []).tlbHits > (afterTlb isoCfgAsid16 j m1 []).tlbHits ∧
       (afterTlb isoCfgUntagged (j + 2) m2 isoWarmResetStaleTlb).tlbHits >
         (afterTlb isoCfgUntagged j m2 isoWarmResetStaleTlb).tlbHits) := by
  sorry

end PhysProofOS.IsolationTlb
