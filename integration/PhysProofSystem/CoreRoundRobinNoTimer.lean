import PhysProofOS.RoundRobinNoTimer
import PhysProofSystem.CoreRoundRobinIsolation

/-!
# PhysProofSystem.CoreRoundRobinNoTimer — timer-assumption-free multi-switch confidentiality on `Core64Clint`

Lifts the timer-assumption-free multi-switch round-robin confidentiality theorems of
`PhysProofOS.RoundRobinNoTimer` onto the RTL-level RV64IM+Sv39+PMP+CLINT circuit
`PhysProofSoC.Core64Clint.coreClint` (`RRResetCleanCore`):

* **Circuit carried-out instructions (`CoreExec`, `CoreInstructions`):** `CoreExec d c ext t k`
  holds iff at instruction boundary `t k` of `Core64Clint.run` the processor is executing Domain `d`
  in U-mode (`CoreClintRunning d`) and the CLINT timer has not expired
  (`BitVec.ult (BitVec.ofNat 64 (t k)) ((run (t k) ext c).reg .mtimecmp) = true`).
  `CoreInstructions d c ext t s N` indexes Domain `d`'s exact first `N + 1` carried-out instructions
  on `coreClint`, skipping all steps where only the CLINT timer interrupt is taken.
* **Domain A confidentiality on `coreClint` without any timer assumption
  (`core_roundRobin_A_learns_nothing_no_timer`):** for ANY two `RRResetCleanCore` circuit states
  `c1, c2` agreeing on `Dom.A.own` (arbitrary Domain B code/data, unused DRAM, page tables, Vault,
  context slots, and arbitrary 32-slot register files), ANY two external `irq_ext` streams
  `ext1, ext2`, ANY `ClintSchedule`s `S1, S2`, and ANY `N` carried-out instructions of Domain A
  (NO `hTicks`!), Domain A's observable circuit state (`CoreRRDomViewEq .A`: `pc`, all 31 GPRs
  `x1..x31`, `mscratch`, `Dom.A.own`, and the IPC mailbox) is bit-for-bit identical at
  `(t1 (s1 N), t2 (s2 N))`.
* **Domain B confidentiality on `coreClint` without any timer assumption
  (`core_roundRobin_B_learns_only_the_mailbox_no_timer`):** for ANY two `RRResetCleanCore` circuit
  states `c1, c2` agreeing on `Dom.B.own`, ANY two external `irq_ext` streams `ext1, ext2`, ANY
  `ClintSchedule`s `S1, S2`, and ANY `N` carried-out instructions of Domain B (NO `hTicks`!),
  provided the IPC mailbox agrees at each of Domain B's carried-out instructions `0..N` (`hMb`),
  Domain B's observable circuit state (`CoreRRDomViewEq .B`: `pc`, all 31 GPRs `x1..x31`, `mscratch`,
  `Dom.B.own`, and the IPC mailbox) is bit-for-bit identical at `(t1 (s1 N), t2 (s2 N))`.
* **Equal-progress theorems on `coreClint` (`core_roundRobin_A_gets_equally_far`,
  `core_roundRobin_A_gets_equally_far_and_learns_nothing`, `core_roundRobin_B_gets_equally_far`,
  `core_roundRobin_B_gets_equally_far_and_learns_only_the_mailbox`):** discharge the
  "both runs reach `N`" hypothesis on `Core64Clint.coreClint` (`ClintSchedule` provides
  `ValidSchedule` automatically), under the 64-bit `mtime` non-wrap bound
  (`75 * (RR_BOOT_STEPS + 8723 * N) + 8192 < 2 ^ 64` for Domain A;
  `75 * (17964 + 8723 * N) + 8192 < 2 ^ 64` plus mailbox agreement on prior carried-out
  instructions `i < N` for Domain B), with an explicit linear step bound `s2 N ≤ base + 8723 * N`.
* **Circuit non-vacuity witnesses (`core_roundRobin_no_timer_witness`,
  `core_roundRobin_no_timer_nonvacuity`, `core_roundRobin_no_timer_ipc_witness`,
  `core_roundRobin_no_timer_ipc_pair_witness`):** `core_roundRobin_no_timer_witness` and
  `core_roundRobin_no_timer_ipc_witness` show single `RRResetCleanCore` runs across real
  `A → B → A` and `B → A → B` switches (the latter also sending and verifying a strict-MAC IPC
  message); `core_roundRobin_no_timer_nonvacuity` instantiates both circuit secrecy theorems at
  `N ≥ 1` / `M ≥ 1` on pairs of `jal x0, 0` circuits differing in one private byte of the
  unobserved domain (without asserting a switch before the compared instruction); and
  `core_roundRobin_no_timer_ipc_pair_witness` builds pairs of `RRResetCleanCore` circuits differing
  in one private byte of the unobserved domain (with arbitrary `ext1, ext2` and `r0, r0'`) where
  BOTH runs execute a real context switch BEFORE the compared instruction (`A → B → A` for Domain
  A's pair; `B → A → B` for Domain B's pair) AND send + verify the strict-MAC IPC message
  (`msg = 42`, `tag = tagOf 42`, `a0 = 1`, `sent = "IPC_MAC_"`), directly instantiating both
  `core_roundRobin_A_learns_nothing_no_timer` and
  `core_roundRobin_B_learns_only_the_mailbox_no_timer`.

What this does not say:
* **Both runs must reach the `N`-th carried-out instruction:**
  `core_roundRobin_A_learns_nothing_no_timer` and
  `core_roundRobin_B_learns_only_the_mailbox_no_timer` take `CoreInstructions` for both runs as
  hypotheses. Separately, `core_roundRobin_A_gets_equally_far` and
  `core_roundRobin_B_gets_equally_far` prove that run 2 reaches `N` whenever run 1 does on
  `Core64Clint.coreClint`, under the 64-bit `mtime` non-wrap bound (and, for Domain B, mailbox
  agreement on prior carried-out instructions `i < N`).
* **Timing side channels:** comparisons are at carried-out instruction boundaries
  `t1 (s1 N)` / `t2 (s2 N)`, not wall-clock cycle counts; intra-instruction cycles (`1..75` cycles
  per instruction) are not compared.
* **Domain B message arrival timing:** Domain B can poll `SYS_IPC_VERIFY_MAC`, so B learns both the
  mailbox contents and which of its carried-out instructions sees the message arrive; the theorem
  explicitly assumes the mailbox agrees at each of Domain B's carried-out instructions `0..N`.
* **Fixed public MAC keys:** the two Wegman–Carter message keys (`STAGE3_WC_K1`, `STAGE3_WC_K2`) are
  fixed constants in the public ROM image, so "confirms iff A sent" says nothing against someone who
  knows them.
* **Serial (UART) output:** the secrecy theorems do not compare the serial (UART) output — neither
  user program can read it, but an observer of the serial line sees when messages are sent and
  checked.
* **Circuit level (`Core64Clint.coreClint` vs. printed Verilog) & TLB:** these theorems are proved on
  the TLB-free Lean circuit `Core64Clint.coreClint` (`Core64Clint.run`), and are NOT composed
  directly onto the parsed Verilog simulation (`Core64Clint.verilog` / `runVModule`). Separately,
  `core64Clint_verilog_sound` (`Core64PrinterSound.lean`) proves `Hdl.Module.verilog` sound for
  `Core64Clint.verilog` against `Core64Clint.coreClint` within its Lean IEEE 1364-2005 subset
  limits, while byte-for-byte equality with `silicon/rtl/pp_rv64im_clint_core.v` and Verilator/EDA
  behavior are checked externally by `core_clint_lockstep.py` and `core_kernel_verilog.py`.
-/

namespace PhysProofSystem.CoreRoundRobinNoTimer

open PhysProofISA.Rv64 hiding run
open PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq PhysProofISA.Stage3Clint
open PhysProofOS.Stage3Sv39Ipc PhysProofOS.RoundRobin
open PhysProofOS.PreemptStrict (afterClint inMailbox textIpc textMac)
open PhysProofOS.Isolation (Dom)
open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R M Csr Rel ramByte)
open PhysProofSoC.Core64Clint
open PhysProofSystem.CorePreemptIsolation (initMem initRegs ClintSchedule schedSamples CoreClintRunning)
open PhysProofSystem.CoreRoundRobinIsolation (RRResetCleanCore CoreRRDomViewEq rrResetCleanCore_exists
  rrClintSchedule_exists coreClintRunning_rr_iff)

/-! ### Circuit-level carried-out instructions -/

/-- Domain `d` carries out an instruction on `coreClint` at instruction boundary `t k`:
    the circuit is executing Domain `d` in U-mode (`CoreClintRunning d`) and the CLINT timer
    has not expired (`BitVec.ult (BitVec.ofNat 64 (t k)) ((run (t k) ext c).reg .mtimecmp) = true`). -/
def CoreExec (d : Dom) (c : State RC M) (ext : Nat → BitVec 1) (t : Nat → Nat) (k : Nat) : Prop :=
  CoreClintRunning d (run (t k) ext c) ∧
  BitVec.ult (BitVec.ofNat 64 (t k)) ((run (t k) ext c).reg .mtimecmp) = true

/-- `s 0, ..., s N` are the exact instruction-boundary indices of Domain `d`'s first `N + 1`
    carried-out instructions on `coreClint`, skipping all steps where only the CLINT timer
    interrupt is taken. -/
structure CoreInstructions (d : Dom) (c : State RC M) (ext : Nat → BitVec 1) (t : Nat → Nat)
    (s : Nat → Nat) (N : Nat) : Prop where
  first : CoreExec d c ext t (s 0) ∧ ∀ k, k < s 0 → ¬ CoreExec d c ext t k
  next  : ∀ i, i < N → s i < s (i + 1) ∧ CoreExec d c ext t (s (i + 1)) ∧
    ∀ k, s i < k → k < s (i + 1) → ¬ CoreExec d c ext t k

theorem CoreInstructions.take {d c ext t s N M} (h : CoreInstructions d c ext t s N) (hM : M ≤ N) :
    CoreInstructions d c ext t s M where
  first := h.first
  next i hi := h.next i (Nat.lt_of_lt_of_le hi hM)

theorem CoreInstructions.exec {d c ext t s N} (h : CoreInstructions d c ext t s N) :
    ∀ i, i ≤ N → CoreExec d c ext t (s i)
  | 0, _ => h.first.1
  | i + 1, hi => (h.next i hi).2.1

theorem CoreInstructions.strictMono {d c ext t s N} (h : CoreInstructions d c ext t s N) :
    ∀ {i j}, i < j → j ≤ N → s i < s j := by
  intro i j hij hjN
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ j ih =>
    have hstep := (h.next j (Nat.lt_of_succ_le hjN)).1
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · exact Nat.lt_trans (ih hlt (Nat.le_of_succ_le hjN)) hstep
    · exact hstep

theorem CoreInstructions.unique {d c ext t s1 s2 N}
    (h1 : CoreInstructions d c ext t s1 N) (h2 : CoreInstructions d c ext t s2 N) :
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

theorem CoreInstructions.le_self {d c ext t s N} (h : CoreInstructions d c ext t s N) :
    ∀ i, i ≤ N → i ≤ s i := by
  intro i
  induction i with
  | zero => intro _; exact Nat.zero_le _
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := (h.next i hi).1
    omega

theorem coreExec_iff {d : Dom} {c : State RC M} {ext : Nat → BitVec 1} {t : Nat → Nat}
    (S : ClintSchedule c ext t) (k : Nat) :
    CoreExec d c ext t k ↔ Exec d (initMem c) (initRegs c) (schedSamples ext t) k := by
  unfold CoreExec Exec
  rw [coreClintRunning_rr_iff (S.sync k) d, (S.sync k).mtimecmp]

theorem coreInstructions_iff {d : Dom} {c : State RC M} {ext : Nat → BitVec 1} {t : Nat → Nat}
    (S : ClintSchedule c ext t) {s : Nat → Nat} {N : Nat} :
    CoreInstructions d c ext t s N ↔
    Instructions d (initMem c) (initRegs c) (schedSamples ext t) s N := by
  constructor
  · intro h
    exact {
      first := ⟨(coreExec_iff S _).mp h.first.1, fun k hk he => h.first.2 k hk ((coreExec_iff S k).mpr he)⟩
      next := fun i hi =>
        ⟨(h.next i hi).1, (coreExec_iff S _).mp (h.next i hi).2.1,
         fun k hk1 hk2 he => (h.next i hi).2.2 k hk1 hk2 ((coreExec_iff S k).mpr he)⟩ }
  · intro h
    exact {
      first := ⟨(coreExec_iff S _).mpr h.first.1, fun k hk he => h.first.2 k hk ((coreExec_iff S k).mp he)⟩
      next := fun i hi =>
        ⟨(h.next i hi).1, (coreExec_iff S _).mpr (h.next i hi).2.1,
         fun k hk1 hk2 he => (h.next i hi).2.2 k hk1 hk2 ((coreExec_iff S k).mp he)⟩ }

private theorem dram_of_bounds {a : BitVec 64} (h1 : 0x80000000 ≤ a.toNat) (h2 : a.toNat < 0x80010000) :
    inDram a = true := by
  rw [show inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) from rfl]
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
  omega

private theorem dram_of_domOwn {d : Dom} {a : BitVec 64} (h : d.own a = true) : inDram a = true := by
  unfold Dom.own at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · cases d
    · simp only [Dom.code, inDomACode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds (by omega) (by omega)
    · simp only [Dom.code, inDomBCode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds (by omega) (by omega)
  · cases d
    · simp only [Dom.data, inDomAData, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds (by omega) (by omega)
    · simp only [Dom.data, inDomBData, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds (by omega) (by omega)

private theorem dram_of_mb {a : BitVec 64} (h : inMailbox a = true) : inDram a = true := by
  unfold inMailbox at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
  exact dram_of_bounds (by omega) (by omega)

private theorem coreRRDomViewEq_of {d : Dom} {s1 s2 : State RC M} {m1 m2 : ClintState}
    (h1 : SyncClint s1 m1) (h2 : SyncClint s2 m2) (e : RRDomViewEq d m1 m2) :
    CoreRRDomViewEq d s1 s2 where
  run1 := (coreClintRunning_rr_iff h1 d).mpr ⟨e.user1.priv, e.user1.satp⟩
  run2 := (coreClintRunning_rr_iff h2 d).mpr ⟨e.user2.priv, e.user2.satp⟩
  pc := by rw [h1.irq.core.rel.pc, h2.irq.core.rel.pc]; exact e.pc
  regs r hr := by rw [h1.irq.core.rel.regs r hr, h2.irq.core.rel.regs r hr, e.regs]
  mscratch := by
    rw [h1.irq.core.rel.csr .mscratch, h2.irq.core.rel.csr .mscratch]
    exact e.user1.mscratch.trans e.user2.mscratch.symm
  own a ha := by
    rw [h1.irq.core.rel.ram a (dram_of_domOwn ha), h2.irq.core.rel.ram a (dram_of_domOwn ha)]
    exact e.own a ha
  mb a ha := by
    rw [h1.irq.core.rel.ram a (dram_of_mb ha), h2.irq.core.rel.ram a (dram_of_mb ha)]
    exact e.mb a ha

/-! ### Timer-assumption-free confidentiality theorems on `coreClint` -/

/-- **Multi-switch confidentiality for Domain A on `coreClint`, without any timer assumption
    (`core_roundRobin_A_learns_nothing_no_timer`):**
    for ANY two `RRResetCleanCore` circuit states `c1, c2` agreeing on `Dom.A.own` (arbitrary Domain B
    code/data, unused DRAM, page tables, Vault, context slots, and arbitrary 32-slot initial register
    files), ANY two external `irq_ext` streams `ext1, ext2`, ANY `ClintSchedule`s `S1, S2`, and ANY
    `N` carried-out instructions of Domain A (NO `hTicks`!), Domain A's entire observable circuit
    state (`pc`, all 31 GPRs `x1..x31`, `mscratch`, `Dom.A.own`, and IPC mailbox) is bit-for-bit
    identical at `(t1 (s1 N), t2 (s2 N))`. -/
theorem core_roundRobin_A_learns_nothing_no_timer {c1 c2 : State RC M}
    (h1 : RRResetCleanCore c1) (h2 : RRResetCleanCore c2)
    (hA : ∀ a, Dom.A.own a = true → ramByte (base c1) a = ramByte (base c2) a)
    {ext1 ext2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (S1 : ClintSchedule c1 ext1 t1) (S2 : ClintSchedule c2 ext2 t2)
    (s1 s2 : Nat → Nat) (N : Nat)
    (hSeq1 : CoreInstructions .A c1 ext1 t1 s1 N)
    (hSeq2 : CoreInstructions .A c2 ext2 t2 s2 N) :
    CoreRRDomViewEq .A (run (t1 (s1 N)) ext1 c1) (run (t2 (s2 N)) ext2 c2) := by
  have e := A_learns_nothing_no_timer h1.rom h2.rom hA (initRegs c1) (initRegs c2)
    (schedSamples ext1 t1) (schedSamples ext2 t2) s1 s2 N
    ((coreInstructions_iff S1).mp hSeq1) ((coreInstructions_iff S2).mp hSeq2)
  exact coreRRDomViewEq_of (S1.sync _) (S2.sync _) e

/-- **Multi-switch confidentiality for Domain B on `coreClint`, without any timer assumption
    (`core_roundRobin_B_learns_only_the_mailbox_no_timer`):**
    for ANY two `RRResetCleanCore` circuit states `c1, c2` agreeing on `Dom.B.own` (arbitrary Domain A
    code/data, unused DRAM, page tables, Vault, context slots, and arbitrary 32-slot initial register
    files), ANY two external `irq_ext` streams `ext1, ext2`, ANY `ClintSchedule`s `S1, S2`, and ANY
    `N` carried-out instructions of Domain B (NO `hTicks`!), provided the IPC mailbox bytes agree at
    each of Domain B's carried-out instructions `0..N` (`hMb`), Domain B's entire observable circuit
    state (`pc`, all 31 GPRs `x1..x31`, `mscratch`, `Dom.B.own`, and IPC mailbox) is bit-for-bit
    identical at `(t1 (s1 N), t2 (s2 N))`. -/
theorem core_roundRobin_B_learns_only_the_mailbox_no_timer {c1 c2 : State RC M}
    (h1 : RRResetCleanCore c1) (h2 : RRResetCleanCore c2)
    (hB : ∀ a, Dom.B.own a = true → ramByte (base c1) a = ramByte (base c2) a)
    {ext1 ext2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (S1 : ClintSchedule c1 ext1 t1) (S2 : ClintSchedule c2 ext2 t2)
    (s1 s2 : Nat → Nat) (N : Nat)
    (hSeq1 : CoreInstructions .B c1 ext1 t1 s1 N)
    (hSeq2 : CoreInstructions .B c2 ext2 t2 s2 N)
    (hMb : ∀ i, i ≤ N → ∀ a, inMailbox a = true →
      ramByte (base (run (t1 (s1 i)) ext1 c1)) a =
      ramByte (base (run (t2 (s2 i)) ext2 c2)) a) :
    CoreRRDomViewEq .B (run (t1 (s1 N)) ext1 c1) (run (t2 (s2 N)) ext2 c2) := by
  have hMbIsa : ∀ i, i ≤ N → ∀ a, inMailbox a = true →
      (afterClint (s1 i) (initMem c1) (initRegs c1) (schedSamples ext1 t1)).irq.base.mem a =
      (afterClint (s2 i) (initMem c2) (initRegs c2) (schedSamples ext2 t2)).irq.base.mem a := by
    intro i hi a ha
    have hd := dram_of_mb ha
    rw [← (S1.sync (s1 i)).irq.core.rel.ram a hd, ← (S2.sync (s2 i)).irq.core.rel.ram a hd]
    exact hMb i hi a ha
  have e := B_learns_only_the_mailbox_no_timer h1.rom h2.rom hB (initRegs c1) (initRegs c2)
    (schedSamples ext1 t1) (schedSamples ext2 t2) s1 s2 N
    ((coreInstructions_iff S1).mp hSeq1) ((coreInstructions_iff S2).mp hSeq2) hMbIsa
  exact coreRRDomViewEq_of (S1.sync _) (S2.sync _) e

/-! ### Circuit-level non-vacuity witnesses -/

private theorem readU32_ram_congr {m1 m2 : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : ∀ j, j < 4 → m1 (a + BitVec.ofNat 64 j) = m2 (a + BitVec.ofNat 64 j)) :
    readU32 m1 a = readU32 m2 a := by
  have h0 := h 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU32; rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- **Circuit-level multi-switch `CoreInstructions` witness (`core_roundRobin_no_timer_witness`):**
    for ANY dirty reset DRAM `bg`, ANY arbitrary 32-slot initial register file `r0`, and ANY
    external interrupt stream `ext`, there exists an `RRResetCleanCore` circuit `c` (constructed
    via `rrResetCleanCore_exists`) and a `ClintSchedule c ext t` executing BOTH:
    1. `CoreInstructions .A` with `NA ≥ 1` spanning a real `A → B → A` switch on `coreClint`, and
    2. `CoreInstructions .B` with `NB ≥ 1` spanning a real `B → A → B` switch on `coreClint`,
    with the IPC mailbox equal to its clean reset-boot value at every Domain B user step. -/
theorem core_roundRobin_no_timer_witness (bg : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) (ext : Nat → BitVec 1) :
    ∃ (c : State RC M) (t : Nat → Nat) (NA : Nat) (sA : Nat → Nat)
      (NB : Nat) (sB : Nat → Nat) (jB1 jA2 : Nat),
      RRResetCleanCore c ∧ ClintSchedule c ext t ∧
      (∀ a, inDram a = true → ramByte (base c) a = rrOverlayPrograms [RR_JAL0_WORD] [RR_JAL0_WORD] bg a) ∧
      1 ≤ NA ∧ CoreInstructions .A c ext t sA NA ∧
      sA 0 = RR_BOOT_STEPS ∧ sA 0 < jB1 ∧ jB1 < sA NA ∧
      CoreClintRunning .B (run (t jB1) ext c) ∧
      1 ≤ NB ∧ CoreInstructions .B c ext t sB NB ∧
      sB 0 ≤ jB1 ∧ jB1 < jA2 ∧ jA2 < sB NB ∧
      CoreClintRunning .A (run (t jA2) ext c) ∧
      (∀ k, RR_BOOT_STEPS ≤ k → CoreClintRunning .B (run (t k) ext c) →
        ∀ a, inMailbox a = true → ramByte (base (run (t k) ext c)) a = rrBootInitMem (fun _ => 0#8) a) := by
  let mem := rrOverlayPrograms [RR_JAL0_WORD] [RR_JAL0_WORD] bg
  have hRom : RRRomLoaded mem := rrOverlayPrograms_romLoaded [RR_JAL0_WORD] [RR_JAL0_WORD] bg
  obtain ⟨c, hClean, hRam, _⟩ := rrResetCleanCore_exists mem hRom r0
  obtain ⟨t, S⟩ := rrClintSchedule_exists hClean ext
  have hWordA : readU32 (initMem c) DOMA_CODE_BASE = RR_JAL0_WORD := by
    have h1 := rrOverlayPrograms_domA_word (a := [RR_JAL0_WORD]) (b := [RR_JAL0_WORD]) (bg := bg) (i := 0) (by decide) (by decide)
    rw [BitVec.add_zero] at h1
    refine (readU32_ram_congr fun j hj => hRam _ (dram_of_bounds
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans h1
  have hWordB : readU32 (initMem c) DOMB_CODE_BASE = RR_JAL0_WORD := by
    have h1 := rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := [RR_JAL0_WORD]) (bg := bg) (i := 0) (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at h1
    refine (readU32_ram_congr fun j hj => hRam _ (dram_of_bounds
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans h1
  obtain ⟨NA, sA, NB, sB, jB1, jA2, hNA, hIA, hsA0, hLt1, hLt2, hRunB1,
          hNB, hIB, hsB0, hLt3, hLt4, hRunA2, hMbB⟩ :=
    rr_jal0_multi_switch_execs hClean.rom hWordA hWordB (initRegs c) S.valid
  refine ⟨c, t, NA, sA, NB, sB, jB1, jA2, hClean, S, hRam, hNA, (coreInstructions_iff S).mpr hIA,
    hsA0, hLt1, hLt2, (coreClintRunning_rr_iff (S.sync jB1) .B).mpr hRunB1,
    hNB, (coreInstructions_iff S).mpr hIB, hsB0, hLt3, hLt4,
    (coreClintRunning_rr_iff (S.sync jA2) .A).mpr hRunA2, ?_⟩
  intro k hk hRun a ha
  rw [(S.sync k).irq.core.rel.ram a (dram_of_mb ha)]
  exact hMbB k hk ((coreClintRunning_rr_iff (S.sync k) .B).mp hRun) a ha

/-- **End-to-end non-vacuity of BOTH circuit theorems (`core_roundRobin_no_timer_nonvacuity`):**
    for ANY two arbitrary external interrupt streams `ext1, ext2` and ANY two initial register files
    `r0, r0'`, constructs two distinct `RRResetCleanCore` circuits `c1, c2` whose Domain B data pages
    hold DIFFERENT secrets (`0x11` vs `0x22`, while `Dom.A.own` matches) and directly instantiates
    `core_roundRobin_A_learns_nothing_no_timer` at `N ≥ 1`; and symmetrically constructs two distinct
    `RRResetCleanCore` circuits whose Domain A data pages hold DIFFERENT secrets (`0x33` vs `0x44`,
    while `Dom.B.own` matches) and directly instantiates
    `core_roundRobin_B_learns_only_the_mailbox_no_timer` at `M ≥ 1`! -/
theorem core_roundRobin_no_timer_nonvacuity (r0 r0' : BitVec 5 → BitVec 64)
    (ext1 ext2 : Nat → BitVec 1) :
    (∃ c1 c2 t1 t2 s1 s2 N,
      RRResetCleanCore c1 ∧ RRResetCleanCore c2 ∧
      ramByte (base c1) 0x80005000#64 ≠ ramByte (base c2) 0x80005000#64 ∧
      1 ≤ N ∧ CoreInstructions .A c1 ext1 t1 s1 N ∧ CoreInstructions .A c2 ext2 t2 s2 N ∧
      CoreRRDomViewEq .A (run (t1 (s1 N)) ext1 c1) (run (t2 (s2 N)) ext2 c2)) ∧
    (∃ c1 c2 t1 t2 s1 s2 M,
      RRResetCleanCore c1 ∧ RRResetCleanCore c2 ∧
      ramByte (base c1) 0x80003000#64 ≠ ramByte (base c2) 0x80003000#64 ∧
      1 ≤ M ∧ CoreInstructions .B c1 ext1 t1 s1 M ∧ CoreInstructions .B c2 ext2 t2 s2 M ∧
      CoreRRDomViewEq .B (run (t1 (s1 M)) ext1 c1) (run (t2 (s2 M)) ext2 c2)) := by
  have hOvEq : ∀ (bg1 bg2 : BitVec 64 → BitVec 8) (a : BitVec 64),
      bg1 a = bg2 a →
      rrOverlayPrograms [RR_JAL0_WORD] [RR_JAL0_WORD] bg1 a =
      rrOverlayPrograms [RR_JAL0_WORD] [RR_JAL0_WORD] bg2 a := by
    intro bg1 bg2 a hEq
    unfold rrOverlayPrograms
    cases loadWordListByte MROM_BASE bootStage3RoundRobinRom a with
    | some _ => rfl
    | none =>
      cases loadWordListByte DOMA_CODE_BASE [RR_JAL0_WORD] a with
      | some _ => rfl
      | none =>
        cases loadWordListByte DOMB_CODE_BASE [RR_JAL0_WORD] a with
        | some _ => rfl
        | none => exact hEq
  have hOvKeep : ∀ (bg : BitVec 64 → BitVec 8) (a : BitVec 64),
      a = 0x80003000#64 ∨ a = 0x80005000#64 →
      rrOverlayPrograms [RR_JAL0_WORD] [RR_JAL0_WORD] bg a = bg a := by
    intro bg a ha
    have h1 : loadWordListByte MROM_BASE bootStage3RoundRobinRom a = none := by
      rcases ha with rfl | rfl <;> decide +kernel
    have h2 : loadWordListByte DOMA_CODE_BASE [RR_JAL0_WORD] a = none := by
      rcases ha with rfl | rfl <;> decide +kernel
    have h3 : loadWordListByte DOMB_CODE_BASE [RR_JAL0_WORD] a = none := by
      rcases ha with rfl | rfl <;> decide +kernel
    unfold rrOverlayPrograms; rw [h1, h2, h3]
  constructor
  · let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x11#8 else 0#8
    let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x22#8 else 0#8
    obtain ⟨c1, t1, NA1, sA1, _, _, _, _, hC1, S1, hR1, hNA1, hIA1, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      core_roundRobin_no_timer_witness bg1 r0 ext1
    obtain ⟨c2, t2, NA2, sA2, _, _, _, _, hC2, S2, hR2, hNA2, hIA2, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      core_roundRobin_no_timer_witness bg2 r0' ext2
    let N := min NA1 NA2
    have hN : 1 ≤ N := Nat.le_min.mpr ⟨hNA1, hNA2⟩
    have hIA1' := hIA1.take (Nat.min_le_left NA1 NA2)
    have hIA2' := hIA2.take (Nat.min_le_right NA1 NA2)
    have hAgreeA : ∀ a, Dom.A.own a = true → ramByte (base c1) a = ramByte (base c2) a := by
      intro a ha
      rw [hR1 a (dram_of_domOwn ha), hR2 a (dram_of_domOwn ha)]
      apply hOvEq
      have hNe : a ≠ 0x80005000#64 := by
        intro e; subst e
        unfold Dom.own Dom.code Dom.data inDomACode inDomAData at ha
        exact absurd ha (by decide)
      simp [bg1, bg2, hNe]
    have hDiffB : ramByte (base c1) 0x80005000#64 ≠ ramByte (base c2) 0x80005000#64 := by
      rw [hR1 _ (dram_of_bounds (by decide) (by decide)),
          hR2 _ (dram_of_bounds (by decide) (by decide)),
          hOvKeep bg1 _ (.inr rfl), hOvKeep bg2 _ (.inr rfl)]
      decide
    exact ⟨c1, c2, t1, t2, sA1, sA2, N, hC1, hC2, hDiffB, hN, hIA1', hIA2',
      core_roundRobin_A_learns_nothing_no_timer hC1 hC2 hAgreeA S1 S2 sA1 sA2 N hIA1' hIA2'⟩
  · let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x33#8 else 0#8
    let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x44#8 else 0#8
    obtain ⟨c1, t1, _, _, NB1, sB1, _, _, hC1, S1, hR1, _, _, _, _, _, _, hNB1, hIB1, _, _, _, _, hMb1⟩ :=
      core_roundRobin_no_timer_witness bg1 r0 ext1
    obtain ⟨c2, t2, _, _, NB2, sB2, _, _, hC2, S2, hR2, _, _, _, _, _, _, hNB2, hIB2, _, _, _, _, hMb2⟩ :=
      core_roundRobin_no_timer_witness bg2 r0' ext2
    let M := min NB1 NB2
    have hM : 1 ≤ M := Nat.le_min.mpr ⟨hNB1, hNB2⟩
    have hIB1' := hIB1.take (Nat.min_le_left NB1 NB2)
    have hIB2' := hIB2.take (Nat.min_le_right NB1 NB2)
    have hAgreeB : ∀ a, Dom.B.own a = true → ramByte (base c1) a = ramByte (base c2) a := by
      intro a ha
      rw [hR1 a (dram_of_domOwn ha), hR2 a (dram_of_domOwn ha)]
      apply hOvEq
      have hNe : a ≠ 0x80003000#64 := by
        intro e; subst e
        unfold Dom.own Dom.code Dom.data inDomBCode inDomBData at ha
        exact absurd ha (by decide)
      simp [bg1, bg2, hNe]
    have hDiffA : ramByte (base c1) 0x80003000#64 ≠ ramByte (base c2) 0x80003000#64 := by
      rw [hR1 _ (dram_of_bounds (by decide) (by decide)),
          hR2 _ (dram_of_bounds (by decide) (by decide)),
          hOvKeep bg1 _ (.inl rfl), hOvKeep bg2 _ (.inl rfl)]
      decide
    have hMbEq : ∀ i, i ≤ M → ∀ a, inMailbox a = true →
        ramByte (base (run (t1 (sB1 i)) ext1 c1)) a =
        ramByte (base (run (t2 (sB2 i)) ext2 c2)) a := by
      intro i hi a ha
      have hE1 := ((coreInstructions_iff S1).mp hIB1').exec i hi
      have hE2 := ((coreInstructions_iff S2).mp hIB2').exec i hi
      have hGe1 : RR_BOOT_STEPS ≤ sB1 i := Classical.byContradiction fun hlt =>
        absurd ((rr_boot_userA (initMem c1) hC1.rom (initRegs c1) (schedSamples ext1 t1)).2.2.2.2.2.2.2.2.2.1 _
          (Nat.lt_of_not_ge hlt) |>.1.symm.trans hE1.1.1) (by decide)
      have hGe2 : RR_BOOT_STEPS ≤ sB2 i := Classical.byContradiction fun hlt =>
        absurd ((rr_boot_userA (initMem c2) hC2.rom (initRegs c2) (schedSamples ext2 t2)).2.2.2.2.2.2.2.2.2.1 _
          (Nat.lt_of_not_ge hlt) |>.1.symm.trans hE2.1.1) (by decide)
      rw [hMb1 (sB1 i) hGe1 ((coreClintRunning_rr_iff (S1.sync _) .B).mpr hE1.1) a ha,
          hMb2 (sB2 i) hGe2 ((coreClintRunning_rr_iff (S2.sync _) .B).mpr hE2.1) a ha]
    exact ⟨c1, c2, t1, t2, sB1, sB2, M, hC1, hC2, hDiffA, hM, hIB1', hIB2',
      core_roundRobin_B_learns_only_the_mailbox_no_timer hC1 hC2 hAgreeB S1 S2 sB1 sB2 M hIB1' hIB2' hMbEq⟩

/-! ### Equal-progress theorems ("both runs get equally far") on `coreClint` -/

/-- **Equal-progress theorem for Domain A on `coreClint` (`core_roundRobin_A_gets_equally_far`):**
    if circuit run 1 reaches Domain A's `N`-th carried-out instruction (`CoreInstructions .A`),
    then for ANY agreeing `RRResetCleanCore` circuit `c2`, ANY external interrupt stream `ext2`,
    and ANY `ClintSchedule c2 ext2 t2` without 64-bit `mtime` wrap
    (`75 * (RR_BOOT_STEPS + 8723 * N) + 8192 < 2 ^ 64`), circuit run 2 ALSO reaches Domain A's
    `N`-th carried-out instruction, within `RR_BOOT_STEPS + 8723 * N` instruction boundaries. -/
theorem core_roundRobin_A_gets_equally_far {c1 c2 : State RC M}
    (h1 : RRResetCleanCore c1) (h2 : RRResetCleanCore c2)
    (hA : ∀ a, Dom.A.own a = true → ramByte (base c1) a = ramByte (base c2) a)
    {ext1 ext2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (S1 : ClintSchedule c1 ext1 t1) (S2 : ClintSchedule c2 ext2 t2)
    (s1 : Nat → Nat) (N : Nat)
    (hSeq1 : CoreInstructions .A c1 ext1 t1 s1 N)
    (hBound : 75 * (RR_BOOT_STEPS + 8723 * N) + 8192 < 2 ^ 64) :
    ∃ s2, CoreInstructions .A c2 ext2 t2 s2 N ∧ s2 N ≤ RR_BOOT_STEPS + 8723 * N := by
  obtain ⟨s2, hI2, hLe⟩ :=
    A_gets_equally_far h1.rom h2.rom hA (initRegs c1) (initRegs c2) S2.valid
      s1 N ((coreInstructions_iff S1).mp hSeq1) hBound
  exact ⟨s2, (coreInstructions_iff S2).mpr hI2, hLe⟩

/-- **Combined equal-progress + timer-free confidentiality for Domain A on `coreClint`
    (`core_roundRobin_A_gets_equally_far_and_learns_nothing`):**
    whenever circuit run 1 reaches Domain A's `N`-th carried-out instruction, any agreeing
    `RRResetCleanCore` circuit run 2 without 64-bit `mtime` wrap ALSO reaches Domain A's `N`-th
    carried-out instruction AND has bit-for-bit identical `CoreRRDomViewEq .A` there. -/
theorem core_roundRobin_A_gets_equally_far_and_learns_nothing {c1 c2 : State RC M}
    (h1 : RRResetCleanCore c1) (h2 : RRResetCleanCore c2)
    (hA : ∀ a, Dom.A.own a = true → ramByte (base c1) a = ramByte (base c2) a)
    {ext1 ext2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (S1 : ClintSchedule c1 ext1 t1) (S2 : ClintSchedule c2 ext2 t2)
    (s1 : Nat → Nat) (N : Nat)
    (hSeq1 : CoreInstructions .A c1 ext1 t1 s1 N)
    (hBound : 75 * (RR_BOOT_STEPS + 8723 * N) + 8192 < 2 ^ 64) :
    ∃ s2, CoreInstructions .A c2 ext2 t2 s2 N ∧ s2 N ≤ RR_BOOT_STEPS + 8723 * N ∧
      CoreRRDomViewEq .A (run (t1 (s1 N)) ext1 c1) (run (t2 (s2 N)) ext2 c2) := by
  obtain ⟨s2, hSeq2, hLe⟩ := core_roundRobin_A_gets_equally_far h1 h2 hA S1 S2 s1 N hSeq1 hBound
  exact ⟨s2, hSeq2, hLe, core_roundRobin_A_learns_nothing_no_timer h1 h2 hA S1 S2 s1 s2 N hSeq1 hSeq2⟩

/-- **Equal-progress theorem for Domain B on `coreClint` (`core_roundRobin_B_gets_equally_far`):**
    if circuit run 1 reaches Domain B's `N`-th carried-out instruction (`CoreInstructions .B`),
    then for ANY agreeing `RRResetCleanCore` circuit `c2`, ANY external interrupt stream `ext2`,
    and ANY `ClintSchedule c2 ext2 t2` without 64-bit `mtime` wrap
    (`75 * (17964 + 8723 * N) + 8192 < 2 ^ 64`), provided that whenever circuit run 2 reaches
    Domain B's `i`-th carried-out instruction (`i < N`) its IPC mailbox agrees with circuit run 1
    at `t1 (s1 i)` (`hMb`), circuit run 2 ALSO reaches Domain B's `N`-th carried-out instruction,
    within `17964 + 8723 * N` instruction boundaries. -/
theorem core_roundRobin_B_gets_equally_far {c1 c2 : State RC M}
    (h1 : RRResetCleanCore c1) (h2 : RRResetCleanCore c2)
    (hB : ∀ a, Dom.B.own a = true → ramByte (base c1) a = ramByte (base c2) a)
    {ext1 ext2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (S1 : ClintSchedule c1 ext1 t1) (S2 : ClintSchedule c2 ext2 t2)
    (s1 : Nat → Nat) (N : Nat)
    (hSeq1 : CoreInstructions .B c1 ext1 t1 s1 N)
    (hBound : 75 * (17964 + 8723 * N) + 8192 < 2 ^ 64)
    (hMb : ∀ i (s2' : Nat → Nat), i < N →
      CoreInstructions .B c2 ext2 t2 s2' i →
      ∀ a, inMailbox a = true →
        ramByte (base (run (t1 (s1 i)) ext1 c1)) a =
        ramByte (base (run (t2 (s2' i)) ext2 c2)) a) :
    ∃ s2, CoreInstructions .B c2 ext2 t2 s2 N ∧ s2 N ≤ 17964 + 8723 * N := by
  have hMbIsa : ∀ i (s2' : Nat → Nat), i < N →
      Instructions .B (initMem c2) (initRegs c2) (schedSamples ext2 t2) s2' i →
      ∀ a, inMailbox a = true →
        (afterClint (s1 i) (initMem c1) (initRegs c1) (schedSamples ext1 t1)).irq.base.mem a =
        (afterClint (s2' i) (initMem c2) (initRegs c2) (schedSamples ext2 t2)).irq.base.mem a := by
    intro i s2' hi hI2' a ha
    have hd := dram_of_mb ha
    rw [← (S1.sync (s1 i)).irq.core.rel.ram a hd, ← (S2.sync (s2' i)).irq.core.rel.ram a hd]
    exact hMb i s2' hi ((coreInstructions_iff S2).mpr hI2') a ha
  obtain ⟨s2, hI2, hLe⟩ :=
    B_gets_equally_far h1.rom h2.rom hB (initRegs c1) (initRegs c2) S2.valid
      s1 N ((coreInstructions_iff S1).mp hSeq1) hBound hMbIsa
  exact ⟨s2, (coreInstructions_iff S2).mpr hI2, hLe⟩

/-- **Combined equal-progress + timer-free confidentiality for Domain B on `coreClint`
    (`core_roundRobin_B_gets_equally_far_and_learns_only_the_mailbox`):**
    whenever circuit run 1 reaches Domain B's `N`-th carried-out instruction, any agreeing
    `RRResetCleanCore` circuit run 2 without 64-bit `mtime` wrap whose IPC mailbox agrees with run 1
    whenever run 2 reaches Domain B's `i`-th carried-out instruction (`i ≤ N`) ALSO reaches
    Domain B's `N`-th carried-out instruction AND has bit-for-bit identical `CoreRRDomViewEq .B`. -/
theorem core_roundRobin_B_gets_equally_far_and_learns_only_the_mailbox {c1 c2 : State RC M}
    (h1 : RRResetCleanCore c1) (h2 : RRResetCleanCore c2)
    (hB : ∀ a, Dom.B.own a = true → ramByte (base c1) a = ramByte (base c2) a)
    {ext1 ext2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (S1 : ClintSchedule c1 ext1 t1) (S2 : ClintSchedule c2 ext2 t2)
    (s1 : Nat → Nat) (N : Nat)
    (hSeq1 : CoreInstructions .B c1 ext1 t1 s1 N)
    (hBound : 75 * (17964 + 8723 * N) + 8192 < 2 ^ 64)
    (hMb : ∀ i (s2' : Nat → Nat), i ≤ N →
      CoreInstructions .B c2 ext2 t2 s2' i →
      ∀ a, inMailbox a = true →
        ramByte (base (run (t1 (s1 i)) ext1 c1)) a =
        ramByte (base (run (t2 (s2' i)) ext2 c2)) a) :
    ∃ s2, CoreInstructions .B c2 ext2 t2 s2 N ∧ s2 N ≤ 17964 + 8723 * N ∧
      CoreRRDomViewEq .B (run (t1 (s1 N)) ext1 c1) (run (t2 (s2 N)) ext2 c2) := by
  obtain ⟨s2, hSeq2, hLe⟩ :=
    core_roundRobin_B_gets_equally_far h1 h2 hB S1 S2 s1 N hSeq1 hBound
      (fun i s2' hi => hMb i s2' (Nat.le_of_lt hi))
  exact ⟨s2, hSeq2, hLe, core_roundRobin_B_learns_only_the_mailbox_no_timer h1 h2 hB S1 S2 s1 s2 N hSeq1 hSeq2
    (fun i hi => hMb i s2 hi (hSeq2.take hi))⟩

/-! ### Circuit-level multi-switch authenticated-IPC pair witness -/

private theorem readU64_ram_eq_nt {s : State RC M} {m : ClintState} (h : SyncClint s m) {a : BitVec 64}
    (h1 : 0x80000000 ≤ a.toNat) (h2 : a.toNat + 8 ≤ 0x80010000) :
    readU64 (ramByte (base s)) a = readU64 m.irq.base.mem a := by
  have hb : ∀ j, j < 8 → inDram (a + BitVec.ofNat 64 j) = true := fun j hj =>
    dram_of_bounds (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
                   (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have h0 := h.irq.core.rel.ram a (by have := hb 0 (by decide); rwa [BitVec.add_zero] at this)
  unfold readU64
  rw [h0, h.irq.core.rel.ram _ (hb 1 (by decide)), h.irq.core.rel.ram _ (hb 2 (by decide)),
      h.irq.core.rel.ram _ (hb 3 (by decide)), h.irq.core.rel.ram _ (hb 4 (by decide)),
      h.irq.core.rel.ram _ (hb 5 (by decide)), h.irq.core.rel.ram _ (hb 6 (by decide)),
      h.irq.core.rel.ram _ (hb 7 (by decide))]

/-- **Circuit-level single-run multi-switch authenticated-IPC witness (`core_roundRobin_no_timer_ipc_witness`):**
    for ANY dirty reset DRAM `bg`, ANY initial 32-slot register file `r0`, and ANY external
    interrupt stream `ext`, builds an `RRResetCleanCore` circuit `c` running `rrMsgDomA`/`rrMsgDomB`
    and proves real `A → B → A` and `B → A → B` switches with strict-MAC IPC send + verify
    (`msg = 42`, `tag = tagOf 42`, `a0 = 1`, `sent = "IPC_MAC_"`). -/
theorem core_roundRobin_no_timer_ipc_witness (bg : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) (ext : Nat → BitVec 1) :
    ∃ (c : State RC M) (t : Nat → Nat) (NA : Nat) (sA : Nat → Nat)
      (NB : Nat) (sB : Nat → Nat) (jB1 jA2 : Nat),
      RRResetCleanCore c ∧ ClintSchedule c ext t ∧
      (∀ a, inDram a = true → ramByte (base c) a = rrOverlayPrograms rrMsgDomA rrMsgDomB bg a) ∧
      1 ≤ NA ∧ CoreInstructions .A c ext t sA NA ∧
      sA 0 = RR_BOOT_STEPS ∧ sA 0 < jB1 ∧ jB1 < sA NA ∧ sA NA = jA2 ∧ sA NA ≤ 27000 ∧
      CoreClintRunning .B (run (t jB1) ext c) ∧
      1 ≤ NB ∧ CoreInstructions .B c ext t sB NB ∧
      sB 0 ≤ jB1 ∧ jB1 < jA2 ∧ jA2 < sB NB ∧ sB NB ≤ 36000 ∧
      CoreClintRunning .A (run (t jA2) ext c) ∧
      (∀ k d, sA NA ≤ k → CoreClintRunning d (run (t k) ext c) →
        sent (t k) ext c = textIpc ++ textMac ∧
        readU64 (ramByte (base (run (t k) ext c))) STAGE3_IPC_MSG_ADDR = 42#64 ∧
        readU64 (ramByte (base (run (t k) ext c))) STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
        (d = .B → (base (run (t k) ext c)).mem .regs 10#5 = 1#64)) ∧
      (∀ k, RR_BOOT_STEPS ≤ k → CoreClintRunning .B (run (t k) ext c) →
        readU64 (ramByte (base (run (t k) ext c))) STAGE3_IPC_MSG_ADDR = 42#64 ∧
        readU64 (ramByte (base (run (t k) ext c))) STAGE3_IPC_TAG_ADDR = tagOf 42#64) := by
  let mem := rrOverlayPrograms rrMsgDomA rrMsgDomB bg
  have hRom : RRRomLoaded mem := rrOverlayPrograms_romLoaded rrMsgDomA rrMsgDomB bg
  obtain ⟨c, hClean, hRam, _⟩ := rrResetCleanCore_exists mem hRom r0
  obtain ⟨t, S⟩ := rrClintSchedule_exists hClean ext
  have hLenA : rrMsgDomA.length = 4 := rfl
  have hLenB : rrMsgDomB.length = 4 := rfl
  have hRdA : ∀ i (hi : i < 4), readU32 (initMem c) (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrMsgDomA[i] := by
    intro i hi
    have h1 := rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := i)
      (by omega) (by omega)
    refine (readU32_ram_congr fun j hj => hRam _ (dram_of_bounds
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans h1
  have hRdB : ∀ i (hi : i < 4), readU32 (initMem c) (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrMsgDomB[i] := by
    intro i hi
    have h1 := rrOverlayPrograms_domB_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := i)
      (by omega) (by omega) (by omega)
    refine (readU32_ram_congr fun j hj => hRam _ (dram_of_bounds
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans h1
  obtain ⟨NA, sA, NB, sB, jB1, jA2, hNA, hIA, hsA0, hLt1, hLt2, hEqA, hLeA, hRunB1,
          hNB, hIB, hsB0, hLt3, hLt4, hLeB, hRunA2, hPost, hAllB⟩ :=
    rr_msg_multi_switch_execs hClean.rom
      (hRdA 0 (by decide)) (hRdA 1 (by decide)) (hRdA 2 (by decide)) (hRdA 3 (by decide))
      (hRdB 0 (by decide)) (hRdB 1 (by decide)) (hRdB 2 (by decide)) (hRdB 3 (by decide))
      (initRegs c) S.valid
  refine ⟨c, t, NA, sA, NB, sB, jB1, jA2, hClean, S, hRam, hNA, (coreInstructions_iff S).mpr hIA,
    hsA0, hLt1, hLt2, hEqA, hLeA, (coreClintRunning_rr_iff (S.sync jB1) .B).mpr hRunB1,
    hNB, (coreInstructions_iff S).mpr hIB, hsB0, hLt3, hLt4, hLeB,
    (coreClintRunning_rr_iff (S.sync jA2) .A).mpr hRunA2, ?_, ?_⟩
  · intro k d hk hRun
    have h := hPost k d hk ((coreClintRunning_rr_iff (S.sync k) d).mp hRun)
    refine ⟨by rw [← S.sent k]; exact h.1,
      by rw [readU64_ram_eq_nt (S.sync k) (by decide) (by decide)]; exact h.2.1,
      by rw [readU64_ram_eq_nt (S.sync k) (by decide) (by decide)]; exact h.2.2.1,
      fun hd => by rw [(S.sync k).irq.core.rel.regs 10#5 (by decide)]; exact h.2.2.2 hd⟩
  · intro k hk hRun
    have h := hAllB k hk ((coreClintRunning_rr_iff (S.sync k) .B).mp hRun)
    exact ⟨by rw [readU64_ram_eq_nt (S.sync k) (by decide) (by decide)]; exact h.1,
           by rw [readU64_ram_eq_nt (S.sync k) (by decide) (by decide)]; exact h.2⟩

private theorem byte_of_readU64_eq_core {m1 m2 : BitVec 64 → BitVec 8} {x : BitVec 64}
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

/-- **End-to-end multi-switch authenticated-IPC pair witness on `coreClint`
    (`core_roundRobin_no_timer_ipc_pair_witness`):**
    for ANY two arbitrary external interrupt streams `ext1, ext2` and ANY two arbitrary initial
    register files `r0, r0'`:
    1. **Domain A circuit pair:** constructs two distinct `RRResetCleanCore` circuits `c1, c2`
       differing in Domain B's private RAM (`0x80005000`: `0x11 ≠ 0x22`), proves BOTH hardware runs
       execute a real `A → B → A` switch BEFORE the compared instruction `N` (`s1 0 < jB1 < s1 N`
       with `CoreClintRunning .B` in run 1 AND `s2 0 < jB2 < s2 N` with `CoreClintRunning .B` in
       run 2), BOTH send + verify the strict-MAC IPC message `42` (`sent = "IPC_MAC_"`, `msg = 42`,
       `tag = tagOf 42`), and directly instantiates `core_roundRobin_A_learns_nothing_no_timer`
       (`CoreRRDomViewEq .A`) at `(t1 (s1 N), t2 (s2 N))`;
    2. **Domain B circuit pair:** constructs two distinct `RRResetCleanCore` circuits `c1, c2`
       differing in Domain A's private RAM (`0x80003000`: `0x33 ≠ 0x44`), proves BOTH hardware runs
       execute a real `B → A → B` switch BEFORE the compared instruction `M` (`s1 0 < jA1 < s1 M`
       with `CoreClintRunning .A` in run 1 AND `s2 0 < jA2 < s2 M` with `CoreClintRunning .A` in
       run 2), BOTH send + verify the strict-MAC IPC message `42` (`a0 = 1#64`, `sent = "IPC_MAC_"`,
       `msg = 42`, `tag = tagOf 42`), and directly instantiates
       `core_roundRobin_B_learns_only_the_mailbox_no_timer` (`CoreRRDomViewEq .B`) at
       `(t1 (s1 M), t2 (s2 M))`. -/
theorem core_roundRobin_no_timer_ipc_pair_witness (r0 r0' : BitVec 5 → BitVec 64)
    (ext1 ext2 : Nat → BitVec 1) :
    (∃ c1 c2 t1 t2 s1 s2 N jB1 jB2,
      RRResetCleanCore c1 ∧ RRResetCleanCore c2 ∧
      ramByte (base c1) 0x80005000#64 ≠ ramByte (base c2) 0x80005000#64 ∧
      1 ≤ N ∧ CoreInstructions .A c1 ext1 t1 s1 N ∧ CoreInstructions .A c2 ext2 t2 s2 N ∧
      s1 0 < jB1 ∧ jB1 < s1 N ∧ CoreClintRunning .B (run (t1 jB1) ext1 c1) ∧
      s2 0 < jB2 ∧ jB2 < s2 N ∧ CoreClintRunning .B (run (t2 jB2) ext2 c2) ∧
      sent (t1 (s1 N)) ext1 c1 = textIpc ++ textMac ∧
      sent (t2 (s2 N)) ext2 c2 = textIpc ++ textMac ∧
      readU64 (ramByte (base (run (t1 (s1 N)) ext1 c1))) STAGE3_IPC_MSG_ADDR = 42#64 ∧
      readU64 (ramByte (base (run (t2 (s2 N)) ext2 c2))) STAGE3_IPC_MSG_ADDR = 42#64 ∧
      readU64 (ramByte (base (run (t1 (s1 N)) ext1 c1))) STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
      readU64 (ramByte (base (run (t2 (s2 N)) ext2 c2))) STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
      CoreRRDomViewEq .A (run (t1 (s1 N)) ext1 c1) (run (t2 (s2 N)) ext2 c2)) ∧
    (∃ c1 c2 t1 t2 s1 s2 M jA1 jA2,
      RRResetCleanCore c1 ∧ RRResetCleanCore c2 ∧
      ramByte (base c1) 0x80003000#64 ≠ ramByte (base c2) 0x80003000#64 ∧
      1 ≤ M ∧ CoreInstructions .B c1 ext1 t1 s1 M ∧ CoreInstructions .B c2 ext2 t2 s2 M ∧
      s1 0 < jA1 ∧ jA1 < s1 M ∧ CoreClintRunning .A (run (t1 jA1) ext1 c1) ∧
      s2 0 < jA2 ∧ jA2 < s2 M ∧ CoreClintRunning .A (run (t2 jA2) ext2 c2) ∧
      (base (run (t1 (s1 M)) ext1 c1)).mem .regs 10#5 = 1#64 ∧
      (base (run (t2 (s2 M)) ext2 c2)).mem .regs 10#5 = 1#64 ∧
      sent (t1 (s1 M)) ext1 c1 = textIpc ++ textMac ∧
      sent (t2 (s2 M)) ext2 c2 = textIpc ++ textMac ∧
      readU64 (ramByte (base (run (t1 (s1 M)) ext1 c1))) STAGE3_IPC_MSG_ADDR = 42#64 ∧
      readU64 (ramByte (base (run (t2 (s2 M)) ext2 c2))) STAGE3_IPC_MSG_ADDR = 42#64 ∧
      readU64 (ramByte (base (run (t1 (s1 M)) ext1 c1))) STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
      readU64 (ramByte (base (run (t2 (s2 M)) ext2 c2))) STAGE3_IPC_TAG_ADDR = tagOf 42#64 ∧
      CoreRRDomViewEq .B (run (t1 (s1 M)) ext1 c1) (run (t2 (s2 M)) ext2 c2)) := by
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
  have hMbEqOf : ∀ {m1 m2 : BitVec 64 → BitVec 8},
      readU64 m1 STAGE3_IPC_MSG_ADDR = 42#64 ∧ readU64 m1 STAGE3_IPC_TAG_ADDR = tagOf 42#64 →
      readU64 m2 STAGE3_IPC_MSG_ADDR = 42#64 ∧ readU64 m2 STAGE3_IPC_TAG_ADDR = tagOf 42#64 →
      ∀ a, inMailbox a = true → m1 a = m2 a := by
    intro m1 m2 h1 h2 a ha
    have hMbA : 0x80001040 ≤ a.toNat ∧ a.toNat ≤ 0x8000104F := by
      unfold inMailbox at ha
      simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha
      exact ha
    by_cases hLo : a.toNat < 0x80001048
    · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001040 := ⟨_, rfl⟩
      have he : a = STAGE3_IPC_MSG_ADDR + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [he]; exact byte_of_readU64_eq_core (h1.1.trans h2.1.symm) j (by omega)
    · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001048 := ⟨_, rfl⟩
      have he : a = STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [he]; exact byte_of_readU64_eq_core (h1.2.trans h2.2.symm) j (by omega)
  constructor
  · let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x11#8 else 0#8
    let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x22#8 else 0#8
    obtain ⟨c1, t1, NA1, sA1, _, _, jB1, _, hC1, S1, hR1, hNA1, hIA1, _, hLt1a, hLt1b, _, hLe1, hRunB1,
            _, _, _, _, _, _, _, hPost1, _⟩ := core_roundRobin_no_timer_ipc_witness bg1 r0 ext1
    obtain ⟨c2, t2, NA2, sA2, _, _, jB2, _, hC2, S2, hR2, hNA2, hIA2, _, hLt2a, hLt2b, _, hLe2, hRunB2,
            _, _, _, _, _, _, _, hPost2, _⟩ := core_roundRobin_no_timer_ipc_witness bg2 r0' ext2
    have hAgreeA : ∀ a, Dom.A.own a = true → ramByte (base c1) a = ramByte (base c2) a := by
      intro a ha
      rw [hR1 a (dram_of_domOwn ha), hR2 a (dram_of_domOwn ha)]
      apply hOvEq
      have hNe : a ≠ 0x80005000#64 := fun e => by
        subst e; unfold Dom.own Dom.code Dom.data inDomACode inDomAData at ha; exact absurd ha (by decide)
      simp [bg1, bg2, hNe]
    have hDiffB : ramByte (base c1) 0x80005000#64 ≠ ramByte (base c2) 0x80005000#64 := by
      rw [hR1 _ (dram_of_bounds (by decide) (by decide)),
          hR2 _ (dram_of_bounds (by decide) (by decide)),
          hOvKeep bg1 _ (.inr rfl), hOvKeep bg2 _ (.inr rfl)]
      decide
    have hNA1Le : NA1 ≤ 27000 := Nat.le_trans (hIA1.le_self NA1 (Nat.le_refl _)) hLe1
    have hNA2Le : NA2 ≤ 27000 := Nat.le_trans (hIA2.le_self NA2 (Nat.le_refl _)) hLe2
    by_cases hCmp : NA1 ≤ NA2
    · obtain ⟨sA1', hIA1', _⟩ :=
        core_roundRobin_A_gets_equally_far hC2 hC1 (fun a ha => (hAgreeA a ha).symm) S2 S1 sA2 NA2 hIA2
          (by unfold RR_BOOT_STEPS; omega)
      have hs0Eq : sA1' 0 = sA1 0 := (hIA1'.take hCmp).unique hIA1 0 (Nat.zero_le _)
      have hsNA1Eq : sA1' NA1 = sA1 NA1 := (hIA1'.take hCmp).unique hIA1 NA1 (Nat.le_refl _)
      have hMono : sA1 NA1 ≤ sA1' NA2 := by
        rw [← hsNA1Eq]
        rcases Nat.lt_or_eq_of_le hCmp with hlt | rfl
        · exact Nat.le_of_lt (hIA1'.strictMono hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hP1 := hPost1 (sA1' NA2) .A hMono (hIA1'.exec NA2 (Nat.le_refl _)).1
      have hP2 := hPost2 (sA2 NA2) .A (Nat.le_refl _) (hIA2.exec NA2 (Nat.le_refl _)).1
      exact ⟨c1, c2, t1, t2, sA1', sA2, NA2, jB1, jB2, hC1, hC2, hDiffB, hNA2, hIA1', hIA2,
        by omega, by omega, hRunB1, hLt2a, hLt2b, hRunB2, hP1.1, hP2.1, hP1.2.1, hP2.2.1, hP1.2.2.1, hP2.2.2.1,
        core_roundRobin_A_learns_nothing_no_timer hC1 hC2 hAgreeA S1 S2 sA1' sA2 NA2 hIA1' hIA2⟩
    · have hCmp' : NA2 ≤ NA1 := by omega
      obtain ⟨sA2', hIA2', _⟩ :=
        core_roundRobin_A_gets_equally_far hC1 hC2 hAgreeA S1 S2 sA1 NA1 hIA1
          (by unfold RR_BOOT_STEPS; omega)
      have hs0Eq : sA2' 0 = sA2 0 := (hIA2'.take hCmp').unique hIA2 0 (Nat.zero_le _)
      have hsNA2Eq : sA2' NA2 = sA2 NA2 := (hIA2'.take hCmp').unique hIA2 NA2 (Nat.le_refl _)
      have hMono : sA2 NA2 ≤ sA2' NA1 := by
        rw [← hsNA2Eq]
        rcases Nat.lt_or_eq_of_le hCmp' with hlt | rfl
        · exact Nat.le_of_lt (hIA2'.strictMono hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hP1 := hPost1 (sA1 NA1) .A (Nat.le_refl _) (hIA1.exec NA1 (Nat.le_refl _)).1
      have hP2 := hPost2 (sA2' NA1) .A hMono (hIA2'.exec NA1 (Nat.le_refl _)).1
      exact ⟨c1, c2, t1, t2, sA1, sA2', NA1, jB1, jB2, hC1, hC2, hDiffB, hNA1, hIA1, hIA2',
        hLt1a, hLt1b, hRunB1, by omega, by omega, hRunB2, hP1.1, hP2.1, hP1.2.1, hP2.2.1, hP1.2.2.1, hP2.2.2.1,
        core_roundRobin_A_learns_nothing_no_timer hC1 hC2 hAgreeA S1 S2 sA1 sA2' NA1 hIA1 hIA2'⟩
  · let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x33#8 else 0#8
    let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x44#8 else 0#8
    obtain ⟨c1, t1, NA1, sA1, NB1, sB1, jB1, jA1, hC1, S1, hR1, _, _, _, _, _, hEqA1, _, _,
            hNB1, hIB1, hLeB1, hLtBA1, hLtB1, hLeBEnd1, hRunA1, hPost1, hAllB1⟩ :=
      core_roundRobin_no_timer_ipc_witness bg1 r0 ext1
    obtain ⟨c2, t2, NA2, sA2, NB2, sB2, jB2, jA2, hC2, S2, hR2, _, _, _, _, _, hEqA2, _, _,
            hNB2, hIB2, hLeB2, hLtBA2, hLtB2, hLeBEnd2, hRunA2, hPost2, hAllB2⟩ :=
      core_roundRobin_no_timer_ipc_witness bg2 r0' ext2
    have hAgreeB : ∀ a, Dom.B.own a = true → ramByte (base c1) a = ramByte (base c2) a := by
      intro a ha
      rw [hR1 a (dram_of_domOwn ha), hR2 a (dram_of_domOwn ha)]
      apply hOvEq
      have hNe : a ≠ 0x80003000#64 := fun e => by
        subst e; unfold Dom.own Dom.code Dom.data inDomBCode inDomBData at ha; exact absurd ha (by decide)
      simp [bg1, bg2, hNe]
    have hDiffA : ramByte (base c1) 0x80003000#64 ≠ ramByte (base c2) 0x80003000#64 := by
      rw [hR1 _ (dram_of_bounds (by decide) (by decide)),
          hR2 _ (dram_of_bounds (by decide) (by decide)),
          hOvKeep bg1 _ (.inl rfl), hOvKeep bg2 _ (.inl rfl)]
      decide
    have hNB1Le : NB1 ≤ 36000 := Nat.le_trans (hIB1.le_self NB1 (Nat.le_refl _)) hLeBEnd1
    have hNB2Le : NB2 ≤ 36000 := Nat.le_trans (hIB2.le_self NB2 (Nat.le_refl _)) hLeBEnd2
    have hGeBoot : ∀ {c : State RC M} {ext : Nat → BitVec 1} {t : Nat → Nat}
        (hC : RRResetCleanCore c) (S : ClintSchedule c ext t) {k : Nat},
        CoreClintRunning .B (run (t k) ext c) → RR_BOOT_STEPS ≤ k := fun {c ext t} hC S {k} hRun =>
      Classical.byContradiction fun hlt =>
        absurd ((rr_boot_userA (initMem c) hC.rom (initRegs c) (schedSamples ext t)).2.2.2.2.2.2.2.2.2.1 _
          (Nat.lt_of_not_ge hlt) |>.1.symm.trans ((coreClintRunning_rr_iff (S.sync _) .B).mp hRun).1) (by decide)
    have hMbPair : ∀ k1 k2, CoreClintRunning .B (run (t1 k1) ext1 c1) → CoreClintRunning .B (run (t2 k2) ext2 c2) →
        ∀ a, inMailbox a = true →
          ramByte (base (run (t1 k1) ext1 c1)) a = ramByte (base (run (t2 k2) ext2 c2)) a :=
      fun k1 k2 h1 h2 => hMbEqOf (hAllB1 k1 (hGeBoot hC1 S1 h1) h1) (hAllB2 k2 (hGeBoot hC2 S2 h2) h2)
    by_cases hCmp : NB1 ≤ NB2
    · obtain ⟨sB1', hIB1', _⟩ :=
        core_roundRobin_B_gets_equally_far hC2 hC1 (fun a ha => (hAgreeB a ha).symm) S2 S1 sB2 NB2 hIB2 (by omega)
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
      exact ⟨c1, c2, t1, t2, sB1', sB2, NB2, jA1, jA2, hC1, hC2, hDiffA, hNB2, hIB1', hIB2,
        by omega, by omega, hRunA1, by omega, hLtB2, hRunA2,
        hP1.2.2.2 rfl, hP2.2.2.2 rfl, hP1.1, hP2.1, hP1.2.1, hP2.2.1, hP1.2.2.1, hP2.2.2.1,
        core_roundRobin_B_learns_only_the_mailbox_no_timer hC1 hC2 hAgreeB S1 S2 sB1' sB2 NB2 hIB1' hIB2
          (fun i hi => hMbPair (sB1' i) (sB2 i) (hIB1'.exec i hi).1 (hIB2.exec i hi).1)⟩
    · have hCmp' : NB2 ≤ NB1 := by omega
      obtain ⟨sB2', hIB2', _⟩ :=
        core_roundRobin_B_gets_equally_far hC1 hC2 hAgreeB S1 S2 sB1 NB1 hIB1 (by omega)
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
      exact ⟨c1, c2, t1, t2, sB1, sB2', NB1, jA1, jA2, hC1, hC2, hDiffA, hNB1, hIB1, hIB2',
        by omega, hLtB1, hRunA1, by omega, by omega, hRunA2,
        hP1.2.2.2 rfl, hP2.2.2.2 rfl, hP1.1, hP2.1, hP1.2.1, hP2.2.1, hP1.2.2.1, hP2.2.2.1,
        core_roundRobin_B_learns_only_the_mailbox_no_timer hC1 hC2 hAgreeB S1 S2 sB1 sB2' NB1 hIB1 hIB2'
          (fun i hi => hMbPair (sB1 i) (sB2' i) (hIB1.exec i hi).1 (hIB2'.exec i hi).1)⟩

end PhysProofSystem.CoreRoundRobinNoTimer
