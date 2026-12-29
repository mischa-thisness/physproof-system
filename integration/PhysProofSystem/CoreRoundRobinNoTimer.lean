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
* **Circuit non-vacuity witnesses (`core_roundRobin_no_timer_witness`,
  `core_roundRobin_no_timer_nonvacuity`):** construct concrete `RRResetCleanCore` circuits via
  `rrResetCleanCore_exists` (with differing private DRAM in the unobserved domain and arbitrary
  external interrupt streams `ext1, ext2`), proving `CoreInstructions .A` with `NA ≥ 1` spanning
  a real `A → B → A` switch, `CoreInstructions .B` with `NB ≥ 1` spanning a real `B → A → B`
  switch, and directly instantiating BOTH `core_roundRobin_A_learns_nothing_no_timer` and
  `core_roundRobin_B_learns_only_the_mailbox_no_timer` on those hardware executions.

What this does not say:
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
open PhysProofOS.PreemptStrict (afterClint inMailbox)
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

end PhysProofSystem.CoreRoundRobinNoTimer
