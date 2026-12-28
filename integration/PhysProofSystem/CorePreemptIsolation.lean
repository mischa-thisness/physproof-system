import PhysProofOS.PreemptStrictIsolation
import PhysProofSoC.Core64ClintCorrect
import PhysProofSystem.CoreIrqBoot

/-!
# PhysProofSystem.CorePreemptIsolation — reset-clean, strict-MAC, timer-preempted isolation on `Core64Clint`

Lifts every theorem of `PhysProofOS.PreemptStrictIsolation` onto the RTL-level RV64IM+Sv39+PMP+CLINT
circuit `PhysProofSoC.Core64Clint.coreClint` via `PhysProofSoC.Core64Clint.clint_runs`:

* **Zero unused-RAM and zero initial-GPR assumption (`ResetCleanCore s`):** only the circuit flip-flops
  start at reset (`s.reg r = coreClint.init r`) and the 1,100-byte kernel ROM `bootStage3PreemptStrictRom`
  is present at `0x8000_0000`. All remaining DRAM (Vault, both domains, all 6 Sv39 page-table pages,
  unused/spare pages) and all 32 register-file slots `x0..x31` may hold arbitrary power-on garbage.
* **Integrity (`core_preempt_integrity`):** at every instruction boundary `t k`, ROM, code pages, and all
  unused DRAM equal their reset contents; Domain B is untouched before it starts; once Domain B starts,
  Domain A and the mailbox never change; from boot end (`k ≥ 9340`) onwards, all 6 Sv39 page tables equal
  `cleanPtMem` and the Vault canary/keys stay intact.
* **Confidentiality (`core_preempt_A_learns_nothing`, `core_preempt_B_learns_only_the_message`):**
  architectural non-interference (`SameCoreClint`) and UART output equality for both domains, with arbitrary
  initial RAM outside the compared domain and arbitrary initial register-file contents.
* **Strict message authenticity (`core_preempt_strict_authenticity`, `core_preempt_tampered_rejected`):**
  eliminates `IsolationLimits.tampered_message_accepted` on the circuit.
* **Bounded-time anti-starvation (`core_preempt_anti_starvation`):** for EVERY reset-clean circuit (arbitrary
  Domain A/B, unused RAM, initial GPRs) and EVERY external interrupt stream `ext`, Domain B is guaranteed to
  start within `j ≤ 13,520` instructions (cycle `t j ≤ 75 * 13,520 = 1,014,000`).
* **Concrete circuit closures:** `core_preempt_a_loops_B_prints_ok`, `core_preempt_a_stops_b_B_prints_ok`,
  `core_preempt_forged_text_eliminated`, `core_preempt_tampered_rejected`, and `core_preempt_demo_boots_ok`
  — all persisting for every subsequent cycle `d ≥ c` after `wfi` with `mie = 0`.

What this does not say:
* **Timing side channels:** confidentiality compares instruction boundaries `t k`, not wall-clock cycle counts.
* **Intra-instruction cycles:** `core_preempt_integrity` states RAM integrity at instruction boundaries `t k`
  (every instruction takes `1..75` cycles); halted closures persist across every clock cycle `d ≥ c`.
* **External UART / Verilog printer:** external pins beyond `ext` and the Verilog pretty-printer
  `Core64ClintPrint` (checked by 534-program Verilator lockstep and 34/34 planted faults) are outside the
  circuit proof.
-/

namespace PhysProofSystem.CorePreemptIsolation

open PhysProofISA.Rv64 hiding run
open PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq PhysProofISA.Stage3Clint
open PhysProofOS.Stage3Sv39Ipc PhysProofOS.PreemptStrict
open PhysProofOS.Isolation hiding textMac textRej
open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R M Csr Rel ramByte)
open PhysProofSoC.Core64Irq (RI coreIrq SyncIrq)
open PhysProofSoC.Core64Clint

/-! ### Reset-clean circuit state (zero unused-RAM and zero GPR assumptions) -/

/-- The CLINT processor has just been reset (`s.reg r = coreClint.init r`) and its RAM contains
    `bootStage3PreemptStrictRom` at `0x8000_0000`. All other DRAM bytes (including the 6 Sv39
    page-table pages, Vault, spare pages, and both domains) and all 32 register-file slots are
    completely arbitrary. -/
structure ResetCleanCore (s : State RC M) : Prop where
  reset : ∀ {w} (r : RC w), s.reg r = coreClint.init r
  rom   : RomLoaded (ramByte (base s))

/-- Initial DRAM contents and initial register file of a circuit state `s`. -/
abbrev initMem (s : State RC M) : BitVec 64 → BitVec 8 := ramByte (base s)
abbrev initRegs (s : State RC M) : BitVec 5 → BitVec 64 := (base s).mem .regs

/-- A reset-clean circuit syncs directly with `startClint (initMem s) (initRegs s)` with ZERO
    assumption on any register-file slot (not even slot 0) or on unused RAM. -/
theorem resetCleanCore_sync {s : State RC M} (h : ∀ {w} (r : RC w), s.reg r = coreClint.init r) :
    SyncClint s (startClint (initMem s) (initRegs s)) := by
  have hBase := PhysProofSoC.Core64.reset_sync (s := base s) fun r => h (.irq (.core r))
  refine ⟨⟨{
    rel := {
      pc := hBase.rel.pc
      regs := fun r hr => by
        show (base s).mem .regs r = if r == 0#5 then 0#64 else (base s).mem .regs r
        rw [beq_false_of_ne hr]; rfl
      ram := hBase.rel.ram
      csr := hBase.rel.csr
      priv := hBase.rel.priv }
    phase := hBase.phase
    phys := hBase.phys
    legal := hBase.legal
    pc := hBase.pc }, h (.irq .mie), h (.irq .soft)⟩, h .msip, h .mtimecmp, h .offset⟩

/-- Non-vacuity: for EVERY DRAM image `mem` with `RomLoaded mem` and EVERY initial register-file
    contents `r0` (arbitrary values in all 32 slots!), there exists a `ResetCleanCore` circuit `s`. -/
theorem resetCleanCore_exists (mem : BitVec 64 → BitVec 8) (hRom : RomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) :
    ∃ s : State RC M, ResetCleanCore s ∧
      (∀ a, inDram a = true → ramByte (base s) a = mem a) ∧
      (∀ r, (base s).mem .regs r = r0 r) := by
  let s : State RC M := {
    reg := fun r => coreClint.init r
    mem := fun {_ _} x => match x with
      | .regs => r0
      | .bank i => fun row => mem (0x80000000#64 + BitVec.ofNat 64 (8 * row.toNat + i.val)) }
  have hRam : ∀ a, inDram a = true → ramByte (base s) a = mem a := fun a ha => by
    show mem _ = _
    congr 1
    rw [show inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) from rfl] at ha
    apply BitVec.eq_of_toNat_eq
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def] at ha
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at *
    omega
  have hRomS : RomLoaded (ramByte (base s)) := fun i hi => by
    have hb : ∀ j, j < 4 → inDram (pcOf i + BitVec.ofNat 64 j) = true := fun j hj => by
      rw [show inDram _ = (0x80000000#64 ≤ _ && _ < 0x80010000#64) from rfl]
      unfold pcOf
      simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have h0 := hRam _ (by have := hb 0 (by decide); rwa [BitVec.add_zero] at this)
    have h1 := hRam _ (hb 1 (by decide))
    have h2 := hRam _ (hb 2 (by decide))
    have h3 := hRam _ (hb 3 (by decide))
    unfold readU32; rw [h0, h1, h2, h3]; exact hRom i hi
  exact ⟨s, ⟨fun _ => rfl, hRomS⟩, hRam, fun _ => rfl⟩

/-! ### Instruction schedule & halted-forever persistence on `coreClint` -/

/-- Instruction-boundary schedule for `coreClint` starting from reset-clean state `s` under external
    interrupt stream `ext`. Instruction `n` begins at clock cycle `t n`, with `1 ≤ t (n+1) - t n ≤ 75`. -/
structure ClintSchedule (s : State RC M) (ext : Nat → BitVec 1) (t : Nat → Nat) : Prop where
  zero : t 0 = 0
  step : ∀ i, t i < t (i + 1) ∧ t (i + 1) ≤ t i + 75
  sync : ∀ n,
    let smps := fun k => (⟨ext (t k), BitVec.ofNat 64 (t k)⟩ : Sample)
    SyncClint (run (t n) ext s) (afterClint n (initMem s) (initRegs s) smps)
  sent : ∀ n,
    let smps := fun k => (⟨ext (t k), BitVec.ofNat 64 (t k)⟩ : Sample)
    (afterClint n (initMem s) (initRegs s) smps).irq.base.uartTx = sent (t n) ext s

/-- Sample stream seen by the ISA model along a `ClintSchedule`. -/
abbrev schedSamples (ext : Nat → BitVec 1) (t : Nat → Nat) : Nat → Sample :=
  fun k => ⟨ext (t k), BitVec.ofNat 64 (t k)⟩

theorem ClintSchedule.valid {s : State RC M} {ext : Nat → BitVec 1} {t : Nat → Nat}
    (S : ClintSchedule s ext t) : ValidSchedule (schedSamples ext t) :=
  ⟨t, S.zero, S.step, fun _ => rfl⟩

theorem ClintSchedule.bound {s : State RC M} {ext : Nat → BitVec 1} {t : Nat → Nat}
    (S : ClintSchedule s ext t) (n : Nat) : t n ≤ 75 * n := by
  induction n with
  | zero => rw [S.zero]; exact Nat.le_refl 0
  | succ n ih => have := (S.step n).2; omega

/-- Every reset-clean `coreClint` execution has a `ClintSchedule` for every external line stream `ext`. -/
theorem clintSchedule_exists {s : State RC M} (h : ResetCleanCore s) (ext : Nat → BitVec 1) :
    ∃ t, ClintSchedule s ext t := by
  have hTick : s.reg .tick = 0#64 := h.reset .tick
  obtain ⟨t, t0, t1, t2⟩ := clint_runs (resetCleanCore_sync h.reset) ext
  simp only [hTick, BitVec.zero_add] at t2
  exact ⟨t, t0, t1, fun n => (t2 n).1, fun n => (t2 n).2⟩

/-- **Halted with `mie = 0` persists across EVERY subsequent clock cycle on `coreClint`**,
    regardless of `ext` or the timer counter, sending zero further UART bytes. -/
theorem clint_halted_stays {s : State RC M} {m : ClintState} (h : SyncClint s m)
    (hh : m.irq.base.halted = true) (hmie : m.irq.mie = 0#64) (n : Nat) (ext : Nat → BitVec 1) :
    (base (run n ext s)).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
    Rel (base (run n ext s)) m.irq.base ∧
    sent n ext s = [] := by
  have hp : (inner s).reg (.core .phase) = PhysProofSoC.Core64.Phase.halted := by
    have := h.irq.core.phase; rw [hh] at this; exact this
  have hm : (inner s).reg .mie = 0#64 := h.irq.mie.trans hmie
  have hq := quiet_run n ext s fun j _ => by
    have hj := (PhysProofSystem.CoreIrqBoot.stays hp h.irq.core.rel hm j (linesAt ext s)).1
    exact PhysProofSoC.Core64.hit_phase (by change (PhysProofSoC.Core64Irq.run j (linesAt ext s) (inner s)).reg (.core .phase) ≠ _; rw [hj]; decide)
  obtain ⟨hP, hR, hS⟩ := PhysProofSystem.CoreIrqBoot.stays hp h.irq.core.rel hm n (linesAt ext s)
  have hBaseEq : base (run n ext s) = PhysProofSoC.Core64Irq.inner (PhysProofSoC.Core64Irq.run n (linesAt ext s) (inner s)) :=
    hq.inner.inner
  refine ⟨by rw [hBaseEq]; exact hP, by rw [hBaseEq]; exact hR, hq.sent.trans hS⟩

/-! ### Circuit-level Domain predicates & architectural equivalence -/

/-- The CLINT circuit is currently executing Domain `d` in U-mode. -/
def CoreClintRunning (d : Dom) (s : State RC M) : Prop :=
  (base s).reg .priv = PRIV_U ∧ (base s).reg (.csr .satp) = d.satp

theorem coreClintRunning_iff {s : State RC M} {m : ClintState} (h : SyncClint s m) (d : Dom) :
    CoreClintRunning d s ↔ PreemptRunning d m := by
  unfold CoreClintRunning PreemptRunning
  rw [h.irq.core.rel.priv, h.irq.core.rel.csr]; rfl

/-- Domain B begins executing at instruction index `j` of schedule `t`. -/
def CoreClintBStarts (s : State RC M) (ext : Nat → BitVec 1) (t : Nat → Nat) (j : Nat) : Prop :=
  CoreClintRunning .B (run (t j) ext s) ∧ ∀ i, i < j → ¬ CoreClintRunning .B (run (t i) ext s)

theorem coreClintBStarts_iff {s : State RC M} {ext : Nat → BitVec 1} {t : Nat → Nat}
    (S : ClintSchedule s ext t) (j : Nat) :
    CoreClintBStarts s ext t j ↔ PreemptBStarts j (initMem s) (initRegs s) (schedSamples ext t) := by
  unfold CoreClintBStarts PreemptBStarts
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨(coreClintRunning_iff (S.sync j) .B).mp h1, fun i hi x => h2 i hi ((coreClintRunning_iff (S.sync i) .B).mpr x)⟩
  · intro ⟨h1, h2⟩
    exact ⟨(coreClintRunning_iff (S.sync j) .B).mpr h1, fun i hi x => h2 i hi ((coreClintRunning_iff (S.sync i) .B).mp x)⟩

/-- The control registers used by the kernel on `coreClint`. -/
def kernelCsr : Csr → Bool
  | .mstatus | .mtvec | .mepc | .mcause | .mtval | .pmpcfg0 | .pmpaddr _ | .satp => true
  | _ => false

/-- Two `coreClint` circuit states at instruction boundaries agree on phase, PC, all GPRs `x1..x31`,
    privilege mode, all kernel CSRs, `mie`, `soft`, `msip`, `offset`, and all DRAM outside `hid`. -/
structure SameCoreClint (hid : BitVec 64 → Bool) (s t : State RC M) : Prop where
  phase  : (base s).reg .phase = (base t).reg .phase
  pc     : (base s).reg .pc = (base t).reg .pc
  regs   : ∀ r, r ≠ 0#5 → (base s).mem .regs r = (base t).mem .regs r
  priv   : (base s).reg .priv = (base t).reg .priv
  csr    : ∀ c, kernelCsr c = true → (base s).reg (.csr c) = (base t).reg (.csr c)
  mie    : (inner s).reg .mie = (inner t).reg .mie
  soft   : (inner s).reg .soft = (inner t).reg .soft
  msip   : s.reg .msip = t.reg .msip
  offset : s.reg .offset = t.reg .offset
  ram    : ∀ a, inDram a = true → hid a = false → ramByte (base s) a = ramByte (base t) a

theorem sameCoreClint_of {hid : BitVec 64 → Bool} {u v : List (BitVec 8)} {s t : State RC M}
    {m1 m2 : ClintState} (h1 : SyncClint s m1) (h2 : SyncClint t m2) (e : PreemptSame hid u v m1 m2) :
    SameCoreClint hid s t where
  phase := by rw [h1.irq.core.phase, h2.irq.core.phase, e.base.halted]
  pc := by rw [h1.irq.core.rel.pc, h2.irq.core.rel.pc, e.base.pc]
  regs r hr := by rw [h1.irq.core.rel.regs r hr, h2.irq.core.rel.regs r hr, e.base.regs]
  priv := by rw [h1.irq.core.rel.priv, h2.irq.core.rel.priv, e.base.priv]
  csr c hc := by
    rw [h1.irq.core.rel.csr, h2.irq.core.rel.csr]
    cases c
    case pmpaddr i =>
      match i with
      | ⟨0, _⟩ => exact e.base.pmpaddr0
      | ⟨1, _⟩ => exact e.base.pmpaddr1
      | ⟨2, _⟩ => exact e.base.pmpaddr2
      | ⟨3, _⟩ => exact e.base.pmpaddr3
      | ⟨4, _⟩ => exact e.base.pmpaddr4
      | ⟨5, _⟩ => exact e.base.pmpaddr5
      | ⟨6, _⟩ => exact e.base.pmpaddr6
      | ⟨7, _⟩ => exact e.base.pmpaddr7
    case mstatus => exact e.base.mstatus
    case mtvec => exact e.base.mtvec
    case mepc => exact e.base.mepc
    case mcause => exact e.base.mcause
    case mtval => exact e.base.mtval
    case pmpcfg0 => exact e.base.pmpcfg0
    case satp => exact e.base.satp
    all_goals exact absurd hc (by decide)
  mie := by rw [h1.irq.mie, h2.irq.mie, e.mie]
  soft := by rw [h1.irq.soft, h2.irq.soft, e.soft]
  msip := by rw [h1.msip, h2.msip, e.msip]
  offset := by rw [h1.offset, h2.offset, e.offset]
  ram a ha hh := by rw [h1.irq.core.rel.ram a ha, h2.irq.core.rel.ram a ha]; exact e.base.mem a ha hh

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

private theorem dram_of_pt {a : BitVec 64} (h : inPtPages a = true) : inDram a = true := by
  unfold inPtPages at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
  exact dram_of_bounds (by omega) (by omega)

private theorem readU64_ram_eq {s : State RC M} {m : ClintState} (h : SyncClint s m) {a : BitVec 64}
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

/-! ### 1. Reset-Clean Integrity on `coreClint` -/

/-- **Reset-clean integrity on `coreClint` (zero unused-RAM assumption, zero initial-GPR assumption):**
    at every instruction boundary `t k`, for ANY `ResetCleanCore s` and ANY external interrupt stream `ext`:
    1. ROM, Domain A code, Domain B code, and ALL unused DRAM equal their reset contents `ramByte (base s) a`;
    2. Domain B's memory stays equal to its reset contents while Domain B has not started;
    3. Once Domain B starts at step `j`, all DRAM outside Domain B's data page (Domain A + mailbox + Vault +
       PTs + unused RAM) stays frozen at its step-`j` value forever;
    4. From boot completion (`k ≥ 9340`) onwards, all 6 Sv39 page-table pages equal `cleanPtMem` and the
       Vault canary (`0xA5`), `K1`, and `K2` are intact. -/
theorem core_preempt_integrity {s : State RC M} (h : ResetCleanCore s) {ext : Nat → BitVec 1}
    {t : Nat → Nat} (S : ClintSchedule s ext t) (k : Nat) :
    (∀ a, Dom.A.code a = true ∨ Dom.B.code a = true ∨ inRomBytes a = true ∨ inUnusedDram a = true →
      ramByte (base (run (t k) ext s)) a = ramByte (base s) a) ∧
    ((∀ i, i < k → ¬ CoreClintRunning .B (run (t i) ext s)) →
      ∀ a, Dom.B.own a = true → ramByte (base (run (t k) ext s)) a = ramByte (base s) a) ∧
    (∀ j, j ≤ k → CoreClintRunning .B (run (t j) ext s) →
      ∀ a, inDram a = true → Dom.B.data a = false →
        ramByte (base (run (t k) ext s)) a = ramByte (base (run (t j) ext s)) a) ∧
    (PREEMPT_BOOT_STEPS ≤ k →
      (∀ a, inPtPages a = true → ramByte (base (run (t k) ext s)) a = cleanPtMem a) ∧
      ramByte (base (run (t k) ext s)) STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
      readU64 (ramByte (base (run (t k) ext s))) STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1 ∧
      readU64 (ramByte (base (run (t k) ext s))) STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2) := by
  have hI := preempt_integrity (initMem s) h.rom (initRegs s) (schedSamples ext t) k
  refine ⟨fun a ha => ?_, fun hNoB a ha => ?_, fun j hj hB a hd hNd => ?_, fun hk => ?_⟩
  · have hd : inDram a = true := by
      rcases ha with h1 | h1 | h1 | h1
      · exact dram_of_domOwn (d := .A) (by unfold Dom.own; rw [h1]; rfl)
      · exact dram_of_domOwn (d := .B) (by unfold Dom.own; rw [h1]; rfl)
      · unfold inRomBytes at h1; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at h1
        exact dram_of_bounds h1.1 (by omega)
      · unfold inUnusedDram at h1; simp only [Bool.and_eq_true] at h1; exact h1.1
    rw [(S.sync k).irq.core.rel.ram a hd]; exact hI.1 a ha
  · rw [(S.sync k).irq.core.rel.ram a (dram_of_domOwn ha)]
    exact hI.2.1 (fun i hi x => hNoB i hi ((coreClintRunning_iff (S.sync i) .B).mpr x)) a ha
  · rw [(S.sync k).irq.core.rel.ram a hd, (S.sync j).irq.core.rel.ram a hd]
    exact hI.2.2.1 j hj ((coreClintRunning_iff (S.sync j) .B).mp hB) a hNd
  · obtain ⟨hPt, hCan, hK1, hK2⟩ := hI.2.2.2 hk
    exact ⟨fun a ha => by rw [(S.sync k).irq.core.rel.ram a (dram_of_pt ha)]; exact hPt a ha,
      by rw [(S.sync k).irq.core.rel.ram _ (by decide)]; exact hCan,
      by rw [readU64_ram_eq (S.sync k) (by decide) (by decide)]; exact hK1,
      by rw [readU64_ram_eq (S.sync k) (by decide) (by decide)]; exact hK2⟩

/-! ### 2. Reset-Clean Confidentiality on `coreClint` -/

/-- **Domain A learns nothing about Domain B, unused RAM, or initial GPRs on `coreClint`:**
    two reset-clean circuits agreeing on Domain A's pages (with arbitrary Domain B, arbitrary unused
    RAM, arbitrary initial GPRs, and arbitrary external interrupts) agree at every instruction boundary
    `k ≥ 9340` before Domain B starts (whenever timer-expiry ticks match up to `k`), and have emitted
    identical UART bytes. -/
theorem core_preempt_A_learns_nothing {s1 s2 : State RC M}
    (h1 : ResetCleanCore s1) (h2 : ResetCleanCore s2)
    (hA : ∀ a, Dom.A.own a = true → ramByte (base s1) a = ramByte (base s2) a)
    {ext1 ext2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (S1 : ClintSchedule s1 ext1 t1) (S2 : ClintSchedule s2 ext2 t2)
    (k : Nat) (hk : PREEMPT_BOOT_STEPS ≤ k)
    (hNoB : ∀ i, i ≤ k → ¬ CoreClintRunning .B (run (t1 i) ext1 s1))
    (hTicks : ∀ i, PREEMPT_BOOT_STEPS ≤ i → i < k →
      BitVec.ult (BitVec.ofNat 64 (t1 i)) (BitVec.ofNat 64 (t1 9331) + PREEMPT_QUANTUM) =
      BitVec.ult (BitVec.ofNat 64 (t2 i)) (BitVec.ofNat 64 (t2 9331) + PREEMPT_QUANTUM)) :
    SameCoreClint (hiddenFor .A) (run (t1 k) ext1 s1) (run (t2 k) ext2 s2) ∧
    sent (t1 k) ext1 s1 = sent (t2 k) ext2 s2 := by
  have e := preempt_A_learns_nothing h1.rom h2.rom hA (initRegs s1) (initRegs s2)
    (schedSamples ext1 t1) (schedSamples ext2 t2) k hk
    (fun i hi x => hNoB i hi ((coreClintRunning_iff (S1.sync i) .B).mpr x)) hTicks
  obtain ⟨z, hz1, hz2⟩ := e.base.uart
  exact ⟨sameCoreClint_of (S1.sync k) (S2.sync k) e, by rw [← S1.sent k, ← S2.sent k]; exact hz1.trans hz2.symm⟩

/-- **Domain B learns only the mailbox `(msg, tag)` on `coreClint`:**
    two reset-clean circuits agreeing on Domain B's pages (with arbitrary Domain A, arbitrary unused
    RAM, arbitrary initial GPRs, and arbitrary external interrupts) whose mailboxes agree when Domain B
    starts (`j1`, `j2`) agree at every subsequent instruction boundary `j1 + i` / `j2 + i`, and emit
    the exact same UART suffix from Domain B entry onwards. -/
theorem core_preempt_B_learns_only_the_message {s1 s2 : State RC M}
    (h1 : ResetCleanCore s1) (h2 : ResetCleanCore s2)
    (hB : ∀ a, Dom.B.own a = true → ramByte (base s1) a = ramByte (base s2) a)
    {ext1 ext2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (S1 : ClintSchedule s1 ext1 t1) (S2 : ClintSchedule s2 ext2 t2)
    {j1 j2 : Nat}
    (hStart1 : CoreClintBStarts s1 ext1 t1 j1) (hStart2 : CoreClintBStarts s2 ext2 t2 j2)
    (hMsg : readU64 (ramByte (base (run (t1 j1) ext1 s1))) STAGE3_IPC_MSG_ADDR =
            readU64 (ramByte (base (run (t2 j2) ext2 s2))) STAGE3_IPC_MSG_ADDR)
    (hTag : readU64 (ramByte (base (run (t1 j1) ext1 s1))) STAGE3_IPC_TAG_ADDR =
            readU64 (ramByte (base (run (t2 j2) ext2 s2))) STAGE3_IPC_TAG_ADDR)
    (i : Nat) :
    SameCoreClint (hiddenFor .B) (run (t1 (j1 + i)) ext1 s1) (run (t2 (j2 + i)) ext2 s2) ∧
    ∃ z, sent (t1 (j1 + i)) ext1 s1 = sent (t1 j1) ext1 s1 ++ z ∧
         sent (t2 (j2 + i)) ext2 s2 = sent (t2 j2) ext2 s2 ++ z := by
  rw [readU64_ram_eq (S1.sync j1) (by decide) (by decide),
      readU64_ram_eq (S2.sync j2) (by decide) (by decide)] at hMsg hTag
  have e := preempt_B_learns_only_the_message h1.rom h2.rom hB (initRegs s1) (initRegs s2)
    (schedSamples ext1 t1) (schedSamples ext2 t2)
    ((coreClintBStarts_iff S1 j1).mp hStart1) ((coreClintBStarts_iff S2 j2).mp hStart2) hMsg hTag i
  obtain ⟨z, hz1, hz2⟩ := e.base.uart
  exact ⟨sameCoreClint_of (S1.sync _) (S2.sync _) e, z,
    by rw [← S1.sent, ← S1.sent]; exact hz1, by rw [← S2.sent, ← S2.sent]; exact hz2⟩

/-! ### 3. Strict Message Authenticity & Bounded-Time Anti-Starvation on `coreClint` -/

/-- **Universal strict message authenticity on `coreClint`:** whenever Domain B is running on ANY
    reset-clean circuit `s` at instruction `k` and traps into `SYS_IPC_VERIFY_MAC` (`a7 = 4`) at
    step `k + 1`, the circuit refuses candidates `≥ 2^61 - 1` (`a0 = -1`, silent UART), confirms
    (`a0 = 1`, `"MAC_"`) iff Domain A sent a valid message `< 2^61 - 1` (`tag ≠ SENTINEL_TAG`) and
    `mask = 0`, and rejects (`a0 = 0`, `"REJ_"`) every other candidate `< 2^61 - 1`, leaving all
    DRAM untouched. -/
theorem core_preempt_strict_authenticity {s : State RC M} (h : ResetCleanCore s)
    {ext : Nat → BitVec 1} {t : Nat → Nat} (S : ClintSchedule s ext t) (k : Nat)
    (hB : CoreClintRunning .B (run (t k) ext s))
    (hTrap : (base (run (t (k + 1)) ext s)).reg .priv = PRIV_M)
    (hEc : (base (run (t (k + 1)) ext s)).reg (.csr .mcause) = CAUSE_ECALL_U)
    (hA7 : (base (run (t (k + 1)) ext s)).mem .regs 17#5 = SYS_IPC_VERIFY_MAC) :
    let s1 := run (t (k + 1)) ext s
    let msg := readU64 (ramByte (base s1)) STAGE3_IPC_MSG_ADDR
    let tag := readU64 (ramByte (base s1)) STAGE3_IPC_TAG_ADDR
    let mask := (base s1).mem .regs 10#5
    let cand := msg ^^^ mask
    (BitVec.ult cand P61_BV = false →
      CoreClintRunning .B (run (t (k + 1 + 34)) ext s) ∧
      (base (run (t (k + 1 + 34)) ext s)).mem .regs 10#5 = -1#64 ∧
      sent (t (k + 1 + 34)) ext s = sent (t (k + 1)) ext s ∧
      ∀ a, inDram a = true → ramByte (base (run (t (k + 1 + 34)) ext s)) a = ramByte (base s1) a) ∧
    (BitVec.ult cand P61_BV = true →
      ∃ n, 59 ≤ n ∧ n ≤ 61 ∧
        let authentic := decide (tag ≠ SENTINEL_TAG ∧ mask = 0#64)
        CoreClintRunning .B (run (t (k + 1 + n)) ext s) ∧
        (base (run (t (k + 1 + n)) ext s)).mem .regs 10#5 = (if authentic then 1#64 else 0#64) ∧
        sent (t (k + 1 + n)) ext s = sent (t (k + 1)) ext s ++ (if authentic then textMac else textRej) ∧
        ∀ a, inDram a = true → ramByte (base (run (t (k + 1 + n)) ext s)) a = ramByte (base s1) a) := by
  have hSync1 := S.sync (k + 1)
  have hPriv1 : (afterClint (k + 1) (initMem s) (initRegs s) (schedSamples ext t)).irq.base.privMode = PRIV_M := by
    rw [← hSync1.irq.core.rel.priv]; exact hTrap
  have hEc1 : (afterClint (k + 1) (initMem s) (initRegs s) (schedSamples ext t)).irq.base.mcause = CAUSE_ECALL_U :=
    (hSync1.irq.core.rel.csr .mcause).symm.trans hEc
  have hA7_1 : (afterClint (k + 1) (initMem s) (initRegs s) (schedSamples ext t)).irq.base.regs 17#5 = SYS_IPC_VERIFY_MAC := by
    rw [← hSync1.irq.core.rel.regs 17#5 (by decide)]; exact hA7
  have hA0_1 : (base (run (t (k + 1)) ext s)).mem .regs 10#5 =
      (afterClint (k + 1) (initMem s) (initRegs s) (schedSamples ext t)).irq.base.regs 10#5 :=
    hSync1.irq.core.rel.regs 10#5 (by decide)
  have hMsg1 : readU64 (ramByte (base (run (t (k + 1)) ext s))) STAGE3_IPC_MSG_ADDR =
      readU64 (afterClint (k + 1) (initMem s) (initRegs s) (schedSamples ext t)).irq.base.mem STAGE3_IPC_MSG_ADDR :=
    readU64_ram_eq hSync1 (by decide) (by decide)
  have hTag1 : readU64 (ramByte (base (run (t (k + 1)) ext s))) STAGE3_IPC_TAG_ADDR =
      readU64 (afterClint (k + 1) (initMem s) (initRegs s) (schedSamples ext t)).irq.base.mem STAGE3_IPC_TAG_ADDR :=
    readU64_ram_eq hSync1 (by decide) (by decide)
  obtain ⟨hGe, hLt⟩ := preempt_strict_authenticity_at h.rom (initRegs s) (schedSamples ext t) k
    ((coreClintRunning_iff (S.sync k) .B).mp hB) hPriv1 hEc1 hA7_1
  dsimp only at hGe hLt ⊢
  rw [hMsg1, hTag1, hA0_1]
  constructor
  · intro hF
    obtain ⟨hRun, hReg, hUart, hMem⟩ := hGe hF
    refine ⟨(coreClintRunning_iff (S.sync _) .B).mpr hRun,
      (S.sync _).irq.core.rel.regs 10#5 (by decide) |>.trans hReg,
      by rw [← S.sent, ← S.sent, hUart],
      fun a ha => by rw [(S.sync _).irq.core.rel.ram a ha, hSync1.irq.core.rel.ram a ha, hMem]⟩
  · intro hT
    obtain ⟨n, hLo, hHi, hRun, hReg, hUart, hMem⟩ := hLt hT
    exact ⟨n, hLo, hHi, (coreClintRunning_iff (S.sync _) .B).mpr hRun,
      (S.sync _).irq.core.rel.regs 10#5 (by decide) |>.trans hReg,
      by rw [← S.sent, ← S.sent, hUart],
      fun a ha => by rw [(S.sync _).irq.core.rel.ram a ha, hSync1.irq.core.rel.ram a ha, hMem]⟩

/-- **Bounded-time anti-starvation on `coreClint`:** for EVERY reset-clean circuit `s` (completely
    arbitrary Domain A, Domain B, unused RAM, and initial register file) and EVERY external interrupt
    stream `ext`, Domain B is GUARANTEED to start at some instruction `j ≤ 13,520`, which occurs at
    clock cycle `t j ≤ 75 * 13,520 = 1,014,000`. -/
theorem core_preempt_anti_starvation {s : State RC M} (h : ResetCleanCore s) (ext : Nat → BitVec 1) :
    ∃ t j, ClintSchedule s ext t ∧ PREEMPT_BOOT_STEPS < j ∧ j ≤ 13520 ∧ t j ≤ 1014000 ∧
      CoreClintBStarts s ext t j := by
  obtain ⟨t, S⟩ := clintSchedule_exists h ext
  obtain ⟨j, hjLo, hjHi, hB⟩ := preempt_B_always_starts h.rom (initRegs s) S.valid
  exact ⟨t, j, S, hjLo, hjHi, Nat.le_trans (S.bound j) (by omega), (coreClintBStarts_iff S j).mpr hB⟩

/-! ### 4. Concrete Reset-Clean Circuit Closures (All Persist Forever After Halt) -/

/-- The circuit `s` has just been reset (`s.reg r = coreClint.init r`) and its DRAM holds the kernel
    ROM plus programs `a` (at `DOMA_CODE_BASE`) and `b` (at `DOMB_CODE_BASE`), with arbitrary
    background DRAM `bg` everywhere else (Vault, PTs, domain data, spare pages) and arbitrary
    initial register-file contents `x0..x31`. -/
structure OverlayCore (s : State RC M) (a b : List (BitVec 32)) (bg : BitVec 64 → BitVec 8) : Prop where
  reset : ∀ {w} (r : RC w), s.reg r = coreClint.init r
  ram   : ∀ addr, inDram addr = true → ramByte (base s) addr = overlayPrograms a b bg addr

private theorem overlayPrograms_self {s : State RC M} {a b : List (BitVec 32)} {bg : BitVec 64 → BitVec 8}
    (haL : a.length ≤ 1024) (hbL : b.length ≤ 1024) (h : OverlayCore s a b bg) :
    initMem s = overlayPrograms a b (initMem s) ∧ ResetCleanCore s := by
  have hLoad : ∀ base words addr,
      (base = MROM_BASE ∧ words.length ≤ 1024 ∨ base = DOMA_CODE_BASE ∧ words.length ≤ 1024 ∨
       base = DOMB_CODE_BASE ∧ words.length ≤ 1024) →
      ∀ byte, loadWordListByte base words addr = some byte → inDram addr = true := by
    intro base words addr hB byte hSome
    unfold loadWordListByte at hSome
    split at hSome; · cases hSome
    rename_i hNlt
    have hGe : base.toNat ≤ addr.toNat := by
      simp only [BitVec.lt_def] at hNlt; omega
    have hSub : (addr - base).toNat = addr.toNat - base.toNat :=
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hGe)
    dsimp only at hSome
    have hLt : (addr - base).toNat / 4 < words.length :=
      Classical.byContradiction fun hGeW => by
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hGeW)] at hSome; cases hSome
    rw [hSub] at hLt
    rcases hB with ⟨rfl, hL⟩ | ⟨rfl, hL⟩ | ⟨rfl, hL⟩
    · have hB0 : MROM_BASE.toNat = 0x80000000 := rfl; exact dram_of_bounds (by omega) (by omega)
    · have hB0 : DOMA_CODE_BASE.toNat = 0x80002000 := rfl; exact dram_of_bounds (by omega) (by omega)
    · have hB0 : DOMB_CODE_BASE.toNat = 0x80004000 := rfl; exact dram_of_bounds (by omega) (by omega)
  have hEq : initMem s = overlayPrograms a b (initMem s) := by
    funext addr
    unfold overlayPrograms
    cases hR : loadWordListByte MROM_BASE bootStage3PreemptStrictRom addr with
    | some byte =>
      have hd := hLoad MROM_BASE bootStage3PreemptStrictRom addr (.inl ⟨rfl, by rw [rom_length]; decide⟩) byte hR
      have := h.ram addr hd; unfold overlayPrograms at this; rw [hR] at this; exact this
    | none =>
      cases hA : loadWordListByte DOMA_CODE_BASE a addr with
      | some byte =>
        have hd := hLoad DOMA_CODE_BASE a addr (.inr (.inl ⟨rfl, haL⟩)) byte hA
        have := h.ram addr hd; unfold overlayPrograms at this; rw [hR, hA] at this; exact this
      | none =>
        cases hB : loadWordListByte DOMB_CODE_BASE b addr with
        | some byte =>
          have hd := hLoad DOMB_CODE_BASE b addr (.inr (.inr ⟨rfl, hbL⟩)) byte hB
          have := h.ram addr hd; unfold overlayPrograms at this; rw [hR, hA, hB] at this; exact this
        | none => rfl
  exact ⟨hEq, ⟨h.reset, by show RomLoaded (initMem s); rw [hEq]; exact overlayPrograms_romLoaded a b (initMem s)⟩⟩

/-- Non-vacuity: for EVERY pair of programs `a, b`, EVERY background DRAM `bg`, and EVERY initial
    register file `r0`, there exists an `OverlayCore s a b bg` circuit with `(base s).mem .regs = r0`. -/
theorem overlayCore_exists (a b : List (BitVec 32)) (bg : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) :
    ∃ s : State RC M, OverlayCore s a b bg ∧ ∀ r, (base s).mem .regs r = r0 r := by
  obtain ⟨s, hRc, hRam, hRegs⟩ := resetCleanCore_exists (overlayPrograms a b bg) (overlayPrograms_romLoaded a b bg) r0
  exact ⟨s, ⟨hRc.reset, hRam⟩, hRegs⟩

/-- **Circuit Closure 1 (`IsolationLimits.a_loops` eliminated on `coreClint`):**
    even when Domain A executes the infinite loop `jal x0, 0` (`encJal 0#5 0#21`), CLINT timer preemption
    switches to Domain B within `1,014,000` cycles, and Domain B runs `domBPayload` to completion,
    halting within `1,029,000` cycles with `"REJ_REJ_MMU_OK\n"` and staying halted forever after, for
    arbitrary background DRAM `bg`, arbitrary initial register-file contents, and arbitrary `ext`. -/
theorem core_preempt_a_loops_B_prints_ok {s : State RC M} {bg : BitVec 64 → BitVec 8}
    (h : OverlayCore s [encJal 0#5 0#21] domBPayload bg) (ext : Nat → BitVec 1) :
    ∃ c, c ≤ 1029000 ∧ ∀ d, c ≤ d →
      (base (run d ext s)).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
      (base (run d ext s)).reg (.csr .satp) = SATP_DOMB ∧
      sent d ext s = textRej ++ textRej ++ textMmu ++ textOk := by
  obtain ⟨hMemEq, hRc⟩ := overlayPrograms_self (by decide) (by decide) h
  obtain ⟨t, S⟩ := clintSchedule_exists hRc ext
  obtain ⟨j, N, _, _, _, hNLe, _, hHalt, hMie, hSatp, hUart⟩ :=
    preempt_a_loops_B_prints_ok (initMem s) (initRegs s) S.valid
  rw [← hMemEq] at hHalt hMie hSatp hUart
  refine ⟨t N, Nat.le_trans (S.bound N) (by omega), fun d hd => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨hP, hR, hSnt⟩ := clint_halted_stays (S.sync N) hHalt hMie k (fun i => ext (t N + i))
  rw [← run_add] at hP hR
  exact ⟨hP, (hR.csr .satp).trans hSatp, by rw [sent_add, hSnt, List.append_nil, ← S.sent N, hUart]⟩

/-- **Circuit Closure 2 (`IsolationLimits.a_stops_b` eliminated on `coreClint`):**
    even when Domain A immediately traps on `ebreak`, the kernel contains the fault, switches to
    Domain B, and Domain B runs `domBPayload` to completion, halting within `720,000` cycles with
    `"REJ_REJ_MMU_OK\n"` and staying halted forever after, for arbitrary `bg`, initial GPRs, and `ext`. -/
theorem core_preempt_a_stops_b_B_prints_ok {s : State RC M} {bg : BitVec 64 → BitVec 8}
    (h : OverlayCore s [encEbreak] domBPayload bg) (ext : Nat → BitVec 1) :
    ∃ c, c ≤ 720000 ∧ ∀ d, c ≤ d →
      (base (run d ext s)).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
      (base (run d ext s)).reg (.csr .satp) = SATP_DOMB ∧
      sent d ext s = textRej ++ textRej ++ textMmu ++ textOk := by
  obtain ⟨hMemEq, hRc⟩ := overlayPrograms_self (by decide) (by decide) h
  obtain ⟨t, S⟩ := clintSchedule_exists hRc ext
  obtain ⟨_, N, hNLe, hHalt, hMie, hSatp, hUart⟩ :=
    preempt_a_stops_b_B_prints_ok (initMem s) (initRegs s) S.valid
  rw [← hMemEq] at hHalt hMie hSatp hUart
  refine ⟨t N, Nat.le_trans (S.bound N) (by omega), fun d hd => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨hP, hR, hSnt⟩ := clint_halted_stays (S.sync N) hHalt hMie k (fun i => ext (t N + i))
  rw [← run_add] at hP hR
  exact ⟨hP, (hR.csr .satp).trans hSatp, by rw [sent_add, hSnt, List.append_nil, ← S.sent N, hUart]⟩

/-- **Circuit Closure 3 (`IsolationLimits.forged_text` eliminated on `coreClint`):**
    when Domain A runs `loads0`, Domain A emits zero UART bytes before Domain B starts (no forged
    `"MMU_"` banner), and Domain B runs `domBPayload` to completion within `720,000` cycles, printing
    `"REJ_REJ_MMU_OK\n"` and staying halted forever after. -/
theorem core_preempt_forged_text_eliminated {s : State RC M} {bg : BitVec 64 → BitVec 8}
    (h : OverlayCore s PhysProofOS.Isolation.loads0 domBPayload bg) (ext : Nat → BitVec 1) :
    ∃ t c, ClintSchedule s ext t ∧ CoreClintBStarts s ext t 9393 ∧ sent (t 9393) ext s = [] ∧
      c ≤ 720000 ∧ ∀ d, c ≤ d →
        (base (run d ext s)).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
        (base (run d ext s)).reg (.csr .satp) = SATP_DOMB ∧
        sent d ext s = textRej ++ textRej ++ textMmu ++ textOk := by
  obtain ⟨hMemEq, hRc⟩ := overlayPrograms_self (by decide) (by decide) h
  obtain ⟨t, S⟩ := clintSchedule_exists hRc ext
  obtain ⟨hB9393, hSilent, N, hNLe, hHalt, hMie, hSatp, hUart⟩ :=
    preempt_forged_text_eliminated (initMem s) (initRegs s) S.valid
  rw [← hMemEq] at hB9393 hSilent hHalt hMie hSatp hUart
  refine ⟨t, t N, S, (coreClintBStarts_iff S 9393).mpr hB9393, by rw [← S.sent 9393, hSilent],
    Nat.le_trans (S.bound N) (by omega), fun d hd => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨hP, hR, hSnt⟩ := clint_halted_stays (S.sync N) hHalt hMie k (fun i => ext (t N + i))
  rw [← run_add] at hP hR
  exact ⟨hP, (hR.csr .satp).trans hSatp, by rw [sent_add, hSnt, List.append_nil, ← S.sent N, hUart]⟩

/-- **Circuit Closure 4 (`IsolationLimits.tampered_message_accepted` eliminated on `coreClint`):**
    when Domain A sends `1` (`sends1`) and Domain B verifies `2^61` (`flips`, bit 0 + bit 61 flipped),
    `coreClint` rejects with `a0 = -1#64` (NOT `1#64`!) and zero UART output after `"IPC_"`, halting
    within `712,500` cycles and staying halted forever after, for arbitrary `bg`, initial GPRs, and `ext`. -/
theorem core_preempt_tampered_rejected {s : State RC M} {bg : BitVec 64 → BitVec 8}
    (h : OverlayCore s PhysProofOS.Isolation.sends1 PhysProofOS.Isolation.flips bg) (ext : Nat → BitVec 1) :
    ∃ c, c ≤ 712500 ∧ ∀ d, c ≤ d →
      (base (run d ext s)).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
      (base (run d ext s)).reg (.csr .satp) = SATP_DOMB ∧
      (base (run d ext s)).mem .regs 10#5 = -1#64 ∧
      sent d ext s = textIpc := by
  obtain ⟨hMemEq, hRc⟩ := overlayPrograms_self (by decide) (by decide) h
  obtain ⟨t, S⟩ := clintSchedule_exists hRc ext
  obtain ⟨j, N, _, hNLe, _, hHalt, hMie, hSatp, hA0, hUart⟩ :=
    preempt_tampered_rejected (initMem s) (initRegs s) S.valid
  rw [← hMemEq] at hHalt hMie hSatp hA0 hUart
  refine ⟨t N, Nat.le_trans (S.bound N) (by omega), fun d hd => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨hP, hR, hSnt⟩ := clint_halted_stays (S.sync N) hHalt hMie k (fun i => ext (t N + i))
  rw [← run_add] at hP hR
  exact ⟨hP, (hR.csr .satp).trans hSatp, (hR.regs 10#5 (by decide)).trans hA0,
    by rw [sent_add, hSnt, List.append_nil, ← S.sent N, hUart]⟩

/-- **Circuit Closure 5 (Reset-Clean Stage-3 End-to-End Boot on `coreClint`):**
    with `domAPayload` and `domBPayload` overlaid onto arbitrary background DRAM `bg` and arbitrary
    initial register-file contents, `coreClint` boots reset-cleanly under arbitrary external interrupts
    `ext`, halts within `723,750` cycles with full `"IPC_MAC_REJ_MMU_OK\n"`, `mem[0x80003000] = 0xFE`,
    `readU64 mem 0x80005000 = 1`, and stays halted forever after. -/
theorem core_preempt_demo_boots_ok {s : State RC M} {bg : BitVec 64 → BitVec 8}
    (h : OverlayCore s domAPayload domBPayload bg) (ext : Nat → BitVec 1) :
    ∃ c, c ≤ 723750 ∧ ∀ d, c ≤ d →
      (base (run d ext s)).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
      (base (run d ext s)).reg (.csr .satp) = SATP_DOMB ∧
      sent d ext s = expectedUartStage3 ∧
      ramByte (base (run d ext s)) 0x80003000#64 = 0xFE#8 ∧
      readU64 (ramByte (base (run d ext s))) 0x80005000#64 = 1#64 := by
  obtain ⟨hMemEq, hRc⟩ := overlayPrograms_self (by decide) (by decide) h
  obtain ⟨t, S⟩ := clintSchedule_exists hRc ext
  obtain ⟨N, hNLe, hHalt, hMie, hSatp, hUart, hByteA, hDataB⟩ :=
    preempt_demo_prints_stage3 (initMem s) (initRegs s) S.valid
  rw [← hMemEq] at hHalt hMie hSatp hUart hByteA hDataB
  refine ⟨t N, Nat.le_trans (S.bound N) (by omega), fun d hd => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨hP, hR, hSnt⟩ := clint_halted_stays (S.sync N) hHalt hMie k (fun i => ext (t N + i))
  rw [← run_add] at hP hR
  have hReadB : readU64 (ramByte (base (run (t N + k) ext s))) 0x80005000#64 =
      readU64 (afterClint N (initMem s) (initRegs s) (schedSamples ext t)).irq.base.mem 0x80005000#64 := by
    unfold readU64
    rw [hR.ram _ (by decide), hR.ram _ (by decide), hR.ram _ (by decide), hR.ram _ (by decide),
        hR.ram _ (by decide), hR.ram _ (by decide), hR.ram _ (by decide), hR.ram _ (by decide)]
  exact ⟨hP, (hR.csr .satp).trans hSatp, by rw [sent_add, hSnt, List.append_nil, ← S.sent N, hUart],
    (hR.ram _ (by decide)).trans hByteA, hReadB.trans hDataB⟩

end PhysProofSystem.CorePreemptIsolation
