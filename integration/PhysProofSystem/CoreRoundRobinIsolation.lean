import PhysProofOS.RoundRobinIsolation
import PhysProofSystem.CorePreemptIsolation

/-!
# PhysProofSystem.CoreRoundRobinIsolation — multi-switch preemptive round-robin isolation & bidirectional liveness on `Core64Clint`

Lifts every theorem of `PhysProofOS.RoundRobinIsolation` onto the RTL-level RV64IM+Sv39+PMP+CLINT
circuit `PhysProofSoC.Core64Clint.coreClint` via `PhysProofSoC.Core64Clint.clint_runs`:

* **Reset-clean circuit state (`RRResetCleanCore s`):** only the circuit flip-flops start at reset
  (`s.reg r = coreClint.init r`) and the 1,288-byte kernel ROM `bootStage3RoundRobinRom` is loaded
  at `0x8000_0000`. All remaining DRAM (Vault, both domains, all 6 Sv39 page-table pages, scheduler
  metadata, `CTX_A`/`CTX_B`, unused DRAM) and all 32 register-file slots `x0..x31` are arbitrary.
* **Multi-switch invariant & integrity (`core_roundRobin_inv`, `core_roundRobin_integrity`):**
  across arbitrarily many `A ↔ B` switches, ROM, both code pages, and all unused DRAM stay equal
  to reset forever; from `RR_BOOT_STEPS = 9546` onwards, all 6 Sv39 page-table pages equal
  `cleanPtMem` and Vault canary/keys stay intact; while `d` runs without `d.other` entering U-mode,
  `d.other.own` and `CTX_{d.other}` stay untouched, and when `d = .B` the IPC mailbox stays
  unchanged at every user/halted boundary.
* **Bit-for-bit context preservation (`core_roundRobin_context_preserved`):** whenever Domain `d`
  is preempted by the CLINT timer at instruction `k ≥ 9546` and next resumes in U-mode at `k' > k`
  after Domain `d.other` runs arbitrarily, `pc = legalEpc pc_k`, all 31 GPRs `x1..x31` are restored
  bit-for-bit identically, `mscratch = 0`, and all bytes of `d.own` (plus the mailbox when `d = .A`)
  are preserved.
* **Multi-switch confidentiality (`core_roundRobin_A_learns_nothing`,
  `core_roundRobin_B_learns_only_the_message`):** across arbitrarily many `A ↔ B` switches (with
  possibly unequal step counts for the other domain), under explicit lockstep timer-expiry alignment
  (`hTicks`) on the observed domain's own user steps (and matching mailbox `(msg, tag)` for Domain B
  on first entry `hMb0` and on each resume `hMbResume`), Domain A learns nothing of Domain B and
  Domain B learns only the message and when it arrives.
* **Strict `< 2^61 - 1` authenticity (`core_roundRobin_strict_authenticity`):** refuses candidates
  `≥ 2^61 - 1` (`a0 = -1`, silent UART), confirms (`a0 = 1`, `"MAC_"`) iff Domain A sent a valid
  message `< 2^61 - 1` and `mask = 0`, and rejects (`a0 = 0`, `"REJ_"`) otherwise.
* **Bidirectional starvation defense (`core_roundRobin_a_loops_b_still_runs`,
  `core_roundRobin_b_loops_a_still_runs`):** for EVERY reset-clean circuit and EVERY external
  interrupt stream `ext`, neither domain can starve the other — Domain B is guaranteed to start
  within `17,964` instructions (`≤ 1,347,300` cycles), and whenever Domain B runs at `jB` with
  `mtimecmp` armed at `armB` while Domain A has not exited (subject to the `2^64` tick-wrap guard
  `hBound`), Domain A is guaranteed to resume by `jA ≤ max jB (armB + 8192) + 265` (i.e., within
  `8,457` instructions from a fresh quantum `armB = jB`).

What this does not say:
* **Fixed public MAC keys:** the two Wegman–Carter message keys (`STAGE3_WC_K1`, `STAGE3_WC_K2`) are
  fixed constants in the public ROM image, so "confirms iff A sent" says nothing against someone who
  knows them.
* **Serial (UART) output:** the secrecy theorems (`core_roundRobin_A_learns_nothing`,
  `core_roundRobin_B_learns_only_the_message`) do not compare the serial (UART) output — neither user
  program can read it, but an observer of the serial line sees when messages are sent and checked.
* **Timing side channels & timer alignment:** confidentiality compares instruction boundaries
  `t (s1 N)` / `t (s2 N)`, not wall-clock cycle counts; timer-expiry alignment (`hTicks`) on the
  observed domain's steps is an explicit hypothesis, and for Domain B equal mailbox arrival
  (`hMb0`, `hMbResume`) is assumed so Domain B learns only the message and when it arrives.
* **Intra-instruction cycles & TLB:** RAM/register properties are stated at instruction boundaries
  `t k` (each instruction takes `1..75` cycles); halted closures persist across every clock cycle
  `d ≥ c`; `Core64Clint` is TLB-free.
* **Committed Verilog & EDA tools:** `Hdl.Module.verilog` is proved sound for `Core64Clint.verilog`
  within its Lean IEEE 1364-2005 subset limits (`Core64PrinterSound.lean`), while byte-for-byte
  equality with `silicon/rtl/pp_rv64im_clint_core.v` and Verilator/EDA behavior are checked
  externally by `core_clint_lockstep.py` and `core_kernel_verilog.py`.
-/

namespace PhysProofSystem.CoreRoundRobinIsolation

open PhysProofISA.Rv64 hiding run
open PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq PhysProofISA.Stage3Clint
open PhysProofOS.Stage3Sv39Ipc PhysProofOS.RoundRobin
open PhysProofOS.PreemptStrict (afterClint ValidSchedule inPtPages cleanPtMem
  textMac textRej P61_BV SENTINEL_TAG inMailbox)
open PhysProofOS.Isolation (Dom)
open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R M Csr Rel ramByte)
open PhysProofSoC.Core64Clint
open PhysProofSystem.CorePreemptIsolation (initMem initRegs resetCleanCore_sync ClintSchedule
  schedSamples clint_halted_stays CoreClintRunning)

/-! ### Reset-clean circuit state for `bootStage3RoundRobinRom` -/

/-- The CLINT processor has just been reset (`s.reg r = coreClint.init r`) and its DRAM holds
    `bootStage3RoundRobinRom` at `0x8000_0000`. All other DRAM bytes (Vault, both domains, all 6
    Sv39 page-table pages, scheduler metadata, `CTX_A`/`CTX_B`, unused DRAM) and all 32
    register-file slots are completely arbitrary. -/
structure RRResetCleanCore (s : State RC M) : Prop where
  reset : ∀ {w} (r : RC w), s.reg r = coreClint.init r
  rom   : RRRomLoaded (ramByte (base s))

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

private theorem dram_of_ctx {d : Dom} {a : BitVec 64} (h : inCtx d a = true) : inDram a = true := by
  rw [inCtx_iff] at h; cases d <;> exact dram_of_bounds (by omega) (by omega)

private theorem dram_of_mb {a : BitVec 64} (h : inMailbox a = true) : inDram a = true := by
  unfold inMailbox at h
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

/-- Non-vacuity: for EVERY DRAM image `mem` with `RRRomLoaded mem` and EVERY initial register file
    `r0` (arbitrary values in all 32 slots), there exists an `RRResetCleanCore` circuit `s`. -/
theorem rrResetCleanCore_exists (mem : BitVec 64 → BitVec 8) (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) :
    ∃ s : State RC M, RRResetCleanCore s ∧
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
  have hRomS : RRRomLoaded (ramByte (base s)) := fun i hi => by
    have hb : ∀ j, j < 4 → inDram (rrPcOf i + BitVec.ofNat 64 j) = true := fun j hj =>
      dram_of_bounds (by unfold rrPcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
                     (by unfold rrPcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have h0 := hRam _ (by have := hb 0 (by decide); rwa [BitVec.add_zero] at this)
    unfold readU32
    rw [h0, hRam _ (hb 1 (by decide)), hRam _ (hb 2 (by decide)), hRam _ (hb 3 (by decide))]
    exact hRom i hi
  exact ⟨s, ⟨fun _ => rfl, hRomS⟩, hRam, fun _ => rfl⟩

/-- Every `RRResetCleanCore` execution has a `ClintSchedule` for every external line stream `ext`. -/
theorem rrClintSchedule_exists {s : State RC M} (h : RRResetCleanCore s) (ext : Nat → BitVec 1) :
    ∃ t, ClintSchedule s ext t := by
  have hTick : s.reg .tick = 0#64 := h.reset .tick
  obtain ⟨t, t0, t1, t2⟩ := clint_runs (resetCleanCore_sync h.reset) ext
  simp only [hTick, BitVec.zero_add] at t2
  exact ⟨t, t0, t1, fun n => (t2 n).1, fun n => (t2 n).2⟩

theorem coreClintRunning_rr_iff {s : State RC M} {m : ClintState} (h : SyncClint s m) (d : Dom) :
    CoreClintRunning d s ↔ RRRunning d m := by
  unfold CoreClintRunning RRRunning
  rw [h.irq.core.rel.priv, h.irq.core.rel.csr]; rfl

/-! ### 1. Reset-Clean Multi-Switch Invariant & Integrity on `coreClint` -/

/-- **Reset-clean multi-switch invariant on `coreClint`:** at every instruction boundary `t k`,
    either the processor is booting (`k < 9546`, M-mode, unhalted) or it satisfies `RRPhase`
    (executing Domain A or B in U-mode, inside a bounded `≤ 132`-step M-mode handler, or halted
    with `mie = 0`). -/
theorem core_roundRobin_inv {s : State RC M} (h : RRResetCleanCore s) {ext : Nat → BitVec 1}
    {t : Nat → Nat} (S : ClintSchedule s ext t) (k : Nat) :
    (k < RR_BOOT_STEPS ∧ (base (run (t k) ext s)).reg .priv = PRIV_M ∧
      (base (run (t k) ext s)).reg .phase ≠ PhysProofSoC.Core64.Phase.halted) ∨
    (RR_BOOT_STEPS ≤ k ∧ RRPhase (initMem s) (initRegs s) (schedSamples ext t) k) := by
  rcases roundRobin_inv (initMem s) h.rom (initRegs s) (schedSamples ext t) k with ⟨h1, h2, h3⟩ | hPost
  · refine .inl ⟨h1, (S.sync k).irq.core.rel.priv.trans h2, ?_⟩
    have hp := (S.sync k).irq.core.phase; rw [h3] at hp; rw [hp]; decide
  · exact .inr hPost

/-- **Reset-clean memory, page-table, context-slot & Vault integrity on `coreClint`:**
    at every instruction boundary `t k`, for ANY `RRResetCleanCore s` and ANY `ext`:
    1. ROM, both domains' code pages, and ALL unused DRAM equal their reset contents forever.
    2. From `RR_BOOT_STEPS = 9546` onwards, all 6 Sv39 page-table pages equal `cleanPtMem` and
       Vault canary (`0xA5`), `K1`, and `K2` are intact.
    3. Across any interval `[j0, k]` starting in `CoreClintRunning d` where `d.other` does not enter
       U-mode, neither `d.other.own` nor `CTX_{d.other}` changes; and when `d = .B`, the IPC mailbox
       stays unchanged at every user/halted boundary. -/
theorem core_roundRobin_integrity {s : State RC M} (h : RRResetCleanCore s) {ext : Nat → BitVec 1}
    {t : Nat → Nat} (S : ClintSchedule s ext t) (k : Nat) :
    (∀ a, Dom.A.code a = true ∨ Dom.B.code a = true ∨ inRRRomBytes a = true ∨ inUnusedDramRR a = true →
      ramByte (base (run (t k) ext s)) a = ramByte (base s) a) ∧
    (RR_BOOT_STEPS ≤ k →
      (∀ a, inPtPages a = true → ramByte (base (run (t k) ext s)) a = cleanPtMem a) ∧
      ramByte (base (run (t k) ext s)) STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
      readU64 (ramByte (base (run (t k) ext s))) STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1 ∧
      readU64 (ramByte (base (run (t k) ext s))) STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2) ∧
    (∀ d j0, RR_BOOT_STEPS ≤ j0 → j0 ≤ k → CoreClintRunning d (run (t j0) ext s) →
      (∀ i, j0 ≤ i → i < k → ¬ CoreClintRunning d.other (run (t i) ext s)) →
      (∀ a, d.other.own a = true ∨ inCtx d.other a = true →
        ramByte (base (run (t k) ext s)) a = ramByte (base (run (t j0) ext s)) a) ∧
      (d = .B →
        ((base (run (t k) ext s)).reg .priv = PRIV_U ∨
         (base (run (t k) ext s)).reg .phase = PhysProofSoC.Core64.Phase.halted) →
        ∀ a, inMailbox a = true →
          ramByte (base (run (t k) ext s)) a = ramByte (base (run (t j0) ext s)) a)) := by
  have hI := roundRobin_integrity (initMem s) h.rom (initRegs s) (schedSamples ext t) k
  refine ⟨fun a ha => ?_, fun hk => ?_, fun d j0 hj0 hle hRun0 hNo => ?_⟩
  · have hd : inDram a = true := by
      rcases ha with h1 | h1 | h1 | h1
      · exact dram_of_domOwn (d := .A) (by unfold Dom.own; rw [h1]; rfl)
      · exact dram_of_domOwn (d := .B) (by unfold Dom.own; rw [h1]; rfl)
      · rw [inRRRomBytes_iff] at h1; exact dram_of_bounds h1.1 (by omega)
      · unfold inUnusedDramRR at h1; simp only [Bool.and_eq_true] at h1; exact h1.1
    rw [(S.sync k).irq.core.rel.ram a hd]; exact hI.1 a ha
  · obtain ⟨hPt, hCan, hK1, hK2⟩ := hI.2.1 hk
    exact ⟨fun a ha => by rw [(S.sync k).irq.core.rel.ram a (dram_of_pt ha)]; exact hPt a ha,
      by rw [(S.sync k).irq.core.rel.ram _ (by decide)]; exact hCan,
      by rw [readU64_ram_eq (S.sync k) (by decide) (by decide)]; exact hK1,
      by rw [readU64_ram_eq (S.sync k) (by decide) (by decide)]; exact hK2⟩
  · have hU0 := rr_phase_of_running (rr_course h.rom (initRegs s) (schedSamples ext t) j0 hj0)
      ((coreClintRunning_rr_iff (S.sync j0) d).mp hRun0)
    have hSub := hI.2.2 d j0 hle hU0 (fun i h1 h2 hr => hNo i h1 h2 ((coreClintRunning_rr_iff (S.sync i) d.other).mpr hr))
    refine ⟨fun a ha => ?_, fun hdB hBdy a ha => ?_⟩
    · have hd : inDram a = true := ha.elim dram_of_domOwn dram_of_ctx
      rw [(S.sync k).irq.core.rel.ram a hd, (S.sync j0).irq.core.rel.ram a hd]
      exact hSub.1 a ha
    · have hBdyIsa :
          (afterClint k (initMem s) (initRegs s) (schedSamples ext t)).irq.base.privMode = PRIV_U ∨
          (afterClint k (initMem s) (initRegs s) (schedSamples ext t)).irq.base.halted = true := by
        rcases hBdy with hp | hh
        · exact .inl ((S.sync k).irq.core.rel.priv.symm.trans hp)
        · right
          have hph := (S.sync k).irq.core.phase
          rw [hh] at hph
          cases hH : (afterClint k (initMem s) (initRegs s) (schedSamples ext t)).irq.base.halted
          · rw [hH] at hph; exact absurd hph (by decide)
          · rfl
      have hd : inDram a = true := dram_of_mb ha
      rw [(S.sync k).irq.core.rel.ram a hd, (S.sync j0).irq.core.rel.ram a hd]
      exact hSub.2 hdB hBdyIsa a ha

/-! ### 2. Bit-for-Bit Context Save/Restore Soundness on `coreClint` -/

/-- **Bit-for-bit context save/restore soundness on `coreClint`:**
    whenever Domain `d` is executing at instruction `k ≥ 9546`, gets preempted by the CLINT timer
    (`BitVec.ult (BitVec.ofNat 64 (t k)) ((run (t k) ext s).reg .mtimecmp) = false`), and next
    resumes in Domain `d` at instruction `k' > k` after Domain `d.other` executes arbitrarily:
    1. `pc` is restored to `legalEpc pc_k`,
    2. ALL 31 GPRs `x1..x31` are restored bit-for-bit identically,
    3. `mscratch = 0`,
    4. ALL bytes of `d.own` are bit-for-bit identical, and for `d = .A`, the IPC mailbox too. -/
theorem core_roundRobin_context_preserved {s : State RC M} (h : RRResetCleanCore s)
    {ext : Nat → BitVec 1} {t : Nat → Nat} (S : ClintSchedule s ext t) (d : Dom) {k k' : Nat}
    (hk : RR_BOOT_STEPS ≤ k)
    (hRun : CoreClintRunning d (run (t k) ext s))
    (hTick : BitVec.ult (BitVec.ofNat 64 (t k)) ((run (t k) ext s).reg .mtimecmp) = false)
    (hlt : k < k')
    (hNext : CoreClintRunning d (run (t k') ext s))
    (hFirst : ∀ i, k < i → i < k' → ¬ CoreClintRunning d (run (t i) ext s)) :
    (base (run (t k') ext s)).reg .pc = legalEpc ((base (run (t k) ext s)).reg .pc) ∧
    (∀ r, r ≠ 0#5 → (base (run (t k') ext s)).mem .regs r = (base (run (t k) ext s)).mem .regs r) ∧
    (base (run (t k') ext s)).reg (.csr .mscratch) = 0#64 ∧
    (∀ a, d.own a = true → ramByte (base (run (t k') ext s)) a = ramByte (base (run (t k) ext s)) a) ∧
    (d = .A → ∀ a, inMailbox a = true → ramByte (base (run (t k') ext s)) a = ramByte (base (run (t k) ext s)) a) := by
  have hTickIsa : BitVec.ult (schedSamples ext t k).tick
      (afterClint k (initMem s) (initRegs s) (schedSamples ext t)).mtimecmp = false := by
    rw [← (S.sync k).mtimecmp]; exact hTick
  obtain ⟨_, hPc, hRegs, hMsc, hOwn, hMb⟩ :=
    roundRobin_context_preserved h.rom (initRegs s) (schedSamples ext t) d hk
      ((coreClintRunning_rr_iff (S.sync k) d).mp hRun) hTickIsa hlt
      ((coreClintRunning_rr_iff (S.sync k') d).mp hNext)
      (fun i h1 h2 hr => hFirst i h1 h2 ((coreClintRunning_rr_iff (S.sync i) d).mpr hr))
  refine ⟨by rw [(S.sync k').irq.core.rel.pc, (S.sync k).irq.core.rel.pc]; exact hPc,
    fun r hr => by rw [(S.sync k').irq.core.rel.regs r hr, (S.sync k).irq.core.rel.regs r hr]; exact hRegs r,
    by rw [(S.sync k').irq.core.rel.csr .mscratch]; exact hMsc,
    fun a ha => by rw [(S.sync k').irq.core.rel.ram a (dram_of_domOwn ha), (S.sync k).irq.core.rel.ram a (dram_of_domOwn ha)]; exact hOwn a ha,
    fun hA a ha => by rw [(S.sync k').irq.core.rel.ram a (dram_of_mb ha), (S.sync k).irq.core.rel.ram a (dram_of_mb ha)]; exact hMb hA a ha⟩

/-! ### 3. Multi-Switch Confidentiality on `coreClint` -/

/-- Circuit-level Domain-`d` observable U-mode state equivalence across arbitrarily many switches. -/
structure CoreRRDomViewEq (d : Dom) (s1 s2 : State RC M) : Prop where
  run1     : CoreClintRunning d s1
  run2     : CoreClintRunning d s2
  pc       : (base s1).reg .pc = (base s2).reg .pc
  regs     : ∀ r, r ≠ 0#5 → (base s1).mem .regs r = (base s2).mem .regs r
  mscratch : (base s1).reg (.csr .mscratch) = (base s2).reg (.csr .mscratch)
  own      : ∀ a, d.own a = true → ramByte (base s1) a = ramByte (base s2) a
  mb       : ∀ a, inMailbox a = true → ramByte (base s1) a = ramByte (base s2) a

private theorem coreRRDomViewEq_of {d : Dom} {s1 s2 : State RC M} {m1 m2 : ClintState}
    (h1 : SyncClint s1 m1) (h2 : SyncClint s2 m2) (e : RRDomViewEq d m1 m2) :
    CoreRRDomViewEq d s1 s2 where
  run1 := (coreClintRunning_rr_iff h1 d).mpr ⟨e.user1.priv, e.user1.satp⟩
  run2 := (coreClintRunning_rr_iff h2 d).mpr ⟨e.user2.priv, e.user2.satp⟩
  pc := by rw [h1.irq.core.rel.pc, h2.irq.core.rel.pc]; exact e.pc
  regs r hr := by rw [h1.irq.core.rel.regs r hr, h2.irq.core.rel.regs r hr, e.regs]
  mscratch := by rw [h1.irq.core.rel.csr .mscratch, h2.irq.core.rel.csr .mscratch]; exact e.user1.mscratch.trans e.user2.mscratch.symm
  own a ha := by rw [h1.irq.core.rel.ram a (dram_of_domOwn ha), h2.irq.core.rel.ram a (dram_of_domOwn ha)]; exact e.own a ha
  mb a ha := by rw [h1.irq.core.rel.ram a (dram_of_mb ha), h2.irq.core.rel.ram a (dram_of_mb ha)]; exact e.mb a ha

/-- **Multi-switch confidentiality for Domain A on `coreClint`:**
    across arbitrarily many `A ↔ B` preemptive context switches (with completely arbitrary Domain B,
    unused DRAM, initial register files, and possibly unequal Domain B run lengths between switches),
    under explicit lockstep timer-expiry alignment on Domain A's own user steps `i < N`, Domain A's
    entire observable circuit state (`pc`, all 31 GPRs `x1..x31`, `mscratch`, `Dom.A.own`, and
    mailbox) is bit-for-bit identical at `(t1 (s1 N), t2 (s2 N))`. -/
theorem core_roundRobin_A_learns_nothing {c1 c2 : State RC M}
    (h1 : RRResetCleanCore c1) (h2 : RRResetCleanCore c2)
    (hA : ∀ a, Dom.A.own a = true → ramByte (base c1) a = ramByte (base c2) a)
    {ext1 ext2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (S1 : ClintSchedule c1 ext1 t1) (S2 : ClintSchedule c2 ext2 t2)
    (s1 s2 : Nat → Nat) (N : Nat)
    (h01 : s1 0 = RR_BOOT_STEPS) (h02 : s2 0 = RR_BOOT_STEPS)
    (hSeq1 : ∀ i, i < N → s1 i < s1 (i + 1) ∧ CoreClintRunning .A (run (t1 (s1 (i + 1))) ext1 c1) ∧
      (∀ k, s1 i < k → k < s1 (i + 1) → ¬ CoreClintRunning .A (run (t1 k) ext1 c1)))
    (hSeq2 : ∀ i, i < N → s2 i < s2 (i + 1) ∧ CoreClintRunning .A (run (t2 (s2 (i + 1))) ext2 c2) ∧
      (∀ k, s2 i < k → k < s2 (i + 1) → ¬ CoreClintRunning .A (run (t2 k) ext2 c2)))
    (hTicks : ∀ i, i < N →
      BitVec.ult (BitVec.ofNat 64 (t1 (s1 i))) ((run (t1 (s1 i)) ext1 c1).reg .mtimecmp) =
      BitVec.ult (BitVec.ofNat 64 (t2 (s2 i))) ((run (t2 (s2 i)) ext2 c2).reg .mtimecmp)) :
    CoreRRDomViewEq .A (run (t1 (s1 N)) ext1 c1) (run (t2 (s2 N)) ext2 c2) := by
  have e := roundRobin_A_learns_nothing h1.rom h2.rom hA (initRegs c1) (initRegs c2)
    (schedSamples ext1 t1) (schedSamples ext2 t2) s1 s2 N h01 h02
    (fun i hi => ⟨(hSeq1 i hi).1, (coreClintRunning_rr_iff (S1.sync _) .A).mp (hSeq1 i hi).2.1,
      fun k h1k h2k hr => (hSeq1 i hi).2.2 k h1k h2k ((coreClintRunning_rr_iff (S1.sync _) .A).mpr hr)⟩)
    (fun i hi => ⟨(hSeq2 i hi).1, (coreClintRunning_rr_iff (S2.sync _) .A).mp (hSeq2 i hi).2.1,
      fun k h1k h2k hr => (hSeq2 i hi).2.2 k h1k h2k ((coreClintRunning_rr_iff (S2.sync _) .A).mpr hr)⟩)
    (fun i hi => by rw [← (S1.sync (s1 i)).mtimecmp, ← (S2.sync (s2 i)).mtimecmp]; exact hTicks i hi)
  exact coreRRDomViewEq_of (S1.sync _) (S2.sync _) e

/-- **Multi-switch confidentiality for Domain B on `coreClint`:**
    across arbitrarily many `B ↔ A` preemptive context switches (with completely arbitrary Domain A,
    unused DRAM, and initial register files), under explicit lockstep timer-expiry alignment on
    Domain B's own user steps `i < N` and matching mailbox `(msg, tag)` on first entry and on each
    resume after a timer switch-out, Domain B's entire observable circuit state (`pc`, all 31 GPRs
    `x1..x31`, `mscratch`, `Dom.B.own`, and mailbox) is bit-for-bit identical. -/
theorem core_roundRobin_B_learns_only_the_message {c1 c2 : State RC M}
    (h1 : RRResetCleanCore c1) (h2 : RRResetCleanCore c2)
    (hB : ∀ a, Dom.B.own a = true → ramByte (base c1) a = ramByte (base c2) a)
    {ext1 ext2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (S1 : ClintSchedule c1 ext1 t1) (S2 : ClintSchedule c2 ext2 t2)
    (s1 s2 : Nat → Nat) (N : Nat)
    (hStart1 : CoreClintRunning .B (run (t1 (s1 0)) ext1 c1) ∧
      ∀ k, k < s1 0 → ¬ CoreClintRunning .B (run (t1 k) ext1 c1))
    (hStart2 : CoreClintRunning .B (run (t2 (s2 0)) ext2 c2) ∧
      ∀ k, k < s2 0 → ¬ CoreClintRunning .B (run (t2 k) ext2 c2))
    (hSeq1 : ∀ i, i < N → s1 i < s1 (i + 1) ∧ CoreClintRunning .B (run (t1 (s1 (i + 1))) ext1 c1) ∧
      (∀ k, s1 i < k → k < s1 (i + 1) → ¬ CoreClintRunning .B (run (t1 k) ext1 c1)))
    (hSeq2 : ∀ i, i < N → s2 i < s2 (i + 1) ∧ CoreClintRunning .B (run (t2 (s2 (i + 1))) ext2 c2) ∧
      (∀ k, s2 i < k → k < s2 (i + 1) → ¬ CoreClintRunning .B (run (t2 k) ext2 c2)))
    (hTicks : ∀ i, i < N →
      BitVec.ult (BitVec.ofNat 64 (t1 (s1 i))) ((run (t1 (s1 i)) ext1 c1).reg .mtimecmp) =
      BitVec.ult (BitVec.ofNat 64 (t2 (s2 i))) ((run (t2 (s2 i)) ext2 c2).reg .mtimecmp))
    (hMb0 : readU64 (ramByte (base (run (t1 (s1 0)) ext1 c1))) STAGE3_IPC_MSG_ADDR =
            readU64 (ramByte (base (run (t2 (s2 0)) ext2 c2))) STAGE3_IPC_MSG_ADDR ∧
            readU64 (ramByte (base (run (t1 (s1 0)) ext1 c1))) STAGE3_IPC_TAG_ADDR =
            readU64 (ramByte (base (run (t2 (s2 0)) ext2 c2))) STAGE3_IPC_TAG_ADDR)
    (hMbResume : ∀ i, i < N →
      BitVec.ult (BitVec.ofNat 64 (t1 (s1 i))) ((run (t1 (s1 i)) ext1 c1).reg .mtimecmp) = false →
      readU64 (ramByte (base (run (t1 (s1 (i + 1))) ext1 c1))) STAGE3_IPC_MSG_ADDR =
      readU64 (ramByte (base (run (t2 (s2 (i + 1))) ext2 c2))) STAGE3_IPC_MSG_ADDR ∧
      readU64 (ramByte (base (run (t1 (s1 (i + 1))) ext1 c1))) STAGE3_IPC_TAG_ADDR =
      readU64 (ramByte (base (run (t2 (s2 (i + 1))) ext2 c2))) STAGE3_IPC_TAG_ADDR) :
    CoreRRDomViewEq .B (run (t1 (s1 N)) ext1 c1) (run (t2 (s2 N)) ext2 c2) := by
  have e := roundRobin_B_learns_only_the_message h1.rom h2.rom hB (initRegs c1) (initRegs c2)
    (schedSamples ext1 t1) (schedSamples ext2 t2) s1 s2 N
    ⟨(coreClintRunning_rr_iff (S1.sync _) .B).mp hStart1.1,
      fun k hk hr => hStart1.2 k hk ((coreClintRunning_rr_iff (S1.sync _) .B).mpr hr)⟩
    ⟨(coreClintRunning_rr_iff (S2.sync _) .B).mp hStart2.1,
      fun k hk hr => hStart2.2 k hk ((coreClintRunning_rr_iff (S2.sync _) .B).mpr hr)⟩
    (fun i hi => ⟨(hSeq1 i hi).1, (coreClintRunning_rr_iff (S1.sync _) .B).mp (hSeq1 i hi).2.1,
      fun k h1k h2k hr => (hSeq1 i hi).2.2 k h1k h2k ((coreClintRunning_rr_iff (S1.sync _) .B).mpr hr)⟩)
    (fun i hi => ⟨(hSeq2 i hi).1, (coreClintRunning_rr_iff (S2.sync _) .B).mp (hSeq2 i hi).2.1,
      fun k h1k h2k hr => (hSeq2 i hi).2.2 k h1k h2k ((coreClintRunning_rr_iff (S2.sync _) .B).mpr hr)⟩)
    (fun i hi => by rw [← (S1.sync (s1 i)).mtimecmp, ← (S2.sync (s2 i)).mtimecmp]; exact hTicks i hi)
    ⟨by rw [← readU64_ram_eq (S1.sync _) (by decide) (by decide), ← readU64_ram_eq (S2.sync _) (by decide) (by decide)]; exact hMb0.1,
     by rw [← readU64_ram_eq (S1.sync _) (by decide) (by decide), ← readU64_ram_eq (S2.sync _) (by decide) (by decide)]; exact hMb0.2⟩
    (fun i hi hT => by
      have hTc : BitVec.ult (BitVec.ofNat 64 (t1 (s1 i))) ((run (t1 (s1 i)) ext1 c1).reg .mtimecmp) = false := by
        rw [(S1.sync (s1 i)).mtimecmp]; exact hT
      have hM := hMbResume i hi hTc
      exact ⟨by rw [← readU64_ram_eq (S1.sync _) (by decide) (by decide), ← readU64_ram_eq (S2.sync _) (by decide) (by decide)]; exact hM.1,
             by rw [← readU64_ram_eq (S1.sync _) (by decide) (by decide), ← readU64_ram_eq (S2.sync _) (by decide) (by decide)]; exact hM.2⟩)
  exact coreRRDomViewEq_of (S1.sync _) (S2.sync _) e

/-! ### 4. Strict `< 2^61 - 1` Authenticity & Bidirectional Starvation Defense on `coreClint` -/

/-- **Universal strict `< 2^61 - 1` message authenticity on `coreClint`:**
    at any Domain B `SYS_IPC_VERIFY_MAC` trap on any `RRResetCleanCore`, the circuit refuses
    candidates `≥ 2^61 - 1` (`a0 = -1`, silent UART), confirms (`a0 = 1`, `"MAC_"`) iff Domain A
    sent a valid message `< 2^61 - 1` and `mask = 0`, and rejects (`a0 = 0`, `"REJ_"`) otherwise,
    leaving the IPC mailbox untouched. -/
theorem core_roundRobin_strict_authenticity {s : State RC M} (h : RRResetCleanCore s)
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
    ∃ n, 0 < n ∧ n ≤ 132 ∧
      CoreClintRunning .B (run (t (k + 1 + n)) ext s) ∧
      (∀ a, inMailbox a = true → ramByte (base (run (t (k + 1 + n)) ext s)) a = ramByte (base s1) a) ∧
      (BitVec.ult cand P61_BV = false →
        (base (run (t (k + 1 + n)) ext s)).mem .regs 10#5 = -1#64 ∧
        sent (t (k + 1 + n)) ext s = sent (t (k + 1)) ext s) ∧
      (BitVec.ult cand P61_BV = true →
        let authentic := decide (tag ≠ SENTINEL_TAG ∧ mask = 0#64)
        (base (run (t (k + 1 + n)) ext s)).mem .regs 10#5 = (if authentic then 1#64 else 0#64) ∧
        sent (t (k + 1 + n)) ext s = sent (t (k + 1)) ext s ++ (if authentic then textMac else textRej)) := by
  have hSync1 := S.sync (k + 1)
  have hPriv1 : (afterClint (k + 1) (initMem s) (initRegs s) (schedSamples ext t)).irq.base.privMode = PRIV_M := by
    rw [← hSync1.irq.core.rel.priv]; exact hTrap
  have hEc1 : (afterClint (k + 1) (initMem s) (initRegs s) (schedSamples ext t)).irq.base.mcause = CAUSE_ECALL_U :=
    (hSync1.irq.core.rel.csr .mcause).symm.trans hEc
  have hA7_1 : (afterClint (k + 1) (initMem s) (initRegs s) (schedSamples ext t)).irq.base.regs 17#5 = SYS_IPC_VERIFY_MAC := by
    rw [← hSync1.irq.core.rel.regs 17#5 (by decide)]; exact hA7
  obtain ⟨n, hPos, hBd, hRun, hMb, hGe, hLt⟩ := roundRobin_strict_authenticity_at h.rom (initRegs s)
    (schedSamples ext t) k ((coreClintRunning_rr_iff (S.sync k) .B).mp hB) hPriv1 hEc1 hA7_1
  have hMsg1 : readU64 (ramByte (base (run (t (k + 1)) ext s))) STAGE3_IPC_MSG_ADDR =
      readU64 (afterClint (k + 1) (initMem s) (initRegs s) (schedSamples ext t)).irq.base.mem STAGE3_IPC_MSG_ADDR :=
    readU64_ram_eq hSync1 (by decide) (by decide)
  have hTag1 : readU64 (ramByte (base (run (t (k + 1)) ext s))) STAGE3_IPC_TAG_ADDR =
      readU64 (afterClint (k + 1) (initMem s) (initRegs s) (schedSamples ext t)).irq.base.mem STAGE3_IPC_TAG_ADDR :=
    readU64_ram_eq hSync1 (by decide) (by decide)
  have hA0_1 : (base (run (t (k + 1)) ext s)).mem .regs 10#5 =
      (afterClint (k + 1) (initMem s) (initRegs s) (schedSamples ext t)).irq.base.regs 10#5 :=
    hSync1.irq.core.rel.regs 10#5 (by decide)
  dsimp only at hGe hLt ⊢
  rw [hMsg1, hTag1, hA0_1]
  refine ⟨n, hPos, hBd, (coreClintRunning_rr_iff (S.sync _) .B).mpr hRun,
    fun a ha => by rw [(S.sync _).irq.core.rel.ram a (dram_of_mb ha), hSync1.irq.core.rel.ram a (dram_of_mb ha)]; exact hMb a ha,
    fun hf => ⟨(S.sync _).irq.core.rel.regs 10#5 (by decide) |>.trans (hGe hf).1, by rw [← S.sent, ← S.sent, (hGe hf).2]⟩,
    fun ht => ⟨(S.sync _).irq.core.rel.regs 10#5 (by decide) |>.trans (hLt ht).1, by rw [← S.sent, ← S.sent, (hLt ht).2]⟩⟩

/-- **Bidirectional Starvation Defense A → B on `coreClint` (`core_roundRobin_a_loops_b_still_runs`):**
    for EVERY `RRResetCleanCore s` (including any infinite loop or fault in Domain A) and EVERY
    external interrupt stream `ext`, Domain B is GUARANTEED to begin executing in U-mode at some
    instruction `jB ≤ 17,964` (cycle `t jB ≤ 75 * 17,964 = 1,347,300`). -/
theorem core_roundRobin_a_loops_b_still_runs {s : State RC M} (h : RRResetCleanCore s)
    (ext : Nat → BitVec 1) :
    ∃ t jB, ClintSchedule s ext t ∧ RR_BOOT_STEPS < jB ∧ jB ≤ 17964 ∧ t jB ≤ 1347300 ∧
      CoreClintRunning .B (run (t jB) ext s) ∧
      (∃ armB, armB < jB ∧ (run (t jB) ext s).reg .mtimecmp = BitVec.ofNat 64 (t armB) + RR_QUANTUM) := by
  obtain ⟨t, S⟩ := rrClintSchedule_exists h ext
  obtain ⟨jB, h1, h2, hUb, armB, hArmLt, hCmp⟩ := roundRobin_a_loops_b_still_runs h.rom (initRegs s) S.valid
  exact ⟨t, jB, S, h1, h2, Nat.le_trans (S.bound jB) (by omega),
    (coreClintRunning_rr_iff (S.sync jB) .B).mpr ⟨hUb.priv, hUb.satp⟩,
    armB, hArmLt, (S.sync jB).mtimecmp.trans hCmp⟩

/-- **Bidirectional Starvation Defense B → A on `coreClint` (`core_roundRobin_b_loops_a_still_runs`):**
    whenever Domain B is running on `coreClint` at instruction `jB ≥ 9546` with a freshly armed
    quantum (`armB ≤ jB`, `mtimecmp = t armB + RR_QUANTUM`) while Domain A has not exited
    (`EXITED_A = 0`), for EVERY untrusted Domain B program (including an infinite loop!) and EVERY
    external interrupt stream `ext`, Domain A is GUARANTEED to resume in U-mode at some instruction
    `jA ≤ max jB (armB + 8192) + 265` (cycle `t jA ≤ 75 * jA`). -/
theorem core_roundRobin_b_loops_a_still_runs {s : State RC M} (h : RRResetCleanCore s)
    {ext : Nat → BitVec 1} {t : Nat → Nat} (S : ClintSchedule s ext t)
    {jB armB : Nat} (hjB : RR_BOOT_STEPS ≤ jB)
    (hB : CoreClintRunning .B (run (t jB) ext s))
    (hCmp : (run (t jB) ext s).reg .mtimecmp = BitVec.ofNat 64 (t armB) + RR_QUANTUM)
    (hExA0 : readU64 (ramByte (base (run (t jB) ext s))) RR_EXITED_A_ADDR = 0#64)
    (hBound : 75 * (max jB (armB + 8192) + 265) + 8192 < 2 ^ 64) :
    ∃ jA, jB < jA ∧ jA ≤ max jB (armB + 8192) + 265 ∧ t jA ≤ 75 * jA ∧
      CoreClintRunning .A (run (t jA) ext s) ∧
      (∃ armA, armA < jA ∧ (run (t jA) ext s).reg .mtimecmp = BitVec.ofNat 64 (t armA) + RR_QUANTUM) := by
  have hUb := rr_phase_of_running (rr_course h.rom (initRegs s) (schedSamples ext t) jB hjB)
    ((coreClintRunning_rr_iff (S.sync jB) .B).mp hB)
  have hCmpIsa : (afterClint jB (initMem s) (initRegs s) (schedSamples ext t)).mtimecmp =
      (schedSamples ext t armB).tick + RR_QUANTUM := (S.sync jB).mtimecmp.symm.trans hCmp
  have hExIsa : readU64 (afterClint jB (initMem s) (initRegs s) (schedSamples ext t)).irq.base.mem RR_EXITED_A_ADDR = 0#64 :=
    (readU64_ram_eq (S.sync jB) (by decide) (by decide)).symm.trans hExA0
  obtain ⟨jA, h1, h2, hUa, armA, hArmLt, hCmpA⟩ :=
    roundRobin_b_loops_a_still_runs (initRegs s) S.valid hUb hCmpIsa hExIsa hBound
  exact ⟨jA, h1, h2, S.bound jA, (coreClintRunning_rr_iff (S.sync jA) .A).mpr ⟨hUa.priv, hUa.satp⟩,
    armA, hArmLt, (S.sync jA).mtimecmp.trans hCmpA⟩

end PhysProofSystem.CoreRoundRobinIsolation
