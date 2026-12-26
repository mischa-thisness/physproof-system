import PhysProofOS.Stage3Sv39Ipc
import PhysProofSoC.Core64Correct

/-!
# PhysProofSystem.CoreBoot — the operating system boots on the processor

`PhysProofOS` proves what the Stage-3 kernel image does when the ISA model runs it from reset. `PhysProofSoC.Core64` proves
that the circuit goes through the states of the ISA model. Together: a circuit with this memory that starts from reset sends the
expected text, ends in the expected state, and then stays there.

What this does not say:

* It is about one image with its two test programs, started once, with the registers `x1` to `x31` at 0 and the rest of the
  64 KB of memory at 0. A reset clears neither, so whoever loads the image has to do it. What the kernel does for other callers
  is the subject of `PhysProofOS`.
* Interrupts are in neither the model nor the circuit nor the kernel.
* The bound on the number of cycles follows from the step limit of the boot proof and is far from sharp. The tests
  need 1,625 cycles for `bootStage3BaselineRom` and 1,556 for `bootStage3SuperoptRom`.
* What `PhysProofSoC.Core64Correct` does not say about Verilog and chips.
-/

namespace PhysProofSystem.CoreBoot

open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc
open PhysProofSoC.Hdl PhysProofSoC.Core64

/-- The circuit `s` has just been reset, its registers `x1` to `x31` are 0, and its memory holds the kernel `rom` with the two
    programs `domA` and `domB` where `mkStage3State` puts them. -/
structure Loaded (s : State R M) (rom domA domB : List (BitVec 32)) : Prop where
  reset : ∀ {w} (r : R w), s.reg r = core.init r
  regs  : ∀ r, r ≠ 0#5 → s.mem .regs r = 0#64
  ram   : ∀ a, inDram a = true → ramByte s a = initStage3Mem rom domA domB a

theorem Loaded.sync {s : State R M} {rom domA domB : List (BitVec 32)} (h : Loaded s rom domA domB) :
    Sync s (mkStage3State rom domA domB) where
  rel := ⟨h.reset .pc, h.regs, h.ram, (reset_sync h.reset).rel.csr, h.reset .priv⟩
  phase := h.reset .phase
  phys _ := h.reset .physical
  legal := csrLegal_reset rom domA domB
  pc := (reset_sync h.reset).pc

/-- Such a circuit exists for any three images, so the theorems below are not empty. -/
theorem loaded_exists (rom domA domB : List (BitVec 32)) : ∃ s, Loaded s rom domA domB := by
  refine ⟨{ reg := fun r => core.init r
            mem := fun {_ _} m => match m with
              | .regs => fun _ => 0#64
              | .bank i => fun row => initStage3Mem rom domA domB (0x80000000#64 + BitVec.ofNat 64 (8 * row.toNat + i.val)) },
    fun _ => rfl, fun _ _ => rfl, fun a ha => ?_⟩
  show initStage3Mem rom domA domB _ = _
  congr 1
  rw [show inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) from rfl] at ha
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def] at ha
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at *
  omega

/-- What the circuit shows after `c` cycles if it has booted: it has stopped after sending exactly the expected text, the last
    exception is the attempt of the second program to read the protected key memory, and that memory still holds its mark. -/
structure Booted (s : State R M) (c : Nat) : Prop where
  stopped : (core.run c s).reg .phase = Phase.halted
  text    : sent c s = expectedUartStage3
  mcause  : (core.run c s).reg (.csr .mcause) = CAUSE_LOAD_FAULT
  mtval   : (core.run c s).reg (.csr .mtval) = DOMB_VA_ADV_VAULT
  satp    : (core.run c s).reg (.csr .satp) = SATP_DOMB
  canary  : ramByte (core.run c s) STAGE3_VAULT_CANARY_ADDR = 0xA5#8

/-- A circuit that has stopped keeps its state and sends nothing more. -/
theorem stays {s : State R M} {st : Stage3State} (h : Sync s st) (hh : st.halted = true) (n : Nat) :
    Sync (core.run n s) st ∧ sent n s = [] := by
  induction n generalizing s with
  | zero => exact ⟨h, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, c⟩ := stopped_stays (by rw [h.phase, hh]; rfl) h.rel
    obtain ⟨d, e⟩ := ih ⟨b, by rw [hh]; exact a, fun x => (by rw [hh] at x; cases x), h.legal, h.pc⟩
    exact ⟨d, by rw [sent, c, e]; rfl⟩

/-- From the end state of the model to the circuit, at that cycle and at every later one. -/
theorem booted {s : State R M} {c : Nat} {st : Stage3State} (h : Sync (core.run c s) st) (ht : st.uartTx = sent c s)
    (h1 : st.halted = true) (h2 : st.uartTx = expectedUartStage3) (h3 : st.satp = SATP_DOMB) (h4 : st.mcause = CAUSE_LOAD_FAULT)
    (h5 : st.mtval = DOMB_VA_ADV_VAULT) (h6 : st.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8) (d : Nat) (hd : c ≤ d) :
    Booted s d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨hs, hn⟩ := stays h h1 n
  rw [← run_add] at hs
  exact {
    stopped := by rw [hs.phase, h1]; rfl
    text := by rw [sent_add, hn, List.append_nil, ← ht, h2]
    mcause := (hs.rel.csr .mcause).trans h4
    mtval := (hs.rel.csr .mtval).trans h5
    satp := (hs.rel.csr .satp).trans h3
    canary := (hs.rel.ram _ (by decide)).trans h6 }

/-- **The operating system boots on the circuit.** After at most `75 * STAGE3_FUEL` cycles it has booted, and it stays so. -/
theorem baseline_boots {s : State R M} (h : Loaded s bootStage3BaselineRom domAPayload domBPayload) :
    ∃ c, c ≤ 75 * STAGE3_FUEL ∧ ∀ d, c ≤ d → Booted s d := by
  obtain ⟨c, _, hc, hs, ht⟩ := core_runs STAGE3_FUEL h.sync
  obtain ⟨_, _, _, _, _, h1, _, h2, h3, h4, h5, _, h6, _⟩ := stage3_baseline_boots_ok
  exact ⟨c, hc, booted hs ht h1 h2 h3 h4 h5 h6⟩

/-- The same for the shorter kernel. -/
theorem superopt_boots {s : State R M} (h : Loaded s bootStage3SuperoptRom domAPayload domBPayload) :
    ∃ c, c ≤ 75 * STAGE3_FUEL ∧ ∀ d, c ≤ d → Booted s d := by
  obtain ⟨c, _, hc, hs, ht⟩ := core_runs STAGE3_FUEL h.sync
  obtain ⟨_, _, _, _, _, h1, _, h2, h3, h4, h5, _, h6, _⟩ := stage3_superopt_boots_ok
  exact ⟨c, hc, booted hs ht h1 h2 h3 h4 h5 h6⟩

end PhysProofSystem.CoreBoot
