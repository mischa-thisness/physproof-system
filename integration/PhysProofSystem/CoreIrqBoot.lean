import PhysProofSystem.CoreBoot
import PhysProofSoC.Core64IrqCorrect

/-!
# PhysProofSystem.CoreIrqBoot — the operating system boots on the processor with interrupts

The Stage-3 kernel has no code for interrupts: it never accesses `mie` or `mip`, and `mie` is 0 after a reset. So it boots on
`PhysProofSoC.Core64Irq.coreIrq` as on the processor without interrupts, whatever the three interrupt lines do in any cycle,
and after `wfi` no line wakes the processor.

`noIrqAccess_baseline` is the fact about the kernel. The Lean kernel checks it by running the model from reset to `wfi`.
What `PhysProofSystem.CoreBoot` does not say, this file does not say either.
-/

namespace PhysProofSystem.CoreIrqBoot

open PhysProofISA.Rv64 hiding run
open PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq
open PhysProofOS.Stage3Sv39Ipc
open PhysProofSoC.Hdl PhysProofSoC.Core64Irq
open PhysProofSoC.Core64 (Sync ramByte R M)
open PhysProofSystem.CoreBoot (Loaded)

/-! ### The kernel does not touch `mie` and `mip` -/

/-- None of the first `n` instructions from `st` on accesses `mie` or `mip` in M-mode. -/
def noIrqAccess : Nat → Stage3State → Bool
  | 0,     _  => true
  | n + 1, st => (irqAccess st).isNone && noIrqAccess n (stepStage3 st)

theorem noIrqAccess_run {n : Nat} {st : Stage3State} (h : noIrqAccess n st = true) :
    ∀ i, i < n → irqAccess (runStage3 i st) = none := by
  induction n generalizing st with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    rw [noIrqAccess, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    intro i hi
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i (Nat.lt_of_succ_lt_succ hi)

set_option maxRecDepth 65536 in
theorem noIrqAccess_baseline :
    noIrqAccess STAGE3_FUEL (mkStage3State bootStage3BaselineRom domAPayload domBPayload) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
theorem noIrqAccess_superopt :
    noIrqAccess STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload) = true := by
  decide +kernel

/-! ### The model -/

theorem pending_zero {m : IrqState} (h : m.mie = 0#64) (l : BitVec 3) : m.pending l = 0#64 := by
  rw [IrqState.pending, h, BitVec.and_zero]

/-- If no interrupt is enabled and the next instruction does not access `mie` or `mip`, a step is a step of `stepStage3`. -/
theorem stepIrq_quiet {m : IrqState} (h : m.mie = 0#64) (ha : irqAccess m.base = none) (l : BitVec 3) :
    stepIrq l m = { m with base := stepStage3 m.base } := by
  have hp := pending_zero h l
  unfold stepIrq
  cases hh : m.base.halted
  · have ht : m.taken l = none := by rw [IrqState.taken, hp]; simp
    rw [ht, ha]; simp
  · have hs : stepStage3 m.base = m.base := by
      unfold stepStage3; simp only [Stage3State.stopped, hh, ↓reduceIte]
    rw [hp, hs]; rfl

/-- **A program that leaves `mie` and `mip` alone runs as without interrupts**, for all values of the lines. -/
theorem runIrq_quiet {n : Nat} {m : IrqState} (h : m.mie = 0#64) (ha : noIrqAccess n m.base = true)
    (lines : Nat → BitVec 3) : runIrq n lines m = { m with base := runStage3 n m.base } := by
  induction n generalizing m lines with
  | zero => rfl
  | succ n ih =>
    rw [noIrqAccess, Bool.and_eq_true, Option.isNone_iff_eq_none] at ha
    rw [runIrq, stepIrq_quiet h ha.1]
    exact ih (m := { m with base := stepStage3 m.base }) h ha.2 _

/-! ### The circuit -/

theorem run_add (a b : Nat) (lines : Nat → BitVec 3) (s : State RI M) :
    run (a + b) lines s = run b (fun i => lines (a + i)) (run a lines s) := by
  induction a generalizing lines s with
  | zero => simp only [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add, run, run, ih]
    simp only [Nat.add_right_comm a 1]

theorem sent_add (a b : Nat) (lines : Nat → BitVec 3) (s : State RI M) :
    sent (a + b) lines s = sent a lines s ++ sent b (fun i => lines (a + i)) (run a lines s) := by
  induction a generalizing lines s with
  | zero => simp only [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add, sent, sent, run, ih, List.append_assoc]
    simp only [Nat.add_right_comm a 1]

/-- `n` steps of the model from any state that the circuit is in. The model sees some samples `seen` of the lines. -/
theorem irq_runs {s : State RI M} {m : IrqState} (n : Nat) (h : SyncIrq s m) (lines : Nat → BitVec 3) :
    ∃ c seen, c ≤ 75 * n ∧ SyncIrq (run c lines s) (runIrq n seen m) ∧
      (runIrq n seen m).base.uartTx = m.base.uartTx ++ sent c lines s := by
  induction n generalizing s m lines with
  | zero => exact ⟨0, lines, Nat.le_refl _, h, (List.append_nil _).symm⟩
  | succ n ih =>
    obtain ⟨c, _, c2, h1, h2⟩ := irq_step h lines
    obtain ⟨d, seen, d1, d2, d3⟩ := ih h1 (fun i => lines (c + i))
    refine ⟨c + d, fun | 0 => lines 0 | i + 1 => seen i, by omega, ?_, ?_⟩
    · rw [run_add]; exact d2
    · rw [sent_add, ← List.append_assoc, ← h2]; exact d3

/-- **A processor that has stopped with no interrupt enabled stays so**, whatever the lines do, and sends nothing. -/
theorem stopped_cycle {s : State RI M} {st : Stage3State} (hp : s.reg (.core .phase) = PhysProofSoC.Core64.Phase.halted)
    (hr : PhysProofSoC.Core64.Rel (inner s) st) (hm : s.reg .mie = 0#64) (l : BitVec 3) :
    let s' := coreIrq.step (drive l s)
    s'.reg (.core .phase) = PhysProofSoC.Core64.Phase.halted ∧ PhysProofSoC.Core64.Rel (inner s') st ∧
      s'.reg .mie = 0#64 ∧ PhysProofSoC.Core64.tx (inner s) = [] := by
  have v {w : Nat} (x : WI w) := coreIrq.settle_eq coreIrq_acyclic (drive l s) x
  have p1 : coreIrq.settle (drive l s) .pend = 0#64 := by
    rw [v]; change _ &&& s.reg .mie = _; rw [hm, BitVec.and_zero]
  have p2 : coreIrq.settle (drive l s) .somePend = 0#1 := by
    rw [v]; change ~~~BitVec.ofBool (coreIrq.settle (drive l s) .pend == 0#64) = _; rw [p1]; rfl
  have p3 : coreIrq.settle (drive l s) .take = 0#1 := by
    rw [v]; change _ &&& (_ &&& coreIrq.settle (drive l s) .somePend) = _; rw [p2, BitVec.and_zero, BitVec.and_zero]
  have p4 : coreIrq.settle (drive l s) .wake = 0#1 := by
    rw [v]; change _ &&& coreIrq.settle (drive l s) .somePend = _; rw [p2, BitVec.and_zero]
  have p5 : coreIrq.settle (drive l s) (.core .inExec) = 0#1 := by
    rw [v]; change BitVec.ofBool (s.reg (.core .phase) == PhysProofSoC.Core64.Phase.exec) = _; rw [hp]; rfl
  have p6 : coreIrq.settle (drive l s) .access = 0#1 := by
    rw [v]; change coreIrq.settle (drive l s) (.core .inExec) &&& _ &&& _ = _; rw [p5, BitVec.zero_and, BitVec.zero_and]
  have p7 : coreIrq.settle (drive l s) .we = 0#1 := by
    rw [v]; change coreIrq.settle (drive l s) .access &&& _ = _; rw [p6, BitVec.zero_and]
  have e : inner (coreIrq.step (drive l s)) = PhysProofSoC.Core64.core.step (inner s) := inner_step p3 p4 p6
  obtain ⟨a, b, c⟩ := PhysProofSoC.Core64.stopped_stays (s := inner s) hp hr
  refine ⟨(congrArg (fun x : State R M => x.reg .phase) e).trans a, by rw [e]; exact b, ?_, c⟩
  change (if coreIrq.settle (drive l s) .we &&& _ = 1#1 then _ else s.reg .mie) = _
  rw [p7, BitVec.zero_and, hm]; rfl

theorem stays {s : State RI M} {st : Stage3State} (hp : s.reg (.core .phase) = PhysProofSoC.Core64.Phase.halted)
    (hr : PhysProofSoC.Core64.Rel (inner s) st) (hm : s.reg .mie = 0#64) (n : Nat) (lines : Nat → BitVec 3) :
    (run n lines s).reg (.core .phase) = PhysProofSoC.Core64.Phase.halted ∧
      PhysProofSoC.Core64.Rel (inner (run n lines s)) st ∧ sent n lines s = [] := by
  induction n generalizing s lines with
  | zero => exact ⟨hp, hr, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, c, d⟩ := stopped_cycle hp hr hm (lines 0)
    obtain ⟨e, f, g⟩ := ih a b c (fun i => lines (i + 1))
    exact ⟨e, f, by rw [sent, d, g]; rfl⟩

/-! ### The boot -/

/-- The circuit `s` with interrupts has just been reset, its registers `x1` to `x31` are 0, and its memory holds the kernel `rom`
    with the two programs `domA` and `domB`. -/
structure LoadedIrq (s : State RI M) (rom domA domB : List (BitVec 32)) : Prop where
  reset : ∀ {w} (r : RI w), s.reg r = coreIrq.init r
  regs  : ∀ r, r ≠ 0#5 → s.mem .regs r = 0#64
  ram   : ∀ a, inDram a = true → ramByte (inner s) a = initStage3Mem rom domA domB a

theorem LoadedIrq.sync {s : State RI M} {rom domA domB : List (BitVec 32)} (h : LoadedIrq s rom domA domB) :
    SyncIrq s { base := mkStage3State rom domA domB } where
  core := Loaded.sync (s := inner s) ⟨fun r => h.reset (.core r), h.regs, h.ram⟩
  mie  := h.reset .mie
  soft := h.reset .soft

/-- Such a circuit exists for any three images. -/
theorem loadedIrq_exists (rom domA domB : List (BitVec 32)) : ∃ s, LoadedIrq s rom domA domB := by
  obtain ⟨s, h⟩ := PhysProofSystem.CoreBoot.loaded_exists rom domA domB
  exact ⟨{ reg := fun r => coreIrq.init r, mem := s.mem }, fun _ => rfl, h.regs, h.ram⟩

/-- What the circuit shows after `c` cycles if it has booted, as in `CoreBoot.Booted`. -/
structure BootedIrq (s : State RI M) (lines : Nat → BitVec 3) (c : Nat) : Prop where
  stopped : (run c lines s).reg (.core .phase) = PhysProofSoC.Core64.Phase.halted
  text    : sent c lines s = expectedUartStage3
  mcause  : (run c lines s).reg (.core (.csr .mcause)) = CAUSE_LOAD_FAULT
  mtval   : (run c lines s).reg (.core (.csr .mtval)) = DOMB_VA_ADV_VAULT
  satp    : (run c lines s).reg (.core (.csr .satp)) = SATP_DOMB
  canary  : ramByte (inner (run c lines s)) STAGE3_VAULT_CANARY_ADDR = 0xA5#8

theorem boots {s : State RI M} {rom : List (BitVec 32)} (h : LoadedIrq s rom domAPayload domBPayload)
    (ha : noIrqAccess STAGE3_FUEL (mkStage3State rom domAPayload domBPayload) = true)
    {st : Stage3State} (hs : runStage3 STAGE3_FUEL (mkStage3State rom domAPayload domBPayload) = st)
    (h1 : st.halted = true) (h2 : st.uartTx = expectedUartStage3) (h3 : st.satp = SATP_DOMB) (h4 : st.mcause = CAUSE_LOAD_FAULT)
    (h5 : st.mtval = DOMB_VA_ADV_VAULT) (h6 : st.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8) (lines : Nat → BitVec 3) :
    ∃ c, c ≤ 75 * STAGE3_FUEL ∧ ∀ d, c ≤ d → BootedIrq s lines d := by
  obtain ⟨c, seen, c1, c2, c3⟩ := irq_runs STAGE3_FUEL h.sync lines
  rw [runIrq_quiet rfl ha, hs] at c2 c3
  refine ⟨c, c1, fun d hd => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨p, r, t⟩ := stays (by have := c2.core.phase; rw [h1] at this; exact this) c2.core.rel c2.mie n
    (fun i => lines (c + i))
  rw [← run_add] at p r
  exact {
    stopped := p
    text := by rw [sent_add, t, List.append_nil, ← h2]; exact c3.symm
    mcause := (r.csr .mcause).trans h4
    mtval := (r.csr .mtval).trans h5
    satp := (r.csr .satp).trans h3
    canary := (r.ram _ (by decide)).trans h6 }

/-- **The operating system boots on the circuit with interrupts**, whatever the interrupt lines do in any cycle: after at most
    `75 * STAGE3_FUEL` cycles it has booted, and it stays so. -/
theorem baseline_boots_irq {s : State RI M} (h : LoadedIrq s bootStage3BaselineRom domAPayload domBPayload)
    (lines : Nat → BitVec 3) : ∃ c, c ≤ 75 * STAGE3_FUEL ∧ ∀ d, c ≤ d → BootedIrq s lines d := by
  obtain ⟨_, _, _, _, _, h1, _, h2, h3, h4, h5, _, h6, _⟩ := stage3_baseline_boots_ok
  exact boots h noIrqAccess_baseline rfl h1 h2 h3 h4 h5 h6 lines

/-- The same for the shorter kernel. -/
theorem superopt_boots_irq {s : State RI M} (h : LoadedIrq s bootStage3SuperoptRom domAPayload domBPayload)
    (lines : Nat → BitVec 3) : ∃ c, c ≤ 75 * STAGE3_FUEL ∧ ∀ d, c ≤ d → BootedIrq s lines d := by
  obtain ⟨_, _, _, _, _, h1, _, h2, h3, h4, h5, _, h6, _⟩ := stage3_superopt_boots_ok
  exact boots h noIrqAccess_superopt rfl h1 h2 h3 h4 h5 h6 lines

end PhysProofSystem.CoreIrqBoot
