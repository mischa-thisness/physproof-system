import PhysProofSystem.VerilogBridge
import PhysProofSystem.CoreRoundRobinNoTimer

/-!
# PhysProofSystem.VerilogRoundRobinNoTimer — Timer-Free Multi-Switch Isolation on Parsed `Core64Clint.verilog`

Composes `PhysProofSoC.Core64PrinterSound.core64Clint_verilog_sound` with the timer-assumption-free
multi-switch round-robin secrecy and equal-progress theorems of `PhysProofSystem.CoreRoundRobinNoTimer`
(and A → B starvation defense of `PhysProofSystem.CoreRoundRobinIsolation`) so that
every isolation theorem holds directly on the parsed emitted Verilog-2005 text `Core64Clint.verilog`
under `PhysProofSoC.Verilog` (`parseVerilogModule`, `resetVModule`, `runVModule`, `outputVModule`),
with zero `Hdl.State` or ISA model in the public theorem statements:

* **Pure-Verilog carried-out instructions (`VExec`, `VInstructions`):** along the unique pure-Verilog
  instruction-boundary schedule `t : Nat → Nat` (`VBoundarySchedule`, defined solely from `"begins_o"`
  and `"phase"` of `runVModule`), `VExec d vm vst_rst portExt t k` holds iff `runVModule` reaches a
  state `vst_k` executing Domain `d` in U-mode (`priv = PRIV_U`, `satp = d.satp`) with unexpired CLINT
  timer (`BitVec.ult (BitVec.ofNat 64 (t k)) cmp = true` for `vst_k.regs "mtimecmp" = some ⟨64, cmp⟩`).
* **Domain A timer-free confidentiality on parsed `Core64Clint.verilog`
  (`verilog_roundRobin_A_learns_nothing_no_timer`):** for ANY two well-typed pre-reset Verilog states
  `vst0_1, vst0_2` holding `bootStage3RoundRobinRom` in `bank0..bank7` at `0x8000_0000` (`VRRRomLoaded`)
  and agreeing on `Dom.A.own` (arbitrary initial registers, arbitrary 32-slot `regs[0..31]`, arbitrary
  Domain B code/data, page tables, Vault, context slots, and unused DRAM), ANY reset port values
  `e_rst1, e_rst2`, ANY external `irq_ext` port streams `portExt1, portExt2`, after one synchronous
  reset `resetVModule`, along the unique `VBoundarySchedule`s `t1, t2`, and for ANY `N` carried-out
  instructions of Domain A (NO timer-alignment hypothesis `hTicks`!), Domain A's observable Verilog
  state (`VRRDomViewEq .A`: `priv`, `satp`, `pc`, `mscratch`, `regs[1..31]`, `Dom.A.own` bytes, and
  IPC mailbox bytes in `bank0..bank7`) is bit-for-bit identical at `(t1 (s1 N), t2 (s2 N))`.
* **Domain B timer-free confidentiality on parsed `Core64Clint.verilog`
  (`verilog_roundRobin_B_learns_only_the_mailbox_no_timer`):** symmetric theorem for Domain B under
  agreement of the IPC mailbox bytes in `bank0..bank7` at each of Domain B's carried-out instructions
  `0..N` (NO `hTicks`!).
* **Equal-progress + confidentiality theorems on parsed `Core64Clint.verilog`
  (`verilog_roundRobin_A_gets_equally_far`, `verilog_roundRobin_A_gets_equally_far_and_learns_nothing`,
  `verilog_roundRobin_B_gets_equally_far`,
  `verilog_roundRobin_B_gets_equally_far_and_learns_only_the_mailbox`):** discharge the "run 2 also
  reaches `N`" hypothesis directly on `Core64Clint.verilog` under the 64-bit `mtime` non-wrap bound
  (`75 * (RR_BOOT_STEPS + 8723 * N) + 8192 < 2 ^ 64` for Domain A;
  `75 * (17964 + 8723 * N) + 8192 < 2 ^ 64` plus prior-instruction mailbox equality for Domain B),
  with explicit linear step bound `s2 N ≤ base + 8723 * N`.
* **Starvation defense A → B on parsed `Core64Clint.verilog` (`verilog_roundRobin_a_loops_b_still_runs`):**
  for every well-typed `VRRRomLoaded` pre-reset Verilog state (even if Domain A loops forever), after
  one synchronous reset (for any reset input `e_rst`), and for every external `irq_ext` stream
  `portExt`, Domain B starts executing in U-mode within `jB ≤ 17,964` boundaries (`t jB ≤ 1,347,300`
  cycles).
* **Multi-switch authenticated-IPC pair witness on parsed `Core64Clint.verilog`
  (`verilog_roundRobin_no_timer_ipc_pair_witness`):** witnesses `parseVerilogModule Core64Clint.verilog`
  and instantiates BOTH Domain A and Domain B secrecy theorems across real `A → B → A` and `B → A → B`
  switches on pairs of pre-reset Verilog states differing in one private byte of the unobserved domain
  (`0x11 ≠ 0x22` in Domain B; `0x33 ≠ 0x44` in Domain A), with strict-MAC IPC verified directly on
  the Verilog UART output ports (`vSent = some "IPC_MAC_"`) and DRAM banks (`msg = 42`, `tag = tagOf 42`
  on both pairs, plus `regs[10] = 1` on the Domain B pair).

**What this does not say:**
* **Verilog semantics & committed `.v` files:** all theorems are about the emitted Lean string
  `Core64Clint.verilog` under our own 2-state Lean IEEE 1364-2005 subset semantics (`PhysProofSoC.Verilog`:
  definite initial values, unsigned RHS evaluation, separate single reset step `resetVModule`, `rst = false`
  during `runVModule`, permissive parser); byte-for-byte equality with `silicon/rtl/pp_rv64im_clint_core.v`
  and Verilator/Icarus/Yosys behavior are checked externally by `core_clint_lockstep.py` and
  `core_kernel_verilog.py`.
* **Both runs reaching `N`:** `verilog_roundRobin_A_learns_nothing_no_timer` and
  `verilog_roundRobin_B_learns_only_the_mailbox_no_timer` take `VInstructions` for both runs as
  hypotheses; the separate equal-progress theorems discharge run 2's progress under the 64-bit `mtime`
  non-wrap bound (and prior-instruction mailbox equality for Domain B).
* **Timing side channels:** comparisons are at carried-out instruction boundaries `t1 (s1 N)` /
  `t2 (s2 N)`, not wall-clock cycle counts; intra-instruction cycles (`1..75` per boundary) are not
  compared.
* **Domain B message arrival timing:** Domain B can poll `SYS_IPC_VERIFY_MAC`, so B learns both the
  mailbox contents and which of its carried-out instructions observes the message; Domain B's theorems
  explicitly assume mailbox byte agreement at each carried-out instruction `0..N`.
* **Fixed public MAC keys & UART:** the Wegman–Carter keys (`STAGE3_WC_K1`, `STAGE3_WC_K2`) are fixed
  constants in the public ROM image; the secrecy theorems do not compare the serial (UART) output.
* **TLB-free circuit:** `Core64Clint.verilog` implements the TLB-free RV64IM+Sv39+PMP+CLINT core.
-/

namespace PhysProofSystem.VerilogRoundRobinNoTimer

open PhysProofISA.Rv64 hiding run
open PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq PhysProofISA.Stage3Clint
open PhysProofOS.Stage3Sv39Ipc PhysProofOS.RoundRobin
open PhysProofOS.PreemptStrict (inMailbox textIpc textMac)
open PhysProofOS.Isolation (Dom)
open PhysProofSoC.Hdl
open PhysProofSoC.Verilog
open PhysProofSoC.VerilogPrinterSound
open PhysProofSoC.Core64PrinterSound (clintInputEnv latchedExt core64Clint_verilog_parse core64Clint_namesWf)
open PhysProofSoC.Core64 (R M ramByte)
open PhysProofSoC.Core64Clint (RC coreClint base drive)
open PhysProofSystem.CorePreemptIsolation (initMem initRegs ClintSchedule schedSamples CoreClintRunning)
open PhysProofSystem.CoreRoundRobinIsolation (RRResetCleanCore CoreRRDomViewEq rrResetCleanCore_exists
  coreClintRunning_rr_iff core_roundRobin_a_loops_b_still_runs)
open PhysProofSystem.CoreRoundRobinNoTimer
open PhysProofSystem.VerilogBridge

/-! ### 1. Pure-Verilog Round-Robin Predicates & Observables -/

/-- The 1,288-byte round-robin kernel ROM `bootStage3RoundRobinRom` (322 32-bit words) is loaded at
    `0x8000_0000` in the Verilog DRAM banks `bank0..bank7` of `vst` (every byte explicitly present). -/
def VRRRomLoaded (vst : VState) : Prop :=
  ∀ i, i < 322 → vReadU32? vst (rrPcOf i) = some (rrRomWord i)

/-- The parsed Verilog state `vst` is executing Domain `d` in U-mode (`priv = PRIV_U`, `satp = d.satp`). -/
def VClintRunning (d : Dom) (vst : VState) : Prop :=
  vst.regs "priv" = some ⟨2, PRIV_U⟩ ∧ vst.regs "satp" = some ⟨64, d.satp⟩

/-- Pure-Verilog Domain-`d` observable U-mode state equivalence directly on `VState`:
    both states execute Domain `d` in U-mode and agree bit-for-bit on `"pc"`, all 31 GPRs
    `"regs"[1..31]`, `"mscratch"`, every byte of `d.own` in `bank0..bank7`, and every byte of
    the IPC mailbox in `bank0..bank7`. Every compared signal is explicitly witnessed as `some ⟨w, v⟩`. -/
structure VRRDomViewEq (d : Dom) (vst1 vst2 : VState) : Prop where
  run1     : VClintRunning d vst1
  run2     : VClintRunning d vst2
  pc       : ∃ v : BitVec 64, vst1.regs "pc" = some ⟨64, v⟩ ∧ vst2.regs "pc" = some ⟨64, v⟩
  regs     : ∀ r : BitVec 5, r ≠ 0#5 →
    ∃ v : BitVec 64, vst1.mems "regs" r.toNat = some ⟨64, v⟩ ∧ vst2.mems "regs" r.toNat = some ⟨64, v⟩
  mscratch : ∃ v : BitVec 64, vst1.regs "mscratch" = some ⟨64, v⟩ ∧ vst2.regs "mscratch" = some ⟨64, v⟩
  own      : ∀ a, d.own a = true →
    ∃ b : BitVec 8, vst1.mems (vRamBank a) (vRamRow a) = some ⟨8, b⟩ ∧
                    vst2.mems (vRamBank a) (vRamRow a) = some ⟨8, b⟩
  mb       : ∀ a, inMailbox a = true →
    ∃ b : BitVec 8, vst1.mems (vRamBank a) (vRamRow a) = some ⟨8, b⟩ ∧
                    vst2.mems (vRamBank a) (vRamRow a) = some ⟨8, b⟩

/-- Domain `d` carries out an instruction on the parsed Verilog module `vm` at boundary `t k`:
    `runVModule` reaches `vst_k` executing Domain `d` in U-mode (`VClintRunning d`) and the CLINT
    timer has not expired (`BitVec.ult (BitVec.ofNat 64 (t k)) cmp = true` for `"mtimecmp"`). -/
def VExec (d : Dom) (vm : VModule) (vst_rst : VState) (portExt : Nat → BitVec 1)
    (t : Nat → Nat) (k : Nat) : Prop :=
  ∃ vst_k cmp,
    runVModule vm (t k) (fun c => clintInputEnv (portExt c)) vst_rst = some vst_k ∧
    VClintRunning d vst_k ∧
    vst_k.regs "mtimecmp" = some ⟨64, cmp⟩ ∧
    BitVec.ult (BitVec.ofNat 64 (t k)) cmp = true

/-- `s 0, ..., s N` are the exact instruction-boundary indices of Domain `d`'s first `N + 1`
    carried-out instructions on the parsed Verilog module `vm`, skipping all boundaries where
    only the CLINT timer interrupt is taken. -/
structure VInstructions (d : Dom) (vm : VModule) (vst_rst : VState) (portExt : Nat → BitVec 1)
    (t : Nat → Nat) (s : Nat → Nat) (N : Nat) : Prop where
  first : VExec d vm vst_rst portExt t (s 0) ∧
    ∀ k, k < s 0 → ¬ VExec d vm vst_rst portExt t k
  next  : ∀ i, i < N → s i < s (i + 1) ∧ VExec d vm vst_rst portExt t (s (i + 1)) ∧
    ∀ k, s i < k → k < s (i + 1) → ¬ VExec d vm vst_rst portExt t k

/-! ### 2. Timer-Assumption-Free Confidentiality on Parsed `Core64Clint.verilog` -/

private theorem dram_of_bounds_v {a : BitVec 64} (h1 : 0x80000000 ≤ a.toNat) (h2 : a.toNat < 0x80010000) :
    inDram a = true := by
  rw [show inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) from rfl]
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
  omega

private theorem dram_of_domOwn_v {d : Dom} {a : BitVec 64} (h : d.own a = true) : inDram a = true := by
  unfold Dom.own at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · cases d
    · simp only [Dom.code, inDomACode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds_v (by omega) (by omega)
    · simp only [Dom.code, inDomBCode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds_v (by omega) (by omega)
  · cases d
    · simp only [Dom.data, inDomAData, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds_v (by omega) (by omega)
    · simp only [Dom.data, inDomBData, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds_v (by omega) (by omega)

private theorem vState_mems_ramByte {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names s vst) (a : BitVec 64) :
    vst.mems (vRamBank a) (vRamRow a) = some ⟨8, ramByte (base s) a⟩ := by
  have h := hm.1.2 (.bank (a.extractLsb' 0 3).toFin) (a.extractLsb' 3 13)
  have hBank : PhysProofSoC.Core64Clint.names.mem (.bank (a.extractLsb' 0 3).toFin) = vRamBank a := by
    simp [PhysProofSoC.Core64Clint.names, PhysProofSoC.Core64.names, PhysProofSoC.Core64.bankName, vRamBank]
  rw [hBank] at h
  exact h

private theorem ramByte_eq_of_vMems_eq {s1 s2 : State RC M} {vst1 vst2 : VState}
    (hm1 : StateMatchesClean PhysProofSoC.Core64Clint.names s1 vst1)
    (hm2 : StateMatchesClean PhysProofSoC.Core64Clint.names s2 vst2) {a : BitVec 64}
    (heq : vst1.mems (vRamBank a) (vRamRow a) = vst2.mems (vRamBank a) (vRamRow a)) :
    ramByte (base s1) a = ramByte (base s2) a := by
  rw [vState_mems_ramByte hm1 a, vState_mems_ramByte hm2 a] at heq
  simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at heq
  exact heq

private theorem vrrResetCleanCore_of_vStateWf
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0 : VState} (hwf : VStateWf vm vst0) (hrom : VRRRomLoaded vst0) :
    RRResetCleanCore (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0)) := by
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  have hst0 : StateMatchesClean PhysProofSoC.Core64Clint.names
      (vStateToHdl PhysProofSoC.Core64Clint.names vst0) vst0 :=
    stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf)
  refine ⟨fun _ => rfl, fun i hi => ?_⟩
  have h1 := vReadU32?_eq_of_matches_clint hst0 (rrPcOf i)
  have h2 := hrom i hi
  rw [h1] at h2
  exact Option.some.inj h2

private theorem vClintRunning_iff_core {d : Dom} {e : BitVec 1} {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names (drive e s) vst) :
    VClintRunning d vst ↔ CoreClintRunning d s := by
  have hPriv : vst.regs "priv" = some ⟨2, (base s).reg .priv⟩ := hm.1.1 (.irq (.core .priv))
  have hSatp : vst.regs "satp" = some ⟨64, (base s).reg (.csr .satp)⟩ := hm.1.1 (.irq (.core (.csr .satp)))
  unfold VClintRunning CoreClintRunning
  rw [hPriv, hSatp]
  constructor
  · rintro ⟨h1, h2⟩
    simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1], by rw [h2]⟩

private theorem vExec_iff_coreExec
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0 vst_rst : VState} {e_rst : BitVec 1} {portExt : Nat → BitVec 1} {t : Nat → Nat}
    (hwf : VStateWf vm vst0)
    (hrst : resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst)
    (d : Dom) (k : Nat) :
    VExec d vm vst_rst portExt t k ↔
    CoreExec d (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))
      (latchedExt portExt) t k := by
  obtain ⟨vst_rst', hrst', _, _, hRun⟩ := core64Clint_verilog_reset_run_sent hparse hwf e_rst portExt
  have hEqRst : vst_rst' = vst_rst := Option.some.inj (hrst'.symm.trans hrst)
  subst hEqRst
  obtain ⟨vst_k, hvrun, _, hmatch_k, _⟩ := hRun (t k)
  have hCmp : vst_k.regs "mtimecmp" =
      some ⟨64, (PhysProofSoC.Core64Clint.run (t k) (latchedExt portExt)
        (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))).reg .mtimecmp⟩ :=
    hmatch_k.1.1 .mtimecmp
  unfold VExec CoreExec
  constructor
  · rintro ⟨vst_k', cmp, hvrun', hRun', hCmp', hUlt⟩
    have hvEq : vst_k' = vst_k := Option.some.inj (hvrun'.symm.trans hvrun)
    subst hvEq
    rw [hCmp] at hCmp'
    simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hCmp'
    exact ⟨(vClintRunning_iff_core hmatch_k).mp hRun', by rw [hCmp']; exact hUlt⟩
  · rintro ⟨hRun', hUlt⟩
    exact ⟨vst_k, _, hvrun, (vClintRunning_iff_core hmatch_k).mpr hRun', hCmp, hUlt⟩

private theorem vInstructions_iff_coreInstructions
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0 vst_rst : VState} {e_rst : BitVec 1} {portExt : Nat → BitVec 1} {t : Nat → Nat}
    (hwf : VStateWf vm vst0)
    (hrst : resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst)
    (d : Dom) (s : Nat → Nat) (N : Nat) :
    VInstructions d vm vst_rst portExt t s N ↔
    CoreInstructions d (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))
      (latchedExt portExt) t s N := by
  have iff_k := fun k => vExec_iff_coreExec (portExt := portExt) (t := t) hparse hwf hrst d k
  constructor
  · intro h
    exact {
      first := ⟨(iff_k _).mp h.first.1, fun k hk he => h.first.2 k hk ((iff_k k).mpr he)⟩
      next := fun i hi =>
        ⟨(h.next i hi).1, (iff_k _).mp (h.next i hi).2.1,
         fun k hk1 hk2 he => (h.next i hi).2.2 k hk1 hk2 ((iff_k k).mpr he)⟩ }
  · intro h
    exact {
      first := ⟨(iff_k _).mpr h.first.1, fun k hk he => h.first.2 k hk ((iff_k k).mp he)⟩
      next := fun i hi =>
        ⟨(h.next i hi).1, (iff_k _).mpr (h.next i hi).2.1,
         fun k hk1 hk2 he => (h.next i hi).2.2 k hk1 hk2 ((iff_k k).mp he)⟩ }

private theorem vRRDomViewEq_of_core {d : Dom} {e1 e2 : BitVec 1} {s1 s2 : State RC M}
    {vst1 vst2 : VState}
    (hm1 : StateMatchesClean PhysProofSoC.Core64Clint.names (drive e1 s1) vst1)
    (hm2 : StateMatchesClean PhysProofSoC.Core64Clint.names (drive e2 s2) vst2)
    (e : CoreRRDomViewEq d s1 s2) :
    VRRDomViewEq d vst1 vst2 where
  run1 := (vClintRunning_iff_core hm1).mpr e.run1
  run2 := (vClintRunning_iff_core hm2).mpr e.run2
  pc := ⟨(base s1).reg .pc, hm1.1.1 (.irq (.core .pc)), by rw [e.pc]; exact hm2.1.1 (.irq (.core .pc))⟩
  regs r hr := ⟨(base s1).mem .regs r, hm1.1.2 .regs r, by rw [e.regs r hr]; exact hm2.1.2 .regs r⟩
  mscratch := ⟨(base s1).reg (.csr .mscratch), hm1.1.1 (.irq (.core (.csr .mscratch))),
    by rw [e.mscratch]; exact hm2.1.1 (.irq (.core (.csr .mscratch)))⟩
  own a ha := ⟨ramByte (base s1) a, vState_mems_ramByte hm1 a,
    by rw [e.own a ha]; exact vState_mems_ramByte hm2 a⟩
  mb a ha := ⟨ramByte (base s1) a, vState_mems_ramByte hm1 a,
    by rw [e.mb a ha]; exact vState_mems_ramByte hm2 a⟩

/-- **Domain A multi-switch confidentiality on parsed `Core64Clint.verilog` without any timer
    alignment assumption (`verilog_roundRobin_A_learns_nothing_no_timer`):**
    for ANY two well-typed pre-reset Verilog states `vst0_1, vst0_2` holding `bootStage3RoundRobinRom`
    and agreeing on `Dom.A.own` (arbitrary initial registers, arbitrary `regs[0..31]`, arbitrary
    Domain B code/data, page tables, Vault, context slots, and unused DRAM), ANY reset port values
    `e_rst1, e_rst2`, ANY external `irq_ext` streams `portExt1, portExt2`, after one synchronous
    reset `resetVModule` to `vst_rst1, vst_rst2`, along the unique pure-Verilog `VBoundarySchedule`s
    `t1, t2`, and for ANY `N` carried-out instructions of Domain A (NO `hTicks`!), both `runVModule`
    runs succeed at `(t1 (s1 N), t2 (s2 N))` with bit-for-bit identical `VRRDomViewEq .A`. -/
theorem verilog_roundRobin_A_learns_nothing_no_timer
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0_1 vst0_2 vst_rst1 vst_rst2 : VState} {e_rst1 e_rst2 : BitVec 1}
    (hwf1 : VStateWf vm vst0_1) (hwf2 : VStateWf vm vst0_2)
    (hrom1 : VRRRomLoaded vst0_1) (hrom2 : VRRRomLoaded vst0_2)
    (hA : ∀ a, Dom.A.own a = true →
      vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a))
    (hrst1 : resetVModule vm (clintInputEnv e_rst1) vst0_1 = some vst_rst1)
    (hrst2 : resetVModule vm (clintInputEnv e_rst2) vst0_2 = some vst_rst2)
    {portExt1 portExt2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (hB1 : VBoundarySchedule vm vst_rst1 portExt1 t1)
    (hB2 : VBoundarySchedule vm vst_rst2 portExt2 t2)
    (s1 s2 : Nat → Nat) (N : Nat)
    (hSeq1 : VInstructions .A vm vst_rst1 portExt1 t1 s1 N)
    (hSeq2 : VInstructions .A vm vst_rst2 portExt2 t2 s2 N) :
    ∃ vst1 vst2,
      runVModule vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1 ∧
      runVModule vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2 ∧
      VRRDomViewEq .A vst1 vst2 := by
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  have hst0_1 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf1)
  have hst0_2 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf2)
  have hC1 := vrrResetCleanCore_of_vStateWf hparse hwf1 hrom1
  have hC2 := vrrResetCleanCore_of_vStateWf hparse hwf2 hrom2
  have hACore : ∀ a, Dom.A.own a = true →
      ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_1))) a =
      ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_2))) a :=
    fun a ha => ramByte_eq_of_vMems_eq hst0_1 hst0_2 (hA a ha)
  have S1 := core64Clint_verilog_boundarySchedule_clintSchedule hparse hwf1 hrst1 hB1
  have S2 := core64Clint_verilog_boundarySchedule_clintSchedule hparse hwf2 hrst2 hB2
  have hCore := core_roundRobin_A_learns_nothing_no_timer hC1 hC2 hACore S1 S2 s1 s2 N
    ((vInstructions_iff_coreInstructions hparse hwf1 hrst1 .A s1 N).mp hSeq1)
    ((vInstructions_iff_coreInstructions hparse hwf2 hrst2 .A s2 N).mp hSeq2)
  obtain ⟨vst_rst1', hrst1', _, _, hRun1⟩ := core64Clint_verilog_reset_run_sent hparse hwf1 e_rst1 portExt1
  obtain ⟨vst_rst2', hrst2', _, _, hRun2⟩ := core64Clint_verilog_reset_run_sent hparse hwf2 e_rst2 portExt2
  have hEq1 : vst_rst1' = vst_rst1 := Option.some.inj (hrst1'.symm.trans hrst1)
  have hEq2 : vst_rst2' = vst_rst2 := Option.some.inj (hrst2'.symm.trans hrst2)
  subst hEq1 hEq2
  obtain ⟨vst1, hvrun1, _, hmatch1, _⟩ := hRun1 (t1 (s1 N))
  obtain ⟨vst2, hvrun2, _, hmatch2, _⟩ := hRun2 (t2 (s2 N))
  exact ⟨vst1, vst2, hvrun1, hvrun2, vRRDomViewEq_of_core hmatch1 hmatch2 hCore⟩

/-- **Domain B multi-switch confidentiality on parsed `Core64Clint.verilog` without any timer
    alignment assumption (`verilog_roundRobin_B_learns_only_the_mailbox_no_timer`):**
    for ANY two well-typed pre-reset Verilog states `vst0_1, vst0_2` holding `bootStage3RoundRobinRom`
    and agreeing on `Dom.B.own`, ANY reset port values `e_rst1, e_rst2`, ANY external `irq_ext`
    streams `portExt1, portExt2`, after one synchronous reset `resetVModule` to `vst_rst1, vst_rst2`,
    along the unique pure-Verilog `VBoundarySchedule`s `t1, t2`, and for ANY `N` carried-out
    instructions of Domain B (NO `hTicks`!), provided the IPC mailbox bytes in `bank0..bank7` agree
    at each of Domain B's carried-out instructions `0..N` (`hMb`), both `runVModule` runs succeed at
    `(t1 (s1 N), t2 (s2 N))` with bit-for-bit identical `VRRDomViewEq .B`. -/
theorem verilog_roundRobin_B_learns_only_the_mailbox_no_timer
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0_1 vst0_2 vst_rst1 vst_rst2 : VState} {e_rst1 e_rst2 : BitVec 1}
    (hwf1 : VStateWf vm vst0_1) (hwf2 : VStateWf vm vst0_2)
    (hrom1 : VRRRomLoaded vst0_1) (hrom2 : VRRRomLoaded vst0_2)
    (hB : ∀ a, Dom.B.own a = true →
      vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a))
    (hrst1 : resetVModule vm (clintInputEnv e_rst1) vst0_1 = some vst_rst1)
    (hrst2 : resetVModule vm (clintInputEnv e_rst2) vst0_2 = some vst_rst2)
    {portExt1 portExt2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (hB1 : VBoundarySchedule vm vst_rst1 portExt1 t1)
    (hB2 : VBoundarySchedule vm vst_rst2 portExt2 t2)
    (s1 s2 : Nat → Nat) (N : Nat)
    (hSeq1 : VInstructions .B vm vst_rst1 portExt1 t1 s1 N)
    (hSeq2 : VInstructions .B vm vst_rst2 portExt2 t2 s2 N)
    (hMb : ∀ i, i ≤ N → ∀ vst1_i vst2_i,
      runVModule vm (t1 (s1 i)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1_i →
      runVModule vm (t2 (s2 i)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2_i →
      ∀ a, inMailbox a = true →
        vst1_i.mems (vRamBank a) (vRamRow a) = vst2_i.mems (vRamBank a) (vRamRow a)) :
    ∃ vst1 vst2,
      runVModule vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1 ∧
      runVModule vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2 ∧
      VRRDomViewEq .B vst1 vst2 := by
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  have hst0_1 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf1)
  have hst0_2 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf2)
  have hC1 := vrrResetCleanCore_of_vStateWf hparse hwf1 hrom1
  have hC2 := vrrResetCleanCore_of_vStateWf hparse hwf2 hrom2
  have hBCore : ∀ a, Dom.B.own a = true →
      ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_1))) a =
      ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_2))) a :=
    fun a ha => ramByte_eq_of_vMems_eq hst0_1 hst0_2 (hB a ha)
  have S1 := core64Clint_verilog_boundarySchedule_clintSchedule hparse hwf1 hrst1 hB1
  have S2 := core64Clint_verilog_boundarySchedule_clintSchedule hparse hwf2 hrst2 hB2
  obtain ⟨vst_rst1', hrst1', _, _, hRun1⟩ := core64Clint_verilog_reset_run_sent hparse hwf1 e_rst1 portExt1
  obtain ⟨vst_rst2', hrst2', _, _, hRun2⟩ := core64Clint_verilog_reset_run_sent hparse hwf2 e_rst2 portExt2
  have hEq1 : vst_rst1' = vst_rst1 := Option.some.inj (hrst1'.symm.trans hrst1)
  have hEq2 : vst_rst2' = vst_rst2 := Option.some.inj (hrst2'.symm.trans hrst2)
  subst hEq1 hEq2
  have hMbCore : ∀ i, i ≤ N → ∀ a, inMailbox a = true →
      ramByte (base (PhysProofSoC.Core64Clint.run (t1 (s1 i)) (latchedExt portExt1)
        (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_1)))) a =
      ramByte (base (PhysProofSoC.Core64Clint.run (t2 (s2 i)) (latchedExt portExt2)
        (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_2)))) a := by
    intro i hi a ha
    obtain ⟨vst1_i, hvrun1_i, _, hmatch1_i, _⟩ := hRun1 (t1 (s1 i))
    obtain ⟨vst2_i, hvrun2_i, _, hmatch2_i, _⟩ := hRun2 (t2 (s2 i))
    exact ramByte_eq_of_vMems_eq hmatch1_i hmatch2_i (hMb i hi vst1_i vst2_i hvrun1_i hvrun2_i a ha)
  have hCore := core_roundRobin_B_learns_only_the_mailbox_no_timer hC1 hC2 hBCore S1 S2 s1 s2 N
    ((vInstructions_iff_coreInstructions hparse hwf1 hrst1 .B s1 N).mp hSeq1)
    ((vInstructions_iff_coreInstructions hparse hwf2 hrst2 .B s2 N).mp hSeq2)
    hMbCore
  obtain ⟨vst1, hvrun1, _, hmatch1, _⟩ := hRun1 (t1 (s1 N))
  obtain ⟨vst2, hvrun2, _, hmatch2, _⟩ := hRun2 (t2 (s2 N))
  exact ⟨vst1, vst2, hvrun1, hvrun2, vRRDomViewEq_of_core hmatch1 hmatch2 hCore⟩

/-! ### 3. Equal-Progress Theorems on Parsed `Core64Clint.verilog` -/

/-- **Domain A equal-progress theorem on parsed `Core64Clint.verilog`:**
    if Verilog run 1 reaches Domain A's `N`-th carried-out instruction, then any agreeing
    `VRRRomLoaded` pre-reset Verilog run 2 without 64-bit `mtime` wrap
    (`75 * (RR_BOOT_STEPS + 8723 * N) + 8192 < 2 ^ 64`) also reaches Domain A's `N`-th carried-out
    instruction within `RR_BOOT_STEPS + 8723 * N` instruction boundaries. -/
theorem verilog_roundRobin_A_gets_equally_far
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0_1 vst0_2 vst_rst1 vst_rst2 : VState} {e_rst1 e_rst2 : BitVec 1}
    (hwf1 : VStateWf vm vst0_1) (hwf2 : VStateWf vm vst0_2)
    (hrom1 : VRRRomLoaded vst0_1) (hrom2 : VRRRomLoaded vst0_2)
    (hA : ∀ a, Dom.A.own a = true →
      vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a))
    (hrst1 : resetVModule vm (clintInputEnv e_rst1) vst0_1 = some vst_rst1)
    (hrst2 : resetVModule vm (clintInputEnv e_rst2) vst0_2 = some vst_rst2)
    {portExt1 portExt2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (hB1 : VBoundarySchedule vm vst_rst1 portExt1 t1)
    (hB2 : VBoundarySchedule vm vst_rst2 portExt2 t2)
    (s1 : Nat → Nat) (N : Nat)
    (hSeq1 : VInstructions .A vm vst_rst1 portExt1 t1 s1 N)
    (hBound : 75 * (RR_BOOT_STEPS + 8723 * N) + 8192 < 2 ^ 64) :
    ∃ s2, VInstructions .A vm vst_rst2 portExt2 t2 s2 N ∧ s2 N ≤ RR_BOOT_STEPS + 8723 * N := by
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  have hst0_1 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf1)
  have hst0_2 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf2)
  have hC1 := vrrResetCleanCore_of_vStateWf hparse hwf1 hrom1
  have hC2 := vrrResetCleanCore_of_vStateWf hparse hwf2 hrom2
  have hACore : ∀ a, Dom.A.own a = true →
      ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_1))) a =
      ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_2))) a :=
    fun a ha => ramByte_eq_of_vMems_eq hst0_1 hst0_2 (hA a ha)
  have S1 := core64Clint_verilog_boundarySchedule_clintSchedule hparse hwf1 hrst1 hB1
  have S2 := core64Clint_verilog_boundarySchedule_clintSchedule hparse hwf2 hrst2 hB2
  obtain ⟨s2, hI2, hLe⟩ := core_roundRobin_A_gets_equally_far hC1 hC2 hACore S1 S2 s1 N
    ((vInstructions_iff_coreInstructions hparse hwf1 hrst1 .A s1 N).mp hSeq1) hBound
  exact ⟨s2, (vInstructions_iff_coreInstructions hparse hwf2 hrst2 .A s2 N).mpr hI2, hLe⟩

/-- **Combined equal-progress + timer-free confidentiality for Domain A on parsed `Core64Clint.verilog`.** -/
theorem verilog_roundRobin_A_gets_equally_far_and_learns_nothing
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0_1 vst0_2 vst_rst1 vst_rst2 : VState} {e_rst1 e_rst2 : BitVec 1}
    (hwf1 : VStateWf vm vst0_1) (hwf2 : VStateWf vm vst0_2)
    (hrom1 : VRRRomLoaded vst0_1) (hrom2 : VRRRomLoaded vst0_2)
    (hA : ∀ a, Dom.A.own a = true →
      vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a))
    (hrst1 : resetVModule vm (clintInputEnv e_rst1) vst0_1 = some vst_rst1)
    (hrst2 : resetVModule vm (clintInputEnv e_rst2) vst0_2 = some vst_rst2)
    {portExt1 portExt2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (hB1 : VBoundarySchedule vm vst_rst1 portExt1 t1)
    (hB2 : VBoundarySchedule vm vst_rst2 portExt2 t2)
    (s1 : Nat → Nat) (N : Nat)
    (hSeq1 : VInstructions .A vm vst_rst1 portExt1 t1 s1 N)
    (hBound : 75 * (RR_BOOT_STEPS + 8723 * N) + 8192 < 2 ^ 64) :
    ∃ s2 vst1 vst2,
      VInstructions .A vm vst_rst2 portExt2 t2 s2 N ∧
      s2 N ≤ RR_BOOT_STEPS + 8723 * N ∧
      runVModule vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1 ∧
      runVModule vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2 ∧
      VRRDomViewEq .A vst1 vst2 := by
  obtain ⟨s2, hSeq2, hLe⟩ :=
    verilog_roundRobin_A_gets_equally_far hparse hwf1 hwf2 hrom1 hrom2 hA hrst1 hrst2 hB1 hB2 s1 N hSeq1 hBound
  obtain ⟨vst1, vst2, hv1, hv2, hEq⟩ :=
    verilog_roundRobin_A_learns_nothing_no_timer hparse hwf1 hwf2 hrom1 hrom2 hA hrst1 hrst2 hB1 hB2 s1 s2 N hSeq1 hSeq2
  exact ⟨s2, vst1, vst2, hSeq2, hLe, hv1, hv2, hEq⟩

/-- **Domain B equal-progress theorem on parsed `Core64Clint.verilog`:**
    if Verilog run 1 reaches Domain B's `N`-th carried-out instruction, then any agreeing
    `VRRRomLoaded` pre-reset Verilog run 2 without 64-bit `mtime` wrap
    (`75 * (17964 + 8723 * N) + 8192 < 2 ^ 64`) whose IPC mailbox agrees with run 1 whenever run 2
    reaches Domain B's `i`-th carried-out instruction (`i < N`) also reaches Domain B's `N`-th
    carried-out instruction within `17964 + 8723 * N` instruction boundaries. -/
theorem verilog_roundRobin_B_gets_equally_far
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0_1 vst0_2 vst_rst1 vst_rst2 : VState} {e_rst1 e_rst2 : BitVec 1}
    (hwf1 : VStateWf vm vst0_1) (hwf2 : VStateWf vm vst0_2)
    (hrom1 : VRRRomLoaded vst0_1) (hrom2 : VRRRomLoaded vst0_2)
    (hB : ∀ a, Dom.B.own a = true →
      vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a))
    (hrst1 : resetVModule vm (clintInputEnv e_rst1) vst0_1 = some vst_rst1)
    (hrst2 : resetVModule vm (clintInputEnv e_rst2) vst0_2 = some vst_rst2)
    {portExt1 portExt2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (hB1 : VBoundarySchedule vm vst_rst1 portExt1 t1)
    (hB2 : VBoundarySchedule vm vst_rst2 portExt2 t2)
    (s1 : Nat → Nat) (N : Nat)
    (hSeq1 : VInstructions .B vm vst_rst1 portExt1 t1 s1 N)
    (hBound : 75 * (17964 + 8723 * N) + 8192 < 2 ^ 64)
    (hMb : ∀ i (s2' : Nat → Nat), i < N →
      VInstructions .B vm vst_rst2 portExt2 t2 s2' i →
      ∀ vst1_i vst2_i,
        runVModule vm (t1 (s1 i)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1_i →
        runVModule vm (t2 (s2' i)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2_i →
        ∀ a, inMailbox a = true →
          vst1_i.mems (vRamBank a) (vRamRow a) = vst2_i.mems (vRamBank a) (vRamRow a)) :
    ∃ s2, VInstructions .B vm vst_rst2 portExt2 t2 s2 N ∧ s2 N ≤ 17964 + 8723 * N := by
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  have hst0_1 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf1)
  have hst0_2 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf2)
  have hC1 := vrrResetCleanCore_of_vStateWf hparse hwf1 hrom1
  have hC2 := vrrResetCleanCore_of_vStateWf hparse hwf2 hrom2
  have hBCore : ∀ a, Dom.B.own a = true →
      ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_1))) a =
      ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_2))) a :=
    fun a ha => ramByte_eq_of_vMems_eq hst0_1 hst0_2 (hB a ha)
  have S1 := core64Clint_verilog_boundarySchedule_clintSchedule hparse hwf1 hrst1 hB1
  have S2 := core64Clint_verilog_boundarySchedule_clintSchedule hparse hwf2 hrst2 hB2
  obtain ⟨vst_rst1', hrst1', _, _, hRun1⟩ := core64Clint_verilog_reset_run_sent hparse hwf1 e_rst1 portExt1
  obtain ⟨vst_rst2', hrst2', _, _, hRun2⟩ := core64Clint_verilog_reset_run_sent hparse hwf2 e_rst2 portExt2
  have hEq1 : vst_rst1' = vst_rst1 := Option.some.inj (hrst1'.symm.trans hrst1)
  have hEq2 : vst_rst2' = vst_rst2 := Option.some.inj (hrst2'.symm.trans hrst2)
  subst hEq1 hEq2
  have hMbCore : ∀ i (s2' : Nat → Nat), i < N →
      CoreInstructions .B (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_2))
        (latchedExt portExt2) t2 s2' i →
      ∀ a, inMailbox a = true →
        ramByte (base (PhysProofSoC.Core64Clint.run (t1 (s1 i)) (latchedExt portExt1)
          (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_1)))) a =
        ramByte (base (PhysProofSoC.Core64Clint.run (t2 (s2' i)) (latchedExt portExt2)
          (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_2)))) a := by
    intro i s2' hi hI2' a ha
    obtain ⟨vst1_i, hvrun1_i, _, hmatch1_i, _⟩ := hRun1 (t1 (s1 i))
    obtain ⟨vst2_i, hvrun2_i, _, hmatch2_i, _⟩ := hRun2 (t2 (s2' i))
    exact ramByte_eq_of_vMems_eq hmatch1_i hmatch2_i
      (hMb i s2' hi ((vInstructions_iff_coreInstructions hparse hwf2 hrst2 .B s2' i).mpr hI2')
        vst1_i vst2_i hvrun1_i hvrun2_i a ha)
  obtain ⟨s2, hI2, hLe⟩ := core_roundRobin_B_gets_equally_far hC1 hC2 hBCore S1 S2 s1 N
    ((vInstructions_iff_coreInstructions hparse hwf1 hrst1 .B s1 N).mp hSeq1) hBound hMbCore
  exact ⟨s2, (vInstructions_iff_coreInstructions hparse hwf2 hrst2 .B s2 N).mpr hI2, hLe⟩

/-- **Combined equal-progress + timer-free confidentiality for Domain B on parsed `Core64Clint.verilog`.** -/
theorem verilog_roundRobin_B_gets_equally_far_and_learns_only_the_mailbox
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0_1 vst0_2 vst_rst1 vst_rst2 : VState} {e_rst1 e_rst2 : BitVec 1}
    (hwf1 : VStateWf vm vst0_1) (hwf2 : VStateWf vm vst0_2)
    (hrom1 : VRRRomLoaded vst0_1) (hrom2 : VRRRomLoaded vst0_2)
    (hB : ∀ a, Dom.B.own a = true →
      vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a))
    (hrst1 : resetVModule vm (clintInputEnv e_rst1) vst0_1 = some vst_rst1)
    (hrst2 : resetVModule vm (clintInputEnv e_rst2) vst0_2 = some vst_rst2)
    {portExt1 portExt2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (hB1 : VBoundarySchedule vm vst_rst1 portExt1 t1)
    (hB2 : VBoundarySchedule vm vst_rst2 portExt2 t2)
    (s1 : Nat → Nat) (N : Nat)
    (hSeq1 : VInstructions .B vm vst_rst1 portExt1 t1 s1 N)
    (hBound : 75 * (17964 + 8723 * N) + 8192 < 2 ^ 64)
    (hMb : ∀ i (s2' : Nat → Nat), i ≤ N →
      VInstructions .B vm vst_rst2 portExt2 t2 s2' i →
      ∀ vst1_i vst2_i,
        runVModule vm (t1 (s1 i)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1_i →
        runVModule vm (t2 (s2' i)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2_i →
        ∀ a, inMailbox a = true →
          vst1_i.mems (vRamBank a) (vRamRow a) = vst2_i.mems (vRamBank a) (vRamRow a)) :
    ∃ s2 vst1 vst2,
      VInstructions .B vm vst_rst2 portExt2 t2 s2 N ∧
      s2 N ≤ 17964 + 8723 * N ∧
      runVModule vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1 ∧
      runVModule vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2 ∧
      VRRDomViewEq .B vst1 vst2 := by
  obtain ⟨s2, hSeq2, hLe⟩ :=
    verilog_roundRobin_B_gets_equally_far hparse hwf1 hwf2 hrom1 hrom2 hB hrst1 hrst2 hB1 hB2 s1 N hSeq1 hBound
      (fun i s2' hi => hMb i s2' (Nat.le_of_lt hi))
  have hTake : ∀ i, i ≤ N → VInstructions .B vm vst_rst2 portExt2 t2 s2 i := fun i hi =>
    { first := hSeq2.first
      next := fun j hj => hSeq2.next j (Nat.lt_of_lt_of_le hj hi) }
  obtain ⟨vst1, vst2, hv1, hv2, hEq⟩ :=
    verilog_roundRobin_B_learns_only_the_mailbox_no_timer hparse hwf1 hwf2 hrom1 hrom2 hB hrst1 hrst2 hB1 hB2 s1 s2 N hSeq1 hSeq2
      (fun i hi => hMb i s2 hi (hTake i hi))
  exact ⟨s2, vst1, vst2, hSeq2, hLe, hv1, hv2, hEq⟩

/-! ### 4. Starvation Defense A → B on Parsed `Core64Clint.verilog` -/

/-- **Starvation defense A → B on parsed `Core64Clint.verilog`:**
    for EVERY well-typed `VRRRomLoaded` pre-reset Verilog state `vst0` (including any infinite loop
    or fault in Domain A), EVERY reset value `e_rst`, and EVERY external `irq_ext` stream `portExt`,
    synchronous reset succeeds and Domain B is guaranteed to begin executing in U-mode along the
    unique `VBoundarySchedule` `t` at some boundary `jB ≤ 17,964` (`t jB ≤ 1,347,300` cycles). -/
theorem verilog_roundRobin_a_loops_b_still_runs
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0 : VState} (hwf : VStateWf vm vst0) (hrom : VRRRomLoaded vst0)
    (e_rst : BitVec 1) (portExt : Nat → BitVec 1) :
    ∃ vst_rst t jB vst_jB armB,
      resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst ∧
      VBoundarySchedule vm vst_rst portExt t ∧
      RR_BOOT_STEPS < jB ∧ jB ≤ 17964 ∧ t jB ≤ 1347300 ∧
      runVModule vm (t jB) (fun c => clintInputEnv (portExt c)) vst_rst = some vst_jB ∧
      VClintRunning .B vst_jB ∧
      armB < jB ∧
      vst_jB.regs "mtimecmp" = some ⟨64, BitVec.ofNat 64 (t armB) + RR_QUANTUM⟩ := by
  have hC := vrrResetCleanCore_of_vStateWf hparse hwf hrom
  obtain ⟨vst_rst, hrst, _, _, hRun⟩ := core64Clint_verilog_reset_run_sent hparse hwf e_rst portExt
  obtain ⟨t, hB, _, S⟩ := core64Clint_verilog_boundarySchedule_exists hparse hwf hrst portExt
  obtain ⟨jB, h1, h2, hUb, armB, hArmLt, hCmp⟩ :=
    roundRobin_a_loops_b_still_runs hC.rom (initRegs _) S.valid
  obtain ⟨vst_jB, hvrun, _, hmatch_jB, _⟩ := hRun (t jB)
  have hRunB : CoreClintRunning .B
      (PhysProofSoC.Core64Clint.run (t jB) (latchedExt portExt)
        (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))) :=
    (coreClintRunning_rr_iff (S.sync jB) .B).mpr ⟨hUb.priv, hUb.satp⟩
  have hCmpCore : (PhysProofSoC.Core64Clint.run (t jB) (latchedExt portExt)
        (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))).reg .mtimecmp =
      BitVec.ofNat 64 (t armB) + RR_QUANTUM :=
    (S.sync jB).mtimecmp.trans hCmp
  have hRegCmp : vst_jB.regs "mtimecmp" = some ⟨64, BitVec.ofNat 64 (t armB) + RR_QUANTUM⟩ := by
    have h : vst_jB.regs "mtimecmp" = some ⟨64, (PhysProofSoC.Core64Clint.run (t jB) (latchedExt portExt)
        (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))).reg .mtimecmp⟩ :=
      hmatch_jB.1.1 .mtimecmp
    rw [h, hCmpCore]
  exact ⟨vst_rst, t, jB, vst_jB, armB, hrst, hB, h1, h2, Nat.le_trans (S.bound jB) (by omega),
    hvrun, (vClintRunning_iff_core hmatch_jB).mpr hRunB, hArmLt, hRegCmp⟩

/-! ### 5. End-to-End Multi-Switch Authenticated-IPC Pair Witness on Parsed `Core64Clint.verilog` -/

private theorem readU32_ram_congr_v {m1 m2 : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : ∀ j, j < 4 → m1 (a + BitVec.ofNat 64 j) = m2 (a + BitVec.ofNat 64 j)) :
    readU32 m1 a = readU32 m2 a := by
  have h0 := h 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU32; rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem readU64_ram_eq_v {s : State RC M} {m : ClintState} (h : PhysProofSoC.Core64Clint.SyncClint s m)
    {a : BitVec 64} (h1 : 0x80000000 ≤ a.toNat) (h2 : a.toNat + 8 ≤ 0x80010000) :
    readU64 (ramByte (base s)) a = readU64 m.irq.base.mem a := by
  have hb : ∀ j, j < 8 → inDram (a + BitVec.ofNat 64 j) = true := fun j hj =>
    dram_of_bounds_v (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
                     (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have h0 := h.irq.core.rel.ram a (by have := hb 0 (by decide); rwa [BitVec.add_zero] at this)
  unfold readU64
  rw [h0, h.irq.core.rel.ram _ (hb 1 (by decide)), h.irq.core.rel.ram _ (hb 2 (by decide)),
      h.irq.core.rel.ram _ (hb 3 (by decide)), h.irq.core.rel.ram _ (hb 4 (by decide)),
      h.irq.core.rel.ram _ (hb 5 (by decide)), h.irq.core.rel.ram _ (hb 6 (by decide)),
      h.irq.core.rel.ram _ (hb 7 (by decide))]

private theorem byte_of_readU64_eq_v {m1 m2 : BitVec 64 → BitVec 8} {x : BitVec 64}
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

private theorem verilog_rr_ipc_single_witness
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    (bg : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64) (e_rst : BitVec 1)
    (portExt : Nat → BitVec 1) :
    ∃ (vst0 vst_rst : VState) (t : Nat → Nat) (NA : Nat) (sA : Nat → Nat)
      (NB : Nat) (sB : Nat → Nat) (jB1 jA2 : Nat),
      VStateWf vm vst0 ∧ VRRRomLoaded vst0 ∧
      (∀ r : BitVec 5, vGpr? vst0 r = some (r0 r)) ∧
      (∀ a, inDram a = true → vRamByte? vst0 a = some (rrOverlayPrograms rrMsgDomA rrMsgDomB bg a)) ∧
      (∀ a, inDram a = true → vst0.mems (vRamBank a) (vRamRow a) = some ⟨8, rrOverlayPrograms rrMsgDomA rrMsgDomB bg a⟩) ∧
      resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst ∧
      VBoundarySchedule vm vst_rst portExt t ∧
      1 ≤ NA ∧ VInstructions .A vm vst_rst portExt t sA NA ∧
      sA 0 = RR_BOOT_STEPS ∧ sA 0 < jB1 ∧ jB1 < sA NA ∧ sA NA = jA2 ∧ sA NA ≤ 27000 ∧
      (∃ vstB, runVModule vm (t jB1) (fun c => clintInputEnv (portExt c)) vst_rst = some vstB ∧
        VClintRunning .B vstB) ∧
      1 ≤ NB ∧ VInstructions .B vm vst_rst portExt t sB NB ∧
      sB 0 ≤ jB1 ∧ jB1 < jA2 ∧ jA2 < sB NB ∧ sB NB ≤ 36000 ∧
      (∃ vstA, runVModule vm (t jA2) (fun c => clintInputEnv (portExt c)) vst_rst = some vstA ∧
        VClintRunning .A vstA) ∧
      (∀ k d, sA NA ≤ k → ∀ vst_k,
        runVModule vm (t k) (fun c => clintInputEnv (portExt c)) vst_rst = some vst_k →
        VClintRunning d vst_k →
        vSent vm (t k) (fun c => clintInputEnv (portExt c)) vst_rst = some (textIpc ++ textMac) ∧
        vReadU64? vst_k STAGE3_IPC_MSG_ADDR = some 42#64 ∧
        vReadU64? vst_k STAGE3_IPC_TAG_ADDR = some (tagOf 42#64) ∧
        (d = .B → vGpr? vst_k 10#5 = some 1#64)) ∧
      (∀ k, ∀ vst_k,
        runVModule vm (t k) (fun c => clintInputEnv (portExt c)) vst_rst = some vst_k →
        VClintRunning .B vst_k →
        vReadU64? vst_k STAGE3_IPC_MSG_ADDR = some 42#64 ∧
        vReadU64? vst_k STAGE3_IPC_TAG_ADDR = some (tagOf 42#64)) := by
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  let mem := rrOverlayPrograms rrMsgDomA rrMsgDomB bg
  have hRom : RRRomLoaded mem := rrOverlayPrograms_romLoaded rrMsgDomA rrMsgDomB bg
  obtain ⟨c, hClean, hRam, hRegs⟩ := rrResetCleanCore_exists mem hRom r0
  let vst0 := stateToVState PhysProofSoC.Core64Clint.names c
  have hm0 : StateMatchesClean PhysProofSoC.Core64Clint.names c vst0 :=
    stateToVState_matchesClean core64Clint_namesWf c
  have hwf0 : VStateWf vm vst0 := by rw [hvm]; exact vStateWf_of_stateMatchesClean hm0
  have hVrom0 : VRRRomLoaded vst0 := fun i hi => by
    rw [vReadU32?_eq_of_matches_clint hm0 (rrPcOf i), hClean.rom i hi]
  have hst0 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf0)
  have hRamEq : ∀ a, ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))) a =
      ramByte (base c) a := fun a => ramByte_eq_of_vMems_eq hst0 hm0 rfl
  obtain ⟨vst_rst, hrst, _, _, hRun⟩ := core64Clint_verilog_reset_run_sent hparse hwf0 e_rst portExt
  obtain ⟨t, hB, _, S⟩ := core64Clint_verilog_boundarySchedule_exists hparse hwf0 hrst portExt
  have hClean' := vrrResetCleanCore_of_vStateWf hparse hwf0 hVrom0
  have hLenA : rrMsgDomA.length = 4 := rfl
  have hLenB : rrMsgDomB.length = 4 := rfl
  have hRdA : ∀ i (hi : i < 4), readU32 (initMem (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0)))
      (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrMsgDomA[i] := by
    intro i hi
    have h1 := rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := i)
      (by omega) (by omega)
    refine (readU32_ram_congr_v fun j hj => (hRamEq _).trans (hRam _ (dram_of_bounds_v
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))).trans h1
  have hRdB : ∀ i (hi : i < 4), readU32 (initMem (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0)))
      (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrMsgDomB[i] := by
    intro i hi
    have h1 := rrOverlayPrograms_domB_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := i)
      (by omega) (by omega) (by omega)
    refine (readU32_ram_congr_v fun j hj => (hRamEq _).trans (hRam _ (dram_of_bounds_v
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))).trans h1
  obtain ⟨NA, sA, NB, sB, jB1, jA2, hNA, hIA, hsA0, hLt1, hLt2, hEqA, hLeA, hRunB1,
          hNB, hIB, hsB0, hLt3, hLt4, hLeB, hRunA2, hPost, hAllB⟩ :=
    rr_msg_multi_switch_execs hClean'.rom
      (hRdA 0 (by decide)) (hRdA 1 (by decide)) (hRdA 2 (by decide)) (hRdA 3 (by decide))
      (hRdB 0 (by decide)) (hRdB 1 (by decide)) (hRdB 2 (by decide)) (hRdB 3 (by decide))
      (initRegs _) S.valid
  have hIAV := (vInstructions_iff_coreInstructions hparse hwf0 hrst .A sA NA).mpr ((coreInstructions_iff S).mpr hIA)
  have hIBV := (vInstructions_iff_coreInstructions hparse hwf0 hrst .B sB NB).mpr ((coreInstructions_iff S).mpr hIB)
  obtain ⟨vstB1, hvrunB1, _, hmatchB1, _⟩ := hRun (t jB1)
  obtain ⟨vstA2, hvrunA2, _, hmatchA2, _⟩ := hRun (t jA2)
  refine ⟨vst0, vst_rst, t, NA, sA, NB, sB, jB1, jA2, hwf0, hVrom0,
    fun r => by rw [vGpr?_eq_of_matches_clint hm0 r, hRegs r],
    fun a ha => by rw [vRamByte?_eq_of_matches_clint hm0 a, hRam a ha],
    fun a ha => by rw [vState_mems_ramByte hm0 a, hRam a ha],
    hrst, hB, hNA, hIAV, hsA0, hLt1, hLt2, hEqA, hLeA,
    ⟨vstB1, hvrunB1, (vClintRunning_iff_core hmatchB1).mpr ((coreClintRunning_rr_iff (S.sync jB1) .B).mpr hRunB1)⟩,
    hNB, hIBV, hsB0, hLt3, hLt4, hLeB,
    ⟨vstA2, hvrunA2, (vClintRunning_iff_core hmatchA2).mpr ((coreClintRunning_rr_iff (S.sync jA2) .A).mpr hRunA2)⟩,
    ?_, ?_⟩
  · intro k d hk vst_k hvrun_k hRun_k
    obtain ⟨vst_k', hvrun_k', _, hmatch_k, hsent_k⟩ := hRun (t k)
    have hvEq : vst_k' = vst_k := Option.some.inj (hvrun_k'.symm.trans hvrun_k)
    subst hvEq
    have hCoreRun := (vClintRunning_iff_core hmatch_k).mp hRun_k
    have h := hPost k d hk ((coreClintRunning_rr_iff (S.sync k) d).mp hCoreRun)
    have hBaseDrive : ∀ (e : BitVec 1) (s : State RC M), base (drive e s) = base s := fun _ _ => rfl
    refine ⟨by rw [hsent_k, ← S.sent k, h.1],
      by rw [vReadU64?_eq_of_matches_clint hmatch_k STAGE3_IPC_MSG_ADDR, hBaseDrive,
             readU64_ram_eq_v (S.sync k) (by decide) (by decide), h.2.1],
      by rw [vReadU64?_eq_of_matches_clint hmatch_k STAGE3_IPC_TAG_ADDR, hBaseDrive,
             readU64_ram_eq_v (S.sync k) (by decide) (by decide), h.2.2.1],
      fun hd => by
        rw [vGpr?_eq_of_matches_clint hmatch_k 10#5, hBaseDrive,
            (S.sync k).irq.core.rel.regs 10#5 (by decide), h.2.2.2 hd]⟩
  · intro k vst_k hvrun_k hRun_k
    obtain ⟨vst_k', hvrun_k', _, hmatch_k, _⟩ := hRun (t k)
    have hvEq : vst_k' = vst_k := Option.some.inj (hvrun_k'.symm.trans hvrun_k)
    subst hvEq
    have hCoreRun := (vClintRunning_iff_core hmatch_k).mp hRun_k
    have hGe : RR_BOOT_STEPS ≤ k := Classical.byContradiction fun hlt =>
      absurd ((rr_boot_userA (initMem _) hClean'.rom (initRegs _) (schedSamples (latchedExt portExt) t)).2.2.2.2.2.2.2.2.2.1 _
        (Nat.lt_of_not_ge hlt) |>.1.symm.trans ((coreClintRunning_rr_iff (S.sync k) .B).mp hCoreRun).1) (by decide)
    have h := hAllB k hGe ((coreClintRunning_rr_iff (S.sync k) .B).mp hCoreRun)
    have hBaseDrive : ∀ (e : BitVec 1) (s : State RC M), base (drive e s) = base s := fun _ _ => rfl
    exact ⟨by rw [vReadU64?_eq_of_matches_clint hmatch_k STAGE3_IPC_MSG_ADDR, hBaseDrive,
                  readU64_ram_eq_v (S.sync k) (by decide) (by decide), h.1],
           by rw [vReadU64?_eq_of_matches_clint hmatch_k STAGE3_IPC_TAG_ADDR, hBaseDrive,
                  readU64_ram_eq_v (S.sync k) (by decide) (by decide), h.2]⟩

private theorem vInstructions_take {d vm vst_rst portExt t s N M}
    (h : VInstructions d vm vst_rst portExt t s N) (hM : M ≤ N) :
    VInstructions d vm vst_rst portExt t s M where
  first := h.first
  next i hi := h.next i (Nat.lt_of_lt_of_le hi hM)

private theorem vInstructions_exec {d vm vst_rst portExt t s N}
    (h : VInstructions d vm vst_rst portExt t s N) :
    ∀ i, i ≤ N → VExec d vm vst_rst portExt t (s i)
  | 0, _ => h.first.1
  | i + 1, hi => (h.next i hi).2.1

private theorem vInstructions_strictMono {d vm vst_rst portExt t s N}
    (h : VInstructions d vm vst_rst portExt t s N) :
    ∀ {i j}, i < j → j ≤ N → s i < s j := by
  intro i j hij hjN
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ j ih =>
    have hstep := (h.next j (Nat.lt_of_succ_le hjN)).1
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · exact Nat.lt_trans (ih hlt (Nat.le_of_succ_le hjN)) hstep
    · exact hstep

private theorem vInstructions_unique {d vm vst_rst portExt t s1 s2 N}
    (h1 : VInstructions d vm vst_rst portExt t s1 N)
    (h2 : VInstructions d vm vst_rst portExt t s2 N) :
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

private theorem vInstructions_le_self {d vm vst_rst portExt t s N}
    (h : VInstructions d vm vst_rst portExt t s N) :
    ∀ i, i ≤ N → i ≤ s i := by
  intro i
  induction i with
  | zero => intro _; exact Nat.zero_le _
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := (h.next i hi).1
    omega

/-- **End-to-end non-vacuity and multi-switch authenticated-IPC pair witness directly on parsed
    `Core64Clint.verilog` (`verilog_roundRobin_no_timer_ipc_pair_witness`):**
    proves `parseVerilogModule Core64Clint.verilog` succeeds with `vm`, and for ANY two arbitrary
    initial 32-slot register files `r0, r0'`, ANY reset values `e_rst1, e_rst2`, and ANY external
    `irq_ext` port streams `portExt1, portExt2`:
    1. **Domain A pair:** builds two distinct well-typed `VRRRomLoaded` pre-reset Verilog states
       differing in Domain B's private DRAM byte `0x80005000` (`0x11#8` vs `0x22#8`), executes
       synchronous reset and `runVModule` across real `A → B → A` switches before `N`, observes
       `"IPC_MAC_"` directly on the Verilog UART output ports (`vSent`) and `(42, tagOf 42)` in
       `bank0..bank7`, and witnesses `VRRDomViewEq .A` via `verilog_roundRobin_A_learns_nothing_no_timer`.
    2. **Domain B pair:** symmetrically builds two distinct pre-reset Verilog states differing in
       Domain A's private DRAM byte `0x80003000` (`0x33#8` vs `0x44#8`), executes real `B → A → B`
       switches before `M`, observes `regs[10] = 1#64`, `vSent = some "IPC_MAC_"`, and `(42, tagOf 42)`
       in `bank0..bank7`, and witnesses `VRRDomViewEq .B` via
       `verilog_roundRobin_B_learns_only_the_mailbox_no_timer`. -/
theorem verilog_roundRobin_no_timer_ipc_pair_witness
    (r0 r0' : BitVec 5 → BitVec 64) (e_rst1 e_rst2 : BitVec 1)
    (portExt1 portExt2 : Nat → BitVec 1) :
    ∃ vm,
      parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm ∧
      (∃ vst0_1 vst0_2 vst_rst1 vst_rst2 t1 t2 s1 s2 N jB1 jB2 vstB1 vstB2 vst1 vst2,
        VStateWf vm vst0_1 ∧ VStateWf vm vst0_2 ∧
        VRRRomLoaded vst0_1 ∧ VRRRomLoaded vst0_2 ∧
        (∀ r : BitVec 5, vGpr? vst0_1 r = some (r0 r) ∧ vGpr? vst0_2 r = some (r0' r)) ∧
        (∀ a, Dom.A.own a = true →
          vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a)) ∧
        vRamByte? vst0_1 0x80005000#64 = some 0x11#8 ∧
        vRamByte? vst0_2 0x80005000#64 = some 0x22#8 ∧
        resetVModule vm (clintInputEnv e_rst1) vst0_1 = some vst_rst1 ∧
        resetVModule vm (clintInputEnv e_rst2) vst0_2 = some vst_rst2 ∧
        VBoundarySchedule vm vst_rst1 portExt1 t1 ∧
        VBoundarySchedule vm vst_rst2 portExt2 t2 ∧
        1 ≤ N ∧
        VInstructions .A vm vst_rst1 portExt1 t1 s1 N ∧
        VInstructions .A vm vst_rst2 portExt2 t2 s2 N ∧
        s1 0 < jB1 ∧ jB1 < s1 N ∧
        runVModule vm (t1 jB1) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vstB1 ∧
        VClintRunning .B vstB1 ∧
        s2 0 < jB2 ∧ jB2 < s2 N ∧
        runVModule vm (t2 jB2) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vstB2 ∧
        VClintRunning .B vstB2 ∧
        runVModule vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1 ∧
        runVModule vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2 ∧
        vSent vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some (textIpc ++ textMac) ∧
        vSent vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some (textIpc ++ textMac) ∧
        vReadU64? vst1 STAGE3_IPC_MSG_ADDR = some 42#64 ∧
        vReadU64? vst2 STAGE3_IPC_MSG_ADDR = some 42#64 ∧
        vReadU64? vst1 STAGE3_IPC_TAG_ADDR = some (tagOf 42#64) ∧
        vReadU64? vst2 STAGE3_IPC_TAG_ADDR = some (tagOf 42#64) ∧
        VRRDomViewEq .A vst1 vst2) ∧
      (∃ vst0_1 vst0_2 vst_rst1 vst_rst2 t1 t2 s1 s2 M jA1 jA2 vstA1 vstA2 vst1 vst2,
        VStateWf vm vst0_1 ∧ VStateWf vm vst0_2 ∧
        VRRRomLoaded vst0_1 ∧ VRRRomLoaded vst0_2 ∧
        (∀ r : BitVec 5, vGpr? vst0_1 r = some (r0 r) ∧ vGpr? vst0_2 r = some (r0' r)) ∧
        (∀ a, Dom.B.own a = true →
          vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a)) ∧
        vRamByte? vst0_1 0x80003000#64 = some 0x33#8 ∧
        vRamByte? vst0_2 0x80003000#64 = some 0x44#8 ∧
        resetVModule vm (clintInputEnv e_rst1) vst0_1 = some vst_rst1 ∧
        resetVModule vm (clintInputEnv e_rst2) vst0_2 = some vst_rst2 ∧
        VBoundarySchedule vm vst_rst1 portExt1 t1 ∧
        VBoundarySchedule vm vst_rst2 portExt2 t2 ∧
        1 ≤ M ∧
        VInstructions .B vm vst_rst1 portExt1 t1 s1 M ∧
        VInstructions .B vm vst_rst2 portExt2 t2 s2 M ∧
        (∀ i, i ≤ M → ∀ vst1_i vst2_i,
          runVModule vm (t1 (s1 i)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1_i →
          runVModule vm (t2 (s2 i)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2_i →
          ∀ a, inMailbox a = true →
            vst1_i.mems (vRamBank a) (vRamRow a) = vst2_i.mems (vRamBank a) (vRamRow a)) ∧
        s1 0 < jA1 ∧ jA1 < s1 M ∧
        runVModule vm (t1 jA1) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vstA1 ∧
        VClintRunning .A vstA1 ∧
        s2 0 < jA2 ∧ jA2 < s2 M ∧
        runVModule vm (t2 jA2) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vstA2 ∧
        VClintRunning .A vstA2 ∧
        runVModule vm (t1 (s1 M)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1 ∧
        runVModule vm (t2 (s2 M)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2 ∧
        vGpr? vst1 10#5 = some 1#64 ∧
        vGpr? vst2 10#5 = some 1#64 ∧
        vSent vm (t1 (s1 M)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some (textIpc ++ textMac) ∧
        vSent vm (t2 (s2 M)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some (textIpc ++ textMac) ∧
        vReadU64? vst1 STAGE3_IPC_MSG_ADDR = some 42#64 ∧
        vReadU64? vst2 STAGE3_IPC_MSG_ADDR = some 42#64 ∧
        vReadU64? vst1 STAGE3_IPC_TAG_ADDR = some (tagOf 42#64) ∧
        vReadU64? vst2 STAGE3_IPC_TAG_ADDR = some (tagOf 42#64) ∧
        VRRDomViewEq .B vst1 vst2) := by
  let vm := moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs
  have hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm := core64Clint_verilog_parse
  have hOvEq : ∀ (bg1 bg2 : BitVec 64 → BitVec 8) (a : BitVec 64),
      bg1 a = bg2 a →
      rrOverlayPrograms rrMsgDomA rrMsgDomB bg1 a =
      rrOverlayPrograms rrMsgDomA rrMsgDomB bg2 a := by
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
    have h1 : loadWordListByte MROM_BASE bootStage3RoundRobinRom a = none := by
      rcases ha with rfl | rfl <;> decide +kernel
    have h2 : loadWordListByte DOMA_CODE_BASE rrMsgDomA a = none := by
      rcases ha with rfl | rfl <;> decide +kernel
    have h3 : loadWordListByte DOMB_CODE_BASE rrMsgDomB a = none := by
      rcases ha with rfl | rfl <;> decide +kernel
    unfold rrOverlayPrograms; rw [h1, h2, h3]
  have hMbEqOfV : ∀ {vst1 vst2 : VState} (hwf1 : VStateWf vm vst1) (hwf2 : VStateWf vm vst2),
      vReadU64? vst1 STAGE3_IPC_MSG_ADDR = some 42#64 ∧ vReadU64? vst1 STAGE3_IPC_TAG_ADDR = some (tagOf 42#64) →
      vReadU64? vst2 STAGE3_IPC_MSG_ADDR = some 42#64 ∧ vReadU64? vst2 STAGE3_IPC_TAG_ADDR = some (tagOf 42#64) →
      ∀ a, inMailbox a = true →
        vst1.mems (vRamBank a) (vRamRow a) = vst2.mems (vRamBank a) (vRamRow a) := by
    intro vst1 vst2 hwf1 hwf2 h1 h2 a ha
    have hm1 := stateMatchesClean_of_vStateWf core64Clint_namesWf hwf1
    have hm2 := stateMatchesClean_of_vStateWf core64Clint_namesWf hwf2
    rw [vReadU64?_eq_of_matches_clint hm1, vReadU64?_eq_of_matches_clint hm1] at h1
    rw [vReadU64?_eq_of_matches_clint hm2, vReadU64?_eq_of_matches_clint hm2] at h2
    have hMsgEq : readU64 (ramByte (base (vStateToHdl PhysProofSoC.Core64Clint.names vst1))) STAGE3_IPC_MSG_ADDR =
        readU64 (ramByte (base (vStateToHdl PhysProofSoC.Core64Clint.names vst2))) STAGE3_IPC_MSG_ADDR :=
      (Option.some.inj h1.1).trans (Option.some.inj h2.1).symm
    have hTagEq : readU64 (ramByte (base (vStateToHdl PhysProofSoC.Core64Clint.names vst1))) STAGE3_IPC_TAG_ADDR =
        readU64 (ramByte (base (vStateToHdl PhysProofSoC.Core64Clint.names vst2))) STAGE3_IPC_TAG_ADDR :=
      (Option.some.inj h1.2).trans (Option.some.inj h2.2).symm
    have hMbA : 0x80001040 ≤ a.toNat ∧ a.toNat ≤ 0x8000104F := by
      unfold inMailbox at ha
      simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha
      exact ha
    have hByte : ramByte (base (vStateToHdl PhysProofSoC.Core64Clint.names vst1)) a =
        ramByte (base (vStateToHdl PhysProofSoC.Core64Clint.names vst2)) a := by
      by_cases hLo : a.toNat < 0x80001048
      · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001040 := ⟨_, rfl⟩
        have he : a = STAGE3_IPC_MSG_ADDR + BitVec.ofNat 64 j := by
          apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [he]; exact byte_of_readU64_eq_v hMsgEq j (by omega)
      · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001048 := ⟨_, rfl⟩
        have he : a = STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j := by
          apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [he]; exact byte_of_readU64_eq_v hTagEq j (by omega)
    rw [vState_mems_ramByte hm1 a, vState_mems_ramByte hm2 a, hByte]
  refine ⟨vm, hparse, ?_, ?_⟩
  · let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x11#8 else 0#8
    let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x22#8 else 0#8
    obtain ⟨vst0_1, vst_rst1, t1, NA1, sA1, _, _, jB1, _, hwf1, hrom1, hG1, hRb1, hRm1, hrst1, hB1,
            hNA1, hIA1, _, hLt1a, hLt1b, _, hLe1, ⟨vstB1, hvB1, hRunB1⟩, _, _, _, _, _, _, _, hPost1, _⟩ :=
      verilog_rr_ipc_single_witness hparse bg1 r0 e_rst1 portExt1
    obtain ⟨vst0_2, vst_rst2, t2, NA2, sA2, _, _, jB2, _, hwf2, hrom2, hG2, hRb2, hRm2, hrst2, hB2,
            hNA2, hIA2, _, hLt2a, hLt2b, _, hLe2, ⟨vstB2, hvB2, hRunB2⟩, _, _, _, _, _, _, _, hPost2, _⟩ :=
      verilog_rr_ipc_single_witness hparse bg2 r0' e_rst2 portExt2
    have hAgreeA : ∀ a, Dom.A.own a = true →
        vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a) := by
      intro a ha
      rw [hRm1 a (dram_of_domOwn_v ha), hRm2 a (dram_of_domOwn_v ha)]
      have hByte : rrOverlayPrograms rrMsgDomA rrMsgDomB bg1 a =
          rrOverlayPrograms rrMsgDomA rrMsgDomB bg2 a := by
        apply hOvEq
        have hNe : a ≠ 0x80005000#64 := fun e => by
          subst e; unfold Dom.own Dom.code Dom.data inDomACode inDomAData at ha; exact absurd ha (by decide)
        simp [bg1, bg2, hNe]
      rw [hByte]
    have hB1_byte : vRamByte? vst0_1 0x80005000#64 = some 0x11#8 := by
      rw [hRb1 _ (dram_of_bounds_v (by decide) (by decide)), hOvKeep bg1 _ (.inr rfl)]; rfl
    have hB2_byte : vRamByte? vst0_2 0x80005000#64 = some 0x22#8 := by
      rw [hRb2 _ (dram_of_bounds_v (by decide) (by decide)), hOvKeep bg2 _ (.inr rfl)]; rfl
    have hNA1Le : NA1 ≤ 27000 := Nat.le_trans (vInstructions_le_self hIA1 NA1 (Nat.le_refl _)) hLe1
    have hNA2Le : NA2 ≤ 27000 := Nat.le_trans (vInstructions_le_self hIA2 NA2 (Nat.le_refl _)) hLe2
    by_cases hCmp : NA1 ≤ NA2
    · obtain ⟨sA1', hIA1', _⟩ :=
        verilog_roundRobin_A_gets_equally_far hparse hwf2 hwf1 hrom2 hrom1 (fun a ha => (hAgreeA a ha).symm)
          hrst2 hrst1 hB2 hB1 sA2 NA2 hIA2 (by unfold RR_BOOT_STEPS; omega)
      have hs0Eq : sA1' 0 = sA1 0 := vInstructions_unique (vInstructions_take hIA1' hCmp) hIA1 0 (Nat.zero_le _)
      have hsNA1Eq : sA1' NA1 = sA1 NA1 := vInstructions_unique (vInstructions_take hIA1' hCmp) hIA1 NA1 (Nat.le_refl _)
      have hMono : sA1 NA1 ≤ sA1' NA2 := by
        rw [← hsNA1Eq]
        rcases Nat.lt_or_eq_of_le hCmp with hlt | rfl
        · exact Nat.le_of_lt (vInstructions_strictMono hIA1' hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      obtain ⟨vst1, vst2, hv1, hv2, hView⟩ :=
        verilog_roundRobin_A_learns_nothing_no_timer hparse hwf1 hwf2 hrom1 hrom2 hAgreeA
          hrst1 hrst2 hB1 hB2 sA1' sA2 NA2 hIA1' hIA2
      have hP1 := hPost1 (sA1' NA2) .A hMono vst1 hv1 hView.run1
      have hP2 := hPost2 (sA2 NA2) .A (Nat.le_refl _) vst2 hv2 hView.run2
      exact ⟨vst0_1, vst0_2, vst_rst1, vst_rst2, t1, t2, sA1', sA2, NA2, jB1, jB2, vstB1, vstB2, vst1, vst2,
        hwf1, hwf2, hrom1, hrom2, fun r => ⟨hG1 r, hG2 r⟩, hAgreeA, hB1_byte, hB2_byte,
        hrst1, hrst2, hB1, hB2, hNA2, hIA1', hIA2, by omega, by omega, hvB1, hRunB1,
        hLt2a, hLt2b, hvB2, hRunB2, hv1, hv2, hP1.1, hP2.1, hP1.2.1, hP2.2.1, hP1.2.2.1, hP2.2.2.1, hView⟩
    · have hCmp' : NA2 ≤ NA1 := by omega
      obtain ⟨sA2', hIA2', _⟩ :=
        verilog_roundRobin_A_gets_equally_far hparse hwf1 hwf2 hrom1 hrom2 hAgreeA
          hrst1 hrst2 hB1 hB2 sA1 NA1 hIA1 (by unfold RR_BOOT_STEPS; omega)
      have hs0Eq : sA2' 0 = sA2 0 := vInstructions_unique (vInstructions_take hIA2' hCmp') hIA2 0 (Nat.zero_le _)
      have hsNA2Eq : sA2' NA2 = sA2 NA2 := vInstructions_unique (vInstructions_take hIA2' hCmp') hIA2 NA2 (Nat.le_refl _)
      have hMono : sA2 NA2 ≤ sA2' NA1 := by
        rw [← hsNA2Eq]
        rcases Nat.lt_or_eq_of_le hCmp' with hlt | rfl
        · exact Nat.le_of_lt (vInstructions_strictMono hIA2' hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      obtain ⟨vst1, vst2, hv1, hv2, hView⟩ :=
        verilog_roundRobin_A_learns_nothing_no_timer hparse hwf1 hwf2 hrom1 hrom2 hAgreeA
          hrst1 hrst2 hB1 hB2 sA1 sA2' NA1 hIA1 hIA2'
      have hP1 := hPost1 (sA1 NA1) .A (Nat.le_refl _) vst1 hv1 hView.run1
      have hP2 := hPost2 (sA2' NA1) .A hMono vst2 hv2 hView.run2
      exact ⟨vst0_1, vst0_2, vst_rst1, vst_rst2, t1, t2, sA1, sA2', NA1, jB1, jB2, vstB1, vstB2, vst1, vst2,
        hwf1, hwf2, hrom1, hrom2, fun r => ⟨hG1 r, hG2 r⟩, hAgreeA, hB1_byte, hB2_byte,
        hrst1, hrst2, hB1, hB2, hNA1, hIA1, hIA2', hLt1a, hLt1b, hvB1, hRunB1,
        by omega, by omega, hvB2, hRunB2, hv1, hv2, hP1.1, hP2.1, hP1.2.1, hP2.2.1, hP1.2.2.1, hP2.2.2.1, hView⟩
  · let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x33#8 else 0#8
    let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x44#8 else 0#8
    obtain ⟨vst0_1, vst_rst1, t1, NA1, sA1, NB1, sB1, jB1, jA1, hwf1, hrom1, hG1, hRb1, hRm1, hrst1, hB1,
            _, _, _, _, _, hEqA1, _, _, hNB1, hIB1, hLeB1, hLtBA1, hLtB1, hLeBEnd1, ⟨vstA1, hvA1, hRunA1⟩,
            hPost1, hAllB1⟩ :=
      verilog_rr_ipc_single_witness hparse bg1 r0 e_rst1 portExt1
    obtain ⟨vst0_2, vst_rst2, t2, NA2, sA2, NB2, sB2, jB2, jA2, hwf2, hrom2, hG2, hRb2, hRm2, hrst2, hB2,
            _, _, _, _, _, hEqA2, _, _, hNB2, hIB2, hLeB2, hLtBA2, hLtB2, hLeBEnd2, ⟨vstA2, hvA2, hRunA2⟩,
            hPost2, hAllB2⟩ :=
      verilog_rr_ipc_single_witness hparse bg2 r0' e_rst2 portExt2
    have hAgreeB : ∀ a, Dom.B.own a = true →
        vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a) := by
      intro a ha
      rw [hRm1 a (dram_of_domOwn_v ha), hRm2 a (dram_of_domOwn_v ha)]
      have hByte : rrOverlayPrograms rrMsgDomA rrMsgDomB bg1 a =
          rrOverlayPrograms rrMsgDomA rrMsgDomB bg2 a := by
        apply hOvEq
        have hNe : a ≠ 0x80003000#64 := fun e => by
          subst e; unfold Dom.own Dom.code Dom.data inDomBCode inDomBData at ha; exact absurd ha (by decide)
        simp [bg1, bg2, hNe]
      rw [hByte]
    have hA1_byte : vRamByte? vst0_1 0x80003000#64 = some 0x33#8 := by
      rw [hRb1 _ (dram_of_bounds_v (by decide) (by decide)), hOvKeep bg1 _ (.inl rfl)]; rfl
    have hA2_byte : vRamByte? vst0_2 0x80003000#64 = some 0x44#8 := by
      rw [hRb2 _ (dram_of_bounds_v (by decide) (by decide)), hOvKeep bg2 _ (.inl rfl)]; rfl
    have hNB1Le : NB1 ≤ 36000 := Nat.le_trans (vInstructions_le_self hIB1 NB1 (Nat.le_refl _)) hLeBEnd1
    have hNB2Le : NB2 ≤ 36000 := Nat.le_trans (vInstructions_le_self hIB2 NB2 (Nat.le_refl _)) hLeBEnd2
    obtain ⟨vst_rst1', hrst1', _, _, hRun1⟩ := core64Clint_verilog_reset_run_sent hparse hwf1 e_rst1 portExt1
    obtain ⟨vst_rst2', hrst2', _, _, hRun2⟩ := core64Clint_verilog_reset_run_sent hparse hwf2 e_rst2 portExt2
    have hEqR1 : vst_rst1' = vst_rst1 := Option.some.inj (hrst1'.symm.trans hrst1)
    have hEqR2 : vst_rst2' = vst_rst2 := Option.some.inj (hrst2'.symm.trans hrst2)
    subst hEqR1 hEqR2
    have hMbPair : ∀ k1 k2 vst1_k vst2_k,
        runVModule vm (t1 k1) (fun c => clintInputEnv (portExt1 c)) vst_rst1' = some vst1_k →
        runVModule vm (t2 k2) (fun c => clintInputEnv (portExt2 c)) vst_rst2' = some vst2_k →
        VClintRunning .B vst1_k → VClintRunning .B vst2_k →
        ∀ a, inMailbox a = true →
          vst1_k.mems (vRamBank a) (vRamRow a) = vst2_k.mems (vRamBank a) (vRamRow a) := by
      intro k1 k2 vst1_k vst2_k hv1_k hv2_k hR1 hR2 a ha
      obtain ⟨v1', hv1', hw1', _, _⟩ := hRun1 (t1 k1)
      obtain ⟨v2', hv2', hw2', _, _⟩ := hRun2 (t2 k2)
      have he1 : v1' = vst1_k := Option.some.inj (hv1'.symm.trans hv1_k)
      have he2 : v2' = vst2_k := Option.some.inj (hv2'.symm.trans hv2_k)
      subst he1 he2
      exact hMbEqOfV hw1' hw2' (hAllB1 k1 v1' hv1_k hR1) (hAllB2 k2 v2' hv2_k hR2) a ha
    have hRunOfExec : ∀ {vst_rst portExt t k vst_k},
        VExec .B vm vst_rst portExt t k →
        runVModule vm (t k) (fun c => clintInputEnv (portExt c)) vst_rst = some vst_k →
        VClintRunning .B vst_k := by
      intro vst_rst portExt t k vst_k hE hv
      obtain ⟨vst_k', _, hv', hR, _, _⟩ := hE
      have he : vst_k' = vst_k := Option.some.inj (hv'.symm.trans hv)
      exact he ▸ hR
    by_cases hCmp : NB1 ≤ NB2
    · obtain ⟨sB1', hIB1', _⟩ :=
        verilog_roundRobin_B_gets_equally_far hparse hwf2 hwf1 hrom2 hrom1 (fun a ha => (hAgreeB a ha).symm)
          hrst2 hrst1 hB2 hB1 sB2 NB2 hIB2 (by omega)
          (fun i s1' hi hI1' vst2_i vst1_i hv2_i hv1_i a ha =>
            (hMbPair (s1' i) (sB2 i) vst1_i vst2_i hv1_i hv2_i
              (hRunOfExec (vInstructions_exec hI1' i (Nat.le_refl _)) hv1_i)
              (hRunOfExec (vInstructions_exec hIB2 i (by omega)) hv2_i) a ha).symm)
      have hs0Eq : sB1' 0 = sB1 0 := vInstructions_unique (vInstructions_take hIB1' hCmp) hIB1 0 (Nat.zero_le _)
      have hsNB1Eq : sB1' NB1 = sB1 NB1 := vInstructions_unique (vInstructions_take hIB1' hCmp) hIB1 NB1 (Nat.le_refl _)
      have hMono : sB1 NB1 ≤ sB1' NB2 := by
        rw [← hsNB1Eq]
        rcases Nat.lt_or_eq_of_le hCmp with hlt | rfl
        · exact Nat.le_of_lt (vInstructions_strictMono hIB1' hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hMbAll : ∀ i, i ≤ NB2 → ∀ vst1_i vst2_i,
          runVModule vm (t1 (sB1' i)) (fun c => clintInputEnv (portExt1 c)) vst_rst1' = some vst1_i →
          runVModule vm (t2 (sB2 i)) (fun c => clintInputEnv (portExt2 c)) vst_rst2' = some vst2_i →
          ∀ a, inMailbox a = true →
            vst1_i.mems (vRamBank a) (vRamRow a) = vst2_i.mems (vRamBank a) (vRamRow a) :=
        fun i hi vst1_i vst2_i hv1_i hv2_i =>
          hMbPair (sB1' i) (sB2 i) vst1_i vst2_i hv1_i hv2_i
            (hRunOfExec (vInstructions_exec hIB1' i hi) hv1_i)
            (hRunOfExec (vInstructions_exec hIB2 i hi) hv2_i)
      obtain ⟨vst1, vst2, hv1, hv2, hView⟩ :=
        verilog_roundRobin_B_learns_only_the_mailbox_no_timer hparse hwf1 hwf2 hrom1 hrom2 hAgreeB
          hrst1 hrst2 hB1 hB2 sB1' sB2 NB2 hIB1' hIB2 hMbAll
      have hP1 := hPost1 (sB1' NB2) .B (by omega) vst1 hv1 hView.run1
      have hP2 := hPost2 (sB2 NB2) .B (by omega) vst2 hv2 hView.run2
      exact ⟨vst0_1, vst0_2, vst_rst1', vst_rst2', t1, t2, sB1', sB2, NB2, jA1, jA2, vstA1, vstA2, vst1, vst2,
        hwf1, hwf2, hrom1, hrom2, fun r => ⟨hG1 r, hG2 r⟩, hAgreeB, hA1_byte, hA2_byte,
        hrst1, hrst2, hB1, hB2, hNB2, hIB1', hIB2, hMbAll,
        by omega, by omega, hvA1, hRunA1, by omega, hLtB2, hvA2, hRunA2,
        hv1, hv2, hP1.2.2.2 rfl, hP2.2.2.2 rfl, hP1.1, hP2.1, hP1.2.1, hP2.2.1, hP1.2.2.1, hP2.2.2.1, hView⟩
    · have hCmp' : NB2 ≤ NB1 := by omega
      obtain ⟨sB2', hIB2', _⟩ :=
        verilog_roundRobin_B_gets_equally_far hparse hwf1 hwf2 hrom1 hrom2 hAgreeB
          hrst1 hrst2 hB1 hB2 sB1 NB1 hIB1 (by omega)
          (fun i s2' hi hI2' vst1_i vst2_i hv1_i hv2_i a ha =>
            hMbPair (sB1 i) (s2' i) vst1_i vst2_i hv1_i hv2_i
              (hRunOfExec (vInstructions_exec hIB1 i (by omega)) hv1_i)
              (hRunOfExec (vInstructions_exec hI2' i (Nat.le_refl _)) hv2_i) a ha)
      have hs0Eq : sB2' 0 = sB2 0 := vInstructions_unique (vInstructions_take hIB2' hCmp') hIB2 0 (Nat.zero_le _)
      have hsNB2Eq : sB2' NB2 = sB2 NB2 := vInstructions_unique (vInstructions_take hIB2' hCmp') hIB2 NB2 (Nat.le_refl _)
      have hMono : sB2 NB2 ≤ sB2' NB1 := by
        rw [← hsNB2Eq]
        rcases Nat.lt_or_eq_of_le hCmp' with hlt | rfl
        · exact Nat.le_of_lt (vInstructions_strictMono hIB2' hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hMbAll : ∀ i, i ≤ NB1 → ∀ vst1_i vst2_i,
          runVModule vm (t1 (sB1 i)) (fun c => clintInputEnv (portExt1 c)) vst_rst1' = some vst1_i →
          runVModule vm (t2 (sB2' i)) (fun c => clintInputEnv (portExt2 c)) vst_rst2' = some vst2_i →
          ∀ a, inMailbox a = true →
            vst1_i.mems (vRamBank a) (vRamRow a) = vst2_i.mems (vRamBank a) (vRamRow a) :=
        fun i hi vst1_i vst2_i hv1_i hv2_i =>
          hMbPair (sB1 i) (sB2' i) vst1_i vst2_i hv1_i hv2_i
            (hRunOfExec (vInstructions_exec hIB1 i hi) hv1_i)
            (hRunOfExec (vInstructions_exec hIB2' i hi) hv2_i)
      obtain ⟨vst1, vst2, hv1, hv2, hView⟩ :=
        verilog_roundRobin_B_learns_only_the_mailbox_no_timer hparse hwf1 hwf2 hrom1 hrom2 hAgreeB
          hrst1 hrst2 hB1 hB2 sB1 sB2' NB1 hIB1 hIB2' hMbAll
      have hP1 := hPost1 (sB1 NB1) .B (by omega) vst1 hv1 hView.run1
      have hP2 := hPost2 (sB2' NB1) .B (by omega) vst2 hv2 hView.run2
      exact ⟨vst0_1, vst0_2, vst_rst1', vst_rst2', t1, t2, sB1, sB2', NB1, jA1, jA2, vstA1, vstA2, vst1, vst2,
        hwf1, hwf2, hrom1, hrom2, fun r => ⟨hG1 r, hG2 r⟩, hAgreeB, hA1_byte, hA2_byte,
        hrst1, hrst2, hB1, hB2, hNB1, hIB1, hIB2', hMbAll,
        by omega, hLtB1, hvA1, hRunA1, by omega, by omega, hvA2, hRunA2,
        hv1, hv2, hP1.2.2.2 rfl, hP2.2.2.2 rfl, hP1.1, hP2.1, hP1.2.1, hP2.2.1, hP1.2.2.1, hP2.2.2.1, hView⟩

end PhysProofSystem.VerilogRoundRobinNoTimer
