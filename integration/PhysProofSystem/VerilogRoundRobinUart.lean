import PhysProofSystem.CoreRoundRobinUart
import PhysProofSystem.VerilogRoundRobinNoTimer

/-!
# PhysProofSystem.VerilogRoundRobinUart — The Serial Port (`vSent`) in Secrecy on Parsed `Core64Clint.verilog`

Lifts every positive UART secrecy theorem and every concrete UART leak theorem of
`PhysProofSystem.CoreRoundRobinUart` directly onto the parsed emitted Verilog-2005 text
`Core64Clint.verilog` under `PhysProofSoC.Verilog` (`parseVerilogModule`, `resetVModule`,
`runVModule`, and `vSent` read directly from the `"uart_valid"` and `"uart_byte"` output ports),
with ZERO `Hdl.State` or ISA model in any public theorem statement:

1. **Universal Parsed-Verilog UART Record Attribution (`verilog_roundRobin_uart_records_at_user`):**
   at every U-mode boundary `t k`, `vSent` emits `some (encodeUartRecords rs)` whose `.ipc` record
   projection depends solely on the IPC mailbox tag in `bank0..bank7` and whose non-`.ipc` record
   projection is empty whenever `VDomBNoVerifyBefore` holds.
2. **Domain B Secrecy on Parsed `Core64Clint.verilog` INCLUDES `vSent` — Zero Extra Hypotheses
   (`verilog_roundRobin_B_learns_only_the_mailbox_and_uart_no_timer`,
   `verilog_roundRobin_B_gets_equally_far_and_learns_only_the_mailbox_and_uart`):** under the exact
   hypotheses of `verilog_roundRobin_B_learns_only_the_mailbox_no_timer` (resp.
   `verilog_roundRobin_B_gets_equally_far_and_learns_only_the_mailbox`), both `VRRDomViewEq .B` and
   exact equality of the Verilog `"uart_valid"`/`"uart_byte"` trace `vSent` hold at `(t1 (s1 N),
   t2 (s2 N))`.
3. **Domain A Secrecy on Parsed `Core64Clint.verilog`
   (`verilog_roundRobin_A_learns_nothing_uart_records_no_timer`,
   `verilog_roundRobin_A_learns_nothing_uart_if_B_no_verify_no_timer`):** unconditionally preserves
   the Domain-A `.ipc` projection of `vSent`, and separately preserves the full raw `vSent` trace
   under the explicit `VDomBNoVerifyBefore` hypothesis on both runs.
4. **Leak 1 directly on Parsed `Core64Clint.verilog` (`verilog_roundRobin_B_leaks_secret_to_uart`,
   `verilog_roundRobin_A_learns_nothing_no_timer_uart_false`):** for ANY initial GPRs `r0, r0'`,
   reset inputs `e_rst1, e_rst2`, and external interrupt port streams `portExt1, portExt2`,
   constructs two well-typed `VRRRomLoaded` pre-reset Verilog states differing ONLY in one DRAM byte
   (`0x80005000`: `some 0x00` vs `some 0x01`) such that after a real `A → B → A` switch,
   `VRRDomViewEq .A` is bit-for-bit identical while `vSent` differs (`some []` vs `some "REJ_"`),
   directly refuting adding raw `vSent` equality to `verilog_roundRobin_A_learns_nothing_no_timer`.
5. **Leak 2 directly on Parsed `Core64Clint.verilog` (`verilog_roundRobin_A_leaks_secret_to_uart_at_halt`):**
   for ANY initial GPRs `r0, r0'`, reset inputs `e_rst1, e_rst2`, and external interrupt port
   streams `portExt1, portExt2`, constructs two well-typed `VRRRomLoaded` pre-reset Verilog states
   differing ONLY in one DRAM byte (`0x80003000`: `some 0x00` vs `some 0x01`) whose IPC mailbox in
   `bank0..bank7` remains `(some 0, some SENTINEL_TAG)` at every post-boot boundary forever, both
   entering Domain B with `vSent = some []`, and both halting by `kH1, kH2 ≤ 50000`, yet for EVERY
   cycle `d ≥ t1 kH1` (resp. `d ≥ t2 kH2`), `runVModule` stays halted with `vSent = some "OK\n"` vs
   `vSent = some []`.

What this does not say:
* **Verilog semantics & committed `.v` files:** every theorem governs the Lean-emitted string
  `Core64Clint.verilog` under our own 2-state Lean IEEE 1364-2005 subset (`PhysProofSoC.Verilog`:
  definite initial bitvectors, unsigned RHS evaluation, separate single reset step `resetVModule`,
  `rst = false` during `runVModule`, permissive parser); byte-for-byte equality with
  `silicon/rtl/pp_rv64im_clint_core.v` and Verilator/Icarus/Yosys/physical silicon behavior are
  external.
* **Timing side channels, fixed public MAC keys, and TLB:** comparisons are at carried-out
  instruction boundaries (or post-halt cycles), not cycle-level UART arrival timing; `STAGE3_WC_K1`
  and `STAGE3_WC_K2` are fixed public ROM constants; `Core64Clint.verilog` is TLB-free; Domain B's
  positive theorem assumes mailbox agreement at `0..N` and applies only while Domain B is running.
-/

namespace PhysProofSystem.VerilogRoundRobinUart

open PhysProofISA.Rv64 hiding run
open PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq PhysProofISA.Stage3Clint
open PhysProofOS.Stage3Sv39Ipc PhysProofOS.RoundRobin PhysProofOS.RoundRobinUart
open PhysProofOS.PreemptStrict (inMailbox SENTINEL_TAG textIpc textMac textRej textOk)
open PhysProofOS.Isolation (Dom)
open PhysProofSoC.Hdl
open PhysProofSoC.Verilog
open PhysProofSoC.VerilogPrinterSound
open PhysProofSoC.Core64 (R M ramByte)
open PhysProofSoC.Core64Clint (RC coreClint base drive)
open PhysProofSoC.Core64PrinterSound (clintInputEnv latchedExt core64Clint_namesWf core64Clint_verilog_parse)
open PhysProofSystem.CorePreemptIsolation (initMem initRegs ClintSchedule schedSamples clint_halted_stays CoreClintRunning)
open PhysProofSystem.CoreRoundRobinIsolation (RRResetCleanCore CoreRRDomViewEq rrResetCleanCore_exists coreClintRunning_rr_iff)
open PhysProofSystem.CoreRoundRobinNoTimer (CoreExec CoreInstructions coreInstructions_iff)
open PhysProofSystem.CoreRoundRobinUart
open PhysProofSystem.VerilogBridge
open PhysProofSystem.VerilogRoundRobinNoTimer

private theorem dram_of_bounds_vu {a : BitVec 64} (h1 : 0x80000000 ≤ a.toNat) (h2 : a.toNat < 0x80010000) :
    inDram a = true := by
  rw [show inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) from rfl]
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
  omega

private theorem dram_of_domOwn_vu {d : Dom} {a : BitVec 64} (h : d.own a = true) : inDram a = true := by
  unfold Dom.own at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · cases d
    · simp only [Dom.code, inDomACode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds_vu (by omega) (by omega)
    · simp only [Dom.code, inDomBCode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds_vu (by omega) (by omega)
  · cases d
    · simp only [Dom.data, inDomAData, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds_vu (by omega) (by omega)
    · simp only [Dom.data, inDomBData, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds_vu (by omega) (by omega)

private theorem readU32_ram_congr_vu {m1 m2 : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : ∀ j, j < 4 → m1 (a + BitVec.ofNat 64 j) = m2 (a + BitVec.ofNat 64 j)) :
    readU32 m1 a = readU32 m2 a := by
  have h0 := h 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU32; rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem readU64_ram_eq_vu {s : State RC M} {m : ClintState} (h : PhysProofSoC.Core64Clint.SyncClint s m)
    {a : BitVec 64} (h1 : 0x80000000 ≤ a.toNat) (h2 : a.toNat + 8 ≤ 0x80010000) :
    readU64 (ramByte (base s)) a = readU64 m.irq.base.mem a := by
  have hb : ∀ j, j < 8 → inDram (a + BitVec.ofNat 64 j) = true := fun j hj =>
    dram_of_bounds_vu (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
                      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have h0 := h.irq.core.rel.ram a (by have := hb 0 (by decide); rwa [BitVec.add_zero] at this)
  unfold readU64
  rw [h0, h.irq.core.rel.ram _ (hb 1 (by decide)), h.irq.core.rel.ram _ (hb 2 (by decide)),
      h.irq.core.rel.ram _ (hb 3 (by decide)), h.irq.core.rel.ram _ (hb 4 (by decide)),
      h.irq.core.rel.ram _ (hb 5 (by decide)), h.irq.core.rel.ram _ (hb 6 (by decide)),
      h.irq.core.rel.ram _ (hb 7 (by decide))]

private theorem ov_eq_of_bg_eq_vu (a b : List (BitVec 32)) {bg1 bg2 : BitVec 64 → BitVec 8} {x : BitVec 64}
    (h : bg1 x = bg2 x) : rrOverlayPrograms a b bg1 x = rrOverlayPrograms a b bg2 x := by
  unfold rrOverlayPrograms
  cases loadWordListByte MROM_BASE bootStage3RoundRobinRom x with
  | some _ => rfl
  | none =>
    cases loadWordListByte DOMA_CODE_BASE a x with
    | some _ => rfl
    | none =>
      cases loadWordListByte DOMB_CODE_BASE b x with
      | some _ => rfl
      | none => exact h

private theorem ov_keep_data_vu (a b : List (BitVec 32)) (hLenA : a.length ≤ 1024) (hLenB : b.length ≤ 1024)
    (bg : BitVec 64 → BitVec 8) {x : BitVec 64} (hx : x = 0x80003000#64 ∨ x = 0x80005000#64) :
    rrOverlayPrograms a b bg x = bg x := by
  have h1 : loadWordListByte MROM_BASE bootStage3RoundRobinRom x = none := by rcases hx with rfl | rfl <;> decide +kernel
  have hNone : ∀ (base : BitVec 64) (ws : List (BitVec 32)),
      (x.toNat < base.toNat ∨ base.toNat + 4 * ws.length ≤ x.toNat) → loadWordListByte base ws x = none := by
    intro base ws hOut; unfold loadWordListByte; split
    · rfl
    · next hNotLt =>
      have hGe : base.toNat ≤ x.toNat := by
        have : ¬ x.toNat < base.toNat := fun h => hNotLt (BitVec.lt_def.mpr h)
        omega
      have hSub : (x - base).toNat = x.toNat - base.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr hGe)
      dsimp only; rw [hSub, List.getElem?_eq_none (by omega)]
  have h2 : loadWordListByte DOMA_CODE_BASE a x = none := hNone DOMA_CODE_BASE a (by
    rcases hx with rfl | rfl <;> (unfold DOMA_CODE_BASE; simp only [BitVec.toNat_ofNat]; omega))
  have h3 : loadWordListByte DOMB_CODE_BASE b x = none := hNone DOMB_CODE_BASE b (by
    rcases hx with rfl | rfl <;> (unfold DOMB_CODE_BASE; simp only [BitVec.toNat_ofNat]; omega))
  unfold rrOverlayPrograms; rw [h1, h2, h3]

private theorem vState_mems_ramByte_vu {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names s vst) (a : BitVec 64) :
    vst.mems (vRamBank a) (vRamRow a) = some ⟨8, ramByte (base s) a⟩ := by
  have h := hm.1.2 (.bank (a.extractLsb' 0 3).toFin) (a.extractLsb' 3 13)
  have hBank : PhysProofSoC.Core64Clint.names.mem (.bank (a.extractLsb' 0 3).toFin) = vRamBank a := by
    simp [PhysProofSoC.Core64Clint.names, PhysProofSoC.Core64.names, PhysProofSoC.Core64.bankName, vRamBank]
  rw [hBank] at h; exact h

private theorem ramByte_eq_of_vMems_eq_vu {s1 s2 : State RC M} {vst1 vst2 : VState}
    (hm1 : StateMatchesClean PhysProofSoC.Core64Clint.names s1 vst1)
    (hm2 : StateMatchesClean PhysProofSoC.Core64Clint.names s2 vst2) {a : BitVec 64}
    (heq : vst1.mems (vRamBank a) (vRamRow a) = vst2.mems (vRamBank a) (vRamRow a)) :
    ramByte (base s1) a = ramByte (base s2) a := by
  rw [vState_mems_ramByte_vu hm1 a, vState_mems_ramByte_vu hm2 a] at heq
  simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at heq
  exact heq

private theorem vrrResetCleanCore_of_vStateWf_vu
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0 : VState} (hwf : VStateWf vm vst0) (hrom : VRRRomLoaded vst0) :
    RRResetCleanCore (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0)) := by
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  have hst0 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf)
  refine ⟨fun _ => rfl, fun i hi => ?_⟩
  have h1 := vReadU32?_eq_of_matches_clint hst0 (rrPcOf i)
  have h2 := hrom i hi; rw [h1] at h2; exact Option.some.inj h2

private theorem vClintRunning_iff_core_vu {d : Dom} {e : BitVec 1} {s : State RC M} {vst : VState}
    (hm : StateMatchesClean PhysProofSoC.Core64Clint.names (drive e s) vst) :
    VClintRunning d vst ↔ CoreClintRunning d s := by
  have hPriv : vst.regs "priv" = some ⟨2, (base s).reg .priv⟩ := hm.1.1 (.irq (.core .priv))
  have hSatp : vst.regs "satp" = some ⟨64, (base s).reg (.csr .satp)⟩ := hm.1.1 (.irq (.core (.csr .satp)))
  unfold VClintRunning CoreClintRunning; rw [hPriv, hSatp]
  constructor
  · rintro ⟨h1, h2⟩; simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h1 h2; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1], by rw [h2]⟩

private theorem vExec_iff_coreExec_vu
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
    have hvEq : vst_k' = vst_k := Option.some.inj (hvrun'.symm.trans hvrun); subst hvEq
    rw [hCmp] at hCmp'; simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hCmp'
    exact ⟨(vClintRunning_iff_core_vu hmatch_k).mp hRun', by rw [hCmp']; exact hUlt⟩
  · rintro ⟨hRun', hUlt⟩
    exact ⟨vst_k, _, hvrun, (vClintRunning_iff_core_vu hmatch_k).mpr hRun', hCmp, hUlt⟩

private theorem vInstructions_iff_coreInstructions_vu
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0 vst_rst : VState} {e_rst : BitVec 1} {portExt : Nat → BitVec 1} {t : Nat → Nat}
    (hwf : VStateWf vm vst0)
    (hrst : resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst)
    (d : Dom) (s : Nat → Nat) (N : Nat) :
    VInstructions d vm vst_rst portExt t s N ↔
    CoreInstructions d (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))
      (latchedExt portExt) t s N := by
  have iff_k := fun k => vExec_iff_coreExec_vu (portExt := portExt) (t := t) hparse hwf hrst d k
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

private theorem vRRDomViewEq_of_core_vu {d : Dom} {e1 e2 : BitVec 1} {s1 s2 : State RC M}
    {vst1 vst2 : VState}
    (hm1 : StateMatchesClean PhysProofSoC.Core64Clint.names (drive e1 s1) vst1)
    (hm2 : StateMatchesClean PhysProofSoC.Core64Clint.names (drive e2 s2) vst2)
    (e : CoreRRDomViewEq d s1 s2) :
    VRRDomViewEq d vst1 vst2 where
  run1 := (vClintRunning_iff_core_vu hm1).mpr e.run1
  run2 := (vClintRunning_iff_core_vu hm2).mpr e.run2
  pc := ⟨(base s1).reg .pc, hm1.1.1 (.irq (.core .pc)), by rw [e.pc]; exact hm2.1.1 (.irq (.core .pc))⟩
  regs r hr := ⟨(base s1).mem .regs r, hm1.1.2 .regs r, by rw [e.regs r hr]; exact hm2.1.2 .regs r⟩
  mscratch := ⟨(base s1).reg (.csr .mscratch), hm1.1.1 (.irq (.core (.csr .mscratch))),
    by rw [e.mscratch]; exact hm2.1.1 (.irq (.core (.csr .mscratch)))⟩
  own a ha := ⟨ramByte (base s1) a, vState_mems_ramByte_vu hm1 a,
    by rw [e.own a ha]; exact vState_mems_ramByte_vu hm2 a⟩
  mb a ha := ⟨ramByte (base s1) a, vState_mems_ramByte_vu hm1 a,
    by rw [e.mb a ha]; exact vState_mems_ramByte_vu hm2 a⟩

private theorem vInstructions_take_vu {d vm vst_rst portExt t s N M}
    (h : VInstructions d vm vst_rst portExt t s N) (hM : M ≤ N) :
    VInstructions d vm vst_rst portExt t s M where
  first := h.first
  next i hi := h.next i (Nat.lt_of_lt_of_le hi hM)

private theorem vInstructions_strictMono_vu {d vm vst_rst portExt t s N}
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

private theorem vInstructions_unique_vu {d vm vst_rst portExt t s1 s2 N}
    (h1 : VInstructions d vm vst_rst portExt t s1 N)
    (h2 : VInstructions d vm vst_rst portExt t s2 N) :
    ∀ i, i ≤ N → s1 i = s2 i := by
  intro i; induction i with
  | zero =>
    intro _
    have hle1 : s1 0 ≤ s2 0 := Nat.le_of_not_lt fun hlt => h1.first.2 (s2 0) hlt h2.first.1
    have hle2 : s2 0 ≤ s1 0 := Nat.le_of_not_lt fun hlt => h2.first.2 (s1 0) hlt h1.first.1
    omega
  | succ i ih =>
    intro hi
    have heq := ih (by omega)
    have n1 := h1.next i hi; have n2 := h2.next i hi; rw [← heq] at n2
    have hle1 : s1 (i + 1) ≤ s2 (i + 1) :=
      Nat.le_of_not_lt fun hlt => n1.2.2 (s2 (i + 1)) n2.1 hlt n2.2.1
    have hle2 : s2 (i + 1) ≤ s1 (i + 1) :=
      Nat.le_of_not_lt fun hlt => n2.2.2 (s1 (i + 1)) n1.1 hlt n1.2.1
    omega

private theorem vInstructions_le_self_vu {d vm vst_rst portExt t s N}
    (h : VInstructions d vm vst_rst portExt t s N) :
    ∀ i, i ≤ N → i ≤ s i := by
  intro i; induction i with
  | zero => intro _; exact Nat.zero_le _
  | succ i ih => intro hi; have h1 := ih (by omega); have h2 := (h.next i hi).1; omega

/-! ### 1. Pure-Verilog Quiet-Verify Predicate & Universal UART Attribution -/

/-- Domain B never traps into `SYS_IPC_VERIFY_MAC` (`a7 = 4`) on parsed `Core64Clint.verilog` at
    any instruction boundary `k < bound`. -/
def VDomBNoVerifyBefore (vm : VModule) (vst_rst : VState) (portExt : Nat → BitVec 1)
    (t : Nat → Nat) (bound : Nat) : Prop :=
  ∀ k, k < bound → ∀ vst_k vst_k1,
    runVModule vm (t k) (fun c => clintInputEnv (portExt c)) vst_rst = some vst_k →
    runVModule vm (t (k + 1)) (fun c => clintInputEnv (portExt c)) vst_rst = some vst_k1 →
    VClintRunning .B vst_k →
    vst_k1.regs "priv" = some ⟨2, PRIV_M⟩ →
    vst_k1.regs "mcause" = some ⟨64, CAUSE_ECALL_U⟩ →
    vst_k1.mems "regs" 17 ≠ some ⟨64, SYS_IPC_VERIFY_MAC⟩

private theorem vDomBNoVerifyBefore_iff_core
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0 vst_rst : VState} {e_rst : BitVec 1} {portExt : Nat → BitVec 1} {t : Nat → Nat}
    (hwf : VStateWf vm vst0)
    (hrst : resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst)
    (bound : Nat) :
    VDomBNoVerifyBefore vm vst_rst portExt t bound ↔
    CoreDomBNoVerifyBefore (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))
      (latchedExt portExt) t bound := by
  obtain ⟨vst_rst', hrst', _, _, hRun⟩ := core64Clint_verilog_reset_run_sent hparse hwf e_rst portExt
  have hEqRst : vst_rst' = vst_rst := Option.some.inj (hrst'.symm.trans hrst)
  subst hEqRst
  unfold VDomBNoVerifyBefore CoreDomBNoVerifyBefore
  constructor
  · intro h k hk hB hM hEc hEqA7
    obtain ⟨vst_k, hv_k, _, hm_k, _⟩ := hRun (t k)
    obtain ⟨vst_k1, hv_k1, _, hm_k1, _⟩ := hRun (t (k + 1))
    have hPriv1 : vst_k1.regs "priv" = some ⟨2, PRIV_M⟩ := by
      have h1 : vst_k1.regs "priv" = some ⟨2, (base _).reg .priv⟩ := hm_k1.1.1 (.irq (.core .priv))
      rw [h1, hM]
    have hMc1 : vst_k1.regs "mcause" = some ⟨64, CAUSE_ECALL_U⟩ := by
      have h1 : vst_k1.regs "mcause" = some ⟨64, (base _).reg (.csr .mcause)⟩ := hm_k1.1.1 (.irq (.core (.csr .mcause)))
      rw [h1, hEc]
    have hA7_1 : vst_k1.mems "regs" 17 = some ⟨64, SYS_IPC_VERIFY_MAC⟩ := by
      have h1 : vst_k1.mems "regs" 17 = some ⟨64, (base _).mem .regs 17#5⟩ := hm_k1.1.2 .regs 17#5
      rw [h1, hEqA7]
    exact h k hk vst_k vst_k1 hv_k hv_k1 ((vClintRunning_iff_core_vu hm_k).mpr hB) hPriv1 hMc1 hA7_1
  · intro h k hk vst_k vst_k1 hv_k hv_k1 hB hM hEc hA7
    obtain ⟨vst_k', hv_k', _, hm_k, _⟩ := hRun (t k)
    obtain ⟨vst_k1', hv_k1', _, hm_k1, _⟩ := hRun (t (k + 1))
    have hek : vst_k' = vst_k := Option.some.inj (hv_k'.symm.trans hv_k); subst hek
    have hek1 : vst_k1' = vst_k1 := Option.some.inj (hv_k1'.symm.trans hv_k1); subst hek1
    have hPriv1 : (base (PhysProofSoC.Core64Clint.run (t (k + 1)) (latchedExt portExt)
        (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0)))).reg .priv = PRIV_M := by
      have h1 : vst_k1'.regs "priv" = some ⟨2, (base _).reg .priv⟩ := hm_k1.1.1 (.irq (.core .priv))
      rw [h1] at hM; simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hM; exact hM
    have hMc1 : (base (PhysProofSoC.Core64Clint.run (t (k + 1)) (latchedExt portExt)
        (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0)))).reg (.csr .mcause) = CAUSE_ECALL_U := by
      have h1 : vst_k1'.regs "mcause" = some ⟨64, (base _).reg (.csr .mcause)⟩ := hm_k1.1.1 (.irq (.core (.csr .mcause)))
      rw [h1] at hEc; simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hEc; exact hEc
    have hA7_1 : (base (PhysProofSoC.Core64Clint.run (t (k + 1)) (latchedExt portExt)
        (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0)))).mem .regs 17#5 = SYS_IPC_VERIFY_MAC := by
      have h1 : vst_k1'.mems "regs" 17 = some ⟨64, (base _).mem .regs 17#5⟩ := hm_k1.1.2 .regs 17#5
      rw [h1] at hA7; simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hA7; exact hA7
    exact h k hk ((vClintRunning_iff_core_vu hm_k).mp hB) hPriv1 hMc1 hA7_1

/-- **Universal pre-halt UART record attribution on parsed `Core64Clint.verilog`
    (`verilog_roundRobin_uart_records_at_user`).** -/
theorem verilog_roundRobin_uart_records_at_user
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    {vst0 vst_rst vst_k : VState} {e_rst : BitVec 1}
    (hwf : VStateWf vm vst0) (hrom : VRRRomLoaded vst0)
    (hrst : resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst)
    {portExt : Nat → BitVec 1} {t : Nat → Nat}
    (hB : VBoundarySchedule vm vst_rst portExt t)
    (k : Nat) (d : Dom)
    (hvrun : runVModule vm (t k) (fun c => clintInputEnv (portExt c)) vst_rst = some vst_k)
    (hRun : VClintRunning d vst_k) :
    ∃ rs : List RRUartRecord,
      vSent vm (t k) (fun c => clintInputEnv (portExt c)) vst_rst = some (encodeUartRecords rs) ∧
      rs.filter (· == .ipc) =
        (if vReadU64? vst_k STAGE3_IPC_TAG_ADDR = some SENTINEL_TAG then [] else [.ipc]) ∧
      (VDomBNoVerifyBefore vm vst_rst portExt t k → rs.filter (· != .ipc) = []) := by
  have hC := vrrResetCleanCore_of_vStateWf_vu hparse hwf hrom
  have S := core64Clint_verilog_boundarySchedule_clintSchedule hparse hwf hrst hB
  obtain ⟨vst_rst', hrst', _, _, hRunV⟩ := core64Clint_verilog_reset_run_sent hparse hwf e_rst portExt
  have hEqRst : vst_rst' = vst_rst := Option.some.inj (hrst'.symm.trans hrst); subst hEqRst
  obtain ⟨vst_k', hvrun', _, hmatch_k, hsent_k⟩ := hRunV (t k)
  have hvEq : vst_k' = vst_k := Option.some.inj (hvrun'.symm.trans hvrun); subst hvEq
  obtain ⟨rs, hEnc, hIpc, hQuiet⟩ :=
    core_roundRobin_uart_records_at_user hC S k d ((vClintRunning_iff_core_vu hmatch_k).mp hRun)
  have hBaseDrive : ∀ (e : BitVec 1) (s : State RC M), base (drive e s) = base s := fun _ _ => rfl
  have hTagEq : vReadU64? vst_k' STAGE3_IPC_TAG_ADDR =
      some (readU64 (ramByte (base (PhysProofSoC.Core64Clint.run (t k) (latchedExt portExt)
        (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))))) STAGE3_IPC_TAG_ADDR) := by
    rw [vReadU64?_eq_of_matches_clint hmatch_k, hBaseDrive]
  exact ⟨rs, hsent_k.trans (congrArg some hEnc),
    by rw [hTagEq]; simp only [Option.some.injEq]; exact hIpc,
    fun hQ => hQuiet ((vDomBNoVerifyBefore_iff_core hparse hwf hrst k).mp hQ)⟩

/-! ### 2. Positive Parsed-Verilog UART Secrecy Theorems -/

/-- **Unconditional Domain-A-attributed UART secrecy on parsed `Core64Clint.verilog`
    (`verilog_roundRobin_A_learns_nothing_uart_records_no_timer`):**
    exact hypotheses of `verilog_roundRobin_A_learns_nothing_no_timer` (ZERO extra hypothesis on B). -/
theorem verilog_roundRobin_A_learns_nothing_uart_records_no_timer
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
    ∃ vst1 vst2 rs1 rs2,
      runVModule vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1 ∧
      runVModule vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2 ∧
      VRRDomViewEq .A vst1 vst2 ∧
      vSent vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some (encodeUartRecords rs1) ∧
      vSent vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some (encodeUartRecords rs2) ∧
      rs1.filter (· == .ipc) = rs2.filter (· == .ipc) := by
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  have hst0_1 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf1)
  have hst0_2 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf2)
  have hC1 := vrrResetCleanCore_of_vStateWf_vu hparse hwf1 hrom1
  have hC2 := vrrResetCleanCore_of_vStateWf_vu hparse hwf2 hrom2
  have hACore : ∀ a, Dom.A.own a = true →
      ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_1))) a =
      ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_2))) a :=
    fun a ha => ramByte_eq_of_vMems_eq_vu hst0_1 hst0_2 (hA a ha)
  have S1 := core64Clint_verilog_boundarySchedule_clintSchedule hparse hwf1 hrst1 hB1
  have S2 := core64Clint_verilog_boundarySchedule_clintSchedule hparse hwf2 hrst2 hB2
  obtain ⟨hCore, rs1, rs2, hE1, hE2, hF⟩ :=
    core_roundRobin_A_learns_nothing_uart_records_no_timer hC1 hC2 hACore S1 S2 s1 s2 N
      ((vInstructions_iff_coreInstructions_vu hparse hwf1 hrst1 .A s1 N).mp hSeq1)
      ((vInstructions_iff_coreInstructions_vu hparse hwf2 hrst2 .A s2 N).mp hSeq2)
  obtain ⟨vst_rst1', hrst1', _, _, hRun1⟩ := core64Clint_verilog_reset_run_sent hparse hwf1 e_rst1 portExt1
  obtain ⟨vst_rst2', hrst2', _, _, hRun2⟩ := core64Clint_verilog_reset_run_sent hparse hwf2 e_rst2 portExt2
  have hEq1 : vst_rst1' = vst_rst1 := Option.some.inj (hrst1'.symm.trans hrst1)
  have hEq2 : vst_rst2' = vst_rst2 := Option.some.inj (hrst2'.symm.trans hrst2)
  subst hEq1 hEq2
  obtain ⟨vst1, hvrun1, _, hmatch1, hsent1⟩ := hRun1 (t1 (s1 N))
  obtain ⟨vst2, hvrun2, _, hmatch2, hsent2⟩ := hRun2 (t2 (s2 N))
  exact ⟨vst1, vst2, rs1, rs2, hvrun1, hvrun2, vRRDomViewEq_of_core_vu hmatch1 hmatch2 hCore,
    hsent1.trans (congrArg some hE1), hsent2.trans (congrArg some hE2), hF⟩

/-- **Conditional raw `vSent` secrecy for Domain A on parsed `Core64Clint.verilog` when Domain B
    does not invoke `SYS_IPC_VERIFY_MAC` (`verilog_roundRobin_A_learns_nothing_uart_if_B_no_verify_no_timer`).** -/
theorem verilog_roundRobin_A_learns_nothing_uart_if_B_no_verify_no_timer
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
    (hSeq2 : VInstructions .A vm vst_rst2 portExt2 t2 s2 N)
    (hQ1 : VDomBNoVerifyBefore vm vst_rst1 portExt1 t1 (s1 N))
    (hQ2 : VDomBNoVerifyBefore vm vst_rst2 portExt2 t2 (s2 N)) :
    ∃ vst1 vst2 bs,
      runVModule vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1 ∧
      runVModule vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2 ∧
      VRRDomViewEq .A vst1 vst2 ∧
      vSent vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some bs ∧
      vSent vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some bs := by
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  have hst0_1 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf1)
  have hst0_2 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf2)
  have hC1 := vrrResetCleanCore_of_vStateWf_vu hparse hwf1 hrom1
  have hC2 := vrrResetCleanCore_of_vStateWf_vu hparse hwf2 hrom2
  have hACore : ∀ a, Dom.A.own a = true →
      ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_1))) a =
      ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_2))) a :=
    fun a ha => ramByte_eq_of_vMems_eq_vu hst0_1 hst0_2 (hA a ha)
  have S1 := core64Clint_verilog_boundarySchedule_clintSchedule hparse hwf1 hrst1 hB1
  have S2 := core64Clint_verilog_boundarySchedule_clintSchedule hparse hwf2 hrst2 hB2
  obtain ⟨hCore, hU⟩ :=
    core_roundRobin_A_learns_nothing_uart_if_B_no_verify_no_timer hC1 hC2 hACore S1 S2 s1 s2 N
      ((vInstructions_iff_coreInstructions_vu hparse hwf1 hrst1 .A s1 N).mp hSeq1)
      ((vInstructions_iff_coreInstructions_vu hparse hwf2 hrst2 .A s2 N).mp hSeq2)
      ((vDomBNoVerifyBefore_iff_core hparse hwf1 hrst1 (s1 N)).mp hQ1)
      ((vDomBNoVerifyBefore_iff_core hparse hwf2 hrst2 (s2 N)).mp hQ2)
  obtain ⟨vst_rst1', hrst1', _, _, hRun1⟩ := core64Clint_verilog_reset_run_sent hparse hwf1 e_rst1 portExt1
  obtain ⟨vst_rst2', hrst2', _, _, hRun2⟩ := core64Clint_verilog_reset_run_sent hparse hwf2 e_rst2 portExt2
  have hEq1 : vst_rst1' = vst_rst1 := Option.some.inj (hrst1'.symm.trans hrst1)
  have hEq2 : vst_rst2' = vst_rst2 := Option.some.inj (hrst2'.symm.trans hrst2)
  subst hEq1 hEq2
  obtain ⟨vst1, hvrun1, _, hmatch1, hsent1⟩ := hRun1 (t1 (s1 N))
  obtain ⟨vst2, hvrun2, _, hmatch2, hsent2⟩ := hRun2 (t2 (s2 N))
  exact ⟨vst1, vst2, _, hvrun1, hvrun2, vRRDomViewEq_of_core_vu hmatch1 hmatch2 hCore,
    hsent1, hsent2.trans (congrArg some hU.symm)⟩

/-- **Domain B confidentiality on parsed `Core64Clint.verilog` INCLUDING the entire raw `vSent`
    output trace, with zero extra hypotheses (`verilog_roundRobin_B_learns_only_the_mailbox_and_uart_no_timer`).** -/
theorem verilog_roundRobin_B_learns_only_the_mailbox_and_uart_no_timer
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
    ∃ vst1 vst2 bs,
      runVModule vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1 ∧
      runVModule vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2 ∧
      VRRDomViewEq .B vst1 vst2 ∧
      vSent vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some bs ∧
      vSent vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some bs := by
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  have hst0_1 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf1)
  have hst0_2 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf2)
  have hC1 := vrrResetCleanCore_of_vStateWf_vu hparse hwf1 hrom1
  have hC2 := vrrResetCleanCore_of_vStateWf_vu hparse hwf2 hrom2
  have hBCore : ∀ a, Dom.B.own a = true →
      ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_1))) a =
      ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0_2))) a :=
    fun a ha => ramByte_eq_of_vMems_eq_vu hst0_1 hst0_2 (hB a ha)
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
    exact ramByte_eq_of_vMems_eq_vu hmatch1_i hmatch2_i (hMb i hi vst1_i vst2_i hvrun1_i hvrun2_i a ha)
  obtain ⟨hCore, hU⟩ :=
    core_roundRobin_B_learns_only_the_mailbox_and_uart_no_timer hC1 hC2 hBCore S1 S2 s1 s2 N
      ((vInstructions_iff_coreInstructions_vu hparse hwf1 hrst1 .B s1 N).mp hSeq1)
      ((vInstructions_iff_coreInstructions_vu hparse hwf2 hrst2 .B s2 N).mp hSeq2) hMbCore
  obtain ⟨vst1, hvrun1, _, hmatch1, hsent1⟩ := hRun1 (t1 (s1 N))
  obtain ⟨vst2, hvrun2, _, hmatch2, hsent2⟩ := hRun2 (t2 (s2 N))
  exact ⟨vst1, vst2, _, hvrun1, hvrun2, vRRDomViewEq_of_core_vu hmatch1 hmatch2 hCore,
    hsent1, hsent2.trans (congrArg some hU.symm)⟩

/-- **Combined equal-progress + confidentiality + raw `vSent` equality for Domain B on parsed
    `Core64Clint.verilog` (`verilog_roundRobin_B_gets_equally_far_and_learns_only_the_mailbox_and_uart`).** -/
theorem verilog_roundRobin_B_gets_equally_far_and_learns_only_the_mailbox_and_uart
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
    ∃ s2 vst1 vst2 bs,
      VInstructions .B vm vst_rst2 portExt2 t2 s2 N ∧
      s2 N ≤ 17964 + 8723 * N ∧
      runVModule vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1 ∧
      runVModule vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2 ∧
      VRRDomViewEq .B vst1 vst2 ∧
      vSent vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some bs ∧
      vSent vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some bs := by
  obtain ⟨s2, hSeq2, hLe⟩ :=
    verilog_roundRobin_B_gets_equally_far hparse hwf1 hwf2 hrom1 hrom2 hB hrst1 hrst2 hB1 hB2 s1 N hSeq1 hBound
      (fun i s2' hi => hMb i s2' (Nat.le_of_lt hi))
  obtain ⟨vst1, vst2, bs, hv1, hv2, hView, hs1, hs2⟩ :=
    verilog_roundRobin_B_learns_only_the_mailbox_and_uart_no_timer hparse hwf1 hwf2 hrom1 hrom2 hB hrst1 hrst2 hB1 hB2 s1 s2 N hSeq1 hSeq2
      (fun i hi => hMb i s2 hi (vInstructions_take_vu hSeq2 hi))
  exact ⟨s2, vst1, vst2, bs, hSeq2, hLe, hv1, hv2, hView, hs1, hs2⟩

private theorem verilog_msgA_jalB_single
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    (bg : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64) (e_rst : BitVec 1)
    (portExt : Nat → BitVec 1) :
    ∃ (vst0 vst_rst : VState) (t : Nat → Nat) (NA : Nat) (sA : Nat → Nat) (jB1 : Nat),
      VStateWf vm vst0 ∧ VRRRomLoaded vst0 ∧
      (∀ r : BitVec 5, vGpr? vst0 r = some (r0 r)) ∧
      (∀ a, inDram a = true → vRamByte? vst0 a = some (rrOverlayPrograms rrMsgDomA [RR_JAL0_WORD] bg a)) ∧
      (∀ a, inDram a = true → vst0.mems (vRamBank a) (vRamRow a) = some ⟨8, rrOverlayPrograms rrMsgDomA [RR_JAL0_WORD] bg a⟩) ∧
      resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst ∧
      VBoundarySchedule vm vst_rst portExt t ∧
      1 ≤ NA ∧ VInstructions .A vm vst_rst portExt t sA NA ∧
      sA 0 = RR_BOOT_STEPS ∧ sA 0 < jB1 ∧ jB1 < sA NA ∧ sA NA ≤ 27000 ∧
      (∃ vstB, runVModule vm (t jB1) (fun c => clintInputEnv (portExt c)) vst_rst = some vstB ∧
        VClintRunning .B vstB) ∧
      (∀ bound, VDomBNoVerifyBefore vm vst_rst portExt t bound) ∧
      (∀ k d, sA NA ≤ k → ∀ vst_k,
        runVModule vm (t k) (fun c => clintInputEnv (portExt c)) vst_rst = some vst_k →
        VClintRunning d vst_k →
        vSent vm (t k) (fun c => clintInputEnv (portExt c)) vst_rst = some textIpc) := by
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  let mem := rrOverlayPrograms rrMsgDomA [RR_JAL0_WORD] bg
  have hRom : RRRomLoaded mem := rrOverlayPrograms_romLoaded rrMsgDomA [RR_JAL0_WORD] bg
  obtain ⟨c, hClean, hRam, hRegs⟩ := rrResetCleanCore_exists mem hRom r0
  let vst0 := stateToVState PhysProofSoC.Core64Clint.names c
  have hm0 : StateMatchesClean PhysProofSoC.Core64Clint.names c vst0 :=
    stateToVState_matchesClean core64Clint_namesWf c
  have hwf0 : VStateWf vm vst0 := by rw [hvm]; exact vStateWf_of_stateMatchesClean hm0
  have hVrom0 : VRRRomLoaded vst0 := fun i hi => by
    rw [vReadU32?_eq_of_matches_clint hm0 (rrPcOf i), hClean.rom i hi]
  have hst0 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf0)
  have hRamEq : ∀ a, ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))) a =
      ramByte (base c) a := fun a => ramByte_eq_of_vMems_eq_vu hst0 hm0 rfl
  obtain ⟨vst_rst, hrst, _, _, hRun⟩ := core64Clint_verilog_reset_run_sent hparse hwf0 e_rst portExt
  obtain ⟨t, hB, _, S⟩ := core64Clint_verilog_boundarySchedule_exists hparse hwf0 hrst portExt
  have hClean' := vrrResetCleanCore_of_vStateWf_vu hparse hwf0 hVrom0
  have hRdA : ∀ i (hi : i < 4), readU32 (initMem (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0)))
      (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrMsgDomA[i] := by
    intro i hi
    have h1 := rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := [RR_JAL0_WORD]) (bg := bg) (i := i)
      hi (by decide)
    refine (readU32_ram_congr_vu fun j hj => (hRamEq _).trans (hRam _ (dram_of_bounds_vu
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))).trans h1
  have hRdB0 : readU32 (initMem (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0)))
      (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 0)) = RR_JAL0_WORD := by
    have h1 := rrOverlayPrograms_domB_word (a := rrMsgDomA) (b := [RR_JAL0_WORD]) (bg := bg) (i := 0)
      (by decide) (by decide) (by decide)
    refine (readU32_ram_congr_vu fun j hj => (hRamEq _).trans (hRam _ (dram_of_bounds_vu
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))).trans h1
  obtain ⟨NA, sA, jB1, hNA, hIA, hsA0, hLt1, hLt2, hLe, hRunB1, hQAll, hPost⟩ :=
    rr_msgA_jalB_trace hClean'.rom
      (hRdA 0 (by decide)) (hRdA 1 (by decide)) (hRdA 2 (by decide)) (hRdA 3 (by decide))
      hRdB0 (initRegs _) S.valid
  have hIAV := (vInstructions_iff_coreInstructions_vu hparse hwf0 hrst .A sA NA).mpr ((coreInstructions_iff S).mpr hIA)
  obtain ⟨vstB1, hvrunB1, _, hmatchB1, _⟩ := hRun (t jB1)
  have hQCore : ∀ b, CoreDomBNoVerifyBefore (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))
      (latchedExt portExt) t b := fun b k hk hRB hM hEc => by
    have hSync1 := S.sync (k + 1)
    rw [hSync1.irq.core.rel.regs 17#5 (by decide)]
    exact hQAll b k hk ((coreClintRunning_rr_iff (S.sync k) .B).mp hRB)
      (hSync1.irq.core.rel.priv.symm.trans hM) ((hSync1.irq.core.rel.csr .mcause).symm.trans hEc)
  refine ⟨vst0, vst_rst, t, NA, sA, jB1, hwf0, hVrom0,
    fun r => by rw [vGpr?_eq_of_matches_clint hm0 r, hRegs r],
    fun a ha => by rw [vRamByte?_eq_of_matches_clint hm0 a, hRam a ha],
    fun a ha => by rw [vState_mems_ramByte_vu hm0 a, hRam a ha],
    hrst, hB, hNA, hIAV, hsA0, hLt1, hLt2, hLe,
    ⟨vstB1, hvrunB1, (vClintRunning_iff_core_vu hmatchB1).mpr ((coreClintRunning_rr_iff (S.sync jB1) .B).mpr hRunB1)⟩,
    fun b => (vDomBNoVerifyBefore_iff_core hparse hwf0 hrst b).mpr (hQCore b), ?_⟩
  intro k d hk vst_k hvrun_k hRun_k
  obtain ⟨vst_k', hvrun_k', _, hmatch_k, hsent_k⟩ := hRun (t k)
  have hvEq : vst_k' = vst_k := Option.some.inj (hvrun_k'.symm.trans hvrun_k); subst hvEq
  have hCoreRun := (vClintRunning_iff_core_vu hmatch_k).mp hRun_k
  rw [hsent_k, ← S.sent k, hPost k d hk ((coreClintRunning_rr_iff (S.sync k) d).mp hCoreRun)]

/-- **Non-vacuity pair witness on parsed `Core64Clint.verilog`
    (`verilog_roundRobin_uart_positive_pair_witness`):**
    instantiates BOTH `verilog_roundRobin_A_learns_nothing_uart_if_B_no_verify_no_timer` (real
    `A → B → A` switch, `0x11 ≠ 0x22` at `0x80005000`, `VDomBNoVerifyBefore`, `vSent = some textIpc`)
    AND `verilog_roundRobin_B_learns_only_the_mailbox_and_uart_no_timer` (real `B → A → B` switch,
    `0x33 ≠ 0x44` at `0x80003000`, matching mailbox `0..M`, `vSent = some (textIpc ++ textMac)`). -/
theorem verilog_roundRobin_uart_positive_pair_witness
    (r0 r0' : BitVec 5 → BitVec 64) (e_rst1 e_rst2 : BitVec 1)
    (portExt1 portExt2 : Nat → BitVec 1) :
    ∃ vm : VModule,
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
        VDomBNoVerifyBefore vm vst_rst1 portExt1 t1 (s1 N) ∧
        VDomBNoVerifyBefore vm vst_rst2 portExt2 t2 (s2 N) ∧
        s1 0 < jB1 ∧ jB1 < s1 N ∧
        runVModule vm (t1 jB1) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vstB1 ∧
        VClintRunning .B vstB1 ∧
        s2 0 < jB2 ∧ jB2 < s2 N ∧
        runVModule vm (t2 jB2) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vstB2 ∧
        VClintRunning .B vstB2 ∧
        runVModule vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1 ∧
        runVModule vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2 ∧
        vSent vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some textIpc ∧
        vSent vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some textIpc ∧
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
        vSent vm (t1 (s1 M)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some (textIpc ++ textMac) ∧
        vSent vm (t2 (s2 M)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some (textIpc ++ textMac) ∧
        VRRDomViewEq .B vst1 vst2) := by
  obtain ⟨vm, hparse, _, hPartB⟩ :=
    verilog_roundRobin_no_timer_ipc_pair_witness r0 r0' e_rst1 e_rst2 portExt1 portExt2
  refine ⟨vm, hparse, ?_, ?_⟩
  · let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x11#8 else 0#8
    let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x22#8 else 0#8
    obtain ⟨vst0_1, vst_rst1, t1, NA1, sA1, jB1, hwf1, hrom1, hG1, hRb1, hRm1, hrst1, hB1,
            hNA1, hIA1, _, hLt1a, hLt1b, hLe1, ⟨vstB1, hvB1, hRunB1⟩, hQ1, hPost1⟩ :=
      verilog_msgA_jalB_single hparse bg1 r0 e_rst1 portExt1
    obtain ⟨vst0_2, vst_rst2, t2, NA2, sA2, jB2, hwf2, hrom2, hG2, hRb2, hRm2, hrst2, hB2,
            hNA2, hIA2, _, hLt2a, hLt2b, hLe2, ⟨vstB2, hvB2, hRunB2⟩, hQ2, hPost2⟩ :=
      verilog_msgA_jalB_single hparse bg2 r0' e_rst2 portExt2
    have hAgreeA : ∀ a, Dom.A.own a = true →
        vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a) := by
      intro a ha; rw [hRm1 a (dram_of_domOwn_vu ha), hRm2 a (dram_of_domOwn_vu ha)]
      have hByte : rrOverlayPrograms rrMsgDomA [RR_JAL0_WORD] bg1 a =
          rrOverlayPrograms rrMsgDomA [RR_JAL0_WORD] bg2 a := by
        apply ov_eq_of_bg_eq_vu
        have hNe : a ≠ 0x80005000#64 := fun e => by
          subst e; unfold Dom.own Dom.code Dom.data inDomACode inDomAData at ha; exact absurd ha (by decide)
        simp [bg1, bg2, hNe]
      rw [hByte]
    have hB1_byte : vRamByte? vst0_1 0x80005000#64 = some 0x11#8 := by
      rw [hRb1 _ (dram_of_bounds_vu (by decide) (by decide)), ov_keep_data_vu _ _ (by decide) (by decide) bg1 (.inr rfl)]; rfl
    have hB2_byte : vRamByte? vst0_2 0x80005000#64 = some 0x22#8 := by
      rw [hRb2 _ (dram_of_bounds_vu (by decide) (by decide)), ov_keep_data_vu _ _ (by decide) (by decide) bg2 (.inr rfl)]; rfl
    have hNA1Le : NA1 ≤ 27000 := Nat.le_trans (vInstructions_le_self_vu hIA1 NA1 (Nat.le_refl _)) hLe1
    have hNA2Le : NA2 ≤ 27000 := Nat.le_trans (vInstructions_le_self_vu hIA2 NA2 (Nat.le_refl _)) hLe2
    by_cases hCmp : NA1 ≤ NA2
    · obtain ⟨sA1', hIA1', _⟩ :=
        verilog_roundRobin_A_gets_equally_far hparse hwf2 hwf1 hrom2 hrom1 (fun a ha => (hAgreeA a ha).symm)
          hrst2 hrst1 hB2 hB1 sA2 NA2 hIA2 (by unfold RR_BOOT_STEPS; omega)
      have hs0Eq : sA1' 0 = sA1 0 := vInstructions_unique_vu (vInstructions_take_vu hIA1' hCmp) hIA1 0 (Nat.zero_le _)
      have hsNA1Eq : sA1' NA1 = sA1 NA1 := vInstructions_unique_vu (vInstructions_take_vu hIA1' hCmp) hIA1 NA1 (Nat.le_refl _)
      have hMono : sA1 NA1 ≤ sA1' NA2 := by
        rw [← hsNA1Eq]; rcases Nat.lt_or_eq_of_le hCmp with hlt | rfl
        · exact Nat.le_of_lt (vInstructions_strictMono_vu hIA1' hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      obtain ⟨vst1, vst2, _, hv1, hv2, hView, _, _⟩ :=
        verilog_roundRobin_A_learns_nothing_uart_if_B_no_verify_no_timer hparse hwf1 hwf2 hrom1 hrom2 hAgreeA
          hrst1 hrst2 hB1 hB2 sA1' sA2 NA2 hIA1' hIA2 (hQ1 _) (hQ2 _)
      exact ⟨vst0_1, vst0_2, vst_rst1, vst_rst2, t1, t2, sA1', sA2, NA2, jB1, jB2, vstB1, vstB2, vst1, vst2,
        hwf1, hwf2, hrom1, hrom2, fun r => ⟨hG1 r, hG2 r⟩, hAgreeA, hB1_byte, hB2_byte,
        hrst1, hrst2, hB1, hB2, hNA2, hIA1', hIA2, hQ1 _, hQ2 _,
        by omega, by omega, hvB1, hRunB1, hLt2a, hLt2b, hvB2, hRunB2, hv1, hv2,
        hPost1 (sA1' NA2) .A hMono vst1 hv1 hView.run1,
        hPost2 (sA2 NA2) .A (Nat.le_refl _) vst2 hv2 hView.run2, hView⟩
    · have hCmp' : NA2 ≤ NA1 := by omega
      obtain ⟨sA2', hIA2', _⟩ :=
        verilog_roundRobin_A_gets_equally_far hparse hwf1 hwf2 hrom1 hrom2 hAgreeA
          hrst1 hrst2 hB1 hB2 sA1 NA1 hIA1 (by unfold RR_BOOT_STEPS; omega)
      have hs0Eq : sA2' 0 = sA2 0 := vInstructions_unique_vu (vInstructions_take_vu hIA2' hCmp') hIA2 0 (Nat.zero_le _)
      have hsNA2Eq : sA2' NA2 = sA2 NA2 := vInstructions_unique_vu (vInstructions_take_vu hIA2' hCmp') hIA2 NA2 (Nat.le_refl _)
      have hMono : sA2 NA2 ≤ sA2' NA1 := by
        rw [← hsNA2Eq]; rcases Nat.lt_or_eq_of_le hCmp' with hlt | rfl
        · exact Nat.le_of_lt (vInstructions_strictMono_vu hIA2' hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      obtain ⟨vst1, vst2, _, hv1, hv2, hView, _, _⟩ :=
        verilog_roundRobin_A_learns_nothing_uart_if_B_no_verify_no_timer hparse hwf1 hwf2 hrom1 hrom2 hAgreeA
          hrst1 hrst2 hB1 hB2 sA1 sA2' NA1 hIA1 hIA2' (hQ1 _) (hQ2 _)
      exact ⟨vst0_1, vst0_2, vst_rst1, vst_rst2, t1, t2, sA1, sA2', NA1, jB1, jB2, vstB1, vstB2, vst1, vst2,
        hwf1, hwf2, hrom1, hrom2, fun r => ⟨hG1 r, hG2 r⟩, hAgreeA, hB1_byte, hB2_byte,
        hrst1, hrst2, hB1, hB2, hNA1, hIA1, hIA2', hQ1 _, hQ2 _,
        hLt1a, hLt1b, hvB1, hRunB1, by omega, by omega, hvB2, hRunB2, hv1, hv2,
        hPost1 (sA1 NA1) .A (Nat.le_refl _) vst1 hv1 hView.run1,
        hPost2 (sA2' NA1) .A hMono vst2 hv2 hView.run2, hView⟩
  · obtain ⟨vst0_1, vst0_2, vst_rst1, vst_rst2, t1, t2, s1, s2, M, jA1, jA2, vstA1, vstA2, vst1, vst2,
            hwf1, hwf2, hrom1, hrom2, hG, hAgreeB, hA1b, hA2b, hrst1, hrst2, hB1, hB2, hM, hI1, hI2,
            hMb, h1, h2, hvA1, hRunA1, h3, h4, hvA2, hRunA2, hv1, hv2, _, _, hs1, hs2, _, _, _, _, hView⟩ := hPartB
    exact ⟨vst0_1, vst0_2, vst_rst1, vst_rst2, t1, t2, s1, s2, M, jA1, jA2, vstA1, vstA2, vst1, vst2,
      hwf1, hwf2, hrom1, hrom2, hG, hAgreeB, hA1b, hA2b, hrst1, hrst2, hB1, hB2, hM, hI1, hI2,
      hMb, h1, h2, hvA1, hRunA1, h3, h4, hvA2, hRunA2, hv1, hv2, hs1, hs2, hView⟩

/-! ### 3. Parsed-Verilog UART Leak Theorems -/

private theorem verilog_jalA_leakB_single
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    (bg : BitVec 64 → BitVec 8) {bVal : BitVec 8}
    (hb : bVal = 0x00#8 ∨ bVal = 0x01#8) (hBg : bg 0x80005000#64 = bVal)
    (r0 : BitVec 5 → BitVec 64) (e_rst : BitVec 1) (portExt : Nat → BitVec 1) :
    ∃ (vst0 vst_rst : VState) (t : Nat → Nat) (NA : Nat) (sA : Nat → Nat) (jB1 : Nat),
      VStateWf vm vst0 ∧ VRRRomLoaded vst0 ∧
      (∀ r : BitVec 5, vGpr? vst0 r = some (r0 r)) ∧
      (∀ a, inDram a = true → vRamByte? vst0 a = some (rrOverlayPrograms [RR_JAL0_WORD] rrLeakDomB bg a)) ∧
      (∀ a, inDram a = true → vst0.mems (vRamBank a) (vRamRow a) = some ⟨8, rrOverlayPrograms [RR_JAL0_WORD] rrLeakDomB bg a⟩) ∧
      resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst ∧
      VBoundarySchedule vm vst_rst portExt t ∧
      1 ≤ NA ∧ VInstructions .A vm vst_rst portExt t sA NA ∧
      sA 0 = RR_BOOT_STEPS ∧ sA 0 < jB1 ∧ jB1 < sA NA ∧ sA NA ≤ 27000 ∧
      (∃ vstB, runVModule vm (t jB1) (fun c => clintInputEnv (portExt c)) vst_rst = some vstB ∧
        VClintRunning .B vstB) ∧
      (∀ k d, sA NA ≤ k → ∀ vst_k,
        runVModule vm (t k) (fun c => clintInputEnv (portExt c)) vst_rst = some vst_k →
        VClintRunning d vst_k →
        vSent vm (t k) (fun c => clintInputEnv (portExt c)) vst_rst = some (if bVal = 0x00#8 then [] else textRej)) := by
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  let mem := rrOverlayPrograms [RR_JAL0_WORD] rrLeakDomB bg
  have hRom : RRRomLoaded mem := rrOverlayPrograms_romLoaded [RR_JAL0_WORD] rrLeakDomB bg
  obtain ⟨c, hClean, hRam, hRegs⟩ := rrResetCleanCore_exists mem hRom r0
  let vst0 := stateToVState PhysProofSoC.Core64Clint.names c
  have hm0 := stateToVState_matchesClean core64Clint_namesWf c
  have hwf0 : VStateWf vm vst0 := by rw [hvm]; exact vStateWf_of_stateMatchesClean hm0
  have hVrom0 : VRRRomLoaded vst0 := fun i hi => by
    rw [vReadU32?_eq_of_matches_clint hm0 (rrPcOf i), hClean.rom i hi]
  have hst0 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf0)
  have hRamEq : ∀ a, ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))) a =
      ramByte (base c) a := fun a => ramByte_eq_of_vMems_eq_vu hst0 hm0 rfl
  obtain ⟨vst_rst, hrst, _, _, hRun⟩ := core64Clint_verilog_reset_run_sent hparse hwf0 e_rst portExt
  obtain ⟨t, hB, _, S⟩ := core64Clint_verilog_boundarySchedule_exists hparse hwf0 hrst portExt
  have hClean' := vrrResetCleanCore_of_vStateWf_vu hparse hwf0 hVrom0
  have hRdA0 : readU32 (initMem (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0)))
      (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 0)) = RR_JAL0_WORD := by
    have h1 := rrOverlayPrograms_domA_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg) (i := 0) (by decide) (by decide)
    refine (readU32_ram_congr_vu fun j hj => (hRamEq _).trans (hRam _ (dram_of_bounds_vu
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))).trans h1
  have hRdB : ∀ i (hi : i < 7), readU32 (initMem (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0)))
      (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrLeakDomB[i] := by
    intro i hi
    have h1 := rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg) (i := i)
      hi (by decide) (by decide)
    refine (readU32_ram_congr_vu fun j hj => (hRamEq _).trans (hRam _ (dram_of_bounds_vu
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))).trans h1
  have hBVal : initMem (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0)) 0x80005000#64 = bVal := by
    dsimp only [initMem]
    rw [hRamEq, hRam _ (dram_of_bounds_vu (by decide) (by decide))]
    dsimp only [mem]
    rw [ov_keep_data_vu [RR_JAL0_WORD] rrLeakDomB (by decide) (by decide) bg (.inr rfl), hBg]
  obtain ⟨NA, sA, jB1, hNA, hIA, hsA0, hLt1, hLt2, hLe, hRunB1, hPost⟩ :=
    rr_jalA_leakB_trace hClean'.rom hb hRdA0
      (hRdB 0 (by decide)) (hRdB 1 (by decide)) (hRdB 2 (by decide)) (hRdB 3 (by decide))
      (hRdB 4 (by decide)) (hRdB 5 (by decide)) (hRdB 6 (by decide))
      hBVal (initRegs _) S.valid
  have hIAV := (vInstructions_iff_coreInstructions_vu hparse hwf0 hrst .A sA NA).mpr ((coreInstructions_iff S).mpr hIA)
  obtain ⟨vstB1, hvrunB1, _, hmatchB1, _⟩ := hRun (t jB1)
  refine ⟨vst0, vst_rst, t, NA, sA, jB1, hwf0, hVrom0,
    fun r => by rw [vGpr?_eq_of_matches_clint hm0 r, hRegs r],
    fun a ha => by rw [vRamByte?_eq_of_matches_clint hm0 a, hRam a ha],
    fun a ha => by rw [vState_mems_ramByte_vu hm0 a, hRam a ha],
    hrst, hB, hNA, hIAV, hsA0, hLt1, hLt2, hLe,
    ⟨vstB1, hvrunB1, (vClintRunning_iff_core_vu hmatchB1).mpr ((coreClintRunning_rr_iff (S.sync jB1) .B).mpr hRunB1)⟩, ?_⟩
  intro k d hk vst_k hvrun_k hRun_k
  obtain ⟨vst_k', hvrun_k', _, hmatch_k, hsent_k⟩ := hRun (t k)
  have hvEq : vst_k' = vst_k := Option.some.inj (hvrun_k'.symm.trans hvrun_k); subst hvEq
  have hCoreRun := (vClintRunning_iff_core_vu hmatch_k).mp hRun_k
  rw [hsent_k, ← S.sent k, hPost k d hk ((coreClintRunning_rr_iff (S.sync k) d).mp hCoreRun)]

/-- **Leak 1 directly on parsed `Core64Clint.verilog` (`verilog_roundRobin_B_leaks_secret_to_uart`):**
    for ANY initial GPRs `r0, r0'`, reset inputs `e_rst1, e_rst2`, and external interrupt port
    streams `portExt1, portExt2`, constructs two well-typed `VRRRomLoaded` pre-reset Verilog states
    agreeing on every DRAM byte outside `0x80005000` (`some 0x00` vs `some 0x01`) such that after a
    real `A → B → A` switch, `VRRDomViewEq .A` is bit-for-bit identical while `vSent` read directly
    from `"uart_valid"`/`"uart_byte"` emits `some []` vs `some textRej` (`"REJ_"`). -/
theorem verilog_roundRobin_B_leaks_secret_to_uart
    (r0 r0' : BitVec 5 → BitVec 64) (e_rst1 e_rst2 : BitVec 1)
    (portExt1 portExt2 : Nat → BitVec 1) :
    ∃ vm vst0_1 vst0_2 vst_rst1 vst_rst2 t1 t2 s1 s2 N jB1 jB2 vstB1 vstB2 vst1 vst2,
      parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm ∧
      VStateWf vm vst0_1 ∧ VStateWf vm vst0_2 ∧
      VRRRomLoaded vst0_1 ∧ VRRRomLoaded vst0_2 ∧
      (∀ r : BitVec 5, vGpr? vst0_1 r = some (r0 r) ∧ vGpr? vst0_2 r = some (r0' r)) ∧
      (∀ a, inDram a = true → a ≠ 0x80005000#64 →
        vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a)) ∧
      vRamByte? vst0_1 0x80005000#64 = some 0x00#8 ∧
      vRamByte? vst0_2 0x80005000#64 = some 0x01#8 ∧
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
      VRRDomViewEq .A vst1 vst2 ∧
      vSent vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some [] ∧
      vSent vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some textRej ∧
      vSent vm (t1 (s1 N)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 ≠
      vSent vm (t2 (s2 N)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 := by
  let vm := moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs
  have hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm := core64Clint_verilog_parse
  let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x00#8 else 0#8
  let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x01#8 else 0#8
  obtain ⟨vst0_1, vst_rst1, t1, NA1, sA1, jB1, hwf1, hrom1, hG1, hRb1, hRm1, hrst1, hB1,
          hNA1, hIA1, _, hLt1a, hLt1b, hLe1, ⟨vstB1, hvB1, hRunB1⟩, hPost1⟩ :=
    verilog_jalA_leakB_single hparse bg1 (.inl rfl) (by decide) r0 e_rst1 portExt1
  obtain ⟨vst0_2, vst_rst2, t2, NA2, sA2, jB2, hwf2, hrom2, hG2, hRb2, hRm2, hrst2, hB2,
          hNA2, hIA2, _, hLt2a, hLt2b, hLe2, ⟨vstB2, hvB2, hRunB2⟩, hPost2⟩ :=
    verilog_jalA_leakB_single hparse bg2 (.inr rfl) (by decide) r0' e_rst2 portExt2
  have hAgreeOut : ∀ a, inDram a = true → a ≠ 0x80005000#64 →
      vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a) := by
    intro a ha hne
    have hBgEq : bg1 a = bg2 a := by simp only [bg1, bg2, beq_iff_eq, hne, ↓reduceIte]
    rw [hRm1 a ha, hRm2 a ha, ov_eq_of_bg_eq_vu _ _ hBgEq]
  have hAgreeA : ∀ a, Dom.A.own a = true →
      vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a) := fun a ha =>
    hAgreeOut a (dram_of_domOwn_vu ha) (fun e => by
      subst e; unfold Dom.own Dom.code Dom.data inDomACode inDomAData at ha; exact absurd ha (by decide))
  have hB1_byte : vRamByte? vst0_1 0x80005000#64 = some 0x00#8 := by
    rw [hRb1 _ (dram_of_bounds_vu (by decide) (by decide)), ov_keep_data_vu _ _ (by decide) (by decide) bg1 (.inr rfl)]; rfl
  have hB2_byte : vRamByte? vst0_2 0x80005000#64 = some 0x01#8 := by
    rw [hRb2 _ (dram_of_bounds_vu (by decide) (by decide)), ov_keep_data_vu _ _ (by decide) (by decide) bg2 (.inr rfl)]; rfl
  have hNA1Le : NA1 ≤ 27000 := Nat.le_trans (vInstructions_le_self_vu hIA1 NA1 (Nat.le_refl _)) hLe1
  have hNA2Le : NA2 ≤ 27000 := Nat.le_trans (vInstructions_le_self_vu hIA2 NA2 (Nat.le_refl _)) hLe2
  have hNeV : (some ([] : List (BitVec 8))) ≠ some textRej := by decide
  by_cases hCmp : NA1 ≤ NA2
  · obtain ⟨sA1', hIA1', _⟩ :=
      verilog_roundRobin_A_gets_equally_far hparse hwf2 hwf1 hrom2 hrom1 (fun a ha => (hAgreeA a ha).symm)
        hrst2 hrst1 hB2 hB1 sA2 NA2 hIA2 (by unfold RR_BOOT_STEPS; omega)
    have hs0Eq : sA1' 0 = sA1 0 := vInstructions_unique_vu (vInstructions_take_vu hIA1' hCmp) hIA1 0 (Nat.zero_le _)
    have hsNA1Eq : sA1' NA1 = sA1 NA1 := vInstructions_unique_vu (vInstructions_take_vu hIA1' hCmp) hIA1 NA1 (Nat.le_refl _)
    have hMono : sA1 NA1 ≤ sA1' NA2 := by
      rw [← hsNA1Eq]; rcases Nat.lt_or_eq_of_le hCmp with hlt | rfl
      · exact Nat.le_of_lt (vInstructions_strictMono_vu hIA1' hlt (Nat.le_refl _))
      · exact Nat.le_refl _
    obtain ⟨vst1, vst2, hv1, hv2, hView⟩ :=
      verilog_roundRobin_A_learns_nothing_no_timer hparse hwf1 hwf2 hrom1 hrom2 hAgreeA
        hrst1 hrst2 hB1 hB2 sA1' sA2 NA2 hIA1' hIA2
    have hU1 : vSent vm (t1 (sA1' NA2)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some [] := by
      simpa using hPost1 (sA1' NA2) .A hMono vst1 hv1 hView.run1
    have hU2 : vSent vm (t2 (sA2 NA2)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some textRej := by
      simpa [show (0x01#8 : BitVec 8) = 0x00#8 ↔ False by decide] using hPost2 (sA2 NA2) .A (Nat.le_refl _) vst2 hv2 hView.run2
    exact ⟨vm, vst0_1, vst0_2, vst_rst1, vst_rst2, t1, t2, sA1', sA2, NA2, jB1, jB2, vstB1, vstB2, vst1, vst2,
      hparse, hwf1, hwf2, hrom1, hrom2, fun r => ⟨hG1 r, hG2 r⟩, hAgreeOut, hB1_byte, hB2_byte,
      hrst1, hrst2, hB1, hB2, hNA2, hIA1', hIA2, by omega, by omega, hvB1, hRunB1,
      hLt2a, hLt2b, hvB2, hRunB2, hv1, hv2, hView, hU1, hU2, by rw [hU1, hU2]; exact hNeV⟩
  · have hCmp' : NA2 ≤ NA1 := by omega
    obtain ⟨sA2', hIA2', _⟩ :=
      verilog_roundRobin_A_gets_equally_far hparse hwf1 hwf2 hrom1 hrom2 hAgreeA
        hrst1 hrst2 hB1 hB2 sA1 NA1 hIA1 (by unfold RR_BOOT_STEPS; omega)
    have hs0Eq : sA2' 0 = sA2 0 := vInstructions_unique_vu (vInstructions_take_vu hIA2' hCmp') hIA2 0 (Nat.zero_le _)
    have hsNA2Eq : sA2' NA2 = sA2 NA2 := vInstructions_unique_vu (vInstructions_take_vu hIA2' hCmp') hIA2 NA2 (Nat.le_refl _)
    have hMono : sA2 NA2 ≤ sA2' NA1 := by
      rw [← hsNA2Eq]; rcases Nat.lt_or_eq_of_le hCmp' with hlt | rfl
      · exact Nat.le_of_lt (vInstructions_strictMono_vu hIA2' hlt (Nat.le_refl _))
      · exact Nat.le_refl _
    obtain ⟨vst1, vst2, hv1, hv2, hView⟩ :=
      verilog_roundRobin_A_learns_nothing_no_timer hparse hwf1 hwf2 hrom1 hrom2 hAgreeA
        hrst1 hrst2 hB1 hB2 sA1 sA2' NA1 hIA1 hIA2'
    have hU1 : vSent vm (t1 (sA1 NA1)) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some [] := by
      simpa using hPost1 (sA1 NA1) .A (Nat.le_refl _) vst1 hv1 hView.run1
    have hU2 : vSent vm (t2 (sA2' NA1)) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some textRej := by
      simpa [show (0x01#8 : BitVec 8) = 0x00#8 ↔ False by decide] using hPost2 (sA2' NA1) .A hMono vst2 hv2 hView.run2
    exact ⟨vm, vst0_1, vst0_2, vst_rst1, vst_rst2, t1, t2, sA1, sA2', NA1, jB1, jB2, vstB1, vstB2, vst1, vst2,
      hparse, hwf1, hwf2, hrom1, hrom2, fun r => ⟨hG1 r, hG2 r⟩, hAgreeOut, hB1_byte, hB2_byte,
      hrst1, hrst2, hB1, hB2, hNA1, hIA1, hIA2', hLt1a, hLt1b, hvB1, hRunB1,
      by omega, by omega, hvB2, hRunB2, hv1, hv2, hView, hU1, hU2, by rw [hU1, hU2]; exact hNeV⟩

/-- **Direct refutation of adding raw `vSent` equality to `verilog_roundRobin_A_learns_nothing_no_timer`
    (`verilog_roundRobin_A_learns_nothing_no_timer_uart_false`).** -/
theorem verilog_roundRobin_A_learns_nothing_no_timer_uart_false :
    ¬ (∀ (vm : VModule),
        parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm →
        ∀ (vst0_1 vst0_2 vst_rst1 vst_rst2 : VState) (e_rst : BitVec 1),
          VStateWf vm vst0_1 → VStateWf vm vst0_2 →
          VRRRomLoaded vst0_1 → VRRRomLoaded vst0_2 →
          (∀ a, Dom.A.own a = true →
            vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a)) →
          resetVModule vm (clintInputEnv e_rst) vst0_1 = some vst_rst1 →
          resetVModule vm (clintInputEnv e_rst) vst0_2 = some vst_rst2 →
          ∀ (portExt : Nat → BitVec 1) (t1 t2 : Nat → Nat),
            VBoundarySchedule vm vst_rst1 portExt t1 →
            VBoundarySchedule vm vst_rst2 portExt t2 →
            ∀ (s1 s2 : Nat → Nat) (N : Nat),
              VInstructions .A vm vst_rst1 portExt t1 s1 N →
              VInstructions .A vm vst_rst2 portExt t2 s2 N →
              vSent vm (t1 (s1 N)) (fun c => clintInputEnv (portExt c)) vst_rst1 =
              vSent vm (t2 (s2 N)) (fun c => clintInputEnv (portExt c)) vst_rst2) := by
  intro hAll
  obtain ⟨vm, vst0_1, vst0_2, vst_rst1, vst_rst2, t1, t2, s1, s2, N, _, _, _, _, _, _,
          hparse, hwf1, hwf2, hrom1, hrom2, _, hAgreeOut, _, _, hrst1, hrst2, hB1, hB2,
          _, hI1, hI2, _, _, _, _, _, _, _, _, _, _, _, _, _, hNe⟩ :=
    verilog_roundRobin_B_leaks_secret_to_uart (fun _ => 0#64) (fun _ => 0#64) 0#1 0#1 (fun _ => 0#1) (fun _ => 0#1)
  have hAgreeA : ∀ a, Dom.A.own a = true →
      vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a) := fun a ha =>
    hAgreeOut a (dram_of_domOwn_vu ha) (fun e => by
      subst e; unfold Dom.own Dom.code Dom.data inDomACode inDomAData at ha; exact absurd ha (by decide))
  exact hNe (hAll vm hparse vst0_1 vst0_2 vst_rst1 vst_rst2 0#1 hwf1 hwf2 hrom1 hrom2 hAgreeA hrst1 hrst2
    (fun _ => 0#1) t1 t2 hB1 hB2 s1 s2 N hI1 hI2)

private theorem verilog_leakAtHalt_single
    {vm : VModule} (hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm)
    (bg : BitVec 64 → BitVec 8) {aVal : BitVec 8}
    (ha : aVal = 0x00#8 ∨ aVal = 0x01#8) (hBg : bg 0x80003000#64 = aVal)
    (r0 : BitVec 5 → BitVec 64) (e_rst : BitVec 1) (portExt : Nat → BitVec 1) :
    ∃ (vst0 vst_rst : VState) (t : Nat → Nat) (jB kH : Nat) (vstB : VState),
      VStateWf vm vst0 ∧ VRRRomLoaded vst0 ∧
      (∀ r : BitVec 5, vGpr? vst0 r = some (r0 r)) ∧
      (∀ a, inDram a = true → vRamByte? vst0 a = some (rrOverlayPrograms rrLeakAtHaltDomA rrExitDomB bg a)) ∧
      (∀ a, inDram a = true → vst0.mems (vRamBank a) (vRamRow a) = some ⟨8, rrOverlayPrograms rrLeakAtHaltDomA rrExitDomB bg a⟩) ∧
      resetVModule vm (clintInputEnv e_rst) vst0 = some vst_rst ∧
      VBoundarySchedule vm vst_rst portExt t ∧
      RR_BOOT_STEPS < jB ∧ jB < kH ∧ kH ≤ 50000 ∧
      runVModule vm (t jB) (fun c => clintInputEnv (portExt c)) vst_rst = some vstB ∧
      VClintRunning .B vstB ∧
      vSent vm (t jB) (fun c => clintInputEnv (portExt c)) vst_rst = some [] ∧
      (∀ k, RR_BOOT_STEPS ≤ k → ∃ vst_k,
        runVModule vm (t k) (fun c => clintInputEnv (portExt c)) vst_rst = some vst_k ∧
        vReadU64? vst_k STAGE3_IPC_MSG_ADDR = some 0#64 ∧
        vReadU64? vst_k STAGE3_IPC_TAG_ADDR = some SENTINEL_TAG) ∧
      (∀ d, t kH ≤ d → ∃ vst_d,
        runVModule vm d (fun c => clintInputEnv (portExt c)) vst_rst = some vst_d ∧
        vst_d.regs "phase" = some ⟨4, PhysProofSoC.Core64.Phase.halted⟩ ∧
        vSent vm d (fun c => clintInputEnv (portExt c)) vst_rst = some (if aVal = 0x00#8 then textOk else [])) := by
  have hvm : vm = moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs :=
    Option.some.inj (hparse.symm.trans core64Clint_verilog_parse)
  let mem := rrOverlayPrograms rrLeakAtHaltDomA rrExitDomB bg
  have hRom : RRRomLoaded mem := rrOverlayPrograms_romLoaded rrLeakAtHaltDomA rrExitDomB bg
  obtain ⟨c, hClean, hRam, hRegs⟩ := rrResetCleanCore_exists mem hRom r0
  let vst0 := stateToVState PhysProofSoC.Core64Clint.names c
  have hm0 := stateToVState_matchesClean core64Clint_namesWf c
  have hwf0 : VStateWf vm vst0 := by rw [hvm]; exact vStateWf_of_stateMatchesClean hm0
  have hVrom0 : VRRRomLoaded vst0 := fun i hi => by
    rw [vReadU32?_eq_of_matches_clint hm0 (rrPcOf i), hClean.rom i hi]
  have hst0 := stateMatchesClean_of_vStateWf core64Clint_namesWf (hvm ▸ hwf0)
  have hRamEq : ∀ a, ramByte (base (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0))) a =
      ramByte (base c) a := fun a => ramByte_eq_of_vMems_eq_vu hst0 hm0 rfl
  obtain ⟨vst_rst, hrst, _, _, hRun⟩ := core64Clint_verilog_reset_run_sent hparse hwf0 e_rst portExt
  obtain ⟨t, hB, _, S⟩ := core64Clint_verilog_boundarySchedule_exists hparse hwf0 hrst portExt
  have hClean' := vrrResetCleanCore_of_vStateWf_vu hparse hwf0 hVrom0
  have hRdA : ∀ i (hi : i < 10), readU32 (initMem (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0)))
      (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrLeakAtHaltDomA[i] := by
    intro i hi
    have h1 := rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg) (i := i)
      hi (by decide)
    refine (readU32_ram_congr_vu fun j hj => (hRamEq _).trans (hRam _ (dram_of_bounds_vu
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))).trans h1
  have hRdB : ∀ i (hi : i < 2), readU32 (initMem (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0)))
      (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrExitDomB[i] := by
    intro i hi
    have h1 := rrOverlayPrograms_domB_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg) (i := i)
      hi (by decide) (by decide)
    refine (readU32_ram_congr_vu fun j hj => (hRamEq _).trans (hRam _ (dram_of_bounds_vu
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))).trans h1
  have hAVal : initMem (coreClint.resetState (vStateToHdl PhysProofSoC.Core64Clint.names vst0)) 0x80003000#64 = aVal := by
    dsimp only [initMem]
    rw [hRamEq, hRam _ (dram_of_bounds_vu (by decide) (by decide))]
    dsimp only [mem]
    rw [ov_keep_data_vu rrLeakAtHaltDomA rrExitDomB (by decide) (by decide) bg (.inl rfl), hBg]
  obtain ⟨jB, kH, h1, h2, h3, hRunB, hUB, hMb, hHalt, hPost⟩ :=
    rr_leakAtHalt_trace hClean'.rom ha
      (hRdA 0 (by decide)) (hRdA 1 (by decide)) (hRdA 2 (by decide)) (hRdA 3 (by decide))
      (hRdA 4 (by decide)) (hRdA 5 (by decide)) (hRdA 6 (by decide)) (hRdA 7 (by decide))
      (hRdA 8 (by decide)) (hRdA 9 (by decide))
      (hRdB 0 (by decide)) (hRdB 1 (by decide))
      hAVal (initRegs _) S.valid
  obtain ⟨vstB, hvrunB, _, hmatchB, hsentB⟩ := hRun (t jB)
  have hBaseDrive : ∀ (e : BitVec 1) (s : State RC M), base (drive e s) = base s := fun _ _ => rfl
  refine ⟨vst0, vst_rst, t, jB, kH, vstB, hwf0, hVrom0,
    fun r => by rw [vGpr?_eq_of_matches_clint hm0 r, hRegs r],
    fun a ha => by rw [vRamByte?_eq_of_matches_clint hm0 a, hRam a ha],
    fun a ha => by rw [vState_mems_ramByte_vu hm0 a, hRam a ha],
    hrst, hB, h1, h2, h3, hvrunB,
    (vClintRunning_iff_core_vu hmatchB).mpr ((coreClintRunning_rr_iff (S.sync jB) .B).mpr hRunB),
    by rw [hsentB, ← S.sent jB, hUB], ?_, ?_⟩
  · intro k hk
    obtain ⟨vst_k, hvrun_k, _, hmatch_k, _⟩ := hRun (t k)
    exact ⟨vst_k, hvrun_k,
      by rw [vReadU64?_eq_of_matches_clint hmatch_k, hBaseDrive, readU64_ram_eq_vu (S.sync k) (by decide) (by decide), (hMb k hk).1],
      by rw [vReadU64?_eq_of_matches_clint hmatch_k, hBaseDrive, readU64_ram_eq_vu (S.sync k) (by decide) (by decide), (hMb k hk).2]⟩
  · intro d hd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨hP, _, hSnt⟩ := clint_halted_stays (S.sync kH) hHalt.halted hHalt.mie m (fun i => latchedExt portExt (t kH + i))
    rw [← PhysProofSoC.Core64Clint.run_add] at hP
    obtain ⟨vst_d, hvrun_d, _, hmatch_d, hsent_d⟩ := hRun (t kH + m)
    have hPhV : vst_d.regs "phase" = some ⟨4, PhysProofSoC.Core64.Phase.halted⟩ := by
      have h1 : vst_d.regs "phase" = some ⟨4, (base _).reg .phase⟩ := hmatch_d.1.1 (.irq (.core .phase))
      rw [h1, hP]
    exact ⟨vst_d, hvrun_d, hPhV,
      by rw [hsent_d, PhysProofSoC.Core64Clint.sent_add, hSnt, List.append_nil, ← S.sent kH, (hPost kH (Nat.le_refl _)).2]⟩

/-- **Leak 2 directly on parsed `Core64Clint.verilog` (`verilog_roundRobin_A_leaks_secret_to_uart_at_halt`):**
    for ANY initial GPRs `r0, r0'`, reset inputs `e_rst1, e_rst2`, and external interrupt port
    streams `portExt1, portExt2`, constructs two well-typed `VRRRomLoaded` pre-reset Verilog states
    agreeing on every DRAM byte outside `0x80003000` (`some 0x00` vs `some 0x01`), whose IPC
    mailbox in `bank0..bank7` remains empty `(some 0, some SENTINEL_TAG)` at every post-boot
    boundary forever, both entering Domain B with `vSent = some []`, and both halting by
    `kH1, kH2 ≤ 50000`, yet for EVERY cycle `d ≥ t1 kH1` (resp. `d ≥ t2 kH2`), `runVModule` stays
    halted with `vSent = some textOk` (`"OK\n"`) vs `vSent = some []`. -/
theorem verilog_roundRobin_A_leaks_secret_to_uart_at_halt
    (r0 r0' : BitVec 5 → BitVec 64) (e_rst1 e_rst2 : BitVec 1)
    (portExt1 portExt2 : Nat → BitVec 1) :
    ∃ vm vst0_1 vst0_2 vst_rst1 vst_rst2 t1 t2 jB1 jB2 kH1 kH2 vstB1 vstB2,
      parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm ∧
      VStateWf vm vst0_1 ∧ VStateWf vm vst0_2 ∧
      VRRRomLoaded vst0_1 ∧ VRRRomLoaded vst0_2 ∧
      (∀ r : BitVec 5, vGpr? vst0_1 r = some (r0 r) ∧ vGpr? vst0_2 r = some (r0' r)) ∧
      (∀ a, inDram a = true → a ≠ 0x80003000#64 →
        vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a)) ∧
      vRamByte? vst0_1 0x80003000#64 = some 0x00#8 ∧
      vRamByte? vst0_2 0x80003000#64 = some 0x01#8 ∧
      resetVModule vm (clintInputEnv e_rst1) vst0_1 = some vst_rst1 ∧
      resetVModule vm (clintInputEnv e_rst2) vst0_2 = some vst_rst2 ∧
      VBoundarySchedule vm vst_rst1 portExt1 t1 ∧
      VBoundarySchedule vm vst_rst2 portExt2 t2 ∧
      RR_BOOT_STEPS < jB1 ∧ jB1 < kH1 ∧ kH1 ≤ 50000 ∧
      RR_BOOT_STEPS < jB2 ∧ jB2 < kH2 ∧ kH2 ≤ 50000 ∧
      runVModule vm (t1 jB1) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vstB1 ∧
      VClintRunning .B vstB1 ∧
      runVModule vm (t2 jB2) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vstB2 ∧
      VClintRunning .B vstB2 ∧
      vSent vm (t1 jB1) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some [] ∧
      vSent vm (t2 jB2) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some [] ∧
      (∀ k, RR_BOOT_STEPS ≤ k → ∃ vst1_k vst2_k,
        runVModule vm (t1 k) (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1_k ∧
        runVModule vm (t2 k) (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2_k ∧
        vReadU64? vst1_k STAGE3_IPC_MSG_ADDR = some 0#64 ∧
        vReadU64? vst1_k STAGE3_IPC_TAG_ADDR = some SENTINEL_TAG ∧
        vReadU64? vst2_k STAGE3_IPC_MSG_ADDR = some 0#64 ∧
        vReadU64? vst2_k STAGE3_IPC_TAG_ADDR = some SENTINEL_TAG) ∧
      (∀ d, t1 kH1 ≤ d → ∃ vst1_d,
        runVModule vm d (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1_d ∧
        vst1_d.regs "phase" = some ⟨4, PhysProofSoC.Core64.Phase.halted⟩ ∧
        vSent vm d (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some textOk) ∧
      (∀ d, t2 kH2 ≤ d → ∃ vst2_d,
        runVModule vm d (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2_d ∧
        vst2_d.regs "phase" = some ⟨4, PhysProofSoC.Core64.Phase.halted⟩ ∧
        vSent vm d (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some []) ∧
      vSent vm (t1 kH1) (fun c => clintInputEnv (portExt1 c)) vst_rst1 ≠
      vSent vm (t2 kH2) (fun c => clintInputEnv (portExt2 c)) vst_rst2 := by
  let vm := moduleToVModule coreClint PhysProofSoC.Core64Clint.names PhysProofSoC.Core64Clint.inputs
  have hparse : parseVerilogModule PhysProofSoC.Core64Clint.verilog = some vm := core64Clint_verilog_parse
  let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x00#8 else 0#8
  let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x01#8 else 0#8
  obtain ⟨vst0_1, vst_rst1, t1, jB1, kH1, vstB1, hwf1, hrom1, hG1, hRb1, hRm1, hrst1, hB1,
          h1a, h1b, h1c, hvB1, hRunB1, hUB1, hMb1, hPost1⟩ :=
    verilog_leakAtHalt_single hparse bg1 (.inl rfl) (by decide) r0 e_rst1 portExt1
  obtain ⟨vst0_2, vst_rst2, t2, jB2, kH2, vstB2, hwf2, hrom2, hG2, hRb2, hRm2, hrst2, hB2,
          h2a, h2b, h2c, hvB2, hRunB2, hUB2, hMb2, hPost2⟩ :=
    verilog_leakAtHalt_single hparse bg2 (.inr rfl) (by decide) r0' e_rst2 portExt2
  have hAgreeOut : ∀ a, inDram a = true → a ≠ 0x80003000#64 →
      vst0_1.mems (vRamBank a) (vRamRow a) = vst0_2.mems (vRamBank a) (vRamRow a) := by
    intro a ha hne
    have hBgEq : bg1 a = bg2 a := by simp only [bg1, bg2, beq_iff_eq, hne, ↓reduceIte]
    rw [hRm1 a ha, hRm2 a ha, ov_eq_of_bg_eq_vu _ _ hBgEq]
  have hA1_byte : vRamByte? vst0_1 0x80003000#64 = some 0x00#8 := by
    rw [hRb1 _ (dram_of_bounds_vu (by decide) (by decide)), ov_keep_data_vu _ _ (by decide) (by decide) bg1 (.inl rfl)]; rfl
  have hA2_byte : vRamByte? vst0_2 0x80003000#64 = some 0x01#8 := by
    rw [hRb2 _ (dram_of_bounds_vu (by decide) (by decide)), ov_keep_data_vu _ _ (by decide) (by decide) bg2 (.inl rfl)]; rfl
  have hP1 : ∀ d, t1 kH1 ≤ d → ∃ vst1_d,
      runVModule vm d (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some vst1_d ∧
      vst1_d.regs "phase" = some ⟨4, PhysProofSoC.Core64.Phase.halted⟩ ∧
      vSent vm d (fun c => clintInputEnv (portExt1 c)) vst_rst1 = some textOk :=
    fun d hd => by simpa using hPost1 d hd
  have hP2 : ∀ d, t2 kH2 ≤ d → ∃ vst2_d,
      runVModule vm d (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some vst2_d ∧
      vst2_d.regs "phase" = some ⟨4, PhysProofSoC.Core64.Phase.halted⟩ ∧
      vSent vm d (fun c => clintInputEnv (portExt2 c)) vst_rst2 = some [] :=
    fun d hd => by simpa [show (0x01#8 : BitVec 8) = 0x00#8 ↔ False by decide] using hPost2 d hd
  obtain ⟨_, _, _, hS1⟩ := hP1 (t1 kH1) (Nat.le_refl _)
  obtain ⟨_, _, _, hS2⟩ := hP2 (t2 kH2) (Nat.le_refl _)
  refine ⟨vm, vst0_1, vst0_2, vst_rst1, vst_rst2, t1, t2, jB1, jB2, kH1, kH2, vstB1, vstB2,
    hparse, hwf1, hwf2, hrom1, hrom2, fun r => ⟨hG1 r, hG2 r⟩, hAgreeOut, hA1_byte, hA2_byte,
    hrst1, hrst2, hB1, hB2, h1a, h1b, h1c, h2a, h2b, h2c, hvB1, hRunB1, hvB2, hRunB2, hUB1, hUB2,
    ?_, hP1, hP2, by rw [hS1, hS2]; decide⟩
  intro k hk
  obtain ⟨v1, hv1, h1m, h1t⟩ := hMb1 k hk
  obtain ⟨v2, hv2, h2m, h2t⟩ := hMb2 k hk
  exact ⟨v1, v2, hv1, hv2, h1m, h1t, h2m, h2t⟩

end PhysProofSystem.VerilogRoundRobinUart
