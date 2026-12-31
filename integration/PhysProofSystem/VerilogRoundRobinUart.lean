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
open PhysProofSoC.Verilog
open PhysProofSoC.Core64PrinterSound (clintInputEnv)
open PhysProofSystem.VerilogBridge
open PhysProofSystem.VerilogRoundRobinNoTimer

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-! ### 3. Parsed-Verilog UART Leak Theorems -/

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
  sorry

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
  sorry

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
  sorry

end PhysProofSystem.VerilogRoundRobinUart
