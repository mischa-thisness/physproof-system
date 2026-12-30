import PhysProofSystem.VerilogBridge
import PhysProofSystem.CoreRoundRobinNoTimer

/-!
# PhysProofSystem.VerilogRoundRobinNoTimer — Timer-Free Multi-Switch Isolation on Parsed `Core64Clint.verilog`

Composes `PhysProofSoC.Core64PrinterSound.core64Clint_verilog_sound` with the timer-assumption-free
multi-switch round-robin secrecy and equal-progress theorems of `PhysProofSystem.CoreRoundRobinNoTimer`
(and bidirectional A → B starvation defense of `PhysProofSystem.CoreRoundRobinIsolation`) so that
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
  for every well-typed `VRRRomLoaded` pre-reset Verilog state (even if Domain A loops forever) and
  every external `irq_ext` stream `portExt`, Domain B starts executing in U-mode within `jB ≤ 17,964`
  boundaries (`t jB ≤ 1,347,300` cycles).
* **Multi-switch authenticated-IPC pair witness on parsed `Core64Clint.verilog`
  (`verilog_roundRobin_no_timer_ipc_pair_witness`):** witnesses `parseVerilogModule Core64Clint.verilog`
  and instantiates BOTH Domain A and Domain B secrecy theorems across real `A → B → A` and `B → A → B`
  switches on pairs of pre-reset Verilog states differing in one private byte of the unobserved domain
  (`0x11 ≠ 0x22` in Domain B; `0x33 ≠ 0x44` in Domain A), with strict-MAC IPC verified directly on
  the Verilog UART output ports (`vSent = some "IPC_MAC_"`) and DRAM banks (`msg = 42`, `tag = tagOf 42`,
  `regs[10] = 1`).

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
open PhysProofSoC.Verilog
open PhysProofSoC.Core64PrinterSound (clintInputEnv)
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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-! ### 5. End-to-End Multi-Switch Authenticated-IPC Pair Witness on Parsed `Core64Clint.verilog` -/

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
  sorry

end PhysProofSystem.VerilogRoundRobinNoTimer
