import PhysProofOS.RoundRobinUart
import PhysProofSystem.CoreRoundRobinNoTimer

/-!
# PhysProofSystem.CoreRoundRobinUart — The Serial Port (`Core64Clint.sent`) in Circuit-Level Secrecy

Lifts every positive UART secrecy theorem and every concrete UART leak theorem of
`PhysProofOS.RoundRobinUart` directly onto the RTL-level RV64IM+Sv39+PMP+CLINT circuit
`PhysProofSoC.Core64Clint.coreClint` (`RRResetCleanCore`, `ClintSchedule`, `Core64Clint.sent`):

1. **Universal Circuit UART Record Attribution (`core_roundRobin_uart_records_at_user`):** at every
   U-mode instruction boundary `t k` of any `RRResetCleanCore`, `sent (t k) ext c` is the unique
   encoding `encodeUartRecords rs` of pre-halt records `{.ipc, .mac, .rej}`, with `.ipc` projection
   determined solely by the IPC mailbox tag and `.mac`/`.rej` projection empty whenever
   `CoreDomBNoVerifyBefore c ext t k` holds.
2. **Domain B Secrecy INCLUDES `Core64Clint.sent` — Zero Extra Hypotheses
   (`core_roundRobin_B_learns_only_the_mailbox_and_uart_no_timer`,
   `core_roundRobin_B_gets_equally_far_and_learns_only_the_mailbox_and_uart`):** under the exact
   hypotheses of `core_roundRobin_B_learns_only_the_mailbox_no_timer` (resp.
   `core_roundRobin_B_gets_equally_far_and_learns_only_the_mailbox`), `sent (t1 (s1 N)) ext1 c1 =
   sent (t2 (s2 N)) ext2 c2` holds bit-for-bit alongside `CoreRRDomViewEq .B`.
3. **Domain A Secrecy: Unconditional Record Attribution vs. Conditional Raw `sent` Equality
   (`core_roundRobin_A_learns_nothing_uart_records_no_timer`,
   `core_roundRobin_A_learns_nothing_uart_if_B_no_verify_no_timer`):** unconditionally preserves the
   Domain-A `.ipc` projection of `sent`, and separately preserves the full raw `sent` byte stream
   under the explicit `CoreDomBNoVerifyBefore` hypothesis on both circuit runs.
4. **Leak 1 on `Core64Clint` (`core_roundRobin_B_leaks_secret_to_uart`,
   `core_roundRobin_A_learns_nothing_no_timer_uart_false`):** for ANY initial register files
   `r0, r0'` and ANY external interrupt streams `ext1, ext2`, constructs two `RRResetCleanCore`
   circuits differing ONLY in one DRAM byte (`0x80005000`: `0x00` vs `0x01`) such that after a real
   `A → B → A` switch, `CoreRRDomViewEq .A` is bit-for-bit identical while `sent` differs (`[]` vs
   `"REJ_"`), directly refuting adding raw `sent` equality to
   `core_roundRobin_A_learns_nothing_no_timer`.
5. **Leak 2 on `Core64Clint` (`core_roundRobin_A_leaks_secret_to_uart_at_halt`):** for ANY initial
   register files `r0, r0'` and ANY external interrupt streams `ext1, ext2`, constructs two
   `RRResetCleanCore` circuits differing ONLY in one DRAM byte (`0x80003000`: `0x00` vs `0x01`)
   whose IPC mailbox remains empty `(0, SENTINEL_TAG)` at every post-boot boundary forever, both
   entering Domain B with `sent = []`, and both halting by `kH1, kH2 ≤ 50000`, yet for EVERY clock
   cycle `d ≥ t1 kH1` (resp. `d ≥ t2 kH2`), run 1 stays halted with `sent = "OK\n"` while run 2
   stays halted with `sent = []`.

What this does not say:
* **Circuit level vs. printed Verilog & TLB:** theorems hold on the TLB-free Lean circuit
  `Core64Clint.coreClint`; lifting to the parsed Verilog-2005 text `Core64Clint.verilog` (`vSent`
  directly from `"uart_valid"`/`"uart_byte"` ports) is in `PhysProofSystem.VerilogRoundRobinUart`.
* **Timing side channels & fixed public MAC keys:** comparisons are at carried-out instruction
  boundaries (or post-halt cycles), not cycle-level UART arrival timing; `STAGE3_WC_K1`/`K2` are
  fixed public ROM constants; Domain B's positive theorem assumes mailbox agreement at `0..N` and
  applies only while Domain B is running.
-/

namespace PhysProofSystem.CoreRoundRobinUart

open PhysProofISA.Rv64 hiding run
open PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq PhysProofISA.Stage3Clint
open PhysProofOS.Stage3Sv39Ipc PhysProofOS.RoundRobin PhysProofOS.RoundRobinUart
open PhysProofOS.PreemptStrict (inMailbox SENTINEL_TAG textIpc textMac textRej textOk)
open PhysProofOS.Isolation (Dom)
open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R M ramByte)
open PhysProofSoC.Core64Clint
open PhysProofSystem.CorePreemptIsolation (initMem initRegs ClintSchedule schedSamples CoreClintRunning)
open PhysProofSystem.CoreRoundRobinIsolation (RRResetCleanCore CoreRRDomViewEq)
open PhysProofSystem.CoreRoundRobinNoTimer

/-! ### 1. Circuit-Level Quiet-Verify Predicate & Universal UART Attribution -/

/-- Domain B never traps into `SYS_IPC_VERIFY_MAC` (`a7 = 4`) on `coreClint` at any instruction
    boundary `k < bound`. -/
def CoreDomBNoVerifyBefore (c : State RC M) (ext : Nat → BitVec 1) (t : Nat → Nat)
    (bound : Nat) : Prop :=
  ∀ k, k < bound →
    CoreClintRunning .B (run (t k) ext c) →
    (base (run (t (k + 1)) ext c)).reg .priv = PRIV_M →
    (base (run (t (k + 1)) ext c)).reg (.csr .mcause) = CAUSE_ECALL_U →
    (base (run (t (k + 1)) ext c)).mem .regs 17#5 ≠ SYS_IPC_VERIFY_MAC

/-- **Universal pre-halt UART record attribution on `coreClint` (`core_roundRobin_uart_records_at_user`):**
    at any U-mode instruction boundary `t k` of any `RRResetCleanCore`, `sent (t k) ext c` is the
    unique encoding `encodeUartRecords rs` whose `.ipc` projection is determined solely by the IPC
    mailbox tag and whose non-`.ipc` projection is empty whenever `CoreDomBNoVerifyBefore c ext t k`. -/
theorem core_roundRobin_uart_records_at_user {c : State RC M} (h : RRResetCleanCore c)
    {ext : Nat → BitVec 1} {t : Nat → Nat} (S : ClintSchedule c ext t)
    (k : Nat) (d : Dom) (hRun : CoreClintRunning d (run (t k) ext c)) :
    ∃ rs : List RRUartRecord,
      sent (t k) ext c = encodeUartRecords rs ∧
      rs.filter (· == .ipc) =
        (if readU64 (ramByte (base (run (t k) ext c))) STAGE3_IPC_TAG_ADDR = SENTINEL_TAG
         then [] else [.ipc]) ∧
      (CoreDomBNoVerifyBefore c ext t k → rs.filter (· != .ipc) = []) := by
  sorry

/-! ### 2. Positive Circuit-Level UART Secrecy Theorems -/

/-- **Unconditional Domain-A-attributed UART secrecy on `coreClint`
    (`core_roundRobin_A_learns_nothing_uart_records_no_timer`):**
    exact hypotheses of `core_roundRobin_A_learns_nothing_no_timer` (ZERO extra hypothesis on B),
    proving both `CoreRRDomViewEq .A` and identical Domain-A `.ipc` record projections of `sent`. -/
theorem core_roundRobin_A_learns_nothing_uart_records_no_timer {c1 c2 : State RC M}
    (h1 : RRResetCleanCore c1) (h2 : RRResetCleanCore c2)
    (hA : ∀ a, Dom.A.own a = true → ramByte (base c1) a = ramByte (base c2) a)
    {ext1 ext2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (S1 : ClintSchedule c1 ext1 t1) (S2 : ClintSchedule c2 ext2 t2)
    (s1 s2 : Nat → Nat) (N : Nat)
    (hSeq1 : CoreInstructions .A c1 ext1 t1 s1 N)
    (hSeq2 : CoreInstructions .A c2 ext2 t2 s2 N) :
    CoreRRDomViewEq .A (run (t1 (s1 N)) ext1 c1) (run (t2 (s2 N)) ext2 c2) ∧
    ∃ rs1 rs2 : List RRUartRecord,
      sent (t1 (s1 N)) ext1 c1 = encodeUartRecords rs1 ∧
      sent (t2 (s2 N)) ext2 c2 = encodeUartRecords rs2 ∧
      rs1.filter (· == .ipc) = rs2.filter (· == .ipc) := by
  sorry

/-- **Conditional raw `sent` secrecy for Domain A on `coreClint` when Domain B does not invoke
    `SYS_IPC_VERIFY_MAC` (`core_roundRobin_A_learns_nothing_uart_if_B_no_verify_no_timer`).** -/
theorem core_roundRobin_A_learns_nothing_uart_if_B_no_verify_no_timer {c1 c2 : State RC M}
    (h1 : RRResetCleanCore c1) (h2 : RRResetCleanCore c2)
    (hA : ∀ a, Dom.A.own a = true → ramByte (base c1) a = ramByte (base c2) a)
    {ext1 ext2 : Nat → BitVec 1} {t1 t2 : Nat → Nat}
    (S1 : ClintSchedule c1 ext1 t1) (S2 : ClintSchedule c2 ext2 t2)
    (s1 s2 : Nat → Nat) (N : Nat)
    (hSeq1 : CoreInstructions .A c1 ext1 t1 s1 N)
    (hSeq2 : CoreInstructions .A c2 ext2 t2 s2 N)
    (hQ1 : CoreDomBNoVerifyBefore c1 ext1 t1 (s1 N))
    (hQ2 : CoreDomBNoVerifyBefore c2 ext2 t2 (s2 N)) :
    CoreRRDomViewEq .A (run (t1 (s1 N)) ext1 c1) (run (t2 (s2 N)) ext2 c2) ∧
    sent (t1 (s1 N)) ext1 c1 = sent (t2 (s2 N)) ext2 c2 := by
  sorry

/-- **Domain B confidentiality on `coreClint` INCLUDING the entire raw `sent` byte stream, with zero
    extra hypotheses (`core_roundRobin_B_learns_only_the_mailbox_and_uart_no_timer`).** -/
theorem core_roundRobin_B_learns_only_the_mailbox_and_uart_no_timer {c1 c2 : State RC M}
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
    CoreRRDomViewEq .B (run (t1 (s1 N)) ext1 c1) (run (t2 (s2 N)) ext2 c2) ∧
    sent (t1 (s1 N)) ext1 c1 = sent (t2 (s2 N)) ext2 c2 := by
  sorry

/-- **Combined equal-progress + confidentiality + raw `sent` equality for Domain B on `coreClint`
    (`core_roundRobin_B_gets_equally_far_and_learns_only_the_mailbox_and_uart`).** -/
theorem core_roundRobin_B_gets_equally_far_and_learns_only_the_mailbox_and_uart {c1 c2 : State RC M}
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
      CoreRRDomViewEq .B (run (t1 (s1 N)) ext1 c1) (run (t2 (s2 N)) ext2 c2) ∧
      sent (t1 (s1 N)) ext1 c1 = sent (t2 (s2 N)) ext2 c2 := by
  sorry

/-- **Non-vacuity pair witness on `coreClint` (`core_roundRobin_uart_positive_pair_witness`):**
    for ANY initial register files `r0, r0'` and ANY external interrupt streams `ext1, ext2`,
    instantiates BOTH `core_roundRobin_A_learns_nothing_uart_if_B_no_verify_no_timer` (real
    `A → B → A` switch, distinct bytes at `0x80005000`, `CoreDomBNoVerifyBefore`, `sent = textIpc`)
    AND `core_roundRobin_B_learns_only_the_mailbox_and_uart_no_timer` (real `B → A → B` switch,
    distinct bytes at `0x80003000`, matching mailbox `0..M`, `sent = textIpc ++ textMac`). -/
theorem core_roundRobin_uart_positive_pair_witness (r0 r0' : BitVec 5 → BitVec 64)
    (ext1 ext2 : Nat → BitVec 1) :
    (∃ c1 c2 t1 t2 s1 s2 N jB1 jB2,
      RRResetCleanCore c1 ∧ RRResetCleanCore c2 ∧
      ClintSchedule c1 ext1 t1 ∧ ClintSchedule c2 ext2 t2 ∧
      (∀ r, (base c1).mem .regs r = r0 r ∧ (base c2).mem .regs r = r0' r) ∧
      (∀ a, Dom.A.own a = true → ramByte (base c1) a = ramByte (base c2) a) ∧
      ramByte (base c1) 0x80005000#64 ≠ ramByte (base c2) 0x80005000#64 ∧
      1 ≤ N ∧ CoreInstructions .A c1 ext1 t1 s1 N ∧ CoreInstructions .A c2 ext2 t2 s2 N ∧
      CoreDomBNoVerifyBefore c1 ext1 t1 (s1 N) ∧ CoreDomBNoVerifyBefore c2 ext2 t2 (s2 N) ∧
      s1 0 < jB1 ∧ jB1 < s1 N ∧ CoreClintRunning .B (run (t1 jB1) ext1 c1) ∧
      s2 0 < jB2 ∧ jB2 < s2 N ∧ CoreClintRunning .B (run (t2 jB2) ext2 c2) ∧
      sent (t1 (s1 N)) ext1 c1 = textIpc ∧
      sent (t2 (s2 N)) ext2 c2 = textIpc ∧
      CoreRRDomViewEq .A (run (t1 (s1 N)) ext1 c1) (run (t2 (s2 N)) ext2 c2)) ∧
    (∃ c1 c2 t1 t2 s1 s2 M jA1 jA2,
      RRResetCleanCore c1 ∧ RRResetCleanCore c2 ∧
      ClintSchedule c1 ext1 t1 ∧ ClintSchedule c2 ext2 t2 ∧
      (∀ r, (base c1).mem .regs r = r0 r ∧ (base c2).mem .regs r = r0' r) ∧
      (∀ a, Dom.B.own a = true → ramByte (base c1) a = ramByte (base c2) a) ∧
      ramByte (base c1) 0x80003000#64 ≠ ramByte (base c2) 0x80003000#64 ∧
      1 ≤ M ∧ CoreInstructions .B c1 ext1 t1 s1 M ∧ CoreInstructions .B c2 ext2 t2 s2 M ∧
      (∀ i, i ≤ M → ∀ a, inMailbox a = true →
        ramByte (base (run (t1 (s1 i)) ext1 c1)) a =
        ramByte (base (run (t2 (s2 i)) ext2 c2)) a) ∧
      s1 0 < jA1 ∧ jA1 < s1 M ∧ CoreClintRunning .A (run (t1 jA1) ext1 c1) ∧
      s2 0 < jA2 ∧ jA2 < s2 M ∧ CoreClintRunning .A (run (t2 jA2) ext2 c2) ∧
      sent (t1 (s1 M)) ext1 c1 = textIpc ++ textMac ∧
      sent (t2 (s2 M)) ext2 c2 = textIpc ++ textMac ∧
      CoreRRDomViewEq .B (run (t1 (s1 M)) ext1 c1) (run (t2 (s2 M)) ext2 c2)) := by
  sorry

/-! ### 3. Circuit-Level UART Leak Theorems -/

/-- **Leak 1 on `coreClint` (`core_roundRobin_B_leaks_secret_to_uart`):**
    for ANY initial register files `r0, r0'` and ANY external interrupt streams `ext1, ext2`,
    constructs two `RRResetCleanCore` circuits whose DRAM agrees everywhere outside `0x80005000`
    (`0x00` vs `0x01`) such that after a real `A → B → A` switch in both runs, `CoreRRDomViewEq .A`
    is bit-for-bit identical at `(t1 (s1 N), t2 (s2 N))` while `sent` differs (`[]` vs `"REJ_"`). -/
theorem core_roundRobin_B_leaks_secret_to_uart (r0 r0' : BitVec 5 → BitVec 64)
    (ext1 ext2 : Nat → BitVec 1) :
    ∃ c1 c2 t1 t2 s1 s2 N jB1 jB2,
      RRResetCleanCore c1 ∧ RRResetCleanCore c2 ∧
      ClintSchedule c1 ext1 t1 ∧ ClintSchedule c2 ext2 t2 ∧
      (∀ r, (base c1).mem .regs r = r0 r ∧ (base c2).mem .regs r = r0' r) ∧
      (∀ a, inDram a = true → a ≠ 0x80005000#64 → ramByte (base c1) a = ramByte (base c2) a) ∧
      ramByte (base c1) 0x80005000#64 = 0x00#8 ∧ ramByte (base c2) 0x80005000#64 = 0x01#8 ∧
      1 ≤ N ∧ CoreInstructions .A c1 ext1 t1 s1 N ∧ CoreInstructions .A c2 ext2 t2 s2 N ∧
      s1 0 < jB1 ∧ jB1 < s1 N ∧ CoreClintRunning .B (run (t1 jB1) ext1 c1) ∧
      s2 0 < jB2 ∧ jB2 < s2 N ∧ CoreClintRunning .B (run (t2 jB2) ext2 c2) ∧
      CoreRRDomViewEq .A (run (t1 (s1 N)) ext1 c1) (run (t2 (s2 N)) ext2 c2) ∧
      sent (t1 (s1 N)) ext1 c1 = [] ∧
      sent (t2 (s2 N)) ext2 c2 = textRej ∧
      sent (t1 (s1 N)) ext1 c1 ≠ sent (t2 (s2 N)) ext2 c2 := by
  sorry

/-- **Direct refutation of adding raw `sent` equality to `core_roundRobin_A_learns_nothing_no_timer`
    (`core_roundRobin_A_learns_nothing_no_timer_uart_false`).** -/
theorem core_roundRobin_A_learns_nothing_no_timer_uart_false :
    ¬ (∀ (c1 c2 : State RC M),
        RRResetCleanCore c1 → RRResetCleanCore c2 →
        (∀ a, Dom.A.own a = true → ramByte (base c1) a = ramByte (base c2) a) →
        ∀ (ext : Nat → BitVec 1) (t1 t2 : Nat → Nat),
          ClintSchedule c1 ext t1 → ClintSchedule c2 ext t2 →
          ∀ (s1 s2 : Nat → Nat) (N : Nat),
            CoreInstructions .A c1 ext t1 s1 N →
            CoreInstructions .A c2 ext t2 s2 N →
            sent (t1 (s1 N)) ext c1 = sent (t2 (s2 N)) ext c2) := by
  sorry

/-- **Leak 2 on `coreClint` (`core_roundRobin_A_leaks_secret_to_uart_at_halt`):**
    for ANY initial register files `r0, r0'` and ANY external interrupt streams `ext1, ext2`,
    constructs two `RRResetCleanCore` circuits whose DRAM agrees everywhere outside `0x80003000`
    (`0x00` vs `0x01`), whose IPC mailbox stays empty `(0, SENTINEL_TAG)` at every post-boot
    boundary forever, both entering Domain B with `sent = []`, and both halting by `kH1, kH2 ≤ 50000`,
    yet for EVERY subsequent clock cycle `d ≥ t1 kH1` (resp. `d ≥ t2 kH2`), run 1 stays halted with
    `sent = textOk` (`"OK\n"`) while run 2 stays halted with `sent = []`. -/
theorem core_roundRobin_A_leaks_secret_to_uart_at_halt (r0 r0' : BitVec 5 → BitVec 64)
    (ext1 ext2 : Nat → BitVec 1) :
    ∃ c1 c2 t1 t2 jB1 jB2 kH1 kH2,
      RRResetCleanCore c1 ∧ RRResetCleanCore c2 ∧
      ClintSchedule c1 ext1 t1 ∧ ClintSchedule c2 ext2 t2 ∧
      (∀ r, (base c1).mem .regs r = r0 r ∧ (base c2).mem .regs r = r0' r) ∧
      (∀ a, inDram a = true → a ≠ 0x80003000#64 → ramByte (base c1) a = ramByte (base c2) a) ∧
      ramByte (base c1) 0x80003000#64 = 0x00#8 ∧ ramByte (base c2) 0x80003000#64 = 0x01#8 ∧
      RR_BOOT_STEPS < jB1 ∧ jB1 < kH1 ∧ kH1 ≤ 50000 ∧
      RR_BOOT_STEPS < jB2 ∧ jB2 < kH2 ∧ kH2 ≤ 50000 ∧
      CoreClintRunning .B (run (t1 jB1) ext1 c1) ∧
      CoreClintRunning .B (run (t2 jB2) ext2 c2) ∧
      sent (t1 jB1) ext1 c1 = [] ∧
      sent (t2 jB2) ext2 c2 = [] ∧
      (∀ k, RR_BOOT_STEPS ≤ k →
        readU64 (ramByte (base (run (t1 k) ext1 c1))) STAGE3_IPC_MSG_ADDR = 0#64 ∧
        readU64 (ramByte (base (run (t1 k) ext1 c1))) STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧
        readU64 (ramByte (base (run (t2 k) ext2 c2))) STAGE3_IPC_MSG_ADDR = 0#64 ∧
        readU64 (ramByte (base (run (t2 k) ext2 c2))) STAGE3_IPC_TAG_ADDR = SENTINEL_TAG) ∧
      (∀ d, t1 kH1 ≤ d →
        (base (run d ext1 c1)).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
        sent d ext1 c1 = textOk) ∧
      (∀ d, t2 kH2 ≤ d →
        (base (run d ext2 c2)).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
        sent d ext2 c2 = []) ∧
      sent (t1 kH1) ext1 c1 ≠ sent (t2 kH2) ext2 c2 := by
  sorry

end PhysProofSystem.CoreRoundRobinUart
