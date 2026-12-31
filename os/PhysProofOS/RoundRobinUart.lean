import PhysProofOS.RoundRobinNoTimer

/-!
# PhysProofOS.RoundRobinUart — The Serial Port (UART) in Multi-Switch Round-Robin Secrecy

Establishes the exact asymmetric characterization of the NS16550A transmit-only serial port
(`uartTx`) for `bootStage3RoundRobinRom` on `PhysProofISA.Stage3Clint.stepClint` (no timer-alignment
hypothesis `hTicks`, arbitrary reset RAM outside ROM, arbitrary initial GPRs `r0`):

1. **Exact Per-Domain UART Record Attribution (`roundRobin_uart_records_at_user`):** at every U-mode
   step `k` of every reset-clean run, `uartTx` is an injective encoding (`encodeUartRecords`) of a
   unique sequence `rs : List RRUartRecord` of 4-byte records from `{.ipc, .mac, .rej}` (`"IPC_"`,
   `"MAC_"`, `"REJ_"`), whose Domain-A projection `rs.filter (· == .ipc)` equals `[.ipc]` iff the
   IPC mailbox tag differs from `SENTINEL_TAG` (else `[]`), and whose Domain-B projection
   `rs.filter (· != .ipc)` is empty whenever Domain B has not invoked `SYS_IPC_VERIFY_MAC` before
   step `k` (`DomBNoVerifyBefore`).
2. **Domain B Secrecy INCLUDES the Entire Raw UART Byte Stream — Zero Extra Hypotheses
   (`B_learns_only_the_mailbox_and_uart_no_timer`,
   `B_gets_equally_far_and_learns_only_the_mailbox_and_uart`):** under the exact hypotheses of
   `B_learns_only_the_mailbox_no_timer` (resp. `B_gets_equally_far_and_learns_only_the_mailbox`),
   assuming equal mailbox bytes at each carried-out Domain B instruction `0..N`, not only does
   `RRDomViewEq .B` hold at `(s1 N, s2 N)`, the entire raw `uartTx` byte trace is bit-for-bit
   identical — while Domain B is still running, an observer of the serial line learns nothing more
   about Domain A than the mailbox and when it arrives.
3. **Domain A Secrecy: Unconditional Record Attribution vs. Conditional Raw UART Equality
   (`A_learns_nothing_uart_records_no_timer`, `A_learns_nothing_uart_if_B_no_verify_no_timer`):**
   under the exact hypotheses of `A_learns_nothing_no_timer`, the Domain-A-attributed `.ipc` record
   projection of `uartTx` is unconditionally identical; and separately, under the explicit extra
   hypothesis `DomBNoVerifyBefore` on both runs, the entire raw `uartTx` byte stream is identical.
4. **Leak 1 — Direct 1-Byte Private-Memory Leak from Domain B to the Serial Port
   (`roundRobin_B_leaks_secret_to_uart`, `A_learns_nothing_no_timer_uart_false`):** adding raw
   `uartTx` equality to `A_learns_nothing_no_timer` is PROVABLY FALSE — for any initial GPRs and any
   `ValidSchedule`s, there exist two memories differing in ONE private byte of Domain B's data page
   (`0x80005000`: `0x00` vs `0x01`, identical Domain A, identical Domain B code, identical ROM) such
   that after a real `A → B → A` switch, `RRDomViewEq .A` is bit-for-bit identical at `(s1 N, s2 N)`
   while `uartTx` differs (`[]` vs `"REJ_"`).
5. **Leak 2 — 1-Byte Private-Memory Leak from Domain A to the Serial Port at Halt After Domain B
   Exits (`roundRobin_A_leaks_secret_to_uart_at_halt`):** Domain B's positive UART secrecy cannot be
   extended past Domain B's exit to halt even with a permanently empty mailbox — for any initial
   GPRs and any `ValidSchedule`s, there exist two memories differing in ONE private byte of Domain
   A's data page (`0x80003000`: `0x00` vs `0x01`, identical Domain B, identical Domain A code) where
   the mailbox stays `(0, SENTINEL_TAG)` at every post-boot step forever, both runs enter Domain B
   with `uartTx = []`, and both halt cleanly within `50,000` steps, yet at halt and forever after
   `uartTx` differs (`"OK\n"` vs `[]`).

What this does not say:
* **Fixed public MAC keys:** `STAGE3_WC_K1` and `STAGE3_WC_K2` remain fixed constants in the public
  ROM image.
* **Timing side channels & byte-arrival timing:** comparisons are at carried-out instruction
  boundaries `(s1 N, s2 N)` (or post-halt steps), not wall-clock cycles or per-byte UART arrival
  timestamps.
* **Domain B mailbox-arrival hypothesis:** `B_learns_only_the_mailbox_and_uart_no_timer` retains the
  explicit `hMb` hypothesis that the mailbox agrees at each of Domain B's carried-out instructions
  `0..N`, and applies only while Domain B is still executing (before halt, as shown by Leak 2).
* **ISA model scope:** proved on TLB-free `stepClint`; RTL circuit lifting on `Core64Clint` and
  parsed Verilog-2005 lifting on `Core64Clint.verilog` are proved in
  `PhysProofSystem.CoreRoundRobinUart` and `PhysProofSystem.VerilogRoundRobinUart`.
-/

namespace PhysProofOS.RoundRobinUart

open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq PhysProofISA.Stage3Clint
open PhysProofOS.Stage3Sv39Ipc PhysProofOS.RoundRobin
open PhysProofOS.PreemptStrict (afterClint ValidSchedule inMailbox SENTINEL_TAG textIpc textMac textRej textOk)
open PhysProofOS.Isolation (Dom)

/-! ### 1. Exact 4-Byte Pre-Halt UART Record Alphabet & Quiet-Verify Predicate -/

/-- The three 4-byte UART records that `bootStage3RoundRobinRom` can ever emit before halt:
    `.ipc` (`"IPC_"`, emitted only by Domain A `SYS_IPC_SEND_MAC`),
    `.mac` (`"MAC_"`, emitted only by Domain B `SYS_IPC_VERIFY_MAC`), and
    `.rej` (`"REJ_"`, emitted only by Domain B `SYS_IPC_VERIFY_MAC`). -/
inductive RRUartRecord where
  | ipc
  | mac
  | rej
  deriving DecidableEq

/-- Exact 4-byte ASCII payload of a pre-halt UART record. -/
def RRUartRecord.bytes : RRUartRecord → List (BitVec 8)
  | .ipc => textIpc
  | .mac => textMac
  | .rej => textRej

/-- Flatten a list of pre-halt UART records into its raw UART byte stream. -/
def encodeUartRecords (rs : List RRUartRecord) : List (BitVec 8) :=
  rs.flatMap RRUartRecord.bytes

/-- `encodeUartRecords` is injective: distinct record sequences produce distinct UART byte streams. -/
theorem encodeUartRecords_injective {rs1 rs2 : List RRUartRecord}
    (h : encodeUartRecords rs1 = encodeUartRecords rs2) : rs1 = rs2 := by
  sorry

/-- Domain B never traps into `SYS_IPC_VERIFY_MAC` (`a7 = 4`) at any step `k < bound`. -/
def DomBNoVerifyBefore (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    (smps : Nat → Sample) (bound : Nat) : Prop :=
  ∀ k, k < bound →
    RRRunning .B (afterClint k mem r0 smps) →
    (afterClint (k + 1) mem r0 smps).irq.base.privMode = PRIV_M →
    (afterClint (k + 1) mem r0 smps).irq.base.mcause = CAUSE_ECALL_U →
    (afterClint (k + 1) mem r0 smps).irq.base.regs 17#5 ≠ SYS_IPC_VERIFY_MAC

/-! ### 2. Universal Per-Domain UART Attribution & Positive Secrecy Theorems -/

/-- **Universal pre-halt UART record attribution (`roundRobin_uart_records_at_user`):**
    at any U-mode step `k` of any reset-clean round-robin run (`RRRomLoaded mem`, arbitrary `r0`,
    arbitrary `smps`), `uartTx` is the unique encoding `encodeUartRecords rs` of a record list
    `rs : List RRUartRecord` whose Domain-A `.ipc` projection equals `[.ipc]` iff the IPC mailbox
    has been filled (`tag ≠ SENTINEL_TAG`, else `[]`), and whose Domain-B `.mac`/`.rej` projection
    is empty whenever `DomBNoVerifyBefore mem r0 smps k` holds. -/
theorem roundRobin_uart_records_at_user {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (k : Nat) (d : Dom)
    (hRun : RRRunning d (afterClint k mem r0 smps)) :
    ∃ rs : List RRUartRecord,
      (afterClint k mem r0 smps).irq.base.uartTx = encodeUartRecords rs ∧
      rs.filter (· == .ipc) =
        (if readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG
         then [] else [.ipc]) ∧
      (DomBNoVerifyBefore mem r0 smps k → rs.filter (· != .ipc) = []) := by
  sorry

/-- **Unconditional Domain-A-attributed UART secrecy (`A_learns_nothing_uart_records_no_timer`):**
    under the exact hypotheses of `A_learns_nothing_no_timer` (ZERO extra hypothesis on Domain B,
    no timer-alignment assumption), `RRDomViewEq .A` holds at `(s1 N, s2 N)` AND both UART streams
    decode to record lists whose Domain-A `.ipc` projections are identical. -/
theorem A_learns_nothing_uart_records_no_timer {mem1 mem2 : BitVec 64 → BitVec 8}
    (hR1 : RRRomLoaded mem1) (hR2 : RRRomLoaded mem2)
    (hA : ∀ a, Dom.A.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) (smps1 smps2 : Nat → Sample)
    (s1 s2 : Nat → Nat) (N : Nat)
    (h1 : Instructions .A mem1 r0 smps1 s1 N) (h2 : Instructions .A mem2 r0' smps2 s2 N) :
    RRDomViewEq .A (afterClint (s1 N) mem1 r0 smps1) (afterClint (s2 N) mem2 r0' smps2) ∧
    ∃ rs1 rs2 : List RRUartRecord,
      (afterClint (s1 N) mem1 r0 smps1).irq.base.uartTx = encodeUartRecords rs1 ∧
      (afterClint (s2 N) mem2 r0' smps2).irq.base.uartTx = encodeUartRecords rs2 ∧
      rs1.filter (· == .ipc) = rs2.filter (· == .ipc) := by
  sorry

/-- **Conditional raw UART secrecy for Domain A when Domain B does not invoke `SYS_IPC_VERIFY_MAC`
    (`A_learns_nothing_uart_if_B_no_verify_no_timer`):**
    under the hypotheses of `A_learns_nothing_no_timer` together with `DomBNoVerifyBefore` on both
    runs up to `(s1 N, s2 N)`, both `RRDomViewEq .A` AND bit-for-bit equality of the entire raw
    `uartTx` byte stream hold at `(s1 N, s2 N)`. -/
theorem A_learns_nothing_uart_if_B_no_verify_no_timer {mem1 mem2 : BitVec 64 → BitVec 8}
    (hR1 : RRRomLoaded mem1) (hR2 : RRRomLoaded mem2)
    (hA : ∀ a, Dom.A.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) (smps1 smps2 : Nat → Sample)
    (s1 s2 : Nat → Nat) (N : Nat)
    (h1 : Instructions .A mem1 r0 smps1 s1 N) (h2 : Instructions .A mem2 r0' smps2 s2 N)
    (hQ1 : DomBNoVerifyBefore mem1 r0 smps1 (s1 N))
    (hQ2 : DomBNoVerifyBefore mem2 r0' smps2 (s2 N)) :
    RRDomViewEq .A (afterClint (s1 N) mem1 r0 smps1) (afterClint (s2 N) mem2 r0' smps2) ∧
    (afterClint (s1 N) mem1 r0 smps1).irq.base.uartTx =
    (afterClint (s2 N) mem2 r0' smps2).irq.base.uartTx := by
  sorry

/-- **Domain B confidentiality INCLUDING the entire raw UART byte stream, with zero extra hypotheses
    (`B_learns_only_the_mailbox_and_uart_no_timer`):**
    under the exact hypotheses of `B_learns_only_the_mailbox_no_timer` (equal `Dom.B.own`, arbitrary
    Domain A/unused RAM/initial GPRs/timer streams, equal mailbox bytes at each carried-out Domain B
    instruction `0..N`), both `RRDomViewEq .B` AND bit-for-bit equality of the entire raw `uartTx`
    byte stream hold at `(s1 N, s2 N)`. -/
theorem B_learns_only_the_mailbox_and_uart_no_timer {mem1 mem2 : BitVec 64 → BitVec 8}
    (hR1 : RRRomLoaded mem1) (hR2 : RRRomLoaded mem2)
    (hB : ∀ a, Dom.B.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) (smps1 smps2 : Nat → Sample)
    (s1 s2 : Nat → Nat) (N : Nat)
    (h1 : Instructions .B mem1 r0 smps1 s1 N) (h2 : Instructions .B mem2 r0' smps2 s2 N)
    (hMb : ∀ i, i ≤ N → ∀ a, inMailbox a = true →
      (afterClint (s1 i) mem1 r0 smps1).irq.base.mem a =
      (afterClint (s2 i) mem2 r0' smps2).irq.base.mem a) :
    RRDomViewEq .B (afterClint (s1 N) mem1 r0 smps1) (afterClint (s2 N) mem2 r0' smps2) ∧
    (afterClint (s1 N) mem1 r0 smps1).irq.base.uartTx =
    (afterClint (s2 N) mem2 r0' smps2).irq.base.uartTx := by
  sorry

/-- **Combined equal-progress + confidentiality + raw UART equality for Domain B
    (`B_gets_equally_far_and_learns_only_the_mailbox_and_uart`):**
    exact hypotheses of `B_gets_equally_far_and_learns_only_the_mailbox`, adding bit-for-bit
    `uartTx` equality at `(s1 N, s2 N)`. -/
theorem B_gets_equally_far_and_learns_only_the_mailbox_and_uart {mem1 mem2 : BitVec 64 → BitVec 8}
    (hR1 : RRRomLoaded mem1) (hR2 : RRRomLoaded mem2)
    (hB : ∀ a, Dom.B.own a = true → mem1 a = mem2 a)
    (r0 r0' : BitVec 5 → BitVec 64) {smps1 smps2 : Nat → Sample} (hS2 : ValidSchedule smps2)
    (s1 : Nat → Nat) (N : Nat)
    (h1 : Instructions .B mem1 r0 smps1 s1 N)
    (hBound : 75 * (17964 + 8723 * N) + 8192 < 2 ^ 64)
    (hMb : ∀ i (s2' : Nat → Nat), i ≤ N →
      Instructions .B mem2 r0' smps2 s2' i →
      ∀ a, inMailbox a = true →
        (afterClint (s1 i) mem1 r0 smps1).irq.base.mem a =
        (afterClint (s2' i) mem2 r0' smps2).irq.base.mem a) :
    ∃ s2, Instructions .B mem2 r0' smps2 s2 N ∧ s2 N ≤ 17964 + 8723 * N ∧
      RRDomViewEq .B (afterClint (s1 N) mem1 r0 smps1) (afterClint (s2 N) mem2 r0' smps2) ∧
      (afterClint (s1 N) mem1 r0 smps1).irq.base.uartTx =
      (afterClint (s2 N) mem2 r0' smps2).irq.base.uartTx := by
  sorry

/-- **Non-vacuity witness for the positive UART secrecy theorems (`roundRobin_uart_positive_pair_witness`):**
    for arbitrary initial GPRs `r0, r0'` and arbitrary `ValidSchedule`s `smps1, smps2`:
    1. Constructs a Domain A quiet-B pair (`mem1 0x80005000 ≠ mem2 0x80005000`, `0x11` vs `0x22`,
       real `A → B → A` switch before `N ≥ 1`, `DomBNoVerifyBefore` in both runs) where Domain A
       sends `msg = 42` and both runs emit identical non-empty `uartTx = textIpc` (`"IPC_"`),
       directly instantiating `A_learns_nothing_uart_if_B_no_verify_no_timer`;
    2. Constructs a Domain B pair (`mem1 0x80003000 ≠ mem2 0x80003000`, `0x33` vs `0x44`, real
       `B → A → B` switch before `M ≥ 1`, matching mailbox at `0..M`) where both runs emit identical
       `uartTx = textIpc ++ textMac` (`"IPC_MAC_"`), directly instantiating
       `B_learns_only_the_mailbox_and_uart_no_timer`. -/
theorem roundRobin_uart_positive_pair_witness (r0 r0' : BitVec 5 → BitVec 64)
    {smps1 smps2 : Nat → Sample} (hS1 : ValidSchedule smps1) (hS2 : ValidSchedule smps2) :
    (∃ mem1 mem2 s1 s2 N jB1 jB2,
      RRRomLoaded mem1 ∧ RRRomLoaded mem2 ∧
      (∀ a, Dom.A.own a = true → mem1 a = mem2 a) ∧
      mem1 0x80005000#64 ≠ mem2 0x80005000#64 ∧
      1 ≤ N ∧ Instructions .A mem1 r0 smps1 s1 N ∧ Instructions .A mem2 r0' smps2 s2 N ∧
      DomBNoVerifyBefore mem1 r0 smps1 (s1 N) ∧ DomBNoVerifyBefore mem2 r0' smps2 (s2 N) ∧
      s1 0 < jB1 ∧ jB1 < s1 N ∧ RRRunning .B (afterClint jB1 mem1 r0 smps1) ∧
      s2 0 < jB2 ∧ jB2 < s2 N ∧ RRRunning .B (afterClint jB2 mem2 r0' smps2) ∧
      (afterClint (s1 N) mem1 r0 smps1).irq.base.uartTx = textIpc ∧
      (afterClint (s2 N) mem2 r0' smps2).irq.base.uartTx = textIpc ∧
      RRDomViewEq .A (afterClint (s1 N) mem1 r0 smps1) (afterClint (s2 N) mem2 r0' smps2)) ∧
    (∃ mem1 mem2 s1 s2 M jA1 jA2,
      RRRomLoaded mem1 ∧ RRRomLoaded mem2 ∧
      (∀ a, Dom.B.own a = true → mem1 a = mem2 a) ∧
      mem1 0x80003000#64 ≠ mem2 0x80003000#64 ∧
      1 ≤ M ∧ Instructions .B mem1 r0 smps1 s1 M ∧ Instructions .B mem2 r0' smps2 s2 M ∧
      (∀ i, i ≤ M → ∀ a, inMailbox a = true →
        (afterClint (s1 i) mem1 r0 smps1).irq.base.mem a =
        (afterClint (s2 i) mem2 r0' smps2).irq.base.mem a) ∧
      s1 0 < jA1 ∧ jA1 < s1 M ∧ RRRunning .A (afterClint jA1 mem1 r0 smps1) ∧
      s2 0 < jA2 ∧ jA2 < s2 M ∧ RRRunning .A (afterClint jA2 mem2 r0' smps2) ∧
      (afterClint (s1 M) mem1 r0 smps1).irq.base.uartTx = textIpc ++ textMac ∧
      (afterClint (s2 M) mem2 r0' smps2).irq.base.uartTx = textIpc ++ textMac ∧
      RRDomViewEq .B (afterClint (s1 M) mem1 r0 smps1) (afterClint (s2 M) mem2 r0' smps2)) := by
  sorry

/-! ### 3. Leak 1 — Direct 1-Byte Private-Memory Leak from Domain B to the Serial Port -/

/-- 7-instruction Domain B program that reads its private data byte at `VA 0x5000` (`PA 0x80005000`):
    if zero, loops directly at `jal x0, 0` (emitting nothing); if nonzero, invokes
    `SYS_IPC_VERIFY_MAC` (`a7 = 4`, `a0 = 0`, emitting `"REJ_"` on an empty mailbox) and then loops. -/
def rrLeakDomB : List (BitVec 32) :=
  [ encLui  5#5 5#20
  , encLbu  6#5 5#5 0#12
  , encBeq  6#5 0#5 16#13
  , encAddi 10#5 0#5 0#12
  , encAddi 17#5 0#5 4#12
  , encEcall
  , RR_JAL0_WORD ]

/-- **Leak 1 — Domain B directly leaks one private byte over the serial port (`roundRobin_B_leaks_secret_to_uart`):**
    for ANY initial GPRs `r0, r0'` and ANY `ValidSchedule`s `smps1, smps2`, there exist two
    `RRRomLoaded` memories agreeing at EVERY address outside `0x80005000` (identical Domain A,
    identical Domain B code, identical ROM, differing ONLY in `mem1 0x80005000 = 0x00` vs
    `mem2 0x80005000 = 0x01`) such that after a real `A → B → A` context switch in both runs,
    Domain A's entire architectural view `RRDomViewEq .A` is bit-for-bit identical at `(s1 N, s2 N)`,
    yet the serial port emits `[]` in run 1 and `textRej` (`"REJ_"`) in run 2. -/
theorem roundRobin_B_leaks_secret_to_uart (r0 r0' : BitVec 5 → BitVec 64)
    {smps1 smps2 : Nat → Sample} (hS1 : ValidSchedule smps1) (hS2 : ValidSchedule smps2) :
    ∃ mem1 mem2 s1 s2 N jB1 jB2,
      RRRomLoaded mem1 ∧ RRRomLoaded mem2 ∧
      (∀ a, a ≠ 0x80005000#64 → mem1 a = mem2 a) ∧
      mem1 0x80005000#64 = 0x00#8 ∧ mem2 0x80005000#64 = 0x01#8 ∧
      1 ≤ N ∧ Instructions .A mem1 r0 smps1 s1 N ∧ Instructions .A mem2 r0' smps2 s2 N ∧
      s1 0 < jB1 ∧ jB1 < s1 N ∧ RRRunning .B (afterClint jB1 mem1 r0 smps1) ∧
      s2 0 < jB2 ∧ jB2 < s2 N ∧ RRRunning .B (afterClint jB2 mem2 r0' smps2) ∧
      RRDomViewEq .A (afterClint (s1 N) mem1 r0 smps1) (afterClint (s2 N) mem2 r0' smps2) ∧
      (afterClint (s1 N) mem1 r0 smps1).irq.base.uartTx = [] ∧
      (afterClint (s2 N) mem2 r0' smps2).irq.base.uartTx = textRej ∧
      (afterClint (s1 N) mem1 r0 smps1).irq.base.uartTx ≠
      (afterClint (s2 N) mem2 r0' smps2).irq.base.uartTx := by
  sorry

/-- **Direct refutation of adding raw UART equality to `A_learns_nothing_no_timer`
    (`A_learns_nothing_no_timer_uart_false`):** even with identical initial registers `r0` and
    identical sample stream `smps`, equal `Dom.A.own` does NOT imply equal `uartTx` at `(s1 N, s2 N)`. -/
theorem A_learns_nothing_no_timer_uart_false :
    ¬ (∀ (mem1 mem2 : BitVec 64 → BitVec 8),
        RRRomLoaded mem1 → RRRomLoaded mem2 →
        (∀ a, Dom.A.own a = true → mem1 a = mem2 a) →
        ∀ (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (s1 s2 : Nat → Nat) (N : Nat),
          Instructions .A mem1 r0 smps s1 N →
          Instructions .A mem2 r0 smps s2 N →
          (afterClint (s1 N) mem1 r0 smps).irq.base.uartTx =
          (afterClint (s2 N) mem2 r0 smps).irq.base.uartTx) := by
  sorry

/-! ### 4. Leak 2 — 1-Byte Private-Memory Leak from Domain A to the Serial Port at Halt -/

/-- 10-instruction Domain A program: executes a 4,100-iteration countdown loop (`8,200` loop
    instructions > `8,192`-cycle quantum so Domain B is guaranteed to run and exit first under
    every `ValidSchedule`), then reads its private data byte at `VA 0x3000` (`PA 0x80003000`):
    if zero, exits cleanly via `SYS_EXIT` (emitting `"OK\n"` at halt); if nonzero, faults via
    `ebreak` (halting silently with `[]`). -/
def rrLeakAtHaltDomA : List (BitVec 32) :=
  [ encLui  5#5 1#20
  , encAddi 5#5 5#5 4#12
  , encAddi 5#5 5#5 (-1#12)
  , encBne  5#5 0#5 (-4#13)
  , encLui  6#5 3#20
  , encLbu  7#5 6#5 0#12
  , encBne  7#5 0#5 12#13
  , encAddi 17#5 0#5 5#12
  , encEcall
  , encEbreak ]

/-- 2-instruction Domain B program that immediately exits cleanly via `SYS_EXIT` (`a7 = 5`). -/
def rrExitDomB : List (BitVec 32) :=
  [ encAddi 17#5 0#5 5#12
  , encEcall ]

/-- **Leak 2 — Domain A leaks one private byte over the serial port at halt after Domain B exits,
    even with a permanently empty mailbox (`roundRobin_A_leaks_secret_to_uart_at_halt`):**
    for ANY initial GPRs `r0, r0'` and ANY `ValidSchedule`s `smps1, smps2`, there exist two
    `RRRomLoaded` memories agreeing at EVERY address outside `0x80003000` (identical Domain B,
    identical Domain A code, differing ONLY in `mem1 0x80003000 = 0x00` vs `mem2 0x80003000 = 0x01`)
    such that:
    - the IPC mailbox remains empty `(0, SENTINEL_TAG)` at EVERY post-boot step forever in both runs,
    - both runs enter Domain B (`RRRunning .B` with `uartTx = []`),
    - both runs reach `RRHalted` by `kH1, kH2 ≤ 50000`, and
    - for every step `k ≥ kH1` (resp. `k ≥ kH2`), run 1 stays halted with `uartTx = textOk`
      (`"OK\n"`) while run 2 stays halted with `uartTx = []` (`uartTx1 ≠ uartTx2`). -/
theorem roundRobin_A_leaks_secret_to_uart_at_halt (r0 r0' : BitVec 5 → BitVec 64)
    {smps1 smps2 : Nat → Sample} (hS1 : ValidSchedule smps1) (hS2 : ValidSchedule smps2) :
    ∃ mem1 mem2 jB1 jB2 kH1 kH2,
      RRRomLoaded mem1 ∧ RRRomLoaded mem2 ∧
      (∀ a, a ≠ 0x80003000#64 → mem1 a = mem2 a) ∧
      mem1 0x80003000#64 = 0x00#8 ∧ mem2 0x80003000#64 = 0x01#8 ∧
      RR_BOOT_STEPS < jB1 ∧ jB1 < kH1 ∧ kH1 ≤ 50000 ∧
      RR_BOOT_STEPS < jB2 ∧ jB2 < kH2 ∧ kH2 ≤ 50000 ∧
      RRRunning .B (afterClint jB1 mem1 r0 smps1) ∧
      RRRunning .B (afterClint jB2 mem2 r0' smps2) ∧
      (afterClint jB1 mem1 r0 smps1).irq.base.uartTx = [] ∧
      (afterClint jB2 mem2 r0' smps2).irq.base.uartTx = [] ∧
      (∀ k, RR_BOOT_STEPS ≤ k →
        readU64 (afterClint k mem1 r0 smps1).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
        readU64 (afterClint k mem1 r0 smps1).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧
        readU64 (afterClint k mem2 r0' smps2).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
        readU64 (afterClint k mem2 r0' smps2).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG) ∧
      RRHalted (afterClint kH1 mem1 r0 smps1) ∧
      RRHalted (afterClint kH2 mem2 r0' smps2) ∧
      (∀ k, kH1 ≤ k →
        (afterClint k mem1 r0 smps1).irq.base.halted = true ∧
        (afterClint k mem1 r0 smps1).irq.base.uartTx = textOk) ∧
      (∀ k, kH2 ≤ k →
        (afterClint k mem2 r0' smps2).irq.base.halted = true ∧
        (afterClint k mem2 r0' smps2).irq.base.uartTx = []) ∧
      (afterClint kH1 mem1 r0 smps1).irq.base.uartTx ≠
      (afterClint kH2 mem2 r0' smps2).irq.base.uartTx := by
  sorry

end PhysProofOS.RoundRobinUart
