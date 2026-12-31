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
  induction rs1 generalizing rs2 with
  | nil =>
    cases rs2 with
    | nil => rfl
    | cons r rs => cases r <;> simp [encodeUartRecords, RRUartRecord.bytes, textIpc, textMac, textRej] at h
  | cons r1 rs1 ih =>
    cases rs2 with
    | nil => cases r1 <;> simp [encodeUartRecords, RRUartRecord.bytes, textIpc, textMac, textRej] at h
    | cons r2 rs2 =>
      cases r1 <;> cases r2 <;>
        simp only [encodeUartRecords, List.flatMap_cons, RRUartRecord.bytes, textIpc, textMac, textRej,
          List.cons_append, List.nil_append, List.cons.injEq] at h
      all_goals try exact absurd h.1 (by decide)
      all_goals exact congrArg (List.cons _) (ih h.2.2.2.2)

/-- Domain B never traps into `SYS_IPC_VERIFY_MAC` (`a7 = 4`) at any step `k < bound`. -/
def DomBNoVerifyBefore (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    (smps : Nat → Sample) (bound : Nat) : Prop :=
  ∀ k, k < bound →
    RRRunning .B (afterClint k mem r0 smps) →
    (afterClint (k + 1) mem r0 smps).irq.base.privMode = PRIV_M →
    (afterClint (k + 1) mem r0 smps).irq.base.mcause = CAUSE_ECALL_U →
    (afterClint (k + 1) mem r0 smps).irq.base.regs 17#5 ≠ SYS_IPC_VERIFY_MAC

/-! ### 2. Universal Per-Domain UART Attribution & Positive Secrecy Theorems -/

private theorem encodeUartRecords_append (rs1 rs2 : List RRUartRecord) :
    encodeUartRecords (rs1 ++ rs2) = encodeUartRecords rs1 ++ encodeUartRecords rs2 := by
  unfold encodeUartRecords; exact List.flatMap_append

private theorem encodeUartRecords_singleton (r : RRUartRecord) :
    encodeUartRecords [r] = r.bytes := by
  simp [encodeUartRecords]

private theorem filter_ipc_eq_self_of_non_ipc_nil : ∀ (rs : List RRUartRecord),
    rs.filter (· != .ipc) = [] → rs.filter (· == .ipc) = rs
  | [], _ => rfl
  | r :: rs, h => by
    cases r with
    | ipc =>
      simp only [List.filter_cons, show (RRUartRecord.ipc != .ipc) = false by decide,
        show (RRUartRecord.ipc == .ipc) = true by decide, ↓reduceIte] at h ⊢
      exact congrArg (List.cons .ipc) (filter_ipc_eq_self_of_non_ipc_nil rs h)
    | mac =>
      simp only [List.filter_cons, show (RRUartRecord.mac != .ipc) = true by decide, ↓reduceIte] at h
      cases h
    | rej =>
      simp only [List.filter_cons, show (RRUartRecord.rej != .ipc) = true by decide, ↓reduceIte] at h
      cases h

private theorem domBNoVerifyBefore_mono {mem : BitVec 64 → BitVec 8} {r0 : BitVec 5 → BitVec 64}
    {smps : Nat → Sample} {b1 b2 : Nat} (hle : b1 ≤ b2)
    (h : DomBNoVerifyBefore mem r0 smps b2) : DomBNoVerifyBefore mem r0 smps b1 :=
  fun k hk => h k (Nat.lt_of_lt_of_le hk hle)

private theorem readU64_congr_u {m n : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : ∀ j, j < 8 → m (a + BitVec.ofNat 64 j) = n (a + BitVec.ofNat 64 j)) :
    readU64 m a = readU64 n a := by
  have h0 := h 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU64
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

private theorem readU32_congr_u {m n : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : ∀ j, j < 4 → m (a + BitVec.ofNat 64 j) = n (a + BitVec.ofNat 64 j)) :
    readU32 m a = readU32 n a := by
  have h0 := h 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU32; rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem writeU64_disj_u {m : BitVec 64 → BitVec 8} {x a : BitVec 64}
    (h : a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat) (hx : x.toNat + 8 < 2 ^ 64) (v : BitVec 64) :
    writeU64 m x v a = m a := by
  have hne : ∀ j, j < 8 → a ≠ x + BitVec.ofNat 64 j := fun j hj e => by
    subst e; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega
  have h0 := hne 0 (by decide); rw [BitVec.add_zero] at h0
  simp only [writeU64, writeByte, beq_false_of_ne h0, beq_false_of_ne (hne 1 (by decide)),
    beq_false_of_ne (hne 2 (by decide)), beq_false_of_ne (hne 3 (by decide)),
    beq_false_of_ne (hne 4 (by decide)), beq_false_of_ne (hne 5 (by decide)),
    beq_false_of_ne (hne 6 (by decide)), beq_false_of_ne (hne 7 (by decide)),
    Bool.false_eq_true, ↓reduceIte]

private theorem inMailbox_iff_u (a : BitVec 64) :
    inMailbox a = true ↔ 0x80001040 ≤ a.toNat ∧ a.toNat ≤ 0x8000104F := by
  unfold inMailbox; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]

private theorem inMailbox_disj_data_u (d : Dom) {a : BitVec 64} (ha : inMailbox a = true) :
    d.data a = false := by
  rw [inMailbox_iff_u] at ha
  cases d <;> (simp only [Dom.data, inDomAData, inDomBData, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega)

private theorem inMailbox_disj_ctx_u (d : Dom) {a : BitVec 64} (ha : inMailbox a = true) :
    inCtx d a = false := by
  rw [inMailbox_iff_u] at ha; rw [← Bool.not_eq_true, inCtx_iff]; cases d <;> omega

private theorem readU64_tag_of_mb_eq {m1 m2 : BitVec 64 → BitVec 8}
    (h : ∀ a, inMailbox a = true → m1 a = m2 a) :
    readU64 m1 STAGE3_IPC_TAG_ADDR = readU64 m2 STAGE3_IPC_TAG_ADDR :=
  readU64_congr_u fun j hj => h _ (by
    rw [inMailbox_iff_u]; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem readU64_msg_of_mb_eq {m1 m2 : BitVec 64 → BitVec 8}
    (h : ∀ a, inMailbox a = true → m1 a = m2 a) :
    readU64 m1 STAGE3_IPC_MSG_ADDR = readU64 m2 STAGE3_IPC_MSG_ADDR :=
  readU64_congr_u fun j hj => h _ (by
    rw [inMailbox_iff_u]; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem running_ge_boot_u {d : Dom} {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) {t : Nat}
    (hr : RRRunning d (afterClint t mem r0 smps)) : RR_BOOT_STEPS ≤ t :=
  Classical.byContradiction fun hlt =>
    absurd ((rr_boot_userA mem hRom r0 smps).2.2.2.2.2.2.2.2.2.1 _ (Nat.lt_of_not_ge hlt) |>.1.symm.trans hr.1) (by decide)

private theorem rr_outcome_switchOther_mb {d : Dom} {m : ClintState} {n : Nat} {smps : Nat → Sample}
    {parked : Bool} (ho : RROutcome d m n smps (.switchOther parked)) :
    ∀ a, inMailbox a = true → (runClint n smps m).irq.base.mem a = m.irq.base.mem a := by
  intro a ha
  have hMb := (inMailbox_iff_u a).mp ha
  obtain ⟨_, _, _, _, hMem, _, _, _, _, _, _, _⟩ := ho.post
  rw [hMem,
      writeU64_disj_u (.inl (by unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
      writeU64_disj_u (.inl (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
  cases parked
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact writeCtx_outside _ d _ _ (inMailbox_disj_ctx_u d ha)
  · simp only [↓reduceIte]
    rw [writeU64_disj_u (.inl (by
      cases d <;> (simp only [RR_EXITED_A_ADDR, RR_EXITED_B_ADDR, ↓reduceIte,
        show (Dom.B = Dom.A) = False by decide, BitVec.toNat_ofNat]; omega))) (by cases d <;> decide)]
    exact writeCtx_outside _ d _ _ (inMailbox_disj_ctx_u d ha)

private theorem rr_outcome_domB_mb_u {m : ClintState} {n : Nat} {smps : Nat → Sample} {kind : RROutcomeKind}
    (ho : RROutcome .B m n smps kind) :
    ∀ a, inMailbox a = true → (runClint n smps m).irq.base.mem a = m.irq.base.mem a := by
  intro a ha
  cases kind with
  | retSame rearmed _ =>
    obtain ⟨_, _, _, _, _, _, _, hRearm, hNoRearm⟩ := ho.post
    cases rearmed with
    | true => rw [(hRearm rfl).1]; exact writeCtx_outside _ .B _ _ (inMailbox_disj_ctx_u .B ha)
    | false => exact (hNoRearm rfl).2.2.2 rfl a ha
  | switchOther parked => exact rr_outcome_switchOther_mb ho a ha
  | haltBoth _ =>
    have hMb := (inMailbox_iff_u a).mp ha
    obtain ⟨_, _, _, hMem, _, _, _⟩ := ho.post
    rw [hMem]; simp only [show (Dom.B = Dom.A) = False by decide, ↓reduceIte]
    rw [writeU64_disj_u (.inl (by unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
    exact writeCtx_outside _ .B _ _ (inMailbox_disj_ctx_u .B ha)

private theorem rr_outcome_retSame_rearm_mb {d : Dom} {m : ClintState} {n : Nat} {smps : Nat → Sample}
    {txt : List (BitVec 8)} (ho : RROutcome d m n smps (.retSame true txt)) :
    ∀ a, inMailbox a = true → (runClint n smps m).irq.base.mem a = m.irq.base.mem a := by
  intro a ha
  obtain ⟨_, _, _, _, _, _, _, hRearm, _⟩ := ho.post
  rw [(hRearm rfl).1]
  exact writeCtx_outside _ d _ _ (inMailbox_disj_ctx_u d ha)

private def UartRecordState (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64)
    (smps : Nat → Sample) (t : Nat) : Prop :=
  ∃ rs : List RRUartRecord,
    (afterClint t mem r0 smps).irq.base.uartTx = encodeUartRecords rs ∧
    rs.filter (· == .ipc) =
      (if readU64 (afterClint t mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG
       then [] else [.ipc]) ∧
    (DomBNoVerifyBefore mem r0 smps t → rs.filter (· != .ipc) = [])

private theorem rr_uart_record_invariant {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) :
    ∀ m,
      let k := RR_BOOT_STEPS + m
      (∃ d, RRUserState d (afterClint k mem r0 smps) ∧ UartRecordState mem r0 smps k) ∨
      (∃ d j n kind, RRTrapState d (afterClint j mem r0 smps) ∧
        RROutcome d (afterClint j mem r0 smps) n (fun i => smps (j + i)) kind ∧
        (match kind with
         | .retSame _ _ => RRUserState d (afterClint (j + n) mem r0 smps)
         | .switchOther _ => RRUserState d.other (afterClint (j + n) mem r0 smps)
         | .haltBoth _ => RRHalted (afterClint (j + n) mem r0 smps)) ∧
        UartRecordState mem r0 smps j ∧
        RR_BOOT_STEPS < j ∧
        RRUserState d (afterClint (j - 1) mem r0 smps) ∧
        (match kind with
         | .retSame _ _ => UartRecordState mem r0 smps (j + n)
         | .switchOther _ => UartRecordState mem r0 smps (j + n)
         | .haltBoth _ => True) ∧
        j ≤ k ∧ k < j + n) ∨
      RRHalted (afterClint k mem r0 smps) := by
  intro m
  induction m with
  | zero =>
    dsimp only; rw [Nat.add_zero]
    have hb := rr_boot_userA mem hRom r0 smps
    have hV := rrBootInitMem_vault_sched_ctx mem
    refine .inl ⟨.A, hb.1, [], hb.2.2.2.2.1, ?_, fun _ => rfl⟩
    rw [hb.2.2.2.1, hV.2.2.2.2.1]; simp
  | succ m ih =>
    let k := RR_BOOT_STEPS + m
    have hNextEq : afterClint (RR_BOOT_STEPS + (m + 1)) mem r0 smps =
        stepClint (smps k) (afterClint k mem r0 smps) := by
      rw [show RR_BOOT_STEPS + (m + 1) = k + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]; rfl
    rcases ih with ⟨d, hU, rs, hUart, hIpc, hQuiet⟩ |
                   ⟨d, j, n, kind, ht, ho, hEnd, hRecJ, hjGt, hPrev, hRecEnd, hj1, hj2⟩ | hH
    · have hStep := rr_stepUser hU (smps k)
      have hUart' : (afterClint (k + 1) mem r0 smps).irq.base.uartTx =
          (afterClint k mem r0 smps).irq.base.uartTx := by
        rw [show k + 1 = RR_BOOT_STEPS + (m + 1) by omega, hNextEq]; exact hStep.2.2.1
      have hTag' : readU64 (afterClint (k + 1) mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR =
          readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR :=
        readU64_tag_of_mb_eq fun a ha => by
          rw [show k + 1 = RR_BOOT_STEPS + (m + 1) by omega, hNextEq]
          exact hStep.2.1 a (inMailbox_disj_data_u d ha)
      have hRec' : UartRecordState mem r0 smps (k + 1) :=
        ⟨rs, hUart'.trans hUart, by rw [hTag']; exact hIpc,
         fun hQ => hQuiet (domBNoVerifyBefore_mono (Nat.le_succ k) hQ)⟩
      rcases hStep.1 with hu' | ht'
      · rw [← hNextEq] at hu'
        exact .inl ⟨d, hu', by rwa [show k + 1 = RR_BOOT_STEPS + (m + 1) by omega] at hRec'⟩
      · have hEqKm : RR_BOOT_STEPS + (m + 1) = k + 1 := by omega
        rw [← hNextEq, hEqKm] at ht'
        obtain ⟨n, kind, ho, hPost, hMti, hExit, hFault, hSend, hVer, hOther⟩ :=
          rr_trap_handles ht' (fun i => smps (k + 1 + i))
        have hSameRs : ∀ (hU2 : (afterClint (k + 1 + n) mem r0 smps).irq.base.uartTx =
            (afterClint (k + 1) mem r0 smps).irq.base.uartTx)
            (hMb2 : ∀ a, inMailbox a = true →
              (afterClint (k + 1 + n) mem r0 smps).irq.base.mem a =
              (afterClint (k + 1) mem r0 smps).irq.base.mem a),
            UartRecordState mem r0 smps (k + 1 + n) := by
          intro hU2 hMb2
          refine ⟨rs, hU2.trans (hUart'.trans hUart), ?_,
            fun hQ => hQuiet (domBNoVerifyBefore_mono (by omega) hQ)⟩
          rw [readU64_tag_of_mb_eq hMb2, hTag']; exact hIpc
        dsimp only; rw [hEqKm]
        cases kind with
        | haltBoth cleanExit =>
          rw [← PhysProofOS.PreemptStrict.afterClint_add (k + 1) n] at hPost
          exact .inr (.inl ⟨d, k + 1, n, .haltBoth cleanExit, ht', ho, hPost, hRec', by omega,
            by simpa [k] using hU, trivial, Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩)
        | switchOther parked =>
          obtain ⟨_, _, _, _, _, _, _, _, _, hUartSw, _, _⟩ := ho.post
          have hEndSw : RRUserState d.other (afterClint (k + 1 + n) mem r0 smps) := by
            rw [PhysProofOS.PreemptStrict.afterClint_add (k + 1) n]; exact hPost.1
          have hRecSw : UartRecordState mem r0 smps (k + 1 + n) :=
            hSameRs (by rw [PhysProofOS.PreemptStrict.afterClint_add (k + 1) n]; exact hUartSw)
              (fun a ha => by rw [PhysProofOS.PreemptStrict.afterClint_add (k + 1) n]; exact rr_outcome_switchOther_mb ho a ha)
          exact .inr (.inl ⟨d, k + 1, n, .switchOther parked, ht', ho, hEndSw, hRec', by omega,
            by simpa [k] using hU, hRecSw, Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩)
        | retSame rearmed txt =>
          have hEndRet : RRUserState d (afterClint (k + 1 + n) mem r0 smps) := by
            rw [PhysProofOS.PreemptStrict.afterClint_add (k + 1) n]; exact hPost
          obtain ⟨_, _, _, _, hUartRet, _, _, _, _⟩ := ho.post
          rw [← PhysProofOS.PreemptStrict.afterClint_add (k + 1) n] at hUartRet
          have hRecRet : UartRecordState mem r0 smps (k + 1 + n) := by
            rcases ht'.cause with hC | hC
            · have hK := hMti hC
              split at hK
              · cases hK
              · cases hK
                refine hSameRs (by simpa using hUartRet) (fun a ha => ?_)
                rw [PhysProofOS.PreemptStrict.afterClint_add (k + 1) n]
                exact rr_outcome_retSame_rearm_mb ho a ha
            · by_cases hEc : (afterClint (k + 1) mem r0 smps).irq.base.mcause = CAUSE_ECALL_U
              · by_cases hEx : (afterClint (k + 1) mem r0 smps).irq.base.regs 17#5 = SYS_EXIT
                · have hK := hExit hEc hEx; split at hK <;> cases hK
                · by_cases hOwn : (afterClint (k + 1) mem r0 smps).irq.base.regs 17#5 =
                      (if d = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC)
                  · cases d with
                    | A =>
                      have hS := hSend rfl hEc hOwn
                      split at hS
                      · rename_i hCond
                        obtain ⟨hK, _, _, hTagNew⟩ := hS
                        cases hK
                        rw [← PhysProofOS.PreemptStrict.afterClint_add (k + 1) n] at hTagNew
                        have hIpcNil : rs.filter (· == .ipc) = [] := by
                          rw [hIpc, ← hTag', hCond.1]; simp
                        have hNeSent : tagOf ((afterClint (k + 1) mem r0 smps).irq.base.regs 10#5) ≠ SENTINEL_TAG :=
                          PhysProofOS.PreemptStrict.tagOf_ne_sentinel _
                        refine ⟨rs ++ [.ipc], ?_, ?_, ?_⟩
                        · rw [encodeUartRecords_append, encodeUartRecords_singleton, RRUartRecord.bytes,
                              hUartRet, hUart', hUart]
                        · rw [List.filter_append, hIpcNil, hTagNew]
                          simp [hNeSent]
                        · intro hQ
                          rw [List.filter_append, hQuiet (domBNoVerifyBefore_mono (by omega) hQ)]
                          rfl
                      · obtain ⟨hK, _, hMbKeep⟩ := hS
                        cases hK
                        rw [← PhysProofOS.PreemptStrict.afterClint_add (k + 1) n] at hMbKeep
                        exact hSameRs (by simpa using hUartRet) hMbKeep
                    | B =>
                      have hV := hVer rfl hEc hOwn
                      dsimp only at hV
                      have hMbKeep : ∀ a, inMailbox a = true →
                          (afterClint (k + 1 + n) mem r0 smps).irq.base.mem a =
                          (afterClint (k + 1) mem r0 smps).irq.base.mem a := fun a ha => by
                        rw [PhysProofOS.PreemptStrict.afterClint_add (k + 1) n]
                        exact rr_outcome_domB_mb_u ho a ha
                      split at hV
                      · cases hV.1
                        exact hSameRs (by simpa using hUartRet) hMbKeep
                      · cases hV.1
                        split at hUartRet
                        · refine ⟨rs ++ [.mac], ?_, ?_, ?_⟩
                          · rw [encodeUartRecords_append, encodeUartRecords_singleton, hUartRet, hUart', hUart]; rfl
                          · rw [List.filter_append, readU64_tag_of_mb_eq hMbKeep, hTag', hIpc]; exact List.append_nil _
                          · intro hQ
                            exact (hQ k (by have := ho.pos; omega) ⟨hU.priv, hU.satp⟩ ht'.priv hEc hOwn).elim
                        · refine ⟨rs ++ [.rej], ?_, ?_, ?_⟩
                          · rw [encodeUartRecords_append, encodeUartRecords_singleton, hUartRet, hUart', hUart]; rfl
                          · rw [List.filter_append, readU64_tag_of_mb_eq hMbKeep, hTag', hIpc]; exact List.append_nil _
                          · intro hQ
                            exact (hQ k (by have := ho.pos; omega) ⟨hU.priv, hU.satp⟩ ht'.priv hEc hOwn).elim
                  · obtain ⟨hK, _, hMbKeep⟩ := hOther hEc hEx hOwn
                    cases hK
                    rw [← PhysProofOS.PreemptStrict.afterClint_add (k + 1) n] at hMbKeep
                    exact hSameRs (by simpa using hUartRet) hMbKeep
              · have hK := hFault hC hEc; split at hK <;> cases hK
          exact .inr (.inl ⟨d, k + 1, n, .retSame rearmed txt, ht', ho, hEndRet, hRec', by omega,
            by simpa [k] using hU, hRecRet, Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩)
    · by_cases hlt : k + 1 < j + n
      · refine .inr (.inl ⟨d, j, n, kind, ht, ho, hEnd, hRecJ, hjGt, hPrev, hRecEnd, by omega, by omega⟩)
      · have heq : RR_BOOT_STEPS + (m + 1) = j + n := by omega
        dsimp only; rw [heq]
        cases kind with
        | retSame _ _ => exact .inl ⟨d, hEnd, hRecEnd⟩
        | switchOther _ => exact .inl ⟨d.other, hEnd, hRecEnd⟩
        | haltBoth _ => exact .inr (.inr hEnd)
    · have hStay : afterClint (RR_BOOT_STEPS + (m + 1)) mem r0 smps = afterClint k mem r0 smps := by
        rw [hNextEq]
        exact PhysProofOS.PreemptStrict.halted_mie0_stays hH.halted hH.mie (fun _ => smps k) 1
      dsimp only; rw [hStay]; exact .inr (.inr hH)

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
  have hGe := running_ge_boot_u hRom r0 smps hRun
  have hInv := rr_uart_record_invariant hRom r0 smps (k - RR_BOOT_STEPS)
  rw [show RR_BOOT_STEPS + (k - RR_BOOT_STEPS) = k by omega] at hInv
  rcases hInv with ⟨_, _, hRec⟩ | ⟨_, j, n, _, _, ho, _, _, _, _, _, hj1, hj2⟩ | hH
  · exact hRec
  · have hm := (ho.mode (k - j) (by omega)).1
    rw [← PhysProofOS.PreemptStrict.afterClint_add, show j + (k - j) = k by omega] at hm
    exact absurd (hm.symm.trans hRun.1) (by decide)
  · exact absurd (hH.priv.symm.trans hRun.1) (by decide)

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
  have hView := A_learns_nothing_no_timer hR1 hR2 hA r0 r0' smps1 smps2 s1 s2 N h1 h2
  obtain ⟨rs1, hU1, hF1, _⟩ :=
    roundRobin_uart_records_at_user hR1 r0 smps1 (s1 N) .A (h1.exec N (Nat.le_refl _)).1
  obtain ⟨rs2, hU2, hF2, _⟩ :=
    roundRobin_uart_records_at_user hR2 r0' smps2 (s2 N) .A (h2.exec N (Nat.le_refl _)).1
  have hTagEq := readU64_tag_of_mb_eq hView.mb
  exact ⟨hView, rs1, rs2, hU1, hU2, by rw [hF1, hF2, hTagEq]⟩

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
  have hView := A_learns_nothing_no_timer hR1 hR2 hA r0 r0' smps1 smps2 s1 s2 N h1 h2
  obtain ⟨rs1, hU1, hF1, hN1⟩ :=
    roundRobin_uart_records_at_user hR1 r0 smps1 (s1 N) .A (h1.exec N (Nat.le_refl _)).1
  obtain ⟨rs2, hU2, hF2, hN2⟩ :=
    roundRobin_uart_records_at_user hR2 r0' smps2 (s2 N) .A (h2.exec N (Nat.le_refl _)).1
  have hTagEq := readU64_tag_of_mb_eq hView.mb
  have hrs1 : rs1 = rs1.filter (· == .ipc) := (filter_ipc_eq_self_of_non_ipc_nil rs1 (hN1 hQ1)).symm
  have hrs2 : rs2 = rs2.filter (· == .ipc) := (filter_ipc_eq_self_of_non_ipc_nil rs2 (hN2 hQ2)).symm
  have hEqRs : rs1 = rs2 := by rw [hrs1, hrs2, hF1, hF2, hTagEq]
  exact ⟨hView, by rw [hU1, hU2, hEqRs]⟩

/-! ### Domain B Gap-UART & Lockstep Proofs -/

private def ipcDelta (tag0 tag1 : BitVec 64) : List (BitVec 8) :=
  if tag0 = SENTINEL_TAG ∧ tag1 ≠ SENTINEL_TAG then textIpc else []

private theorem rr_uart_gap_no_execB {mem : BitVec 64 → BitVec 8}
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) {k k' : Nat} {d0 d1 : Dom}
    (hle : k ≤ k')
    (hU0 : RRUserState d0 (afterClint k mem r0 smps))
    (hRun1 : RRRunning d1 (afterClint k' mem r0 smps))
    (hNoB : ∀ i, k ≤ i → i < k' → ¬ Exec .B mem r0 smps i) :
    (afterClint k' mem r0 smps).irq.base.uartTx =
      (afterClint k mem r0 smps).irq.base.uartTx ++
        ipcDelta (readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR)
                 (readU64 (afterClint k' mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR) := by
  let u0 := (afterClint k mem r0 smps).irq.base.uartTx
  let tag0 := readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR
  let GoodAt (t : Nat) : Prop :=
    (tag0 ≠ SENTINEL_TAG → readU64 (afterClint t mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR ≠ SENTINEL_TAG) ∧
    (afterClint t mem r0 smps).irq.base.uartTx =
      u0 ++ ipcDelta tag0 (readU64 (afterClint t mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR)
  have hInv : ∀ m, k + m ≤ k' →
      (∃ d, RRUserState d (afterClint (k + m) mem r0 smps) ∧ GoodAt (k + m)) ∨
      (∃ d j n kind, RRTrapState d (afterClint j mem r0 smps) ∧
        RROutcome d (afterClint j mem r0 smps) n (fun i => smps (j + i)) kind ∧
        (match kind with
         | .retSame _ _ => RRUserState d (afterClint (j + n) mem r0 smps) ∧ GoodAt (j + n)
         | .switchOther _ => RRUserState d.other (afterClint (j + n) mem r0 smps) ∧ GoodAt (j + n)
         | .haltBoth _ => RRHalted (afterClint (j + n) mem r0 smps)) ∧
        j ≤ k + m ∧ k + m < j + n) ∨
      RRHalted (afterClint (k + m) mem r0 smps) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.add_zero]
      refine .inl ⟨d0, hU0, id, ?_⟩
      simp [u0, tag0, ipcDelta]
    | succ m ih =>
      intro hle'
      have hNextEq : afterClint (k + (m + 1)) mem r0 smps =
          stepClint (smps (k + m)) (afterClint (k + m) mem r0 smps) := by
        rw [show k + (m + 1) = (k + m) + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]; rfl
      rcases ih (by omega) with ⟨d, hU, hMono, hEqU⟩ |
                                ⟨d, j, n, kind, ht, ho, hEnd, hj1, hj2⟩ | hH
      · have hStep := rr_stepUser hU (smps (k + m))
        have hUart' : (afterClint (k + (m + 1)) mem r0 smps).irq.base.uartTx =
            (afterClint (k + m) mem r0 smps).irq.base.uartTx := by rw [hNextEq]; exact hStep.2.2.1
        have hTag' : readU64 (afterClint (k + (m + 1)) mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR =
            readU64 (afterClint (k + m) mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR :=
          readU64_tag_of_mb_eq fun a ha => by rw [hNextEq]; exact hStep.2.1 a (inMailbox_disj_data_u d ha)
        have hGood' : GoodAt (k + (m + 1)) := ⟨by rw [hTag']; exact hMono, by rw [hUart', hTag']; exact hEqU⟩
        rcases hStep.1 with hu' | ht'
        · rw [← hNextEq] at hu'; exact .inl ⟨d, hu', hGood'⟩
        · rw [← hNextEq] at ht'
          obtain ⟨n, kind, ho, hPost, hMti, hExit, hFault, hSend, _, hOther⟩ :=
            rr_trap_handles ht' (fun i => smps (k + (m + 1) + i))
          have hBMti : d = .B → (afterClint (k + (m + 1)) mem r0 smps).irq.base.mcause = PhysProofOS.PreemptStrict.CAUSE_MTI := by
            intro hdB; subst hdB
            have hT : BitVec.ult (smps (k + m)).tick (afterClint (k + m) mem r0 smps).mtimecmp = false := by
              cases h : BitVec.ult (smps (k + m)).tick (afterClint (k + m) mem r0 smps).mtimecmp with
              | false => rfl
              | true => exact absurd ⟨⟨hU.priv, hU.satp⟩, h⟩ (hNoB (k + m) (by omega) (by omega))
            have hM := (hStep.2.2.2.2 hT).2.1
            rwa [← hNextEq] at hM
          have hKeepGood : ∀ (hU2 : (afterClint (k + (m + 1) + n) mem r0 smps).irq.base.uartTx =
              (afterClint (k + (m + 1)) mem r0 smps).irq.base.uartTx)
              (hMb2 : ∀ a, inMailbox a = true →
                (afterClint (k + (m + 1) + n) mem r0 smps).irq.base.mem a =
                (afterClint (k + (m + 1)) mem r0 smps).irq.base.mem a),
              GoodAt (k + (m + 1) + n) := fun hU2 hMb2 =>
            ⟨by rw [readU64_tag_of_mb_eq hMb2]; exact hGood'.1,
             by rw [hU2, readU64_tag_of_mb_eq hMb2]; exact hGood'.2⟩
          cases kind with
          | haltBoth cleanExit =>
            rw [← PhysProofOS.PreemptStrict.afterClint_add (k + (m + 1)) n] at hPost
            exact .inr (.inl ⟨d, k + (m + 1), n, .haltBoth cleanExit, ht', ho, hPost, Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩)
          | switchOther parked =>
            obtain ⟨_, _, _, _, _, _, _, _, _, hUartSw, _, _⟩ := ho.post
            have hEndSw : RRUserState d.other (afterClint (k + (m + 1) + n) mem r0 smps) ∧ GoodAt (k + (m + 1) + n) := by
              rw [PhysProofOS.PreemptStrict.afterClint_add (k + (m + 1)) n]
              exact ⟨hPost.1, hKeepGood
                (by rw [PhysProofOS.PreemptStrict.afterClint_add (k + (m + 1)) n]; exact hUartSw)
                (fun a ha => by rw [PhysProofOS.PreemptStrict.afterClint_add (k + (m + 1)) n]; exact rr_outcome_switchOther_mb ho a ha)⟩
            exact .inr (.inl ⟨d, k + (m + 1), n, .switchOther parked, ht', ho, hEndSw, Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩)
          | retSame rearmed txt =>
            have hEndRet : RRUserState d (afterClint (k + (m + 1) + n) mem r0 smps) ∧ GoodAt (k + (m + 1) + n) := by
              rw [PhysProofOS.PreemptStrict.afterClint_add (k + (m + 1)) n]
              refine ⟨hPost, ?_⟩
              obtain ⟨_, _, _, _, hUartRet, _, _, _, _⟩ := ho.post
              rw [← PhysProofOS.PreemptStrict.afterClint_add (k + (m + 1)) n] at hUartRet
              rcases ht'.cause with hC | hC
              · have hK := hMti hC; split at hK
                · cases hK
                · cases hK
                  exact hKeepGood (by simpa using hUartRet)
                    (fun a ha => by rw [PhysProofOS.PreemptStrict.afterClint_add (k + (m + 1)) n]; exact rr_outcome_retSame_rearm_mb ho a ha)
              · cases d with
                | B =>
                  have hC' := hBMti rfl
                  have hK := hMti hC'; split at hK
                  · cases hK
                  · cases hK
                    exact hKeepGood (by simpa using hUartRet)
                      (fun a ha => by rw [PhysProofOS.PreemptStrict.afterClint_add (k + (m + 1)) n]; exact rr_outcome_retSame_rearm_mb ho a ha)
                | A =>
                  by_cases hEc : (afterClint (k + (m + 1)) mem r0 smps).irq.base.mcause = CAUSE_ECALL_U
                  · by_cases hEx : (afterClint (k + (m + 1)) mem r0 smps).irq.base.regs 17#5 = SYS_EXIT
                    · have hK := hExit hEc hEx; split at hK <;> cases hK
                    · by_cases hOwn : (afterClint (k + (m + 1)) mem r0 smps).irq.base.regs 17#5 = SYS_IPC_SEND_MAC
                      · have hS := hSend rfl hEc hOwn
                        split at hS
                        · rename_i hCond
                          obtain ⟨hK, _, _, hTagNew⟩ := hS
                          cases hK
                          rw [← PhysProofOS.PreemptStrict.afterClint_add (k + (m + 1)) n] at hTagNew
                          have hTag0Eq : tag0 = SENTINEL_TAG :=
                            Classical.byContradiction fun hNe => hGood'.1 hNe hCond.1
                          have hNeSent : tagOf ((afterClint (k + (m + 1)) mem r0 smps).irq.base.regs 10#5) ≠ SENTINEL_TAG :=
                            PhysProofOS.PreemptStrict.tagOf_ne_sentinel _
                          have hD0 : ipcDelta tag0 (readU64 (afterClint (k + (m + 1)) mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR) = [] := by
                            unfold ipcDelta; rw [hCond.1]; simp
                          have hD1 : ipcDelta tag0 (readU64 (afterClint (k + (m + 1) + n) mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR) = textIpc := by
                            unfold ipcDelta; rw [hTag0Eq, hTagNew]; simp [hNeSent]
                          refine ⟨fun _ => by rw [hTagNew]; exact hNeSent, ?_⟩
                          rw [hUartRet, hGood'.2, hD0, List.append_nil, hD1]
                        · obtain ⟨hK, _, hMbKeep⟩ := hS
                          cases hK
                          rw [← PhysProofOS.PreemptStrict.afterClint_add (k + (m + 1)) n] at hMbKeep
                          exact hKeepGood (by simpa using hUartRet) hMbKeep
                      · obtain ⟨hK, _, hMbKeep⟩ := hOther hEc hEx hOwn
                        cases hK
                        rw [← PhysProofOS.PreemptStrict.afterClint_add (k + (m + 1)) n] at hMbKeep
                        exact hKeepGood (by simpa using hUartRet) hMbKeep
                  · have hK := hFault hC hEc; split at hK <;> cases hK
            exact .inr (.inl ⟨d, k + (m + 1), n, .retSame rearmed txt, ht', ho, hEndRet, Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩)
      · by_cases hlt : k + (m + 1) < j + n
        · exact .inr (.inl ⟨d, j, n, kind, ht, ho, hEnd, by omega, hlt⟩)
        · have heq : k + (m + 1) = j + n := by omega
          rw [heq]
          cases kind with
          | retSame _ _ => exact .inl ⟨d, hEnd⟩
          | switchOther _ => exact .inl ⟨d.other, hEnd⟩
          | haltBoth _ => exact .inr (.inr hEnd)
      · have hStay : afterClint (k + (m + 1)) mem r0 smps = afterClint (k + m) mem r0 smps := by
          rw [hNextEq]
          exact PhysProofOS.PreemptStrict.halted_mie0_stays hH.halted hH.mie (fun _ => smps (k + m)) 1
        rw [hStay]; exact .inr (.inr hH)
  have hFinal := hInv (k' - k) (by omega)
  rw [show k + (k' - k) = k' by omega] at hFinal
  rcases hFinal with ⟨_, _, _, hEqU⟩ | ⟨_, j, n, _, _, ho, _, hj1, hj2⟩ | hH
  · exact hEqU
  · have hm := (ho.mode (k' - j) (by omega)).1
    rw [← PhysProofOS.PreemptStrict.afterClint_add, show j + (k' - j) = k' by omega] at hm
    exact absurd (hm.symm.trans hRun1.1) (by decide)
  · exact absurd (hH.priv.symm.trans hRun1.1) (by decide)

private theorem trap3_mcause_u (st : Stage3State) (c t : BitVec 64) : (trap3 st c t).mcause = c := by
  unfold trap3; split <;> rfl

private theorem bumpWalk_priv_u (st : Stage3State) : (bumpWalk st).privMode = st.privMode := by
  unfold bumpWalk; split <;> rfl

private theorem bumpDataWalk_priv_u (st : Stage3State) : (bumpDataWalk st).privMode = st.privMode := by
  unfold bumpDataWalk; split <;> rfl

private theorem writeReg3_priv_u (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) :
    (writeReg3 st rd v).privMode = st.privMode := by
  unfold writeReg3; split <;> rfl

private theorem writeCsr3_priv_u (st : Stage3State) (csr : BitVec 12) (v : BitVec 64) :
    (writeCsr3 st csr v).privMode = st.privMode := by
  simp only [writeCsr3, apply_ite Stage3State.privMode]; simp

private theorem storeBytePhys3_priv_u {st st2 : Stage3State} {pa : BitVec 64} {v : BitVec 8}
    (h : storeBytePhys3 st pa v = some st2) : st2.privMode = st.privMode := by
  unfold storeBytePhys3 at h
  split at h; · cases h; rfl
  split at h; · cases h; rfl
  split at h; · cases h; rfl
  cases h

private theorem doLoad3_umode_ne_mti_u {st : Stage3State} (hU : st.privMode = PRIV_U)
    (nextPc : BitVec 64) (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool)
    (hM : (doLoad3 st nextPc rd va width signed).privMode = PRIV_M) :
    (doLoad3 st nextPc rd va width signed).mcause ≠ PhysProofOS.PreemptStrict.CAUSE_MTI := by
  have hp : (bumpDataWalk st).privMode = PRIV_U := (bumpDataWalk_priv_u st).trans hU
  revert hM; unfold doLoad3; dsimp only
  split
  · intro _; rw [trap3_mcause_u]; decide
  · intro _; rw [trap3_mcause_u]; decide
  · intro _; rw [trap3_mcause_u]; decide
  · split
    · split
      · intro hM; dsimp only at hM; rw [writeReg3_priv_u, hp] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_u]; decide
    · split
      · intro hM; dsimp only at hM; rw [writeReg3_priv_u, hp] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_u]; decide
    · split
      · intro hM; dsimp only at hM; rw [writeReg3_priv_u, hp] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_u]; decide
    · split
      · intro hM; dsimp only at hM; rw [writeReg3_priv_u, hp] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_u]; decide
    · intro _; rw [trap3_mcause_u]; decide

private theorem doStore3_umode_ne_mti_u {st : Stage3State} (hU : st.privMode = PRIV_U)
    (nextPc va val : BitVec 64) (width : Nat)
    (hM : (doStore3 st nextPc va val width).privMode = PRIV_M) :
    (doStore3 st nextPc va val width).mcause ≠ PhysProofOS.PreemptStrict.CAUSE_MTI := by
  have hp : (bumpDataWalk st).privMode = PRIV_U := (bumpDataWalk_priv_u st).trans hU
  revert hM; unfold doStore3; dsimp only
  split
  · intro _; rw [trap3_mcause_u]; decide
  · intro _; rw [trap3_mcause_u]; decide
  · intro _; rw [trap3_mcause_u]; decide
  · split
    · split
      · rename_i st2 hst2; intro hM
        have hp2 : st2.privMode = PRIV_U := (storeBytePhys3_priv_u hst2).trans hp
        dsimp only at hM; rw [hp2] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_u]; decide
    · split
      · intro hM; dsimp only at hM; rw [hp] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_u]; decide
    · split
      · intro hM; dsimp only at hM; rw [hp] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_u]; decide
    · split
      · intro hM; dsimp only at hM; rw [hp] at hM; exact absurd hM (by decide)
      · intro _; rw [trap3_mcause_u]; decide
    · intro _; rw [trap3_mcause_u]; decide

private theorem rr_stepUser_noIrq_ne_mti {d : Dom} {m : ClintState} (h : RRUserState d m)
    (i : Sample) (hNoIrq : BitVec.ult i.tick m.mtimecmp = true)
    (hM : (stepClint i m).irq.base.privMode = PRIV_M) :
    (stepClint i m).irq.base.mcause ≠ PhysProofOS.PreemptStrict.CAUSE_MTI := by
  have hTaken : m.irq.taken (m.lines i) = none := by
    have hMtime : m.mtime i = i.tick := by unfold ClintState.mtime; rw [h.offset, BitVec.add_zero]
    have hLines : m.lines i = i.ext ++ BitVec.ofBool (!BitVec.ult i.tick m.mtimecmp) ++ 0#1 := by
      unfold ClintState.lines; rw [hMtime, h.msip]
    have hPend : m.irq.pending (m.lines i) = 0#64 := by
      unfold IrqState.pending IrqState.mip
      rw [h.soft, BitVec.zero_or, h.mie, hLines, hNoIrq]
      have hKey : ∀ e : BitVec 1, lineBits (e ++ BitVec.ofBool (!true) ++ 0#1) &&& 0x80#64 = 0#64 := by decide
      exact hKey i.ext
    unfold IrqState.taken irqOn; rw [h.priv, h.mstatus, hPend]; decide
  have hIrqNone : irqAccess m.irq.base = none := by
    unfold irqAccess
    cases fetchWord m.irq.base with
    | none => rfl
    | some w =>
      dsimp only
      cases csrAccessOf m.irq.base (decodeStage3 w) with
      | none => rfl
      | some a => simp [h.priv, show (PRIV_U == PRIV_M) = false by decide]
  unfold stepClint at hM ⊢
  cases hC : (if m.starts i then clintAccess m.irq.base else none) with
  | some x =>
    rw [hC] at hM; rcases x with ⟨a, r, p⟩
    unfold ClintState.access at hM; dsimp only at hM
    split at hM
    · have hp : (bumpDataWalk (running m.irq.base)).privMode = PRIV_U :=
        (bumpDataWalk_priv_u _).trans ((bumpWalk_priv_u _).trans h.priv)
      dsimp only at hM; rw [hp] at hM; exact absurd hM (by decide)
    · have hp : ∀ v, (writeReg3 (bumpDataWalk (running m.irq.base)) a.rd v).privMode = PRIV_U := fun v =>
        (writeReg3_priv_u _ _ v).trans ((bumpDataWalk_priv_u _).trans ((bumpWalk_priv_u _).trans h.priv))
      dsimp only at hM; rw [hp] at hM; exact absurd hM (by decide)
  | none =>
    rw [hC] at hM; dsimp only at hM ⊢
    unfold stepIrq at hM ⊢
    rw [h.running.1, hTaken] at hM ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, hIrqNone] at hM ⊢
    have hStop : m.irq.base.stopped = false := h.running.1
    have hpf : (bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 }).privMode = PRIV_U :=
      (bumpWalk_priv_u _).trans h.priv
    revert hM; unfold stepStage3; rw [hStop]; simp only [Bool.false_eq_true, ↓reduceIte]
    split; · intro _; rw [trap3_mcause_u]; decide
    · intro _; rw [trap3_mcause_u]; decide
    · intro _; rw [trap3_mcause_u]; decide
    · split; · intro _; rw [trap3_mcause_u]; decide
      · generalize decodeStage3 _ = ins
        cases ins with
        | fence => intro hM; dsimp only at hM; rw [hpf] at hM; exact absurd hM (by decide)
        | sfenceVma _ _ =>
          dsimp only; split
          · intro _; rw [trap3_mcause_u]; decide
          · intro hM; dsimp only at hM; rw [hpf] at hM; exact absurd hM (by decide)
        | sret =>
          dsimp only; split
          · intro _; rw [trap3_mcause_u]; decide
          · intro hM; dsimp only at hM; split at hM <;> exact absurd hM (by decide)
        | base bi =>
          cases bi with
          | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
            exact doLoad3_umode_ne_mti_u hpf _ _ _ _ _
          | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
            exact doStore3_umode_ne_mti_u hpf _ _ _ _
          | jal _ _ | jalr _ _ _ | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
            dsimp only; split
            · intro _; rw [trap3_mcause_u]; decide
            · intro hM; dsimp only at hM; first | (rw [writeReg3_priv_u, hpf] at hM; exact absurd hM (by decide))
                                                | (rw [hpf] at hM; exact absurd hM (by decide))
          | csrrw _ _ _ | csrrwi _ _ _ =>
            dsimp only; split
            · intro _; rw [trap3_mcause_u]; decide
            · intro hM; dsimp only at hM; rw [writeCsr3_priv_u, writeReg3_priv_u, hpf] at hM; exact absurd hM (by decide)
          | csrrs _ _ _ | csrrc _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
            dsimp only; split
            · intro _; rw [trap3_mcause_u]; decide
            · intro hM; dsimp only at hM; split at hM
              · rw [writeCsr3_priv_u, writeReg3_priv_u, hpf] at hM; exact absurd hM (by decide)
              · rw [writeReg3_priv_u, hpf] at hM; exact absurd hM (by decide)
          | ecall =>
            intro _; dsimp only; rw [hpf]
            simp only [show (PRIV_U == PRIV_S) = false by decide, Bool.false_eq_true, ↓reduceIte, trap3_mcause_u]
            decide
          | ebreak | illegal _ => intro _; dsimp only; rw [trap3_mcause_u]; decide
          | mret =>
            intro _; dsimp only; rw [hpf]
            simp only [show (PRIV_U != PRIV_M) = true by decide, ↓reduceIte, trap3_mcause_u]; decide
          | wfi =>
            dsimp only; split
            · intro _; rw [trap3_mcause_u]; decide
            · intro hM; dsimp only at hM; rw [hpf] at hM; exact absurd hM (by decide)
          | _ => intro hM; dsimp only at hM; rw [writeReg3_priv_u, hpf] at hM; exact absurd hM (by decide)
        | _ => intro hM; dsimp only at hM; rw [writeReg3_priv_u, hpf] at hM; exact absurd hM (by decide)

private theorem rr_parked_never_runs_u {mem : BitVec 64 → BitVec 8}
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (d : Dom) {j0 : Nat}
    (hU0 : RRUserState d.other (afterClint j0 mem r0 smps))
    (hEx : readU64 (afterClint j0 mem r0 smps).irq.base.mem (exitedAddr d) = 1#64) :
    ∀ m, ¬ RRRunning d (afterClint (j0 + m) mem r0 smps) := by
  have hOth : d.other.other = d := by cases d <;> rfl
  have hInv : ∀ m,
      (RRUserState d.other (afterClint (j0 + m) mem r0 smps) ∧
        readU64 (afterClint (j0 + m) mem r0 smps).irq.base.mem (exitedAddr d) = 1#64) ∨
      (∃ j n kind, RRTrapState d.other (afterClint j mem r0 smps) ∧
        RROutcome d.other (afterClint j mem r0 smps) n (fun i => smps (j + i)) kind ∧
        (match kind with
         | .retSame _ _ => RRUserState d.other (afterClint (j + n) mem r0 smps) ∧
             readU64 (afterClint (j + n) mem r0 smps).irq.base.mem (exitedAddr d) = 1#64
         | .switchOther _ => False
         | .haltBoth _ => RRHalted (afterClint (j + n) mem r0 smps)) ∧
        j ≤ j0 + m ∧ j0 + m < j + n) ∨
      RRHalted (afterClint (j0 + m) mem r0 smps) := by
    intro m; induction m with
    | zero => exact .inl ⟨hU0, hEx⟩
    | succ m ih =>
      have hNext : afterClint (j0 + (m + 1)) mem r0 smps =
          stepClint (smps (j0 + m)) (afterClint (j0 + m) mem r0 smps) := by
        rw [show j0 + (m + 1) = (j0 + m) + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]; rfl
      rcases ih with ⟨hUm, hExm⟩ | ⟨j, n, kind, ht, ho, hEnd, hj1, hj2⟩ | hHm
      · have hStep := rr_stepUser hUm (smps (j0 + m))
        have hEx' : readU64 (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.mem (exitedAddr d) = 1#64 := by
          rw [hNext]
          refine (readU64_congr_u fun i hi => hStep.2.1 _ ?_).trans hExm
          cases d <;> (simp only [Dom.other, Dom.data, inDomAData, inDomBData, exitedAddr,
            RR_EXITED_A_ADDR, RR_EXITED_B_ADDR, Bool.and_eq_false_iff, decide_eq_false_iff_not,
            BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        rcases hStep.1 with hu' | ht'
        · rw [← hNext] at hu'; exact .inl ⟨hu', hEx'⟩
        · rw [← hNext] at ht'
          obtain ⟨n, kind, ho, hPost, hMti, hExit, hFault, hSend, hVer, hOther⟩ :=
            rr_trap_handles ht' (fun i => smps (j0 + (m + 1) + i))
          refine .inr (.inl ⟨j0 + (m + 1), n, kind, ht', ho, ?_, Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩)
          cases kind with
          | retSame rearmed _ =>
            rw [PhysProofOS.PreemptStrict.afterClint_add (j0 + (m + 1)) n]
            refine ⟨hPost, ?_⟩
            obtain ⟨_, _, _, _, _, _, _, hRearm, hNoRearm⟩ := ho.post
            cases rearmed with
            | true =>
              rw [(hRearm rfl).1]
              refine (readU64_congr_u fun i hi => writeCtx_outside _ _ _ _ ?_).trans hEx'
              rw [← Bool.not_eq_true, inCtx_iff]
              cases d <;> (simp only [Dom.other, exitedAddr, RR_EXITED_A_ADDR, RR_EXITED_B_ADDR,
                BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            | false =>
              refine (readU64_congr_u fun i hi => (hNoRearm rfl).2.2.1 _ ?_ ?_).trans hEx'
              · rw [← Bool.not_eq_true, inMailbox_iff_u]
                cases d <;> (simp only [exitedAddr, RR_EXITED_A_ADDR, RR_EXITED_B_ADDR,
                  BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
              · rw [← Bool.not_eq_true, inCtx_iff]
                cases d <;> (simp only [Dom.other, exitedAddr, RR_EXITED_A_ADDR, RR_EXITED_B_ADDR,
                  BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          | switchOther _ =>
            rw [hOth] at hMti hExit hFault
            rcases ht'.cause with hC | hC
            · have h := hMti hC; simp only [hEx', show (1#64 : BitVec 64) = 0#64 ↔ False by decide, ↓reduceIte] at h; cases h
            · by_cases hEc : (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.mcause = CAUSE_ECALL_U
              · by_cases hEx7 : (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.regs 17#5 = SYS_EXIT
                · have h := hExit hEc hEx7; simp only [hEx', show (1#64 : BitVec 64) = 0#64 ↔ False by decide, ↓reduceIte] at h; cases h
                · by_cases hOwn : (afterClint (j0 + (m + 1)) mem r0 smps).irq.base.regs 17#5 =
                      (if d.other = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC)
                  · cases d with
                    | B => have h := hSend rfl hEc hOwn; split at h <;> cases h.1
                    | A => have h := hVer rfl hEc hOwn; dsimp only at h; split at h <;> cases h.1
                  · cases (hOther hEc hEx7 hOwn).1
              · have h := hFault hC hEc; simp only [hEx', show (1#64 : BitVec 64) = 0#64 ↔ False by decide, ↓reduceIte] at h; cases h
          | haltBoth _ => rw [PhysProofOS.PreemptStrict.afterClint_add (j0 + (m + 1)) n]; exact hPost
      · by_cases hlt : j0 + (m + 1) < j + n
        · exact .inr (.inl ⟨j, n, kind, ht, ho, hEnd, by omega, hlt⟩)
        · have heq : j0 + (m + 1) = j + n := by omega
          rw [heq]
          cases kind with
          | retSame _ _ => exact .inl hEnd
          | switchOther _ => exact hEnd.elim
          | haltBoth _ => exact .inr (.inr hEnd)
      · have hStay : afterClint (j0 + (m + 1)) mem r0 smps = afterClint (j0 + m) mem r0 smps := by
          rw [hNext]; exact PhysProofOS.PreemptStrict.halted_mie0_stays hHm.halted hHm.mie (fun _ => smps (j0 + m)) 1
        rw [hStay]; exact .inr (.inr hHm)
  intro m hRun
  rcases hInv m with ⟨hUm, _⟩ | ⟨j, n, _, _, ho, _, hj1, hj2⟩ | hHm
  · exact absurd (hUm.satp.symm.trans hRun.2) (by cases d <;> decide)
  · have hm := (ho.mode (j0 + m - j) (by omega)).1
    rw [← PhysProofOS.PreemptStrict.afterClint_add, show j + (j0 + m - j) = j0 + m by omega] at hm
    exact absurd (hm.symm.trans hRun.1) (by decide)
  · exact absurd (hHm.priv.symm.trans hRun.1) (by decide)

private theorem bv8_append_eq_u {w : Nat} {a1 a2 : BitVec w} {b1 b2 : BitVec 8}
    (h : a1 ++ b1 = a2 ++ b2) : a1 = a2 ∧ b1 = b2 := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun x => x.getLsbD (k + 8)) h
    simpa [BitVec.getLsbD_append, show ¬(k + 8 < 8) by omega, show k + 8 - 8 = k by omega] using h1
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun x => x.getLsbD k) h
    simpa [BitVec.getLsbD_append, hk] using h1

private theorem byte_of_readU32_eq_u {m1 m2 : BitVec 64 → BitVec 8} {a1 a2 : BitVec 64}
    (h : readU32 m1 a1 = readU32 m2 a2) (j : Nat) (hj : j < 4) :
    m1 (a1 + BitVec.ofNat 64 j) = m2 (a2 + BitVec.ofNat 64 j) := by
  unfold readU32 at h
  obtain ⟨h, h0⟩ := bv8_append_eq_u h
  obtain ⟨h, h1⟩ := bv8_append_eq_u h
  obtain ⟨h3, h2⟩ := bv8_append_eq_u h
  match j, hj with
  | 0, _ => simpa [BitVec.add_zero] using h0
  | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | _ + 4, h => omega

private theorem byte_of_readU64_eq_u {m1 m2 : BitVec 64 → BitVec 8} {a1 a2 : BitVec 64}
    (h : readU64 m1 a1 = readU64 m2 a2) (j : Nat) (hj : j < 8) :
    m1 (a1 + BitVec.ofNat 64 j) = m2 (a2 + BitVec.ofNat 64 j) := by
  unfold readU64 at h
  obtain ⟨h, h0⟩ := bv8_append_eq_u h
  obtain ⟨h, h1⟩ := bv8_append_eq_u h
  obtain ⟨h, h2⟩ := bv8_append_eq_u h
  obtain ⟨h, h3⟩ := bv8_append_eq_u h
  obtain ⟨h, h4⟩ := bv8_append_eq_u h
  obtain ⟨h, h5⟩ := bv8_append_eq_u h
  obtain ⟨h7, h6⟩ := bv8_append_eq_u h
  match j, hj with
  | 0, _ => simpa [BitVec.add_zero] using h0
  | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7 | _ + 8, h => omega

private def rrStepHiddenU (d : Dom) (a : BitVec 64) : Bool :=
  !(d.own a || inRRKernelFixed a || inMailbox a)

private theorem rrDomViewEq_to_rrSame_u {d : Dom} {m1 m2 : ClintState} (h : RRDomViewEq d m1 m2) :
    RRSame (rrStepHiddenU d) m1.irq.base.uartTx m2.irq.base.uartTx m1 m2 := by
  have hMem : ∀ a, inDram a = true → rrStepHiddenU d a = false → m1.irq.base.mem a = m2.irq.base.mem a := by
    intro a _ hVis
    unfold rrStepHiddenU inRRKernelFixed at hVis
    simp only [Bool.not_eq_false', Bool.or_eq_true] at hVis
    rcases hVis with ((hOwn | ((hRom | hPt) | hVf)) | hMb)
    · exact h.own a hOwn
    · have hb := (inRRRomBytes_iff a).mp hRom
      obtain ⟨idx, hidxEq⟩ : ∃ idx, idx = (a.toNat - 0x80000000) / 4 := ⟨_, rfl⟩
      obtain ⟨off, hoffEq⟩ : ∃ off, off = (a.toNat - 0x80000000) % 4 := ⟨_, rfl⟩
      have hAddr : a = rrPcOf idx + BitVec.ofNat 64 off := by
        apply BitVec.eq_of_toNat_eq; unfold rrPcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hAddr]
      exact byte_of_readU32_eq_u ((h.user1.rom idx (by omega)).trans (h.user2.rom idx (by omega)).symm) off (by omega)
    · rw [h.user1.pt a hPt, h.user2.pt a hPt]
    · unfold PhysProofOS.PreemptStrict.inVaultFixed STAGE3_VAULT_CANARY_ADDR STAGE3_VAULT_K1_ADDR STAGE3_VAULT_K2_ADDR at hVf
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, BitVec.le_def,
        BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat] at hVf
      rcases hVf with (hCan | hK1) | hK2
      · rw [hCan]; exact h.user1.canary.trans h.user2.canary.symm
      · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001020 := ⟨_, rfl⟩
        have he : a = STAGE3_VAULT_K1_ADDR + BitVec.ofNat 64 j := by
          apply BitVec.eq_of_toNat_eq; unfold STAGE3_VAULT_K1_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [he]; exact byte_of_readU64_eq_u (h.user1.k1.trans h.user2.k1.symm) j (by omega)
      · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001028 := ⟨_, rfl⟩
        have he : a = STAGE3_VAULT_K2_ADDR + BitVec.ofNat 64 j := by
          apply BitVec.eq_of_toNat_eq; unfold STAGE3_VAULT_K2_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [he]; exact byte_of_readU64_eq_u (h.user1.k2.trans h.user2.k2.symm) j (by omega)
    · exact h.mb a hMb
  have hPmp1 := h.user1.pmp; have hPmp2 := h.user2.pmp
  unfold stage3PmpActive at hPmp1 hPmp2
  exact {
    pc := h.pc, regs := h.regs, mem := hMem, uart := ⟨[], by simp, by simp⟩
    satp := h.user1.satp.trans h.user2.satp.symm
    mstatus := h.user1.mstatus.trans h.user2.mstatus.symm
    mtvec := h.user1.mtvec.trans h.user2.mtvec.symm
    trapCsrs := fun hM => absurd (h.user1.priv.symm.trans hM) (by decide)
    priv := h.user1.priv.trans h.user2.priv.symm
    halted := h.user1.running.1.trans h.user2.running.1.symm
    trapped := h.user1.running.2.trans h.user2.running.2.symm
    pmpcfg0 := hPmp1.1.trans hPmp2.1.symm
    pmpaddr0 := hPmp1.2.1.trans hPmp2.2.1.symm
    pmpaddr1 := hPmp1.2.2.1.trans hPmp2.2.2.1.symm
    pmpaddr2 := hPmp1.2.2.2.1.trans hPmp2.2.2.2.1.symm
    pmpaddr3 := hPmp1.2.2.2.2.1.trans hPmp2.2.2.2.2.1.symm
    pmpaddr4 := hPmp1.2.2.2.2.2.1.trans hPmp2.2.2.2.2.2.1.symm
    pmpaddr5 := hPmp1.2.2.2.2.2.2.1.trans hPmp2.2.2.2.2.2.2.1.symm
    pmpaddr6 := hPmp1.2.2.2.2.2.2.2.1.trans hPmp2.2.2.2.2.2.2.2.1.symm
    pmpaddr7 := hPmp1.2.2.2.2.2.2.2.2.trans hPmp2.2.2.2.2.2.2.2.2.symm
    mie := h.user1.mie.trans h.user2.mie.symm
    soft := h.user1.soft.trans h.user2.soft.symm
    msip := h.user1.msip.trans h.user2.msip.symm
    offset := h.user1.offset.trans h.user2.offset.symm
    mscratch := h.user1.mscratch.trans h.user2.mscratch.symm }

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
  have hViewN := B_learns_only_the_mailbox_no_timer hR1 hR2 hB r0 r0' smps1 smps2 s1 s2 N h1 h2 hMb
  have hUartN : ∀ n, n ≤ N →
      (afterClint (s1 n) mem1 r0 smps1).irq.base.uartTx =
      (afterClint (s2 n) mem2 r0' smps2).irq.base.uartTx := by
    intro n
    induction n with
    | zero =>
      intro _
      have hb1 := rr_boot_userA mem1 hR1 r0 smps1
      have hb2 := rr_boot_userA mem2 hR2 r0' smps2
      have hV1 := rrBootInitMem_vault_sched_ctx mem1
      have hV2 := rrBootInitMem_vault_sched_ctx mem2
      have hG1 := rr_uart_gap_no_execB r0 smps1
        (running_ge_boot_u hR1 r0 smps1 h1.first.1.1) hb1.1 h1.first.1.1 (fun i _ hi => h1.first.2 i hi)
      have hG2 := rr_uart_gap_no_execB r0' smps2
        (running_ge_boot_u hR2 r0' smps2 h2.first.1.1) hb2.1 h2.first.1.1 (fun i _ hi => h2.first.2 i hi)
      rw [hG1, hG2, hb1.2.2.2.2.1, hb2.2.2.2.2.1, hb1.2.2.2.1, hb2.2.2.2.1,
          hV1.2.2.2.2.1, hV2.2.2.2.2.1, readU64_tag_of_mb_eq (hMb 0 (Nat.zero_le N))]
    | succ n ih =>
      intro hn
      have hUartPrev := ih (by omega)
      have hView := B_learns_only_the_mailbox_no_timer hR1 hR2 hB r0 r0' smps1 smps2 s1 s2 n
        (h1.take (by omega)) (h2.take (by omega)) (fun i hi => hMb i (by omega))
      have e1 := h1.exec n (by omega); have e2 := h2.exec n (by omega)
      have n1 := h1.next n hn; have n2 := h2.next n hn
      have hSame0 := rrDomViewEq_to_rrSame_u hView
      have hHid : ∀ a, Dom.B.own a = true → rrStepHiddenU .B a = false := fun a ha => by
        unfold rrStepHiddenU; simp [ha]
      have hSame1 := rr_stepUserSame hHid hView.user1 hView.user2 hSame0
        (smps1 (s1 n)) (smps2 (s2 n)) (e1.2.trans e2.2.symm)
      have hStep1 := rr_stepUser hView.user1 (smps1 (s1 n))
      have hStep2 := rr_stepUser hView.user2 (smps2 (s2 n))
      have hN1 : afterClint (s1 n + 1) mem1 r0 smps1 = stepClint (smps1 (s1 n)) (afterClint (s1 n) mem1 r0 smps1) := by
        rw [PhysProofOS.PreemptStrict.afterClint_add]; rfl
      have hN2 : afterClint (s2 n + 1) mem2 r0' smps2 = stepClint (smps2 (s2 n)) (afterClint (s2 n) mem2 r0' smps2) := by
        rw [PhysProofOS.PreemptStrict.afterClint_add]; rfl
      rw [← hN1, ← hN2] at hSame1
      rw [← hN1] at hStep1; rw [← hN2] at hStep2
      have hMb1 : ∀ a, inMailbox a = true →
          (afterClint (s1 n + 1) mem1 r0 smps1).irq.base.mem a =
          (afterClint (s2 n + 1) mem2 r0' smps2).irq.base.mem a := fun a ha => by
        rw [hStep1.2.1 a (inMailbox_disj_data_u .B ha), hStep2.2.1 a (inMailbox_disj_data_u .B ha)]
        exact hView.mb a ha
      have hTag1Eq := readU64_tag_of_mb_eq hMb1
      have hTagNextEq := readU64_tag_of_mb_eq (hMb (n + 1) hn)
      have hUart1Eq : (afterClint (s1 n + 1) mem1 r0 smps1).irq.base.uartTx =
          (afterClint (s2 n + 1) mem2 r0' smps2).irq.base.uartTx := by
        rw [hStep1.2.2.1, hStep2.2.2.1, hUartPrev]
      rcases hStep1.1 with hU1 | hTr1
      · have hU2 : RRUserState .B (afterClint (s2 n + 1) mem2 r0' smps2) := by
          rcases hStep2.1 with hu2 | htr2
          · exact hu2
          · exact absurd (hU1.priv.symm.trans (hSame1.priv.trans htr2.priv)) (by decide)
        have hG1 := rr_uart_gap_no_execB r0 smps1 (by have := n1.1; omega)
          hU1 n1.2.1.1 (fun i hi1 hi2 => n1.2.2 i (by omega) hi2)
        have hG2 := rr_uart_gap_no_execB r0' smps2 (by have := n2.1; omega)
          hU2 n2.2.1.1 (fun i hi1 hi2 => n2.2.2 i (by omega) hi2)
        rw [hG1, hG2, hUart1Eq, hTag1Eq, hTagNextEq]
      · have hTr2 : RRTrapState .B (afterClint (s2 n + 1) mem2 r0' smps2) := by
          rcases hStep2.1 with hu2 | htr2
          · exact absurd (hTr1.priv.symm.trans (hSame1.priv.trans hu2.priv)) (by decide)
          · exact htr2
        have hTrCsrs := hSame1.trapCsrs hTr1.priv
        obtain ⟨m1, kind1, ho1, hPost1, hMti1, hExit1, hFault1, _, hVer1, hOther1⟩ :=
          rr_trap_handles hTr1 (fun i => smps1 (s1 n + 1 + i))
        obtain ⟨m2, kind2, ho2, hPost2, _, _, _, _, hVer2, hOther2⟩ :=
          rr_trap_handles hTr2 (fun i => smps2 (s2 n + 1 + i))
        have hLe1 : s1 n + 1 + m1 ≤ s1 (n + 1) := Classical.byContradiction fun hgt => by
          have hm := (ho1.mode (s1 (n + 1) - (s1 n + 1)) (by omega)).1
          rw [← PhysProofOS.PreemptStrict.afterClint_add, show s1 n + 1 + (s1 (n + 1) - (s1 n + 1)) = s1 (n + 1) by omega] at hm
          exact absurd (hm.symm.trans n1.2.1.1.1) (by decide)
        have hLe2 : s2 n + 1 + m2 ≤ s2 (n + 1) := Classical.byContradiction fun hgt => by
          have hm := (ho2.mode (s2 (n + 1) - (s2 n + 1)) (by omega)).1
          rw [← PhysProofOS.PreemptStrict.afterClint_add, show s2 n + 1 + (s2 (n + 1) - (s2 n + 1)) = s2 (n + 1) by omega] at hm
          exact absurd (hm.symm.trans n2.2.1.1.1) (by decide)
        have hNeMti1 : (afterClint (s1 n + 1) mem1 r0 smps1).irq.base.mcause ≠ PhysProofOS.PreemptStrict.CAUSE_MTI := by
          rw [hN1]; exact rr_stepUser_noIrq_ne_mti hView.user1 (smps1 (s1 n)) e1.2 (by rw [← hN1]; exact hTr1.priv)
        have hNotSw1 : ∀ parked, kind1 ≠ .switchOther parked := fun parked hK => by
          subst hK
          have hP : parked = true := by
            rcases hTr1.cause with hC | hC
            · exact absurd hC hNeMti1
            · by_cases hEc : (afterClint (s1 n + 1) mem1 r0 smps1).irq.base.mcause = CAUSE_ECALL_U
              · by_cases hEx : (afterClint (s1 n + 1) mem1 r0 smps1).irq.base.regs 17#5 = SYS_EXIT
                · have h := hExit1 hEc hEx; split at h <;> cases h; rfl
                · by_cases hOwn : (afterClint (s1 n + 1) mem1 r0 smps1).irq.base.regs 17#5 = SYS_IPC_VERIFY_MAC
                  · have h := hVer1 rfl hEc hOwn; dsimp only at h; split at h <;> cases h.1
                  · cases (hOther1 hEc hEx hOwn).1
              · have h := hFault1 hC hEc; split at h <;> cases h; rfl
          subst hP
          obtain ⟨hUo, hExB, _⟩ := hPost1
          rw [← PhysProofOS.PreemptStrict.afterClint_add] at hUo hExB
          have hNev := rr_parked_never_runs_u r0 smps1 .B hUo hExB (s1 (n + 1) - (s1 n + 1 + m1))
          rw [show s1 n + 1 + m1 + (s1 (n + 1) - (s1 n + 1 + m1)) = s1 (n + 1) by omega] at hNev
          exact hNev n1.2.1.1
        have hNotHalt1 : ∀ ce, kind1 ≠ .haltBoth ce := fun ce hK => by
          subst hK; rw [← PhysProofOS.PreemptStrict.afterClint_add] at hPost1
          have hStay : afterClint (s1 (n + 1)) mem1 r0 smps1 = afterClint (s1 n + 1 + m1) mem1 r0 smps1 := by
            rw [show s1 (n + 1) = (s1 n + 1 + m1) + (s1 (n + 1) - (s1 n + 1 + m1)) by omega,
                PhysProofOS.PreemptStrict.afterClint_add]
            exact PhysProofOS.PreemptStrict.halted_mie0_stays hPost1.halted hPost1.mie _ _
          have hPriv : (afterClint (s1 (n + 1)) mem1 r0 smps1).irq.base.privMode = PRIV_M := by
            rw [hStay]; exact hPost1.priv
          exact absurd (hPriv.symm.trans n1.2.1.1.1) (by decide)
        have hEc1 : (afterClint (s1 n + 1) mem1 r0 smps1).irq.base.mcause = CAUSE_ECALL_U := by
          rcases hTr1.cause with hC | hC
          · exact absurd hC hNeMti1
          · exact Classical.byContradiction fun hNe => by
              have h := hFault1 hC hNe; split at h
              · exact hNotSw1 true h
              · exact hNotHalt1 false h
        have hNoEx1 : (afterClint (s1 n + 1) mem1 r0 smps1).irq.base.regs 17#5 ≠ SYS_EXIT := by
          intro hEx; have h := hExit1 hEc1 hEx; split at h
          · exact hNotSw1 true h
          · exact hNotHalt1 true h
        have hEc2 : (afterClint (s2 n + 1) mem2 r0' smps2).irq.base.mcause = CAUSE_ECALL_U :=
          hTrCsrs.2.1.symm.trans hEc1
        have hNoEx2 : (afterClint (s2 n + 1) mem2 r0' smps2).irq.base.regs 17#5 ≠ SYS_EXIT := by
          rw [← hSame1.regs]; exact hNoEx1
        have hSameTxt : ∃ txt, kind1 = .retSame false txt ∧ kind2 = .retSame false txt := by
          by_cases hOwn1 : (afterClint (s1 n + 1) mem1 r0 smps1).irq.base.regs 17#5 = SYS_IPC_VERIFY_MAC
          · have hOwn2 : (afterClint (s2 n + 1) mem2 r0' smps2).irq.base.regs 17#5 = SYS_IPC_VERIFY_MAC := by
              rw [← hSame1.regs]; exact hOwn1
            have hV1 := hVer1 rfl hEc1 hOwn1
            have hV2 := hVer2 rfl hEc2 hOwn2
            dsimp only at hV1 hV2
            have hMsg1Eq := readU64_msg_of_mb_eq hMb1
            have hA0Eq : (afterClint (s1 n + 1) mem1 r0 smps1).irq.base.regs 10#5 =
                (afterClint (s2 n + 1) mem2 r0' smps2).irq.base.regs 10#5 := congrFun hSame1.regs 10#5
            rw [← hMsg1Eq, ← hTag1Eq, ← hA0Eq] at hV2
            split at hV1
            · rename_i hCond; simp only [hCond] at hV2; exact ⟨[], hV1.1, hV2.1⟩
            · rename_i hCond; simp only [hCond] at hV2; exact ⟨_, hV1.1, hV2.1⟩
          · have hOwn2 : (afterClint (s2 n + 1) mem2 r0' smps2).irq.base.regs 17#5 ≠ SYS_IPC_VERIFY_MAC := by
              rw [← hSame1.regs]; exact hOwn1
            exact ⟨[], (hOther1 hEc1 hNoEx1 hOwn1).1, (hOther2 hEc2 hNoEx2 hOwn2).1⟩
        obtain ⟨txt, hK1, hK2⟩ := hSameTxt
        subst hK1; subst hK2
        rw [← PhysProofOS.PreemptStrict.afterClint_add] at hPost1 hPost2
        obtain ⟨_, _, _, _, hUartRet1, _, _, _, _⟩ := ho1.post
        obtain ⟨_, _, _, _, hUartRet2, _, _, _, _⟩ := ho2.post
        rw [← PhysProofOS.PreemptStrict.afterClint_add] at hUartRet1 hUartRet2
        have hTagRet1 : readU64 (afterClint (s1 n + 1 + m1) mem1 r0 smps1).irq.base.mem STAGE3_IPC_TAG_ADDR =
            readU64 (afterClint (s1 n + 1) mem1 r0 smps1).irq.base.mem STAGE3_IPC_TAG_ADDR :=
          readU64_tag_of_mb_eq fun a ha => by
            rw [PhysProofOS.PreemptStrict.afterClint_add]; exact rr_outcome_domB_mb_u ho1 a ha
        have hTagRet2 : readU64 (afterClint (s2 n + 1 + m2) mem2 r0' smps2).irq.base.mem STAGE3_IPC_TAG_ADDR =
            readU64 (afterClint (s2 n + 1) mem2 r0' smps2).irq.base.mem STAGE3_IPC_TAG_ADDR :=
          readU64_tag_of_mb_eq fun a ha => by
            rw [PhysProofOS.PreemptStrict.afterClint_add]; exact rr_outcome_domB_mb_u ho2 a ha
        have hG1 := rr_uart_gap_no_execB r0 smps1 hLe1 hPost1 n1.2.1.1
          (fun i hi1 hi2 => n1.2.2 i (by have := ho1.pos; omega) hi2)
        have hG2 := rr_uart_gap_no_execB r0' smps2 hLe2 hPost2 n2.2.1.1
          (fun i hi1 hi2 => n2.2.2 i (by have := ho2.pos; omega) hi2)
        rw [hG1, hG2, hUartRet1, hUartRet2, hUart1Eq, hTagRet1, hTagRet2, hTag1Eq, hTagNextEq]
  exact ⟨hViewN, hUartN N (Nat.le_refl _)⟩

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
  obtain ⟨s2, h2, hLe⟩ :=
    B_gets_equally_far hR1 hR2 hB r0 r0' hS2 s1 N h1 hBound (fun i s2' hi => hMb i s2' (Nat.le_of_lt hi))
  obtain ⟨hView, hUart⟩ :=
    B_learns_only_the_mailbox_and_uart_no_timer hR1 hR2 hB r0 r0' smps1 smps2 s1 s2 N h1 h2
      (fun i hi => hMb i s2 hi (h2.take hi))
  exact ⟨s2, h2, hLe, hView, hUart⟩

/-! ### 2.5 Reusable U-Mode Step, Switch-Arm & Dual-Loop Helpers -/

private def uCanon (d : Dom) : Stage3State :=
  { mem := PhysProofOS.PreemptStrict.cleanPtMem, satp := d.satp, privMode := PRIV_U,
    mstatus := 0x0000000A00000080#64, mtvec := RR_TRAP_HANDLER_PC,
    pmpcfg0 := STAGE3_PMPCFG0, pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1,
    pmpaddr2 := STAGE3_PMPADDR2, pmpaddr3 := STAGE3_PMPADDR3, pmpaddr4 := STAGE3_PMPADDR4,
    pmpaddr5 := STAGE3_PMPADDR5, pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7 }

private theorem u_trans_code {d : Dom} {st : Stage3State} (hSatp : st.satp = d.satp)
    (hPmp : stage3PmpActive st) (hPriv : st.privMode = PRIV_U) (hMs : st.mstatus = 0x0000000A00000080#64)
    (hPt : ∀ a, PhysProofOS.PreemptStrict.inPtPages a = true → st.mem a = PhysProofOS.PreemptStrict.cleanPtMem a)
    {idx : Nat} (hIdx : idx < 12) :
    translateStage3 st ((if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx)) 4 .exec =
    .ok ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) := by
  have hEq := PhysProofOS.PreemptStrict.preempt_translate_same (t := uCanon d) hSatp hPmp hPriv hMs hPt rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ _ => rfl)
    ((if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx)) 4 .exec
  rw [hEq]
  cases d with
  | A =>
    have key : ∀ i : Fin 12, translateStage3 (uCanon .A) (DOMA_VA_CODE + BitVec.ofNat 64 (4 * i.val)) 4 .exec =
        .ok (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i.val)) := by decide +kernel
    exact key ⟨idx, hIdx⟩
  | B =>
    have key : ∀ i : Fin 12, translateStage3 (uCanon .B) (DOMB_VA_CODE + BitVec.ofNat 64 (4 * i.val)) 4 .exec =
        .ok (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i.val)) := by decide +kernel
    exact key ⟨idx, hIdx⟩

private theorem u_trans_data_read {d : Dom} {st : Stage3State} (hSatp : st.satp = d.satp)
    (hPmp : stage3PmpActive st) (hPriv : st.privMode = PRIV_U) (hMs : st.mstatus = 0x0000000A00000080#64)
    (hPt : ∀ a, PhysProofOS.PreemptStrict.inPtPages a = true → st.mem a = PhysProofOS.PreemptStrict.cleanPtMem a) :
    translateStage3 st (if d = .A then 0x3000#64 else 0x5000#64) 1 .read =
    .ok (if d = .A then 0x80003000#64 else 0x80005000#64) := by
  have hEq := PhysProofOS.PreemptStrict.preempt_translate_same (t := uCanon d) hSatp hPmp hPriv hMs hPt rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ _ => rfl)
    (if d = .A then 0x3000#64 else 0x5000#64) 1 .read
  rw [hEq]; cases d <;> decide +kernel

private theorem u_dom_code_word {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (k : Nat) (d : Dom)
    {idx : Nat} (hIdx : idx < 12) :
    readU32 (afterClint k mem r0 smps).irq.base.mem
      ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) =
    readU32 mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) := by
  refine readU32_congr_u fun j hj => (roundRobin_integrity mem hRom r0 smps k).1 _ ?_
  cases d
  · left
    simp only [↓reduceIte, Dom.code, inDomACode, DOMA_CODE_BASE, Bool.and_eq_true,
      decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · right; left
    simp only [show (Dom.B = Dom.A) = False by decide, ↓reduceIte, Dom.code, inDomBCode,
      DOMB_CODE_BASE, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add,
      BitVec.toNat_ofNat]; omega

private theorem u_umode_clint_none {d : Dom} {m : ClintState} (h : RRUserState d m) :
    clintAccess m.irq.base = none := by
  unfold clintAccess
  cases fetchWord m.irq.base with
  | none => rfl
  | some w =>
    dsimp only
    cases hda : dataAccessOf m.irq.base (decodeStage3 w) with
    | none => rfl
    | some a =>
      have hw : a.width = 1 ∨ a.width = 2 ∨ a.width = 4 ∨ a.width = 8 := by
        cases hdec : decodeStage3 w with
        | base b => rw [hdec] at hda; cases b <;> simp only [dataAccessOf, Option.some.injEq, reduceCtorEq] at hda <;> (subst hda; simp)
        | _ => rw [hdec] at hda; simp only [dataAccessOf, reduceCtorEq] at hda
      have hDv : (bumpDataWalk (PhysProofISA.Stage3Clint.running m.irq.base)).dataView =
          bumpDataWalk (PhysProofISA.Stage3Clint.running m.irq.base) := by
        unfold Stage3State.dataView PhysProofISA.Stage3Clint.running bumpWalk bumpDataWalk
        split <;> split <;> rw [effectivePriv_of_mprv (by rw [h.mstatus]; decide)]
      have hB : ∃ c k, bumpDataWalk (PhysProofISA.Stage3Clint.running m.irq.base) =
          { m.irq.base with mcycle := c, mmuWalks := k } := by
        unfold PhysProofISA.Stage3Clint.running bumpWalk bumpDataWalk
        split <;> split <;> exact ⟨_, _, rfl⟩
      obtain ⟨c, k, hck⟩ := hB
      dsimp only; rw [hDv, hck]
      cases ht : translateStage3 { m.irq.base with mcycle := c, mmuWalks := k } a.va a.width a.acc with
      | ok pa =>
        have hOwn := (PhysProofOS.PreemptStrict.preempt_translate_user h.satp h.pmp h.priv h.mstatus h.pt a.va a.width a.acc hw ht).1 0 (by omega)
        rw [BitVec.add_zero] at hOwn
        have hGe : 0x80000000 ≤ pa.toNat := by
          cases d <;> (simp only [Dom.own, Dom.code, Dom.data, inDomACode, inDomAData, inDomBCode, inDomBData,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at hOwn; omega)
        have hNc : clintAt pa a.width = none := by
          unfold clintAt
          have hne : ∀ x : BitVec 64, x.toNat < 0x80000000 → pa ≠ x := fun x hx e => by subst e; omega
          repeat' (first | split | rfl | exact absurd ‹_› (hne _ (by decide)))
        simp [hNc]
      | _ => rfl

private theorem u_umode_irq_none {d : Dom} {m : ClintState} (h : RRUserState d m) :
    irqAccess m.irq.base = none := by
  unfold irqAccess
  cases fetchWord m.irq.base with
  | none => rfl
  | some w =>
    dsimp only
    cases csrAccessOf m.irq.base (decodeStage3 w) with
    | none => rfl
    | some _ => simp [h.priv, show (PRIV_U == PRIV_M) = false by decide]

private theorem u_step_execBody {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {idx : Nat} (hIdx : idx < 12)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx))
    {w : BitVec 32} (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) = w) :
    ∃ mw,
      let stf := { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw }
      stepClint i m = { m with irq := { m.irq with base := s3ExecBody m.irq.base stf w (decodeStage3 w) } } := by
  obtain ⟨mw, hbw⟩ := PhysProofOS.Isolation.bumpWalk_eq { m.irq.base with mcycle := m.irq.base.mcycle + 1 }
  have hTaken : m.irq.taken (m.lines i) = none := by
    have hMtime : m.mtime i = i.tick := by unfold ClintState.mtime; rw [h.offset, BitVec.add_zero]
    have hLines : m.lines i = i.ext ++ BitVec.ofBool (!BitVec.ult i.tick m.mtimecmp) ++ 0#1 := by
      unfold ClintState.lines; rw [hMtime, h.msip]
    have hPend : m.irq.pending (m.lines i) = 0#64 := by
      unfold IrqState.pending IrqState.mip
      rw [h.soft, BitVec.zero_or, h.mie, hLines, hNoIrq]
      have hKey : ∀ e : BitVec 1, lineBits (e ++ BitVec.ofBool (!true) ++ 0#1) &&& 0x80#64 = 0#64 := by decide
      exact hKey i.ext
    unfold IrqState.taken irqOn; rw [h.priv, h.mstatus, hPend]; decide
  refine ⟨mw, ?_⟩
  rw [stepClint_of_none (u_umode_clint_none h)]
  unfold stepIrq; rw [h.running.1, hTaken]; dsimp only; rw [u_umode_irq_none h]
  have hTr : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw } m.irq.base.pc 4 .exec =
      .ok ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) := by
    rw [hPc]; exact u_trans_code h.satp h.pmp h.priv h.mstatus h.pt hIdx
  have hDr : inDramRange ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) 4 = true := by
    cases d with
    | A =>
      have key : ∀ j : Fin 12, inDramRange (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * j.val)) 4 = true := by decide +kernel
      exact key ⟨idx, hIdx⟩
    | B =>
      have key : ∀ j : Fin 12, inDramRange (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * j.val)) 4 = true := by decide +kernel
      exact key ⟨idx, hIdx⟩
  have hStop : m.irq.base.stopped = false := h.running.1
  rw [stepStage3_eq_execBody m.irq.base _ _ w hStop hbw hTr hDr hW]; rfl

private theorem u_step_addi {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {idx : Nat} (hIdx : idx < 12)
    {rd rs1 : BitVec 5} {imm : BitVec 12} (hRd : rd ≠ 0#5)
    (hDec : decodeStage3 (encAddi rd rs1 imm) = .base (.addi rd rs1 imm))
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx))
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) = encAddi rd rs1 imm) :
    RRUserState d (stepClint i m) ∧
    (stepClint i m).irq.base.pc = m.irq.base.pc + 4#64 ∧
    (stepClint i m).irq.base.regs rd = (if rs1 == 0#5 then 0#64 else m.irq.base.regs rs1) + imm.signExtend 64 ∧
    (∀ r, r ≠ rd → (stepClint i m).irq.base.regs r = m.irq.base.regs r) ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mw, hStep⟩ := u_step_execBody h i hNoIrq hIdx hPc hW
  rw [hDec] at hStep; unfold s3ExecBody readReg3 at hStep; dsimp only at hStep
  have hU : RRUserState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | htr
    · exact hu
    · rw [hStep] at htr
      have hp : (writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw } rd
          ((if rs1 == 0#5 then 0#64 else m.irq.base.regs rs1) + imm.signExtend 64)).privMode = PRIV_U :=
        (writeReg3_priv_u _ _ _).trans h.priv
      exact absurd (hp.symm.trans htr.priv) (by decide)
  rw [hStep] at hU ⊢
  refine ⟨hU, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  · intro r hr; simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hr]
  · simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte]
  · simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte]

private theorem u_step_lui {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {idx : Nat} (hIdx : idx < 12)
    {rd : BitVec 5} {imm20 : BitVec 20} (hRd : rd ≠ 0#5)
    (hDec : decodeStage3 (encLui rd imm20) = .base (.lui rd imm20))
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx))
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) = encLui rd imm20) :
    RRUserState d (stepClint i m) ∧
    (stepClint i m).irq.base.pc = m.irq.base.pc + 4#64 ∧
    (stepClint i m).irq.base.regs rd = (imm20 ++ 0#12).signExtend 64 ∧
    (∀ r, r ≠ rd → (stepClint i m).irq.base.regs r = m.irq.base.regs r) ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mw, hStep⟩ := u_step_execBody h i hNoIrq hIdx hPc hW
  rw [hDec] at hStep; unfold s3ExecBody at hStep; dsimp only at hStep
  have hU : RRUserState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | htr
    · exact hu
    · rw [hStep] at htr
      have hp : (writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw } rd
          ((imm20 ++ 0#12).signExtend 64)).privMode = PRIV_U := (writeReg3_priv_u _ _ _).trans h.priv
      exact absurd (hp.symm.trans htr.priv) (by decide)
  rw [hStep] at hU ⊢
  refine ⟨hU, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  · intro r hr; simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hr]
  · simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte]
  · simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte]

private theorem u_step_lbu_data {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {idx : Nat} (hIdx : idx < 12)
    {rd rs1 : BitVec 5} (hRd : rd ≠ 0#5) (hRs1 : rs1 ≠ 0#5)
    (hBase : m.irq.base.regs rs1 = if d = .A then 0x3000#64 else 0x5000#64)
    (hDec : decodeStage3 (encLbu rd rs1 0#12) = .base (.lbu rd rs1 0#12))
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx))
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) = encLbu rd rs1 0#12) :
    RRUserState d (stepClint i m) ∧
    (stepClint i m).irq.base.pc = m.irq.base.pc + 4#64 ∧
    (stepClint i m).irq.base.regs rd = (m.irq.base.mem (if d = .A then 0x80003000#64 else 0x80005000#64)).zeroExtend 64 ∧
    (∀ r, r ≠ rd → (stepClint i m).irq.base.regs r = m.irq.base.regs r) ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mw, hStep⟩ := u_step_execBody h i hNoIrq hIdx hPc hW
  rw [hDec] at hStep; unfold s3ExecBody readReg3 doLoad3 at hStep; dsimp only at hStep
  obtain ⟨kd, hkd⟩ := PhysProofOS.Isolation.bumpDataWalk_eq { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := mw }
  have hVa : (if rs1 == 0#5 then 0#64 else m.irq.base.regs rs1) + (0#12 : BitVec 12).signExtend 64 =
      (if d = .A then 0x3000#64 else 0x5000#64) := by
    rw [beq_false_of_ne hRs1]; simp only [Bool.false_eq_true, ↓reduceIte, hBase,
      show (0#12 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
  have hDv : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := kd } : Stage3State).dataView =
      { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := kd } := by
    unfold Stage3State.dataView; rw [effectivePriv_of_mprv (by rw [h.mstatus]; decide)]
  have hTr : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := kd }
      (if d = .A then 0x3000#64 else 0x5000#64) 1 .read = .ok (if d = .A then 0x80003000#64 else 0x80005000#64) :=
    u_trans_data_read h.satp h.pmp h.priv h.mstatus h.pt
  have hLb : loadBytePhys3 { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := kd }
      (if d = .A then 0x80003000#64 else 0x80005000#64) =
      some (m.irq.base.mem (if d = .A then 0x80003000#64 else 0x80005000#64)) := by
    unfold loadBytePhys3
    have h1 : (UART0_BASE <= (if d = .A then 0x80003000#64 else 0x80005000#64) &&
        (if d = .A then 0x80003000#64 else 0x80005000#64) < UART0_BASE + 8#64) = false := by cases d <;> decide
    have h2 : inDram (if d = .A then 0x80003000#64 else 0x80005000#64) = true := by cases d <;> decide
    rw [h1, h2]; rfl
  rw [hkd, hVa, hDv, hTr] at hStep; dsimp only at hStep; rw [hLb] at hStep; dsimp only at hStep
  have hU : RRUserState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | htr
    · exact hu
    · rw [hStep] at htr
      have hp : (writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1, mmuWalks := kd } rd
          ((m.irq.base.mem (if d = .A then 0x80003000#64 else 0x80005000#64)).zeroExtend 64)).privMode = PRIV_U :=
        (writeReg3_priv_u _ _ _).trans h.priv
      exact absurd (hp.symm.trans htr.priv) (by decide)
  rw [hStep] at hU ⊢
  refine ⟨hU, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  · intro r hr; simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hr]
  · simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte]
  · simp only [writeReg3, beq_false_of_ne hRd, Bool.false_eq_true, ↓reduceIte]

private theorem u_step_beq_x0 {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {idx : Nat} (hIdx : idx < 12)
    {rs1 : BitVec 5} {off : BitVec 13} (hRs1 : rs1 ≠ 0#5)
    (hDec : decodeStage3 (encBeq rs1 0#5 off) = .base (.beq rs1 0#5 off))
    (hAlign : jumpMisaligned (m.irq.base.pc + off.signExtend 64) = false)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx))
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) = encBeq rs1 0#5 off) :
    RRUserState d (stepClint i m) ∧
    (stepClint i m).irq.base.pc = (if m.irq.base.regs rs1 == 0#64 then m.irq.base.pc + off.signExtend 64 else m.irq.base.pc + 4#64) ∧
    (stepClint i m).irq.base.regs = m.irq.base.regs ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mw, hStep⟩ := u_step_execBody h i hNoIrq hIdx hPc hW
  rw [hDec] at hStep; unfold s3ExecBody readReg3 at hStep; dsimp only at hStep
  rw [beq_false_of_ne hRs1] at hStep
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hAlign, Bool.and_false] at hStep
  have hU : RRUserState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | htr
    · exact hu
    · rw [hStep] at htr; exact absurd (h.priv.symm.trans htr.priv) (by decide)
  rw [hStep] at hU ⊢
  exact ⟨hU, rfl, rfl, rfl, rfl, rfl⟩

private theorem u_step_bne_x0 {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {idx : Nat} (hIdx : idx < 12)
    {rs1 : BitVec 5} {off : BitVec 13} (hRs1 : rs1 ≠ 0#5)
    (hDec : decodeStage3 (encBne rs1 0#5 off) = .base (.bne rs1 0#5 off))
    (hAlign : jumpMisaligned (m.irq.base.pc + off.signExtend 64) = false)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx))
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) = encBne rs1 0#5 off) :
    RRUserState d (stepClint i m) ∧
    (stepClint i m).irq.base.pc = (if m.irq.base.regs rs1 != 0#64 then m.irq.base.pc + off.signExtend 64 else m.irq.base.pc + 4#64) ∧
    (stepClint i m).irq.base.regs = m.irq.base.regs ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mw, hStep⟩ := u_step_execBody h i hNoIrq hIdx hPc hW
  rw [hDec] at hStep; unfold s3ExecBody readReg3 at hStep; dsimp only at hStep
  rw [beq_false_of_ne hRs1] at hStep
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hAlign, Bool.and_false] at hStep
  have hU : RRUserState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | htr
    · exact hu
    · rw [hStep] at htr; exact absurd (h.priv.symm.trans htr.priv) (by decide)
  rw [hStep] at hU ⊢
  exact ⟨hU, rfl, rfl, rfl, rfl, rfl⟩

private theorem u_step_jal0 {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {idx : Nat} (hIdx : idx < 12)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx))
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) = RR_JAL0_WORD) :
    RRUserState d (stepClint i m) ∧
    (stepClint i m).irq.base.pc = m.irq.base.pc ∧
    (stepClint i m).irq.base.regs = m.irq.base.regs ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mw, hStep⟩ := u_step_execBody h i hNoIrq hIdx hPc hW
  have hDec : decodeStage3 RR_JAL0_WORD = .base (.jal 0#5 0#21) := by decide
  rw [hDec] at hStep; unfold s3ExecBody at hStep; dsimp only at hStep
  have hAdd : m.irq.base.pc + BitVec.signExtend 64 (0#21 : BitVec 21) = m.irq.base.pc := by
    rw [show BitVec.signExtend 64 (0#21 : BitVec 21) = 0#64 by decide, BitVec.add_zero]
  have hMis : jumpMisaligned m.irq.base.pc = false := by
    rw [hPc]; cases d with
    | A =>
      have key : ∀ j : Fin 12, jumpMisaligned (DOMA_VA_CODE + BitVec.ofNat 64 (4 * j.val)) = false := by decide +kernel
      exact key ⟨idx, hIdx⟩
    | B =>
      have key : ∀ j : Fin 12, jumpMisaligned (DOMB_VA_CODE + BitVec.ofNat 64 (4 * j.val)) = false := by decide +kernel
      exact key ⟨idx, hIdx⟩
  simp only [hAdd, hMis, Bool.false_eq_true, ↓reduceIte, writeReg3, beq_self_eq_true] at hStep
  have hU : RRUserState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | htr
    · exact hu
    · rw [hStep] at htr; exact absurd (h.priv.symm.trans htr.priv) (by decide)
  rw [hStep] at hU ⊢
  exact ⟨hU, rfl, rfl, rfl, rfl, rfl⟩

private theorem u_step_ecall {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {idx : Nat} (hIdx : idx < 12)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx))
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) = encEcall) :
    RRTrapState d (stepClint i m) ∧
    (stepClint i m).irq.base.mepc = m.irq.base.pc ∧
    (stepClint i m).irq.base.mcause = CAUSE_ECALL_U ∧
    (stepClint i m).irq.base.regs = m.irq.base.regs ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mw, hStep⟩ := u_step_execBody h i hNoIrq hIdx hPc hW
  have hDec : decodeStage3 encEcall = .base .ecall := by decide
  rw [hDec] at hStep; unfold s3ExecBody at hStep; dsimp only at hStep
  simp only [h.priv, beq_self_eq_true, ↓reduceIte] at hStep
  have hNz : (m.irq.base.mtvec != 0#64) = true := by rw [h.mtvec]; decide
  have hTr : RRTrapState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | htr
    · have hp : (stepClint i m).irq.base.privMode = PRIV_M := by rw [hStep]; unfold trap3; simp only [hNz, ↓reduceIte]
      exact absurd (hp.symm.trans hu.priv) (by decide)
    · exact htr
  refine ⟨hTr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rw [hStep]; try (unfold trap3; simp only [hNz, ↓reduceIte]))

private theorem u_step_ebreak {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {idx : Nat} (hIdx : idx < 12)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx))
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) = encEbreak) :
    RRTrapState d (stepClint i m) ∧
    (stepClint i m).irq.base.mepc = m.irq.base.pc ∧
    (stepClint i m).irq.base.mcause = CAUSE_BREAKPOINT ∧
    (stepClint i m).irq.base.regs = m.irq.base.regs ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).irq.base.uartTx = m.irq.base.uartTx ∧
    (stepClint i m).mtimecmp = m.mtimecmp := by
  obtain ⟨mw, hStep⟩ := u_step_execBody h i hNoIrq hIdx hPc hW
  have hDec : decodeStage3 encEbreak = .base .ebreak := by decide
  rw [hDec] at hStep; unfold s3ExecBody at hStep; dsimp only at hStep
  have hNz : (m.irq.base.mtvec != 0#64) = true := by rw [h.mtvec]; decide
  have hTr : RRTrapState d (stepClint i m) := by
    rcases (rr_stepUser h i).1 with hu | htr
    · have hp : (stepClint i m).irq.base.privMode = PRIV_M := by rw [hStep]; unfold trap3; simp only [hNz, ↓reduceIte]
      exact absurd (hp.symm.trans hu.priv) (by decide)
    · exact htr
  refine ⟨hTr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rw [hStep]; try (unfold trap3; simp only [hNz, ↓reduceIte]))

private theorem apply_eq_arg {α : Type} {f : α → BitVec 64} {x y : α} (hxy : x = y) {v : BitVec 64}
    (h : f x = v) : f y = v := hxy ▸ h

private theorem u_step_ecall_mtval_mie {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {idx : Nat} (hIdx : idx < 12)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx))
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) = encEcall) :
    (stepClint i m).irq.base.mtval = 0#64 ∧ (stepClint i m).irq.mie = 0x80#64 := by
  obtain ⟨mw, hStep⟩ := u_step_execBody h i hNoIrq hIdx hPc hW
  have hDec : decodeStage3 encEcall = .base .ecall := by decide
  rw [hDec] at hStep; unfold s3ExecBody at hStep; dsimp only at hStep
  simp only [h.priv, beq_self_eq_true, ↓reduceIte] at hStep
  have hNz : (m.irq.base.mtvec != 0#64) = true := by rw [h.mtvec]; decide
  exact ⟨by rw [hStep]; unfold trap3; simp only [hNz, ↓reduceIte], by rw [hStep]; exact h.mie⟩

private theorem u_step_ebreak_mtval_mie {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hNoIrq : BitVec.ult i.tick m.mtimecmp = true) {idx : Nat} (hIdx : idx < 12)
    (hPc : m.irq.base.pc = (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * idx))
    (hW : readU32 m.irq.base.mem ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * idx)) = encEbreak) :
    (stepClint i m).irq.base.mtval = 0#64 ∧ (stepClint i m).irq.mie = 0x80#64 := by
  obtain ⟨mw, hStep⟩ := u_step_execBody h i hNoIrq hIdx hPc hW
  have hDec : decodeStage3 encEbreak = .base .ebreak := by decide
  rw [hDec] at hStep; unfold s3ExecBody at hStep; dsimp only at hStep
  have hNz : (m.irq.base.mtvec != 0#64) = true := by rw [h.mtvec]; decide
  exact ⟨by rw [hStep]; unfold trap3; simp only [hNz, ↓reduceIte], by rw [hStep]; exact h.mie⟩

private theorem u_step_mti_mtval_mie {d : Dom} {m : ClintState} (h : RRUserState d m) (i : Sample)
    (hExp : BitVec.ult i.tick m.mtimecmp = false) :
    (stepClint i m).irq.base.mtval = 0#64 ∧ (stepClint i m).irq.mie = 0x80#64 := by
  have hTaken : m.irq.taken (m.lines i) = some 7#4 := by
    have hMtime : m.mtime i = i.tick := by unfold ClintState.mtime; rw [h.offset, BitVec.add_zero]
    have hLines : m.lines i = i.ext ++ BitVec.ofBool (!BitVec.ult i.tick m.mtimecmp) ++ 0#1 := by
      unfold ClintState.lines; rw [hMtime, h.msip]
    have hPend : m.irq.pending (m.lines i) = 0x80#64 := by
      unfold IrqState.pending IrqState.mip
      rw [h.soft, BitVec.zero_or, h.mie, hLines, hExp]
      have hKey : ∀ e : BitVec 1, lineBits (e ++ BitVec.ofBool (!false) ++ 0#1) &&& 0x80#64 = 0x80#64 := by decide
      exact hKey i.ext
    unfold IrqState.taken irqOn; rw [h.priv, h.mstatus, hPend]; decide
  rw [stepClint_of_none (u_umode_clint_none h)]
  unfold stepIrq; rw [h.running.1, hTaken]; dsimp only
  exact ⟨rfl, h.mie⟩

private theorem rr_fresh_arm_on_switch_in_u {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample) (d : Dom)
    {j0 k : Nat} (hj0 : RR_BOOT_STEPS ≤ j0) (hlt : j0 < k)
    (hOther : RRRunning d.other (afterClint j0 mem r0 smps))
    (hRun : RRRunning d (afterClint k mem r0 smps))
    (hFirst : ∀ i, j0 < i → i < k → ¬ RRRunning d (afterClint i mem r0 smps)) :
    ∃ arm, arm ≤ k ∧ k - arm ≤ 39 ∧
      (afterClint k mem r0 smps).mtimecmp = (smps arm).tick + RR_QUANTUM := by
  have hUo := rr_phase_of_running (rr_course hRom r0 smps j0 hj0) hOther
  have hOth : d.other.other = d := by cases d <;> rfl
  have hNoD : ∀ i, j0 ≤ i → i < k - 1 → ¬ RRRunning d.other.other (afterClint i mem r0 smps) := by
    rw [hOth]; intro i hi1 hi2 hr
    rcases Nat.lt_or_eq_of_le hi1 with h | rfl
    · exact hFirst i h (by omega) hr
    · exact absurd (hOther.2.symm.trans hr.2) (by cases d <;> decide)
  obtain ⟨_, hSt⟩ := rr_while_not_other r0 smps d.other hUo (by omega) hNoD
  rcases hSt with ⟨hU', _⟩ | ⟨j, n, kind, ht, ho, _, _, hj1, hj2, hj3⟩ | ⟨hH, _⟩ | ⟨hUd, _⟩
  · have hStep := (rr_stepUser hU' (smps (k - 1))).1
    have hNext : afterClint k mem r0 smps = stepClint (smps (k - 1)) (afterClint (k - 1) mem r0 smps) := by
      rw [show k = (k - 1) + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]; rfl
    rw [← hNext] at hStep
    rcases hStep with hu | htr
    · exact absurd (hu.satp.symm.trans hRun.2) (by cases d <;> decide)
    · exact absurd (htr.priv.symm.trans hRun.1) (by decide)
  · have hEqK : k = j + n := by
      rcases Nat.lt_or_eq_of_le (show k ≤ j + n by omega) with hlt' | heq
      · have hm := (ho.mode (k - j) (by omega)).1
        rw [← PhysProofOS.PreemptStrict.afterClint_add, show j + (k - j) = k by omega] at hm
        exact absurd (hm.symm.trans hRun.1) (by decide)
      · exact heq
    cases kind with
    | retSame _ _ =>
      have hSatp : (afterClint k mem r0 smps).irq.base.satp = d.other.satp := by
        rw [hEqK, PhysProofOS.PreemptStrict.afterClint_add]; exact ho.post.2.2.1
      exact absurd (hSatp.symm.trans hRun.2) (by cases d <;> decide)
    | haltBoth _ =>
      have hPriv : (afterClint k mem r0 smps).irq.base.privMode = PRIV_M := by
        rw [hEqK, PhysProofOS.PreemptStrict.afterClint_add]; exact ho.post.1
      exact absurd (hPriv.symm.trans hRun.1) (by decide)
    | switchOther _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hCmp⟩ := ho.post
      refine ⟨j + (n - 39), by omega, by omega, ?_⟩
      rw [hEqK, PhysProofOS.PreemptStrict.afterClint_add, hCmp, ht.offset, BitVec.add_zero]
  · have hNext : afterClint k mem r0 smps = afterClint (k - 1) mem r0 smps := by
      rw [show k = (k - 1) + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]
      exact PhysProofOS.PreemptStrict.halted_mie0_stays hH.halted hH.mie (fun _ => smps (k - 1)) 1
    rw [hNext] at hRun; exact absurd (hH.priv.symm.trans hRun.1) (by decide)
  · rw [hOth] at hUd
    rcases Nat.lt_or_eq_of_le (show j0 ≤ k - 1 by omega) with hlt' | heq
    · exact absurd ⟨hUd.priv, hUd.satp⟩ (hFirst (k - 1) hlt' (by omega))
    · rw [← heq] at hUd; exact absurd (hOther.2.symm.trans hUd.satp) (by cases d <;> decide)

/-- Unified post-setup invariant when Domain A loops at `DOMA_VA_CODE + 4*idxA` and Domain B
    loops at `DOMB_VA_CODE + 4*idxB` (`RR_JAL0_WORD`), starting from `k0` in domain `d0`:
    at EVERY `k ≥ k0`, `uartTx = uFixed` at every user/trap entry, `EXITED_A = EXITED_B = 0`,
    and every trap entered from `k ≥ k0` has `mcause = CAUSE_MTI`. -/
private theorem rr_dual_jal0_inv {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (r0 : BitVec 5 → BitVec 64) (smps : Nat → Sample)
    {k0 : Nat} {d0 : Dom} {idxA idxB : Nat} (hIdxA : idxA < 12) (hIdxB : idxB < 12)
    (hWA : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * idxA)) = RR_JAL0_WORD)
    (hWB : readU32 mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * idxB)) = RR_JAL0_WORD)
    {uFixed : List (BitVec 8)}
    (hU0 : RRUserState d0 (afterClint k0 mem r0 smps))
    (hPc0 : (afterClint k0 mem r0 smps).irq.base.pc =
      (if d0 = .A then DOMA_VA_CODE + BitVec.ofNat 64 (4 * idxA) else DOMB_VA_CODE + BitVec.ofNat 64 (4 * idxB)))
    (hCtx0 : ctxPc (afterClint k0 mem r0 smps).irq.base.mem d0.other =
      (if d0.other = .A then DOMA_VA_CODE + BitVec.ofNat 64 (4 * idxA) else DOMB_VA_CODE + BitVec.ofNat 64 (4 * idxB)))
    (hUart0 : (afterClint k0 mem r0 smps).irq.base.uartTx = uFixed)
    (hExA0 : readU64 (afterClint k0 mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64)
    (hExB0 : readU64 (afterClint k0 mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64) :
    let loopPc (d : Dom) : BitVec 64 :=
      if d = .A then DOMA_VA_CODE + BitVec.ofNat 64 (4 * idxA) else DOMB_VA_CODE + BitVec.ofNat 64 (4 * idxB)
    ∀ m,
      let k := k0 + m
      let st := afterClint k mem r0 smps
      (∃ d, RRUserState d st ∧ st.irq.base.pc = loopPc d ∧
        ctxPc st.irq.base.mem d.other = loopPc d.other ∧
        st.irq.base.uartTx = uFixed ∧
        readU64 st.irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
        readU64 st.irq.base.mem RR_EXITED_B_ADDR = 0#64) ∨
      (∃ d j n, RRTrapState d (afterClint j mem r0 smps) ∧
        (afterClint j mem r0 smps).irq.base.mcause = PhysProofOS.PreemptStrict.CAUSE_MTI ∧
        RROutcome d (afterClint j mem r0 smps) n (fun i => smps (j + i)) (.switchOther false) ∧
        RRUserState d.other (afterClint (j + n) mem r0 smps) ∧
        (afterClint j mem r0 smps).irq.base.mepc = loopPc d ∧
        ctxPc (afterClint j mem r0 smps).irq.base.mem d.other = loopPc d.other ∧
        (afterClint j mem r0 smps).irq.base.uartTx = uFixed ∧
        readU64 (afterClint j mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
        readU64 (afterClint j mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
        j ≤ k ∧ k < j + n) := by
  intro loopPc m
  have hLegal : ∀ d, legalEpc (loopPc d) = loopPc d := by
    intro d; cases d with
    | A =>
      have key : ∀ j : Fin 12, legalEpc (DOMA_VA_CODE + BitVec.ofNat 64 (4 * j.val)) =
          DOMA_VA_CODE + BitVec.ofNat 64 (4 * j.val) := by decide +kernel
      exact key ⟨idxA, hIdxA⟩
    | B =>
      have key : ∀ j : Fin 12, legalEpc (DOMB_VA_CODE + BitVec.ofNat 64 (4 * j.val)) =
          DOMB_VA_CODE + BitVec.ofNat 64 (4 * j.val) := by decide +kernel
      exact key ⟨idxB, hIdxB⟩
  induction m with
  | zero =>
    dsimp only; rw [Nat.add_zero]
    exact .inl ⟨d0, hU0, hPc0, hCtx0, hUart0, hExA0, hExB0⟩
  | succ m ih =>
    let k := k0 + m
    have hNextEq : afterClint (k0 + (m + 1)) mem r0 smps = stepClint (smps k) (afterClint k mem r0 smps) := by
      rw [show k0 + (m + 1) = k + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]; rfl
    rcases ih with ⟨d, hU, hPc, hCtxO, hUart, hExA, hExB⟩ |
                   ⟨d, j, n, hTr, hCause, ho, hUo, hMepc, hCtxO, hUartj, hExAj, hExBj, hj1, hj2⟩
    · cases hT : BitVec.ult (smps k).tick (afterClint k mem r0 smps).mtimecmp with
      | true =>
        have hIdx : (if d = .A then idxA else idxB) < 12 := by cases d <;> assumption
        have hPc' : (afterClint k mem r0 smps).irq.base.pc =
            (if d = .A then DOMA_VA_CODE else DOMB_VA_CODE) + BitVec.ofNat 64 (4 * (if d = .A then idxA else idxB)) := by
          rw [hPc]; cases d <;> rfl
        have hW : readU32 (afterClint k mem r0 smps).irq.base.mem
            ((if d = .A then DOMA_CODE_BASE else DOMB_CODE_BASE) + BitVec.ofNat 64 (4 * (if d = .A then idxA else idxB))) =
            RR_JAL0_WORD := by
          rw [u_dom_code_word hRom r0 smps k d hIdx]; cases d <;> assumption
        obtain ⟨hU', hPc1, _, hMem', hUart', _⟩ := u_step_jal0 hU (smps k) hT hIdx hPc' hW
        rw [← hNextEq] at hU' hPc1 hMem' hUart'
        exact .inl ⟨d, hU', hPc1.trans hPc, by rw [hMem']; exact hCtxO, hUart'.trans hUart,
          by rw [hMem']; exact hExA, by rw [hMem']; exact hExB⟩
      | false =>
        obtain ⟨hTr', hCause', hMepc', _, hMem'⟩ := (rr_stepUser hU (smps k)).2.2.2.2 hT
        have hUart' := (rr_stepUser hU (smps k)).2.2.1
        rw [← hNextEq] at hTr' hCause' hMepc' hMem' hUart'
        obtain ⟨n, kind, ho, hPost, hMti, _⟩ := rr_trap_handles hTr' (fun i => smps (k0 + (m + 1) + i))
        have hExO : readU64 (afterClint (k0 + (m + 1)) mem r0 smps).irq.base.mem (exitedAddr d.other) = 0#64 := by
          rw [hMem']; cases d <;> assumption
        have hK := hMti hCause'; simp only [hExO, ↓reduceIte] at hK; subst hK
        rw [← PhysProofOS.PreemptStrict.afterClint_add] at hPost
        exact .inr ⟨d, k0 + (m + 1), n, hTr', hCause', ho, hPost.1, hMepc'.trans hPc,
          by rw [hMem']; exact hCtxO, hUart'.trans hUart,
          by rw [hMem']; exact hExA, by rw [hMem']; exact hExB,
          Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩
    · by_cases hlt : k0 + (m + 1) < j + n
      · exact .inr ⟨d, j, n, hTr, hCause, ho, hUo, hMepc, hCtxO, hUartj, hExAj, hExBj, by omega, hlt⟩
      · have heq : k0 + (m + 1) = j + n := by omega
        dsimp only; rw [heq]
        obtain ⟨_, _, _, _, hMemEnd, hPcEnd, _, _, _, hUartEnd, _, _⟩ := ho.post
        rw [← PhysProofOS.PreemptStrict.afterClint_add j n] at hMemEnd hPcEnd hUartEnd
        have hOth : d.other.other = d := by cases d <;> rfl
        have hCtxBack : ctxPc (afterClint (j + n) mem r0 smps).irq.base.mem d.other.other = loopPc d.other.other := by
          rw [hOth]
          have hRd : ctxPc (afterClint (j + n) mem r0 smps).irq.base.mem d =
              ctxPc (writeCtx (afterClint j mem r0 smps).irq.base.mem d
                (afterClint j mem r0 smps).irq.base.mepc (afterClint j mem r0 smps).irq.base.regs) d :=
            readU64_congr_u fun i hi => by
              rw [hMemEnd,
                  writeU64_disj_u (.inr (by unfold RR_SWITCH_COUNT_ADDR ctxBase RR_CTX_A_BASE RR_CTX_B_BASE; cases d <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))) (by decide),
                  writeU64_disj_u (.inr (by unfold RR_CUR_DOM_ADDR ctxBase RR_CTX_A_BASE RR_CTX_B_BASE; cases d <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))) (by decide)]
              simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hRd, ctxPc_writeCtx, hMepc]
        have hExPres : ∀ slot : BitVec 64, 0x80001088 ≤ slot.toNat ∧ slot.toNat + 8 ≤ 0x80001098 →
            readU64 (afterClint (j + n) mem r0 smps).irq.base.mem slot =
            readU64 (afterClint j mem r0 smps).irq.base.mem slot := fun slot hSl =>
          readU64_congr_u fun i hi => by
            rw [hMemEnd,
                writeU64_disj_u (.inl (by unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide),
                writeU64_disj_u (.inr (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide)]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact writeCtx_outside _ d _ _ (by rw [← Bool.not_eq_true, inCtx_iff]; cases d <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
        exact .inl ⟨d.other, hUo, by rw [hPcEnd, hCtxO, hLegal], hCtxBack,
          hUartEnd.trans hUartj,
          (hExPres RR_EXITED_A_ADDR (by decide)).trans hExAj,
          (hExPres RR_EXITED_B_ADDR (by decide)).trans hExBj⟩

private theorem rr_ipc_send_ok {m : ClintState} (ht : RRTrapState .A m) (smps : Nat → Sample)
    (hEc : m.irq.base.mcause = CAUSE_ECALL_U)
    (hA7 : m.irq.base.regs 17#5 = SYS_IPC_SEND_MAC)
    (hTag : readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG)
    (hA0 : m.irq.base.regs 10#5 = 42#64) :
    ∃ n, RROutcome .A m n smps (.retSame false textIpc) ∧
      RRUserState .A (runClint n smps m) := by
  obtain ⟨n, kind, ho, hPost, _, _, _, hSend, _, _⟩ := rr_trap_handles ht smps
  have hSp := hSend rfl hEc hA7
  rw [hTag, hA0] at hSp
  simp only [show (SENTINEL_TAG = SENTINEL_TAG ∧ BitVec.ult (42#64 : BitVec 64) PhysProofOS.PreemptStrict.P61_BV = true) by decide] at hSp
  obtain ⟨hK, _, _, _⟩ := hSp; subst hK
  exact ⟨n, ho, hPost⟩

theorem rr_msgA_jalB_trace {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (hA0 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 0)) = encAddi 10#5 0#5 42#12)
    (hA1 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 1)) = encAddi 17#5 0#5 3#12)
    (hA2 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 2)) = encEcall)
    (hA3 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 3)) = RR_JAL0_WORD)
    (hB0 : readU32 mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 0)) = RR_JAL0_WORD)
    (r0 : BitVec 5 → BitVec 64) {smps : Nat → Sample} (hS : ValidSchedule smps) :
    ∃ NA sA jB1,
      1 ≤ NA ∧ Instructions .A mem r0 smps sA NA ∧
      sA 0 = RR_BOOT_STEPS ∧ sA 0 < jB1 ∧ jB1 < sA NA ∧ sA NA ≤ 27000 ∧
      RRRunning .B (afterClint jB1 mem r0 smps) ∧
      (∀ bound, DomBNoVerifyBefore mem r0 smps bound) ∧
      (∀ k d, sA NA ≤ k → RRRunning d (afterClint k mem r0 smps) →
        (afterClint k mem r0 smps).irq.base.uartTx = textIpc) := by
  have hb := rr_boot_userA mem hRom r0 smps
  have hV := rrBootInitMem_vault_sched_ctx mem
  have hExecA0 : Exec .A mem r0 smps RR_BOOT_STEPS := rr_exec_A_at_boot hRom r0 hS
  generalize hKB : RR_BOOT_STEPS = kB at hb hExecA0
  have hKB9546 : kB = 9546 := by rw [← hKB]; rfl
  have hS0 := u_step_addi hb.1 (smps kB) hExecA0.2 (idx := 0) (by decide) (by decide) (by decide)
    (by rw [hb.2.1]; decide) ((u_dom_code_word hRom r0 smps kB .A (by decide)).trans hA0)
  have hEq1 : afterClint (kB + 1) mem r0 smps = stepClint (smps kB) (afterClint kB mem r0 smps) := by
    rw [PhysProofOS.PreemptStrict.afterClint_add]; rfl
  rw [← hEq1] at hS0
  have hFresh1 : BitVec.ult (smps (kB + 1)).tick (afterClint (kB + 1) mem r0 smps).mtimecmp = true := by
    rw [hS0.2.2.2.2.2.2, hb.2.2.2.2.2.2.2.2.1]
    exact rr_validSchedule_fresh hS (by unfold RR_BOOT_ARM_STEP; omega)
      (by unfold RR_BOOT_ARM_STEP; omega) (by omega)
  have hS1 := u_step_addi hS0.1 (smps (kB + 1)) hFresh1 (idx := 1) (by decide) (by decide) (by decide)
    (by rw [hS0.2.1, hb.2.1]; decide) ((u_dom_code_word hRom r0 smps (kB + 1) .A (by decide)).trans hA1)
  have hEq2 : afterClint (kB + 2) mem r0 smps = stepClint (smps (kB + 1)) (afterClint (kB + 1) mem r0 smps) := by
    rw [show kB + 2 = (kB + 1) + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]; rfl
  rw [← hEq2] at hS1
  have hFresh2 : BitVec.ult (smps (kB + 2)).tick (afterClint (kB + 2) mem r0 smps).mtimecmp = true := by
    rw [hS1.2.2.2.2.2.2, hS0.2.2.2.2.2.2, hb.2.2.2.2.2.2.2.2.1]
    exact rr_validSchedule_fresh hS (by unfold RR_BOOT_ARM_STEP; omega)
      (by unfold RR_BOOT_ARM_STEP; omega) (by omega)
  have hS2 := u_step_ecall hS1.1 (smps (kB + 2)) hFresh2 (idx := 2) (by decide)
    (by rw [hS1.2.1, hS0.2.1, hb.2.1]; decide) ((u_dom_code_word hRom r0 smps (kB + 2) .A (by decide)).trans hA2)
  have hEq3 : afterClint (kB + 3) mem r0 smps = stepClint (smps (kB + 2)) (afterClint (kB + 2) mem r0 smps) := by
    rw [show kB + 3 = (kB + 2) + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]; rfl
  rw [← hEq3] at hS2
  have hMem3 : (afterClint (kB + 3) mem r0 smps).irq.base.mem = rrBootInitMem mem := by
    rw [hS2.2.2.2.2.1, hS1.2.2.2.2.1, hS0.2.2.2.2.1, hb.2.2.2.1]
  have hA0_3 : (afterClint (kB + 3) mem r0 smps).irq.base.regs 10#5 = 42#64 := by
    rw [hS2.2.2.2.1, hS1.2.2.2.1 10#5 (by decide), hS0.2.2.1]; simp only [beq_self_eq_true, ↓reduceIte]; decide
  have hA7_3 : (afterClint (kB + 3) mem r0 smps).irq.base.regs 17#5 = SYS_IPC_SEND_MAC := by
    rw [hS2.2.2.2.1, hS1.2.2.1]; simp only [beq_self_eq_true, ↓reduceIte]; decide
  have hUart3 : (afterClint (kB + 3) mem r0 smps).irq.base.uartTx = [] := by
    rw [hS2.2.2.2.2.2.1, hS1.2.2.2.2.2.1, hS0.2.2.2.2.2.1, hb.2.2.2.2.1]
  have hCmp3 : (afterClint (kB + 3) mem r0 smps).mtimecmp = (smps RR_BOOT_ARM_STEP).tick + RR_QUANTUM := by
    rw [hS2.2.2.2.2.2.2, hS1.2.2.2.2.2.2, hS0.2.2.2.2.2.2, hb.2.2.2.2.2.2.2.2.1]
  obtain ⟨nS, hoS, hPostS⟩ := rr_ipc_send_ok hS2.1 (fun i => smps (kB + 3 + i)) hS2.2.2.1 hA7_3
    (by rw [hMem3]; exact hV.2.2.2.2.1) hA0_3
  rw [← PhysProofOS.PreemptStrict.afterClint_add] at hPostS
  obtain ⟨_, _, _, _, hUartALoop, _, hCmpALoop, _, hNoRearmS⟩ := hoS.post
  rw [← PhysProofOS.PreemptStrict.afterClint_add] at hUartALoop hCmpALoop hNoRearmS
  have hPcALoop : (afterClint (kB + 3 + nS) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 3) := by
    rw [(hNoRearmS rfl).1, hS2.2.1, hS1.2.1, hS0.2.1, hb.2.1]; decide
  have hUartALoop' : (afterClint (kB + 3 + nS) mem r0 smps).irq.base.uartTx = textIpc := by
    rw [hUartALoop, hUart3]; rfl
  have hCmpALoop' : (afterClint (kB + 3 + nS) mem r0 smps).mtimecmp = (smps RR_BOOT_ARM_STEP).tick + RR_QUANTUM := by
    simp only [Bool.false_eq_true, ↓reduceIte] at hCmpALoop; exact hCmpALoop.trans hCmp3
  have hPresALoop : ∀ a, inMailbox a = false → inCtx .A a = false →
      (afterClint (kB + 3 + nS) mem r0 smps).irq.base.mem a = rrBootInitMem mem a := fun a h1 h2 =>
    ((hNoRearmS rfl).2.2.1 a h1 h2).trans (by rw [hMem3])
  have hExA_ALoop : readU64 (afterClint (kB + 3 + nS) mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 := by
    rw [readU64_congr_u fun i hi => hPresALoop _
      (by rw [← Bool.not_eq_true, inMailbox_iff_u]; unfold RR_EXITED_A_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [← Bool.not_eq_true, inCtx_iff]; unfold RR_EXITED_A_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    exact hV.2.2.2.2.2.2.1
  have hExB_ALoop : readU64 (afterClint (kB + 3 + nS) mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 := by
    rw [readU64_congr_u fun i hi => hPresALoop _
      (by rw [← Bool.not_eq_true, inMailbox_iff_u]; unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [← Bool.not_eq_true, inCtx_iff]; unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    exact hV.2.2.2.2.2.2.2.1
  have hCtxB_ALoop : ctxPc (afterClint (kB + 3 + nS) mem r0 smps).irq.base.mem .B = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 0) := by
    have hEqC : ctxPc (afterClint (kB + 3 + nS) mem r0 smps).irq.base.mem .B = ctxPc (rrBootInitMem mem) .B :=
      readU64_congr_u fun i hi => hPresALoop _
        (by rw [← Bool.not_eq_true, inMailbox_iff_u]; unfold ctxBase RR_CTX_B_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (by rw [← Bool.not_eq_true, inCtx_iff]; unfold ctxBase RR_CTX_B_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    rw [hEqC, hV.2.2.2.2.2.2.2.2.2.2.1]; decide
  have hInv := rr_dual_jal0_inv hRom r0 smps (k0 := (kB + 3 + nS)) (d0 := .A) (idxA := 3) (idxB := 0)
    (by decide) (by decide) hA3 hB0 (uFixed := textIpc) hPostS hPcALoop hCtxB_ALoop hUartALoop' hExA_ALoop hExB_ALoop
  have hInvUser : ∀ k d, (kB + 3 + nS) ≤ k → RRRunning d (afterClint k mem r0 smps) →
      (afterClint k mem r0 smps).irq.base.uartTx = textIpc ∧
      readU64 (afterClint k mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 := by
    intro k d hk hRun
    have h := hInv (k - (kB + 3 + nS)); rw [show (kB + 3 + nS) + (k - (kB + 3 + nS)) = k by omega] at h
    rcases h with ⟨_, _, _, _, hU, hEA, _⟩ | ⟨_, j, n, _, _, ho, _, _, _, _, _, _, hj1, hj2⟩
    · exact ⟨hU, hEA⟩
    · have hm := (ho.mode (k - j) (by omega)).1
      rw [← PhysProofOS.PreemptStrict.afterClint_add, show j + (k - j) = k by omega] at hm
      exact absurd (hm.symm.trans hRun.1) (by decide)
  have hQuietAll : ∀ bound, DomBNoVerifyBefore mem r0 smps bound := by
    intro bound k _ hRunB hPrivM hEc
    by_cases hk : k < (kB + 3 + nS)
    · have hGe := running_ge_boot_u hRom r0 smps hRunB
      rw [hKB] at hGe
      by_cases h0 : k = kB
      · subst h0; exact absurd (hb.1.satp.symm.trans hRunB.2) (by decide)
      · by_cases h1 : k = kB + 1
        · subst h1; exact absurd (hS0.1.satp.symm.trans hRunB.2) (by decide)
        · by_cases h2 : k = kB + 2
          · subst h2; exact absurd (hS1.1.satp.symm.trans hRunB.2) (by decide)
          · have hm := (hoS.mode (k - (kB + 3)) (by omega)).1
            rw [← PhysProofOS.PreemptStrict.afterClint_add, show kB + 3 + (k - (kB + 3)) = k by omega] at hm
            exact absurd (hm.symm.trans hRunB.1) (by decide)
    · have h1 := hInv (k + 1 - (kB + 3 + nS)); rw [show (kB + 3 + nS) + (k + 1 - (kB + 3 + nS)) = k + 1 by omega] at h1
      rcases h1 with ⟨_, hU1, _⟩ | ⟨_, j, n, _, hCauseJ, ho, _, _, _, _, _, _, hj1, hj2⟩
      · exact absurd (hU1.priv.symm.trans hPrivM) (by decide)
      · have hEqJ : k + 1 = j := by
          rcases Nat.lt_or_eq_of_le hj1 with hlt | heq
          · have hm := (ho.mode (k - j) (by omega)).1
            rw [← PhysProofOS.PreemptStrict.afterClint_add, show j + (k - j) = k by omega] at hm
            exact absurd (hm.symm.trans hRunB.1) (by decide)
          · exact heq.symm
        rw [hEqJ] at hEc
        exact absurd (hCauseJ.symm.trans hEc) (by decide)
  obtain ⟨jB1_raw, hjB1Gt, hjB1Le, hUB1_raw, _⟩ :=
    roundRobin_other_always_runs r0 hS .A hPostS hCmpALoop' hExB_ALoop (by have := hoS.bound; unfold RR_BOOT_ARM_STEP; omega)
  obtain ⟨fB1, hfB1Gt, hfB1Le, hRunFB1, hMidB1⟩ :=
    next_index (P := fun t => RRRunning .B (afterClint t mem r0 smps))
      (k := (kB + 3 + nS)) (jB1_raw - (kB + 3 + nS) - 1) jB1_raw (by omega) ⟨hUB1_raw.priv, hUB1_raw.satp⟩
  have hFB1Le : fB1 ≤ 17964 := by have := hoS.bound; unfold RR_BOOT_ARM_STEP at hjB1Le; omega
  obtain ⟨armB1, hArmB1Le, _, hCmpFB1⟩ :=
    rr_fresh_arm_on_switch_in_u hRom r0 smps .B (by omega) hfB1Gt ⟨hPostS.priv, hPostS.satp⟩ hRunFB1 hMidB1
  have hUFB1 := rr_phase_of_running (rr_course hRom r0 smps fB1 (by omega)) hRunFB1
  have hExA_FB1 := (hInvUser fB1 .B (by omega) hRunFB1).2
  obtain ⟨jA2_raw, hjA2Gt, hjA2Le, hUA2_raw, _⟩ :=
    roundRobin_b_loops_a_still_runs r0 hS hUFB1 hCmpFB1 hExA_FB1 (by omega)
  obtain ⟨fA2, hfA2Gt, hfA2Le, hRunFA2, hMidA2⟩ :=
    next_index (P := fun t => RRRunning .A (afterClint t mem r0 smps))
      (k := fB1) (jA2_raw - fB1 - 1) jA2_raw (by omega) ⟨hUA2_raw.priv, hUA2_raw.satp⟩
  have hFA2Le : fA2 ≤ 27000 := by omega
  have hExecFA2 : Exec .A mem r0 smps fA2 :=
    rr_exec_on_switch_in hRom r0 hS .A (by omega) hfA2Gt (by omega) hRunFB1 hRunFA2 hMidA2
  obtain ⟨NA, sA, hIA, hEndA⟩ := exists_instructions_to fA2 hExecFA2
  have hsA0 : sA 0 = RR_BOOT_STEPS := by
    have hGe := running_ge_boot_u hRom r0 smps hIA.first.1.1
    have hLe := Nat.le_of_not_lt fun hlt => hIA.first.2 kB hlt hExecA0
    rw [hKB] at hGe ⊢; omega
  have hNA : 1 ≤ NA := hIA.pos_of_lt (by rw [hEndA]; omega) hExecA0
  exact ⟨NA, sA, fB1, hNA, hIA, hsA0.trans hKB, by rw [hsA0, hKB]; omega, by rw [hEndA]; omega, by rw [hEndA]; exact hFA2Le,
    hRunFB1, hQuietAll, fun k d hk hRun => (hInvUser k d (by rw [hEndA] at hk; omega) hRun).1⟩

private theorem ov_eq_of_bg_eq (a b : List (BitVec 32)) {bg1 bg2 : BitVec 64 → BitVec 8} {x : BitVec 64}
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

private theorem ov_keep_data (a b : List (BitVec 32)) (hLenA : a.length ≤ 1024) (hLenB : b.length ≤ 1024)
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

/-- **Non-vacuity witness for the positive UART secrecy theorems (`roundRobin_uart_positive_pair_witness`):**
    for arbitrary initial GPRs `r0, r0'` and arbitrary `ValidSchedule`s `smps1, smps2`:
    1. Constructs a Domain A quiet-B pair (`mem1 0x80005000 ≠ mem2 0x80005000`, distinct bytes,
       real `A → B → A` switch before `N ≥ 1`, `DomBNoVerifyBefore` in both runs) where Domain A
       sends `msg = 42` and both runs emit identical non-empty `uartTx = textIpc` (`"IPC_"`),
       directly instantiating `A_learns_nothing_uart_if_B_no_verify_no_timer`;
    2. Constructs a Domain B pair (`mem1 0x80003000 ≠ mem2 0x80003000`, distinct bytes, real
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
  constructor
  · -- Part 1: Domain A quiet-B pair (`rrMsgDomA` + `[RR_JAL0_WORD]`)
    let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x11#8 else 0#8
    let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x22#8 else 0#8
    let mem1 := rrOverlayPrograms rrMsgDomA [RR_JAL0_WORD] bg1
    let mem2 := rrOverlayPrograms rrMsgDomA [RR_JAL0_WORD] bg2
    have hR1 : RRRomLoaded mem1 := rrOverlayPrograms_romLoaded rrMsgDomA [RR_JAL0_WORD] bg1
    have hR2 : RRRomLoaded mem2 := rrOverlayPrograms_romLoaded rrMsgDomA [RR_JAL0_WORD] bg2
    have hAgreeA : ∀ a, Dom.A.own a = true → mem1 a = mem2 a := by
      intro a ha; apply ov_eq_of_bg_eq
      have hNe : a ≠ 0x80005000#64 := fun e => by
        subst e; unfold Dom.own Dom.code Dom.data inDomACode inDomAData at ha; exact absurd ha (by decide)
      simp [bg1, bg2, hNe]
    have hDiffB : mem1 0x80005000#64 ≠ mem2 0x80005000#64 := by
      dsimp only [mem1, mem2]
      rw [ov_keep_data _ _ (by decide) (by decide) bg1 (.inr rfl),
          ov_keep_data _ _ (by decide) (by decide) bg2 (.inr rfl)]; decide
    have hW : ∀ bg,
        readU32 (rrOverlayPrograms rrMsgDomA [RR_JAL0_WORD] bg) (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 0)) = encAddi 10#5 0#5 42#12 ∧
        readU32 (rrOverlayPrograms rrMsgDomA [RR_JAL0_WORD] bg) (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 1)) = encAddi 17#5 0#5 3#12 ∧
        readU32 (rrOverlayPrograms rrMsgDomA [RR_JAL0_WORD] bg) (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 2)) = encEcall ∧
        readU32 (rrOverlayPrograms rrMsgDomA [RR_JAL0_WORD] bg) (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 3)) = RR_JAL0_WORD ∧
        readU32 (rrOverlayPrograms rrMsgDomA [RR_JAL0_WORD] bg) (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 0)) = RR_JAL0_WORD := fun bg =>
      ⟨rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := [RR_JAL0_WORD]) (bg := bg) (i := 0) (by decide) (by decide),
       rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := [RR_JAL0_WORD]) (bg := bg) (i := 1) (by decide) (by decide),
       rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := [RR_JAL0_WORD]) (bg := bg) (i := 2) (by decide) (by decide),
       rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := [RR_JAL0_WORD]) (bg := bg) (i := 3) (by decide) (by decide),
       rrOverlayPrograms_domB_word (a := rrMsgDomA) (b := [RR_JAL0_WORD]) (bg := bg) (i := 0) (by decide) (by decide) (by decide)⟩
    have w1 := hW bg1; have w2 := hW bg2
    obtain ⟨NA1, sA1, jB1, hNA1, hIA1, _, hLt1a, hLt1b, hLe1, hRunB1, hQ1, hU1⟩ :=
      rr_msgA_jalB_trace hR1 w1.1 w1.2.1 w1.2.2.1 w1.2.2.2.1 w1.2.2.2.2 r0 hS1
    obtain ⟨NA2, sA2, jB2, hNA2, hIA2, _, hLt2a, hLt2b, hLe2, hRunB2, hQ2, hU2⟩ :=
      rr_msgA_jalB_trace hR2 w2.1 w2.2.1 w2.2.2.1 w2.2.2.2.1 w2.2.2.2.2 r0' hS2
    have hNA1Le : NA1 ≤ 27000 := Nat.le_trans (hIA1.le_self NA1 (Nat.le_refl _)) hLe1
    have hNA2Le : NA2 ≤ 27000 := Nat.le_trans (hIA2.le_self NA2 (Nat.le_refl _)) hLe2
    by_cases hCmp : NA1 ≤ NA2
    · obtain ⟨sA1', hIA1', _⟩ :=
        A_gets_equally_far hR2 hR1 (fun a ha => (hAgreeA a ha).symm) r0' r0 hS1 sA2 NA2 hIA2 (by unfold RR_BOOT_STEPS; omega)
      have hs0Eq : sA1' 0 = sA1 0 := (hIA1'.take hCmp).unique hIA1 0 (Nat.zero_le _)
      have hsNA1Eq : sA1' NA1 = sA1 NA1 := (hIA1'.take hCmp).unique hIA1 NA1 (Nat.le_refl _)
      have hMono : sA1 NA1 ≤ sA1' NA2 := by
        rw [← hsNA1Eq]; rcases Nat.lt_or_eq_of_le hCmp with hlt | rfl
        · exact Nat.le_of_lt (hIA1'.strictMono hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hRes := A_learns_nothing_uart_if_B_no_verify_no_timer hR1 hR2 hAgreeA r0 r0' smps1 smps2 sA1' sA2 NA2 hIA1' hIA2 (hQ1 _) (hQ2 _)
      exact ⟨mem1, mem2, sA1', sA2, NA2, jB1, jB2, hR1, hR2, hAgreeA, hDiffB, hNA2, hIA1', hIA2,
        hQ1 _, hQ2 _, by omega, by omega, hRunB1, hLt2a, hLt2b, hRunB2,
        hU1 (sA1' NA2) .A hMono (hIA1'.exec NA2 (Nat.le_refl _)).1,
        hU2 (sA2 NA2) .A (Nat.le_refl _) (hIA2.exec NA2 (Nat.le_refl _)).1, hRes.1⟩
    · have hCmp' : NA2 ≤ NA1 := by omega
      obtain ⟨sA2', hIA2', _⟩ :=
        A_gets_equally_far hR1 hR2 hAgreeA r0 r0' hS2 sA1 NA1 hIA1 (by unfold RR_BOOT_STEPS; omega)
      have hs0Eq : sA2' 0 = sA2 0 := (hIA2'.take hCmp').unique hIA2 0 (Nat.zero_le _)
      have hsNA2Eq : sA2' NA2 = sA2 NA2 := (hIA2'.take hCmp').unique hIA2 NA2 (Nat.le_refl _)
      have hMono : sA2 NA2 ≤ sA2' NA1 := by
        rw [← hsNA2Eq]; rcases Nat.lt_or_eq_of_le hCmp' with hlt | rfl
        · exact Nat.le_of_lt (hIA2'.strictMono hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hRes := A_learns_nothing_uart_if_B_no_verify_no_timer hR1 hR2 hAgreeA r0 r0' smps1 smps2 sA1 sA2' NA1 hIA1 hIA2' (hQ1 _) (hQ2 _)
      exact ⟨mem1, mem2, sA1, sA2', NA1, jB1, jB2, hR1, hR2, hAgreeA, hDiffB, hNA1, hIA1, hIA2',
        hQ1 _, hQ2 _, hLt1a, hLt1b, hRunB1, by omega, by omega, hRunB2,
        hU1 (sA1 NA1) .A (Nat.le_refl _) (hIA1.exec NA1 (Nat.le_refl _)).1,
        hU2 (sA2' NA1) .A hMono (hIA2'.exec NA1 (Nat.le_refl _)).1, hRes.1⟩
  · -- Part 2: Domain B pair (`rrMsgDomA` + `rrMsgDomB`)
    let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x33#8 else 0#8
    let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x44#8 else 0#8
    let mem1 := rrOverlayPrograms rrMsgDomA rrMsgDomB bg1
    let mem2 := rrOverlayPrograms rrMsgDomA rrMsgDomB bg2
    have hR1 : RRRomLoaded mem1 := rrOverlayPrograms_romLoaded rrMsgDomA rrMsgDomB bg1
    have hR2 : RRRomLoaded mem2 := rrOverlayPrograms_romLoaded rrMsgDomA rrMsgDomB bg2
    have hAgreeB : ∀ a, Dom.B.own a = true → mem1 a = mem2 a := by
      intro a ha; apply ov_eq_of_bg_eq
      have hNe : a ≠ 0x80003000#64 := fun e => by
        subst e; unfold Dom.own Dom.code Dom.data inDomBCode inDomBData at ha; exact absurd ha (by decide)
      simp [bg1, bg2, hNe]
    have hDiffA : mem1 0x80003000#64 ≠ mem2 0x80003000#64 := by
      dsimp only [mem1, mem2]
      rw [ov_keep_data _ _ (by decide) (by decide) bg1 (.inl rfl),
          ov_keep_data _ _ (by decide) (by decide) bg2 (.inl rfl)]; decide
    have hWords : ∀ bg,
        let mem := rrOverlayPrograms rrMsgDomA rrMsgDomB bg
        readU32 mem (DOMA_CODE_BASE + 0#64) = encAddi 10#5 0#5 42#12 ∧
        readU32 mem (DOMA_CODE_BASE + 4#64) = encAddi 17#5 0#5 3#12 ∧
        readU32 mem (DOMA_CODE_BASE + 8#64) = encEcall ∧
        readU32 mem (DOMA_CODE_BASE + 12#64) = RR_JAL0_WORD ∧
        readU32 mem (DOMB_CODE_BASE + 0#64) = encAddi 10#5 0#5 0#12 ∧
        readU32 mem (DOMB_CODE_BASE + 4#64) = encAddi 17#5 0#5 4#12 ∧
        readU32 mem (DOMB_CODE_BASE + 8#64) = encEcall ∧
        readU32 mem (DOMB_CODE_BASE + 12#64) = RR_JAL0_WORD := fun bg =>
      ⟨rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 0) (by decide) (by decide),
       rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 1) (by decide) (by decide),
       rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 2) (by decide) (by decide),
       rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 3) (by decide) (by decide),
       rrOverlayPrograms_domB_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 0) (by decide) (by decide) (by decide),
       rrOverlayPrograms_domB_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 1) (by decide) (by decide) (by decide),
       rrOverlayPrograms_domB_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 2) (by decide) (by decide) (by decide),
       rrOverlayPrograms_domB_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := 3) (by decide) (by decide) (by decide)⟩
    have w1 := hWords bg1; have w2 := hWords bg2
    obtain ⟨_, sA1, NB1, sB1, _, jA1, _, _, _, _, _, hA1Eq, _, _, hNB1, hIB1, hB1Le, hLt1a, hLt1b, hLe1, hRunA1, hPost1, hMb1⟩ :=
      rr_msg_multi_switch_execs hR1 w1.1 w1.2.1 w1.2.2.1 w1.2.2.2.1 w1.2.2.2.2.1 w1.2.2.2.2.2.1 w1.2.2.2.2.2.2.1 w1.2.2.2.2.2.2.2 r0 hS1
    obtain ⟨_, sA2, NB2, sB2, _, jA2, _, _, _, _, _, hA2Eq, _, _, hNB2, hIB2, hB2Le, hLt2a, hLt2b, hLe2, hRunA2, hPost2, hMb2⟩ :=
      rr_msg_multi_switch_execs hR2 w2.1 w2.2.1 w2.2.2.1 w2.2.2.2.1 w2.2.2.2.2.1 w2.2.2.2.2.2.1 w2.2.2.2.2.2.2.1 w2.2.2.2.2.2.2.2 r0' hS2
    have hNB1Le : NB1 ≤ 36000 := Nat.le_trans (hIB1.le_self NB1 (Nat.le_refl _)) hLe1
    have hNB2Le : NB2 ≤ 36000 := Nat.le_trans (hIB2.le_self NB2 (Nat.le_refl _)) hLe2
    have hMbBytes : ∀ {m1 m2 : BitVec 64 → BitVec 8},
        (readU64 m1 STAGE3_IPC_MSG_ADDR = 42#64 ∧ readU64 m1 STAGE3_IPC_TAG_ADDR = tagOf 42#64) →
        (readU64 m2 STAGE3_IPC_MSG_ADDR = 42#64 ∧ readU64 m2 STAGE3_IPC_TAG_ADDR = tagOf 42#64) →
        ∀ a, inMailbox a = true → m1 a = m2 a := fun h1 h2 a ha => by
      have hMbA := (inMailbox_iff_u a).mp ha
      by_cases hLo : a.toNat < 0x80001048
      · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001040 := ⟨_, rfl⟩
        have he : a = STAGE3_IPC_MSG_ADDR + BitVec.ofNat 64 j := by
          apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [he]; exact byte_of_readU64_eq_u (h1.1.trans h2.1.symm) j (by omega)
      · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001048 := ⟨_, rfl⟩
        have he : a = STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j := by
          apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [he]; exact byte_of_readU64_eq_u (h1.2.trans h2.2.symm) j (by omega)
    by_cases hCmp : NB1 ≤ NB2
    · obtain ⟨sB1', hIB1', _⟩ := B_gets_equally_far hR2 hR1 (fun a ha => (hAgreeB a ha).symm) r0' r0 hS1 sB2 NB2 hIB2
        (by omega) (fun i s1' hi hI1' => hMbBytes
          (hMb2 (sB2 i) (running_ge_boot_u hR2 r0' smps2 (hIB2.exec i (Nat.le_of_lt hi)).1) (hIB2.exec i (Nat.le_of_lt hi)).1)
          (hMb1 (s1' i) (running_ge_boot_u hR1 r0 smps1 (hI1'.exec i (Nat.le_refl _)).1) (hI1'.exec i (Nat.le_refl _)).1))
      have hs0Eq : sB1' 0 = sB1 0 := (hIB1'.take hCmp).unique hIB1 0 (Nat.zero_le _)
      have hsNB1Eq : sB1' NB1 = sB1 NB1 := (hIB1'.take hCmp).unique hIB1 NB1 (Nat.le_refl _)
      have hMono : sB1 NB1 ≤ sB1' NB2 := by
        rw [← hsNB1Eq]; rcases Nat.lt_or_eq_of_le hCmp with hlt | rfl
        · exact Nat.le_of_lt (hIB1'.strictMono hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hMbAll : ∀ i, i ≤ NB2 → ∀ a, inMailbox a = true →
          (afterClint (sB1' i) mem1 r0 smps1).irq.base.mem a = (afterClint (sB2 i) mem2 r0' smps2).irq.base.mem a :=
        fun i hi => hMbBytes
          (hMb1 (sB1' i) (running_ge_boot_u hR1 r0 smps1 (hIB1'.exec i hi).1) (hIB1'.exec i hi).1)
          (hMb2 (sB2 i) (running_ge_boot_u hR2 r0' smps2 (hIB2.exec i hi).1) (hIB2.exec i hi).1)
      have hRes := B_learns_only_the_mailbox_and_uart_no_timer hR1 hR2 hAgreeB r0 r0' smps1 smps2 sB1' sB2 NB2 hIB1' hIB2 hMbAll
      exact ⟨mem1, mem2, sB1', sB2, NB2, jA1, jA2, hR1, hR2, hAgreeB, hDiffA, hNB2, hIB1', hIB2, hMbAll,
        by omega, by omega, hRunA1, by omega, hLt2b, hRunA2,
        (hPost1 (sB1' NB2) .B (by rw [hA1Eq]; omega) (hIB1'.exec NB2 (Nat.le_refl _)).1).1,
        (hPost2 (sB2 NB2) .B (by rw [hA2Eq]; omega) (hIB2.exec NB2 (Nat.le_refl _)).1).1, hRes.1⟩
    · have hCmp' : NB2 ≤ NB1 := by omega
      obtain ⟨sB2', hIB2', _⟩ := B_gets_equally_far hR1 hR2 hAgreeB r0 r0' hS2 sB1 NB1 hIB1
        (by omega) (fun i s2' hi hI2' => hMbBytes
          (hMb1 (sB1 i) (running_ge_boot_u hR1 r0 smps1 (hIB1.exec i (Nat.le_of_lt hi)).1) (hIB1.exec i (Nat.le_of_lt hi)).1)
          (hMb2 (s2' i) (running_ge_boot_u hR2 r0' smps2 (hI2'.exec i (Nat.le_refl _)).1) (hI2'.exec i (Nat.le_refl _)).1))
      have hs0Eq : sB2' 0 = sB2 0 := (hIB2'.take hCmp').unique hIB2 0 (Nat.zero_le _)
      have hsNB2Eq : sB2' NB2 = sB2 NB2 := (hIB2'.take hCmp').unique hIB2 NB2 (Nat.le_refl _)
      have hMono : sB2 NB2 ≤ sB2' NB1 := by
        rw [← hsNB2Eq]; rcases Nat.lt_or_eq_of_le hCmp' with hlt | rfl
        · exact Nat.le_of_lt (hIB2'.strictMono hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hMbAll : ∀ i, i ≤ NB1 → ∀ a, inMailbox a = true →
          (afterClint (sB1 i) mem1 r0 smps1).irq.base.mem a = (afterClint (sB2' i) mem2 r0' smps2).irq.base.mem a :=
        fun i hi => hMbBytes
          (hMb1 (sB1 i) (running_ge_boot_u hR1 r0 smps1 (hIB1.exec i hi).1) (hIB1.exec i hi).1)
          (hMb2 (sB2' i) (running_ge_boot_u hR2 r0' smps2 (hIB2'.exec i hi).1) (hIB2'.exec i hi).1)
      have hRes := B_learns_only_the_mailbox_and_uart_no_timer hR1 hR2 hAgreeB r0 r0' smps1 smps2 sB1 sB2' NB1 hIB1 hIB2' hMbAll
      exact ⟨mem1, mem2, sB1, sB2', NB1, jA1, jA2, hR1, hR2, hAgreeB, hDiffA, hNB1, hIB1, hIB2', hMbAll,
        by omega, hLt1b, hRunA1, by omega, by omega, hRunA2,
        (hPost1 (sB1 NB1) .B (by rw [hA1Eq]; omega) (hIB1.exec NB1 (Nat.le_refl _)).1).1,
        (hPost2 (sB2' NB1) .B (by rw [hA2Eq]; omega) (hIB2'.exec NB1 (Nat.le_refl _)).1).1, hRes.1⟩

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

theorem rr_jalA_leakB_trace {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem) {bVal : BitVec 8}
    (hb : bVal = 0x00#8 ∨ bVal = 0x01#8)
    (hWA0 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 0)) = RR_JAL0_WORD)
    (hWB0 : readU32 mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 0)) = encLui 5#5 5#20)
    (hWB1 : readU32 mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 1)) = encLbu 6#5 5#5 0#12)
    (hWB2 : readU32 mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 2)) = encBeq 6#5 0#5 16#13)
    (hWB3 : readU32 mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 3)) = encAddi 10#5 0#5 0#12)
    (hWB4 : readU32 mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 4)) = encAddi 17#5 0#5 4#12)
    (hWB5 : readU32 mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 5)) = encEcall)
    (hWB6 : readU32 mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 6)) = RR_JAL0_WORD)
    (hMemBVal : mem 0x80005000#64 = bVal)
    (r0 : BitVec 5 → BitVec 64) {smps : Nat → Sample} (hS : ValidSchedule smps) :
    ∃ NA sA jB1,
      1 ≤ NA ∧ Instructions .A mem r0 smps sA NA ∧
      sA 0 = RR_BOOT_STEPS ∧ sA 0 < jB1 ∧ jB1 < sA NA ∧ sA NA ≤ 27000 ∧
      RRRunning .B (afterClint jB1 mem r0 smps) ∧
      (∀ k d, sA NA ≤ k → RRRunning d (afterClint k mem r0 smps) →
        (afterClint k mem r0 smps).irq.base.uartTx = (if bVal = 0x00#8 then [] else textRej)) := by
  -- Phase 1: boot -> Domain A loops at DOMA_VA_CODE until first switch to Domain B at fB1
  have hboot := rr_boot_userA mem hRom r0 smps
  have hV := rrBootInitMem_vault_sched_ctx mem
  have hExecA0 : Exec .A mem r0 smps RR_BOOT_STEPS := rr_exec_A_at_boot hRom r0 hS
  obtain ⟨jB1_raw, hjB1Gt, hjB1Le, hUB1_raw, _⟩ := roundRobin_a_loops_b_still_runs hRom r0 hS
  obtain ⟨fB1, hfB1Gt, hfB1Le, hRunFB1, hMidB1⟩ :=
    next_index (P := fun t => RRRunning .B (afterClint t mem r0 smps))
      (k := RR_BOOT_STEPS) (jB1_raw - RR_BOOT_STEPS - 1) jB1_raw (by omega) ⟨hUB1_raw.priv, hUB1_raw.satp⟩
  have hFB1Le : fB1 ≤ 17964 := by omega
  have hPhase1 : ∀ m, RR_BOOT_STEPS + m ≤ fB1 →
      (RR_BOOT_STEPS + m < fB1 ∧
        ((RRUserState .A (afterClint (RR_BOOT_STEPS + m) mem r0 smps) ∧
          (afterClint (RR_BOOT_STEPS + m) mem r0 smps).irq.base.pc = DOMA_VA_CODE ∧
          (afterClint (RR_BOOT_STEPS + m) mem r0 smps).irq.base.uartTx = [] ∧
          readU64 (afterClint (RR_BOOT_STEPS + m) mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
          readU64 (afterClint (RR_BOOT_STEPS + m) mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧
          readU64 (afterClint (RR_BOOT_STEPS + m) mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
          readU64 (afterClint (RR_BOOT_STEPS + m) mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
          ctxPc (afterClint (RR_BOOT_STEPS + m) mem r0 smps).irq.base.mem .B = DOMB_VA_CODE) ∨
         (∃ j n, RRTrapState .A (afterClint j mem r0 smps) ∧
          RROutcome .A (afterClint j mem r0 smps) n (fun i => smps (j + i)) (.switchOther false) ∧
          RRUserState .B (afterClint (j + n) mem r0 smps) ∧
          (afterClint j mem r0 smps).irq.base.mepc = DOMA_VA_CODE ∧
          (afterClint j mem r0 smps).irq.base.uartTx = [] ∧
          readU64 (afterClint j mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
          readU64 (afterClint j mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧
          readU64 (afterClint j mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
          readU64 (afterClint j mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
          ctxPc (afterClint j mem r0 smps).irq.base.mem .B = DOMB_VA_CODE ∧
          j ≤ RR_BOOT_STEPS + m ∧ RR_BOOT_STEPS + m < j + n))) ∨
      (RR_BOOT_STEPS + m = fB1 ∧
        RRUserState .B (afterClint fB1 mem r0 smps) ∧
        (afterClint fB1 mem r0 smps).irq.base.pc = DOMB_VA_CODE ∧
        (afterClint fB1 mem r0 smps).irq.base.uartTx = [] ∧
        readU64 (afterClint fB1 mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
        readU64 (afterClint fB1 mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧
        readU64 (afterClint fB1 mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
        readU64 (afterClint fB1 mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
        ctxPc (afterClint fB1 mem r0 smps).irq.base.mem .A = DOMA_VA_CODE) := by
    intro m; induction m with
    | zero =>
      intro _; rw [Nat.add_zero]
      exact .inl ⟨hfB1Gt, .inl ⟨hboot.1, hboot.2.1, hboot.2.2.2.2.1,
        by rw [hboot.2.2.2.1]; exact hV.2.2.2.1,
        by rw [hboot.2.2.2.1]; exact hV.2.2.2.2.1,
        by rw [hboot.2.2.2.1]; exact hV.2.2.2.2.2.2.1,
        by rw [hboot.2.2.2.1]; exact hV.2.2.2.2.2.2.2.1,
        by rw [hboot.2.2.2.1]; exact hV.2.2.2.2.2.2.2.2.2.2.1⟩⟩
    | succ m ih =>
      intro hle; rcases ih (by omega) with ⟨hlt, hIn⟩ | ⟨heq, _⟩
      · let k := RR_BOOT_STEPS + m
        have hNextEq : afterClint (RR_BOOT_STEPS + (m + 1)) mem r0 smps = stepClint (smps k) (afterClint k mem r0 smps) := by
          rw [show RR_BOOT_STEPS + (m + 1) = k + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]; rfl
        rcases hIn with ⟨hU, hPc, hUart, hMsg, hTag, hExA, hExB, hCtxB⟩ |
                        ⟨j, n, hTr, ho, hUb, hMepc, hUartj, hMsgj, hTagj, hExAj, hExBj, hCtxBj, hj1, hj2⟩
        · cases hT : BitVec.ult (smps k).tick (afterClint k mem r0 smps).mtimecmp with
          | true =>
            have hW := (u_dom_code_word hRom r0 smps k .A (idx := 0) (by decide)).trans hWA0
            obtain ⟨hU', hPc', _, hMem', hUart', _⟩ := u_step_jal0 hU (smps k) hT (idx := 0) (by decide) (by rw [hPc]; decide) hW
            rw [← hNextEq] at hU' hPc' hMem' hUart'
            have hlt' : RR_BOOT_STEPS + (m + 1) < fB1 := by
              rcases Nat.lt_or_eq_of_le hle with h | h
              · exact h
              · rw [h] at hU'; exact absurd (hU'.satp.symm.trans hRunFB1.2) (by decide)
            exact .inl ⟨hlt', .inl ⟨hU', hPc'.trans hPc, hUart'.trans hUart,
              by rw [hMem']; exact hMsg, by rw [hMem']; exact hTag,
              by rw [hMem']; exact hExA, by rw [hMem']; exact hExB, by rw [hMem']; exact hCtxB⟩⟩
          | false =>
            obtain ⟨hTr', hCause', hMepc', _, hMem'⟩ := (rr_stepUser hU (smps k)).2.2.2.2 hT
            have hUart' := (rr_stepUser hU (smps k)).2.2.1
            rw [← hNextEq] at hTr' hCause' hMepc' hMem' hUart'
            obtain ⟨n, kind, ho, hPost, hMti, _⟩ := rr_trap_handles hTr' (fun i => smps (RR_BOOT_STEPS + (m + 1) + i))
            have hExO : readU64 (afterClint (RR_BOOT_STEPS + (m + 1)) mem r0 smps).irq.base.mem (exitedAddr Dom.A.other) = 0#64 := by
              rw [hMem']; exact hExB
            have hK := hMti hCause'; simp only [hExO, ↓reduceIte] at hK; subst hK
            rw [← PhysProofOS.PreemptStrict.afterClint_add] at hPost
            have hlt' : RR_BOOT_STEPS + (m + 1) < fB1 := by
              rcases Nat.lt_or_eq_of_le hle with h | h
              · exact h
              · rw [h] at hTr'; exact absurd (hTr'.priv.symm.trans hRunFB1.1) (by decide)
            exact .inl ⟨hlt', .inr ⟨RR_BOOT_STEPS + (m + 1), n, hTr', ho, hPost.1, hMepc'.trans hPc, hUart'.trans hUart,
              by rw [hMem']; exact hMsg, by rw [hMem']; exact hTag,
              by rw [hMem']; exact hExA, by rw [hMem']; exact hExB, by rw [hMem']; exact hCtxB,
              Nat.le_refl _, Nat.lt_add_of_pos_right ho.pos⟩⟩
        · by_cases hltJn : RR_BOOT_STEPS + (m + 1) < j + n
          · have hlt' : RR_BOOT_STEPS + (m + 1) < fB1 := by
              rcases Nat.lt_or_eq_of_le hle with h | h
              · exact h
              · have hm := (ho.mode (fB1 - j) (by omega)).1
                rw [← PhysProofOS.PreemptStrict.afterClint_add, show j + (fB1 - j) = fB1 by omega] at hm
                exact absurd (hm.symm.trans hRunFB1.1) (by decide)
            exact .inl ⟨hlt', .inr ⟨j, n, hTr, ho, hUb, hMepc, hUartj, hMsgj, hTagj, hExAj, hExBj, hCtxBj, by omega, hltJn⟩⟩
          · have heqF : j + n = fB1 := by
              rcases Nat.lt_or_eq_of_le (show j + n ≤ fB1 by omega) with h | h
              · exact absurd ⟨hUb.priv, hUb.satp⟩ (hMidB1 (j + n) (by omega) h)
              · exact h
            obtain ⟨_, _, _, _, hMemEnd, hPcEnd, _, _, _, hUartEnd, _, _⟩ := ho.post
            rw [← PhysProofOS.PreemptStrict.afterClint_add j n, heqF] at hMemEnd hPcEnd hUartEnd
            have hPres : ∀ slot : BitVec 64,
                (0x80001040 ≤ slot.toNat ∧ slot.toNat ≤ 0x8000104F) ∨
                (0x80001088 ≤ slot.toNat ∧ slot.toNat ≤ 0x80001097) →
                (afterClint fB1 mem r0 smps).irq.base.mem slot = (afterClint j mem r0 smps).irq.base.mem slot := by
              intro slot hSl; rw [hMemEnd,
                writeU64_disj_u (.inl (by unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
              rcases hSl with hSl | hSl
              · rw [writeU64_disj_u (.inl (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact writeCtx_outside _ .A _ _ (by rw [← Bool.not_eq_true, inCtx_iff]; omega)
              · rw [writeU64_disj_u (.inr (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact writeCtx_outside _ .A _ _ (by rw [← Bool.not_eq_true, inCtx_iff]; omega)
            have hCtxAEnd : ctxPc (afterClint fB1 mem r0 smps).irq.base.mem .A = DOMA_VA_CODE := by
              have hRd : ctxPc (afterClint fB1 mem r0 smps).irq.base.mem .A =
                  ctxPc (writeCtx (afterClint j mem r0 smps).irq.base.mem .A
                    (afterClint j mem r0 smps).irq.base.mepc (afterClint j mem r0 smps).irq.base.regs) .A :=
                readU64_congr_u fun i hi => by
                  rw [hMemEnd,
                      writeU64_disj_u (.inr (by unfold RR_SWITCH_COUNT_ADDR ctxBase RR_CTX_A_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide),
                      writeU64_disj_u (.inr (by unfold RR_CUR_DOM_ADDR ctxBase RR_CTX_A_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide)]
                  simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hRd, ctxPc_writeCtx, hMepc]
            dsimp only [Dom.other] at hPcEnd
            refine .inr ⟨by omega, by rwa [← heqF], by rw [hPcEnd, hCtxBj]; decide, hUartEnd.trans hUartj,
              (readU64_congr_u fun i hi => hPres _ (.inl (by unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans hMsgj,
              (readU64_congr_u fun i hi => hPres _ (.inl (by unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans hTagj,
              (readU64_congr_u fun i hi => hPres _ (.inr (by unfold RR_EXITED_A_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans hExAj,
              (readU64_congr_u fun i hi => hPres _ (.inr (by unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans hExBj,
              hCtxAEnd⟩
      · omega
  have hAtFB1 := hPhase1 (fB1 - RR_BOOT_STEPS) (by omega)
  rw [show RR_BOOT_STEPS + (fB1 - RR_BOOT_STEPS) = fB1 by omega] at hAtFB1
  rcases hAtFB1 with ⟨hlt, _⟩ | ⟨_, hUFB1, hPcFB1, hUartFB1, hMsgFB1, hTagFB1, hExAFB1, hExBFB1, hCtxAFB1⟩
  · omega
  -- Domain B's private byte at 0x80005000 is untouched through boot and Phase 1
  have hBByteFB1 : (afterClint fB1 mem r0 smps).irq.base.mem 0x80005000#64 = bVal := by
    have hNoB : ∀ i, RR_BOOT_STEPS ≤ i → i < fB1 → ¬ RRRunning .B (afterClint i mem r0 smps) := fun i hi1 hi2 hr => by
      rcases Nat.lt_or_eq_of_le hi1 with h | rfl
      · exact hMidB1 i h hi2 hr
      · exact absurd (hboot.1.satp.symm.trans hr.2) (by decide)
    have h1 := ((roundRobin_integrity mem hRom r0 smps fB1).2.2 .A RR_BOOT_STEPS (by omega) hboot.1 hNoB).1 0x80005000#64 (.inl (by decide))
    rw [h1, hboot.2.2.2.1, rrBootInitMem_outside mem (by decide), hMemBVal]
  obtain ⟨armB1, hArmB1Le, hArmB1Diff, hCmpFB1⟩ :=
    rr_fresh_arm_on_switch_in_u hRom r0 smps .B (Nat.le_refl _) hfB1Gt ⟨hboot.1.priv, hboot.1.satp⟩ hRunFB1 hMidB1
  -- Phase 2: Domain B executes `lui`, `lbu`, `beq`, then either loops directly (`0x00`) or calls `SYS_IPC_VERIFY_MAC` (`0x01`)
  have hFreshB0 : BitVec.ult (smps fB1).tick (afterClint fB1 mem r0 smps).mtimecmp = true := by
    rw [hCmpFB1]; exact rr_validSchedule_fresh hS hArmB1Le (by omega) (by omega)
  have hSB0 := u_step_lui hUFB1 (smps fB1) hFreshB0 (idx := 0) (by decide) (by decide) (by decide)
    (by rw [hPcFB1]; decide) ((u_dom_code_word hRom r0 smps fB1 .B (by decide)).trans hWB0)
  have hEqB1 : afterClint (fB1 + 1) mem r0 smps = stepClint (smps fB1) (afterClint fB1 mem r0 smps) := by
    rw [PhysProofOS.PreemptStrict.afterClint_add]; rfl
  rw [← hEqB1] at hSB0
  have hFreshB1 : BitVec.ult (smps (fB1 + 1)).tick (afterClint (fB1 + 1) mem r0 smps).mtimecmp = true := by
    rw [hSB0.2.2.2.2.2.2, hCmpFB1]; exact rr_validSchedule_fresh hS (by omega) (by omega) (by omega)
  have hSB1 := u_step_lbu_data hSB0.1 (smps (fB1 + 1)) hFreshB1 (idx := 1) (by decide) (by decide) (by decide)
    (by rw [hSB0.2.2.1]; decide) (by decide)
    (by rw [hSB0.2.1, hPcFB1]; decide) ((u_dom_code_word hRom r0 smps (fB1 + 1) .B (by decide)).trans hWB1)
  have hEqB2 : afterClint (fB1 + 2) mem r0 smps = stepClint (smps (fB1 + 1)) (afterClint (fB1 + 1) mem r0 smps) := by
    rw [show fB1 + 2 = (fB1 + 1) + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]; rfl
  rw [← hEqB2] at hSB1
  have hFreshB2 : BitVec.ult (smps (fB1 + 2)).tick (afterClint (fB1 + 2) mem r0 smps).mtimecmp = true := by
    rw [hSB1.2.2.2.2.2.2, hSB0.2.2.2.2.2.2, hCmpFB1]; exact rr_validSchedule_fresh hS (by omega) (by omega) (by omega)
  have hPcB2 : (afterClint (fB1 + 2) mem r0 smps).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 2) := by
    rw [hSB1.2.1, hSB0.2.1, hPcFB1]; decide
  have hSB2 := u_step_beq_x0 hSB1.1 (smps (fB1 + 2)) hFreshB2 (idx := 2) (by decide) (by decide) (by decide)
    (by rw [hPcB2]; decide) hPcB2 ((u_dom_code_word hRom r0 smps (fB1 + 2) .B (by decide)).trans hWB2)
  have hEqB3 : afterClint (fB1 + 3) mem r0 smps = stepClint (smps (fB1 + 2)) (afterClint (fB1 + 2) mem r0 smps) := by
    rw [show fB1 + 3 = (fB1 + 2) + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]; rfl
  rw [← hEqB3] at hSB2
  have hMemB3 : (afterClint (fB1 + 3) mem r0 smps).irq.base.mem = (afterClint fB1 mem r0 smps).irq.base.mem := by
    rw [hSB2.2.2.2.1, hSB1.2.2.2.2.1, hSB0.2.2.2.2.1]
  have hUartB3 : (afterClint (fB1 + 3) mem r0 smps).irq.base.uartTx = [] := by
    rw [hSB2.2.2.2.2.1, hSB1.2.2.2.2.2.1, hSB0.2.2.2.2.2.1, hUartFB1]
  have hCmpB3 : (afterClint (fB1 + 3) mem r0 smps).mtimecmp = (smps armB1).tick + RR_QUANTUM := by
    rw [hSB2.2.2.2.2.2, hSB1.2.2.2.2.2.2, hSB0.2.2.2.2.2.2, hCmpFB1]
  have hT1Val : (afterClint (fB1 + 2) mem r0 smps).irq.base.regs 6#5 = bVal.zeroExtend 64 := by
    rw [hSB1.2.2.1, hSB0.2.2.2.2.1]; simp only [show (Dom.B = Dom.A) ↔ False by decide, ↓reduceIte, hBByteFB1]
  -- Reach kB_loop ≤ 18102 at DOMB_VA_CODE + 4 * 6 with uartTx = (if bVal = 0x00#8 then [] else textRej)
  have hReachLoop : ∃ kB_loop, fB1 < kB_loop ∧ kB_loop ≤ 18102 ∧
      RRUserState .B (afterClint kB_loop mem r0 smps) ∧
      (afterClint kB_loop mem r0 smps).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 6) ∧
      ctxPc (afterClint kB_loop mem r0 smps).irq.base.mem .A = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 0) ∧
      (afterClint kB_loop mem r0 smps).irq.base.uartTx = (if bVal = 0x00#8 then [] else textRej) ∧
      readU64 (afterClint kB_loop mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 ∧
      readU64 (afterClint kB_loop mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 ∧
      (afterClint kB_loop mem r0 smps).mtimecmp = (smps armB1).tick + RR_QUANTUM := by
    rcases hb with rfl | rfl
    · refine ⟨fB1 + 3, by omega, by omega, hSB2.1, ?_, ?_, hUartB3,
        by rw [hMemB3]; exact hExAFB1, by rw [hMemB3]; exact hExBFB1, hCmpB3⟩
      · rw [hSB2.2.1, hT1Val, hPcB2]; decide
      · rw [hMemB3, hCtxAFB1]; decide
    · have hPcB3 : (afterClint (fB1 + 3) mem r0 smps).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 3) := by
        rw [hSB2.2.1, hT1Val, hPcB2]; decide
      have hFreshB3 : BitVec.ult (smps (fB1 + 3)).tick (afterClint (fB1 + 3) mem r0 smps).mtimecmp = true := by
        rw [hCmpB3]; exact rr_validSchedule_fresh hS (by omega) (by omega) (by omega)
      have hSB3 := u_step_addi hSB2.1 (smps (fB1 + 3)) hFreshB3 (idx := 3) (by decide) (by decide) (by decide)
        hPcB3 ((u_dom_code_word hRom r0 smps (fB1 + 3) .B (by decide)).trans hWB3)
      have hEqB4 : afterClint (fB1 + 4) mem r0 smps = stepClint (smps (fB1 + 3)) (afterClint (fB1 + 3) mem r0 smps) := by
        rw [show fB1 + 4 = (fB1 + 3) + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]; rfl
      rw [← hEqB4] at hSB3
      have hFreshB4 : BitVec.ult (smps (fB1 + 4)).tick (afterClint (fB1 + 4) mem r0 smps).mtimecmp = true := by
        rw [hSB3.2.2.2.2.2.2, hCmpB3]; exact rr_validSchedule_fresh hS (by omega) (by omega) (by omega)
      have hSB4 := u_step_addi hSB3.1 (smps (fB1 + 4)) hFreshB4 (idx := 4) (by decide) (by decide) (by decide)
        (by rw [hSB3.2.1, hPcB3]; decide) ((u_dom_code_word hRom r0 smps (fB1 + 4) .B (by decide)).trans hWB4)
      have hEqB5 : afterClint (fB1 + 5) mem r0 smps = stepClint (smps (fB1 + 4)) (afterClint (fB1 + 4) mem r0 smps) := by
        rw [show fB1 + 5 = (fB1 + 4) + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]; rfl
      rw [← hEqB5] at hSB4
      have hFreshB5 : BitVec.ult (smps (fB1 + 5)).tick (afterClint (fB1 + 5) mem r0 smps).mtimecmp = true := by
        rw [hSB4.2.2.2.2.2.2, hSB3.2.2.2.2.2.2, hCmpB3]; exact rr_validSchedule_fresh hS (by omega) (by omega) (by omega)
      have hSB5 := u_step_ecall hSB4.1 (smps (fB1 + 5)) hFreshB5 (idx := 5) (by decide)
        (by rw [hSB4.2.1, hSB3.2.1, hPcB3]; decide) ((u_dom_code_word hRom r0 smps (fB1 + 5) .B (by decide)).trans hWB5)
      have hEqB6 : afterClint (fB1 + 6) mem r0 smps = stepClint (smps (fB1 + 5)) (afterClint (fB1 + 5) mem r0 smps) := by
        rw [show fB1 + 6 = (fB1 + 5) + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]; rfl
      rw [← hEqB6] at hSB5
      have hMemB6 : (afterClint (fB1 + 6) mem r0 smps).irq.base.mem = (afterClint fB1 mem r0 smps).irq.base.mem := by
        rw [hSB5.2.2.2.2.1, hSB4.2.2.2.2.1, hSB3.2.2.2.2.1, hMemB3]
      have hA0_B6 : (afterClint (fB1 + 6) mem r0 smps).irq.base.regs 10#5 = 0#64 := by
        rw [hSB5.2.2.2.1, hSB4.2.2.2.1 10#5 (by decide), hSB3.2.2.1]; simp only [beq_self_eq_true, ↓reduceIte]; decide
      have hA7_B6 : (afterClint (fB1 + 6) mem r0 smps).irq.base.regs 17#5 = SYS_IPC_VERIFY_MAC := by
        rw [hSB5.2.2.2.1, hSB4.2.2.1]; simp only [beq_self_eq_true, ↓reduceIte]; decide
      have hUartB6 : (afterClint (fB1 + 6) mem r0 smps).irq.base.uartTx = [] := by
        rw [hSB5.2.2.2.2.2.1, hSB4.2.2.2.2.2.1, hSB3.2.2.2.2.2.1, hUartB3]
      have hCmpB6 : (afterClint (fB1 + 6) mem r0 smps).mtimecmp = (smps armB1).tick + RR_QUANTUM := by
        rw [hSB5.2.2.2.2.2.2, hSB4.2.2.2.2.2.2, hSB3.2.2.2.2.2.2, hCmpB3]
      obtain ⟨nV, kindV, hoV, hPostV, _, _, _, _, hVerV, _⟩ :=
        rr_trap_handles hSB5.1 (fun i => smps (fB1 + 6 + i))
      have hVp := hVerV rfl hSB5.2.2.1 hA7_B6
      dsimp only at hVp; rw [hMemB6, hMsgFB1, hTagFB1, hA0_B6] at hVp
      have hCond1 : BitVec.ult (0#64 ^^^ 0#64) PhysProofOS.PreemptStrict.P61_BV = true := by decide
      have hCond2 : (tagOf (0#64 ^^^ 0#64) == SENTINEL_TAG) = false :=
        beq_false_of_ne (PhysProofOS.PreemptStrict.tagOf_ne_sentinel _)
      simp only [hCond1, hCond2, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] at hVp
      obtain ⟨hKV, _⟩ := hVp; subst hKV
      rw [← PhysProofOS.PreemptStrict.afterClint_add] at hPostV
      obtain ⟨_, _, _, _, hUartV, _, hCmpV, _, hNoRearmV⟩ := hoV.post
      rw [← PhysProofOS.PreemptStrict.afterClint_add] at hUartV hCmpV hNoRearmV
      have hPresOut : ∀ a, inMailbox a = false → inCtx .B a = false →
          (afterClint (fB1 + 6 + nV) mem r0 smps).irq.base.mem a = (afterClint fB1 mem r0 smps).irq.base.mem a :=
        fun a h1 h2 => ((hNoRearmV rfl).2.2.1 a h1 h2).trans (by rw [hMemB6])
      refine ⟨fB1 + 6 + nV, by omega, by have := hoV.bound; omega, hPostV, ?_, ?_, ?_, ?_, ?_, hCmpV.trans hCmpB6⟩
      · rw [(hNoRearmV rfl).1, hSB5.2.1, hSB4.2.1, hSB3.2.1, hPcB3]; decide
      · have hEqC : ctxPc (afterClint (fB1 + 6 + nV) mem r0 smps).irq.base.mem .A =
            ctxPc (afterClint fB1 mem r0 smps).irq.base.mem .A :=
          readU64_congr_u fun i hi => hPresOut _
            (by rw [← Bool.not_eq_true, inMailbox_iff_u]; unfold ctxBase RR_CTX_A_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
            (by rw [← Bool.not_eq_true, inCtx_iff]; unfold ctxBase RR_CTX_A_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        rw [hEqC, hCtxAFB1]; decide
      · rw [hUartV, hUartB6]; decide
      · rw [readU64_congr_u fun i hi => hPresOut _
          (by rw [← Bool.not_eq_true, inMailbox_iff_u]; unfold RR_EXITED_A_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (by rw [← Bool.not_eq_true, inCtx_iff]; unfold RR_EXITED_A_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
        exact hExAFB1
      · rw [readU64_congr_u fun i hi => hPresOut _
          (by rw [← Bool.not_eq_true, inMailbox_iff_u]; unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          (by rw [← Bool.not_eq_true, inCtx_iff]; unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
        exact hExBFB1
  obtain ⟨kB_loop, hkBLGt, hkBLLe, hUBL, hPcBL, hCtxABL, hUartBL, hExABL, hExBBL, hCmpBL⟩ := hReachLoop
  have hInv := rr_dual_jal0_inv hRom r0 smps (k0 := kB_loop) (d0 := .B) (idxA := 0) (idxB := 6)
    (by decide) (by decide) hWA0 hWB6 (uFixed := if bVal = 0x00#8 then [] else textRej)
    hUBL hPcBL hCtxABL hUartBL hExABL hExBBL
  obtain ⟨jA2_raw, hjA2Gt, hjA2Le, hUA2_raw, _⟩ :=
    roundRobin_b_loops_a_still_runs r0 hS hUBL hCmpBL hExABL (by omega)
  obtain ⟨fA2, hfA2Gt, hfA2Le, hRunFA2, hMidA2⟩ :=
    next_index (P := fun t => RRRunning .A (afterClint t mem r0 smps))
      (k := kB_loop) (jA2_raw - kB_loop - 1) jA2_raw (by omega) ⟨hUA2_raw.priv, hUA2_raw.satp⟩
  have hFA2Le : fA2 ≤ 27000 := by omega
  have hExecFA2 : Exec .A mem r0 smps fA2 :=
    rr_exec_on_switch_in hRom r0 hS .A (by omega) hfA2Gt (by omega) ⟨hUBL.priv, hUBL.satp⟩ hRunFA2 hMidA2
  obtain ⟨NA, sA, hIA, hEndA⟩ := exists_instructions_to fA2 hExecFA2
  have hsA0 : sA 0 = RR_BOOT_STEPS := by
    have hGe := running_ge_boot_u hRom r0 smps hIA.first.1.1
    have hLe := Nat.le_of_not_lt fun hlt => hIA.first.2 RR_BOOT_STEPS hlt hExecA0
    omega
  have hNA : 1 ≤ NA := hIA.pos_of_lt (by rw [hEndA]; omega) hExecA0
  refine ⟨NA, sA, fB1, hNA, hIA, hsA0, by omega, by rw [hEndA]; omega, by rw [hEndA]; exact hFA2Le, hRunFB1, ?_⟩
  intro k d hk hRun
  have h := hInv (k - kB_loop); rw [show kB_loop + (k - kB_loop) = k by rw [hEndA] at hk; omega] at h
  rcases h with ⟨_, _, _, _, hU, _⟩ | ⟨_, j, n, _, _, ho, _, _, _, _, _, _, hj1, hj2⟩
  · exact hU
  · have hm := (ho.mode (k - j) (by omega)).1
    rw [← PhysProofOS.PreemptStrict.afterClint_add, show j + (k - j) = k by omega] at hm
    exact absurd (hm.symm.trans hRun.1) (by decide)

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
  let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x00#8 else 0#8
  let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x01#8 else 0#8
  let mem1 := rrOverlayPrograms [RR_JAL0_WORD] rrLeakDomB bg1
  let mem2 := rrOverlayPrograms [RR_JAL0_WORD] rrLeakDomB bg2
  have hR1 : RRRomLoaded mem1 := rrOverlayPrograms_romLoaded [RR_JAL0_WORD] rrLeakDomB bg1
  have hR2 : RRRomLoaded mem2 := rrOverlayPrograms_romLoaded [RR_JAL0_WORD] rrLeakDomB bg2
  have hAgreeOut : ∀ a, a ≠ 0x80005000#64 → mem1 a = mem2 a := fun a hne =>
    ov_eq_of_bg_eq _ _ (by simp [bg1, bg2, hne])
  have hAgreeA : ∀ a, Dom.A.own a = true → mem1 a = mem2 a := fun a ha =>
    hAgreeOut a (fun e => by subst e; unfold Dom.own Dom.code Dom.data inDomACode inDomAData at ha; exact absurd ha (by decide))
  have hB1 : mem1 0x80005000#64 = 0x00#8 := by
    dsimp only [mem1]; rw [ov_keep_data _ _ (by decide) (by decide) bg1 (.inr rfl)]; decide
  have hB2 : mem2 0x80005000#64 = 0x01#8 := by
    dsimp only [mem2]; rw [ov_keep_data _ _ (by decide) (by decide) bg2 (.inr rfl)]; decide
  have hTr1 := rr_jalA_leakB_trace hR1 (.inl rfl)
    (rrOverlayPrograms_domA_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg1) (i := 0) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg1) (i := 0) (by decide) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg1) (i := 1) (by decide) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg1) (i := 2) (by decide) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg1) (i := 3) (by decide) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg1) (i := 4) (by decide) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg1) (i := 5) (by decide) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg1) (i := 6) (by decide) (by decide) (by decide))
    hB1 r0 hS1
  have hTr2 := rr_jalA_leakB_trace hR2 (.inr rfl)
    (rrOverlayPrograms_domA_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg2) (i := 0) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg2) (i := 0) (by decide) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg2) (i := 1) (by decide) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg2) (i := 2) (by decide) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg2) (i := 3) (by decide) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg2) (i := 4) (by decide) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg2) (i := 5) (by decide) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg2) (i := 6) (by decide) (by decide) (by decide))
    hB2 r0' hS2
  obtain ⟨NA1, sA1, jB1, hNA1, hIA1, _, hLt1a, hLt1b, hLe1, hRunB1, hU1⟩ := hTr1
  obtain ⟨NA2, sA2, jB2, hNA2, hIA2, _, hLt2a, hLt2b, hLe2, hRunB2, hU2⟩ := hTr2
  have hNA1Le : NA1 ≤ 27000 := Nat.le_trans (hIA1.le_self NA1 (Nat.le_refl _)) hLe1
  have hNA2Le : NA2 ≤ 27000 := Nat.le_trans (hIA2.le_self NA2 (Nat.le_refl _)) hLe2
  have hNeUart : ([] : List (BitVec 8)) ≠ textRej := by decide
  by_cases hCmp : NA1 ≤ NA2
  · obtain ⟨sA1', hIA1', _⟩ :=
      A_gets_equally_far hR2 hR1 (fun a ha => (hAgreeA a ha).symm) r0' r0 hS1 sA2 NA2 hIA2 (by unfold RR_BOOT_STEPS; omega)
    have hs0Eq : sA1' 0 = sA1 0 := (hIA1'.take hCmp).unique hIA1 0 (Nat.zero_le _)
    have hsNA1Eq : sA1' NA1 = sA1 NA1 := (hIA1'.take hCmp).unique hIA1 NA1 (Nat.le_refl _)
    have hMono : sA1 NA1 ≤ sA1' NA2 := by
      rw [← hsNA1Eq]; rcases Nat.lt_or_eq_of_le hCmp with hlt | rfl
      · exact Nat.le_of_lt (hIA1'.strictMono hlt (Nat.le_refl _))
      · exact Nat.le_refl _
    have hUart1 : (afterClint (sA1' NA2) mem1 r0 smps1).irq.base.uartTx = [] := by
      simpa using hU1 (sA1' NA2) .A hMono (hIA1'.exec NA2 (Nat.le_refl _)).1
    have hUart2 : (afterClint (sA2 NA2) mem2 r0' smps2).irq.base.uartTx = textRej := by
      simpa [show (0x01#8 : BitVec 8) = 0x00#8 ↔ False by decide] using hU2 (sA2 NA2) .A (Nat.le_refl _) (hIA2.exec NA2 (Nat.le_refl _)).1
    exact ⟨mem1, mem2, sA1', sA2, NA2, jB1, jB2, hR1, hR2, hAgreeOut, hB1, hB2, hNA2, hIA1', hIA2,
      by omega, by omega, hRunB1, hLt2a, hLt2b, hRunB2,
      A_learns_nothing_no_timer hR1 hR2 hAgreeA r0 r0' smps1 smps2 sA1' sA2 NA2 hIA1' hIA2,
      hUart1, hUart2, by rw [hUart1, hUart2]; exact hNeUart⟩
  · have hCmp' : NA2 ≤ NA1 := by omega
    obtain ⟨sA2', hIA2', _⟩ :=
      A_gets_equally_far hR1 hR2 hAgreeA r0 r0' hS2 sA1 NA1 hIA1 (by unfold RR_BOOT_STEPS; omega)
    have hs0Eq : sA2' 0 = sA2 0 := (hIA2'.take hCmp').unique hIA2 0 (Nat.zero_le _)
    have hsNA2Eq : sA2' NA2 = sA2 NA2 := (hIA2'.take hCmp').unique hIA2 NA2 (Nat.le_refl _)
    have hMono : sA2 NA2 ≤ sA2' NA1 := by
      rw [← hsNA2Eq]; rcases Nat.lt_or_eq_of_le hCmp' with hlt | rfl
      · exact Nat.le_of_lt (hIA2'.strictMono hlt (Nat.le_refl _))
      · exact Nat.le_refl _
    have hUart1 : (afterClint (sA1 NA1) mem1 r0 smps1).irq.base.uartTx = [] := by
      simpa using hU1 (sA1 NA1) .A (Nat.le_refl _) (hIA1.exec NA1 (Nat.le_refl _)).1
    have hUart2 : (afterClint (sA2' NA1) mem2 r0' smps2).irq.base.uartTx = textRej := by
      simpa [show (0x01#8 : BitVec 8) = 0x00#8 ↔ False by decide] using hU2 (sA2' NA1) .A hMono (hIA2'.exec NA1 (Nat.le_refl _)).1
    exact ⟨mem1, mem2, sA1, sA2', NA1, jB1, jB2, hR1, hR2, hAgreeOut, hB1, hB2, hNA1, hIA1, hIA2',
      hLt1a, hLt1b, hRunB1, by omega, by omega, hRunB2,
      A_learns_nothing_no_timer hR1 hR2 hAgreeA r0 r0' smps1 smps2 sA1 sA2' NA1 hIA1 hIA2',
      hUart1, hUart2, by rw [hUart1, hUart2]; exact hNeUart⟩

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
  intro hAll
  let r0 : BitVec 5 → BitVec 64 := fun _ => 0#64
  let smps := rrWitnessSchedule (fun _ => 0#1)
  have hS : ValidSchedule smps := rrWitnessSchedule_valid (fun _ => 0#1)
  obtain ⟨mem1, mem2, s1, s2, N, _, _, hR1, hR2, hOut, _, _, _, hI1, hI2, _, _, _, _, _, _, _, _, _, hNe⟩ :=
    roundRobin_B_leaks_secret_to_uart r0 r0 hS hS
  have hA : ∀ a, Dom.A.own a = true → mem1 a = mem2 a := fun a ha =>
    hOut a (fun e => by subst e; unfold Dom.own Dom.code Dom.data inDomACode inDomAData at ha; exact absurd ha (by decide))
  exact hNe (hAll mem1 mem2 hR1 hR2 hA r0 smps s1 s2 N hI1 hI2)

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

/-! #### Intermediate-step empty-mailbox preservation for the 5 Leak-2 trap handlers -/

private def rrCheckRearmNoMb (dst : Dom) : Nat → RRMSym → Bool
  | 0, s =>
    s.mbMsg == some 0#64 && s.mbTag == some SENTINEL_TAG &&
    s.pcIdx == 253 && s.halted == false &&
    s.mstatus == 0x0000000A00000000#64 && s.mtvec == RR_TRAP_HANDLER_PC &&
    s.mscratch == 0#64 && s.pmpcfg0 == STAGE3_PMPCFG0 &&
    s.regs.get? 31#5 == some (ctxBase dst)
  | n + 1, s =>
    s.mbMsg == some 0#64 && s.mbTag == some SENTINEL_TAG &&
    match rrMStep s with
    | none => false
    | some s' => rrCheckRearmNoMb dst n s'

private def rrCheckHaltNoMb : Nat → RRMSym → Bool
  | 0, s => s.mbMsg == some 0#64 && s.mbTag == some SENTINEL_TAG && s.halted == true
  | n + 1, s =>
    s.mbMsg == some 0#64 && s.mbTag == some SENTINEL_TAG &&
    match rrMStep s with
    | none => false
    | some s' => rrCheckHaltNoMb n s'

private theorem rrCheckRearmNoMb_sound (dst : Dom) :
    ∀ (n : Nat) (s : RRMSym) (r0 : BitVec 5 → BitVec 64) (mem0 : BitVec 64 → BitVec 8)
      (uart0 : List (BitVec 8)) (m : ClintState) (smps : Nat → Sample),
      s.Matches r0 mem0 uart0 m → rrCheckRearmNoMb dst n s = true →
      (∃ sEnd : RRMSym, sEnd.Matches r0 mem0 uart0 (runClint n smps m) ∧
        sEnd.pcIdx = 253 ∧ sEnd.halted = false ∧
        sEnd.mstatus = 0x0000000A00000000#64 ∧ sEnd.mtvec = RR_TRAP_HANDLER_PC ∧
        sEnd.mscratch = 0#64 ∧ sEnd.pmpcfg0 = STAGE3_PMPCFG0 ∧
        sEnd.regs.get? 31#5 = some (ctxBase dst)) ∧
      (∀ i, i < n → (runClint i smps m).irq.base.privMode = PRIV_M ∧ (runClint i smps m).irq.base.halted = false) ∧
      (∀ i, i ≤ n →
        readU64 (runClint i smps m).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
        readU64 (runClint i smps m).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG)
  | 0, s, _, _, _, m, _, hm, hc => by
    unfold rrCheckRearmNoMb at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hM, hT⟩, hPc⟩, hH⟩, hMs⟩, hMt⟩, hMsc⟩, hPmp⟩, hT6⟩ := hc
    refine ⟨⟨s, hm, hPc, hH, hMs, hMt, hMsc, hPmp, hT6⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun i hi => ?_⟩
    cases Nat.le_zero.mp hi
    exact ⟨by dsimp only [runClint]; rw [hm.mem]; exact hm.mbMsgOk 0#64 hM,
           by dsimp only [runClint]; rw [hm.mem]; exact hm.mbTagOk SENTINEL_TAG hT⟩
  | n + 1, s, r0, mem0, uart0, m, smps, hm, hc => by
    unfold rrCheckRearmNoMb at hc
    cases hs : rrMStep s with
    | none => rw [hs] at hc; simp at hc
    | some s1 =>
      rw [hs] at hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hM, hT⟩, hc1⟩ := hc
      obtain ⟨hm1, _⟩ := rrMStep_sound hm hs (smps 0)
      have hH0 : s.halted = false := by
        unfold rrMStep at hs; cases hh : s.halted <;> simp [hh] at hs; rfl
      obtain ⟨hEnd, hMode, hMb⟩ := rrCheckRearmNoMb_sound dst n s1 r0 mem0 uart0 (stepClint (smps 0) m) (fun k => smps (k + 1)) hm1 hc1
      refine ⟨hEnd, fun i hi => ?_, fun i hi => ?_⟩
      · cases i with
        | zero => exact ⟨hm.priv, hm.halted.trans hH0⟩
        | succ i => exact hMode i (Nat.lt_of_succ_lt_succ hi)
      · cases i with
        | zero => exact ⟨by dsimp only [runClint]; rw [hm.mem]; exact hm.mbMsgOk 0#64 hM,
                         by dsimp only [runClint]; rw [hm.mem]; exact hm.mbTagOk SENTINEL_TAG hT⟩
        | succ i => exact hMb i (Nat.le_of_succ_le_succ hi)

private theorem rrCheckHaltNoMb_sound :
    ∀ (n : Nat) (s : RRMSym) (r0 : BitVec 5 → BitVec 64) (mem0 : BitVec 64 → BitVec 8)
      (uart0 : List (BitVec 8)) (m : ClintState) (smps : Nat → Sample),
      s.Matches r0 mem0 uart0 m → rrCheckHaltNoMb n s = true →
      (runClint n smps m).irq.base.halted = true ∧
      (∀ i, i < n → (runClint i smps m).irq.base.privMode = PRIV_M ∧ (runClint i smps m).irq.base.halted = false) ∧
      (∀ i, i ≤ n →
        readU64 (runClint i smps m).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
        readU64 (runClint i smps m).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG)
  | 0, s, _, _, _, m, _, hm, hc => by
    unfold rrCheckHaltNoMb at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hM, hT⟩, hH⟩ := hc
    refine ⟨hm.halted.trans hH, fun _ h => absurd h (Nat.not_lt_zero _), fun i hi => ?_⟩
    cases Nat.le_zero.mp hi
    exact ⟨by dsimp only [runClint]; rw [hm.mem]; exact hm.mbMsgOk 0#64 hM,
           by dsimp only [runClint]; rw [hm.mem]; exact hm.mbTagOk SENTINEL_TAG hT⟩
  | n + 1, s, r0, mem0, uart0, m, smps, hm, hc => by
    unfold rrCheckHaltNoMb at hc
    cases hs : rrMStep s with
    | none => rw [hs] at hc; simp at hc
    | some s1 =>
      rw [hs] at hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hM, hT⟩, hc1⟩ := hc
      obtain ⟨hm1, _⟩ := rrMStep_sound hm hs (smps 0)
      have hH0 : s.halted = false := by
        unfold rrMStep at hs; cases hh : s.halted <;> simp [hh] at hs; rfl
      obtain ⟨hEnd, hMode, hMb⟩ := rrCheckHaltNoMb_sound n s1 r0 mem0 uart0 (stepClint (smps 0) m) (fun k => smps (k + 1)) hm1 hc1
      refine ⟨hEnd, fun i hi => ?_, fun i hi => ?_⟩
      · cases i with
        | zero => exact ⟨hm.priv, hm.halted.trans hH0⟩
        | succ i => exact hMode i (Nat.lt_of_succ_lt_succ hi)
      · cases i with
        | zero => exact ⟨by dsimp only [runClint]; rw [hm.mem]; exact hm.mbMsgOk 0#64 hM,
                         by dsimp only [runClint]; rw [hm.mem]; exact hm.mbTagOk SENTINEL_TAG hT⟩
        | succ i => exact hMb i (Nat.le_of_succ_le_succ hi)

private def rrDispConc (d : Dom) (exB : BitVec 64) (swOpt a0Opt a7Opt : Option (BitVec 64))
    (epc mcause : BitVec 64) : RRMSym :=
  rrLockedSym 145 (PhysProofOS.PreemptStrict.Regs32.empty.set 31#5 (ctxBase d)) [] [] d
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some 0#64) (some SENTINEL_TAG) (some (domCode d))
    (some 0#64) (some exB) swOpt none a0Opt a7Opt epc mcause 0#64 0#64 d.satp 0x80#64

private theorem rr_dispConc_matches_u (d : Dom) {exB : BitVec 64} {swOpt a0Opt a7Opt : Option (BitVec 64)}
    {epc mcause : BitVec 64} {m m1 : ClintState} (ht : RRTrapState d m)
    (hMsg : readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64)
    (hTag : readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG)
    (hExA : readU64 m.irq.base.mem RR_EXITED_A_ADDR = 0#64)
    (hExB : readU64 m.irq.base.mem RR_EXITED_B_ADDR = exB)
    (hSw : ∀ v, swOpt = some v → readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR = v)
    (hA0 : ∀ v, a0Opt = some v → m.irq.base.regs 10#5 = v)
    (hA7 : ∀ v, a7Opt = some v → m.irq.base.regs 17#5 = v)
    (hEpc : m.irq.base.mepc = epc) (hMc : m.irq.base.mcause = mcause)
    (hMv : m.irq.base.mtval = 0#64) (hMie : m.irq.mie = 0x80#64)
    (hMb1 : MModeBase m1) (hPc1 : m1.irq.base.pc = rrPcOf 145)
    (hMem1 : m1.irq.base.mem = writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs)
    (hT6 : m1.irq.base.regs 31#5 = ctxBase d)
    (hMsc1 : m1.irq.base.aux.mscratch = 0#64) (hSatp1 : m1.irq.base.satp = d.satp)
    (hMs1 : m1.irq.base.mstatus = 0x0000000A00000000#64) (hMtvec1 : m1.irq.base.mtvec = RR_TRAP_HANDLER_PC)
    (hMepc1 : m1.irq.base.mepc = m.irq.base.mepc) (hMcause1 : m1.irq.base.mcause = m.irq.base.mcause)
    (hMtval1 : m1.irq.base.mtval = m.irq.base.mtval) (hUart1 : m1.irq.base.uartTx = m.irq.base.uartTx)
    (hMie1 : m1.irq.mie = m.irq.mie) :
    (rrDispConc d exB swOpt a0Opt a7Opt epc mcause).Matches
      m1.irq.base.regs (writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs) m.irq.base.uartTx m1 := by
  have hOutRd : ∀ slot : BitVec 64, slot.toNat + 8 ≤ 0x80001100 →
      readU64 (writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs) slot = readU64 m.irq.base.mem slot := fun slot hsl =>
    readU64_congr_u fun j hj => writeCtx_outside _ d _ _ (by
      rw [← Bool.not_eq_true, inCtx_iff]; cases d <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hRegs1 : ∀ r, m1.irq.base.regs r = (PhysProofOS.PreemptStrict.Regs32.empty.set 31#5 (ctxBase d)).eval m1.irq.base.regs r := fun r => by
    rw [PhysProofOS.PreemptStrict.Regs32.eval_set]; simp only [show (31#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
    split
    · next h => rw [eq_of_beq h]; exact hT6
    · exact (PhysProofOS.PreemptStrict.Regs32.eval_empty _ hMb1.x0 r).symm
  have hCtxA0 : readU64 (writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs) (ctxBase d + 80#64) = m.irq.base.regs 10#5 := by
    have h := ctxReg_writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs ht.x0 10#5
    unfold ctxReg at h; simpa using h
  have hCtxA7 : readU64 (writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs) (ctxBase d + 136#64) = m.irq.base.regs 17#5 := by
    have h := ctxReg_writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs ht.x0 17#5
    unfold ctxReg at h; simpa using h
  exact {
    priv := hMb1.priv, pc := hPc1, regs := hRegs1, mem := hMem1, rom := hMem1 ▸ hMb1.rom,
    uart := hUart1.trans (List.append_nil _).symm,
    k1Ok := fun _ hv => by cases hv; exact (hOutRd _ (by decide)).trans ht.k1,
    k2Ok := fun _ hv => by cases hv; exact (hOutRd _ (by decide)).trans ht.k2,
    mbMsgOk := fun _ hv => by cases hv; exact (hOutRd _ (by decide)).trans hMsg,
    mbTagOk := fun _ hv => by cases hv; exact (hOutRd _ (by decide)).trans hTag,
    curDomOk := fun _ hv => by cases hv; exact (hOutRd _ (by decide)).trans ht.curDom,
    exAOk := fun _ hv => by cases hv; exact (hOutRd _ (by decide)).trans hExA,
    exBOk := fun _ hv => by cases hv; exact (hOutRd _ (by decide)).trans hExB,
    swCntOk := fun v hv => (hOutRd _ (by decide)).trans (hSw v hv),
    ctxPcOk := fun _ hv => (nomatch hv),
    ctxA0Ok := fun v hv => hCtxA0.trans (hA0 v hv),
    ctxA7Ok := fun v hv => hCtxA7.trans (hA7 v hv),
    mstatus := hMs1, mieOff := (show (0x0000000A00000000#64 : BitVec 64).getLsbD 3 = false by decide),
    mprvOff := (show (0x0000000A00000000#64 : BitVec 64).getLsbD 17 = false by decide),
    mtvec := hMtvec1, mepc := hMepc1.trans hEpc, mcause := hMcause1.trans hMc,
    mtval := hMtval1.trans hMv, mscratch := hMsc1,
    satp := hSatp1, pmpcfg0 := hMb1.pmp.1, pmpaddr0 := hMb1.pmp.2.1, pmpaddr1 := hMb1.pmp.2.2.1,
    pmpaddr2 := hMb1.pmp.2.2.2.1, pmpaddr3 := hMb1.pmp.2.2.2.2.1, pmpaddr4 := hMb1.pmp.2.2.2.2.2.1,
    pmpaddr5 := hMb1.pmp.2.2.2.2.2.2.1, pmpaddr6 := hMb1.pmp.2.2.2.2.2.2.2.1, pmpaddr7 := hMb1.pmp.2.2.2.2.2.2.2.2,
    pmpOk := .inr hMb1.pmp, mie := hMie1.trans hMie, soft := hMb1.soft, msip := hMb1.msip,
    halted := hMb1.halted, trapped := hMb1.trapped }

private theorem runClint_add_u (a b : Nat) (smps : Nat → Sample) (m : ClintState) :
    runClint (a + b) smps m = runClint b (fun i => smps (a + i)) (runClint a smps m) := by
  induction a generalizing m smps with
  | zero => simp [runClint]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [runClint, Nat.succ_add]
    exact ih (fun i => smps (i + 1)) (stepClint (smps 0) m)

private theorem rr_trap_rearm_empty_mb {d dst : Dom} {exB : BitVec 64}
    {swOpt a0Opt a7Opt : Option (BitVec 64)} {epc mcause : BitVec 64}
    {m : ClintState} {n nD : Nat} {smps : Nat → Sample}
    {kind : RROutcomeKind} (ht : RRTrapState d m) (ho : RROutcome d m n smps kind)
    (hNonHalt : ∀ ce, kind ≠ .haltBoth ce)
    (hMsg : readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64)
    (hTag : readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG)
    (hExA : readU64 m.irq.base.mem RR_EXITED_A_ADDR = 0#64)
    (hExB : readU64 m.irq.base.mem RR_EXITED_B_ADDR = exB)
    (hSw : ∀ v, swOpt = some v → readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR = v)
    (hA0 : ∀ v, a0Opt = some v → m.irq.base.regs 10#5 = v)
    (hA7 : ∀ v, a7Opt = some v → m.irq.base.regs 17#5 = v)
    (hEpc : m.irq.base.mepc = epc) (hMc : m.irq.base.mcause = mcause)
    (hMv : m.irq.base.mtval = 0#64) (hMie : m.irq.mie = 0x80#64)
    (hChk : rrCheckRearmNoMb dst nD (rrDispConc d exB swOpt a0Opt a7Opt epc mcause) = true) :
    ∀ i, i ≤ n →
      readU64 (runClint i smps m).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
      readU64 (runClint i smps m).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
  have hb0 : MModeBase m :=
    { rom := ht.rom, pmp := ht.pmp, priv := ht.priv, halted := ht.running.1, trapped := ht.running.2,
      mieOff := by rw [ht.mstatus]; decide, mprvOff := by rw [ht.mstatus]; decide,
      x0 := ht.x0, soft := ht.soft, msip := ht.msip }
  obtain ⟨hMb1, hPc1, hMem1, hT6_1, hMsc1, hSatp1, hMs1, hMtvec1, hMepc1, hMc1, hMv1, hU1, hMie1, _, _, hMode1, hOut1⟩ :=
    rr_save_entry_runs d hb0 ht.pc ht.satp ht.mstatus ht.mtvec ht.mscratch smps
  have hm1 := rr_dispConc_matches_u d ht hMsg hTag hExA hExB hSw hA0 hA7 hEpc hMc hMv hMie
    hMb1 hPc1 hMem1 hT6_1 hMsc1 hSatp1 hMs1 hMtvec1 hMepc1 hMc1 hMv1 hU1 hMie1
  obtain ⟨⟨sEnd, hm2, hPc2, hH2, hMs2, hMt2, hMsc2, hPmp2, hT6_2⟩, hMode2, hMb2⟩ :=
    rrCheckRearmNoMb_sound dst nD _ _ _ _ (runClint (nSave d) smps m) (fun j => smps (nSave d + j)) hm1 hChk
  have hPmpAct : stage3PmpActive (runClint nD (fun j => smps (nSave d + j)) (runClint (nSave d) smps m)).irq.base := by
    rcases hm2.pmpOk with h0 | hp
    · exact absurd (hPmp2.symm.trans h0) (by decide)
    · exact hp
  have hMb2Base : MModeBase (runClint nD (fun j => smps (nSave d + j)) (runClint (nSave d) smps m)) :=
    { rom := hm2.mem ▸ hm2.rom, pmp := hPmpAct, priv := hm2.priv, halted := hm2.halted.trans hH2,
      trapped := hm2.trapped, mieOff := by rw [hm2.mstatus]; exact hm2.mieOff,
      mprvOff := by rw [hm2.mstatus]; exact hm2.mprvOff,
      x0 := hm2.regs 0#5, soft := hm2.soft, msip := hm2.msip }
  have hT6Val : (runClint nD (fun j => smps (nSave d + j)) (runClint (nSave d) smps m)).irq.base.regs 31#5 = ctxBase dst := by
    rw [hm2.regs 31#5]; exact PhysProofOS.PreemptStrict.Regs32.eval_of_get? _ _ hT6_2
  obtain ⟨hPriv3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMode3, hOut3⟩ :=
    rr_rearm_restore_mret_runs dst hMb2Base (hm2.pc.trans (by rw [hPc2])) hT6Val
      (hm2.mstatus.trans hMs2) (hm2.mtvec.trans hMt2) (hm2.mscratch.trans hMsc2)
      (fun j => smps (nSave d + nD + j))
  have hEndPrivU : (runClint n smps m).irq.base.privMode = PRIV_U := by
    cases kind with
    | retSame _ _ => exact ho.post.1
    | switchOther _ => exact ho.post.1
    | haltBoth ce => exact absurd rfl (hNonHalt ce)
  have hModeAll : ∀ i, i < nSave d + nD + 42 → (runClint i smps m).irq.base.privMode = PRIV_M := by
    intro i hi
    by_cases h1 : i < nSave d
    · exact (hMode1 i h1).1
    · by_cases h2 : i < nSave d + nD
      · rw [show i = nSave d + (i - nSave d) by omega, runClint_add_u]
        exact (hMode2 (i - nSave d) (by omega)).1
      · rw [show i = (nSave d + nD) + (i - (nSave d + nD)) by omega, runClint_add_u, runClint_add_u]
        exact (hMode3 (i - (nSave d + nD)) (by omega)).1
  have hEqN : n = nSave d + nD + 42 := by
    rcases Nat.lt_trichotomy n (nSave d + nD + 42) with hlt | heq | hgt
    · exact absurd ((hModeAll n hlt).symm.trans hEndPrivU) (by decide)
    · exact heq
    · have h1 := (ho.mode (nSave d + nD + 42) hgt).1
      rw [runClint_add_u (nSave d + nD) 42, runClint_add_u (nSave d) nD] at h1
      exact absurd (h1.symm.trans hPriv3) (by decide)
  intro i hi; rw [hEqN] at hi
  by_cases h1 : i ≤ nSave d
  · have hEqMb : ∀ a, inMailbox a = true → (runClint i smps m).irq.base.mem a = m.irq.base.mem a := fun a ha =>
      (hOut1 i h1).2 a (inMailbox_disj_ctx_u d ha)
    exact ⟨(readU64_msg_of_mb_eq hEqMb).trans hMsg, (readU64_tag_of_mb_eq hEqMb).trans hTag⟩
  · by_cases h2 : i ≤ nSave d + nD
    · rw [show i = nSave d + (i - nSave d) by omega, runClint_add_u]
      exact hMb2 (i - nSave d) (by omega)
    · rw [show i = (nSave d + nD) + (i - (nSave d + nD)) by omega, runClint_add_u, runClint_add_u]
      rw [(hOut3 (i - (nSave d + nD)) (by omega)).1]
      exact hMb2 nD (Nat.le_refl _)

private theorem rr_trap_halt_empty_mb {d : Dom} {exB : BitVec 64}
    {swOpt a0Opt a7Opt : Option (BitVec 64)} {epc mcause : BitVec 64}
    {m : ClintState} {n nD : Nat} {smps : Nat → Sample}
    {ce : Bool} (ht : RRTrapState d m) (ho : RROutcome d m n smps (.haltBoth ce))
    (hMsg : readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64)
    (hTag : readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG)
    (hExA : readU64 m.irq.base.mem RR_EXITED_A_ADDR = 0#64)
    (hExB : readU64 m.irq.base.mem RR_EXITED_B_ADDR = exB)
    (hSw : ∀ v, swOpt = some v → readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR = v)
    (hA0 : ∀ v, a0Opt = some v → m.irq.base.regs 10#5 = v)
    (hA7 : ∀ v, a7Opt = some v → m.irq.base.regs 17#5 = v)
    (hEpc : m.irq.base.mepc = epc) (hMc : m.irq.base.mcause = mcause)
    (hMv : m.irq.base.mtval = 0#64) (hMie : m.irq.mie = 0x80#64)
    (hChk : rrCheckHaltNoMb nD (rrDispConc d exB swOpt a0Opt a7Opt epc mcause) = true) :
    ∀ i, i ≤ n →
      readU64 (runClint i smps m).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
      readU64 (runClint i smps m).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
  have hb0 : MModeBase m :=
    { rom := ht.rom, pmp := ht.pmp, priv := ht.priv, halted := ht.running.1, trapped := ht.running.2,
      mieOff := by rw [ht.mstatus]; decide, mprvOff := by rw [ht.mstatus]; decide,
      x0 := ht.x0, soft := ht.soft, msip := ht.msip }
  obtain ⟨hMb1, hPc1, hMem1, hT6_1, hMsc1, hSatp1, hMs1, hMtvec1, hMepc1, hMc1, hMv1, hU1, hMie1, _, _, hMode1, hOut1⟩ :=
    rr_save_entry_runs d hb0 ht.pc ht.satp ht.mstatus ht.mtvec ht.mscratch smps
  have hm1 := rr_dispConc_matches_u d ht hMsg hTag hExA hExB hSw hA0 hA7 hEpc hMc hMv hMie
    hMb1 hPc1 hMem1 hT6_1 hMsc1 hSatp1 hMs1 hMtvec1 hMepc1 hMc1 hMv1 hU1 hMie1
  obtain ⟨hHalt2, hMode2, hMb2⟩ :=
    rrCheckHaltNoMb_sound nD _ _ _ _ (runClint (nSave d) smps m) (fun j => smps (nSave d + j)) hm1 hChk
  have hHaltEnd : (runClint n smps m).irq.base.halted = true := ho.post.2.1
  have hModeAll : ∀ i, i < nSave d + nD → (runClint i smps m).irq.base.halted = false := by
    intro i hi
    by_cases h1 : i < nSave d
    · exact (hMode1 i h1).2
    · rw [show i = nSave d + (i - nSave d) by omega, runClint_add_u]
      exact (hMode2 (i - nSave d) (by omega)).2
  have hEqN : n = nSave d + nD := by
    rcases Nat.lt_trichotomy n (nSave d + nD) with hlt | heq | hgt
    · exact absurd ((hModeAll n hlt).symm.trans hHaltEnd) (by decide)
    · exact heq
    · have h1 := (ho.mode (nSave d + nD) hgt).2
      rw [runClint_add_u (nSave d) nD] at h1
      exact absurd (h1.symm.trans hHalt2) (by decide)
  intro i hi; rw [hEqN] at hi
  by_cases h1 : i ≤ nSave d
  · have hEqMb : ∀ a, inMailbox a = true → (runClint i smps m).irq.base.mem a = m.irq.base.mem a := fun a ha =>
      (hOut1 i h1).2 a (inMailbox_disj_ctx_u d ha)
    exact ⟨(readU64_msg_of_mb_eq hEqMb).trans hMsg, (readU64_tag_of_mb_eq hEqMb).trans hTag⟩
  · rw [show i = nSave d + (i - nSave d) by omega, runClint_add_u]
    exact hMb2 (i - nSave d) (by omega)

private theorem rrCheck_mti_stay_A : ∀ j : Fin 10,
    rrCheckRearmNoMb .A 12 (rrDispConc .A 1#64 none none none (DOMA_VA_CODE + BitVec.ofNat 64 (4 * j.val))
      PhysProofOS.PreemptStrict.CAUSE_MTI) = true := by decide +kernel

private theorem rrCheck_mti_switch_A : ∀ j : Fin 4,
    rrCheckRearmNoMb .B 26 (rrDispConc .A 0#64 (some 0#64) none none (DOMA_VA_CODE + BitVec.ofNat 64 (4 * j.val))
      PhysProofOS.PreemptStrict.CAUSE_MTI) = true := by decide +kernel

private theorem rrCheck_exit_switch_B :
    rrCheckRearmNoMb .A 37 (rrDispConc .B 0#64 (some 1#64) (some 0#64) (some SYS_EXIT)
      (DOMB_VA_CODE + 4#64) CAUSE_ECALL_U) = true := by decide +kernel

private theorem rrCheck_exit_halt_A :
    rrCheckHaltNoMb 33 (rrDispConc .A 1#64 none (some 0#64) (some SYS_EXIT)
      (DOMA_VA_CODE + 32#64) CAUSE_ECALL_U) = true := by decide +kernel

private theorem rrCheck_break_halt_A :
    rrCheckHaltNoMb 21 (rrDispConc .A 1#64 none none none
      (DOMA_VA_CODE + 36#64) CAUSE_BREAKPOINT) = true := by decide +kernel

private theorem legalEpc_domA_fin10 : ∀ j : Fin 10,
    legalEpc (DOMA_VA_CODE + BitVec.ofNat 64 (4 * j.val)) = DOMA_VA_CODE + BitVec.ofNat 64 (4 * j.val) := by
  decide +kernel

/-! #### Solo-A re-arm & countdown helpers for Leak 2 -/

private theorem rr_solo_A_rearm_step {mem : BitVec 64 → BitVec 8} {r0 : BitVec 5 → BitVec 64}
    {smps : Nat → Sample} {k : Nat} {jPc : Fin 10}
    (hU : RRUserState .A (afterClint k mem r0 smps))
    (hPcIdx : (afterClint k mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * jPc.val))
    (hExp : BitVec.ult (smps k).tick (afterClint k mem r0 smps).mtimecmp = false)
    (hExB : readU64 (afterClint k mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 1#64)
    (hMsg : readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64)
    (hTag : readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG) :
    ∃ k' arm', k < k' ∧ k' ≤ k + 133 ∧ arm' ≤ k' ∧ k' - arm' ≤ 39 ∧
      RRUserState .A (afterClint k' mem r0 smps) ∧
      (afterClint k' mem r0 smps).irq.base.pc = (afterClint k mem r0 smps).irq.base.pc ∧
      (∀ r, (afterClint k' mem r0 smps).irq.base.regs r = (afterClint k mem r0 smps).irq.base.regs r) ∧
      (afterClint k' mem r0 smps).irq.base.uartTx = (afterClint k mem r0 smps).irq.base.uartTx ∧
      (afterClint k' mem r0 smps).irq.base.mem 0x80003000#64 = (afterClint k mem r0 smps).irq.base.mem 0x80003000#64 ∧
      readU64 (afterClint k' mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 1#64 ∧
      (afterClint k' mem r0 smps).mtimecmp = (smps arm').tick + RR_QUANTUM ∧
      (∀ t, k ≤ t → t ≤ k' →
        readU64 (afterClint t mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
        readU64 (afterClint t mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG) := by
  have hNext : afterClint (k + 1) mem r0 smps = stepClint (smps k) (afterClint k mem r0 smps) := by
    rw [PhysProofOS.PreemptStrict.afterClint_add]; rfl
  obtain ⟨hTr, hCause, hMepc, hRegs1, hMem1⟩ := (rr_stepUser hU (smps k)).2.2.2.2 hExp
  obtain ⟨hMtval1, hMie1⟩ := u_step_mti_mtval_mie hU (smps k) hExp
  have hUart1 := (rr_stepUser hU (smps k)).2.2.1
  rw [← hNext] at hTr hCause hMepc hRegs1 hMem1 hUart1 hMtval1 hMie1
  obtain ⟨n, kind, ho, hPost, hMti, _⟩ := rr_trap_handles hTr (fun i => smps (k + 1 + i))
  have hExB1 : readU64 (afterClint (k + 1) mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 1#64 := by
    rw [hMem1]; exact hExB
  have hK := hMti hCause
  simp only [exitedAddr, Dom.other, hExB1, show (1#64 : BitVec 64) = 0#64 ↔ False by decide, ↓reduceIte] at hK
  subst hK
  have hExA1 : readU64 (afterClint (k + 1) mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 := hTr.exSelf
  have hMbAll := rr_trap_rearm_empty_mb (dst := .A) (nD := 12) (swOpt := none) (a0Opt := none) (a7Opt := none)
    hTr ho (fun _ h => by cases h)
    (by rw [hMem1]; exact hMsg) (by rw [hMem1]; exact hTag) hExA1 hExB1
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (hMepc.trans hPcIdx) hCause hMtval1 hMie1 (rrCheck_mti_stay_A jPc)
  rw [← PhysProofOS.PreemptStrict.afterClint_add] at hPost
  obtain ⟨_, _, _, _, hUartR, _, hCmpR, hRearm, _⟩ := ho.post
  rw [← PhysProofOS.PreemptStrict.afterClint_add] at hUartR hCmpR hRearm
  obtain ⟨hMemR, hPcR, hRegsR, _, _⟩ := hRearm rfl
  refine ⟨k + 1 + n, k + 1 + (n - 39), by omega, by have := ho.bound; omega, by omega, by omega,
    hPost, by rw [hPcR, hMepc, hPcIdx, legalEpc_domA_fin10 jPc], fun r => by rw [hRegsR r, hRegs1],
    by rw [hUartR, hUart1, List.append_nil],
    by rw [hMemR, writeCtx_outside _ .A _ _ (by decide), hMem1],
    by rw [hMemR, readU64_congr_u fun i hi => writeCtx_outside _ .A _ _
        (by rw [← Bool.not_eq_true, inCtx_iff]; unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]; exact hExB1,
    by rw [hCmpR]; simp [hTr.offset], fun t ht1 ht2 => ?_⟩
  rcases Nat.lt_or_eq_of_le ht1 with hlt | rfl
  · have h := hMbAll (t - (k + 1)) (by omega)
    rwa [← PhysProofOS.PreemptStrict.afterClint_add, show k + 1 + (t - (k + 1)) = t by omega] at h
  · exact ⟨hMsg, hTag⟩

private theorem rr_solo_A_wait_fresh {mem : BitVec 64 → BitVec 8} {r0 : BitVec 5 → BitVec 64}
    {smps : Nat → Sample} (hS : ValidSchedule smps) {k : Nat} {jPc : Fin 10}
    (hBound : 75 * (k + 133) + 8192 < 2 ^ 64)
    (hU : RRUserState .A (afterClint k mem r0 smps))
    (hPcIdx : (afterClint k mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * jPc.val))
    (hExB : readU64 (afterClint k mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 1#64)
    (hMsg : readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64)
    (hTag : readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG) :
    ∃ k', k ≤ k' ∧ k' ≤ k + 133 ∧
      RRUserState .A (afterClint k' mem r0 smps) ∧
      BitVec.ult (smps k').tick (afterClint k' mem r0 smps).mtimecmp = true ∧
      (afterClint k' mem r0 smps).irq.base.pc = (afterClint k mem r0 smps).irq.base.pc ∧
      (∀ r, (afterClint k' mem r0 smps).irq.base.regs r = (afterClint k mem r0 smps).irq.base.regs r) ∧
      (afterClint k' mem r0 smps).irq.base.uartTx = (afterClint k mem r0 smps).irq.base.uartTx ∧
      (afterClint k' mem r0 smps).irq.base.mem 0x80003000#64 = (afterClint k mem r0 smps).irq.base.mem 0x80003000#64 ∧
      readU64 (afterClint k' mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 1#64 ∧
      (∀ t, k ≤ t → t ≤ k' →
        readU64 (afterClint t mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
        readU64 (afterClint t mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG) := by
  cases hT : BitVec.ult (smps k).tick (afterClint k mem r0 smps).mtimecmp with
  | true =>
    exact ⟨k, Nat.le_refl _, by omega, hU, hT, rfl, fun _ => rfl, rfl, rfl, hExB,
      fun t ht1 ht2 => by rw [show t = k by omega]; exact ⟨hMsg, hTag⟩⟩
  | false =>
    obtain ⟨k', arm', hGt, hLe, hArmLe, hArmDiff, hU', hPc', hRegs', hUart', hByte', hExB', hCmp', hMbAll⟩ :=
      rr_solo_A_rearm_step hU hPcIdx hT hExB hMsg hTag
    have hFresh : BitVec.ult (smps k').tick (afterClint k' mem r0 smps).mtimecmp = true := by
      rw [hCmp']; exact rr_validSchedule_fresh hS hArmLe (by omega) (by omega)
    exact ⟨k', by omega, hLe, hU', hFresh, hPc', hRegs', hUart', hByte', hExB', hMbAll⟩

private theorem rr_loop_one_step {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (hWA2 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 2)) = encAddi 5#5 5#5 (-1#12))
    (hWA3 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 3)) = encBne 5#5 0#5 (-4#13))
    {r0 : BitVec 5 → BitVec 64} {smps : Nat → Sample} {k rem c : Nat}
    (hU : RRUserState .A (afterClint k mem r0 smps))
    (hFresh : BitVec.ult (smps k).tick (afterClint k mem r0 smps).mtimecmp = true)
    (hcBound : c ≤ 4100)
    (hState : ((afterClint k mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 2) ∧ 1 ≤ c ∧ rem = 2 * c) ∨
              ((afterClint k mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 3) ∧ rem = 2 * c + 1))
    (hT0 : (afterClint k mem r0 smps).irq.base.regs 5#5 = BitVec.ofNat 64 c) :
    RRUserState .A (afterClint (k + 1) mem r0 smps) ∧
    (afterClint (k + 1) mem r0 smps).irq.base.mem = (afterClint k mem r0 smps).irq.base.mem ∧
    (afterClint (k + 1) mem r0 smps).irq.base.uartTx = (afterClint k mem r0 smps).irq.base.uartTx ∧
    (afterClint (k + 1) mem r0 smps).mtimecmp = (afterClint k mem r0 smps).mtimecmp ∧
    (afterClint (k + 1) mem r0 smps).irq.base.regs 10#5 = (afterClint k mem r0 smps).irq.base.regs 10#5 ∧
    (rem = 1 → (afterClint (k + 1) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 4)) ∧
    (2 ≤ rem → ∃ c', c' ≤ 4100 ∧
      (((afterClint (k + 1) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 2) ∧ 1 ≤ c' ∧ rem - 1 = 2 * c') ∨
       ((afterClint (k + 1) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 3) ∧ rem - 1 = 2 * c' + 1)) ∧
      (afterClint (k + 1) mem r0 smps).irq.base.regs 5#5 = BitVec.ofNat 64 c') := by
  have hNext : afterClint (k + 1) mem r0 smps = stepClint (smps k) (afterClint k mem r0 smps) := by
    rw [PhysProofOS.PreemptStrict.afterClint_add]; rfl
  rcases hState with ⟨hPc, hc1, hRemEq⟩ | ⟨hPc, hRemEq⟩
  · have hS := u_step_addi hU (smps k) hFresh (idx := 2) (by decide) (by decide) (by decide)
      hPc ((u_dom_code_word hRom r0 smps k .A (by decide)).trans hWA2)
    rw [← hNext] at hS
    have hDec : (afterClint (k + 1) mem r0 smps).irq.base.regs 5#5 = BitVec.ofNat 64 (c - 1) := by
      rw [hS.2.2.1]; simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hT0]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show ((-1#12 : BitVec 12).signExtend 64).toNat = 2 ^ 64 - 1 by decide,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    refine ⟨hS.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2, hS.2.2.2.1 10#5 (by decide), fun h1 => by omega, fun _ => ?_⟩
    exact ⟨c - 1, by omega, .inr ⟨by rw [hS.2.1, hPc]; decide, by omega⟩, hDec⟩
  · have hS := u_step_bne_x0 hU (smps k) hFresh (idx := 3) (by decide) (by decide) (by decide)
      (by rw [hPc]; decide) hPc ((u_dom_code_word hRom r0 smps k .A (by decide)).trans hWA3)
    rw [← hNext] at hS
    refine ⟨hS.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2, by rw [hS.2.2.1], fun h1 => ?_, fun h2 => ?_⟩
    · have hc0 : c = 0 := by omega
      rw [hS.2.1, hT0, hc0, hPc]; decide
    · have hc1 : 1 ≤ c := by omega
      have hNe0 : (BitVec.ofNat 64 c != 0#64) = true := by
        rw [bne_iff_ne]; intro he
        have hN := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, BitVec.toNat_zero] at hN; omega
      refine ⟨c, hcBound, .inl ⟨?_, hc1, by omega⟩, by rw [hS.2.2.1]; exact hT0⟩
      rw [hS.2.1, hT0, hNe0]; simp only [↓reduceIte, hPc]; decide

private theorem rr_solo_A_fresh_chunk {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (hWA2 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 2)) = encAddi 5#5 5#5 (-1#12))
    (hWA3 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 3)) = encBne 5#5 0#5 (-4#13))
    {r0 : BitVec 5 → BitVec 64} {smps : Nat → Sample} (hS : ValidSchedule smps) :
    ∀ steps k arm rem c,
      steps ≤ rem → steps ≤ 67 → arm ≤ k → k - arm ≤ 39 → 75 * (k + steps) + 8192 < 2 ^ 64 →
      RRUserState .A (afterClint k mem r0 smps) →
      (afterClint k mem r0 smps).mtimecmp = (smps arm).tick + RR_QUANTUM →
      c ≤ 4100 →
      (((afterClint k mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 2) ∧ 1 ≤ c ∧ rem = 2 * c) ∨
       ((afterClint k mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 3) ∧ rem = 2 * c + 1)) →
      (afterClint k mem r0 smps).irq.base.regs 5#5 = BitVec.ofNat 64 c →
      RRUserState .A (afterClint (k + steps) mem r0 smps) ∧
      (∀ t, k ≤ t → t ≤ k + steps → (afterClint t mem r0 smps).irq.base.mem = (afterClint k mem r0 smps).irq.base.mem) ∧
      (afterClint (k + steps) mem r0 smps).irq.base.uartTx = (afterClint k mem r0 smps).irq.base.uartTx ∧
      (afterClint (k + steps) mem r0 smps).mtimecmp = (smps arm).tick + RR_QUANTUM ∧
      (afterClint (k + steps) mem r0 smps).irq.base.regs 10#5 = (afterClint k mem r0 smps).irq.base.regs 10#5 ∧
      (steps = rem → (afterClint (k + steps) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 4)) ∧
      (steps < rem → ∃ c', c' ≤ 4100 ∧
        (((afterClint (k + steps) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 2) ∧ 1 ≤ c' ∧ rem - steps = 2 * c') ∨
         ((afterClint (k + steps) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 3) ∧ rem - steps = 2 * c' + 1)) ∧
        (afterClint (k + steps) mem r0 smps).irq.base.regs 5#5 = BitVec.ofNat 64 c') := by
  intro steps; induction steps with
  | zero =>
    intro k arm rem c _ _ _ _ _ hU hCmp hcB hSt hT0
    rw [Nat.add_zero]
    refine ⟨hU, fun t h1 h2 => by rw [show t = k by omega], rfl, hCmp, rfl,
      fun h0 => by rcases hSt with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega,
      fun _ => ⟨c, hcB, by simpa using hSt, hT0⟩⟩
  | succ s ih =>
    intro k arm rem c hLeR hLe67 hArmLe hArmDiff hBnd hU hCmp hcB hSt hT0
    obtain ⟨hUs, hMems, hUarts, hCmps, hA0s, _, hNextSt⟩ :=
      ih k arm rem c (by omega) (by omega) hArmLe hArmDiff (by omega) hU hCmp hcB hSt hT0
    obtain ⟨c1, hc1B, hSt1, hT01⟩ := hNextSt (by omega)
    have hArmLe' : arm ≤ k + s := Nat.le_trans hArmLe (Nat.le_add_right k s)
    have hArmDiff' : 75 * (k + s - arm) < 8192 := by
      clear hU hUs hCmp hCmps hMems hUarts hA0s hNextSt ih hc1B hSt hSt1 hT0 hT01; omega
    have hBnd' : 75 * (k + s) + 8192 < 2 ^ 64 := by
      clear hU hUs hCmp hCmps hMems hUarts hA0s hNextSt ih hc1B hSt hSt1 hT0 hT01; omega
    have hFresh : BitVec.ult (smps (k + s)).tick (afterClint (k + s) mem r0 smps).mtimecmp = true := by
      rw [hCmps]; exact rr_validSchedule_fresh hS hArmLe' hArmDiff' hBnd'
    obtain ⟨hU1, hMem1, hUart1, hCmp1, hA01, hDone1, hCont1⟩ :=
      rr_loop_one_step hRom hWA2 hWA3 hUs hFresh hc1B hSt1 hT01
    rw [show k + (s + 1) = k + s + 1 by omega]
    refine ⟨hU1, fun t ht1 ht2 => ?_, hUart1.trans hUarts, hCmp1.trans hCmps, hA01.trans hA0s,
      fun hEq => hDone1 (by omega), fun hLt => ?_⟩
    · rcases Nat.lt_or_eq_of_le ht2 with hlt | rfl
      · exact hMems t ht1 (by omega)
      · exact hMem1.trans (hMems (k + s) (by omega) (Nat.le_refl _))
    · obtain ⟨c', hc'B, hSt', hT0'⟩ := hCont1 (by omega)
      exact ⟨c', hc'B, by simpa [show rem - s - 1 = rem - (s + 1) by omega] using hSt', hT0'⟩

private theorem rr_solo_A_until_expiry {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (hWA2 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 2)) = encAddi 5#5 5#5 (-1#12))
    (hWA3 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 3)) = encBne 5#5 0#5 (-4#13))
    {r0 : BitVec 5 → BitVec 64} {smps : Nat → Sample} :
    ∀ rem k c, 1 ≤ rem → c ≤ 4100 →
      RRUserState .A (afterClint k mem r0 smps) →
      (((afterClint k mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 2) ∧ 1 ≤ c ∧ rem = 2 * c) ∨
       ((afterClint k mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 3) ∧ rem = 2 * c + 1)) →
      (afterClint k mem r0 smps).irq.base.regs 5#5 = BitVec.ofNat 64 c →
      (∃ kEnd, k ≤ kEnd ∧ kEnd = k + rem ∧
        RRUserState .A (afterClint kEnd mem r0 smps) ∧
        (afterClint kEnd mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 4) ∧
        (∀ t, k ≤ t → t ≤ kEnd → (afterClint t mem r0 smps).irq.base.mem = (afterClint k mem r0 smps).irq.base.mem) ∧
        (afterClint kEnd mem r0 smps).irq.base.uartTx = (afterClint k mem r0 smps).irq.base.uartTx ∧
        (afterClint kEnd mem r0 smps).irq.base.regs 10#5 = (afterClint k mem r0 smps).irq.base.regs 10#5) ∨
      (∃ d rem' c', d < rem ∧ rem' = rem - d ∧ 1 ≤ rem' ∧ c' ≤ 4100 ∧
        RRUserState .A (afterClint (k + d) mem r0 smps) ∧
        BitVec.ult (smps (k + d)).tick (afterClint (k + d) mem r0 smps).mtimecmp = false ∧
        (((afterClint (k + d) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 2) ∧ 1 ≤ c' ∧ rem' = 2 * c') ∨
         ((afterClint (k + d) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 3) ∧ rem' = 2 * c' + 1)) ∧
        (afterClint (k + d) mem r0 smps).irq.base.regs 5#5 = BitVec.ofNat 64 c' ∧
        (∀ t, k ≤ t → t ≤ k + d → (afterClint t mem r0 smps).irq.base.mem = (afterClint k mem r0 smps).irq.base.mem) ∧
        (afterClint (k + d) mem r0 smps).irq.base.uartTx = (afterClint k mem r0 smps).irq.base.uartTx ∧
        (afterClint (k + d) mem r0 smps).irq.base.regs 10#5 = (afterClint k mem r0 smps).irq.base.regs 10#5) := by
  intro rem; induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro k c _ hcB hU hSt hT0
    cases hT : BitVec.ult (smps k).tick (afterClint k mem r0 smps).mtimecmp with
    | false =>
      exact .inr ⟨0, r + 1, c, by omega, by omega, by omega, hcB, by simpa using hU, by simpa using hT,
        by simpa using hSt, by simpa using hT0, fun t h1 h2 => by rw [show t = k by omega], by simp, by simp⟩
    | true =>
      obtain ⟨hU1, hMem1, hUart1, _, hA01, hDone1, hCont1⟩ :=
        rr_loop_one_step hRom hWA2 hWA3 hU hT hcB hSt hT0
      cases r with
      | zero =>
        refine .inl ⟨k + 1, by omega, rfl, hU1, hDone1 rfl, fun t ht1 ht2 => ?_, hUart1, hA01⟩
        rcases Nat.lt_or_eq_of_le ht2 with h | rfl
        · rw [show t = k by omega]
        · exact hMem1
      | succ r' =>
        obtain ⟨c1, hc1B, hSt1, hT01⟩ := hCont1 (by omega)
        rcases ih (k + 1) c1 (by omega) hc1B hU1 (by simpa using hSt1) hT01 with
          ⟨kEnd, _, hEqEnd, hUEnd, hPcEnd, hMemEnd, hUartEnd, hA0End⟩ |
          ⟨d, rem', c', hdLt, hRemEq, hRemPos, hc'B, hUd, hExpd, hStd, hT0d, hMemd, hUartd, hA0d⟩
        · refine .inl ⟨kEnd, by omega, by omega, hUEnd, hPcEnd, fun t ht1 ht2 => ?_, hUartEnd.trans hUart1, hA0End.trans hA01⟩
          rcases Nat.lt_or_eq_of_le ht1 with hlt | rfl
          · exact (hMemEnd t (by omega) ht2).trans hMem1
          · rfl
        · refine .inr ⟨d + 1, rem', c', by omega, by omega, hRemPos, hc'B,
            by rwa [show k + (d + 1) = k + 1 + d by omega],
            by rwa [show k + (d + 1) = k + 1 + d by omega],
            by rwa [show k + (d + 1) = k + 1 + d by omega],
            by rwa [show k + (d + 1) = k + 1 + d by omega],
            fun t ht1 ht2 => ?_,
            by rw [show k + (d + 1) = k + 1 + d by omega]; exact hUartd.trans hUart1,
            by rw [show k + (d + 1) = k + 1 + d by omega]; exact hA0d.trans hA01⟩
          rcases Nat.lt_or_eq_of_le ht1 with hlt | rfl
          · exact (hMemd t (by omega) (by omega)).trans hMem1
          · rfl

private theorem rr_solo_A_countdown {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    (hWA2 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 2)) = encAddi 5#5 5#5 (-1#12))
    (hWA3 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 3)) = encBne 5#5 0#5 (-4#13))
    {r0 : BitVec 5 → BitVec 64} {smps : Nat → Sample} (hS : ValidSchedule smps) :
    ∀ rem, ∀ k arm c, 1 ≤ rem → c ≤ 4100 → arm ≤ k → k - arm ≤ 39 →
      75 * (k + 3 * rem) + 8192 < 2 ^ 64 →
      RRUserState .A (afterClint k mem r0 smps) →
      (afterClint k mem r0 smps).mtimecmp = (smps arm).tick + RR_QUANTUM →
      (((afterClint k mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 2) ∧ 1 ≤ c ∧ rem = 2 * c) ∨
       ((afterClint k mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 3) ∧ rem = 2 * c + 1)) →
      (afterClint k mem r0 smps).irq.base.regs 5#5 = BitVec.ofNat 64 c →
      readU64 (afterClint k mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 1#64 →
      readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 →
      readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG →
      ∃ kEnd, k < kEnd ∧ kEnd ≤ k + 3 * rem ∧
        RRUserState .A (afterClint kEnd mem r0 smps) ∧
        (afterClint kEnd mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 4) ∧
        (afterClint kEnd mem r0 smps).irq.base.uartTx = (afterClint k mem r0 smps).irq.base.uartTx ∧
        (afterClint kEnd mem r0 smps).irq.base.regs 10#5 = (afterClint k mem r0 smps).irq.base.regs 10#5 ∧
        (afterClint kEnd mem r0 smps).irq.base.mem 0x80003000#64 = (afterClint k mem r0 smps).irq.base.mem 0x80003000#64 ∧
        readU64 (afterClint kEnd mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 1#64 ∧
        (∀ t, k ≤ t → t ≤ kEnd →
          readU64 (afterClint t mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
          readU64 (afterClint t mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | _ rem ih =>
    intro k arm c hRemPos hcB hArmLe hArmDiff hBnd hU hCmp hSt hT0 hExB hMsg hTag
    by_cases hSmall : rem ≤ 67
    · obtain ⟨hUEnd, hMems, hUartEnd, _, hA0End, hDone, _⟩ :=
        rr_solo_A_fresh_chunk hRom hWA2 hWA3 hS rem k arm rem c (Nat.le_refl _) hSmall hArmLe hArmDiff (by omega) hU hCmp hcB hSt hT0
      exact ⟨k + rem, by omega, by omega, hUEnd, hDone rfl, hUartEnd, hA0End,
        by rw [hMems (k + rem) (by omega) (Nat.le_refl _)],
        by rw [hMems (k + rem) (by omega) (Nat.le_refl _)]; exact hExB,
        fun t ht1 ht2 => by rw [hMems t ht1 ht2]; exact ⟨hMsg, hTag⟩⟩
    · obtain ⟨hU1, hMem1, hUart1, _, hA01, _, hCont1⟩ :=
        rr_solo_A_fresh_chunk hRom hWA2 hWA3 hS 67 k arm rem c (by omega) (Nat.le_refl _) hArmLe hArmDiff (by omega) hU hCmp hcB hSt hT0
      obtain ⟨c1, hc1B, hSt1, hT01⟩ := hCont1 (by omega)
      have hMem1Eq : (afterClint (k + 67) mem r0 smps).irq.base.mem = (afterClint k mem r0 smps).irq.base.mem :=
        hMem1 (k + 67) (by omega) (Nat.le_refl _)
      rcases rr_solo_A_until_expiry hRom hWA2 hWA3 (rem - 67) (k + 67) c1 (by omega) hc1B hU1 hSt1 hT01 with
        ⟨kEnd, _, hEqEnd, hUEnd, hPcEnd, hMem2, hUart2, hA02⟩ |
        ⟨d, rem', c', hdLt, hRemEq, hRemPos', hc'B, hUd, hExpd, hStd, hT0d, hMem2, hUart2, hA02⟩
      · refine ⟨kEnd, by omega, by omega, hUEnd, hPcEnd, hUart2.trans hUart1, hA02.trans hA01,
          by rw [hMem2 kEnd (by omega) (Nat.le_refl _), hMem1Eq],
          by rw [hMem2 kEnd (by omega) (Nat.le_refl _), hMem1Eq]; exact hExB,
          fun t ht1 ht2 => ?_⟩
        by_cases h1 : t ≤ k + 67
        · rw [hMem1 t ht1 h1]; exact ⟨hMsg, hTag⟩
        · rw [hMem2 t (by omega) ht2, hMem1Eq]; exact ⟨hMsg, hTag⟩
      · have hMem2Eq : (afterClint (k + 67 + d) mem r0 smps).irq.base.mem = (afterClint k mem r0 smps).irq.base.mem :=
          (hMem2 (k + 67 + d) (by omega) (Nat.le_refl _)).trans hMem1Eq
        have hIdxD : ∃ jPc : Fin 10, (afterClint (k + 67 + d) mem r0 smps).irq.base.pc =
            DOMA_VA_CODE + BitVec.ofNat 64 (4 * jPc.val) := by
          rcases hStd with ⟨hp, _⟩ | ⟨hp, _⟩
          · exact ⟨⟨2, by decide⟩, hp⟩
          · exact ⟨⟨3, by decide⟩, hp⟩
        obtain ⟨jPc, hjPc⟩ := hIdxD
        obtain ⟨k2, arm2, hk2Gt, hk2Le, hArm2Le, hArm2Diff, hU2, hPc2, hRegs2, hUartR, hByteR, hExBR, hCmp2, hMbR⟩ :=
          rr_solo_A_rearm_step hUd hjPc hExpd (by rw [hMem2Eq]; exact hExB) (by rw [hMem2Eq]; exact hMsg) (by rw [hMem2Eq]; exact hTag)
        have hSt2 : ((afterClint k2 mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 2) ∧ 1 ≤ c' ∧ rem' = 2 * c') ∨
                    ((afterClint k2 mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 3) ∧ rem' = 2 * c' + 1) := by
          rw [hPc2]; exact hStd
        obtain ⟨kEnd, hkEndGt, hkEndLe, hUEnd, hPcEnd, hUartEnd, hA0End, hByteEnd, hExBEnd, hMbEnd⟩ :=
          ih rem' (by omega) k2 arm2 c' hRemPos' hc'B hArm2Le hArm2Diff (by omega) hU2 hCmp2 hSt2
            (by rw [hRegs2 5#5]; exact hT0d) hExBR (hMbR k2 (by omega) (Nat.le_refl _)).1 (hMbR k2 (by omega) (Nat.le_refl _)).2
        refine ⟨kEnd, by omega, by omega, hUEnd, hPcEnd, hUartEnd.trans (hUartR.trans (hUart2.trans hUart1)),
          hA0End.trans ((hRegs2 10#5).trans (hA02.trans hA01)),
          hByteEnd.trans (hByteR.trans (by rw [hMem2Eq])), hExBEnd, fun t ht1 ht2 => ?_⟩
        by_cases h1 : t ≤ k + 67
        · rw [hMem1 t ht1 h1]; exact ⟨hMsg, hTag⟩
        · by_cases h2 : t ≤ k + 67 + d
          · rw [hMem2 t (by omega) h2, hMem1Eq]; exact ⟨hMsg, hTag⟩
          · by_cases h3 : t ≤ k2
            · exact hMbR t (by omega) h3
            · exact hMbEnd t (by omega) ht2

theorem rr_leakAtHalt_trace {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem) {aVal : BitVec 8}
    (ha : aVal = 0x00#8 ∨ aVal = 0x01#8)
    (hWA0 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 0)) = encLui 5#5 1#20)
    (hWA1 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 1)) = encAddi 5#5 5#5 4#12)
    (hWA2 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 2)) = encAddi 5#5 5#5 (-1#12))
    (hWA3 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 3)) = encBne 5#5 0#5 (-4#13))
    (hWA4 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 4)) = encLui 6#5 3#20)
    (hWA5 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 5)) = encLbu 7#5 6#5 0#12)
    (hWA6 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 6)) = encBne 7#5 0#5 12#13)
    (hWA7 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 7)) = encAddi 17#5 0#5 5#12)
    (hWA8 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 8)) = encEcall)
    (hWA9 : readU32 mem (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 9)) = encEbreak)
    (hWB0 : readU32 mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 0)) = encAddi 17#5 0#5 5#12)
    (hWB1 : readU32 mem (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 1)) = encEcall)
    (hMemAVal : mem 0x80003000#64 = aVal)
    (r0 : BitVec 5 → BitVec 64) {smps : Nat → Sample} (hS : ValidSchedule smps) :
    ∃ jB kH,
      RR_BOOT_STEPS < jB ∧ jB < kH ∧ kH ≤ 50000 ∧
      RRRunning .B (afterClint jB mem r0 smps) ∧
      (afterClint jB mem r0 smps).irq.base.uartTx = [] ∧
      (∀ k, RR_BOOT_STEPS ≤ k →
        readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
        readU64 (afterClint k mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG) ∧
      RRHalted (afterClint kH mem r0 smps) ∧
      (∀ k, kH ≤ k →
        (afterClint k mem r0 smps).irq.base.halted = true ∧
        (afterClint k mem r0 smps).irq.base.uartTx = (if aVal = 0x00#8 then textOk else [])) := by
  -- Step 0: Boot (RR_BOOT_STEPS = 9546) -> lui t0, 1 -> addi t0, t0, 4 -> RR_BOOT_STEPS + 2 = 9548
  have hb := rr_boot_userA mem hRom r0 smps
  have hV := rrBootInitMem_vault_sched_ctx mem
  have hExecA0 : Exec .A mem r0 smps RR_BOOT_STEPS := rr_exec_A_at_boot hRom r0 hS
  have hS0 := u_step_lui hb.1 (smps RR_BOOT_STEPS) hExecA0.2 (idx := 0) (by decide) (by decide) (by decide)
    (by rw [hb.2.1]; decide) ((u_dom_code_word hRom r0 smps RR_BOOT_STEPS .A (by decide)).trans hWA0)
  have hEq1 : afterClint (RR_BOOT_STEPS + 1) mem r0 smps = stepClint (smps RR_BOOT_STEPS) (afterClint RR_BOOT_STEPS mem r0 smps) := by
    rw [PhysProofOS.PreemptStrict.afterClint_add]; rfl
  rw [← hEq1] at hS0
  have hFresh1 : BitVec.ult (smps (RR_BOOT_STEPS + 1)).tick (afterClint (RR_BOOT_STEPS + 1) mem r0 smps).mtimecmp = true := by
    rw [hS0.2.2.2.2.2.2, hb.2.2.2.2.2.2.2.2.1]
    exact rr_validSchedule_fresh hS (by unfold RR_BOOT_STEPS RR_BOOT_ARM_STEP; omega)
      (by unfold RR_BOOT_STEPS RR_BOOT_ARM_STEP; omega) (by unfold RR_BOOT_STEPS; omega)
  have hS1 := u_step_addi hS0.1 (smps (RR_BOOT_STEPS + 1)) hFresh1 (idx := 1) (by decide) (by decide) (by decide)
    (by rw [hS0.2.1, hb.2.1]; decide) ((u_dom_code_word hRom r0 smps (RR_BOOT_STEPS + 1) .A (by decide)).trans hWA1)
  have hEq2 : afterClint (RR_BOOT_STEPS + 2) mem r0 smps = stepClint (smps (RR_BOOT_STEPS + 1)) (afterClint (RR_BOOT_STEPS + 1) mem r0 smps) := by
    rw [show RR_BOOT_STEPS + 2 = (RR_BOOT_STEPS + 1) + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]; rfl
  rw [← hEq2] at hS1
  have hMemStart : (afterClint (RR_BOOT_STEPS + 2) mem r0 smps).irq.base.mem = rrBootInitMem mem := by
    rw [hS1.2.2.2.2.1, hS0.2.2.2.2.1, hb.2.2.2.1]
  have hUartStart : (afterClint (RR_BOOT_STEPS + 2) mem r0 smps).irq.base.uartTx = [] := by
    rw [hS1.2.2.2.2.2.1, hS0.2.2.2.2.2.1, hb.2.2.2.2.1]
  have hCmpStart : (afterClint (RR_BOOT_STEPS + 2) mem r0 smps).mtimecmp = (smps RR_BOOT_ARM_STEP).tick + RR_QUANTUM := by
    rw [hS1.2.2.2.2.2.2, hS0.2.2.2.2.2.2, hb.2.2.2.2.2.2.2.2.1]
  have hPcStart : (afterClint (RR_BOOT_STEPS + 2) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 2) := by
    rw [hS1.2.1, hS0.2.1, hb.2.1]; decide
  have hT0Start : (afterClint (RR_BOOT_STEPS + 2) mem r0 smps).irq.base.regs 5#5 = BitVec.ofNat 64 4100 := by
    rw [hS1.2.2.1]; simp only [show (5#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hS0.2.2.1]; decide
  have hA0Start : (afterClint (RR_BOOT_STEPS + 2) mem r0 smps).irq.base.regs 10#5 = 0#64 := by
    rw [hS1.2.2.2.1 10#5 (by decide), hS0.2.2.2.1 10#5 (by decide), hb.2.2.1 10#5]
  have hMbBoot2 : ∀ t, RR_BOOT_STEPS ≤ t → t ≤ RR_BOOT_STEPS + 2 →
      readU64 (afterClint t mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
      readU64 (afterClint t mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
    intro t ht1 ht2
    have hM : (afterClint t mem r0 smps).irq.base.mem = rrBootInitMem mem := by
      by_cases h0 : t = RR_BOOT_STEPS
      · subst h0; exact hb.2.2.2.1
      · by_cases h1 : t = RR_BOOT_STEPS + 1
        · subst h1; rw [hS0.2.2.2.2.1, hb.2.2.2.1]
        · rw [show t = RR_BOOT_STEPS + 2 by omega]; exact hMemStart
    rw [hM]; exact ⟨hV.2.2.2.1, hV.2.2.2.2.1⟩
  -- Step 1: Run loop from RR_BOOT_STEPS + 2 (rem = 8200) until timer expiry at some d ≤ 8151 (≤ 17699)
  have hPreLoop : ∀ m, m ≤ 8151 →
      (∃ d rem1 c1, d ≤ m ∧ rem1 = 8200 - d ∧ 1 ≤ rem1 ∧ c1 ≤ 4100 ∧
        RRUserState .A (afterClint (RR_BOOT_STEPS + 2 + d) mem r0 smps) ∧
        BitVec.ult (smps (RR_BOOT_STEPS + 2 + d)).tick (afterClint (RR_BOOT_STEPS + 2 + d) mem r0 smps).mtimecmp = false ∧
        (((afterClint (RR_BOOT_STEPS + 2 + d) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 2) ∧ 1 ≤ c1 ∧ rem1 = 2 * c1) ∨
         ((afterClint (RR_BOOT_STEPS + 2 + d) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 3) ∧ rem1 = 2 * c1 + 1)) ∧
        (afterClint (RR_BOOT_STEPS + 2 + d) mem r0 smps).irq.base.regs 5#5 = BitVec.ofNat 64 c1 ∧
        (afterClint (RR_BOOT_STEPS + 2 + d) mem r0 smps).irq.base.regs 10#5 = 0#64 ∧
        (∀ t, RR_BOOT_STEPS + 2 ≤ t → t ≤ RR_BOOT_STEPS + 2 + d → (afterClint t mem r0 smps).irq.base.mem = rrBootInitMem mem) ∧
        (afterClint (RR_BOOT_STEPS + 2 + d) mem r0 smps).irq.base.uartTx = []) ∨
      (∃ c1, c1 ≤ 4100 ∧
        RRUserState .A (afterClint (RR_BOOT_STEPS + 2 + m) mem r0 smps) ∧
        (afterClint (RR_BOOT_STEPS + 2 + m) mem r0 smps).mtimecmp = (smps RR_BOOT_ARM_STEP).tick + RR_QUANTUM ∧
        (((afterClint (RR_BOOT_STEPS + 2 + m) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 2) ∧ 1 ≤ c1 ∧ 8200 - m = 2 * c1) ∨
         ((afterClint (RR_BOOT_STEPS + 2 + m) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 3) ∧ 8200 - m = 2 * c1 + 1)) ∧
        (afterClint (RR_BOOT_STEPS + 2 + m) mem r0 smps).irq.base.regs 5#5 = BitVec.ofNat 64 c1 ∧
        (afterClint (RR_BOOT_STEPS + 2 + m) mem r0 smps).irq.base.regs 10#5 = 0#64 ∧
        (∀ t, RR_BOOT_STEPS + 2 ≤ t → t ≤ RR_BOOT_STEPS + 2 + m → (afterClint t mem r0 smps).irq.base.mem = rrBootInitMem mem) ∧
        (afterClint (RR_BOOT_STEPS + 2 + m) mem r0 smps).irq.base.uartTx = []) := by
    intro m; induction m with
    | zero =>
      intro _; rw [Nat.add_zero]
      exact .inr ⟨4100, by decide, hS1.1, hCmpStart, .inl ⟨hPcStart, by decide, by decide⟩, hT0Start, hA0Start,
        fun t h1 h2 => by rw [show t = RR_BOOT_STEPS + 2 by omega]; exact hMemStart, hUartStart⟩
    | succ m ih =>
      intro hle
      rcases ih (by omega) with ⟨d, rem1, c1, hd, hRest⟩ | ⟨c1, hc1B, hUm, hCmpm, hStm, hT0m, hA0m, hMemm, hUartm⟩
      · exact .inl ⟨d, rem1, c1, by omega, hRest⟩
      · cases hT : BitVec.ult (smps (RR_BOOT_STEPS + 2 + m)).tick (afterClint (RR_BOOT_STEPS + 2 + m) mem r0 smps).mtimecmp with
        | false =>
          exact .inl ⟨m, 8200 - m, c1, by omega, rfl, by omega, hc1B, hUm, hT, hStm, hT0m, hA0m, hMemm, hUartm⟩
        | true =>
          obtain ⟨hU1, hMem1, hUart1, hCmp1, hA01, _, hCont1⟩ :=
            rr_loop_one_step hRom hWA2 hWA3 hUm hT hc1B hStm hT0m
          obtain ⟨c2, hc2B, hSt2, hT02⟩ := hCont1 (by omega)
          rw [show RR_BOOT_STEPS + 2 + (m + 1) = RR_BOOT_STEPS + 2 + m + 1 by omega]
          refine .inr ⟨c2, hc2B, hU1, hCmp1.trans hCmpm,
            by simpa [show 8200 - m - 1 = 8200 - (m + 1) by omega] using hSt2, hT02, hA01.trans hA0m, fun t ht1 ht2 => ?_, hUart1.trans hUartm⟩
          rcases Nat.lt_or_eq_of_le ht2 with hlt | rfl
          · exact hMemm t ht1 (by omega)
          · exact hMem1.trans (hMemm (RR_BOOT_STEPS + 2 + m) (by omega) (Nat.le_refl _))
  have hPreempt : ∃ d rem1 c1, d ≤ 8151 ∧ rem1 = 8200 - d ∧ 1 ≤ rem1 ∧ c1 ≤ 4100 ∧
      RRUserState .A (afterClint (RR_BOOT_STEPS + 2 + d) mem r0 smps) ∧
      BitVec.ult (smps (RR_BOOT_STEPS + 2 + d)).tick (afterClint (RR_BOOT_STEPS + 2 + d) mem r0 smps).mtimecmp = false ∧
      (((afterClint (RR_BOOT_STEPS + 2 + d) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 2) ∧ 1 ≤ c1 ∧ rem1 = 2 * c1) ∨
       ((afterClint (RR_BOOT_STEPS + 2 + d) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 3) ∧ rem1 = 2 * c1 + 1)) ∧
      (afterClint (RR_BOOT_STEPS + 2 + d) mem r0 smps).irq.base.regs 5#5 = BitVec.ofNat 64 c1 ∧
      (afterClint (RR_BOOT_STEPS + 2 + d) mem r0 smps).irq.base.regs 10#5 = 0#64 ∧
      (∀ t, RR_BOOT_STEPS + 2 ≤ t → t ≤ RR_BOOT_STEPS + 2 + d → (afterClint t mem r0 smps).irq.base.mem = rrBootInitMem mem) ∧
      (afterClint (RR_BOOT_STEPS + 2 + d) mem r0 smps).irq.base.uartTx = [] := by
    rcases hPreLoop 8151 (Nat.le_refl _) with hFound | ⟨c1, hc1B, hU, hCmp, hSt, hT0, hA0m, hMems, hUart⟩
    · exact hFound
    · have hExp : BitVec.ult (smps (RR_BOOT_STEPS + 2 + 8151)).tick (afterClint (RR_BOOT_STEPS + 2 + 8151) mem r0 smps).mtimecmp = false := by
        rw [hCmp]; exact rr_validSchedule_expired hS (by unfold RR_BOOT_STEPS RR_BOOT_ARM_STEP; omega)
          (by unfold RR_BOOT_STEPS; omega)
      exact ⟨8151, 8200 - 8151, c1, Nat.le_refl _, rfl, by decide, hc1B, hU, hExp, hSt, hT0, hA0m, hMems, hUart⟩
  obtain ⟨dPre, rem1, c1, hdPreLe, hRem1Eq, hRem1Pos, hc1B, hUPre, hExpPre, hStPre, hT0Pre, hA0Pre, hMemPreAll, hUartPre⟩ := hPreempt
  let jPre := RR_BOOT_STEPS + 2 + dPre
  have hjPreLe : jPre ≤ 17699 := by unfold jPre RR_BOOT_STEPS; omega
  have hMemPre : (afterClint jPre mem r0 smps).irq.base.mem = rrBootInitMem mem :=
    hMemPreAll jPre (by omega) (Nat.le_refl _)
  have hIdxPre : ∃ jPc : Fin 4, (afterClint jPre mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * jPc.val) := by
    rcases hStPre with ⟨hp, _⟩ | ⟨hp, _⟩
    · exact ⟨⟨2, by decide⟩, hp⟩
    · exact ⟨⟨3, by decide⟩, hp⟩
  obtain ⟨jPcPre, hjPcPre⟩ := hIdxPre
  have hLegalPre : legalEpc (afterClint jPre mem r0 smps).irq.base.pc = (afterClint jPre mem r0 smps).irq.base.pc := by
    rcases hStPre with ⟨hp, _⟩ | ⟨hp, _⟩ <;> (rw [hp]; decide)
  -- Step 1b: Timer preemption at jPre switches A -> B at fB1 ≤ 17832
  have hEqPre1 : afterClint (jPre + 1) mem r0 smps = stepClint (smps jPre) (afterClint jPre mem r0 smps) := by
    rw [PhysProofOS.PreemptStrict.afterClint_add]; rfl
  obtain ⟨hTr1, hCause1, hMepc1, hRegs1, hMem1⟩ := (rr_stepUser hUPre (smps jPre)).2.2.2.2 hExpPre
  obtain ⟨hMtval1, hMie1⟩ := u_step_mti_mtval_mie hUPre (smps jPre) hExpPre
  have hUart1 := (rr_stepUser hUPre (smps jPre)).2.2.1
  rw [← hEqPre1] at hTr1 hCause1 hMepc1 hRegs1 hMem1 hUart1 hMtval1 hMie1
  obtain ⟨n1, kind1, ho1, hPost1, hMti1, _⟩ := rr_trap_handles hTr1 (fun i => smps (jPre + 1 + i))
  have hExB1 : readU64 (afterClint (jPre + 1) mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 := by
    rw [hMem1, hMemPre]; exact hV.2.2.2.2.2.2.2.1
  have hK1 := hMti1 hCause1; simp only [exitedAddr, Dom.other, hExB1, ↓reduceIte] at hK1; subst hK1
  have hMbSw1 := rr_trap_rearm_empty_mb (dst := .B) (nD := 26) (swOpt := some 0#64) (a0Opt := none) (a7Opt := none)
    hTr1 ho1 (fun _ h => by cases h)
    (by rw [hMem1, hMemPre]; exact hV.2.2.2.1) (by rw [hMem1, hMemPre]; exact hV.2.2.2.2.1)
    (by rw [hMem1, hMemPre]; exact hV.2.2.2.2.2.2.1) hExB1
    (fun _ hv => by cases hv; rw [hMem1, hMemPre]; exact hV.2.2.2.2.2.2.2.2.1)
    (fun _ h => by cases h) (fun _ h => by cases h)
    (hMepc1.trans hjPcPre) hCause1 hMtval1 hMie1 (rrCheck_mti_switch_A jPcPre)
  let fB1 := jPre + 1 + n1
  have hfB1Le : fB1 ≤ 17832 := by have := ho1.bound; omega
  rw [← PhysProofOS.PreemptStrict.afterClint_add] at hPost1
  obtain ⟨hUFB1, hExAFB1, hCtxPcA1, hCtxRegA1, hSwCntFB1⟩ := hPost1
  obtain ⟨_, _, _, _, hMemFB1, hPcFB1, hRegsFB1, _, _, hUartFB1, _, hCmpFB1⟩ := ho1.post
  rw [← PhysProofOS.PreemptStrict.afterClint_add] at hMemFB1 hPcFB1 hRegsFB1 hUartFB1 hCmpFB1
  have hPcFB1' : (afterClint fB1 mem r0 smps).irq.base.pc = DOMB_VA_CODE + BitVec.ofNat 64 (4 * 0) := by
    rw [hPcFB1]; dsimp only [Dom.other]; rw [hMem1, hMemPre, hV.2.2.2.2.2.2.2.2.2.2.1]; decide
  have hA0FB1 : (afterClint fB1 mem r0 smps).irq.base.regs 10#5 = 0#64 := by
    rw [hRegsFB1 10#5]; dsimp only [Dom.other]; rw [hMem1, hMemPre]; exact hV.2.2.2.2.2.2.2.2.2.2.2 .B 10#5
  have hSwFB1 : readU64 (afterClint fB1 mem r0 smps).irq.base.mem RR_SWITCH_COUNT_ADDR = 1#64 := by
    rw [hSwCntFB1, hMem1, hMemPre, hV.2.2.2.2.2.2.2.2.1]; decide
  have hUartFB1' : (afterClint fB1 mem r0 smps).irq.base.uartTx = [] := hUartFB1.trans (hUart1.trans hUartPre)
  have hByteFB1 : (afterClint fB1 mem r0 smps).irq.base.mem 0x80003000#64 = aVal := by
    rw [hMemFB1,
        writeU64_disj_u (.inr (by decide)) (by decide),
        writeU64_disj_u (.inr (by decide)) (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [writeCtx_outside _ .A _ _ (by decide), hMem1, hMemPre,
        rrBootInitMem_outside mem (by decide), hMemAVal]
  have hExBFB1 : readU64 (afterClint fB1 mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 := by
    have hEqRd : readU64 (afterClint fB1 mem r0 smps).irq.base.mem RR_EXITED_B_ADDR =
        readU64 (afterClint (jPre + 1) mem r0 smps).irq.base.mem RR_EXITED_B_ADDR :=
      readU64_congr_u fun i hi => by
        rw [hMemFB1,
            writeU64_disj_u (.inl (by unfold RR_SWITCH_COUNT_ADDR RR_EXITED_B_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide),
            writeU64_disj_u (.inr (by unfold RR_CUR_DOM_ADDR RR_EXITED_B_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact writeCtx_outside _ .A _ _ (by rw [← Bool.not_eq_true, inCtx_iff]; unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    exact hEqRd.trans hExB1
  let armB1 := jPre + 1 + (n1 - 39)
  have hCmpFB1' : (afterClint fB1 mem r0 smps).mtimecmp = (smps armB1).tick + RR_QUANTUM := by
    rw [hCmpFB1, hTr1.offset, BitVec.add_zero]
  -- Step 2: Domain B executes `addi a7, x0, 5; ecall` -> SYS_EXIT switches B -> A with EXITED_B = 1 at fA2 ≤ 17966
  have hFreshB0 : BitVec.ult (smps fB1).tick (afterClint fB1 mem r0 smps).mtimecmp = true := by
    rw [hCmpFB1']; exact rr_validSchedule_fresh hS (by omega) (by omega) (by omega)
  have hSB0 := u_step_addi hUFB1 (smps fB1) hFreshB0 (idx := 0) (by decide) (by decide) (by decide)
    hPcFB1' ((u_dom_code_word hRom r0 smps fB1 .B (by decide)).trans hWB0)
  have hEqB1 : afterClint (fB1 + 1) mem r0 smps = stepClint (smps fB1) (afterClint fB1 mem r0 smps) := by
    rw [PhysProofOS.PreemptStrict.afterClint_add]; rfl
  rw [← hEqB1] at hSB0
  have hFreshB1 : BitVec.ult (smps (fB1 + 1)).tick (afterClint (fB1 + 1) mem r0 smps).mtimecmp = true := by
    rw [hSB0.2.2.2.2.2.2, hCmpFB1']; exact rr_validSchedule_fresh hS (by omega) (by omega) (by omega)
  have hSB1 := u_step_ecall hSB0.1 (smps (fB1 + 1)) hFreshB1 (idx := 1) (by decide)
    (by rw [hSB0.2.1, hPcFB1']; decide) ((u_dom_code_word hRom r0 smps (fB1 + 1) .B (by decide)).trans hWB1)
  obtain ⟨hMtvalB2, hMieB2⟩ := u_step_ecall_mtval_mie hSB0.1 (smps (fB1 + 1)) hFreshB1 (idx := 1) (by decide)
    (by rw [hSB0.2.1, hPcFB1']; decide) ((u_dom_code_word hRom r0 smps (fB1 + 1) .B (by decide)).trans hWB1)
  have hEqB2 : afterClint (fB1 + 2) mem r0 smps = stepClint (smps (fB1 + 1)) (afterClint (fB1 + 1) mem r0 smps) := by
    rw [show fB1 + 2 = (fB1 + 1) + 1 by omega, PhysProofOS.PreemptStrict.afterClint_add]; rfl
  rw [← hEqB2] at hSB1 hMtvalB2 hMieB2
  have hMemB2 : (afterClint (fB1 + 2) mem r0 smps).irq.base.mem = (afterClint fB1 mem r0 smps).irq.base.mem := by
    rw [hSB1.2.2.2.2.1, hSB0.2.2.2.2.1]
  have hA0_B2 : (afterClint (fB1 + 2) mem r0 smps).irq.base.regs 10#5 = 0#64 := by
    rw [hSB1.2.2.2.1, hSB0.2.2.2.1 10#5 (by decide), hA0FB1]
  have hA7_B2 : (afterClint (fB1 + 2) mem r0 smps).irq.base.regs 17#5 = SYS_EXIT := by
    rw [hSB1.2.2.2.1, hSB0.2.2.1]; simp only [beq_self_eq_true, ↓reduceIte]; decide
  have hUartB2 : (afterClint (fB1 + 2) mem r0 smps).irq.base.uartTx = [] := by
    rw [hSB1.2.2.2.2.2.1, hSB0.2.2.2.2.2.1, hUartFB1']
  have hMbFB1 := hMbSw1 n1 (Nat.le_refl _)
  rw [← PhysProofOS.PreemptStrict.afterClint_add] at hMbFB1
  obtain ⟨n2, kind2, ho2, hPost2, _, hExit2, _, _, _, _⟩ :=
    rr_trap_handles hSB1.1 (fun i => smps (fB1 + 2 + i))
  have hExA_B2 : readU64 (afterClint (fB1 + 2) mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 := by
    rw [hMemB2]; exact hExAFB1
  have hExB_B2 : readU64 (afterClint (fB1 + 2) mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 0#64 := by
    rw [hMemB2]; exact hExBFB1
  have hK2 := hExit2 hSB1.2.2.1
    (apply_eq_arg (f := (afterClint (fB1 + 2) mem r0 smps).irq.base.regs) rfl hA7_B2)
  simp only [exitedAddr, Dom.other, hExA_B2, ↓reduceIte] at hK2; subst hK2
  have hMbSw2 := rr_trap_rearm_empty_mb (dst := .A) (nD := 37) (swOpt := some 1#64) (a0Opt := some 0#64) (a7Opt := some SYS_EXIT)
    hSB1.1 ho2 (fun _ h => by cases h)
    (by rw [hMemB2]; exact hMbFB1.1) (by rw [hMemB2]; exact hMbFB1.2) hExA_B2 hExB_B2
    (fun _ hv => by cases hv; rw [hMemB2]; exact hSwFB1)
    (fun _ hv => by cases hv; exact hA0_B2) (fun _ hv => by cases hv; exact hA7_B2)
    (by rw [hSB1.2.1, hSB0.2.1, hPcFB1']; decide) hSB1.2.2.1 hMtvalB2 hMieB2 rrCheck_exit_switch_B
  let fA2 := fB1 + 2 + n2
  have hfA2Le : fA2 ≤ 17966 := by have := ho2.bound; omega
  rw [← PhysProofOS.PreemptStrict.afterClint_add] at hPost2
  obtain ⟨hUFA2, hExB_FA2, _, _, _⟩ := hPost2
  obtain ⟨_, _, _, _, hMemFA2, hPcFA2, hRegsFA2, _, _, hUartFA2, _, hCmpFA2⟩ := ho2.post
  rw [← PhysProofOS.PreemptStrict.afterClint_add] at hMemFA2 hPcFA2 hRegsFA2 hUartFA2 hCmpFA2
  have hPcFA2' : (afterClint fA2 mem r0 smps).irq.base.pc = (afterClint jPre mem r0 smps).irq.base.pc := by
    rw [hPcFA2]; dsimp only [Dom.other]; rw [hMemB2, hCtxPcA1, hMepc1, hLegalPre]
  have hT0FA2 : (afterClint fA2 mem r0 smps).irq.base.regs 5#5 = BitVec.ofNat 64 c1 := by
    rw [hRegsFA2 5#5]; dsimp only [Dom.other]; rw [hMemB2, hCtxRegA1 5#5, hRegs1, hT0Pre]
  have hA0FA2 : (afterClint fA2 mem r0 smps).irq.base.regs 10#5 = 0#64 := by
    rw [hRegsFA2 10#5]; dsimp only [Dom.other]; rw [hMemB2, hCtxRegA1 10#5, hRegs1, hA0Pre]
  have hUartFA2' : (afterClint fA2 mem r0 smps).irq.base.uartTx = [] := hUartFA2.trans hUartB2
  have hByteFA2 : (afterClint fA2 mem r0 smps).irq.base.mem 0x80003000#64 = aVal := by
    rw [hMemFA2,
        writeU64_disj_u (.inr (by decide)) (by decide),
        writeU64_disj_u (.inr (by decide)) (by decide)]
    dsimp only [Dom.other]
    simp only [↓reduceIte, show (Dom.B = Dom.A) ↔ False by decide]
    rw [writeU64_disj_u (.inr (by decide)) (by decide),
        writeCtx_outside _ .B _ _ (by decide), hMemB2, hByteFB1]
  let armA2 := fB1 + 2 + (n2 - 39)
  have hCmpFA2' : (afterClint fA2 mem r0 smps).mtimecmp = (smps armA2).tick + RR_QUANTUM := by
    rw [hCmpFA2, hSB1.1.offset, BitVec.add_zero]
  have hMbFA2 := hMbSw2 n2 (Nat.le_refl _)
  rw [← PhysProofOS.PreemptStrict.afterClint_add] at hMbFA2
  -- Step 3: Domain A finishes its remaining `rem1 ≤ 8200` loop steps, landing at `kLoop ≤ 42566` (`pc = +16`)
  have hStFA2 : ((afterClint fA2 mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 2) ∧ 1 ≤ c1 ∧ rem1 = 2 * c1) ∨
      ((afterClint fA2 mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 3) ∧ rem1 = 2 * c1 + 1) := by
    rw [hPcFA2']; exact hStPre
  obtain ⟨kLoop, hkLoopGt, hkLoopLe, hULoop, hPcLoop, hUartLoop, hA0Loop, hByteLoop, hExBLoop, hMbLoop⟩ :=
    rr_solo_A_countdown hRom hWA2 hWA3 hS rem1 fA2 armA2 c1 hRem1Pos hc1B (by omega) (by omega) (by omega)
      hUFA2 hCmpFA2' hStFA2 hT0FA2 hExB_FA2 hMbFA2.1 hMbFA2.2
  have hkLoopBnd : kLoop ≤ 42566 := by omega
  have hUartLoop' : (afterClint kLoop mem r0 smps).irq.base.uartTx = [] := hUartLoop.trans hUartFA2'
  have hA0Loop' : (afterClint kLoop mem r0 smps).irq.base.regs 10#5 = 0#64 := hA0Loop.trans hA0FA2
  have hByteLoop' : (afterClint kLoop mem r0 smps).irq.base.mem 0x80003000#64 = aVal := hByteLoop.trans hByteFA2
  -- Step 4: Tail instructions `+16` (`lui`), `+20` (`lbu`), `+24` (`bne`), then `+28, +32` (`0x00`) or `+36` (`0x01`)
  obtain ⟨k4, hk4Ge, hk4Le, hU4, hF4, hPc4, hRegs4, hUart4, hByte4, hExB4, hMb4⟩ :=
    rr_solo_A_wait_fresh (jPc := ⟨4, by decide⟩) hS (by omega) hULoop hPcLoop hExBLoop
      (hMbLoop kLoop (by omega) (Nat.le_refl _)).1 (hMbLoop kLoop (by omega) (Nat.le_refl _)).2
  have hS4 := u_step_lui hU4 (smps k4) hF4 (idx := 4) (by decide) (by decide) (by decide)
    (hPc4.trans hPcLoop) ((u_dom_code_word hRom r0 smps k4 .A (by decide)).trans hWA4)
  have hEq4 : afterClint (k4 + 1) mem r0 smps = stepClint (smps k4) (afterClint k4 mem r0 smps) := by
    rw [PhysProofOS.PreemptStrict.afterClint_add]; rfl
  rw [← hEq4] at hS4
  obtain ⟨k5, hk5Ge, hk5Le, hU5, hF5, hPc5, hRegs5, hUart5, hByte5, hExB5, hMb5⟩ :=
    rr_solo_A_wait_fresh (jPc := ⟨5, by decide⟩) hS (by omega) hS4.1 (by rw [hS4.2.1, hPc4, hPcLoop]; decide)
      (by rw [hS4.2.2.2.2.1]; exact hExB4)
      (by rw [hS4.2.2.2.2.1]; exact (hMb4 k4 hk4Ge (Nat.le_refl _)).1)
      (by rw [hS4.2.2.2.2.1]; exact (hMb4 k4 hk4Ge (Nat.le_refl _)).2)
  have hS5 := u_step_lbu_data hU5 (smps k5) hF5 (idx := 5) (by decide) (by decide) (by decide)
    (by rw [hRegs5 6#5, hS4.2.2.1]; decide) (by decide)
    (by rw [hPc5, hS4.2.1, hPc4, hPcLoop]; decide) ((u_dom_code_word hRom r0 smps k5 .A (by decide)).trans hWA5)
  have hEq5 : afterClint (k5 + 1) mem r0 smps = stepClint (smps k5) (afterClint k5 mem r0 smps) := by
    rw [PhysProofOS.PreemptStrict.afterClint_add]; rfl
  rw [← hEq5] at hS5
  obtain ⟨k6, hk6Ge, hk6Le, hU6, hF6, hPc6, hRegs6, hUart6, hByte6, hExB6, hMb6⟩ :=
    rr_solo_A_wait_fresh (jPc := ⟨6, by decide⟩) hS (by omega) hS5.1 (by rw [hS5.2.1, hPc5, hS4.2.1, hPc4, hPcLoop]; decide)
      (by rw [hS5.2.2.2.2.1]; exact hExB5)
      (by rw [hS5.2.2.2.2.1]; exact (hMb5 k5 hk5Ge (Nat.le_refl _)).1)
      (by rw [hS5.2.2.2.2.1]; exact (hMb5 k5 hk5Ge (Nat.le_refl _)).2)
  have hPc6Val : (afterClint k6 mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 6) := by
    rw [hPc6, hS5.2.1, hPc5, hS4.2.1, hPc4, hPcLoop]; decide
  have hT2Val : (afterClint k6 mem r0 smps).irq.base.regs 7#5 = aVal.zeroExtend 64 := by
    rw [hRegs6 7#5, hS5.2.2.1]; simp only [↓reduceIte, hByte5, hS4.2.2.2.2.1, hByte4, hByteLoop']
  have hS6 := u_step_bne_x0 hU6 (smps k6) hF6 (idx := 6) (by decide) (by decide) (by decide)
    (by rw [hPc6Val]; decide) hPc6Val ((u_dom_code_word hRom r0 smps k6 .A (by decide)).trans hWA6)
  have hEq6 : afterClint (k6 + 1) mem r0 smps = stepClint (smps k6) (afterClint k6 mem r0 smps) := by
    rw [PhysProofOS.PreemptStrict.afterClint_add]; rfl
  rw [← hEq6] at hS6
  have hUart6' : (afterClint (k6 + 1) mem r0 smps).irq.base.uartTx = [] := by
    rw [hS6.2.2.2.2.1, hUart6, hS5.2.2.2.2.2.1, hUart5, hS4.2.2.2.2.2.1, hUart4, hUartLoop']
  have hA0_6' : (afterClint (k6 + 1) mem r0 smps).irq.base.regs 10#5 = 0#64 := by
    rw [hS6.2.2.1, hRegs6 10#5, hS5.2.2.2.1 10#5 (by decide), hRegs5 10#5, hS4.2.2.2.1 10#5 (by decide), hRegs4 10#5, hA0Loop']
  have hExB6' : readU64 (afterClint (k6 + 1) mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 1#64 := by
    rw [hS6.2.2.2.1]; exact hExB6
  have hMb6End : readU64 (afterClint (k6 + 1) mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
      readU64 (afterClint (k6 + 1) mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
    rw [hS6.2.2.2.1]; exact hMb6 k6 hk6Ge (Nat.le_refl _)
  have hMbUpTo6 : ∀ t, RR_BOOT_STEPS ≤ t → t ≤ k6 + 1 →
      readU64 (afterClint t mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
      readU64 (afterClint t mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
    intro t ht1 ht2
    by_cases h1 : t ≤ RR_BOOT_STEPS + 2
    · exact hMbBoot2 t ht1 h1
    · by_cases h2 : t ≤ jPre
      · rw [hMemPreAll t (by omega) h2]; exact ⟨hV.2.2.2.1, hV.2.2.2.2.1⟩
      · by_cases h3 : t ≤ fB1
        · have h := hMbSw1 (t - (jPre + 1)) (by omega)
          rwa [← PhysProofOS.PreemptStrict.afterClint_add, show jPre + 1 + (t - (jPre + 1)) = t by omega] at h
        · by_cases h4 : t = fB1 + 1
          · subst h4; rw [hSB0.2.2.2.2.1]; exact hMbFB1
          · by_cases h5 : t ≤ fA2
            · have h := hMbSw2 (t - (fB1 + 2)) (by omega)
              rwa [← PhysProofOS.PreemptStrict.afterClint_add, show fB1 + 2 + (t - (fB1 + 2)) = t by omega] at h
            · by_cases h6 : t ≤ kLoop
              · exact hMbLoop t (by omega) h6
              · by_cases h7 : t ≤ k4
                · exact hMb4 t (by omega) h7
                · by_cases h8 : t ≤ k5
                  · exact hMb5 t (by omega) h8
                  · by_cases h9 : t ≤ k6
                    · exact hMb6 t (by omega) h9
                    · rw [show t = k6 + 1 by omega]; exact hMb6End
  -- Branch on `aVal = 0x00#8` (SYS_EXIT -> haltBoth true -> "OK\n") vs `aVal = 0x01#8` (ebreak -> haltBoth false -> [])
  have hReachHalt : ∃ kH, k6 + 1 < kH ∧ kH ≤ 50000 ∧
      RRHalted (afterClint kH mem r0 smps) ∧
      (afterClint kH mem r0 smps).irq.base.uartTx = (if aVal = 0x00#8 then textOk else []) ∧
      (∀ t, k6 + 1 ≤ t → t ≤ kH →
        readU64 (afterClint t mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
        readU64 (afterClint t mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG) := by
    rcases ha with rfl | rfl
    · -- Run 1: aVal = 0x00#8 -> bne not taken -> +28 (addi a7, 5) -> +32 (ecall) -> haltBoth true ("OK\n")
      have hPc7 : (afterClint (k6 + 1) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 7) := by
        rw [hS6.2.1, hT2Val, hPc6Val]; decide
      obtain ⟨k7, hk7Ge, hk7Le, hU7, hF7, hPc7', hRegs7, hUart7, _, hExB7, hMb7⟩ :=
        rr_solo_A_wait_fresh (jPc := ⟨7, by decide⟩) hS (by omega) hS6.1 hPc7 hExB6' hMb6End.1 hMb6End.2
      have hS7 := u_step_addi hU7 (smps k7) hF7 (idx := 7) (by decide) (by decide) (by decide)
        (hPc7'.trans hPc7) ((u_dom_code_word hRom r0 smps k7 .A (by decide)).trans hWA7)
      have hEq7 : afterClint (k7 + 1) mem r0 smps = stepClint (smps k7) (afterClint k7 mem r0 smps) := by
        rw [PhysProofOS.PreemptStrict.afterClint_add]; rfl
      rw [← hEq7] at hS7
      obtain ⟨k8, hk8Ge, hk8Le, hU8, hF8, hPc8, hRegs8, hUart8, _, hExB8, hMb8⟩ :=
        rr_solo_A_wait_fresh (jPc := ⟨8, by decide⟩) hS (by omega) hS7.1 (by rw [hS7.2.1, hPc7', hPc7]; decide)
          (by rw [hS7.2.2.2.2.1]; exact hExB7)
          (by rw [hS7.2.2.2.2.1]; exact (hMb7 k7 hk7Ge (Nat.le_refl _)).1)
          (by rw [hS7.2.2.2.2.1]; exact (hMb7 k7 hk7Ge (Nat.le_refl _)).2)
      have hS8 := u_step_ecall hU8 (smps k8) hF8 (idx := 8) (by decide)
        (by rw [hPc8, hS7.2.1, hPc7', hPc7]; decide) ((u_dom_code_word hRom r0 smps k8 .A (by decide)).trans hWA8)
      obtain ⟨hMtval8, hMie8⟩ := u_step_ecall_mtval_mie hU8 (smps k8) hF8 (idx := 8) (by decide)
        (by rw [hPc8, hS7.2.1, hPc7', hPc7]; decide) ((u_dom_code_word hRom r0 smps k8 .A (by decide)).trans hWA8)
      have hEq8 : afterClint (k8 + 1) mem r0 smps = stepClint (smps k8) (afterClint k8 mem r0 smps) := by
        rw [PhysProofOS.PreemptStrict.afterClint_add]; rfl
      rw [← hEq8] at hS8 hMtval8 hMie8
      have hA0_8 : (afterClint (k8 + 1) mem r0 smps).irq.base.regs 10#5 = 0#64 := by
        rw [hS8.2.2.2.1, hRegs8 10#5, hS7.2.2.2.1 10#5 (by decide), hRegs7 10#5, hA0_6']
      have hA7_8 : (afterClint (k8 + 1) mem r0 smps).irq.base.regs 17#5 = SYS_EXIT := by
        rw [hS8.2.2.2.1, hRegs8 17#5, hS7.2.2.1]; simp only [beq_self_eq_true, ↓reduceIte]; decide
      have hExB8' : readU64 (afterClint (k8 + 1) mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 1#64 := by
        rw [hS8.2.2.2.2.1]; exact hExB8
      have hMb8End : readU64 (afterClint (k8 + 1) mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
          readU64 (afterClint (k8 + 1) mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
        rw [hS8.2.2.2.2.1]; exact hMb8 k8 hk8Ge (Nat.le_refl _)
      obtain ⟨nH, kindH, hoH, hPostH, _, hExitH, _, _, _, _⟩ :=
        rr_trap_handles hS8.1 (fun i => smps (k8 + 1 + i))
      have hKH := hExitH hS8.2.2.1
        (apply_eq_arg (f := (afterClint (k8 + 1) mem r0 smps).irq.base.regs) rfl hA7_8)
      simp only [exitedAddr, Dom.other, hExB8', show (1#64 : BitVec 64) = 0#64 ↔ False by decide, ↓reduceIte] at hKH
      subst hKH
      have hExA8 : readU64 (afterClint (k8 + 1) mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 := hS8.1.exSelf
      have hMbH := rr_trap_halt_empty_mb (nD := 33) (swOpt := none) (a0Opt := some 0#64) (a7Opt := some SYS_EXIT)
        hS8.1 hoH hMb8End.1 hMb8End.2 hExA8 hExB8'
        (fun _ h => by cases h) (fun _ hv => by cases hv; exact hA0_8) (fun _ hv => by cases hv; exact hA7_8)
        (by rw [hS8.2.1, hPc8, hS7.2.1, hPc7', hPc7]; decide) hS8.2.2.1 hMtval8 hMie8 rrCheck_exit_halt_A
      rw [← PhysProofOS.PreemptStrict.afterClint_add] at hPostH
      obtain ⟨_, _, _, _, hUartH, _, _⟩ := hoH.post
      rw [← PhysProofOS.PreemptStrict.afterClint_add] at hUartH
      refine ⟨k8 + 1 + nH, by omega, by have := hoH.bound; omega, hPostH, ?_, fun t ht1 ht2 => ?_⟩
      · rw [hUartH, hS8.2.2.2.2.2.1, hUart8, hS7.2.2.2.2.2.1, hUart7, hUart6']; rfl
      · by_cases h1 : t ≤ k7
        · exact hMb7 t ht1 h1
        · by_cases h2 : t ≤ k8
          · exact hMb8 t (by omega) h2
          · have h := hMbH (t - (k8 + 1)) (by omega)
            rwa [← PhysProofOS.PreemptStrict.afterClint_add, show k8 + 1 + (t - (k8 + 1)) = t by omega] at h
    · -- Run 2: aVal = 0x01#8 -> bne taken -> +36 (ebreak) -> haltBoth false ([])
      have hPc9 : (afterClint (k6 + 1) mem r0 smps).irq.base.pc = DOMA_VA_CODE + BitVec.ofNat 64 (4 * 9) := by
        rw [hS6.2.1, hT2Val, hPc6Val]; decide
      obtain ⟨k7, hk7Ge, hk7Le, hU7, hF7, hPc7', _, hUart7, _, hExB7, hMb7⟩ :=
        rr_solo_A_wait_fresh (jPc := ⟨9, by decide⟩) hS (by omega) hS6.1 hPc9 hExB6' hMb6End.1 hMb6End.2
      have hS7 := u_step_ebreak hU7 (smps k7) hF7 (idx := 9) (by decide)
        (hPc7'.trans hPc9) ((u_dom_code_word hRom r0 smps k7 .A (by decide)).trans hWA9)
      obtain ⟨hMtval7, hMie7⟩ := u_step_ebreak_mtval_mie hU7 (smps k7) hF7 (idx := 9) (by decide)
        (hPc7'.trans hPc9) ((u_dom_code_word hRom r0 smps k7 .A (by decide)).trans hWA9)
      have hEq7 : afterClint (k7 + 1) mem r0 smps = stepClint (smps k7) (afterClint k7 mem r0 smps) := by
        rw [PhysProofOS.PreemptStrict.afterClint_add]; rfl
      rw [← hEq7] at hS7 hMtval7 hMie7
      have hExB7' : readU64 (afterClint (k7 + 1) mem r0 smps).irq.base.mem RR_EXITED_B_ADDR = 1#64 := by
        rw [hS7.2.2.2.2.1]; exact hExB7
      have hMb7End : readU64 (afterClint (k7 + 1) mem r0 smps).irq.base.mem STAGE3_IPC_MSG_ADDR = 0#64 ∧
          readU64 (afterClint (k7 + 1) mem r0 smps).irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG := by
        rw [hS7.2.2.2.2.1]; exact hMb7 k7 hk7Ge (Nat.le_refl _)
      obtain ⟨nH, kindH, hoH, hPostH, _, _, hFaultH, _, _, _⟩ :=
        rr_trap_handles hS7.1 (fun i => smps (k7 + 1 + i))
      have hKH := hFaultH (by rw [hS7.2.2.1]; decide) (by rw [hS7.2.2.1]; decide)
      simp only [exitedAddr, Dom.other, hExB7', show (1#64 : BitVec 64) = 0#64 ↔ False by decide, ↓reduceIte] at hKH
      subst hKH
      have hExA7 : readU64 (afterClint (k7 + 1) mem r0 smps).irq.base.mem RR_EXITED_A_ADDR = 0#64 := hS7.1.exSelf
      have hMbH := rr_trap_halt_empty_mb (nD := 21) (swOpt := none) (a0Opt := none) (a7Opt := none)
        hS7.1 hoH hMb7End.1 hMb7End.2 hExA7 hExB7'
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
        (by rw [hS7.2.1, hPc7', hPc9]) hS7.2.2.1 hMtval7 hMie7 rrCheck_break_halt_A
      rw [← PhysProofOS.PreemptStrict.afterClint_add] at hPostH
      obtain ⟨_, _, _, _, hUartH, _, _⟩ := hoH.post
      rw [← PhysProofOS.PreemptStrict.afterClint_add] at hUartH
      refine ⟨k7 + 1 + nH, by omega, by have := hoH.bound; omega, hPostH, ?_, fun t ht1 ht2 => ?_⟩
      · rw [hUartH, hS7.2.2.2.2.2.1, hUart7, hUart6']; decide
      · by_cases h1 : t ≤ k7
        · exact hMb7 t ht1 h1
        · have h := hMbH (t - (k7 + 1)) (by omega)
          rwa [← PhysProofOS.PreemptStrict.afterClint_add, show k7 + 1 + (t - (k7 + 1)) = t by omega] at h
  obtain ⟨kH, hkHGt, hkHLe, hHalt, hUartH, hMbTail⟩ := hReachHalt
  have hStay : ∀ k, kH ≤ k → afterClint k mem r0 smps = afterClint kH mem r0 smps := fun k hk => by
    rw [show k = kH + (k - kH) by omega, PhysProofOS.PreemptStrict.afterClint_add]
    exact PhysProofOS.PreemptStrict.halted_mie0_stays hHalt.halted hHalt.mie _ _
  refine ⟨fB1, kH, by unfold fB1 jPre; omega, by omega, hkHLe, ⟨hUFB1.priv, hUFB1.satp⟩, hUartFB1', ?_, hHalt, ?_⟩
  · intro k hk
    by_cases h1 : k ≤ k6 + 1
    · exact hMbUpTo6 k hk h1
    · by_cases h2 : k ≤ kH
      · exact hMbTail k (by omega) h2
      · rw [hStay k (by omega)]; exact hMbTail kH (by omega) (Nat.le_refl _)
  · intro k hk; rw [hStay k hk]; exact ⟨hHalt.halted, hUartH⟩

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
  let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x00#8 else 0#8
  let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x01#8 else 0#8
  let mem1 := rrOverlayPrograms rrLeakAtHaltDomA rrExitDomB bg1
  let mem2 := rrOverlayPrograms rrLeakAtHaltDomA rrExitDomB bg2
  have hR1 : RRRomLoaded mem1 := rrOverlayPrograms_romLoaded rrLeakAtHaltDomA rrExitDomB bg1
  have hR2 : RRRomLoaded mem2 := rrOverlayPrograms_romLoaded rrLeakAtHaltDomA rrExitDomB bg2
  have hAgreeOut : ∀ a, a ≠ 0x80003000#64 → mem1 a = mem2 a := fun a hne =>
    ov_eq_of_bg_eq _ _ (by simp [bg1, bg2, hne])
  have hA1 : mem1 0x80003000#64 = 0x00#8 := by
    dsimp only [mem1]; rw [ov_keep_data _ _ (by decide) (by decide) bg1 (.inl rfl)]; decide
  have hA2 : mem2 0x80003000#64 = 0x01#8 := by
    dsimp only [mem2]; rw [ov_keep_data _ _ (by decide) (by decide) bg2 (.inl rfl)]; decide
  have hL1 := rr_leakAtHalt_trace hR1 (.inl rfl)
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg1) (i := 0) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg1) (i := 1) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg1) (i := 2) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg1) (i := 3) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg1) (i := 4) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg1) (i := 5) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg1) (i := 6) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg1) (i := 7) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg1) (i := 8) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg1) (i := 9) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg1) (i := 0) (by decide) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg1) (i := 1) (by decide) (by decide) (by decide))
    hA1 r0 hS1
  have hL2 := rr_leakAtHalt_trace hR2 (.inr rfl)
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg2) (i := 0) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg2) (i := 1) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg2) (i := 2) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg2) (i := 3) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg2) (i := 4) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg2) (i := 5) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg2) (i := 6) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg2) (i := 7) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg2) (i := 8) (by decide) (by decide))
    (rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg2) (i := 9) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg2) (i := 0) (by decide) (by decide) (by decide))
    (rrOverlayPrograms_domB_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg2) (i := 1) (by decide) (by decide) (by decide))
    hA2 r0' hS2
  obtain ⟨jB1, kH1, h1a, h1b, h1c, hRunB1, hUB1, hMb1, hHalt1, hPost1⟩ := hL1
  obtain ⟨jB2, kH2, h2a, h2b, h2c, hRunB2, hUB2, hMb2, hHalt2, hPost2⟩ := hL2
  have hU1 : (afterClint kH1 mem1 r0 smps1).irq.base.uartTx = textOk := by
    simpa using (hPost1 kH1 (Nat.le_refl _)).2
  have hU2 : (afterClint kH2 mem2 r0' smps2).irq.base.uartTx = [] := by
    simpa [show (0x01#8 : BitVec 8) = 0x00#8 ↔ False by decide] using (hPost2 kH2 (Nat.le_refl _)).2
  exact ⟨mem1, mem2, jB1, jB2, kH1, kH2, hR1, hR2, hAgreeOut, hA1, hA2,
    h1a, h1b, h1c, h2a, h2b, h2c, hRunB1, hRunB2, hUB1, hUB2,
    fun k hk => ⟨(hMb1 k hk).1, (hMb1 k hk).2, (hMb2 k hk).1, (hMb2 k hk).2⟩,
    hHalt1, hHalt2,
    fun k hk => by simpa using hPost1 k hk,
    fun k hk => by simpa [show (0x01#8 : BitVec 8) = 0x00#8 ↔ False by decide] using hPost2 k hk,
    by rw [hU1, hU2]; decide⟩

end PhysProofOS.RoundRobinUart
