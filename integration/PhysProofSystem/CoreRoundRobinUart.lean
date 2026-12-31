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
open PhysProofSystem.CorePreemptIsolation (initMem initRegs ClintSchedule schedSamples clint_halted_stays CoreClintRunning)
open PhysProofSystem.CoreRoundRobinIsolation (RRResetCleanCore CoreRRDomViewEq rrResetCleanCore_exists
  rrClintSchedule_exists coreClintRunning_rr_iff)
open PhysProofSystem.CoreRoundRobinNoTimer

private theorem dram_of_bounds_u {a : BitVec 64} (h1 : 0x80000000 ≤ a.toNat) (h2 : a.toNat < 0x80010000) :
    inDram a = true := by
  rw [show inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) from rfl]
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
  omega

private theorem dram_of_domOwn_u {d : Dom} {a : BitVec 64} (h : d.own a = true) : inDram a = true := by
  unfold Dom.own at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · cases d
    · simp only [Dom.code, inDomACode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds_u (by omega) (by omega)
    · simp only [Dom.code, inDomBCode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds_u (by omega) (by omega)
  · cases d
    · simp only [Dom.data, inDomAData, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds_u (by omega) (by omega)
    · simp only [Dom.data, inDomBData, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
      exact dram_of_bounds_u (by omega) (by omega)

private theorem dram_of_mb_u {a : BitVec 64} (h : inMailbox a = true) : inDram a = true := by
  unfold inMailbox at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
  exact dram_of_bounds_u (by omega) (by omega)

private theorem readU32_ram_congr_u {m1 m2 : BitVec 64 → BitVec 8} {a : BitVec 64}
    (h : ∀ j, j < 4 → m1 (a + BitVec.ofNat 64 j) = m2 (a + BitVec.ofNat 64 j)) :
    readU32 m1 a = readU32 m2 a := by
  have h0 := h 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU32; rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem readU64_ram_eq_u {s : State RC M} {m : ClintState} (h : SyncClint s m) {a : BitVec 64}
    (h1 : 0x80000000 ≤ a.toNat) (h2 : a.toNat + 8 ≤ 0x80010000) :
    readU64 (ramByte (base s)) a = readU64 m.irq.base.mem a := by
  have hb : ∀ j, j < 8 → inDram (a + BitVec.ofNat 64 j) = true := fun j hj =>
    dram_of_bounds_u (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
                     (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have h0 := h.irq.core.rel.ram a (by have := hb 0 (by decide); rwa [BitVec.add_zero] at this)
  unfold readU64
  rw [h0, h.irq.core.rel.ram _ (hb 1 (by decide)), h.irq.core.rel.ram _ (hb 2 (by decide)),
      h.irq.core.rel.ram _ (hb 3 (by decide)), h.irq.core.rel.ram _ (hb 4 (by decide)),
      h.irq.core.rel.ram _ (hb 5 (by decide)), h.irq.core.rel.ram _ (hb 6 (by decide)),
      h.irq.core.rel.ram _ (hb 7 (by decide))]

private theorem coreRRDomViewEq_of_u {d : Dom} {s1 s2 : State RC M} {m1 m2 : ClintState}
    (h1 : SyncClint s1 m1) (h2 : SyncClint s2 m2) (e : RRDomViewEq d m1 m2) :
    CoreRRDomViewEq d s1 s2 where
  run1 := (coreClintRunning_rr_iff h1 d).mpr ⟨e.user1.priv, e.user1.satp⟩
  run2 := (coreClintRunning_rr_iff h2 d).mpr ⟨e.user2.priv, e.user2.satp⟩
  pc := by rw [h1.irq.core.rel.pc, h2.irq.core.rel.pc]; exact e.pc
  regs r hr := by rw [h1.irq.core.rel.regs r hr, h2.irq.core.rel.regs r hr, e.regs]
  mscratch := by
    rw [h1.irq.core.rel.csr .mscratch, h2.irq.core.rel.csr .mscratch]
    exact e.user1.mscratch.trans e.user2.mscratch.symm
  own a ha := by
    rw [h1.irq.core.rel.ram a (dram_of_domOwn_u ha), h2.irq.core.rel.ram a (dram_of_domOwn_u ha)]
    exact e.own a ha
  mb a ha := by
    rw [h1.irq.core.rel.ram a (dram_of_mb_u ha), h2.irq.core.rel.ram a (dram_of_mb_u ha)]
    exact e.mb a ha

private theorem ov_eq_of_bg_eq_c (a b : List (BitVec 32)) {bg1 bg2 : BitVec 64 → BitVec 8} {x : BitVec 64}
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

private theorem ov_keep_data_c (a b : List (BitVec 32)) (hLenA : a.length ≤ 1024) (hLenB : b.length ≤ 1024)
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

private theorem byte_of_readU64_eq_u {m1 m2 : BitVec 64 → BitVec 8} {x : BitVec 64}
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

private theorem coreDomBNoVerifyBefore_iff {c : State RC M} {ext : Nat → BitVec 1} {t : Nat → Nat}
    (S : ClintSchedule c ext t) (bound : Nat) :
    CoreDomBNoVerifyBefore c ext t bound ↔
    DomBNoVerifyBefore (initMem c) (initRegs c) (schedSamples ext t) bound := by
  unfold CoreDomBNoVerifyBefore DomBNoVerifyBefore
  constructor
  · intro h k hk hB hM hEc
    have hSync1 := S.sync (k + 1)
    rw [← hSync1.irq.core.rel.regs 17#5 (by decide)]
    exact h k hk ((coreClintRunning_rr_iff (S.sync k) .B).mpr hB)
      (hSync1.irq.core.rel.priv.trans hM)
      ((hSync1.irq.core.rel.csr .mcause).trans hEc)
  · intro h k hk hB hM hEc
    have hSync1 := S.sync (k + 1)
    rw [hSync1.irq.core.rel.regs 17#5 (by decide)]
    exact h k hk ((coreClintRunning_rr_iff (S.sync k) .B).mp hB)
      (hSync1.irq.core.rel.priv.symm.trans hM)
      ((hSync1.irq.core.rel.csr .mcause).symm.trans hEc)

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
  obtain ⟨rs, hEnc, hIpc, hQuiet⟩ := roundRobin_uart_records_at_user h.rom (initRegs c) (schedSamples ext t)
    k d ((coreClintRunning_rr_iff (S.sync k) d).mp hRun)
  exact ⟨rs, (S.sent k).symm.trans hEnc,
    by rw [readU64_ram_eq_u (S.sync k) (by decide) (by decide)]; exact hIpc,
    fun hQ => hQuiet ((coreDomBNoVerifyBefore_iff S k).mp hQ)⟩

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
  obtain ⟨e, rs1, rs2, hE1, hE2, hF⟩ :=
    A_learns_nothing_uart_records_no_timer h1.rom h2.rom hA (initRegs c1) (initRegs c2)
      (schedSamples ext1 t1) (schedSamples ext2 t2) s1 s2 N
      ((coreInstructions_iff S1).mp hSeq1) ((coreInstructions_iff S2).mp hSeq2)
  exact ⟨coreRRDomViewEq_of_u (S1.sync _) (S2.sync _) e,
    rs1, rs2, (S1.sent _).symm.trans hE1, (S2.sent _).symm.trans hE2, hF⟩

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
  obtain ⟨e, hU⟩ :=
    A_learns_nothing_uart_if_B_no_verify_no_timer h1.rom h2.rom hA (initRegs c1) (initRegs c2)
      (schedSamples ext1 t1) (schedSamples ext2 t2) s1 s2 N
      ((coreInstructions_iff S1).mp hSeq1) ((coreInstructions_iff S2).mp hSeq2)
      ((coreDomBNoVerifyBefore_iff S1 _).mp hQ1) ((coreDomBNoVerifyBefore_iff S2 _).mp hQ2)
  exact ⟨coreRRDomViewEq_of_u (S1.sync _) (S2.sync _) e,
    (S1.sent _).symm.trans (hU.trans (S2.sent _))⟩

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
  have hMbIsa : ∀ i, i ≤ N → ∀ a, inMailbox a = true →
      (PhysProofOS.PreemptStrict.afterClint (s1 i) (initMem c1) (initRegs c1) (schedSamples ext1 t1)).irq.base.mem a =
      (PhysProofOS.PreemptStrict.afterClint (s2 i) (initMem c2) (initRegs c2) (schedSamples ext2 t2)).irq.base.mem a := by
    intro i hi a ha
    have hd := dram_of_mb_u ha
    rw [← (S1.sync (s1 i)).irq.core.rel.ram a hd, ← (S2.sync (s2 i)).irq.core.rel.ram a hd]
    exact hMb i hi a ha
  obtain ⟨e, hU⟩ :=
    B_learns_only_the_mailbox_and_uart_no_timer h1.rom h2.rom hB (initRegs c1) (initRegs c2)
      (schedSamples ext1 t1) (schedSamples ext2 t2) s1 s2 N
      ((coreInstructions_iff S1).mp hSeq1) ((coreInstructions_iff S2).mp hSeq2) hMbIsa
  exact ⟨coreRRDomViewEq_of_u (S1.sync _) (S2.sync _) e,
    (S1.sent _).symm.trans (hU.trans (S2.sent _))⟩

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
  obtain ⟨s2, hSeq2, hLe⟩ :=
    core_roundRobin_B_gets_equally_far h1 h2 hB S1 S2 s1 N hSeq1 hBound
      (fun i s2' hi => hMb i s2' (Nat.le_of_lt hi))
  obtain ⟨hView, hSent⟩ :=
    core_roundRobin_B_learns_only_the_mailbox_and_uart_no_timer h1 h2 hB S1 S2 s1 s2 N hSeq1 hSeq2
      (fun i hi => hMb i s2 hi (hSeq2.take hi))
  exact ⟨s2, hSeq2, hLe, hView, hSent⟩

private theorem core_msgA_jalB_single (bg : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) (ext : Nat → BitVec 1) :
    ∃ (c : State RC M) (t : Nat → Nat) (NA : Nat) (sA : Nat → Nat) (jB1 : Nat),
      RRResetCleanCore c ∧ ClintSchedule c ext t ∧
      (∀ r, (base c).mem .regs r = r0 r) ∧
      (∀ a, inDram a = true → ramByte (base c) a = rrOverlayPrograms rrMsgDomA [RR_JAL0_WORD] bg a) ∧
      1 ≤ NA ∧ CoreInstructions .A c ext t sA NA ∧
      sA 0 = RR_BOOT_STEPS ∧ sA 0 < jB1 ∧ jB1 < sA NA ∧ sA NA ≤ 27000 ∧
      CoreClintRunning .B (run (t jB1) ext c) ∧
      (∀ bound, CoreDomBNoVerifyBefore c ext t bound) ∧
      (∀ k d, sA NA ≤ k → CoreClintRunning d (run (t k) ext c) → sent (t k) ext c = textIpc) := by
  let mem := rrOverlayPrograms rrMsgDomA [RR_JAL0_WORD] bg
  have hRom : RRRomLoaded mem := rrOverlayPrograms_romLoaded rrMsgDomA [RR_JAL0_WORD] bg
  obtain ⟨c, hClean, hRam, hRegs⟩ := rrResetCleanCore_exists mem hRom r0
  obtain ⟨t, S⟩ := rrClintSchedule_exists hClean ext
  have hRdA : ∀ i (hi : i < 4), readU32 (initMem c) (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrMsgDomA[i] := by
    intro i hi
    have h1 := rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := [RR_JAL0_WORD]) (bg := bg) (i := i)
      hi (by decide)
    refine (readU32_ram_congr_u fun j hj => hRam _ (dram_of_bounds_u
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans h1
  have hRdB0 : readU32 (initMem c) (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * 0)) = RR_JAL0_WORD := by
    have h1 := rrOverlayPrograms_domB_word (a := rrMsgDomA) (b := [RR_JAL0_WORD]) (bg := bg) (i := 0)
      (by decide) (by decide) (by decide)
    refine (readU32_ram_congr_u fun j hj => hRam _ (dram_of_bounds_u
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans h1
  obtain ⟨NA, sA, jB1, hNA, hIA, hsA0, hLt1, hLt2, hLe, hRunB1, hQAll, hPost⟩ :=
    rr_msgA_jalB_trace hClean.rom
      (hRdA 0 (by decide)) (hRdA 1 (by decide)) (hRdA 2 (by decide)) (hRdA 3 (by decide))
      hRdB0 (initRegs c) S.valid
  exact ⟨c, t, NA, sA, jB1, hClean, S, hRegs, hRam, hNA, (coreInstructions_iff S).mpr hIA,
    hsA0, hLt1, hLt2, hLe, (coreClintRunning_rr_iff (S.sync jB1) .B).mpr hRunB1,
    fun b => (coreDomBNoVerifyBefore_iff S b).mpr (hQAll b),
    fun k d hk hR => (S.sent k).symm.trans (hPost k d hk ((coreClintRunning_rr_iff (S.sync k) d).mp hR))⟩

private theorem core_ipc_single_u (bg : BitVec 64 → BitVec 8)
    (r0 : BitVec 5 → BitVec 64) (ext : Nat → BitVec 1) :
    ∃ (c : State RC M) (t : Nat → Nat) (NA : Nat) (sA : Nat → Nat)
      (NB : Nat) (sB : Nat → Nat) (jB1 jA2 : Nat),
      RRResetCleanCore c ∧ ClintSchedule c ext t ∧
      (∀ r, (base c).mem .regs r = r0 r) ∧
      (∀ a, inDram a = true → ramByte (base c) a = rrOverlayPrograms rrMsgDomA rrMsgDomB bg a) ∧
      1 ≤ NA ∧ CoreInstructions .A c ext t sA NA ∧ sA NA = jA2 ∧
      1 ≤ NB ∧ CoreInstructions .B c ext t sB NB ∧
      sB 0 ≤ jB1 ∧ jB1 < jA2 ∧ jA2 < sB NB ∧ sB NB ≤ 36000 ∧
      CoreClintRunning .A (run (t jA2) ext c) ∧
      (∀ k d, sA NA ≤ k → CoreClintRunning d (run (t k) ext c) →
        sent (t k) ext c = textIpc ++ textMac) ∧
      (∀ k, RR_BOOT_STEPS ≤ k → CoreClintRunning .B (run (t k) ext c) →
        readU64 (ramByte (base (run (t k) ext c))) STAGE3_IPC_MSG_ADDR = 42#64 ∧
        readU64 (ramByte (base (run (t k) ext c))) STAGE3_IPC_TAG_ADDR = tagOf 42#64) := by
  let mem := rrOverlayPrograms rrMsgDomA rrMsgDomB bg
  have hRom : RRRomLoaded mem := rrOverlayPrograms_romLoaded rrMsgDomA rrMsgDomB bg
  obtain ⟨c, hClean, hRam, hRegs⟩ := rrResetCleanCore_exists mem hRom r0
  obtain ⟨t, S⟩ := rrClintSchedule_exists hClean ext
  have hRdA : ∀ i (hi : i < 4), readU32 (initMem c) (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrMsgDomA[i] := by
    intro i hi
    have h1 := rrOverlayPrograms_domA_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := i)
      hi (by decide)
    refine (readU32_ram_congr_u fun j hj => hRam _ (dram_of_bounds_u
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans h1
  have hRdB : ∀ i (hi : i < 4), readU32 (initMem c) (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrMsgDomB[i] := by
    intro i hi
    have h1 := rrOverlayPrograms_domB_word (a := rrMsgDomA) (b := rrMsgDomB) (bg := bg) (i := i)
      hi (by decide) (by decide)
    refine (readU32_ram_congr_u fun j hj => hRam _ (dram_of_bounds_u
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans h1
  obtain ⟨NA, sA, NB, sB, jB1, jA2, hNA, hIA, _, _, _, hEqA, _, _,
          hNB, hIB, hsB0, hLt3, hLt4, hLeB, hRunA2, hPost, hAllB⟩ :=
    rr_msg_multi_switch_execs hClean.rom
      (hRdA 0 (by decide)) (hRdA 1 (by decide)) (hRdA 2 (by decide)) (hRdA 3 (by decide))
      (hRdB 0 (by decide)) (hRdB 1 (by decide)) (hRdB 2 (by decide)) (hRdB 3 (by decide))
      (initRegs c) S.valid
  refine ⟨c, t, NA, sA, NB, sB, jB1, jA2, hClean, S, hRegs, hRam,
    hNA, (coreInstructions_iff S).mpr hIA, hEqA,
    hNB, (coreInstructions_iff S).mpr hIB, hsB0, hLt3, hLt4, hLeB,
    (coreClintRunning_rr_iff (S.sync jA2) .A).mpr hRunA2,
    fun k d hk hR => (S.sent k).symm.trans (hPost k d hk ((coreClintRunning_rr_iff (S.sync k) d).mp hR)).1,
    fun k hk hR => ?_⟩
  have h := hAllB k hk ((coreClintRunning_rr_iff (S.sync k) .B).mp hR)
  exact ⟨by rw [readU64_ram_eq_u (S.sync k) (by decide) (by decide)]; exact h.1,
         by rw [readU64_ram_eq_u (S.sync k) (by decide) (by decide)]; exact h.2⟩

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
  constructor
  · let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x11#8 else 0#8
    let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x22#8 else 0#8
    obtain ⟨c1, t1, NA1, sA1, jB1, hC1, S1, hG1, hR1, hNA1, hIA1, _, hLt1a, hLt1b, hLe1, hRunB1, hQ1, hPost1⟩ :=
      core_msgA_jalB_single bg1 r0 ext1
    obtain ⟨c2, t2, NA2, sA2, jB2, hC2, S2, hG2, hR2, hNA2, hIA2, _, hLt2a, hLt2b, hLe2, hRunB2, hQ2, hPost2⟩ :=
      core_msgA_jalB_single bg2 r0' ext2
    have hAgreeA : ∀ a, Dom.A.own a = true → ramByte (base c1) a = ramByte (base c2) a := by
      intro a ha; rw [hR1 a (dram_of_domOwn_u ha), hR2 a (dram_of_domOwn_u ha)]
      apply ov_eq_of_bg_eq_c
      have hNe : a ≠ 0x80005000#64 := fun e => by
        subst e; unfold Dom.own Dom.code Dom.data inDomACode inDomAData at ha; exact absurd ha (by decide)
      simp [bg1, bg2, hNe]
    have hDiffB : ramByte (base c1) 0x80005000#64 ≠ ramByte (base c2) 0x80005000#64 := by
      rw [hR1 _ (dram_of_bounds_u (by decide) (by decide)),
          hR2 _ (dram_of_bounds_u (by decide) (by decide)),
          ov_keep_data_c _ _ (by decide) (by decide) bg1 (.inr rfl),
          ov_keep_data_c _ _ (by decide) (by decide) bg2 (.inr rfl)]
      decide
    have hNA1Le : NA1 ≤ 27000 := Nat.le_trans (hIA1.le_self NA1 (Nat.le_refl _)) hLe1
    have hNA2Le : NA2 ≤ 27000 := Nat.le_trans (hIA2.le_self NA2 (Nat.le_refl _)) hLe2
    by_cases hCmp : NA1 ≤ NA2
    · obtain ⟨sA1', hIA1', _⟩ :=
        core_roundRobin_A_gets_equally_far hC2 hC1 (fun a ha => (hAgreeA a ha).symm) S2 S1 sA2 NA2 hIA2
          (by unfold RR_BOOT_STEPS; omega)
      have hs0Eq : sA1' 0 = sA1 0 := (hIA1'.take hCmp).unique hIA1 0 (Nat.zero_le _)
      have hsNA1Eq : sA1' NA1 = sA1 NA1 := (hIA1'.take hCmp).unique hIA1 NA1 (Nat.le_refl _)
      have hMono : sA1 NA1 ≤ sA1' NA2 := by
        rw [← hsNA1Eq]
        rcases Nat.lt_or_eq_of_le hCmp with hlt | rfl
        · exact Nat.le_of_lt (hIA1'.strictMono hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hRes := core_roundRobin_A_learns_nothing_uart_if_B_no_verify_no_timer
        hC1 hC2 hAgreeA S1 S2 sA1' sA2 NA2 hIA1' hIA2 (hQ1 _) (hQ2 _)
      exact ⟨c1, c2, t1, t2, sA1', sA2, NA2, jB1, jB2, hC1, hC2, S1, S2, fun r => ⟨hG1 r, hG2 r⟩,
        hAgreeA, hDiffB, hNA2, hIA1', hIA2, hQ1 _, hQ2 _,
        by omega, by omega, hRunB1, hLt2a, hLt2b, hRunB2,
        hPost1 (sA1' NA2) .A hMono (hIA1'.exec NA2 (Nat.le_refl _)).1,
        hPost2 (sA2 NA2) .A (Nat.le_refl _) (hIA2.exec NA2 (Nat.le_refl _)).1, hRes.1⟩
    · have hCmp' : NA2 ≤ NA1 := by omega
      obtain ⟨sA2', hIA2', _⟩ :=
        core_roundRobin_A_gets_equally_far hC1 hC2 hAgreeA S1 S2 sA1 NA1 hIA1
          (by unfold RR_BOOT_STEPS; omega)
      have hs0Eq : sA2' 0 = sA2 0 := (hIA2'.take hCmp').unique hIA2 0 (Nat.zero_le _)
      have hsNA2Eq : sA2' NA2 = sA2 NA2 := (hIA2'.take hCmp').unique hIA2 NA2 (Nat.le_refl _)
      have hMono : sA2 NA2 ≤ sA2' NA1 := by
        rw [← hsNA2Eq]
        rcases Nat.lt_or_eq_of_le hCmp' with hlt | rfl
        · exact Nat.le_of_lt (hIA2'.strictMono hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hRes := core_roundRobin_A_learns_nothing_uart_if_B_no_verify_no_timer
        hC1 hC2 hAgreeA S1 S2 sA1 sA2' NA1 hIA1 hIA2' (hQ1 _) (hQ2 _)
      exact ⟨c1, c2, t1, t2, sA1, sA2', NA1, jB1, jB2, hC1, hC2, S1, S2, fun r => ⟨hG1 r, hG2 r⟩,
        hAgreeA, hDiffB, hNA1, hIA1, hIA2', hQ1 _, hQ2 _,
        hLt1a, hLt1b, hRunB1, by omega, by omega, hRunB2,
        hPost1 (sA1 NA1) .A (Nat.le_refl _) (hIA1.exec NA1 (Nat.le_refl _)).1,
        hPost2 (sA2' NA1) .A hMono (hIA2'.exec NA1 (Nat.le_refl _)).1, hRes.1⟩
  · let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x33#8 else 0#8
    let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x44#8 else 0#8
    obtain ⟨c1, t1, NA1, sA1, NB1, sB1, jB1, jA1, hC1, S1, hG1, hR1, _, _, hEqA1,
            hNB1, hIB1, hLeB1, hLtBA1, hLtB1, hLeBEnd1, hRunA1, hPost1, hAllB1⟩ :=
      core_ipc_single_u bg1 r0 ext1
    obtain ⟨c2, t2, NA2, sA2, NB2, sB2, jB2, jA2, hC2, S2, hG2, hR2, _, _, hEqA2,
            hNB2, hIB2, hLeB2, hLtBA2, hLtB2, hLeBEnd2, hRunA2, hPost2, hAllB2⟩ :=
      core_ipc_single_u bg2 r0' ext2
    have hAgreeB : ∀ a, Dom.B.own a = true → ramByte (base c1) a = ramByte (base c2) a := by
      intro a ha; rw [hR1 a (dram_of_domOwn_u ha), hR2 a (dram_of_domOwn_u ha)]
      apply ov_eq_of_bg_eq_c
      have hNe : a ≠ 0x80003000#64 := fun e => by
        subst e; unfold Dom.own Dom.code Dom.data inDomBCode inDomBData at ha; exact absurd ha (by decide)
      simp [bg1, bg2, hNe]
    have hDiffA : ramByte (base c1) 0x80003000#64 ≠ ramByte (base c2) 0x80003000#64 := by
      rw [hR1 _ (dram_of_bounds_u (by decide) (by decide)),
          hR2 _ (dram_of_bounds_u (by decide) (by decide)),
          ov_keep_data_c _ _ (by decide) (by decide) bg1 (.inl rfl),
          ov_keep_data_c _ _ (by decide) (by decide) bg2 (.inl rfl)]
      decide
    have hNB1Le : NB1 ≤ 36000 := Nat.le_trans (hIB1.le_self NB1 (Nat.le_refl _)) hLeBEnd1
    have hNB2Le : NB2 ≤ 36000 := Nat.le_trans (hIB2.le_self NB2 (Nat.le_refl _)) hLeBEnd2
    have hMbEqOf : ∀ {m1 m2 : BitVec 64 → BitVec 8},
        readU64 m1 STAGE3_IPC_MSG_ADDR = 42#64 ∧ readU64 m1 STAGE3_IPC_TAG_ADDR = tagOf 42#64 →
        readU64 m2 STAGE3_IPC_MSG_ADDR = 42#64 ∧ readU64 m2 STAGE3_IPC_TAG_ADDR = tagOf 42#64 →
        ∀ a, inMailbox a = true → m1 a = m2 a := by
      intro m1 m2 h1 h2 a ha
      have hMbA : 0x80001040 ≤ a.toNat ∧ a.toNat ≤ 0x8000104F := by
        unfold inMailbox at ha
        simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha
        exact ha
      by_cases hLo : a.toNat < 0x80001048
      · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001040 := ⟨_, rfl⟩
        have he : a = STAGE3_IPC_MSG_ADDR + BitVec.ofNat 64 j := by
          apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [he]; exact byte_of_readU64_eq_u (h1.1.trans h2.1.symm) j (by omega)
      · obtain ⟨j, hjEq⟩ : ∃ j, j = a.toNat - 0x80001048 := ⟨_, rfl⟩
        have he : a = STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j := by
          apply BitVec.eq_of_toNat_eq; unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [he]; exact byte_of_readU64_eq_u (h1.2.trans h2.2.symm) j (by omega)
    have hGeBoot : ∀ {c : State RC M} {ext : Nat → BitVec 1} {t : Nat → Nat}
        (hC : RRResetCleanCore c) (S : ClintSchedule c ext t) {k : Nat},
        CoreClintRunning .B (run (t k) ext c) → RR_BOOT_STEPS ≤ k := fun {c ext t} hC S {k} hRun =>
      Classical.byContradiction fun hlt =>
        absurd ((rr_boot_userA (initMem c) hC.rom (initRegs c) (schedSamples ext t)).2.2.2.2.2.2.2.2.2.1 _
          (Nat.lt_of_not_ge hlt) |>.1.symm.trans ((coreClintRunning_rr_iff (S.sync _) .B).mp hRun).1) (by decide)
    have hMbPair : ∀ k1 k2, CoreClintRunning .B (run (t1 k1) ext1 c1) → CoreClintRunning .B (run (t2 k2) ext2 c2) →
        ∀ a, inMailbox a = true →
          ramByte (base (run (t1 k1) ext1 c1)) a = ramByte (base (run (t2 k2) ext2 c2)) a :=
      fun k1 k2 h1 h2 => hMbEqOf (hAllB1 k1 (hGeBoot hC1 S1 h1) h1) (hAllB2 k2 (hGeBoot hC2 S2 h2) h2)
    by_cases hCmp : NB1 ≤ NB2
    · obtain ⟨sB1', hIB1', _⟩ :=
        core_roundRobin_B_gets_equally_far hC2 hC1 (fun a ha => (hAgreeB a ha).symm) S2 S1 sB2 NB2 hIB2 (by omega)
          (fun i s1' hi hI1' a ha => (hMbPair (s1' i) (sB2 i) (hI1'.exec i (Nat.le_refl _)).1 (hIB2.exec i (by omega)).1 a ha).symm)
      have hs0Eq : sB1' 0 = sB1 0 := (hIB1'.take hCmp).unique hIB1 0 (Nat.zero_le _)
      have hsNB1Eq : sB1' NB1 = sB1 NB1 := (hIB1'.take hCmp).unique hIB1 NB1 (Nat.le_refl _)
      have hMono : sB1 NB1 ≤ sB1' NB2 := by
        rw [← hsNB1Eq]
        rcases Nat.lt_or_eq_of_le hCmp with hlt | rfl
        · exact Nat.le_of_lt (hIB1'.strictMono hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hMbAll : ∀ i, i ≤ NB2 → ∀ a, inMailbox a = true →
          ramByte (base (run (t1 (sB1' i)) ext1 c1)) a = ramByte (base (run (t2 (sB2 i)) ext2 c2)) a :=
        fun i hi => hMbPair (sB1' i) (sB2 i) (hIB1'.exec i hi).1 (hIB2.exec i hi).1
      have hRes := core_roundRobin_B_learns_only_the_mailbox_and_uart_no_timer
        hC1 hC2 hAgreeB S1 S2 sB1' sB2 NB2 hIB1' hIB2 hMbAll
      exact ⟨c1, c2, t1, t2, sB1', sB2, NB2, jA1, jA2, hC1, hC2, S1, S2, fun r => ⟨hG1 r, hG2 r⟩,
        hAgreeB, hDiffA, hNB2, hIB1', hIB2, hMbAll,
        by omega, by omega, hRunA1, by omega, hLtB2, hRunA2,
        hPost1 (sB1' NB2) .B (by omega) (hIB1'.exec NB2 (Nat.le_refl _)).1,
        hPost2 (sB2 NB2) .B (by omega) (hIB2.exec NB2 (Nat.le_refl _)).1, hRes.1⟩
    · have hCmp' : NB2 ≤ NB1 := by omega
      obtain ⟨sB2', hIB2', _⟩ :=
        core_roundRobin_B_gets_equally_far hC1 hC2 hAgreeB S1 S2 sB1 NB1 hIB1 (by omega)
          (fun i s2' hi hI2' a ha => hMbPair (sB1 i) (s2' i) (hIB1.exec i (by omega)).1 (hI2'.exec i (Nat.le_refl _)).1 a ha)
      have hs0Eq : sB2' 0 = sB2 0 := (hIB2'.take hCmp').unique hIB2 0 (Nat.zero_le _)
      have hsNB2Eq : sB2' NB2 = sB2 NB2 := (hIB2'.take hCmp').unique hIB2 NB2 (Nat.le_refl _)
      have hMono : sB2 NB2 ≤ sB2' NB1 := by
        rw [← hsNB2Eq]
        rcases Nat.lt_or_eq_of_le hCmp' with hlt | rfl
        · exact Nat.le_of_lt (hIB2'.strictMono hlt (Nat.le_refl _))
        · exact Nat.le_refl _
      have hMbAll : ∀ i, i ≤ NB1 → ∀ a, inMailbox a = true →
          ramByte (base (run (t1 (sB1 i)) ext1 c1)) a = ramByte (base (run (t2 (sB2' i)) ext2 c2)) a :=
        fun i hi => hMbPair (sB1 i) (sB2' i) (hIB1.exec i hi).1 (hIB2'.exec i hi).1
      have hRes := core_roundRobin_B_learns_only_the_mailbox_and_uart_no_timer
        hC1 hC2 hAgreeB S1 S2 sB1 sB2' NB1 hIB1 hIB2' hMbAll
      exact ⟨c1, c2, t1, t2, sB1, sB2', NB1, jA1, jA2, hC1, hC2, S1, S2, fun r => ⟨hG1 r, hG2 r⟩,
        hAgreeB, hDiffA, hNB1, hIB1, hIB2', hMbAll,
        by omega, hLtB1, hRunA1, by omega, by omega, hRunA2,
        hPost1 (sB1 NB1) .B (by omega) (hIB1.exec NB1 (Nat.le_refl _)).1,
        hPost2 (sB2' NB1) .B (by omega) (hIB2'.exec NB1 (Nat.le_refl _)).1, hRes.1⟩

/-! ### 3. Circuit-Level UART Leak Theorems -/

private theorem core_jalA_leakB_single (bg : BitVec 64 → BitVec 8) {bVal : BitVec 8}
    (hb : bVal = 0x00#8 ∨ bVal = 0x01#8) (hBg : bg 0x80005000#64 = bVal)
    (r0 : BitVec 5 → BitVec 64) (ext : Nat → BitVec 1) :
    ∃ (c : State RC M) (t : Nat → Nat) (NA : Nat) (sA : Nat → Nat) (jB1 : Nat),
      RRResetCleanCore c ∧ ClintSchedule c ext t ∧
      (∀ r, (base c).mem .regs r = r0 r) ∧
      (∀ a, inDram a = true → ramByte (base c) a = rrOverlayPrograms [RR_JAL0_WORD] rrLeakDomB bg a) ∧
      1 ≤ NA ∧ CoreInstructions .A c ext t sA NA ∧
      sA 0 = RR_BOOT_STEPS ∧ sA 0 < jB1 ∧ jB1 < sA NA ∧ sA NA ≤ 27000 ∧
      CoreClintRunning .B (run (t jB1) ext c) ∧
      (∀ k d, sA NA ≤ k → CoreClintRunning d (run (t k) ext c) →
        sent (t k) ext c = (if bVal = 0x00#8 then [] else textRej)) := by
  let mem := rrOverlayPrograms [RR_JAL0_WORD] rrLeakDomB bg
  have hRom : RRRomLoaded mem := rrOverlayPrograms_romLoaded [RR_JAL0_WORD] rrLeakDomB bg
  obtain ⟨c, hClean, hRam, hRegs⟩ := rrResetCleanCore_exists mem hRom r0
  obtain ⟨t, S⟩ := rrClintSchedule_exists hClean ext
  have hRdA0 : readU32 (initMem c) (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * 0)) = RR_JAL0_WORD := by
    have h1 := rrOverlayPrograms_domA_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg) (i := 0)
      (by decide) (by decide)
    refine (readU32_ram_congr_u fun j hj => hRam _ (dram_of_bounds_u
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans h1
  have hRdB : ∀ i (hi : i < 7), readU32 (initMem c) (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrLeakDomB[i] := by
    intro i hi
    have h1 := rrOverlayPrograms_domB_word (a := [RR_JAL0_WORD]) (b := rrLeakDomB) (bg := bg) (i := i)
      hi (by decide) (by decide)
    refine (readU32_ram_congr_u fun j hj => hRam _ (dram_of_bounds_u
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans h1
  have hBVal : initMem c 0x80005000#64 = bVal := by
    dsimp only [initMem]
    rw [hRam _ (dram_of_bounds_u (by decide) (by decide))]
    dsimp only [mem]
    rw [ov_keep_data_c [RR_JAL0_WORD] rrLeakDomB (by decide) (by decide) bg (.inr rfl), hBg]
  obtain ⟨NA, sA, jB1, hNA, hIA, hsA0, hLt1, hLt2, hLe, hRunB1, hPost⟩ :=
    rr_jalA_leakB_trace hClean.rom hb hRdA0
      (hRdB 0 (by decide)) (hRdB 1 (by decide)) (hRdB 2 (by decide)) (hRdB 3 (by decide))
      (hRdB 4 (by decide)) (hRdB 5 (by decide)) (hRdB 6 (by decide))
      hBVal (initRegs c) S.valid
  exact ⟨c, t, NA, sA, jB1, hClean, S, hRegs, hRam, hNA, (coreInstructions_iff S).mpr hIA,
    hsA0, hLt1, hLt2, hLe, (coreClintRunning_rr_iff (S.sync jB1) .B).mpr hRunB1,
    fun k d hk hR => (S.sent k).symm.trans (hPost k d hk ((coreClintRunning_rr_iff (S.sync k) d).mp hR))⟩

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
  let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x00#8 else 0#8
  let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80005000#64 then 0x01#8 else 0#8
  obtain ⟨c1, t1, NA1, sA1, jB1, hC1, S1, hG1, hR1, hNA1, hIA1, _, hLt1a, hLt1b, hLe1, hRunB1, hPost1⟩ :=
    core_jalA_leakB_single bg1 (.inl rfl) (by decide) r0 ext1
  obtain ⟨c2, t2, NA2, sA2, jB2, hC2, S2, hG2, hR2, hNA2, hIA2, _, hLt2a, hLt2b, hLe2, hRunB2, hPost2⟩ :=
    core_jalA_leakB_single bg2 (.inr rfl) (by decide) r0' ext2
  have hAgreeOut : ∀ a, inDram a = true → a ≠ 0x80005000#64 → ramByte (base c1) a = ramByte (base c2) a := by
    intro a ha hne; rw [hR1 a ha, hR2 a ha]; exact ov_eq_of_bg_eq_c _ _ (by simp [bg1, bg2, hne])
  have hAgreeA : ∀ a, Dom.A.own a = true → ramByte (base c1) a = ramByte (base c2) a := fun a ha =>
    hAgreeOut a (dram_of_domOwn_u ha) (fun e => by
      subst e; unfold Dom.own Dom.code Dom.data inDomACode inDomAData at ha; exact absurd ha (by decide))
  have hB1 : ramByte (base c1) 0x80005000#64 = 0x00#8 := by
    rw [hR1 _ (dram_of_bounds_u (by decide) (by decide)),
        ov_keep_data_c _ _ (by decide) (by decide) bg1 (.inr rfl)]; decide
  have hB2 : ramByte (base c2) 0x80005000#64 = 0x01#8 := by
    rw [hR2 _ (dram_of_bounds_u (by decide) (by decide)),
        ov_keep_data_c _ _ (by decide) (by decide) bg2 (.inr rfl)]; decide
  have hNA1Le : NA1 ≤ 27000 := Nat.le_trans (hIA1.le_self NA1 (Nat.le_refl _)) hLe1
  have hNA2Le : NA2 ≤ 27000 := Nat.le_trans (hIA2.le_self NA2 (Nat.le_refl _)) hLe2
  have hNeUart : ([] : List (BitVec 8)) ≠ textRej := by decide
  by_cases hCmp : NA1 ≤ NA2
  · obtain ⟨sA1', hIA1', _⟩ :=
      core_roundRobin_A_gets_equally_far hC2 hC1 (fun a ha => (hAgreeA a ha).symm) S2 S1 sA2 NA2 hIA2
        (by unfold RR_BOOT_STEPS; omega)
    have hs0Eq : sA1' 0 = sA1 0 := (hIA1'.take hCmp).unique hIA1 0 (Nat.zero_le _)
    have hsNA1Eq : sA1' NA1 = sA1 NA1 := (hIA1'.take hCmp).unique hIA1 NA1 (Nat.le_refl _)
    have hMono : sA1 NA1 ≤ sA1' NA2 := by
      rw [← hsNA1Eq]
      rcases Nat.lt_or_eq_of_le hCmp with hlt | rfl
      · exact Nat.le_of_lt (hIA1'.strictMono hlt (Nat.le_refl _))
      · exact Nat.le_refl _
    have hU1 : sent (t1 (sA1' NA2)) ext1 c1 = [] := by
      simpa using hPost1 (sA1' NA2) .A hMono (hIA1'.exec NA2 (Nat.le_refl _)).1
    have hU2 : sent (t2 (sA2 NA2)) ext2 c2 = textRej := by
      simpa [show (0x01#8 : BitVec 8) = 0x00#8 ↔ False by decide] using
        hPost2 (sA2 NA2) .A (Nat.le_refl _) (hIA2.exec NA2 (Nat.le_refl _)).1
    exact ⟨c1, c2, t1, t2, sA1', sA2, NA2, jB1, jB2, hC1, hC2, S1, S2, fun r => ⟨hG1 r, hG2 r⟩,
      hAgreeOut, hB1, hB2, hNA2, hIA1', hIA2, by omega, by omega, hRunB1, hLt2a, hLt2b, hRunB2,
      core_roundRobin_A_learns_nothing_no_timer hC1 hC2 hAgreeA S1 S2 sA1' sA2 NA2 hIA1' hIA2,
      hU1, hU2, by rw [hU1, hU2]; exact hNeUart⟩
  · have hCmp' : NA2 ≤ NA1 := by omega
    obtain ⟨sA2', hIA2', _⟩ :=
      core_roundRobin_A_gets_equally_far hC1 hC2 hAgreeA S1 S2 sA1 NA1 hIA1
        (by unfold RR_BOOT_STEPS; omega)
    have hs0Eq : sA2' 0 = sA2 0 := (hIA2'.take hCmp').unique hIA2 0 (Nat.zero_le _)
    have hsNA2Eq : sA2' NA2 = sA2 NA2 := (hIA2'.take hCmp').unique hIA2 NA2 (Nat.le_refl _)
    have hMono : sA2 NA2 ≤ sA2' NA1 := by
      rw [← hsNA2Eq]
      rcases Nat.lt_or_eq_of_le hCmp' with hlt | rfl
      · exact Nat.le_of_lt (hIA2'.strictMono hlt (Nat.le_refl _))
      · exact Nat.le_refl _
    have hU1 : sent (t1 (sA1 NA1)) ext1 c1 = [] := by
      simpa using hPost1 (sA1 NA1) .A (Nat.le_refl _) (hIA1.exec NA1 (Nat.le_refl _)).1
    have hU2 : sent (t2 (sA2' NA1)) ext2 c2 = textRej := by
      simpa [show (0x01#8 : BitVec 8) = 0x00#8 ↔ False by decide] using
        hPost2 (sA2' NA1) .A hMono (hIA2'.exec NA1 (Nat.le_refl _)).1
    exact ⟨c1, c2, t1, t2, sA1, sA2', NA1, jB1, jB2, hC1, hC2, S1, S2, fun r => ⟨hG1 r, hG2 r⟩,
      hAgreeOut, hB1, hB2, hNA1, hIA1, hIA2', hLt1a, hLt1b, hRunB1, by omega, by omega, hRunB2,
      core_roundRobin_A_learns_nothing_no_timer hC1 hC2 hAgreeA S1 S2 sA1 sA2' NA1 hIA1 hIA2',
      hU1, hU2, by rw [hU1, hU2]; exact hNeUart⟩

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
  intro hAll
  obtain ⟨c1, c2, t1, t2, s1, s2, N, _, _, hC1, hC2, S1, S2, _, hAgreeOut, _, _, _, hI1, hI2,
          _, _, _, _, _, _, _, _, _, hNe⟩ :=
    core_roundRobin_B_leaks_secret_to_uart (fun _ => 0#64) (fun _ => 0#64) (fun _ => 0#1) (fun _ => 0#1)
  have hAgreeA : ∀ a, Dom.A.own a = true → ramByte (base c1) a = ramByte (base c2) a := fun a ha =>
    hAgreeOut a (dram_of_domOwn_u ha) (fun e => by
      subst e; unfold Dom.own Dom.code Dom.data inDomACode inDomAData at ha; exact absurd ha (by decide))
  exact hNe (hAll c1 c2 hC1 hC2 hAgreeA (fun _ => 0#1) t1 t2 S1 S2 s1 s2 N hI1 hI2)

private theorem core_leakAtHalt_single (bg : BitVec 64 → BitVec 8) {aVal : BitVec 8}
    (ha : aVal = 0x00#8 ∨ aVal = 0x01#8) (hBg : bg 0x80003000#64 = aVal)
    (r0 : BitVec 5 → BitVec 64) (ext : Nat → BitVec 1) :
    ∃ (c : State RC M) (t : Nat → Nat) (jB kH : Nat),
      RRResetCleanCore c ∧ ClintSchedule c ext t ∧
      (∀ r, (base c).mem .regs r = r0 r) ∧
      (∀ a, inDram a = true → ramByte (base c) a = rrOverlayPrograms rrLeakAtHaltDomA rrExitDomB bg a) ∧
      RR_BOOT_STEPS < jB ∧ jB < kH ∧ kH ≤ 50000 ∧
      CoreClintRunning .B (run (t jB) ext c) ∧
      sent (t jB) ext c = [] ∧
      (∀ k, RR_BOOT_STEPS ≤ k →
        readU64 (ramByte (base (run (t k) ext c))) STAGE3_IPC_MSG_ADDR = 0#64 ∧
        readU64 (ramByte (base (run (t k) ext c))) STAGE3_IPC_TAG_ADDR = SENTINEL_TAG) ∧
      (∀ d, t kH ≤ d →
        (base (run d ext c)).reg .phase = PhysProofSoC.Core64.Phase.halted ∧
        sent d ext c = (if aVal = 0x00#8 then textOk else [])) := by
  let mem := rrOverlayPrograms rrLeakAtHaltDomA rrExitDomB bg
  have hRom : RRRomLoaded mem := rrOverlayPrograms_romLoaded rrLeakAtHaltDomA rrExitDomB bg
  obtain ⟨c, hClean, hRam, hRegs⟩ := rrResetCleanCore_exists mem hRom r0
  obtain ⟨t, S⟩ := rrClintSchedule_exists hClean ext
  have hRdA : ∀ i (hi : i < 10), readU32 (initMem c) (DOMA_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrLeakAtHaltDomA[i] := by
    intro i hi
    have h1 := rrOverlayPrograms_domA_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg) (i := i)
      hi (by decide)
    refine (readU32_ram_congr_u fun j hj => hRam _ (dram_of_bounds_u
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMA_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans h1
  have hRdB : ∀ i (hi : i < 2), readU32 (initMem c) (DOMB_CODE_BASE + BitVec.ofNat 64 (4 * i)) = rrExitDomB[i] := by
    intro i hi
    have h1 := rrOverlayPrograms_domB_word (a := rrLeakAtHaltDomA) (b := rrExitDomB) (bg := bg) (i := i)
      hi (by decide) (by decide)
    refine (readU32_ram_congr_u fun j hj => hRam _ (dram_of_bounds_u
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by unfold DOMB_CODE_BASE; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))).trans h1
  have hAVal : initMem c 0x80003000#64 = aVal := by
    dsimp only [initMem]
    rw [hRam _ (dram_of_bounds_u (by decide) (by decide))]
    dsimp only [mem]
    rw [ov_keep_data_c rrLeakAtHaltDomA rrExitDomB (by decide) (by decide) bg (.inl rfl), hBg]
  obtain ⟨jB, kH, h1, h2, h3, hRunB, hUB, hMb, hHalt, hPost⟩ :=
    rr_leakAtHalt_trace hClean.rom ha
      (hRdA 0 (by decide)) (hRdA 1 (by decide)) (hRdA 2 (by decide)) (hRdA 3 (by decide))
      (hRdA 4 (by decide)) (hRdA 5 (by decide)) (hRdA 6 (by decide)) (hRdA 7 (by decide))
      (hRdA 8 (by decide)) (hRdA 9 (by decide))
      (hRdB 0 (by decide)) (hRdB 1 (by decide))
      hAVal (initRegs c) S.valid
  refine ⟨c, t, jB, kH, hClean, S, hRegs, hRam, h1, h2, h3,
    (coreClintRunning_rr_iff (S.sync jB) .B).mpr hRunB, (S.sent jB).symm.trans hUB,
    fun k hk => ⟨by rw [readU64_ram_eq_u (S.sync k) (by decide) (by decide)]; exact (hMb k hk).1,
                 by rw [readU64_ram_eq_u (S.sync k) (by decide) (by decide)]; exact (hMb k hk).2⟩,
    fun d hd => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨hP, _, hSnt⟩ := clint_halted_stays (S.sync kH) hHalt.halted hHalt.mie m (fun i => ext (t kH + i))
  rw [← run_add] at hP
  exact ⟨hP, by rw [sent_add, hSnt, List.append_nil, ← S.sent kH, (hPost kH (Nat.le_refl _)).2]⟩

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
  let bg1 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x00#8 else 0#8
  let bg2 : BitVec 64 → BitVec 8 := fun a => if a == 0x80003000#64 then 0x01#8 else 0#8
  obtain ⟨c1, t1, jB1, kH1, hC1, S1, hG1, hR1, h1a, h1b, h1c, hRunB1, hUB1, hMb1, hPost1⟩ :=
    core_leakAtHalt_single bg1 (.inl rfl) (by decide) r0 ext1
  obtain ⟨c2, t2, jB2, kH2, hC2, S2, hG2, hR2, h2a, h2b, h2c, hRunB2, hUB2, hMb2, hPost2⟩ :=
    core_leakAtHalt_single bg2 (.inr rfl) (by decide) r0' ext2
  have hAgreeOut : ∀ a, inDram a = true → a ≠ 0x80003000#64 → ramByte (base c1) a = ramByte (base c2) a := by
    intro a ha hne; rw [hR1 a ha, hR2 a ha]; exact ov_eq_of_bg_eq_c _ _ (by simp [bg1, bg2, hne])
  have hA1 : ramByte (base c1) 0x80003000#64 = 0x00#8 := by
    rw [hR1 _ (dram_of_bounds_u (by decide) (by decide)),
        ov_keep_data_c _ _ (by decide) (by decide) bg1 (.inl rfl)]; decide
  have hA2 : ramByte (base c2) 0x80003000#64 = 0x01#8 := by
    rw [hR2 _ (dram_of_bounds_u (by decide) (by decide)),
        ov_keep_data_c _ _ (by decide) (by decide) bg2 (.inl rfl)]; decide
  have hP1 : ∀ d, t1 kH1 ≤ d → (base (run d ext1 c1)).reg .phase = PhysProofSoC.Core64.Phase.halted ∧ sent d ext1 c1 = textOk :=
    fun d hd => by simpa using hPost1 d hd
  have hP2 : ∀ d, t2 kH2 ≤ d → (base (run d ext2 c2)).reg .phase = PhysProofSoC.Core64.Phase.halted ∧ sent d ext2 c2 = [] :=
    fun d hd => by simpa [show (0x01#8 : BitVec 8) = 0x00#8 ↔ False by decide] using hPost2 d hd
  exact ⟨c1, c2, t1, t2, jB1, jB2, kH1, kH2, hC1, hC2, S1, S2, fun r => ⟨hG1 r, hG2 r⟩,
    hAgreeOut, hA1, hA2, h1a, h1b, h1c, h2a, h2b, h2c, hRunB1, hRunB2, hUB1, hUB2,
    fun k hk => ⟨(hMb1 k hk).1, (hMb1 k hk).2, (hMb2 k hk).1, (hMb2 k hk).2⟩,
    hP1, hP2, by rw [(hP1 _ (Nat.le_refl _)).2, (hP2 _ (Nat.le_refl _)).2]; decide⟩

end PhysProofSystem.CoreRoundRobinUart
