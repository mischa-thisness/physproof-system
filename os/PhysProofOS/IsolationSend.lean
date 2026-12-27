import PhysProofOS.IsolationSteps

/-!
# PhysProofOS.IsolationSend — what program `A` passes on to program `B`

The kernel's answer to `SYS_IPC_SEND_MAC`, computed with free registers and free memory. The machine in which `B` starts holds the
message, its tag, and nothing else of `A` outside `A`'s own memory.
-/

namespace PhysProofOS.Isolation

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc

open Steps

/-- The whole call, from the entry of the kernel to its `mret`. -/
private theorem send_run (st : Stage3State) (e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (c : Nat)
    (h1 : s3%readPageU64 (s3%Stage3Pages.p1 ps) 0x20 = STAGE3_WC_K1) (h2 : s3%readPageU64 (s3%Stage3Pages.p1 ps) 0x28 = STAGE3_WC_K2)
    (r : BitVec 5 → BitVec 64) (h7 : r 17#5 = SYS_IPC_SEND_MAC) : ∃ n u' c',
    s3%s3TRun n (at_ st SATP_DOMA e ps u 82 (s3%RegFile32.ofFun r) c) =
      some (at_ st SATP_DOMB DOMB_VA_CODE
        (put (put ps 0x40 (r 10#5)) 0x48 (rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 (r 10#5))) u' 170
        (R (r 0#5) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
           0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64) c') := by
  have hR : s3%RegFile32.ofFun r = R (r 0#5) (r 1#5) (r 2#5) (r 3#5) (r 4#5) (r 5#5) (r 6#5) (r 7#5) (r 8#5) (r 9#5)
      (r 10#5) (r 11#5) (r 12#5) (r 13#5) (r 14#5) (r 15#5) (r 16#5) 3#64 (r 18#5) (r 19#5) (r 20#5) (r 21#5) (r 22#5)
      (r 23#5) (r 24#5) (r 25#5) (r 26#5) (r 27#5) (r 28#5) (r 29#5) (r 30#5) (r 31#5) := by
    rw [show 3#64 = r 17#5 from h7.symm]; rfl
  rw [hR]
  obtain ⟨n, c', y7, y30, _, hm⟩ := mac st SATP_DOMA (legalEpc (e + 4#64)) ps u (c + 15 + 1) 98 (by decide) (r 0#5) (r 2#5) (r 3#5)
    (r 4#5) 0x80001170#64 0#64 0#64 (r 8#5) (r 9#5) (r 10#5) (r 11#5) (r 12#5) (r 13#5) (r 14#5) (r 15#5) (r 16#5) 3#64
    (r 18#5) (r 19#5) (r 20#5) (r 21#5) (r 22#5) (r 23#5) (r 24#5) (r 25#5) (r 26#5) (r 27#5) (r 31#5) STAGE3_WC_K1 STAGE3_WC_K2
    (r 10#5)
  exact ⟨_, _, _, run_add (send_head st e ps u c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2).run
    (run_succ (s_jal (t := 198) rfl (by decide) (by decide) rfl)
      (hm.append (send_tail st (legalEpc (e + 4#64)) ps u c' ..)).run)⟩

/-! ### The memory that the kernel finds -/

private theorem writeU64_miss (m : BitVec 64 → BitVec 8) (a : BitVec 64) (v : BitVec 64) (k : BitVec 64)
    (ha : a.toNat + 7 < 2 ^ 64) (h : k.toNat < a.toNat) : writeU64 m a v k = m k := by
  have h0 : (k == a) = false := beq_eq_false_iff_ne.mpr fun e => by subst e; omega
  have hj : ∀ j : Nat, j < 8 → (k == a + BitVec.ofNat 64 j) = false := fun j hj => beq_eq_false_iff_ne.mpr fun e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  simp only [writeU64, writeByte, h0, hj 1 (by decide), hj 2 (by decide), hj 3 (by decide), hj 4 (by decide), hj 5 (by decide),
    hj 6 (by decide), hj 7 (by decide), Bool.false_eq_true, ↓reduceIte]

private theorem rom_of {st : Stage3State} (h : KernelOk .A st) : stage3RomLoaded st.mem := by
  intro off hOff
  generalize hx : BitVec.ofNat 64 (0x80000000 + off) = a
  have hn : a.toNat = 0x80000000 + off := by rw [← hx, BitVec.toNat_ofNat]; omega
  have hc : (a == STAGE3_VAULT_CANARY_ADDR) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl
    have : (STAGE3_VAULT_CANARY_ADDR).toNat = 0x80001000 := by decide
    omega
  have hlt : a.toNat < 0x80001000 := by omega
  have hb : bootMem a = resetMem a := by
    unfold bootMem
    repeat rw [writeU64_miss _ _ _ _ (by decide) (Nat.lt_of_lt_of_le hlt (by decide))]
    unfold writeByte; rw [hc]; rfl
  rw [h.mem a, hb]
  · rfl
  · show ((0x80000000#64 ≤ a && a < 0x80010000#64 : Bool)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]; omega
  · show ((_ ≤ a && a ≤ _ : Bool) || (_ ≤ a && a ≤ _ : Bool)) = false
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  · show ((_ ≤ a && a ≤ _ : Bool) || (_ ≤ a && a ≤ _ : Bool)) = false
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  · simp only [inMailbox, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega

/-- The two keys are where the boot has put them. -/
private theorem keys {st : Stage3State} (h : KernelOk .A st) :
    readU64 st.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1 ∧ readU64 st.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2 := by
  have g : ∀ a, (inDram a && !Dom.A.own a && !Dom.B.own a && !inMailbox a) = true → st.mem a = bootMem a := fun a ha => by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
    exact h.mem a ha.1.1.1 ha.1.1.2 ha.1.2 ha.2
  constructor <;>
  · simp only [readU64]
    repeat rw [g _ (by decide)]
    decide

private theorem mretAt : s3%WordTree.get s3%s3RomTree 170 = some encMret := by rfl

private theorem fast_inv (st : Stage3State) (satp e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (r : Regs) (c : Nat)
    (hP : stage3PmpActive st) (h0 : s3%Stage3Pages.p0 ps = s3%fastRomPage s3%s3RomTree) :
    s3%S3FastInv (at_ st satp e ps u 170 r c) := by
  refine ⟨h0, Or.inr ?_, ?_⟩
  · exact ⟨rfl, hP.2⟩
  · change (0x0000000A00000000#64).getLsbD 17 = false
    decide

/-- **What `A` passes on to `B`.** After `SYS_IPC_SEND_MAC` program `B` starts at its first instruction with all registers zero.
    The memory differs from the one before the call in the message, the number that `A` had in `a0`, and in its tag. -/
theorem sendResult : SendResult := by
  intro st n hT hH hU
  have hAB : (SATP_DOMA : BitVec 64) ≠ SATP_DOMB := by decide
  have hB : (runStage3 n st).satp = SATP_DOMB := hU.satp
  obtain ⟨hc, h7⟩ : st.mcause = CAUSE_ECALL_U ∧ st.regs 17#5 = SYS_IPC_SEND_MAC := by
    rcases hH.done with h | h | h
    · exact absurd (h.2.2.1.symm.trans hB) hAB
    · exact absurd (h.1.satp.symm.trans hB) hAB
    · exact ⟨h.2.1, h.2.2.1⟩
  have hK := hT.toKernelOk
  have hR := rom_of hK
  have hE : Stage3EcallEntry st := ⟨hT.pc, hT.priv, hK.running, hK.x0, hR, hK.pmp, hT.mstatus, hc⟩
  have hM := s3%mkPageMem_s3PagesOf st.mem hR
  have ⟨k1, k2⟩ := keys hK
  rw [← hM] at k1 k2
  rw [s3%readU64_mkPageMem_aligned _ 1 0x20 _ (by decide) (by decide) (by decide)] at k1
  rw [s3%readU64_mkPageMem_aligned _ 1 0x28 _ (by decide) (by decide) (by decide)] at k2
  obtain ⟨m, u, c, hr⟩ := send_run st st.mepc (s3%s3PagesOf st.mem) st.uartTx st.mcycle k1 k2 st.regs h7
  have hS : s3%s3OfState st = at_ st SATP_DOMA st.mepc (s3%s3PagesOf st.mem) st.uartTx 82 (s3%RegFile32.ofFun st.regs)
      st.mcycle := by
    change s3%S3FastState.mk st.pmpaddr7 st.mtval st.mcause st.mmuWalks st.mcycle st.uartTx st.halted st.pmpcfg0 st.pmpaddr0
      st.pmpaddr1 st.pmpaddr2 st.pmpaddr3 st.pmpaddr4 st.pmpaddr5 st.pmpaddr6 st.mepc st.mtvec st.satp _ st.mstatus 82 _
      st.aux = _
    rw [hc, hK.running.1, hK.pmp.1, show st.satp = SATP_DOMA from hK.satp, hT.mstatus]; rfl
  rw [← hS, s3%s3TRun_eq] at hr
  have hI : s3%S3FastInv (s3%s3OfState st) := by
    refine ⟨rfl, Or.inr ?_, ?_⟩
    · rw [s3%s3OfState_toStage3State st hE]; exact hK.pmp
    · change st.mstatus.getLsbD 17 = false
      rw [hT.mstatus]; decide
  have ⟨e, hm⟩ := s3%s3FastRun_runStage3 m _ _ hI hr
  rw [s3%s3OfState_toStage3State st hE] at e hm
  have hL := s3%runStage3_succ_last m st
  rw [e, s3%s3Fast_mret_general _ rfl (fast_inv _ _ _ _ _ _ _ hK.pmp rfl) mretAt rfl] at hL
  have hn : n = m + 1 := by
    rcases Nat.lt_trichotomy n (m + 1) with h | h | h
    · exact absurd ((hm n (Nat.le_of_lt_succ h)).symm.trans hU.priv) (by decide)
    · exact h
    · have := hH.mode _ h
      rw [hL] at this
      exact absurd (show PRIV_U = PRIV_M from this) (by decide)
  rw [hn, hL]
  refine ⟨show legalEpc DOMB_VA_CODE = DOMB_VA_CODE by decide, ?_, rfl, rfl, rfl, ?_⟩
  · change (s3%RegFile32.get (R (st.regs 0#5) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64)) = _
    rw [hK.x0]
    exact s3%RegFile32.get_ofFun (fun _ => 0#64) rfl
  · conv => rhs; rw [← hM]
    rw [s3%mkPageMem_writeU64 _ STAGE3_IPC_MSG_ADDR 1 0x40 _ rfl (by decide) (by decide) (by decide),
      s3%mkPageMem_writeU64 _ STAGE3_IPC_TAG_ADDR 1 0x48 _ rfl (by decide) (by decide) (by decide)]
    rfl

end PhysProofOS.Isolation
