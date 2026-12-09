import PhysProofOS.P61Rv64Mac
import PhysProofOS.RustcCryptoValidation
import PhysProofSoC.RefinementProof

/-!
# PhysProofSystem.Custom0Lowering — OS ↔ SoC `custom-0` (`pp.mac61`) Verified Lowering Bridge

Closes the end-to-end Layer 4 (`PhysProofOS`) ↔ Layer 2 (`PhysProofSoC`) hardware-acceleration
lowering triangle over the shared Layer 3 `PhysProofISA.ItsCrypto.wcMac61` specification, without
creating any cross-dependency between `os/` and `silicon/` (both stay sibling leaves of `isa/`):

1. **`custom0_mac61_lowers_wcMac61Routine`**:
   Proves universally for ALL `k1, k2, msg : Fin P61` that the 1-instruction `PhysProof-SoC`
   hardware `pp.mac61` RTL datapath (`rtlRun 4`: `4` RTL cycles, `4` bytes) produces the bit-for-bit
   identical 64-bit tag as the 21-instruction constant-time RV64M software routine
   `P61Rv64Mac.wcMac61Routine` (`21` instructions / `84` bytes in `Stage3Isa.runStage3`, which
   refines to `4` RTL cycles per instruction via `RefinementProof.rtl_inst_refines_stepStage3` —
   a `21×` instruction reduction).
2. **`custom0_mac61_lowers_rustc_wc_mac_block`**:
   Proves universally for ALL `k1, k2, msg : Fin P61` that 1-instruction hardware `pp.mac61`
   (`4` RTL cycles, `4` bytes) lowers the live `rustc 1.100.0`-compiled 48-instruction
   `rv64_wc_mac_block` C-ABI binary (`48` instructions / `192` bytes, including arbitrary-`u64`
   Granlund–Montgomery input reductions and `ret`, compared on canonical `Fin P61` inputs —
   a `48×` instruction reduction) bit-for-bit identically.
3. **`custom0_mac61_full_lowering_triangle`**:
   Single unified equivalence triangle connecting live `rustc 1.100.0` machine code (48 insns)
   ≡ hand-superoptimized branchless RV64M `P61Rv64Mac` (21 insns) ≡ 4-phase RTL `pp.mac61`
   hardware datapath (1 insn / 4 cycles) ≡ pure mathematical `ItsCrypto.wcMac61` over
   $\mathbb{F}_{2^{61}-1}$.

Verified strictly in the pure Lean 4 kernel: **0 `sorryAx`**, **0 `Lean.ofReduceBool`**, **0 custom
axioms** (`⊆ [propext, Classical.choice, Quot.sound]`).
-/

namespace PhysProofSystem.Custom0Lowering

open PhysProofISA.Rv64
open PhysProofISA.ItsCrypto
open PhysProofISA.Stage3Isa
open PhysProofOS.P61Rv64Mac
open PhysProofOS.RustcCryptoValidation
open PhysProofSoC.SocCore
open PhysProofSoC.RefinementProof

/-- Exact instruction-count & 4-byte code-size compression ratios across the 3-tier lowering ladder
    (comparing standalone C-ABI `rv64_wc_mac_block` [arbitrary-`u64` reductions + `ret`] against
    inline `Fin P61` `wcMac61Routine` and hardware `custom-0` `pp.mac61` on canonical `Fin P61` inputs):
    - Live `rustc 1.100.0` RV64I+M `rv64_wc_mac_block`: 48 insns (192 B)
    - Superoptimized RV64I+M `wcMac61Routine`:          21 insns ( 84 B, -56.25%)
    - Hardware `custom-0` `pp.mac61` instruction:        1 insn  (  4 B, -97.9% vs rustc) -/
theorem custom0_mac61_compression_ratios :
    rv64_wc_mac_block_words.length = 48 ∧
    wcMac61Routine.length = 21 ∧
    4 * 1 < 4 * wcMac61Routine.length ∧
    4 * wcMac61Routine.length < 4 * rv64_wc_mac_block_words.length := by
  decide

/-- **Theorem 1 (`custom0_mac61_lowers_wcMac61Routine`):**
    The 1-instruction `PhysProof-SoC` `pp.mac61` hardware datapath (`4` RTL cycles, `4` bytes)
    produces the exact same 64-bit tag as the 21-instruction RV64M software routine
    `P61Rv64Mac.wcMac61Routine` (`21` insns, `84` bytes) for ALL `k1, k2, msg : Fin P61`. -/
theorem custom0_mac61_lowers_wcMac61Routine
    (st : Stage3State) (s : SocState) (pcPa : BitVec 64)
    (rd rs1 rs2 rs3 : BitVec 5) (k1 k2 msg : Fin P61)
    (hReady : MModeRomExecReady st wcMac61Routine)
    (ha0 : readReg3 st 10#5 = BitVec.ofNat 64 k1.val)
    (ha1 : readReg3 st 11#5 = BitVec.ofNat 64 msg.val)
    (ha2 : readReg3 st 12#5 = BitVec.ofNat 64 k2.val)
    (hPhase : s.phase = .fetch)
    (hH : (s.arch.halted || s.arch.trapped) = false)
    (hTr : translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa)
    (hDr : inDramRange pcPa 4 = true)
    (hWord : readU32 s.arch.mem pcPa = encPpMac61 rd rs1 rs2 rs3)
    (hRd : rd ≠ 0#5)
    (hk1 : readReg3 s.arch rs1 = BitVec.ofNat 64 k1.val)
    (hk2 : readReg3 s.arch rs2 = BitVec.ofNat 64 k2.val)
    (hmsg : readReg3 s.arch rs3 = BitVec.ofNat 64 msg.val) :
    readReg3 (runStage3 wcMac61Routine.length st) 10#5 =
      readReg3 (rtlRun 4 s).arch rd ∧
    readReg3 (rtlRun 4 s).arch rd = BitVec.ofNat 64 (wcMac61 k1 k2 msg).val ∧
    (rtlRun 4 s).arch.pc = s.arch.pc + 4#64 ∧
    (runStage3 wcMac61Routine.length st).pc = st.pc + BitVec.ofNat 64 (4 * wcMac61Routine.length) := by
  have hP61lt : P61 < 2 ^ 64 := by decide
  have hk1_toNat : (BitVec.ofNat 64 k1.val).toNat = k1.val := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans k1.isLt hP61lt)
  have hk2_toNat : (BitVec.ofNat 64 k2.val).toNat = k2.val := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans k2.isLt hP61lt)
  have hmsg_toNat : (BitVec.ofNat 64 msg.val).toNat = msg.val := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans msg.isLt hP61lt)
  have hk1_lt : (BitVec.ofNat 64 k1.val).toNat < P61 := by rw [hk1_toNat]; exact k1.isLt
  have hk2_lt : (BitVec.ofNat 64 k2.val).toNat < P61 := by rw [hk2_toNat]; exact k2.isLt
  have hmsg_lt : (BitVec.ofNat 64 msg.val).toNat < P61 := by rw [hmsg_toNat]; exact msg.isLt
  have hSw := wcMac61Routine_exec_exact st _ _ _ hk1_lt hk2_lt hmsg_lt hReady ha0 ha1 ha2
  have hHw := rtl_custom0_mac61_eq_wcMac61 s pcPa rd rs1 rs2 rs3 k1 k2 msg
    hPhase hH hTr hDr hWord hRd hk1 hk2 hmsg
  have hSwTag : readReg3 (runStage3 wcMac61Routine.length st) 10#5 =
      BitVec.ofNat 64 (wcMac61 k1 k2 msg).val := by
    have hfk1 : (⟨(BitVec.ofNat 64 k1.val).toNat, hk1_lt⟩ : Fin P61) = k1 := Fin.ext hk1_toNat
    have hfk2 : (⟨(BitVec.ofNat 64 k2.val).toNat, hk2_lt⟩ : Fin P61) = k2 := Fin.ext hk2_toNat
    have hfm  : (⟨(BitVec.ofNat 64 msg.val).toNat, hmsg_lt⟩ : Fin P61) = msg := Fin.ext hmsg_toNat
    have h := hSw.2.2.2.2.2.2.1
    rwa [hfk1, hfk2, hfm] at h
  have hHwTag : readReg3 (rtlRun 4 s).arch rd = BitVec.ofNat 64 (wcMac61 k1 k2 msg).val := by
    apply BitVec.eq_of_toNat_eq
    rw [hHw.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (wcMac61 k1 k2 msg).isLt hP61lt)]
  exact ⟨hSwTag.trans hHwTag.symm, hHwTag, hHw.2.1, hSw.1⟩

/-- **Theorem 2 (`custom0_mac61_lowers_rustc_wc_mac_block`):**
    The 1-instruction `PhysProof-SoC` `pp.mac61` hardware datapath (`4` RTL cycles, `4` bytes)
    computes the exact same 64-bit tag as the live `rustc 1.100.0`-compiled 48-instruction
    `rv64_wc_mac_block` binary (`192` bytes) for ALL `k1, k2, msg : Fin P61`. -/
theorem custom0_mac61_lowers_rustc_wc_mac_block
    (regs : BitVec 5 → BitVec 64) (s : SocState) (pcPa : BitVec 64)
    (rd rs1 rs2 rs3 : BitVec 5) (k1 k2 msg : Fin P61)
    (hRa : regs 1#5 = RET_ADDR)
    (hA0 : regs 10#5 = BitVec.ofNat 64 k1.val)
    (hA1 : regs 11#5 = BitVec.ofNat 64 k2.val)
    (hA2 : regs 12#5 = BitVec.ofNat 64 msg.val)
    (hPhase : s.phase = .fetch)
    (hH : (s.arch.halted || s.arch.trapped) = false)
    (hTr : translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa)
    (hDr : inDramRange pcPa 4 = true)
    (hWord : readU32 s.arch.mem pcPa = encPpMac61 rd rs1 rs2 rs3)
    (hRd : rd ≠ 0#5)
    (hk1 : readReg3 s.arch rs1 = BitVec.ofNat 64 k1.val)
    (hk2 : readReg3 s.arch rs2 = BitVec.ofNat 64 k2.val)
    (hmsg : readReg3 s.arch rs3 = BitVec.ofNat 64 msg.val) :
    readReg3 (execCryptoFunc 48 (mkCryptoCallState rv64_wc_mac_block_words regs)) 10#5 =
      readReg3 (rtlRun 4 s).arch rd ∧
    readReg3 (rtlRun 4 s).arch rd = BitVec.ofNat 64 (wcMac61 k1 k2 msg).val ∧
    (rtlRun 4 s).arch.pc = s.arch.pc + 4#64 := by
  have hP61lt : P61 < 2 ^ 64 := by decide
  have hRustc := rustc_wc_mac_block_valid_fin regs k1 k2 msg hRa hA0 hA1 hA2
  have hHw := rtl_custom0_mac61_eq_wcMac61 s pcPa rd rs1 rs2 rs3 k1 k2 msg
    hPhase hH hTr hDr hWord hRd hk1 hk2 hmsg
  have hHwTag : readReg3 (rtlRun 4 s).arch rd = BitVec.ofNat 64 (wcMac61 k1 k2 msg).val := by
    apply BitVec.eq_of_toNat_eq
    rw [hHw.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (wcMac61 k1 k2 msg).isLt hP61lt)]
  exact ⟨hRustc.2.2.2.trans hHwTag.symm, hHwTag, hHw.2.1⟩

/-- **Theorem 3 (`custom0_mac61_full_lowering_triangle`):**
    Complete 3-tier lowering triangle over $\mathbb{F}_{2^{61}-1}$ for ALL `k1, k2, msg : Fin P61`:
    live `rustc 1.100.0` (48 insns / 192 B) ≡ hand-superoptimized `P61Rv64Mac` (21 insns / 84 B)
    ≡ 4-phase RTL `pp.mac61` custom-0 datapath (1 insn / 4 B / 4 cycles) ≡ `ItsCrypto.wcMac61`. -/
theorem custom0_mac61_full_lowering_triangle
    (regs : BitVec 5 → BitVec 64) (st : Stage3State) (s : SocState) (pcPa : BitVec 64)
    (rd rs1 rs2 rs3 : BitVec 5) (k1 k2 msg : Fin P61)
    (hRa : regs 1#5 = RET_ADDR)
    (hR0 : regs 10#5 = BitVec.ofNat 64 k1.val)
    (hR1 : regs 11#5 = BitVec.ofNat 64 k2.val)
    (hR2 : regs 12#5 = BitVec.ofNat 64 msg.val)
    (hReady : MModeRomExecReady st wcMac61Routine)
    (ha0 : readReg3 st 10#5 = BitVec.ofNat 64 k1.val)
    (ha1 : readReg3 st 11#5 = BitVec.ofNat 64 msg.val)
    (ha2 : readReg3 st 12#5 = BitVec.ofNat 64 k2.val)
    (hPhase : s.phase = .fetch)
    (hH : (s.arch.halted || s.arch.trapped) = false)
    (hTr : translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa)
    (hDr : inDramRange pcPa 4 = true)
    (hWord : readU32 s.arch.mem pcPa = encPpMac61 rd rs1 rs2 rs3)
    (hRd : rd ≠ 0#5)
    (hk1 : readReg3 s.arch rs1 = BitVec.ofNat 64 k1.val)
    (hk2 : readReg3 s.arch rs2 = BitVec.ofNat 64 k2.val)
    (hmsg : readReg3 s.arch rs3 = BitVec.ofNat 64 msg.val) :
    readReg3 (execCryptoFunc 48 (mkCryptoCallState rv64_wc_mac_block_words regs)) 10#5 =
      readReg3 (runStage3 wcMac61Routine.length st) 10#5 ∧
    readReg3 (runStage3 wcMac61Routine.length st) 10#5 =
      readReg3 (rtlRun 4 s).arch rd ∧
    readReg3 (rtlRun 4 s).arch rd = BitVec.ofNat 64 (wcMac61 k1 k2 msg).val := by
  have h1 := custom0_mac61_lowers_wcMac61Routine st s pcPa rd rs1 rs2 rs3 k1 k2 msg
    hReady ha0 ha1 ha2 hPhase hH hTr hDr hWord hRd hk1 hk2 hmsg
  have h2 := custom0_mac61_lowers_rustc_wc_mac_block regs s pcPa rd rs1 rs2 rs3 k1 k2 msg
    hRa hR0 hR1 hR2 hPhase hH hTr hDr hWord hRd hk1 hk2 hmsg
  exact ⟨h2.1.trans h1.1.symm, h1.1, h1.2.1⟩

/-- Non-vacuity witness (`CNL-20261209-F1FD` Layer 3): concrete `regs`, `Stage3State`, `SocState`,
    and non-zero `Fin P61` inputs `(k1=7, k2=13, msg=42)` simultaneously inhabit EVERY hypothesis
    of `custom0_mac61_lowers_wcMac61Routine`, `custom0_mac61_lowers_rustc_wc_mac_block`, and
    `custom0_mac61_full_lowering_triangle`, verifying identical lowered tags across all 3 tiers. -/
theorem nonvacuous_custom0_mac61_lowering_witness :
    ∃ (regs : BitVec 5 → BitVec 64) (st : Stage3State) (s : SocState) (pcPa : BitVec 64)
      (rd rs1 rs2 rs3 : BitVec 5) (k1 k2 msg : Fin P61),
      regs 1#5 = RET_ADDR ∧
      regs 10#5 = BitVec.ofNat 64 k1.val ∧
      regs 11#5 = BitVec.ofNat 64 k2.val ∧
      regs 12#5 = BitVec.ofNat 64 msg.val ∧
      MModeRomExecReady st wcMac61Routine ∧
      readReg3 st 10#5 = BitVec.ofNat 64 k1.val ∧
      readReg3 st 11#5 = BitVec.ofNat 64 msg.val ∧
      readReg3 st 12#5 = BitVec.ofNat 64 k2.val ∧
      s.phase = .fetch ∧
      (s.arch.halted || s.arch.trapped) = false ∧
      translateStage3 s.arch s.arch.pc 4 .exec = .ok pcPa ∧
      inDramRange pcPa 4 = true ∧
      readU32 s.arch.mem pcPa = encPpMac61 rd rs1 rs2 rs3 ∧
      rd ≠ 0#5 ∧
      readReg3 s.arch rs1 = BitVec.ofNat 64 k1.val ∧
      readReg3 s.arch rs2 = BitVec.ofNat 64 k2.val ∧
      readReg3 s.arch rs3 = BitVec.ofNat 64 msg.val ∧
      readReg3 (execCryptoFunc 48 (mkCryptoCallState rv64_wc_mac_block_words regs)) 10#5 =
        readReg3 (runStage3 wcMac61Routine.length st) 10#5 ∧
      readReg3 (runStage3 wcMac61Routine.length st) 10#5 =
        readReg3 (rtlRun 4 s).arch rd ∧
      readReg3 (rtlRun 4 s).arch rd = BitVec.ofNat 64 (wcMac61 k1 k2 msg).val := by
  let k1 : Fin P61 := ⟨7, by decide⟩
  let k2 : Fin P61 := ⟨13, by decide⟩
  let msg : Fin P61 := ⟨42, by decide⟩
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RET_ADDR
    else if r == 10#5 then BitVec.ofNat 64 k1.val
    else if r == 11#5 then BitVec.ofNat 64 k2.val
    else if r == 12#5 then BitVec.ofNat 64 msg.val
    else 0#64
  let swRegs : BitVec 5 → BitVec 64 := fun r =>
    if r == 10#5 then BitVec.ofNat 64 k1.val
    else if r == 11#5 then BitVec.ofNat 64 msg.val
    else if r == 12#5 then BitVec.ofNat 64 k2.val
    else 0#64
  let st : Stage3State := { mkStage3State wcMac61Routine [] [] with regs := swRegs }
  let hwWord : BitVec 32 := encPpMac61 10#5 10#5 12#5 11#5
  let sArch : Stage3State := { mkStage3State [hwWord] [] [] with regs := swRegs }
  let s : SocState := { arch := sArch, pendingArch := sArch }
  have hReady : MModeRomExecReady st wcMac61Routine := by
    refine ⟨rfl, rfl, rfl, by decide, by decide, pmpAllowsMModeRom_of_pmpOff st rfl, ?_⟩
    exact codeLoadedAt_initStage3Mem wcMac61Routine [] [] (by decide)
  have hWord : readU32 s.arch.mem MROM_BASE = hwWord := by
    have hLoad := codeLoadedAt_initStage3Mem [hwWord] [] [] (by decide) 0 hwWord rfl
    simpa [s, sArch, mkStage3State] using hLoad
  have hTr : translateStage3 s.arch s.arch.pc 4 .exec = .ok MROM_BASE := by
    have hPmpOk : pmpAllow8Range s.arch PRIV_M MROM_BASE 4 PMP_X = true := by
      unfold pmpAllow8Range pmpAllow8 pmpAllow8Raw
      simp [s, sArch, mkStage3State, pmpEntryMatch, PRIV_M]
    change (if pmpAllow8Range s.arch PRIV_M MROM_BASE 4 PMP_X then TransResult.ok MROM_BASE else TransResult.accessFault) = _
    rw [hPmpOk]
    rfl
  have hDr : inDramRange MROM_BASE 4 = true := by decide
  have hTri := custom0_mac61_full_lowering_triangle regs st s MROM_BASE 10#5 10#5 12#5 11#5 k1 k2 msg
    rfl rfl rfl rfl hReady rfl rfl rfl rfl rfl hTr hDr hWord (by decide) rfl rfl rfl
  exact ⟨regs, st, s, MROM_BASE, 10#5, 10#5, 12#5, 11#5, k1, k2, msg,
    rfl, rfl, rfl, rfl, hReady, rfl, rfl, rfl, rfl, rfl, hTr, hDr, hWord,
    by decide, rfl, rfl, rfl, hTri.1, hTri.2.1, hTri.2.2⟩

end PhysProofSystem.Custom0Lowering
