import PhysProofISA.Rv64Isa
import PhysProofISA.Sv39Mmu
import PhysProofISA.Stage3Isa
import PhysProofISA.ItsCrypto
import PhysProofISA.ConstTime
import PhysProofOS.Microkernel
import PhysProofOS.P61Rv64Mac
import PhysProofOS.RustcValidation
import PhysProofOS.RustcCryptoValidation
import PhysProofOS.SuperoptEquiv
import PhysProofOS.SuperoptCerts
import PhysProofOS.SuperoptCryptoCerts

/-!
# PhysProofOS.SuperoptRomSplice — Compositional Superopt ROM Splicing & Stage-1/2/3 Wrapper Verification

Mechanically proves compositional bare-metal RV64GC ROM splicing replacing all 5 live `rustc 1.100.0`
kernel routines with their certified branchless constant-time superoptimizations inside an executable
Stage-1/2/3 M-mode ROM wrapper:

1. **Tightened System-Frame + Locked-PMP CT Suite (`superopt_5kernel_sys_ct_suite`):**
   Upgrades all 4 unmodified `SuperoptCerts.lean` winners (`encode_pmp_napot_4k`, `syscall_authorized`,
   `syscall_required_cap`, `stage1_pmpcfg0_is_wx_locked`) plus `sv39_pte_is_valid_leaf` to full
   `LeafFuncSysCtEquiv` (`uartTx` + privileged CSR invariance + locked-PMP dynamic CT noninterference).
2. **Compositional Relocation-Free Subroutine Splicing (`exec_spliced_subroutine_refines_execRv64Func`,
   `splice_leaf_call_equiv`):**
   Proves that ANY position-independent leaf subroutine passing `checkRelocFreeLeaf` placed at ANY
   4-byte-aligned M-mode ROM offset `subBase` (any offset if it has no branch) under ANY `CtMModePmpReady` configuration (unlocked PMP, locked
   Stage-1 `STAGE1_PMPCFG0`, or locked 7-entry Stage-3 `STAGE3_PMPCFG0` with Bare or live Sv39
   `satp`) simulates `execRv64Func` with exact cycle-count fidelity, return-value identity, callee-saved
   preservation, memory invariance, `uartTx` invariance, and PMP/privileged CSR invariance.
3. **Executable Stage-1/2/3 Bare-Metal ROM Wrapper (`buildSplicedRom`, `baselineSplicedRom`,
   `superoptSplicedRom`):**
   Invokes all 5 spliced subroutines across 10 live calls (configuring `pmpaddr0..3`, self-verifying
   and hardware-locking `pmpcfg0 = STAGE1_PMPCFG0`, checking Stage-2 capabilities + `sid = 65`
   wraparound defense and Stage-3 Sv39 valid/reserved PTEs under LIVE LOCKED PMP, emitting
   `"SPLICE_OK\n"` over NS16550A UART0, and halting cleanly via `wfi`).
4. **End-to-End Compositional Observational Equivalence & Strict Compression/Speedup:**
   - `spliced_rom_equiv_baseline_obs`: bit-identical observable UART (`"SPLICE_OK\n"`), locked
     `STAGE1_PMPCFG0`, `STAGE1_PMPADDR0..3`, `halted = true`, `trapped = false`.
   - `spliced_rom_strictly_smaller_and_faster`: `109 < 138` ROM insns (`-29` insns / `-116 B` /
     `-21.0%` whole ROM, `-45.3%` spliced kernel suite `64 → 35` insns) and `129 < 164` cycles
     to `wfi` (`-35` cycles / `-21.3%` faster).

Strictly pure Lean 4 kernel: **0 `sorryAx`**, **0 `Lean.ofReduceBool` / `bv_decide` / `native_decide`**,
axioms `⊆ {propext, Classical.choice, Quot.sound}`.
-/

namespace PhysProofOS.SuperoptRomSplice

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.ConstTime
open PhysProofOS.Microkernel
open PhysProofOS.RustcValidation
open PhysProofOS.SuperoptEquiv
open PhysProofOS.SuperoptCerts

private theorem dec_ret_splice : decodeStage3 0x00008067#32 = .base (.jalr 0#5 1#5 0#12) := rfl

/-- Zero-bloat list predicate helper: proves `(w :: ws).all f = true` element-by-element so Lean's
    kernel never unfolds a 25-word list inside one giant `decide` term. -/
private theorem list_all_cons_of {α : Type} {f : α → Bool} {x : α} {xs : List α}
    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by
  simp [hx, hxs]

local macro "prove_all_decide" : tactic => `(tactic| (
  repeat (first | exact rfl | (apply list_all_cons_of; exact (by decide)))
))

/-! ### Section 1: Tightened `LeafFuncSysCtEquiv` Upgrades for All 5 Superopt Suite Kernels -/

theorem opt_encode_pmp_napot_4k_sys_ct_equiv :
    LeafFuncSysCtEquiv rv64_encode_pmp_napot_4k_words opt_encode_pmp_napot_4k_words 12 8 10#5
      (taintMaskOf [10#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  have hFrA : checkLeafAbiFrame rv64_encode_pmp_napot_4k_words = true := by
    have hEq : rv64_encode_pmp_napot_4k_words = rv64_encode_pmp_napot_4k_words.take 5 ++ [0x00008067#32] := rfl
    rw [hEq]; exact checkLeafAbiFrame_of_pure_ret _ (by decide) (by simp only [rv64_encode_pmp_napot_4k_words, List.take]; prove_all_decide)
  have hFrB : checkLeafAbiFrame opt_encode_pmp_napot_4k_words = true := by
    have hEq : opt_encode_pmp_napot_4k_words = opt_encode_pmp_napot_4k_words.take 4 ++ [0x00008067#32] := rfl
    rw [hEq]; exact checkLeafAbiFrame_of_pure_ret _ (by decide) (by simp only [opt_encode_pmp_napot_4k_words, List.take]; prove_all_decide)
  have hAbi := leafFuncAbiEquiv_of_checkLeafAbiFrame opt_encode_pmp_napot_4k_abi_equiv hFrA hFrB (fun _ h => h)
  have hEq : opt_encode_pmp_napot_4k_words = opt_encode_pmp_napot_4k_words.take 4 ++ [0x00008067#32] := rfl
  rw [hEq] at hAbi ⊢
  exact leafFuncSysCtEquiv_of_retLeaf hAbi (by decide) (mOut := taintMaskOf [10#5]) (by decide)

theorem opt_syscall_authorized_sys_ct_equiv :
    LeafFuncSysCtEquiv rv64_syscall_authorized_words opt_syscall_authorized_words 16 8 10#5
      (taintMaskOf [10#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ ∃ caps : BitVec 8, regs 10#5 = caps.zeroExtend 64) := by
  have hFrA : checkLeafAbiFrame rv64_syscall_authorized_words = true := by
    have hEq : rv64_syscall_authorized_words = rv64_syscall_authorized_words.take 11 ++ [0x00008067#32] := rfl
    rw [hEq]; exact checkLeafAbiFrame_of_pure_ret _ (by decide) (by simp only [rv64_syscall_authorized_words, List.take]; prove_all_decide)
  have hFrB : checkLeafAbiFrame opt_syscall_authorized_words = true := by
    have hEq : opt_syscall_authorized_words = opt_syscall_authorized_words.take 4 ++ [0x00008067#32] := rfl
    rw [hEq]; exact checkLeafAbiFrame_of_pure_ret _ (by decide) (by simp only [opt_syscall_authorized_words, List.take]; prove_all_decide)
  have hAbi := leafFuncAbiEquiv_of_checkLeafAbiFrame opt_syscall_authorized_abi_equiv hFrA hFrB (fun _ h => h.1)
  have hEq : opt_syscall_authorized_words = opt_syscall_authorized_words.take 4 ++ [0x00008067#32] := rfl
  rw [hEq] at hAbi ⊢
  exact leafFuncSysCtEquiv_of_retLeaf hAbi (by decide) (mOut := taintMaskOf [10#5]) (by decide)

theorem opt_syscall_required_cap_sys_ct_equiv :
    LeafFuncSysCtEquiv rv64_syscall_required_cap_words opt_syscall_required_cap_words 16 10 10#5
      (taintMaskOf [10#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  have hFrA : checkLeafAbiFrame rv64_syscall_required_cap_words = true := by
    have hEq : rv64_syscall_required_cap_words = rv64_syscall_required_cap_words.take 8 ++ [0x00008067#32] := rfl
    rw [hEq]; exact checkLeafAbiFrame_of_pure_ret _ (by decide) (by simp only [rv64_syscall_required_cap_words, List.take]; prove_all_decide)
  have hFrB : checkLeafAbiFrame opt_syscall_required_cap_words = true := by
    have hEq : opt_syscall_required_cap_words = opt_syscall_required_cap_words.take 6 ++ [0x00008067#32] := rfl
    rw [hEq]; exact checkLeafAbiFrame_of_pure_ret _ (by decide) (by simp only [opt_syscall_required_cap_words, List.take]; prove_all_decide)
  have hAbi := leafFuncAbiEquiv_of_checkLeafAbiFrame opt_syscall_required_cap_abi_equiv hFrA hFrB (fun _ h => h)
  have hEq : opt_syscall_required_cap_words = opt_syscall_required_cap_words.take 6 ++ [0x00008067#32] := rfl
  rw [hEq] at hAbi ⊢
  exact leafFuncSysCtEquiv_of_retLeaf hAbi (by decide) (mOut := taintMaskOf [10#5, 11#5, 12#5]) (by decide)

theorem opt_stage1_pmpcfg0_is_wx_locked_sys_ct_equiv :
    LeafFuncSysCtEquiv rv64_stage1_pmpcfg0_is_wx_locked_words opt_stage1_pmpcfg0_is_wx_locked_words 32 16 10#5
      (taintMaskOf [10#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  have hFrA : checkLeafAbiFrame rv64_stage1_pmpcfg0_is_wx_locked_words = true := by
    have h1 : (rv64_stage1_pmpcfg0_is_wx_locked_words.take 12).all isPureStraightLineAbiInstr = true := by decide
    have h2 : ((rv64_stage1_pmpcfg0_is_wx_locked_words.drop 12).take 12).all isPureStraightLineAbiInstr = true := by decide
    have hEq : rv64_stage1_pmpcfg0_is_wx_locked_words =
        (rv64_stage1_pmpcfg0_is_wx_locked_words.take 12 ++
         (rv64_stage1_pmpcfg0_is_wx_locked_words.drop 12).take 12) ++ [0x00008067#32] := rfl
    rw [hEq]; exact checkLeafAbiFrame_of_pure_ret _ (by decide) (by rw [List.all_append, h1, h2]; rfl)
  have hFrB : checkLeafAbiFrame opt_stage1_pmpcfg0_is_wx_locked_words = true := by
    have h1 : (opt_stage1_pmpcfg0_is_wx_locked_words.take 11).all isPureStraightLineAbiInstr = true := by decide
    have hEq : opt_stage1_pmpcfg0_is_wx_locked_words = opt_stage1_pmpcfg0_is_wx_locked_words.take 11 ++ [0x00008067#32] := rfl
    rw [hEq]; exact checkLeafAbiFrame_of_pure_ret _ (by decide) h1
  have hAbi := leafFuncAbiEquiv_of_checkLeafAbiFrame opt_stage1_pmpcfg0_is_wx_locked_abi_equiv hFrA hFrB (fun _ h => h)
  have hEq : opt_stage1_pmpcfg0_is_wx_locked_words = opt_stage1_pmpcfg0_is_wx_locked_words.take 11 ++ [0x00008067#32] := rfl
  rw [hEq] at hAbi ⊢
  exact leafFuncSysCtEquiv_of_retLeaf hAbi (by decide) (mOut := taintMaskOf [10#5, 11#5, 12#5]) (by decide)

/-- Combined 5-kernel tightened system-frame + locked-PMP CT equivalence suite (64 → 35 insns, -45.3%). -/
theorem superopt_5kernel_sys_ct_suite :
    LeafFuncSysCtEquiv rv64_encode_pmp_napot_4k_words opt_encode_pmp_napot_4k_words 12 8 10#5
      (taintMaskOf [10#5]) (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncSysCtEquiv rv64_syscall_authorized_words opt_syscall_authorized_words 16 8 10#5
      (taintMaskOf [10#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ ∃ caps : BitVec 8, regs 10#5 = caps.zeroExtend 64) ∧
    LeafFuncSysCtEquiv rv64_syscall_required_cap_words opt_syscall_required_cap_words 16 10 10#5
      (taintMaskOf [10#5]) (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncSysCtEquiv rv64_stage1_pmpcfg0_is_wx_locked_words opt_stage1_pmpcfg0_is_wx_locked_words 32 16 10#5
      (taintMaskOf [10#5]) (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncSysCtEquiv rv64_sv39_pte_is_valid_leaf_words sv39_pte_is_valid_leaf_branchless_words 16 8 10#5
      (taintMaskOf [10#5]) (fun regs => regs 1#5 = RustcValidation.RET_ADDR) :=
  ⟨opt_encode_pmp_napot_4k_sys_ct_equiv,
   opt_syscall_authorized_sys_ct_equiv,
   opt_syscall_required_cap_sys_ct_equiv,
   opt_stage1_pmpcfg0_is_wx_locked_sys_ct_equiv,
   sv39_pte_leaf_branchless_sys_ct_equiv⟩

/-! ### Section 2: Compositional Relocation-Free Subroutine Splicing Theory -/

/-- Pure position-independent register ALU/M/W instruction: zero `auipc`, zero `ra` (`x1`)
    source read, zero callee-saved destination write, zero memory/CSR side effects. -/
def isRelocFreeAluInstr (w : BitVec 32) : Bool :=
  match decodeStage3 w with
  | .base (.lui rd _) => !isCalleeSavedReg rd
  | .base (.addi rd rs1 _) | .base (.slti rd rs1 _) | .base (.sltiu rd rs1 _)
  | .base (.xori rd rs1 _) | .base (.ori rd rs1 _) | .base (.andi rd rs1 _)
  | .base (.slli rd rs1 _) | .base (.srli rd rs1 _) | .base (.srai rd rs1 _)
  | .addiw rd rs1 _ | .slliw rd rs1 _ | .srliw rd rs1 _ | .sraiw rd rs1 _ =>
    !isCalleeSavedReg rd && rs1 != 1#5
  | .base (.add rd rs1 rs2) | .base (.sub rd rs1 rs2) | .base (.sll rd rs1 rs2)
  | .base (.slt rd rs1 rs2) | .base (.sltu rd rs1 rs2) | .base (.xor rd rs1 rs2)
  | .base (.srl rd rs1 rs2) | .base (.sra rd rs1 rs2) | .base (.or rd rs1 rs2)
  | .base (.and rd rs1 rs2)
  | .mul rd rs1 rs2 | .mulhu rd rs1 rs2
  | .addw rd rs1 rs2 | .subw rd rs1 rs2 | .sllw rd rs1 rs2 | .srlw rd rs1 rs2 | .sraw rd rs1 rs2 =>
    !isCalleeSavedReg rd && rs1 != 1#5 && rs2 != 1#5
  | _ => false

/-- Relocation-free leaf instruction: `ret` (`0x00008067`), `isRelocFreeAluInstr`, or a PC-relative
    conditional branch whose source operands are not `ra` (`x1`). -/
def isRelocFreeLeafInstr (w : BitVec 32) : Bool :=
  if w == 0x00008067#32 then true
  else if isRelocFreeAluInstr w then true
  else
    match decodeStage3 w with
    | .base (.beq rs1 rs2 _) | .base (.bne rs1 rs2 _)
    | .base (.blt rs1 rs2 _) | .base (.bge rs1 rs2 _)
    | .base (.bltu rs1 rs2 _) | .base (.bgeu rs1 rs2 _) =>
      rs1 != 1#5 && rs2 != 1#5
    | _ => false

private def relocFreeTargetOk (wordsLen idx : Nat) (w : BitVec 32) : Bool :=
  if !isRelocFreeLeafInstr w then false
  else if idx + 1 == wordsLen && w != 0x00008067#32 then false
  else
    match decodeStage3 w with
    | .base (.beq _ _ off) | .base (.bne _ _ off)
    | .base (.blt _ _ off) | .base (.bge _ _ off)
    | .base (.bltu _ _ off) | .base (.bgeu _ _ off) =>
      let cur : BitVec 64 := MROM_BASE + BitVec.ofNat 64 (4 * idx)
      let tgt : BitVec 64 := cur + off.signExtend 64
      MROM_BASE <= tgt && tgt < MROM_BASE + BitVec.ofNat 64 (4 * wordsLen) &&
      ((tgt - MROM_BASE).toNat % 4 == 0)
    | _ => true

/-- Reflective checker certifying that a leaf subroutine `words` can be spliced at ANY 4-byte-aligned
    M-mode ROM offset `subBase` (under unlocked OR locked PMP!) while remaining bit-for-bit simulated
    by standalone `execRv64Func` at `MROM_BASE`. -/
def checkRelocFreeLeaf (words : List (BitVec 32)) : Bool :=
  (0 < words.length) && (4 * words.length <= 0x0F00) &&
  (List.range words.length).all fun i =>
    match words[i]? with
    | none => false
    | some w => relocFreeTargetOk words.length i w

/-- True when `words` holds only relocation-free ALU instructions and `ret`. Such a subroutine never
    jumps to an address computed from its own load address, so it runs at any load address. -/
def isBranchFreeLeaf (words : List (BitVec 32)) : Bool :=
  words.all fun w => isRelocFreeAluInstr w || w == 0x00008067#32

theorem isBranchFreeLeaf_of_pure_ret (pre : List (BitVec 32))
    (hPre : pre.all isRelocFreeAluInstr = true) :
    isBranchFreeLeaf (pre ++ [0x00008067#32]) = true := by
  unfold isBranchFreeLeaf
  rw [List.all_append, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun w hw => ?_, by simp⟩
  rw [List.all_eq_true.mp hPre w hw, Bool.true_or]

/-- Zero-bloat constructor for `checkRelocFreeLeaf (pre ++ [0x00008067#32])`. -/
theorem checkRelocFreeLeaf_of_pure_ret (pre : List (BitVec 32))
    (hLen : 4 * (pre.length + 1) ≤ 0x0F00)
    (hPre : pre.all isRelocFreeAluInstr = true) :
    checkRelocFreeLeaf (pre ++ [0x00008067#32]) = true := by
  unfold checkRelocFreeLeaf
  simp only [List.length_append, List.length_singleton, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨by omega, hLen⟩, ?_⟩
  rw [List.all_eq_true]
  intro i hi
  have hiLt : i < pre.length + 1 := List.mem_range.mp hi
  by_cases hLast : i = pre.length
  · subst hLast
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    unfold relocFreeTargetOk isRelocFreeLeafInstr
    simp [dec_ret_splice]
  · have hiPre : i < pre.length := by omega
    rw [List.getElem?_append_left hiPre]
    cases hw : pre[i]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hw) (by omega)
    | some w =>
      have hAluW : isRelocFreeAluInstr w = true := (List.all_eq_true.mp hPre) w (List.mem_of_getElem? hw)
      have hLeaf : isRelocFreeLeafInstr w = true := by
        unfold isRelocFreeLeafInstr
        by_cases hR : (w == 0x00008067#32) = true <;> simp [hR, hAluW]
      unfold relocFreeTargetOk
      have hNeLast : (i + 1 == pre.length + 1) = false := beq_false_of_ne (by omega)
      simp only [hLeaf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNeLast, Bool.false_and]
      unfold isRelocFreeAluInstr at hAluW
      cases hdec : decodeStage3 w with
      | base b =>
        rw [hdec] at hAluW
        cases b with
        | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ => cases hAluW
        | _ => rfl
      | _ => rfl

/-- Execute `stepStage3` until reaching return address `retAddr` (or halting/trapping), bounded by `fuel`. -/
def execUntilRet (retAddr : BitVec 64) : Nat → Stage3State → Stage3State
  | 0, st => st
  | fuel + 1, st =>
    if st.pc == retAddr || st.halted || st.trapped then st
    else execUntilRet retAddr fuel (stepStage3 st)

/-- Exact number of `stepStage3` cycles taken by `execUntilRet retAddr fuel st`. -/
def stepsToRet (retAddr : BitVec 64) : Nat → Stage3State → Nat
  | 0, _ => 0
  | fuel + 1, st =>
    if st.pc == retAddr || st.halted || st.trapped then 0
    else 1 + stepsToRet retAddr fuel (stepStage3 st)

theorem runStage3_stepsToRet_eq_execUntilRet (retAddr : BitVec 64) (fuel : Nat) (st : Stage3State) :
    runStage3 (stepsToRet retAddr fuel st) st = execUntilRet retAddr fuel st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ k ih =>
    unfold stepsToRet execUntilRet
    split
    · rfl
    · rw [runStage3_add 1]
      exact ih (stepStage3 st)

/-- Simulation relation pairing a live spliced execution at `subBase` (returning to `retAddr`,
    with arbitrary `CtMModePmpReady` locked/unlocked PMP and arbitrary `satp`) against its
    standalone reference execution `execRv64Func` at `MROM_BASE` (returning to `RET_ADDR`). -/
structure SubSimRel (subBase retAddr : BitVec 64) (prog : List (BitVec 32))
    (st0 live ref : Stage3State) : Prop where
  lPriv   : live.privMode = PRIV_M
  lHalted : live.halted = false
  lTrap   : live.trapped = false
  rPriv   : ref.privMode = PRIV_M
  rHalted : ref.halted = false
  rTrap   : ref.trapped = false
  rPmpOff : ref.pmpcfg0 = 0#64
  lMem    : live.mem = st0.mem
  rMem    : ref.mem = initStage3Mem prog [] []
  sysFr   : SysFramePreserved st0 live
  pmpEq   : PmpRegsEq live st0
  cycEq   : live.mcycle = st0.mcycle + ref.mcycle
  csEq    : ∀ r : BitVec 5, isCalleeSavedReg r = true → r ≠ 1#5 → readReg3 live r = readReg3 st0 r
  regsEq  : ∀ r : BitVec 5, r ≠ 1#5 → readReg3 live r = readReg3 ref r
  lRa     : readReg3 live 1#5 = retAddr
  rRa     : readReg3 ref 1#5 = RustcValidation.RET_ADDR
  pcRel   : (ref.pc = RustcValidation.RET_ADDR ∧ live.pc = retAddr) ∨
            (∃ idx < prog.length,
              ref.pc = MROM_BASE + BitVec.ofNat 64 (4 * idx) ∧
              live.pc = subBase + BitVec.ofNat 64 (4 * idx))
  lMst    : live.mstatus = st0.mstatus

private theorem of_not_bool {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

private theorem ne_ra_of_bne_true {r : BitVec 5} (h : (r != 1#5) = true) : r ≠ 1#5 := by
  intro heq; subst heq; cases h

private def regKnown (known : BitVec 32) (r : BitVec 5) : Bool :=
  r == 0#5 || known.getLsbD r.toNat

private def setKnownMask (known : BitVec 32) (rd : BitVec 5) : BitVec 32 :=
  if rd == 0#5 then known else known ||| (1#32 <<< rd.toNat)

private theorem regKnown_setKnownMask (known : BitVec 32) (rd r : BitVec 5)
    (h : regKnown (setKnownMask known rd) r = true) :
    r = 0#5 ∨ r = rd ∨ regKnown known r = true := by
  by_cases hr0 : r = 0#5
  · exact Or.inl hr0
  · have hr0f : (r == 0#5) = false := beq_false_of_ne hr0
    by_cases hrd0 : rd = 0#5
    · subst hrd0
      unfold regKnown setKnownMask at h
      simp only [hr0f, beq_self_eq_true, Bool.false_or, ↓reduceIte] at h
      exact Or.inr (Or.inr (by unfold regKnown; simp [h]))
    · have hrd0f : (rd == 0#5) = false := beq_false_of_ne hrd0
      unfold regKnown setKnownMask at h
      simp only [hr0f, hrd0f, Bool.false_or, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_or] at h
      rcases Bool.or_eq_true_iff.mp h with h1 | h2
      · exact Or.inr (Or.inr (by unfold regKnown; simp [h1]))
      · have hrLt : r.toNat < 32 := r.isLt
        rw [BitVec.getLsbD_shiftLeft] at h2
        simp only [hrLt, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
                   decide_eq_false_iff_not] at h2
        have hGe : rd.toNat ≤ r.toNat := Nat.le_of_not_lt h2.1
        by_cases hEq : r.toNat = rd.toNat
        · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq hEq))
        · exfalso
          have hPos : 1 ≤ r.toNat - rd.toNat := by omega
          have hbit := h2.2
          rw [BitVec.getLsbD_ofNat] at hbit
          simp only [Bool.and_eq_true, Nat.testBit, Nat.shiftRight_eq_div_pow] at hbit
          have hpow : 2 ≤ 2 ^ (r.toNat - rd.toNat) := by
            simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hPos
          have hdiv : 1 / 2 ^ (r.toNat - rd.toNat) = 0 := Nat.div_eq_of_lt (by omega)
          rw [hdiv] at hbit
          exact Bool.false_ne_true hbit.2

private def checkAluKnown (known : BitVec 32) (w : BitVec 32) : Option (BitVec 32) :=
  match decodeStage3 w with
  | .mul rd rs1 rs2 | .mulhu rd rs1 rs2
  | .addw rd rs1 rs2 | .subw rd rs1 rs2 | .sllw rd rs1 rs2 | .srlw rd rs1 rs2 | .sraw rd rs1 rs2 =>
    if regKnown known rs1 && regKnown known rs2 then some (setKnownMask known rd) else none
  | .addiw rd rs1 _ | .slliw rd rs1 _ | .srliw rd rs1 _ | .sraiw rd rs1 _ =>
    if regKnown known rs1 then some (setKnownMask known rd) else none
  | .base (.lui rd _) =>
    some (setKnownMask known rd)
  | .base (.addi rd rs1 _) | .base (.slti rd rs1 _) | .base (.sltiu rd rs1 _)
  | .base (.xori rd rs1 _) | .base (.ori rd rs1 _) | .base (.andi rd rs1 _)
  | .base (.slli rd rs1 _) | .base (.srli rd rs1 _) | .base (.srai rd rs1 _) =>
    if regKnown known rs1 then some (setKnownMask known rd) else none
  | .base (.add rd rs1 rs2) | .base (.sub rd rs1 rs2) | .base (.sll rd rs1 rs2)
  | .base (.slt rd rs1 rs2) | .base (.sltu rd rs1 rs2) | .base (.xor rd rs1 rs2)
  | .base (.srl rd rs1 rs2) | .base (.sra rd rs1 rs2) | .base (.or rd rs1 rs2)
  | .base (.and rd rs1 rs2) =>
    if regKnown known rs1 && regKnown known rs2 then some (setKnownMask known rd) else none
  | _ => none

private def checkBlockAluKnown (known : BitVec 32) : List (BitVec 32) → Option (BitVec 32)
  | [] => some known
  | w :: rest =>
    match checkAluKnown known w with
    | some k' => checkBlockAluKnown k' rest
    | none => none

private theorem checkBlockAluKnown_append {xs ys : List (BitVec 32)} {k0 k1 k2 : BitVec 32}
    (hx : checkBlockAluKnown k0 xs = some k1) (hy : checkBlockAluKnown k1 ys = some k2) :
    checkBlockAluKnown k0 (xs ++ ys) = some k2 := by
  induction xs generalizing k0 with
  | nil => simp only [checkBlockAluKnown, Option.some.injEq] at hx; subst hx; exact hy
  | cons w rest ih =>
    simp only [checkBlockAluKnown] at hx
    cases hc : checkAluKnown k0 w with
    | none => rw [hc] at hx; cases hx
    | some km => rw [hc] at hx; simp only [List.cons_append, checkBlockAluKnown, hc]; exact ih hx

private def getRegList (rs : List (BitVec 64)) (r : BitVec 5) : BitVec 64 :=
  if r == 0#5 then 0#64 else rs.getD r.toNat 0#64

private def setRegList (rs : List (BitVec 64)) (rd : BitVec 5) (v : BitVec 64) : List (BitVec 64) :=
  if rd == 0#5 then rs else rs.set rd.toNat v

private theorem setRegList_len (rs : List (BitVec 64)) (rd : BitVec 5) (v : BitVec 64) :
    (setRegList rs rd v).length = rs.length := by
  unfold setRegList; split <;> simp

private theorem getRegList_setRegList (rs : List (BitVec 64)) (hlen : rs.length = 32)
    (rd r : BitVec 5) (v : BitVec 64) :
    getRegList (setRegList rs rd v) r =
      if r == 0#5 then 0#64 else if r == rd then v else getRegList rs r := by
  unfold getRegList setRegList
  by_cases hr0 : (r == 0#5) = true
  · simp only [hr0, ↓reduceIte]
  · have hr0f : (r == 0#5) = false := Bool.eq_false_iff.mpr hr0
    by_cases hrd0 : (rd == 0#5) = true
    · have heq : rd = 0#5 := beq_iff_eq.mp hrd0
      subst heq; simp only [hr0f, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    · have hrd0f : (rd == 0#5) = false := Bool.eq_false_iff.mpr hrd0
      simp only [hr0f, hrd0f, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_set]
      by_cases hrr : r = rd
      · subst hrr
        have hlt : r.toNat < rs.length := by rw [hlen]; exact r.isLt
        simp only [beq_self_eq_true, hlt, ↓reduceIte, Option.getD_some]
      · have hne : rd.toNat ≠ r.toNat := fun h => hrr (BitVec.eq_of_toNat_eq h.symm)
        simp only [beq_false_of_ne hrr, hne, Bool.false_eq_true, ↓reduceIte]

private def evalAluList (ws : List (BitVec 32)) (rs : List (BitVec 64)) : List (BitVec 64) :=
  match ws with
  | [] => rs
  | w :: rest =>
    match evalCtAluStep { regs := getRegList rs } (decodeStage3 w) with
    | some (rd, v) => evalAluList rest (setRegList rs rd v)
    | none => rs

private theorem evalAluList_append (xs ys : List (BitVec 32)) (k0 k1 : BitVec 32) (rs : List (BitVec 64))
    (hKn : checkBlockAluKnown k0 xs = some k1) :
    evalAluList (xs ++ ys) rs = evalAluList ys (evalAluList xs rs) := by
  induction xs generalizing k0 rs with
  | nil => rfl
  | cons w rest ih =>
    simp only [checkBlockAluKnown] at hKn
    cases hc : checkAluKnown k0 w with
    | none => rw [hc] at hKn; cases hKn
    | some km =>
      rw [hc] at hKn
      have hEvSome : ∃ rd v, evalCtAluStep { regs := getRegList rs } (decodeStage3 w) = some (rd, v) := by
        unfold checkAluKnown at hc; unfold evalCtAluStep
        generalize decodeStage3 w = ins at hc ⊢
        cases ins with
        | mul _ _ _ | mulhu _ _ _
        | addw _ _ _ | subw _ _ _ | sllw _ _ _ | srlw _ _ _ | sraw _ _ _
        | addiw _ _ _ | slliw _ _ _ | srliw _ _ _ | sraiw _ _ _ => exact ⟨_, _, rfl⟩
        | mulDiv _ _ _ _ | divu _ _ _ | remu _ _ _ | sfenceVma _ _ | fence | sret => cases hc
        | base b =>
          cases b <;> first | exact ⟨_, _, rfl⟩ | cases hc
      rcases hEvSome with ⟨rd, v, hEv⟩
      simp only [List.cons_append, evalAluList, hEv]
      exact ih km (setRegList rs rd v) hKn

private theorem evalCtAluStep_known_eq (known known' : BitVec 32) (w : BitVec 32)
    (live ref : Stage3State)
    (hAlu : isRelocFreeAluInstr w = true)
    (hKn : checkAluKnown known w = some known')
    (hRegs : ∀ r : BitVec 5, regKnown known r = true → readReg3 live r = readReg3 ref r) :
    ∃ rd v, isCalleeSavedReg rd = false ∧ rd ≠ 1#5 ∧
      known' = setKnownMask known rd ∧
      evalCtAluStep live (decodeStage3 w) = some (rd, v) ∧
      evalCtAluStep ref (decodeStage3 w) = some (rd, v) := by
  have hNotRa : ∀ rd, isCalleeSavedReg rd = false → rd ≠ 1#5 := fun rd h heq => by
    subst heq; cases h
  unfold isRelocFreeAluInstr at hAlu
  unfold checkAluKnown at hKn
  unfold evalCtAluStep
  generalize decodeStage3 w = ins at hAlu hKn ⊢
  clear w
  cases ins with
  | mul rd rs1 rs2 | mulhu rd rs1 rs2
  | addw rd rs1 rs2 | subw rd rs1 rs2 | sllw rd rs1 rs2 | srlw rd rs1 rs2 | sraw rd rs1 rs2 =>
    dsimp only at hAlu hKn ⊢
    have hcs := of_not_bool (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hAlu).1).1
    cases h1 : regKnown known rs1 <;> cases h2 : regKnown known rs2
    · rw [h1, h2] at hKn; cases hKn
    · rw [h1, h2] at hKn; cases hKn
    · rw [h1, h2] at hKn; cases hKn
    · rw [h1, h2] at hKn; cases hKn
      refine ⟨rd, _, hcs, hNotRa rd hcs, rfl, rfl, ?_⟩
      rw [hRegs rs1 h1, hRegs rs2 h2]
  | addiw rd rs1 _ | slliw rd rs1 _ | srliw rd rs1 _ | sraiw rd rs1 _ =>
    dsimp only at hAlu hKn ⊢
    have hcs := of_not_bool (Bool.and_eq_true_iff.mp hAlu).1
    cases h1 : regKnown known rs1
    · rw [h1] at hKn; cases hKn
    · rw [h1] at hKn; cases hKn
      refine ⟨rd, _, hcs, hNotRa rd hcs, rfl, rfl, ?_⟩
      rw [hRegs rs1 h1]
  | mulDiv _ _ _ _ | divu _ _ _ | remu _ _ _ | sfenceVma _ _ | fence | sret => dsimp only at hAlu; cases hAlu
  | base b =>
    cases b with
    | lui rd _ =>
      dsimp only at hAlu hKn ⊢; cases hKn
      have hcs := of_not_bool hAlu
      exact ⟨rd, _, hcs, hNotRa rd hcs, rfl, rfl, rfl⟩
    | addi rd rs1 _ | slti rd rs1 _ | sltiu rd rs1 _ | xori rd rs1 _ | ori rd rs1 _ | andi rd rs1 _
    | slli rd rs1 _ | srli rd rs1 _ | srai rd rs1 _ =>
      dsimp only at hAlu hKn ⊢
      have hcs := of_not_bool (Bool.and_eq_true_iff.mp hAlu).1
      cases h1 : regKnown known rs1
      · rw [h1] at hKn; cases hKn
      · rw [h1] at hKn; cases hKn
        refine ⟨rd, _, hcs, hNotRa rd hcs, rfl, rfl, ?_⟩
        rw [hRegs rs1 h1]
    | add rd rs1 rs2 | sub rd rs1 rs2 | sll rd rs1 rs2 | slt rd rs1 rs2 | sltu rd rs1 rs2
    | xor rd rs1 rs2 | srl rd rs1 rs2 | sra rd rs1 rs2 | or rd rs1 rs2 | and rd rs1 rs2 =>
      dsimp only at hAlu hKn ⊢
      have hcs := of_not_bool (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hAlu).1).1
      cases h1 : regKnown known rs1 <;> cases h2 : regKnown known rs2
      · rw [h1, h2] at hKn; cases hKn
      · rw [h1, h2] at hKn; cases hKn
      · rw [h1, h2] at hKn; cases hKn
      · rw [h1, h2] at hKn; cases hKn
        refine ⟨rd, _, hcs, hNotRa rd hcs, rfl, rfl, ?_⟩
        rw [hRegs rs1 h1, hRegs rs2 h2]
    | _ => dsimp only at hAlu; cases hAlu

private theorem regKnown_allExceptRa (r : BitVec 5) (hne : r ≠ 1#5) :
    regKnown 0xFFFFFFFD#32 r = true := by
  revert r hne; decide

private theorem evalCtAluStep_relocFree_eq (w : BitVec 32) (live ref : Stage3State)
    (hAlu : isRelocFreeAluInstr w = true)
    (hRegs : ∀ r : BitVec 5, r ≠ 1#5 → readReg3 live r = readReg3 ref r) :
    ∃ rd v, isCalleeSavedReg rd = false ∧ rd ≠ 1#5 ∧
      evalCtAluStep live (decodeStage3 w) = some (rd, v) ∧
      evalCtAluStep ref (decodeStage3 w) = some (rd, v) := by
  have hKn : ∃ k', checkAluKnown 0xFFFFFFFD#32 w = some k' := by
    have hA := hAlu
    unfold isRelocFreeAluInstr at hA; unfold checkAluKnown
    generalize decodeStage3 w = ins at hA ⊢
    cases ins with
    | mul rd rs1 rs2 | mulhu rd rs1 rs2
    | addw rd rs1 rs2 | subw rd rs1 rs2 | sllw rd rs1 rs2 | srlw rd rs1 rs2 | sraw rd rs1 rs2 =>
      dsimp only at hA ⊢
      have h1 := regKnown_allExceptRa rs1 (ne_ra_of_bne_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hA).1).2)
      have h2 := regKnown_allExceptRa rs2 (ne_ra_of_bne_true (Bool.and_eq_true_iff.mp hA).2)
      rw [h1, h2]; exact ⟨_, rfl⟩
    | addiw rd rs1 _ | slliw rd rs1 _ | srliw rd rs1 _ | sraiw rd rs1 _ =>
      dsimp only at hA ⊢
      have h1 := regKnown_allExceptRa rs1 (ne_ra_of_bne_true (Bool.and_eq_true_iff.mp hA).2)
      rw [h1]; exact ⟨_, rfl⟩
    | mulDiv _ _ _ _ | divu _ _ _ | remu _ _ _ | sfenceVma _ _ | fence | sret => dsimp only at hA; cases hA
    | base b =>
      cases b with
      | lui _ _ => exact ⟨_, rfl⟩
      | addi _ rs1 _ | slti _ rs1 _ | sltiu _ rs1 _ | xori _ rs1 _ | ori _ rs1 _ | andi _ rs1 _
      | slli _ rs1 _ | srli _ rs1 _ | srai _ rs1 _ =>
        dsimp only at hA ⊢
        have h1 := regKnown_allExceptRa rs1 (ne_ra_of_bne_true (Bool.and_eq_true_iff.mp hA).2)
        rw [h1]; exact ⟨_, rfl⟩
      | add _ rs1 rs2 | sub _ rs1 rs2 | sll _ rs1 rs2 | slt _ rs1 rs2 | sltu _ rs1 rs2
      | xor _ rs1 rs2 | srl _ rs1 rs2 | sra _ rs1 rs2 | or _ rs1 rs2 | and _ rs1 rs2 =>
        dsimp only at hA ⊢
        have h1 := regKnown_allExceptRa rs1 (ne_ra_of_bne_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hA).1).2)
        have h2 := regKnown_allExceptRa rs2 (ne_ra_of_bne_true (Bool.and_eq_true_iff.mp hA).2)
        rw [h1, h2]; exact ⟨_, rfl⟩
      | _ => dsimp only at hA; cases hA
  rcases hKn with ⟨k', hk'⟩
  have hRegsK : ∀ r : BitVec 5, regKnown 0xFFFFFFFD#32 r = true → readReg3 live r = readReg3 ref r := by
    intro r hr
    by_cases h1 : r = 1#5
    · subst h1; cases hr
    · exact hRegs r h1
  rcases evalCtAluStep_known_eq 0xFFFFFFFD#32 k' w live ref hAlu hk' hRegsK with ⟨rd, v, hcs, hne, _, hL, hR⟩
  exact ⟨rd, v, hcs, hne, hL, hR⟩

private theorem and_not_one_of_aligned {a : BitVec 64} (h : jumpMisaligned a = false) :
    a &&& ~~~1#64 = a := by
  rw [jumpMisaligned, bne_eq_false_iff_eq] at h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  by_cases h0 : i = 0
  · subst h0
    have hBit := congrArg (fun x => BitVec.getLsbD x 0) h
    simp only [BitVec.getLsbD_and, show (3#64).getLsbD 0 = true from rfl,
      show (0#64).getLsbD 0 = false from rfl, Bool.and_true] at hBit
    rw [hBit]; rfl
  · have h1 : ∀ k : Fin 64, k.val ≠ 0 → (1#64).getLsbD k.val = false := by decide
    rw [h1 ⟨i, hi⟩ h0]; simp

private theorem ite_take_aligned {α : Type} (take mis : Bool) (x y : α)
    (h : take = true → mis = false) : (if (take && mis) = true then x else y) = y := by
  cases take
  · rfl
  · rw [h rfl]; rfl

private theorem mrom_word_aligned (k : Nat) :
    jumpMisaligned (MROM_BASE + BitVec.ofNat 64 (4 * k)) = false := by
  rw [jumpMisaligned_eq_false_iff]
  simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem stepStage3_mmode_ret_pmpAllow (st : Stage3State) (w : BitVec 32) (retAddr : BitVec 64)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : ∀ a : BitVec 64, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true)
    (hW : readU32 st.mem st.pc = w) (hDec : decodeStage3 w = .base (.jalr 0#5 1#5 0#12))
    (hRa : readReg3 st 1#5 = retAddr) (hAl : jumpMisaligned retAddr = false) :
    stepStage3 st = { st with mcycle := st.mcycle + 1, pc := retAddr } := by
  have ⟨hb, ht, hd⟩ := stepStage3_fetch_mmode_pmpAllow st hPriv hLo hHi hPmp
  have hc : st.stopped = false := hH
  unfold stepStage3
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, ht, hd, Bool.not_true, hW, hDec]
  have hTgt : (readReg3 { st with mcycle := st.mcycle + 1 } 1#5 + (0#12).signExtend 64) &&& ~~~1#64 = retAddr := by
    have hr1 : readReg3 { st with mcycle := st.mcycle + 1 } 1#5 = retAddr := hRa
    have hz : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
    rw [hr1, hz, BitVec.add_zero, and_not_one_of_aligned hAl]
  rw [hTgt, hAl]; rfl

private def evalRelocBranch (st : Stage3State) (ins : Stage3Instr) : Option (Bool × BitVec 13) :=
  match ins with
  | .base (.beq rs1 rs2 off)  => some (readReg3 st rs1 == readReg3 st rs2, off)
  | .base (.bne rs1 rs2 off)  => some (readReg3 st rs1 != readReg3 st rs2, off)
  | .base (.blt rs1 rs2 off)  => some (BitVec.slt (readReg3 st rs1) (readReg3 st rs2), off)
  | .base (.bge rs1 rs2 off)  => some (!BitVec.slt (readReg3 st rs1) (readReg3 st rs2), off)
  | .base (.bltu rs1 rs2 off) => some (BitVec.ult (readReg3 st rs1) (readReg3 st rs2), off)
  | .base (.bgeu rs1 rs2 off) => some (!BitVec.ult (readReg3 st rs1) (readReg3 st rs2), off)
  | _ => none

private theorem stepStage3_mmode_branch_pmpAllow (st : Stage3State) (w : BitVec 32)
    (take : Bool) (off : BitVec 13)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : ∀ a : BitVec 64, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true)
    (hW : readU32 st.mem st.pc = w)
    (hEv : evalRelocBranch st (decodeStage3 w) = some (take, off))
    (hAl : take = true → jumpMisaligned (st.pc + off.signExtend 64) = false) :
    stepStage3 st =
      { st with mcycle := st.mcycle + 1,
                pc := if take then st.pc + off.signExtend 64 else st.pc + 4#64 } := by
  have ⟨hb, ht, hd⟩ := stepStage3_fetch_mmode_pmpAllow st hPriv hLo hHi hPmp
  have hc : st.stopped = false := hH
  have hEv' : evalRelocBranch { st with mcycle := st.mcycle + 1 } (decodeStage3 w) = some (take, off) := hEv
  have hW' : readU32 ({ st with mcycle := st.mcycle + 1 }).mem st.pc = w := hW
  clear hPriv hH hT hLo hHi hPmp hEv hW
  change stepStage3 st = { ({ st with mcycle := st.mcycle + 1 }) with pc := if take then st.pc + off.signExtend 64 else st.pc + 4#64 }
  unfold stepStage3
  rw [hc, ite_eq_right (fun h => Bool.false_ne_true h), hb]
  generalize ({ st with mcycle := st.mcycle + 1 } : Stage3State) = stf at ht hEv' hW' ⊢
  dsimp only
  rw [ht]
  dsimp only
  rw [hd, Bool.not_true, ite_eq_right (fun h => Bool.false_ne_true h), hW']
  clear hc hb ht hd hW'
  generalize decodeStage3 w = ins at hEv' ⊢
  unfold evalRelocBranch at hEv'
  cases ins with
  | base b =>
    cases b <;> (dsimp only at hEv' ⊢; first | (cases hEv'; exact ite_take_aligned _ _ _ _ hAl) | cases hEv')
  | _ => dsimp only at hEv'; cases hEv'

private theorem loadWordListByte_in_bounds (base : BitVec 64) (ws : List (BitVec 32))
    (i k : Nat) (w : BitVec 32)
    (hLen : base.toNat + 4 * ws.length < 2 ^ 64)
    (hi : ws[i]? = some w) (hk : k < 4) :
    loadWordListByte base ws (base + BitVec.ofNat 64 (4 * i + k)) =
      some (w.extractLsb' (k * 8) 8) := by
  have hiLt : i < ws.length := (List.getElem?_eq_some_iff.mp hi).1
  have hAddNat : (base + BitVec.ofNat 64 (4 * i + k)).toNat = base.toNat + (4 * i + k) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hDiff : (base + BitVec.ofNat 64 (4 * i + k) - base).toNat = 4 * i + k := by
    have hSub : base + BitVec.ofNat 64 (4 * i + k) - base = BitVec.ofNat 64 (4 * i + k) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, hAddNat, BitVec.toNat_ofNat]
      have hSubEq : 2 ^ 64 - base.toNat + (base.toNat + (4 * i + k)) = 2 ^ 64 + (4 * i + k) := by
        have := base.isLt; omega
      rw [hSubEq, Nat.add_mod_left]
    rw [hSub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hNotLt : ¬ (base + BitVec.ofNat 64 (4 * i + k) < base) := by
    rw [BitVec.lt_def, hAddNat]; omega
  have hDiv : (4 * i + k) / 4 = i := by omega
  have hMod : (4 * i + k) % 4 = k := by omega
  unfold loadWordListByte
  simp only [hNotLt, ↓reduceIte, hDiff, hDiv, hMod, hi]

/-- Universal O(1) ROM word read lemma for `initStage3Mem mRom [] []` at word index `i`. -/
theorem readU32_initStage3Mem_at (mRom : List (BitVec 32)) (i : Nat) (w : BitVec 32)
    (hLen : 4 * mRom.length ≤ 0x1000)
    (hi : mRom[i]? = some w) :
    readU32 (initStage3Mem mRom [] []) (MROM_BASE + BitVec.ofNat 64 (4 * i)) = w := by
  have hiLt : i < mRom.length := (List.getElem?_eq_some_iff.mp hi).1
  have hBnd : MROM_BASE.toNat + 4 * mRom.length < 2 ^ 64 := by
    change 0x80000000 + 4 * mRom.length < 2 ^ 64; omega
  have hByte : ∀ k < 4,
      initStage3Mem mRom [] [] (MROM_BASE + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k) =
        w.extractLsb' (k * 8) 8 := by
    intro k hk
    have ha : MROM_BASE + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k =
              MROM_BASE + BitVec.ofNat 64 (4 * i + k) := by
      apply BitVec.eq_of_toNat_eq
      have hM : MROM_BASE.toNat = 0x80000000 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hM]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ha]
    unfold initStage3Mem
    rw [loadWordListByte_in_bounds MROM_BASE mRom i k w hBnd hi hk]
  have b0 : initStage3Mem mRom [] [] (MROM_BASE + BitVec.ofNat 64 (4 * i)) = w.extractLsb' 0 8 := by
    have := hByte 0 (by omega); simpa using this
  have b1 : initStage3Mem mRom [] [] (MROM_BASE + BitVec.ofNat 64 (4 * i) + 1#64) = w.extractLsb' 8 8 :=
    hByte 1 (by omega)
  have b2 : initStage3Mem mRom [] [] (MROM_BASE + BitVec.ofNat 64 (4 * i) + 2#64) = w.extractLsb' 16 8 :=
    hByte 2 (by omega)
  have b3 : initStage3Mem mRom [] [] (MROM_BASE + BitVec.ofNat 64 (4 * i) + 3#64) = w.extractLsb' 24 8 :=
    hByte 3 (by omega)
  unfold readU32
  rw [b0, b1, b2, b3]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : j < 8
  · simp [h8]
  · by_cases h16 : j < 16
    · have h1 : j - 8 < 8 := by omega
      have h2 : 8 + (j - 8) = j := by omega
      simp [h8, h1, h2]
    · by_cases h24 : j < 24
      · have h1 : ¬ (j - 8 < 8) := by omega
        have h2 : j - 8 - 8 < 8 := by omega
        have h3 : 16 + (j - 8 - 8) = j := by omega
        simp [h8, h1, h2, h3]
      · have h1 : ¬ (j - 8 < 8) := by omega
        have h2 : ¬ (j - 8 - 8 < 8) := by omega
        have h3 : j - 8 - 8 - 8 < 8 := by omega
        have h4 : 24 + (j - 8 - 8 - 8) = j := by omega
        simp [h8, h1, h2, h3, h4]

/-- Any contiguous slice `sub` starting at word index `off` inside `mRom` satisfies `ctCodeAt`. -/
theorem ctCodeAt_initStage3Mem_slice (mRom sub : List (BitVec 32)) (off : Nat)
    (hLen : 4 * mRom.length ≤ 0x1000)
    (hSlice : ∀ j w, sub[j]? = some w → mRom[off + j]? = some w) :
    ctCodeAt (initStage3Mem mRom [] []) (MROM_BASE + BitVec.ofNat 64 (4 * off)) sub := by
  intro j w hj
  have hm : mRom[off + j]? = some w := hSlice j w hj
  have hlt : off + j < mRom.length := (List.getElem?_eq_some_iff.mp hm).1
  have ha : MROM_BASE + BitVec.ofNat 64 (4 * off) + BitVec.ofNat 64 (4 * j) =
            MROM_BASE + BitVec.ofNat 64 (4 * (off + j)) := by
    apply BitVec.eq_of_toNat_eq
    have hM : MROM_BASE.toNat = 0x80000000 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hM]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [ha]
  exact readU32_initStage3Mem_at mRom (off + j) w hLen hm

private theorem bitvec_align_mrom (tgt : BitVec 64) (wordsLen : Nat)
    (hLen : 4 * wordsLen ≤ 0x0F00)
    (hGe : decide (MROM_BASE ≤ tgt) = true)
    (hLt : decide (tgt < MROM_BASE + BitVec.ofNat 64 (4 * wordsLen)) = true)
    (hMod4 : (tgt - MROM_BASE).toNat % 4 = 0) :
    ∃ idx' < wordsLen, tgt = MROM_BASE + BitVec.ofNat 64 (4 * idx') := by
  have hM : MROM_BASE.toNat = 0x80000000 := rfl
  have hGe' : MROM_BASE ≤ tgt := decide_eq_true_eq.mp hGe
  have hTgtLo : 0x80000000 ≤ tgt.toNat := by have h := hGe'; rw [BitVec.le_def, hM] at h; exact h
  have hTgtHi : tgt.toNat < 0x80000000 + 4 * wordsLen := by
    have hR : (MROM_BASE + BitVec.ofNat 64 (4 * wordsLen)).toNat = 0x80000000 + 4 * wordsLen := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hM]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hLt' : tgt < MROM_BASE + BitVec.ofNat 64 (4 * wordsLen) := decide_eq_true_eq.mp hLt
    rw [BitVec.lt_def, hR] at hLt'; exact hLt'
  have hDiff : (tgt - MROM_BASE).toNat = tgt.toNat - 0x80000000 := by
    rw [BitVec.toNat_sub_of_le hGe', hM]
  have hMod4' : (tgt.toNat - 0x80000000) % 4 = 0 := hDiff ▸ hMod4
  have h4 : 4 * ((tgt.toNat - 0x80000000) / 4) = tgt.toNat - 0x80000000 := by
    have := Nat.div_add_mod (tgt.toNat - 0x80000000) 4; omega
  refine ⟨(tgt.toNat - 0x80000000) / 4, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hM, BitVec.toNat_ofNat, h4,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem reloc_branch_target_align (subBase : BitVec 64) (idx wordsLen : Nat) (off : BitVec 13)
    (hLen : 4 * wordsLen ≤ 0x0F00)
    (hGe : decide (MROM_BASE ≤ MROM_BASE + BitVec.ofNat 64 (4 * idx) + off.signExtend 64) = true)
    (hLt : decide (MROM_BASE + BitVec.ofNat 64 (4 * idx) + off.signExtend 64 < MROM_BASE + BitVec.ofNat 64 (4 * wordsLen)) = true)
    (hMod4 : ((MROM_BASE + BitVec.ofNat 64 (4 * idx) + off.signExtend 64) - MROM_BASE).toNat % 4 = 0) :
    ∃ idx' < wordsLen,
      MROM_BASE + BitVec.ofNat 64 (4 * idx) + off.signExtend 64 = MROM_BASE + BitVec.ofNat 64 (4 * idx') ∧
      subBase + BitVec.ofNat 64 (4 * idx) + off.signExtend 64 = subBase + BitVec.ofNat 64 (4 * idx') := by
  rcases bitvec_align_mrom (MROM_BASE + BitVec.ofNat 64 (4 * idx) + off.signExtend 64) wordsLen
    hLen hGe hLt hMod4 with ⟨idx', hIdxLt, hRefEq⟩
  have hLiveEq : subBase + BitVec.ofNat 64 (4 * idx) + off.signExtend 64 =
                 subBase + BitVec.ofNat 64 (4 * idx') := by
    have hDelta : BitVec.ofNat 64 (4 * idx) + off.signExtend 64 = BitVec.ofNat 64 (4 * idx') := by
      have h1 : MROM_BASE + (BitVec.ofNat 64 (4 * idx) + off.signExtend 64) =
                MROM_BASE + BitVec.ofNat 64 (4 * idx') := by
        rw [← BitVec.add_assoc]; exact hRefEq
      have h2 := congrArg (fun x => x - MROM_BASE) h1
      rw [BitVec.add_comm MROM_BASE, BitVec.add_sub_cancel,
          BitVec.add_comm MROM_BASE, BitVec.add_sub_cancel] at h2
      exact h2
    rw [BitVec.add_assoc, hDelta]
  exact ⟨idx', hIdxLt, hRefEq, hLiveEq⟩

private theorem step_subSimRel (subBase retAddr : BitVec 64) (prog : List (BitVec 32))
    (st0 live ref : Stage3State)
    (hReloc : checkRelocFreeLeaf prog = true)
    (hSubLo : 0x80000000 ≤ subBase.toNat)
    (hSubHi : subBase.toNat + 4 * prog.length ≤ 0x80001000)
    (hRetAlign : jumpMisaligned retAddr = false)
    (hSubAlign : jumpMisaligned subBase = false ∨ isBranchFreeLeaf prog = true)
    (hPmp0 : CtMModePmpReady st0)
    (hCodeLive : ctCodeAt st0.mem subBase prog)
    (hSim : SubSimRel subBase retAddr prog st0 live ref)
    (idx : Nat) (hIdx : idx < prog.length)
    (hRefPc : ref.pc = MROM_BASE + BitVec.ofNat 64 (4 * idx))
    (hLivePc : live.pc = subBase + BitVec.ofNat 64 (4 * idx)) :
    SubSimRel subBase retAddr prog st0 (stepStage3 live) (stepStage3 ref) ∧
    (stepStage3 ref).mcycle = ref.mcycle + 1 := by
  have hPmpLive : CtMModePmpReady live := ctMModePmpReady_of_pmpRegsEq hSim.pmpEq hPmp0
  have hCheck := hReloc
  unfold checkRelocFreeLeaf at hCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCheck
  rcases hCheck with ⟨⟨_, hLen⟩, hAll⟩
  have hAtI := hAll idx (List.mem_range.mpr hIdx)
  cases hw : prog[idx]? with
  | none => exact absurd (List.getElem?_eq_none_iff.mp hw) (by omega)
  | some w =>
    rw [hw] at hAtI
    have hWL : readU32 live.mem live.pc = w := by rw [hSim.lMem, hLivePc]; exact hCodeLive idx w hw
    have hWR : readU32 ref.mem ref.pc = w := by
      rw [hSim.rMem, hRefPc]; exact readU32_initStage3Mem_at prog idx w (by omega) hw
    have hLoL : 0x80000000 ≤ live.pc.toNat := by
      rw [hLivePc]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hHiL : live.pc.toNat + 4 ≤ 0x80001000 := by
      rw [hLivePc]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hLoR : 0x80000000 ≤ ref.pc.toNat := by
      rw [hRefPc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hHiR : ref.pc.toNat + 4 ≤ 0x80001000 := by
      rw [hRefPc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    unfold relocFreeTargetOk at hAtI
    by_cases hInstrOk : isRelocFreeLeafInstr w = true
    · simp only [hInstrOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAtI
      by_cases hRet : w = 0x00008067#32
      · -- Case A: `ret` (`jalr x0, 0(ra)`)
        have hDecRet : decodeStage3 w = .base (.jalr 0#5 1#5 0#12) := by rw [hRet]; exact dec_ret_splice
        have hSL := stepStage3_mmode_ret_pmpAllow live w retAddr hSim.lPriv hSim.lHalted hSim.lTrap hLoL hHiL hPmpLive.1 hWL hDecRet hSim.lRa hRetAlign
        have hSR := stepStage3_mmode_ret_pmpAllow ref w RustcValidation.RET_ADDR hSim.rPriv hSim.rHalted hSim.rTrap hLoR hHiR
          (ctMModePmpReady_of_pmpOff ref hSim.rPmpOff).1 hWR hDecRet hSim.rRa (by decide)
        rw [hSL, hSR]
        exact ⟨⟨hSim.lPriv, hSim.lHalted, hSim.lTrap, hSim.rPriv, hSim.rHalted, hSim.rTrap,
                hSim.rPmpOff, hSim.lMem, hSim.rMem, hSim.sysFr, hSim.pmpEq,
                by dsimp only; have := hSim.cycEq; omega,
                hSim.csEq, hSim.regsEq, hSim.lRa, hSim.rRa, Or.inl ⟨rfl, rfl⟩, hSim.lMst⟩, rfl⟩
      · have hNeRet : (w != 0x00008067#32) = true := bne_iff_ne.mpr hRet
        have hNotLast : idx + 1 < prog.length := by
          by_cases hE : (idx + 1 == prog.length) = true
          · simp [hE, hNeRet] at hAtI
          · have : idx + 1 ≠ prog.length := fun h => hE (beq_iff_eq.mpr h)
            omega
        have hNextR : ref.pc + 4#64 = MROM_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
          rw [hRefPc]; apply BitVec.eq_of_toNat_eq
          simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hNextL : live.pc + 4#64 = subBase + BitVec.ofNat 64 (4 * (idx + 1)) := by
          rw [hLivePc]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        by_cases hAlu : isRelocFreeAluInstr w = true
        · -- Case B: pure relocation-free ALU/M/W instruction
          rcases evalCtAluStep_relocFree_eq w live ref hAlu hSim.regsEq with ⟨rd, v, hNotCs, hRdNeRa, hEvL, hEvR⟩
          have hSL := stepStage3_eq_of_evalCtAluStep_pmpAllow live w rd v hSim.lPriv hSim.lHalted hSim.lTrap hLoL hHiL hPmpLive.1 hWL hEvL
          have hSR := stepStage3_eq_of_evalCtAluStep ref w rd v hSim.rPriv hSim.rHalted hSim.rTrap hLoR hHiR hSim.rPmpOff hWR hEvR
          rw [hSL, hSR]
          have hWrMeta : ∀ (st : Stage3State) (npc : BitVec 64),
              ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := npc }).privMode = st.privMode ∧
              ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := npc }).halted = st.halted ∧
              ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := npc }).trapped = st.trapped ∧
              ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := npc }).mem = st.mem ∧
              ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := npc }).mcycle = st.mcycle + 1 ∧
              SysFramePreserved st ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := npc }) ∧
              PmpRegsEq ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := npc }) st := by
            intro st npc
            unfold writeReg3 SysFramePreserved PmpRegsEq
            by_cases h0 : rd == 0#5 <;> simp [h0]
          have hML := hWrMeta live (live.pc + 4#64)
          have hMR := hWrMeta ref (ref.pc + 4#64)
          have hReadWr : ∀ (st : Stage3State) (npc : BitVec 64) (r : BitVec 5),
              readReg3 ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := npc }) r =
                if r == 0#5 then 0#64 else if r == rd then v else readReg3 st r := by
            intro st npc r
            unfold readReg3 writeReg3
            by_cases hr0 : (r == 0#5) = true
            · by_cases hrd0 : (rd == 0#5) = true <;> simp [hr0]
            · by_cases hrd0 : (rd == 0#5) = true
              · have hrdEq : rd = 0#5 := beq_iff_eq.mp hrd0
                subst hrdEq; simp [hr0]
              · simp only [hr0, hrd0, Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨hML.1.trans hSim.lPriv, hML.2.1.trans hSim.lHalted, hML.2.2.1.trans hSim.lTrap,
                   hMR.1.trans hSim.rPriv, hMR.2.1.trans hSim.rHalted, hMR.2.2.1.trans hSim.rTrap,
                   hMR.2.2.2.2.2.2.1.trans hSim.rPmpOff,
                   hML.2.2.2.1.trans hSim.lMem, hMR.2.2.2.1.trans hSim.rMem,
                   sysFramePreserved_trans hSim.sysFr hML.2.2.2.2.2.1,
                   pmpRegsEq_trans hML.2.2.2.2.2.2 hSim.pmpEq,
                   by rw [hML.2.2.2.2.1, hMR.2.2.2.2.1, hSim.cycEq]; omega,
                   fun r hrcs hrne => by
                     rw [hReadWr]
                     have hneRd : (r == rd) = false := beq_false_of_ne (fun h => by subst h; rw [hNotCs] at hrcs; cases hrcs)
                     have hr0 : (r == 0#5) = false := beq_false_of_ne (fun h => by subst h; cases hrcs)
                     simp only [hr0, hneRd, Bool.false_eq_true, ↓reduceIte]
                     exact hSim.csEq r hrcs hrne,
                   fun r hr => by
                     rw [hReadWr, hReadWr]
                     by_cases hr0 : (r == 0#5) = true
                     · simp [hr0]
                     · by_cases hrrd : (r == rd) = true
                       · simp [hr0, hrrd]
                       · simp [hr0, hrrd, hSim.regsEq r hr],
                   by rw [hReadWr]; simp [beq_false_of_ne hRdNeRa.symm, hSim.lRa],
                   by rw [hReadWr]; simp [beq_false_of_ne hRdNeRa.symm, hSim.rRa],
                   Or.inr ⟨idx + 1, hNotLast, hNextR, hNextL⟩,
                   (by unfold writeReg3; by_cases h0 : rd == 0#5 <;> simp [h0, hSim.lMst])⟩,
                  hMR.2.2.2.2.1⟩
        · -- Case C: PC-relative conditional branch with `rs1 ≠ 1#5, rs2 ≠ 1#5`
          unfold isRelocFreeLeafInstr at hInstrOk
          have hRetF : (w == 0x00008067#32) = false := beq_false_of_ne hRet
          simp only [hRetF, hAlu, Bool.false_eq_true, ↓reduceIte] at hInstrOk
          have hNotLastF : (idx + 1 == prog.length && (w != 0x00008067#32)) = false := by
            have : (idx + 1 == prog.length) = false := beq_false_of_ne (by omega)
            simp [this]
          simp only [hNotLastF, Bool.false_eq_true, ↓reduceIte] at hAtI
          have hBrInfo : ∃ take off idx',
              idx' < prog.length ∧
              MROM_BASE + BitVec.ofNat 64 (4 * idx) + off.signExtend 64 = MROM_BASE + BitVec.ofNat 64 (4 * idx') ∧
              subBase + BitVec.ofNat 64 (4 * idx) + off.signExtend 64 = subBase + BitVec.ofNat 64 (4 * idx') ∧
              evalRelocBranch live (decodeStage3 w) = some (take, off) ∧
              evalRelocBranch ref (decodeStage3 w) = some (take, off) := by
            unfold evalRelocBranch
            generalize decodeStage3 w = ins at hInstrOk hAtI ⊢
            cases ins with
            | base b =>
              cases b with
              | beq rs1 rs2 off | bne rs1 rs2 off | blt rs1 rs2 off | bge rs1 rs2 off | bltu rs1 rs2 off | bgeu rs1 rs2 off =>
                dsimp only at hInstrOk hAtI ⊢
                simp only [Bool.and_eq_true] at hInstrOk
                have hEq1 : readReg3 live rs1 = readReg3 ref rs1 := hSim.regsEq rs1 (ne_ra_of_bne_true hInstrOk.1)
                have hEq2 : readReg3 live rs2 = readReg3 ref rs2 := hSim.regsEq rs2 (ne_ra_of_bne_true hInstrOk.2)
                simp only [Bool.and_eq_true, beq_iff_eq] at hAtI
                rcases reloc_branch_target_align subBase idx prog.length off hLen
                  hAtI.1.1 hAtI.1.2 hAtI.2 with ⟨idx', hIdx'Lt, hTgtR, hTgtL⟩
                exact ⟨_, off, idx', hIdx'Lt, hTgtR, hTgtL, by rw [hEq1, hEq2], rfl⟩
              | _ => dsimp only at hInstrOk; cases hInstrOk
            | _ => dsimp only at hInstrOk; cases hInstrOk
          rcases hBrInfo with ⟨take, off, idx', hIdx'Lt, hTgtR, hTgtL, hEvL, hEvR⟩
          have hSubAl : jumpMisaligned subBase = false := by
            rcases hSubAlign with h | h
            · exact h
            · have hWord := List.all_eq_true.mp h w (List.mem_of_getElem? hw)
              rw [hRetF, Bool.or_false] at hWord
              exact absurd hWord hAlu
          have hAlL : jumpMisaligned (live.pc + off.signExtend 64) = false := by
            rw [hLivePc, hTgtL]
            rw [jumpMisaligned_eq_false_iff] at hSubAl ⊢
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hAlR : jumpMisaligned (ref.pc + off.signExtend 64) = false := by
            rw [hRefPc, hTgtR]; exact mrom_word_aligned idx'
          have hSL := stepStage3_mmode_branch_pmpAllow live w take off hSim.lPriv hSim.lHalted hSim.lTrap hLoL hHiL hPmpLive.1 hWL hEvL
            (fun _ => hAlL)
          have hSR := stepStage3_mmode_branch_pmpAllow ref w take off hSim.rPriv hSim.rHalted hSim.rTrap hLoR hHiR
            (ctMModePmpReady_of_pmpOff ref hSim.rPmpOff).1 hWR hEvR (fun _ => hAlR)
          rw [hSL, hSR]
          refine ⟨⟨hSim.lPriv, hSim.lHalted, hSim.lTrap, hSim.rPriv, hSim.rHalted, hSim.rTrap,
                   hSim.rPmpOff, hSim.lMem, hSim.rMem, hSim.sysFr, hSim.pmpEq,
                   by dsimp only; have := hSim.cycEq; omega,
                   hSim.csEq, hSim.regsEq, hSim.lRa, hSim.rRa, Or.inr ?_, hSim.lMst⟩, rfl⟩
          by_cases ht : take = true
          · simp only [ht, ↓reduceIte]
            exact ⟨idx', hIdx'Lt, hRefPc ▸ hTgtR, hLivePc ▸ hTgtL⟩
          · simp only [ht, Bool.false_eq_true, ↓reduceIte]
            exact ⟨idx + 1, hNotLast, hNextR, hNextL⟩
    · simp [hInstrOk] at hAtI

/-- **Master Compositional Relocation-Free Splicing Simulation Theorem (`exec_spliced_subroutine_refines_execRv64Func`):**
    For ANY leaf subroutine `prog` certified by `checkRelocFreeLeaf`, placed at ANY M-mode ROM address
    `subBase` that is a multiple of 4 (or at ANY address if `prog` has no branch), invoked with ANY
    non-overlapping return address `retAddr` that is a multiple of 4 under ANY `CtMModePmpReady`
    (unlocked PMP, locked Stage-1 `STAGE1_PMPCFG0`, or locked Stage-3 `STAGE3_PMPCFG0` with arbitrary `satp`),
    executing `prog` via `execUntilRet retAddr fuel st0` simulates `execRv64Func fuel refInit` with:
    1. Exact cycle-count identity (`stepsToRet = refEnd.mcycle`, `liveEnd = runStage3 refEnd.mcycle st0`),
    2. Exact return-PC alignment (`refEnd.pc = RET_ADDR → liveEnd.pc = retAddr`),
    3. Bit-identical outputs in ALL non-`ra` registers (and `ra = retAddr`),
    4. Exact callee-saved, memory, `uartTx`, privileged CSR (`SysFramePreserved`), and PMP (`PmpRegsEq`) invariance. -/
theorem exec_spliced_subroutine_refines_execRv64Func
    (prog : List (BitVec 32)) (fuel : Nat) (subBase retAddr : BitVec 64) (st0 : Stage3State)
    (hReloc : checkRelocFreeLeaf prog = true)
    (hPriv : st0.privMode = PRIV_M) (hH : st0.halted = false) (hT : st0.trapped = false)
    (hPc0 : st0.pc = subBase)
    (hSubLo : 0x80000000 ≤ subBase.toNat)
    (hSubHi : subBase.toNat + 4 * prog.length ≤ 0x80001000)
    (hRetAlign : jumpMisaligned retAddr = false)
    (hSubAlign : jumpMisaligned subBase = false ∨ isBranchFreeLeaf prog = true)
    (hRetDisj : retAddr.toNat < subBase.toNat ∨ subBase.toNat + 4 * prog.length ≤ retAddr.toNat)
    (hRa0 : readReg3 st0 1#5 = retAddr)
    (hPmp0 : CtMModePmpReady st0)
    (hCode : ctCodeAt st0.mem subBase prog) :
    let refRegs : BitVec 5 → BitVec 64 := fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st0 r
    let refEnd := execRv64Func fuel (mkRv64CallState prog refRegs)
    let liveEnd := execUntilRet retAddr fuel st0
    SubSimRel subBase retAddr prog st0 liveEnd refEnd ∧
    stepsToRet retAddr fuel st0 = refEnd.mcycle ∧
    runStage3 refEnd.mcycle st0 = liveEnd := by
  have hPos : 0 < prog.length := by
    unfold checkRelocFreeLeaf at hReloc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hReloc; exact hReloc.1.1
  have hLen : 4 * prog.length ≤ 0x0F00 := by
    unfold checkRelocFreeLeaf at hReloc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hReloc; exact hReloc.1.2
  have hGen : ∀ n (live ref : Stage3State),
      SubSimRel subBase retAddr prog st0 live ref →
      SubSimRel subBase retAddr prog st0 (execUntilRet retAddr n live) (execRv64Func n ref) ∧
      (execRv64Func n ref).mcycle = ref.mcycle + stepsToRet retAddr n live := by
    intro n
    induction n with
    | zero =>
      intro live ref hSim
      exact ⟨hSim, rfl⟩
    | succ k ih =>
      intro live ref hSim
      rcases hSim.pcRel with ⟨hRefRet, hLiveRet⟩ | ⟨idx, hIdx, hRefPc, hLivePc⟩
      · unfold execUntilRet execRv64Func stepsToRet
        simp only [hLiveRet, hRefRet, beq_self_eq_true, Bool.true_or, ↓reduceIte]
        exact ⟨hSim, by omega⟩
      · have hRefNe : (ref.pc == RustcValidation.RET_ADDR) = false := by
          apply beq_false_of_ne; intro hEq
          have h1 : ref.pc.toNat = 0x80000000 + 4 * idx := by
            rw [hRefPc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have h2 : RustcValidation.RET_ADDR.toNat = 0x80000F00 := rfl
          rw [hEq, h2] at h1; omega
        have hLiveNe : (live.pc == retAddr) = false := by
          apply beq_false_of_ne; intro hEq
          have h1 : live.pc.toNat = subBase.toNat + 4 * idx := by
            rw [hLivePc]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hEq] at h1; omega
        have ⟨hNextSim, hRefStepCyc⟩ := step_subSimRel subBase retAddr prog st0 live ref hReloc hSubLo hSubHi hRetAlign hSubAlign
          hPmp0 hCode hSim idx hIdx hRefPc hLivePc
        have ⟨hRecSim, hRecCyc⟩ := ih (stepStage3 live) (stepStage3 ref) hNextSim
        unfold execUntilRet execRv64Func stepsToRet
        simp only [hLiveNe, hSim.lHalted, hSim.lTrap, hRefNe, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hRecSim, by rw [hRecCyc, hRefStepCyc]; omega⟩
  let refRegs : BitVec 5 → BitVec 64 := fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st0 r
  let refInit : Stage3State := mkRv64CallState prog refRegs
  have hInitSim : SubSimRel subBase retAddr prog st0 st0 refInit := by
    refine ⟨hPriv, hH, hT, rfl, rfl, rfl, rfl, rfl, rfl, sysFramePreserved_refl st0, pmpRegsEq_refl st0,
            by simp [refInit, mkRv64CallState], fun _ _ _ => rfl, ?_, hRa0, ?_,
            Or.inr ⟨0, hPos, by simp [refInit, mkRv64CallState], by simpa using hPc0⟩, rfl⟩
    · intro r hr
      have hr1 : (r == 1#5) = false := beq_false_of_ne hr
      unfold refInit mkRv64CallState readReg3
      by_cases hr0 : (r == 0#5) = true
      · simp [hr0]
      · have hr0f : (r == 0#5) = false := Bool.eq_false_iff.mpr hr0
        simp only [hr0f, Bool.false_eq_true, ↓reduceIte, refRegs, hr1]
        unfold readReg3; simp only [hr0f, Bool.false_eq_true, ↓reduceIte]
    · unfold refInit mkRv64CallState readReg3 refRegs; simp
  have ⟨hSimEnd, hCycEnd⟩ := hGen fuel st0 refInit hInitSim
  have hRefZero : refInit.mcycle = 0 := rfl
  rw [hRefZero, Nat.zero_add] at hCycEnd
  refine ⟨hSimEnd, hCycEnd.symm, ?_⟩
  rw [hCycEnd]
  exact runStage3_stepsToRet_eq_execUntilRet retAddr fuel st0

/-- **Compositional Spliced Call-Site Equivalence (`splice_leaf_call_equiv`):**
    Given ANY tightened `LeafFuncAbiEquiv progA progB` between two relocation-free leaf subroutines
    (`checkRelocFreeLeaf`), splicing `progB` at `subBaseB` in place of `progA` at `subBaseA` inside
    ANY live M-mode ROM states (even under active hardware-locked Stage-1/Stage-3 PMP!) preserves
    return-value bit-identity in `outReg`, clean return to `retAddrA`/`retAddrB`, callee-saved regs,
    memory, `uartTx`, privileged CSRs, and PMP registers! The return addresses must be multiples of 4,
    and so must the load address of a subroutine that has a branch: the processor traps on a jump to
    another address. -/
theorem splice_leaf_call_equiv
    {progA progB : List (BitVec 32)} {fuelA fuelB : Nat} {outReg : BitVec 5}
    {Pre : (BitVec 5 → BitVec 64) → Prop}
    (hEquiv : LeafFuncAbiEquiv progA progB fuelA fuelB outReg Pre NoMemWrites)
    (hRelocA : checkRelocFreeLeaf progA = true)
    (hRelocB : checkRelocFreeLeaf progB = true)
    (hOutNeRa : outReg ≠ 1#5)
    (subBaseA subBaseB retAddrA retAddrB : BitVec 64) (stA stB : Stage3State)
    (hPrivA : stA.privMode = PRIV_M) (hHA : stA.halted = false) (hTA : stA.trapped = false)
    (hPrivB : stB.privMode = PRIV_M) (hHB : stB.halted = false) (hTB : stB.trapped = false)
    (hPcA : stA.pc = subBaseA) (hPcB : stB.pc = subBaseB)
    (hLoA : 0x80000000 ≤ subBaseA.toNat) (hHiA : subBaseA.toNat + 4 * progA.length ≤ 0x80001000)
    (hLoB : 0x80000000 ≤ subBaseB.toNat) (hHiB : subBaseB.toNat + 4 * progB.length ≤ 0x80001000)
    (hAlA : jumpMisaligned retAddrA = false) (hAlB : jumpMisaligned retAddrB = false)
    (hSubAlA : jumpMisaligned subBaseA = false ∨ isBranchFreeLeaf progA = true)
    (hSubAlB : jumpMisaligned subBaseB = false ∨ isBranchFreeLeaf progB = true)
    (hDisjA : retAddrA.toNat < subBaseA.toNat ∨ subBaseA.toNat + 4 * progA.length ≤ retAddrA.toNat)
    (hDisjB : retAddrB.toNat < subBaseB.toNat ∨ subBaseB.toNat + 4 * progB.length ≤ retAddrB.toNat)
    (hRaA : readReg3 stA 1#5 = retAddrA) (hRaB : readReg3 stB 1#5 = retAddrB)
    (hPmpA : CtMModePmpReady stA) (hPmpB : CtMModePmpReady stB)
    (hCodeA : ctCodeAt stA.mem subBaseA progA) (hCodeB : ctCodeAt stB.mem subBaseB progB)
    (hRegsEq : ∀ r : BitVec 5, r ≠ 1#5 → readReg3 stA r = readReg3 stB r)
    (hPre : Pre (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 stA r)) :
    let endA := execUntilRet retAddrA fuelA stA
    let endB := execUntilRet retAddrB fuelB stB
    endA.pc = retAddrA ∧ endB.pc = retAddrB ∧
    endA.trapped = false ∧ endB.trapped = false ∧
    endA.halted = false ∧ endB.halted = false ∧
    readReg3 endA outReg = readReg3 endB outReg ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → r ≠ 1#5 →
      readReg3 endA r = readReg3 stA r ∧ readReg3 endB r = readReg3 stB r) ∧
    readReg3 endA 1#5 = retAddrA ∧ readReg3 endB 1#5 = retAddrB ∧
    endA.mem = stA.mem ∧ endB.mem = stB.mem ∧
    SysFramePreserved stA endA ∧ SysFramePreserved stB endB ∧
    PmpRegsEq endA stA ∧ PmpRegsEq endB stB := by
  have hSimA := exec_spliced_subroutine_refines_execRv64Func progA fuelA subBaseA retAddrA stA
    hRelocA hPrivA hHA hTA hPcA hLoA hHiA hAlA hSubAlA hDisjA hRaA hPmpA hCodeA
  have hSimB := exec_spliced_subroutine_refines_execRv64Func progB fuelB subBaseB retAddrB stB
    hRelocB hPrivB hHB hTB hPcB hLoB hHiB hAlB hSubAlB hDisjB hRaB hPmpB hCodeB
  dsimp only at hSimA hSimB
  let regs : BitVec 5 → BitVec 64 := fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 stA r
  have hRegsFun : (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 stB r) = regs := by
    funext r
    by_cases h1 : (r == 1#5) = true
    · simp only [h1, ↓reduceIte, regs]
    · have h1f : (r == 1#5) = false := Bool.eq_false_iff.mpr h1
      have hne : r ≠ 1#5 := fun heq => h1 (beq_iff_eq.mpr heq)
      simp only [h1f, Bool.false_eq_true, ↓reduceIte, regs, hRegsEq r hne]
  rw [hRegsFun] at hSimB
  have hEq := hEquiv.1 regs hPre
  dsimp only at hEq
  have hPcEndA : (execUntilRet retAddrA fuelA stA).pc = retAddrA := by
    rcases hSimA.1.pcRel with ⟨_, hL⟩ | ⟨idx, hIdx, hR, _⟩
    · exact hL
    · exfalso
      have hLenA : 4 * progA.length ≤ 0x0F00 := by
        unfold checkRelocFreeLeaf at hRelocA; simp only [Bool.and_eq_true, decide_eq_true_eq] at hRelocA; exact hRelocA.1.2
      have h1 : (execRv64Func fuelA (mkRv64CallState progA regs)).pc.toNat = 0x80000000 + 4 * idx := by
        rw [hR]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h2 : RustcValidation.RET_ADDR.toNat = 0x80000F00 := rfl
      rw [hEq.1, h2] at h1; omega
  have hPcEndB : (execUntilRet retAddrB fuelB stB).pc = retAddrB := by
    rcases hSimB.1.pcRel with ⟨_, hL⟩ | ⟨idx, hIdx, hR, _⟩
    · exact hL
    · exfalso
      have hLenB : 4 * progB.length ≤ 0x0F00 := by
        unfold checkRelocFreeLeaf at hRelocB; simp only [Bool.and_eq_true, decide_eq_true_eq] at hRelocB; exact hRelocB.1.2
      have h1 : (execRv64Func fuelB (mkRv64CallState progB regs)).pc.toNat = 0x80000000 + 4 * idx := by
        rw [hR]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h2 : RustcValidation.RET_ADDR.toNat = 0x80000F00 := rfl
      rw [hEq.2.1, h2] at h1; omega
  exact ⟨hPcEndA, hPcEndB,
         hSimA.1.lTrap, hSimB.1.lTrap,
         hSimA.1.lHalted, hSimB.1.lHalted,
         (hSimA.1.regsEq outReg hOutNeRa).trans (hEq.2.2.2.2.2.2.1.trans (hSimB.1.regsEq outReg hOutNeRa).symm),
         fun r hrcs hrne => ⟨hSimA.1.csEq r hrcs hrne, hSimB.1.csEq r hrcs hrne⟩,
         hSimA.1.lRa, hSimB.1.lRa,
         hSimA.1.lMem, hSimB.1.lMem,
         hSimA.1.sysFr, hSimB.1.sysFr,
         hSimA.1.pmpEq, hSimB.1.pmpEq⟩

/-- Generic exact cycle-count lemma for ANY straight-line `ret`-terminated pure ALU leaf kernel:
    `execRv64Func fuel (mkRv64CallState (pre ++ [0x00008067]) regs)` retires in EXACTLY `pre.length + 1` cycles! -/
theorem execRv64Func_straightLine_mcycle (pre : List (BitVec 32)) (fuel : Nat)
    (regs : BitVec 5 → BitVec 64)
    (hLen : 4 * (pre.length + 1) ≤ 0x0F00)
    (hFuel : pre.length + 1 ≤ fuel)
    (hPre : pre.all isRelocFreeAluInstr = true)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) :
    (execRv64Func fuel (mkRv64CallState (pre ++ [0x00008067#32]) regs)).mcycle = pre.length + 1 := by
  let prog := pre ++ [0x00008067#32]
  have hProgLen : prog.length = pre.length + 1 := by simp [prog]
  suffices hRem : ∀ (rem : Nat) (k : Nat) (st : Stage3State) (f : Nat),
      pre.length - k = rem → k ≤ pre.length → rem + 1 ≤ f →
      st.privMode = PRIV_M → st.halted = false → st.trapped = false → st.pmpcfg0 = 0#64 →
      st.mem = initStage3Mem prog [] [] →
      st.pc = MROM_BASE + BitVec.ofNat 64 (4 * k) →
      readReg3 st 1#5 = RustcValidation.RET_ADDR →
      (execRv64Func f st).mcycle = st.mcycle + rem + 1 by
    have h0 := hRem pre.length 0 (mkRv64CallState prog regs) fuel (by omega) (Nat.zero_le _) hFuel
      rfl rfl rfl rfl rfl (by simp [mkRv64CallState]) hRa
    simpa [mkRv64CallState] using h0
  intro rem
  induction rem with
  | zero =>
    intro k st f hrem hk hf hp hh ht hpmp hmem hpc hra
    have hkEq : k = pre.length := by omega
    subst hkEq
    cases f with
    | zero => omega
    | succ f' =>
      have hPcNe : (st.pc == RustcValidation.RET_ADDR) = false := by
        apply beq_false_of_ne; intro hEq
        have h1 : st.pc.toNat = 0x80000000 + 4 * pre.length := by
          rw [hpc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have h2 : RustcValidation.RET_ADDR.toNat = 0x80000F00 := rfl
        rw [hEq, h2] at h1; omega
      have hW : readU32 st.mem st.pc = 0x00008067#32 := by
        rw [hmem, hpc]
        exact readU32_initStage3Mem_at prog pre.length 0x00008067#32 (by rw [hProgLen]; omega) (by simp [prog])
      have hLo : 0x80000000 ≤ st.pc.toNat := by
        rw [hpc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hHi : st.pc.toNat + 4 ≤ 0x80001000 := by
        rw [hpc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have ⟨hb, htr, hdr⟩ := stepStage3_fetch_mmode_pmpOff st hp hLo hHi hpmp
      have hc : st.stopped = false := hh
      have hStep : stepStage3 st = { st with mcycle := st.mcycle + 1, pc := RustcValidation.RET_ADDR } := by
        unfold stepStage3
        simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, htr, hdr, Bool.not_true, hW, dec_ret_splice]
        have hTgt : (readReg3 { st with mcycle := st.mcycle + 1 } 1#5 + (0#12).signExtend 64) &&& ~~~1#64 = RustcValidation.RET_ADDR := by
          have hr1 : readReg3 { st with mcycle := st.mcycle + 1 } 1#5 = RustcValidation.RET_ADDR := hra
          rw [hr1]; decide
        rw [hTgt]; rfl
      unfold execRv64Func
      simp only [hPcNe, Bool.false_eq_true, ↓reduceIte, hStep]
      cases f' with
      | zero => rfl
      | succ f'' => unfold execRv64Func; simp
  | succ r ih =>
    intro k st f hrem hk hf hp hh ht hpmp hmem hpc hra
    have hkLt : k < pre.length := by omega
    cases f with
    | zero => omega
    | succ f' =>
      have hPcNe : (st.pc == RustcValidation.RET_ADDR) = false := by
        apply beq_false_of_ne; intro hEq
        have h1 : st.pc.toNat = 0x80000000 + 4 * k := by
          rw [hpc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have h2 : RustcValidation.RET_ADDR.toNat = 0x80000F00 := rfl
        rw [hEq, h2] at h1; omega
      cases hw : pre[k]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp hw) (by omega)
      | some w =>
        have hAluW : isRelocFreeAluInstr w = true := (List.all_eq_true.mp hPre) w (List.mem_of_getElem? hw)
        have hW : readU32 st.mem st.pc = w := by
          rw [hmem, hpc]
          exact readU32_initStage3Mem_at prog k w (by rw [hProgLen]; omega)
            (by simp [prog, List.getElem?_append_left hkLt, hw])
        have hLo : 0x80000000 ≤ st.pc.toNat := by
          rw [hpc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hHi : st.pc.toNat + 4 ≤ 0x80001000 := by
          rw [hpc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rcases evalCtAluStep_relocFree_eq w st st hAluW (fun _ _ => rfl) with ⟨rd, v, _, hRdNeRa, hEv, _⟩
        have hStep := stepStage3_eq_of_evalCtAluStep st w rd v hp hh ht hLo hHi hpmp hW hEv
        have hMeta :
            (stepStage3 st).privMode = PRIV_M ∧
            (stepStage3 st).halted = false ∧
            (stepStage3 st).trapped = false ∧
            (stepStage3 st).pmpcfg0 = 0#64 ∧
            (stepStage3 st).mem = initStage3Mem prog [] [] ∧
            (stepStage3 st).mcycle = st.mcycle + 1 ∧
            readReg3 (stepStage3 st) 1#5 = RustcValidation.RET_ADDR := by
          rw [hStep]
          unfold writeReg3
          by_cases h0 : (rd == 0#5) = true
          · simp only [h0, ↓reduceIte, hp, hh, ht, hpmp, hmem, true_and]
            exact hra
          · simp only [h0, Bool.false_eq_true, ↓reduceIte, hp, hh, ht, hpmp, hmem, true_and]
            unfold readReg3
            have hne1 : (1#5 == 0#5) = false := by decide
            have hneRd : (1#5 == rd) = false := beq_false_of_ne hRdNeRa.symm
            simp only [hne1, hneRd, Bool.false_eq_true, ↓reduceIte]
            simpa [readReg3] using hra
        have hNextPc : (stepStage3 st).pc = MROM_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by
          rw [hStep, hpc]; apply BitVec.eq_of_toNat_eq
          simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        unfold execRv64Func
        simp only [hPcNe, Bool.false_eq_true, ↓reduceIte]
        have hRec := ih (k + 1) (stepStage3 st) f' (by omega) (by omega) (by omega)
          hMeta.1 hMeta.2.1 hMeta.2.2.1 hMeta.2.2.2.1 hMeta.2.2.2.2.1 hNextPc hMeta.2.2.2.2.2.2
        rw [hRec, hMeta.2.2.2.2.2.1]; omega

/-- Lightweight sound evaluator for ANY straight-line `ret`-terminated pure ALU leaf kernel:
    evaluates `evalAluList pre rs0` over concrete known registers and proves exact return state
    (`pc = RET_ADDR`, `trapped = false`, `halted = false`, `mcycle = pre.length + 1`, and
    every `known'` register bit-equal to `getRegList (evalAluList pre rs0) r`) for ALL caller
    register banks `regs` agreeing on `known`! -/
private theorem execRv64Func_straightLine_eval (pre : List (BitVec 32)) (fuel : Nat)
    (known known' : BitVec 32) (rs0 : List (BitVec 64)) (regs : BitVec 5 → BitVec 64)
    (hRsLen : rs0.length = 32)
    (hLen : 4 * (pre.length + 1) ≤ 0x0F00)
    (hFuel : pre.length + 1 ≤ fuel)
    (hAlu : pre.all isRelocFreeAluInstr = true)
    (hKn : checkBlockAluKnown known pre = some known')
    (hRa : regs 1#5 = RustcValidation.RET_ADDR)
    (hAgree : ∀ r : BitVec 5, regKnown known r = true →
      (if r == 0#5 then 0#64 else regs r) = getRegList rs0 r) :
    let st' := execRv64Func fuel (mkRv64CallState (pre ++ [0x00008067#32]) regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    st'.mcycle = pre.length + 1 ∧
    (∀ r : BitVec 5, regKnown known' r = true → readReg3 st' r = getRegList (evalAluList pre rs0) r) := by
  let prog := pre ++ [0x00008067#32]
  have hProgLen : prog.length = pre.length + 1 := by simp [prog]
  suffices hWalk : ∀ (suf : List (BitVec 32)) (k : Nat) (kn : BitVec 32) (rs : List (BitVec 64))
      (st : Stage3State) (f : Nat),
      pre.drop k = suf → k + suf.length = pre.length → suf.length + 1 ≤ f →
      rs.length = 32 →
      suf.all isRelocFreeAluInstr = true →
      checkBlockAluKnown kn suf = some known' →
      st.privMode = PRIV_M → st.halted = false → st.trapped = false → st.pmpcfg0 = 0#64 →
      st.mem = initStage3Mem prog [] [] →
      st.pc = MROM_BASE + BitVec.ofNat 64 (4 * k) →
      readReg3 st 1#5 = RustcValidation.RET_ADDR →
      (∀ r : BitVec 5, regKnown kn r = true → readReg3 st r = getRegList rs r) →
      let st' := execRv64Func f st
      st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      st'.mcycle = st.mcycle + suf.length + 1 ∧
      (∀ r : BitVec 5, regKnown known' r = true → readReg3 st' r = getRegList (evalAluList suf rs) r) by
    have h0 := hWalk pre 0 known rs0 (mkRv64CallState prog regs) fuel (by simp) (by omega) hFuel
      hRsLen hAlu hKn rfl rfl rfl rfl rfl (by simp [mkRv64CallState]) hRa
      (fun r hr => by simpa [readReg3, mkRv64CallState] using hAgree r hr)
    simpa [mkRv64CallState] using h0
  intro suf
  induction suf with
  | nil =>
    intro k kn rs st f _ hk hf _ _ hkn hp hh ht hpmp hmem hpc hra hag
    simp only [checkBlockAluKnown, Option.some.injEq] at hkn
    subst hkn
    have hkEq : k = pre.length := by simp at hk; exact hk
    subst hkEq
    cases f with
    | zero => simp at hf
    | succ f' =>
      have hPcNe : (st.pc == RustcValidation.RET_ADDR) = false := by
        apply beq_false_of_ne; intro hEq
        have h1 : st.pc.toNat = 0x80000000 + 4 * pre.length := by
          rw [hpc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have h2 : RustcValidation.RET_ADDR.toNat = 0x80000F00 := rfl
        rw [hEq, h2] at h1; omega
      have hW : readU32 st.mem st.pc = 0x00008067#32 := by
        rw [hmem, hpc]
        exact readU32_initStage3Mem_at prog pre.length 0x00008067#32 (by rw [hProgLen]; omega) (by simp [prog])
      have hLo : 0x80000000 ≤ st.pc.toNat := by
        rw [hpc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hHi : st.pc.toNat + 4 ≤ 0x80001000 := by
        rw [hpc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hRetStep := stepStage3_mmode_ret_pmpAllow st 0x00008067#32 RustcValidation.RET_ADDR hp hh ht hLo hHi
        (ctMModePmpReady_of_pmpOff st hpmp).1 hW dec_ret_splice hra (by decide)
      dsimp only
      unfold execRv64Func
      simp only [hPcNe, Bool.false_eq_true, ↓reduceIte, hRetStep]
      cases f' with
      | zero => exact ⟨rfl, ht, hh, rfl, hag⟩
      | succ f'' =>
        unfold execRv64Func
        simp only [beq_self_eq_true, ↓reduceIte]
        exact ⟨trivial, ht, hh, rfl, hag⟩
  | cons w rest ih =>
    intro k kn rs st f hdrop hk hf hrslen halu hkn hp hh ht hpmp hmem hpc hra hag
    cases f with
    | zero => simp at hf
    | succ f' =>
      simp only [List.all_cons, Bool.and_eq_true] at halu
      simp only [checkBlockAluKnown] at hkn
      cases hc : checkAluKnown kn w with
      | none => rw [hc] at hkn; cases hkn
      | some km =>
        rw [hc] at hkn
        have hkLt : k < pre.length := by simp at hk; omega
        have hPreK : pre[k]? = some w := by
          have h0 : (pre.drop k)[0]? = some w := by rw [hdrop]; rfl
          simpa [List.getElem?_drop] using h0
        have hPcNe : (st.pc == RustcValidation.RET_ADDR) = false := by
          apply beq_false_of_ne; intro hEq
          have h1 : st.pc.toNat = 0x80000000 + 4 * k := by
            rw [hpc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have h2 : RustcValidation.RET_ADDR.toNat = 0x80000F00 := rfl
          rw [hEq, h2] at h1; omega
        have hW : readU32 st.mem st.pc = w := by
          rw [hmem, hpc]
          exact readU32_initStage3Mem_at prog k w (by rw [hProgLen]; omega)
            (by simp [prog, List.getElem?_append_left hkLt, hPreK])
        have hLo : 0x80000000 ≤ st.pc.toNat := by
          rw [hpc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hHi : st.pc.toNat + 4 ≤ 0x80001000 := by
          rw [hpc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        let refSt : Stage3State := { regs := getRegList rs }
        have hAgRef : ∀ r : BitVec 5, regKnown kn r = true → readReg3 st r = readReg3 refSt r := by
          intro r hr
          rw [hag r hr]; unfold readReg3 refSt getRegList
          by_cases h0 : (r == 0#5) = true <;> simp [h0]
        rcases evalCtAluStep_known_eq kn km w st refSt halu.1 hc hAgRef with ⟨rd, v, _, hRdNeRa, hKmEq, hEvSt, hEvRef⟩
        have hStep := stepStage3_eq_of_evalCtAluStep st w rd v hp hh ht hLo hHi hpmp hW hEvSt
        have hMeta :
            (stepStage3 st).privMode = PRIV_M ∧
            (stepStage3 st).halted = false ∧
            (stepStage3 st).trapped = false ∧
            (stepStage3 st).pmpcfg0 = 0#64 ∧
            (stepStage3 st).mem = initStage3Mem prog [] [] ∧
            (stepStage3 st).mcycle = st.mcycle + 1 ∧
            readReg3 (stepStage3 st) 1#5 = RustcValidation.RET_ADDR ∧
            (∀ r : BitVec 5, regKnown km r = true → readReg3 (stepStage3 st) r = getRegList (setRegList rs rd v) r) := by
          rw [hStep]
          have hReadWr : ∀ r : BitVec 5,
              readReg3 ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }) r =
                if r == 0#5 then 0#64 else if r == rd then v else readReg3 st r := by
            intro r; unfold readReg3 writeReg3
            by_cases hr0 : (r == 0#5) = true
            · by_cases hrd0 : (rd == 0#5) = true <;> simp [hr0]
            · by_cases hrd0 : (rd == 0#5) = true
              · have heq : rd = 0#5 := beq_iff_eq.mp hrd0; subst heq; simp [hr0]
              · simp only [hr0, hrd0, Bool.false_eq_true, ↓reduceIte]
          have hBase :
              ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).privMode = PRIV_M ∧
              ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).halted = false ∧
              ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).trapped = false ∧
              ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).pmpcfg0 = 0#64 ∧
              ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).mem = initStage3Mem prog [] [] ∧
              ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).mcycle = st.mcycle + 1 := by
            unfold writeReg3; by_cases h0 : (rd == 0#5) = true <;> simp [h0, hp, hh, ht, hpmp, hmem]
          refine ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2, ?_, ?_⟩
          · rw [hReadWr]; simp [beq_false_of_ne hRdNeRa.symm, hra]
          · intro r hr
            rw [hReadWr, getRegList_setRegList rs hrslen rd r v]
            rw [hKmEq] at hr
            rcases regKnown_setKnownMask kn rd r hr with rfl | rfl | hOld
            · simp
            · by_cases hr0 : (r == 0#5) = true <;> simp [hr0]
            · by_cases hr0 : (r == 0#5) = true
              · simp [hr0]
              · by_cases hrrd : (r == rd) = true
                · simp [hr0, hrrd]
                · simp [hr0, hrrd, hag r hOld]
        have hNextPc : (stepStage3 st).pc = MROM_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by
          rw [hStep, hpc]; apply BitVec.eq_of_toNat_eq
          simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hDrop1 : pre.drop (k + 1) = rest := by
          have := congrArg List.tail hdrop
          simpa [List.tail_drop] using this
        have hRec := ih (k + 1) km (setRegList rs rd v) (stepStage3 st) f' hDrop1 (by simp at hk ⊢; omega)
          (by simp at hf ⊢; omega) (by rw [setRegList_len]; exact hrslen) halu.2 hkn
          hMeta.1 hMeta.2.1 hMeta.2.2.1 hMeta.2.2.2.1 hMeta.2.2.2.2.1 hNextPc
          hMeta.2.2.2.2.2.2.1 hMeta.2.2.2.2.2.2.2
        dsimp only at hRec ⊢
        unfold execRv64Func
        simp only [hPcNe, Bool.false_eq_true, ↓reduceIte]
        have hEvRef' : evalCtAluStep { regs := getRegList rs } (decodeStage3 w) = some (rd, v) := hEvRef
        have hEvList : evalAluList (w :: rest) rs = evalAluList rest (setRegList rs rd v) := by
          simp only [evalAluList, hEvRef']
        rw [hEvList]
        refine ⟨hRec.1, hRec.2.1, hRec.2.2.1, ?_, hRec.2.2.2.2⟩
        rw [hRec.2.2.2.1, hMeta.2.2.2.2.2.1]; simp; omega

private def mkRegs1 (a0 : BitVec 64) : List (BitVec 64) :=
  (List.replicate 32 0#64).set 10 a0

private def mkRegs2 (a0 a1 : BitVec 64) : List (BitVec 64) :=
  ((List.replicate 32 0#64).set 10 a0).set 11 a1

private theorem execRv64Func_straightLine_eval1 (prog pre : List (BitVec 32)) (fuel : Nat)
    (known' : BitVec 32) (a0 expected : BitVec 64) (regs : BitVec 5 → BitVec 64)
    (hEqProg : prog = pre ++ [0x00008067#32])
    (hLen : 4 * (pre.length + 1) ≤ 0x0F00)
    (hFuel : pre.length + 1 ≤ fuel)
    (hAlu : pre.all isRelocFreeAluInstr = true)
    (hKn : checkBlockAluKnown 0x00000401#32 pre = some known')
    (hA0Kn : regKnown known' 10#5 = true)
    (hVal : getRegList (evalAluList pre (mkRegs1 a0)) 10#5 = expected)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR)
    (hA0 : regs 10#5 = a0) :
    let st' := execRv64Func fuel (mkRv64CallState prog regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = expected ∧ st'.mcycle = pre.length + 1 := by
  subst hEqProg
  have hAg : ∀ r : BitVec 5, regKnown 0x00000401#32 r = true →
      (if r == 0#5 then 0#64 else regs r) = getRegList (mkRegs1 a0) r := by
    intro r hr
    have hcases : r = 0#5 ∨ r = 10#5 := by
      revert r hr; decide
    rcases hcases with rfl | rfl
    · rfl
    · simp only [show (10#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hA0,
                 getRegList, mkRegs1]; rfl
  have hEv := execRv64Func_straightLine_eval pre fuel 0x00000401#32 known' (mkRegs1 a0) regs
    (by simp [mkRegs1]) hLen hFuel hAlu hKn hRa hAg
  dsimp only at hEv ⊢
  exact ⟨hEv.1, hEv.2.1, hEv.2.2.1, (hEv.2.2.2.2 10#5 hA0Kn).trans hVal, hEv.2.2.2.1⟩

private theorem execRv64Func_straightLine_eval2 (prog pre : List (BitVec 32)) (fuel : Nat)
    (known' : BitVec 32) (a0 a1 expected : BitVec 64) (regs : BitVec 5 → BitVec 64)
    (hEqProg : prog = pre ++ [0x00008067#32])
    (hLen : 4 * (pre.length + 1) ≤ 0x0F00)
    (hFuel : pre.length + 1 ≤ fuel)
    (hAlu : pre.all isRelocFreeAluInstr = true)
    (hKn : checkBlockAluKnown 0x00000C01#32 pre = some known')
    (hA0Kn : regKnown known' 10#5 = true)
    (hVal : getRegList (evalAluList pre (mkRegs2 a0 a1)) 10#5 = expected)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR)
    (hA0 : regs 10#5 = a0) (hA1 : regs 11#5 = a1) :
    let st' := execRv64Func fuel (mkRv64CallState prog regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = expected ∧ st'.mcycle = pre.length + 1 := by
  subst hEqProg
  have hAg : ∀ r : BitVec 5, regKnown 0x00000C01#32 r = true →
      (if r == 0#5 then 0#64 else regs r) = getRegList (mkRegs2 a0 a1) r := by
    intro r hr
    have hcases : r = 0#5 ∨ r = 10#5 ∨ r = 11#5 := by
      revert r hr; decide
    rcases hcases with rfl | rfl | rfl
    · rfl
    · simp only [show (10#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hA0,
                 getRegList, mkRegs2]; rfl
    · simp only [show (11#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hA1,
                 getRegList, mkRegs2]; rfl
  have hEv := execRv64Func_straightLine_eval pre fuel 0x00000C01#32 known' (mkRegs2 a0 a1) regs
    (by simp [mkRegs2]) hLen hFuel hAlu hKn hRa hAg
  dsimp only at hEv ⊢
  exact ⟨hEv.1, hEv.2.1, hEv.2.2.1, (hEv.2.2.2.2 10#5 hA0Kn).trans hVal, hEv.2.2.2.1⟩

/-! ### Section 3: Parameterized Executable Stage-1/2/3 Bare-Metal ROM Wrapper (`buildSplicedRom`) -/

/-- Pluggable 5-kernel bundle spliced into the executable Stage-1/2/3 bare-metal ROM wrapper. -/
structure KernelPack where
  napot4k  : List (BitVec 32)  -- `encode_pmp_napot_4k`
  wxLocked : List (BitVec 32)  -- `stage1_pmpcfg0_is_wx_locked`
  reqCap   : List (BitVec 32)  -- `syscall_required_cap`
  sysAuth  : List (BitVec 32)  -- `syscall_authorized`
  pteLeaf  : List (BitVec 32)  -- `sv39_pte_is_valid_leaf`

def KernelPack.totalInsns (p : KernelPack) : Nat :=
  p.napot4k.length + p.wxLocked.length + p.reqCap.length + p.sysAuth.length + p.pteLeaf.length

/-- Baseline 5-kernel pack: live `rustc 1.100.0` binaries (`64` insns / `256 B`). -/
def rustcKernelPack : KernelPack :=
  { napot4k  := rv64_encode_pmp_napot_4k_words
  , wxLocked := rv64_stage1_pmpcfg0_is_wx_locked_words
  , reqCap   := rv64_syscall_required_cap_words
  , sysAuth  := rv64_syscall_authorized_words
  , pteLeaf  := rv64_sv39_pte_is_valid_leaf_words }

/-- Superoptimized 5-kernel pack: certified branchless CT superopt winners (`35` insns / `140 B`, `-45.3%`). -/
def superoptKernelPack : KernelPack :=
  { napot4k  := opt_encode_pmp_napot_4k_words
  , wxLocked := opt_stage1_pmpcfg0_is_wx_locked_words
  , reqCap   := opt_syscall_required_cap_words
  , sysAuth  := opt_syscall_authorized_words
  , pteLeaf  := sv39_pte_is_valid_leaf_branchless_words }

/-- Fixed length (in 32-bit instructions) of the bare-metal Stage-1/2/3 splice wrapper driver. -/
def SPLICE_DRIVER_LEN : Nat := 74
/-- Word index of the error/fail halt handler inside `spliceDriver`. -/
def SPLICE_FAIL_IDX   : Nat := 69

def napotOff   (_p : KernelPack) : Nat := SPLICE_DRIVER_LEN
def wxOff      (p  : KernelPack) : Nat := SPLICE_DRIVER_LEN + p.napot4k.length
def reqCapOff  (p  : KernelPack) : Nat := SPLICE_DRIVER_LEN + p.napot4k.length + p.wxLocked.length
def sysAuthOff (p  : KernelPack) : Nat := SPLICE_DRIVER_LEN + p.napot4k.length + p.wxLocked.length + p.reqCap.length
def pteLeafOff (p  : KernelPack) : Nat := SPLICE_DRIVER_LEN + p.napot4k.length + p.wxLocked.length + p.reqCap.length + p.sysAuth.length

/-- Encode forward call `jal ra, +4*(targetIdx - callIdx)`. -/
def encCallFrom (callIdx targetIdx : Nat) : BitVec 32 :=
  encJal 1#5 (BitVec.ofNat 21 (4 * (targetIdx - callIdx)))

private def rX0 : BitVec 5 := 0#5
private def rT0 : BitVec 5 := 5#5
private def rS0 : BitVec 5 := 8#5
private def rS1 : BitVec 5 := 9#5
private def rA0 : BitVec 5 := 10#5
private def rA1 : BitVec 5 := 11#5
private def rS2 : BitVec 5 := 18#5

/-- Fixed-size (74-insn) bare-metal RV64GC Stage-1/2/3 driver invoking all 5 spliced subroutines
    across 10 live calls (4× `napot4k`, 1× `wxLocked`, hardware-locks `STAGE1_PMPCFG0`, then under
    LIVE LOCKED PMP calls 1× `reqCap`, 2× `sysAuth`, 2× `pteLeaf`), emits `"SPLICE_OK\n"` over
    NS16550A UART0 (`0x1000_0000`), and halts cleanly via `wfi; jal x0, -4`. -/
def spliceDriver (p : KernelPack) : List (BitVec 32) :=
  [ encAuipc rS1 0#20                                      -- 00: auipc s1, 0
  , encLui   rS2 1#20                                      -- 01: lui   s2, 1
  , encAddi  rA0 rS1 0#12                                  -- 02: addi  a0, s1, 0
  , encCallFrom 3 (napotOff p)                             -- 03: jal   ra, napotOff
  , encCsrrw rX0 rA0 CSR_PMPADDR0                          -- 04: csrrw x0, pmpaddr0, a0
  , encAdd   rS1 rS1 rS2                                   -- 05: add   s1, s1, s2
  , encAddi  rA0 rS1 0#12                                  -- 06: addi  a0, s1, 0
  , encCallFrom 7 (napotOff p)                             -- 07: jal   ra, napotOff
  , encCsrrw rX0 rA0 CSR_PMPADDR1                          -- 08: csrrw x0, pmpaddr1, a0
  , encAdd   rS1 rS1 rS2                                   -- 09: add   s1, s1, s2
  , encAddi  rA0 rS1 0#12                                  -- 10: addi  a0, s1, 0
  , encCallFrom 11 (napotOff p)                            -- 11: jal   ra, napotOff
  , encCsrrw rX0 rA0 CSR_PMPADDR2                          -- 12: csrrw x0, pmpaddr2, a0
  , encAdd   rS1 rS1 rS2                                   -- 13: add   s1, s1, s2
  , encAddi  rA0 rS1 0#12                                  -- 14: addi  a0, s1, 0
  , encCallFrom 15 (napotOff p)                            -- 15: jal   ra, napotOff
  , encCsrrw rX0 rA0 CSR_PMPADDR3                          -- 16: csrrw x0, pmpaddr3, a0
  , encLui   rS0 0x4DCE9#20                                -- 17: lui   s0, 0x4dce9
  , encSlli  rS0 rS0 1#6                                   -- 18: slli  s0, s0, 1
  , encAddi  rS0 rS0 0x818#12                              -- 19: addi  s0, s0, -2024 (STAGE1_PMPCFG0)
  , encAddi  rA0 rS0 0#12                                  -- 20: addi  a0, s0, 0
  , encCallFrom 21 (wxOff p)                               -- 21: jal   ra, wxOff
  , encBeq   rA0 rX0 (BitVec.ofNat 13 (4 * (SPLICE_FAIL_IDX - 22))) -- 22: beq a0, x0, fail
  , encCsrrw rX0 rS0 CSR_PMPCFG0                           -- 23: csrrw x0, pmpcfg0, s0 (LOCKED!)
  , encAddi  rA0 rX0 2#12                                  -- 24: addi  a0, x0, 2
  , encCallFrom 25 (reqCapOff p)                           -- 25: jal   ra, reqCapOff
  , encAddi  rT0 rX0 2#12                                  -- 26: addi  t0, x0, 2
  , encBne   rA0 rT0 (BitVec.ofNat 13 (4 * (SPLICE_FAIL_IDX - 27))) -- 27: bne a0, t0, fail
  , encAddi  rA0 rX0 3#12                                  -- 28: addi  a0, x0, 3
  , encAddi  rA1 rX0 2#12                                  -- 29: addi  a1, x0, 2
  , encCallFrom 30 (sysAuthOff p)                          -- 30: jal   ra, sysAuthOff
  , encAddi  rT0 rX0 1#12                                  -- 31: addi  t0, x0, 1
  , encBne   rA0 rT0 (BitVec.ofNat 13 (4 * (SPLICE_FAIL_IDX - 32))) -- 32: bne a0, t0, fail
  , encAddi  rA0 rX0 1#12                                  -- 33: addi  a0, x0, 1
  , encAddi  rA1 rX0 65#12                                 -- 34: addi  a1, x0, 65
  , encCallFrom 35 (sysAuthOff p)                          -- 35: jal   ra, sysAuthOff
  , encBne   rA0 rX0 (BitVec.ofNat 13 (4 * (SPLICE_FAIL_IDX - 36))) -- 36: bne a0, x0, fail
  , encLui   rA0 0x20000#20                                -- 37: lui   a0, 0x20000
  , encOri   rA0 rA0 0x017#12                              -- 38: ori   a0, a0, 0x17
  , encCallFrom 39 (pteLeafOff p)                          -- 39: jal   ra, pteLeafOff
  , encAddi  rT0 rX0 1#12                                  -- 40: addi  t0, x0, 1
  , encBne   rA0 rT0 (BitVec.ofNat 13 (4 * (SPLICE_FAIL_IDX - 41))) -- 41: bne a0, t0, fail
  , encLui   rA0 0x20000#20                                -- 42: lui   a0, 0x20000
  , encOri   rA0 rA0 0x015#12                              -- 43: ori   a0, a0, 0x15
  , encCallFrom 44 (pteLeafOff p)                          -- 44: jal   ra, pteLeafOff
  , encBne   rA0 rX0 (BitVec.ofNat 13 (4 * (SPLICE_FAIL_IDX - 45))) -- 45: bne a0, x0, fail
  , encLui   rA0 0x10000#20                                -- 46: lui   a0, 0x10000 (UART0_BASE)
  , encAddi  rA1 rX0 0x053#12                              -- 47: 'S'
  , encSb    rA0 rA1 0#12                                  -- 48
  , encAddi  rA1 rX0 0x050#12                              -- 49: 'P'
  , encSb    rA0 rA1 0#12                                  -- 50
  , encAddi  rA1 rX0 0x04C#12                              -- 51: 'L'
  , encSb    rA0 rA1 0#12                                  -- 52
  , encAddi  rA1 rX0 0x049#12                              -- 53: 'I'
  , encSb    rA0 rA1 0#12                                  -- 54
  , encAddi  rA1 rX0 0x043#12                              -- 55: 'C'
  , encSb    rA0 rA1 0#12                                  -- 56
  , encAddi  rA1 rX0 0x045#12                              -- 57: 'E'
  , encSb    rA0 rA1 0#12                                  -- 58
  , encAddi  rA1 rX0 0x05F#12                              -- 59: '_'
  , encSb    rA0 rA1 0#12                                  -- 60
  , encAddi  rA1 rX0 0x04F#12                              -- 61: 'O'
  , encSb    rA0 rA1 0#12                                  -- 62
  , encAddi  rA1 rX0 0x04B#12                              -- 63: 'K'
  , encSb    rA0 rA1 0#12                                  -- 64
  , encAddi  rA1 rX0 0x00A#12                              -- 65: '\n'
  , encSb    rA0 rA1 0#12                                  -- 66
  , encWfi                                                 -- 67: wfi
  , encJalBack4                                            -- 68: jal   x0, -4
  , encLui   rA0 0x10000#20                                -- 69: fail handler
  , encAddi  rA1 rX0 0x021#12                              -- 70: '!'
  , encSb    rA0 rA1 0#12                                  -- 71
  , encWfi                                                 -- 72
  , encJalBack4                                            -- 73
  ]

/-- Full contiguous bare-metal M-mode ROM image splicing `pack` directly behind `spliceDriver`. -/
def buildSplicedRom (p : KernelPack) : List (BitVec 32) :=
  spliceDriver p ++ p.napot4k ++ p.wxLocked ++ p.reqCap ++ p.sysAuth ++ p.pteLeaf

/-- Executable baseline ROM (`138` insns / `552 B`) containing all 5 live `rustc 1.100.0` kernels. -/
def baselineSplicedRom : List (BitVec 32) := buildSplicedRom rustcKernelPack

/-- Executable superoptimized ROM (`109` insns / `436 B`, `-29` insns / `-116 B`) containing all 5
    certified branchless constant-time superopt kernels. -/
def superoptSplicedRom : List (BitVec 32) := buildSplicedRom superoptKernelPack

/-- Expected NS16550A UART0 banner: ASCII `"SPLICE_OK\n"`. -/
def expectedSpliceUart : List (BitVec 8) :=
  [0x53#8, 0x50#8, 0x4C#8, 0x49#8, 0x43#8, 0x45#8, 0x5F#8, 0x4F#8, 0x4B#8, 0x0A#8]

/-- End-to-end observable UART + locked PMP + privilege/halt projection of a spliced Stage-1/2/3 ROM. -/
structure SpliceRomObservable where
  uartTx   : List (BitVec 8)
  pmpcfg0  : BitVec 64
  pmpaddr0 : BitVec 64
  pmpaddr1 : BitVec 64
  pmpaddr2 : BitVec 64
  pmpaddr3 : BitVec 64
  privMode : BitVec 2
  halted   : Bool
  trapped  : Bool
  deriving DecidableEq, Repr

def observeSplice (st : Stage3State) : SpliceRomObservable :=
  { uartTx   := st.uartTx
  , pmpcfg0  := st.pmpcfg0
  , pmpaddr0 := st.pmpaddr0
  , pmpaddr1 := st.pmpaddr1
  , pmpaddr2 := st.pmpaddr2
  , pmpaddr3 := st.pmpaddr3
  , privMode := st.privMode
  , halted   := st.halted
  , trapped  := st.trapped }

def expectedSpliceObs : SpliceRomObservable :=
  { uartTx   := expectedSpliceUart
  , pmpcfg0  := STAGE1_PMPCFG0
  , pmpaddr0 := STAGE1_PMPADDR0
  , pmpaddr1 := STAGE1_PMPADDR1
  , pmpaddr2 := STAGE1_PMPADDR2
  , pmpaddr3 := STAGE1_PMPADDR3
  , privMode := PRIV_M
  , halted   := true
  , trapped  := false }

/-! ### Section 4: Universal Compositional ROM-Splicing Equivalence & Compression/Speedup Proofs -/

/-- Exact specification bundle required for ANY `KernelPack` to splice soundly into `buildSplicedRom`. -/
structure KernelPackSpec (p : KernelPack) where
  fuelNapot   : Nat
  fuelWx      : Nat
  fuelReqCap  : Nat
  fuelSysAuth : Nat
  fuelPteLeaf : Nat
  lenBound    : 4 * (SPLICE_DRIVER_LEN + p.totalInsns) ≤ 0x1000
  relocNapot  : checkRelocFreeLeaf p.napot4k = true
  relocWx     : checkRelocFreeLeaf p.wxLocked = true
  relocReqCap : checkRelocFreeLeaf p.reqCap = true
  relocAuth   : checkRelocFreeLeaf p.sysAuth = true
  relocPte    : checkRelocFreeLeaf p.pteLeaf = true
  specNapot   : ∀ regs base, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = base →
    let st' := execRv64Func fuelNapot (mkRv64CallState p.napot4k regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = (((base &&& ~~~0x0FFF#64) >>> 2) ||| 0x01FF#64) &&& 0x003FFFFFFFFFFFFF#64
  specWx      : ∀ regs cfg, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = cfg →
    let st' := execRv64Func fuelWx (mkRv64CallState p.wxLocked regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (stage1Pmpcfg0IsWxLockedSpec cfg)
  specReqCap  : ∀ regs sid, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = sid →
    let st' := execRv64Func fuelReqCap (mkRv64CallState p.reqCap regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = (syscallRequiredCapSpec sid).zeroExtend 64
  specSysAuth : ∀ regs (caps : BitVec 8) sid, regs 1#5 = RustcValidation.RET_ADDR →
    regs 10#5 = caps.zeroExtend 64 → regs 11#5 = sid →
    let st' := execRv64Func fuelSysAuth (mkRv64CallState p.sysAuth regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (syscallAuthorizedSpec caps sid)
  specPte     : ∀ regs pte, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = pte →
    let st' := execRv64Func fuelPteLeaf (mkRv64CallState p.pteLeaf regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (pteValid pte && !pteReservedRW pte && pteIsLeaf pte)

/-- **Compositional Pack-Replacement Lemma (`kernelPackSpec_of_leafEquiv`):**
    Replacing ALL 5 kernels of any valid `packA` with any 5 relocation-free kernels in `packB`
    certified by `LeafFuncAbiEquiv` automatically transfers `KernelPackSpec`! -/
def kernelPackSpec_of_leafEquiv {pA pB : KernelPack} (hA : KernelPackSpec pA)
    (fuelNapotB fuelWxB fuelReqCapB fuelSysAuthB fuelPteLeafB : Nat)
    (hLenB : 4 * (SPLICE_DRIVER_LEN + pB.totalInsns) ≤ 0x1000)
    (hRN : checkRelocFreeLeaf pB.napot4k = true)
    (hRW : checkRelocFreeLeaf pB.wxLocked = true)
    (hRR : checkRelocFreeLeaf pB.reqCap = true)
    (hRA : checkRelocFreeLeaf pB.sysAuth = true)
    (hRP : checkRelocFreeLeaf pB.pteLeaf = true)
    (hEqN : LeafFuncAbiEquiv pA.napot4k pB.napot4k hA.fuelNapot fuelNapotB 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR))
    (hEqW : LeafFuncAbiEquiv pA.wxLocked pB.wxLocked hA.fuelWx fuelWxB 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR))
    (hEqR : LeafFuncAbiEquiv pA.reqCap pB.reqCap hA.fuelReqCap fuelReqCapB 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR))
    (hEqA : LeafFuncAbiEquiv pA.sysAuth pB.sysAuth hA.fuelSysAuth fuelSysAuthB 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ ∃ caps : BitVec 8, regs 10#5 = caps.zeroExtend 64))
    (hEqP : LeafFuncAbiEquiv pA.pteLeaf pB.pteLeaf hA.fuelPteLeaf fuelPteLeafB 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR)) :
    KernelPackSpec pB :=
  { fuelNapot := fuelNapotB, fuelWx := fuelWxB, fuelReqCap := fuelReqCapB
  , fuelSysAuth := fuelSysAuthB, fuelPteLeaf := fuelPteLeafB
  , lenBound := hLenB, relocNapot := hRN, relocWx := hRW, relocReqCap := hRR
  , relocAuth := hRA, relocPte := hRP
  , specNapot := fun regs base hRa hA0 =>
      let h1 := hA.specNapot regs base hRa hA0
      let h2 := hEqN.1 regs hRa
      ⟨h2.2.1, h2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.symm.trans h1.2.2.2⟩
  , specWx := fun regs cfg hRa hA0 =>
      let h1 := hA.specWx regs cfg hRa hA0
      let h2 := hEqW.1 regs hRa
      ⟨h2.2.1, h2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.symm.trans h1.2.2.2⟩
  , specReqCap := fun regs sid hRa hA0 =>
      let h1 := hA.specReqCap regs sid hRa hA0
      let h2 := hEqR.1 regs hRa
      ⟨h2.2.1, h2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.symm.trans h1.2.2.2⟩
  , specSysAuth := fun regs caps sid hRa hA0 hA1 =>
      let h1 := hA.specSysAuth regs caps sid hRa hA0 hA1
      let h2 := hEqA.1 regs ⟨hRa, caps, hA0⟩
      ⟨h2.2.1, h2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.symm.trans h1.2.2.2⟩
  , specPte := fun regs pte hRa hA0 =>
      let h1 := hA.specPte regs pte hRa hA0
      let h2 := hEqP.1 regs hRa
      ⟨h2.2.1, h2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.symm.trans h1.2.2.2⟩ }

/-- Lightweight call-site specification bundle capturing the exact 10 live driver call contracts
    (output values + cycle counts) required to prove `buildSplicedRom p` boots cleanly and emits
    `"SPLICE_OK\n"` under hardware-locked Stage-1 PMP. Instantiable BOTH from universal
    `KernelPackSpec` (via `kernelPackCallSpec_of_universal`) AND directly for compact browser
    `kernel.wasm` verification. -/
structure KernelPackCallSpec (p : KernelPack) (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : Nat) where
  fuelNapot   : Nat
  fuelWx      : Nat
  fuelReqCap  : Nat
  fuelSysAuth : Nat
  fuelPteLeaf : Nat
  lenBound    : 4 * (SPLICE_DRIVER_LEN + p.totalInsns) ≤ 0x1000
  relocNapot  : checkRelocFreeLeaf p.napot4k = true
  relocWx     : checkRelocFreeLeaf p.wxLocked = true
  relocReqCap : checkRelocFreeLeaf p.reqCap = true
  relocAuth   : checkRelocFreeLeaf p.sysAuth = true
  relocPte    : checkRelocFreeLeaf p.pteLeaf = true
  call1 : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 0x80000000#64 →
    let st' := execRv64Func fuelNapot (mkRv64CallState p.napot4k regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = STAGE1_PMPADDR0 ∧ st'.mcycle = c1
  call2 : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 0x80001000#64 →
    let st' := execRv64Func fuelNapot (mkRv64CallState p.napot4k regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = STAGE1_PMPADDR1 ∧ st'.mcycle = c2
  call3 : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 0x80002000#64 →
    let st' := execRv64Func fuelNapot (mkRv64CallState p.napot4k regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = STAGE1_PMPADDR2 ∧ st'.mcycle = c3
  call4 : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 0x80003000#64 →
    let st' := execRv64Func fuelNapot (mkRv64CallState p.napot4k regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = STAGE1_PMPADDR3 ∧ st'.mcycle = c4
  call5 : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = STAGE1_PMPCFG0 →
    let st' := execRv64Func fuelWx (mkRv64CallState p.wxLocked regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = 1#64 ∧ st'.mcycle = c5
  call6 : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 2#64 →
    let st' := execRv64Func fuelReqCap (mkRv64CallState p.reqCap regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = 2#64 ∧ st'.mcycle = c6
  call7 : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 3#64 → regs 11#5 = 2#64 →
    let st' := execRv64Func fuelSysAuth (mkRv64CallState p.sysAuth regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = 1#64 ∧ st'.mcycle = c7
  call8 : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 1#64 → regs 11#5 = 65#64 →
    let st' := execRv64Func fuelSysAuth (mkRv64CallState p.sysAuth regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = 0#64 ∧ st'.mcycle = c8
  call9 : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 0x20000017#64 →
    let st' := execRv64Func fuelPteLeaf (mkRv64CallState p.pteLeaf regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = 1#64 ∧ st'.mcycle = c9
  call10 : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 0x20000015#64 →
    let st' := execRv64Func fuelPteLeaf (mkRv64CallState p.pteLeaf regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = 0#64 ∧ st'.mcycle = c10

private theorem decodeStage3_encJal_ra (off : BitVec 21) (hEven : off.getLsbD 0 = false) :
    decodeStage3 (encJal 1#5 off) = .base (.jal 1#5 off) := by
  let w : BitVec 32 := encJal 1#5 off
  have hwBit : ∀ k, w.getLsbD k =
      (off.extractLsb' 20 1 ++ off.extractLsb' 1 10 ++ off.extractLsb' 11 1 ++
       off.extractLsb' 12 8 ++ 1#5 ++ 0b1101111#7).getLsbD k := fun _ => rfl
  have hOp : w.extractLsb' 0 7 = 0b1101111#7 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [hwBit, BitVec.getLsbD_append]
    simp only [hi, ↓reduceIte]
  have hRd : w.extractLsb' 7 5 = 1#5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and]
    rw [hwBit, BitVec.getLsbD_append]
    have hge : ¬ (7 + i < 7) := by omega
    simp only [hge, ↓reduceIte]
    rw [BitVec.getLsbD_append]
    have heq : 7 + i - 7 = i := by omega
    simp only [heq, hi, ↓reduceIte]
  have hNeWfi : (w == encWfi) = false := by
    apply beq_false_of_ne; intro h; have := congrArg (fun x => x.extractLsb' 0 7) h
    rw [hOp] at this; revert this; decide
  have hNeMret : (w == encMret) = false := by
    apply beq_false_of_ne; intro h; have := congrArg (fun x => x.extractLsb' 0 7) h
    rw [hOp] at this; revert this; decide
  have hNeEcall : (w == encEcall) = false := by
    apply beq_false_of_ne; intro h; have := congrArg (fun x => x.extractLsb' 0 7) h
    rw [hOp] at this; revert this; decide
  have hNeSret : (w == encSret) = false := by
    apply beq_false_of_ne; intro h; have := congrArg (fun x => x.extractLsb' 0 7) h
    rw [hOp] at this; revert this; decide
  change decodeStage3 w = .base (.jal 1#5 off)
  unfold decodeStage3 decode
  dsimp only
  simp only [hOp, hRd, hNeWfi, hNeMret, hNeEcall, hNeSret,
             show (0b1101111#7 == 0b0001111#7) = false by decide,
             show (0b1101111#7 == 0b1110011#7) = false by decide,
             show (0b1101111#7 == 0b0110011#7) = false by decide,
             show (0b1101111#7 == 0b0011011#7) = false by decide,
             show (0b1101111#7 == 0b0111011#7) = false by decide,
             show (0b1101111#7 == 0b0110111#7) = false by decide,
             show (0b1101111#7 == 0b0010111#7) = false by decide,
             Bool.false_and, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  apply congrArg Stage3Instr.base
  apply congrArg (Instr.jal 1#5)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h0 : i = 0
  · subst h0
    rw [BitVec.getLsbD_append]
    simp only [show (0 : Nat) < 1 by omega, ↓reduceIte, hEven]
    rfl
  · by_cases h11 : i < 11
    · rw [BitVec.getLsbD_append]
      have h1 : ¬ (i < 1) := by omega
      simp only [h1, ↓reduceIte]
      rw [BitVec.getLsbD_append]
      have h2 : i - 1 < 10 := by omega
      simp only [h2, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
      rw [hwBit, BitVec.getLsbD_append]
      have h4 : ¬ (21 + (i - 1) < 7) := by omega
      simp only [h4, ↓reduceIte]
      rw [BitVec.getLsbD_append]
      have h5 : ¬ (21 + (i - 1) - 7 < 5) := by omega
      simp only [h5, ↓reduceIte]
      rw [BitVec.getLsbD_append]
      have h6 : ¬ (21 + (i - 1) - 7 - 5 < 8) := by omega
      simp only [h6, ↓reduceIte]
      rw [BitVec.getLsbD_append]
      have h7 : ¬ (21 + (i - 1) - 7 - 5 - 8 < 1) := by omega
      simp only [h7, ↓reduceIte]
      rw [BitVec.getLsbD_append]
      have h8 : 21 + (i - 1) - 7 - 5 - 8 - 1 < 10 := by omega
      have h9 : 1 + (21 + (i - 1) - 7 - 5 - 8 - 1) = i := by omega
      simp only [h8, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, h9]
    · by_cases h12 : i < 12
      · have hi11 : i = 11 := by omega
        subst hi11
        rw [BitVec.getLsbD_append]; simp only [show ¬(11 < 1) by omega, ↓reduceIte]
        rw [BitVec.getLsbD_append]; simp only [show ¬(11 - 1 < 10) by omega, ↓reduceIte]
        rw [BitVec.getLsbD_append]; simp only [show (11 - 1 - 10 < 1) by omega, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
        rw [hwBit, BitVec.getLsbD_append]; simp only [show ¬(20 + (11 - 1 - 10) < 7) by omega, ↓reduceIte]
        rw [BitVec.getLsbD_append]; simp only [show ¬(20 + (11 - 1 - 10) - 7 < 5) by omega, ↓reduceIte]
        rw [BitVec.getLsbD_append]; simp only [show ¬(20 + (11 - 1 - 10) - 7 - 5 < 8) by omega, ↓reduceIte]
        rw [BitVec.getLsbD_append]; simp only [show (20 + (11 - 1 - 10) - 7 - 5 - 8 < 1) by omega, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
      · by_cases h20 : i < 20
        · rw [BitVec.getLsbD_append]; simp only [show ¬(i < 1) by omega, ↓reduceIte]
          rw [BitVec.getLsbD_append]; simp only [show ¬(i - 1 < 10) by omega, ↓reduceIte]
          rw [BitVec.getLsbD_append]; simp only [show ¬(i - 1 - 10 < 1) by omega, ↓reduceIte]
          rw [BitVec.getLsbD_append]
          have h4 : i - 1 - 10 - 1 < 8 := by omega
          simp only [h4, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]
          rw [hwBit, BitVec.getLsbD_append]; simp only [show ¬(12 + (i - 1 - 10 - 1) < 7) by omega, ↓reduceIte]
          rw [BitVec.getLsbD_append]; simp only [show ¬(12 + (i - 1 - 10 - 1) - 7 < 5) by omega, ↓reduceIte]
          rw [BitVec.getLsbD_append]
          have h8 : 12 + (i - 1 - 10 - 1) - 7 - 5 < 8 := by omega
          have h9 : 12 + (12 + (i - 1 - 10 - 1) - 7 - 5) = i := by omega
          simp only [h8, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, h9]
        · have hi20 : i = 20 := by omega
          subst hi20
          rw [BitVec.getLsbD_append]; simp only [show ¬(20 < 1) by omega, ↓reduceIte]
          rw [BitVec.getLsbD_append]; simp only [show ¬(20 - 1 < 10) by omega, ↓reduceIte]
          rw [BitVec.getLsbD_append]; simp only [show ¬(20 - 1 - 10 < 1) by omega, ↓reduceIte]
          rw [BitVec.getLsbD_append]; simp only [show ¬(20 - 1 - 10 - 1 < 8) by omega, ↓reduceIte, BitVec.getLsbD_extractLsb']
          rw [hwBit, BitVec.getLsbD_append]; simp only [show ¬(31 + (20 - 1 - 10 - 1 - 8) < 7) by omega, ↓reduceIte]
          rw [BitVec.getLsbD_append]; simp only [show ¬(31 + (20 - 1 - 10 - 1 - 8) - 7 < 5) by omega, ↓reduceIte]
          rw [BitVec.getLsbD_append]; simp only [show ¬(31 + (20 - 1 - 10 - 1 - 8) - 7 - 5 < 8) by omega, ↓reduceIte]
          rw [BitVec.getLsbD_append]; simp only [show ¬(31 + (20 - 1 - 10 - 1 - 8) - 7 - 5 - 8 < 1) by omega, ↓reduceIte]
          rw [BitVec.getLsbD_append]; simp only [show ¬(31 + (20 - 1 - 10 - 1 - 8) - 7 - 5 - 8 - 1 < 10) by omega, ↓reduceIte, BitVec.getLsbD_extractLsb']
          rfl

private theorem stepStage3_mmode_exec_fetch (st : Stage3State) (w : BitVec 32)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : CtMModePmpReady st) (hW : readU32 st.mem st.pc = w) :
    st.stopped = false ∧
    bumpWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } ∧
    translateStage3 { st with mcycle := st.mcycle + 1 } st.pc 4 .exec = .ok st.pc ∧
    inDramRange st.pc 4 = true ∧
    readU32 st.mem st.pc = w :=
  let ⟨hb, ht, hd⟩ := stepStage3_fetch_mmode_pmpAllow st hPriv hLo hHi hPmp.1
  ⟨hH, hb, ht, hd, hW⟩

private theorem runStage3_halted_eq (k n : Nat) (st : Stage3State)
    (hHalt : (runStage3 k st).halted = true) (hLe : k ≤ n) :
    runStage3 n st = runStage3 k st := by
  have hStay : ∀ m (s : Stage3State), s.halted = true → runStage3 m s = s := by
    intro m; induction m with
    | zero => intro s _; rfl
    | succ j ih =>
      intro s hs
      have h1 : stepStage3 s = s := by rw [stepStage3, Stage3State.stopped, hs]; rfl
      simp only [runStage3, h1]; exact ih s hs
  have hSplit : n = k + (n - k) := by omega
  rw [hSplit, runStage3_add]
  exact hStay (n - k) (runStage3 k st) hHalt

private theorem pmpAllow8_stage1_uart_write (st : Stage3State)
    (hCfg : st.pmpcfg0 = STAGE1_PMPCFG0)
    (hA0 : st.pmpaddr0 = STAGE1_PMPADDR0) (hA1 : st.pmpaddr1 = STAGE1_PMPADDR1)
    (hA2 : st.pmpaddr2 = STAGE1_PMPADDR2) (hA3 : st.pmpaddr3 = STAGE1_PMPADDR3) :
    pmpAllow8Range st PRIV_M UART0_BASE 1 PMP_W = true := by
  change pmpAllow8 st PRIV_M UART0_BASE PMP_W = true
  unfold pmpAllow8
  rw [hCfg, hA0, hA1, hA2, hA3]
  rw [pmpAllow8_eq_pmpAllowRaw_when_hi_off PRIV_M STAGE1_PMPCFG0 _ _ _ _ _ _ _ _ UART0_BASE PMP_W
        (by decide) (by decide) (by decide) (by decide)]
  decide

private theorem stepStage3_mmode_sb_uart_dec (st : Stage3State) (w : BitVec 32) (b : BitVec 8)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : CtMModePmpReady st)
    (hMp : st.mstatus.getLsbD 17 = false)
    (hCfg : st.pmpcfg0 = STAGE1_PMPCFG0)
    (hA0 : st.pmpaddr0 = STAGE1_PMPADDR0) (hA1 : st.pmpaddr1 = STAGE1_PMPADDR1)
    (hA2 : st.pmpaddr2 = STAGE1_PMPADDR2) (hA3 : st.pmpaddr3 = STAGE1_PMPADDR3)
    (hW : readU32 st.mem st.pc = w)
    (hDec : decodeStage3 w = .base (.sb rA0 rA1 0#12))
    (hBase : readReg3 st rA0 = UART0_BASE)
    (hByte : (readReg3 st rA1).extractLsb' 0 8 = b) :
    stepStage3 st = { st with mcycle := st.mcycle + 1, uartTx := st.uartTx ++ [b], pc := st.pc + 4#64 } := by
  have ⟨hc, hb, ht, hd, hw⟩ := stepStage3_mmode_exec_fetch st w hPriv hH hT hLo hHi hPmp hW
  unfold stepStage3
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, ht, hd, Bool.not_true, hw, hDec]
  let st1 : Stage3State := { st with mcycle := st.mcycle + 1 }
  have hVa : readReg3 st1 rA0 + (0#12).signExtend 64 = UART0_BASE := by
    have hr : readReg3 st1 rA0 = UART0_BASE := hBase
    rw [hr]; decide
  have hTrUart : translateStage3 st1 UART0_BASE 1 .write = .ok UART0_BASE := by
    have hp : pmpAllow8Range st1 PRIV_M UART0_BASE 1 PMP_W = true :=
      pmpAllow8_stage1_uart_write st1 hCfg hA0 hA1 hA2 hA3
    cases hst : st with
    | mk pc regs mem pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 mstatus mtvec mepc mcause mtval satp mcycle mmuWalks privMode uartTx halted trapped =>
      rw [hst] at hPriv; simp only at hPriv; subst hPriv
      dsimp only [st1] at hp ⊢; rw [hst] at hp ⊢
      change (if pmpAllow8Range _ PRIV_M UART0_BASE 1 PMP_W then TransResult.ok UART0_BASE else TransResult.accessFault) = _
      rw [hp]; rfl
  have hValB : (readReg3 st1 rA1).extractLsb' 0 8 = b := hByte
  have hMp1 : st1.mstatus.getLsbD 17 = false := hMp
  have hBd : bumpDataWalk st1 = bumpWalk st1 := by unfold bumpDataWalk bumpWalk; rw [effectivePriv_of_mprv hMp1]
  have hVw : st1.dataView = st1 := by unfold Stage3State.dataView; rw [effectivePriv_of_mprv hMp1]
  change (match translateStage3 (bumpDataWalk st1).dataView (readReg3 st1 rA0 + (0#12).signExtend 64) 1 .write with
          | .pageFault => trap3 (bumpDataWalk st1) CAUSE_STORE_PAGE_FAULT (readReg3 st1 rA0 + (0#12).signExtend 64)
          | .accessFault => trap3 (bumpDataWalk st1) CAUSE_STORE_FAULT
              (accessFaultAddr3 (bumpDataWalk st1).dataView (readReg3 st1 rA0 + (0#12).signExtend 64) 1 .write)
          | .misaligned => trap3 (bumpDataWalk st1) CAUSE_STORE_MISALIGNED (readReg3 st1 rA0 + (0#12).signExtend 64)
          | .ok pa =>
            match (if pa == UART0_BASE then
                     some { bumpDataWalk st1 with uartTx := (bumpDataWalk st1).uartTx ++ [(readReg3 st1 rA1).extractLsb' 0 8] }
                   else if UART0_BASE < pa && pa < UART0_BASE + 8#64 then
                     some (bumpDataWalk st1)
                   else if inDram pa then
                     some { bumpDataWalk st1 with mem := writeByte (bumpDataWalk st1).mem pa ((readReg3 st1 rA1).extractLsb' 0 8) }
                   else none) with
            | some st2 => { st2 with pc := st.pc + 4#64 }
            | none => trap3 (bumpDataWalk st1) CAUSE_STORE_FAULT (readReg3 st1 rA0 + (0#12).signExtend 64)) = _
  rw [hBd, hb, hVw, hVa, hTrUart, hValB]
  simp

private theorem stepStage3_mmode_sb_uart (st : Stage3State) (b : BitVec 8)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : CtMModePmpReady st)
    (hMp : st.mstatus.getLsbD 17 = false)
    (hCfg : st.pmpcfg0 = STAGE1_PMPCFG0)
    (hA0 : st.pmpaddr0 = STAGE1_PMPADDR0) (hA1 : st.pmpaddr1 = STAGE1_PMPADDR1)
    (hA2 : st.pmpaddr2 = STAGE1_PMPADDR2) (hA3 : st.pmpaddr3 = STAGE1_PMPADDR3)
    (hW : readU32 st.mem st.pc = encSb rA0 rA1 0#12)
    (hBase : readReg3 st rA0 = UART0_BASE)
    (hByte : (readReg3 st rA1).extractLsb' 0 8 = b) :
    stepStage3 st = { st with mcycle := st.mcycle + 1, uartTx := st.uartTx ++ [b], pc := st.pc + 4#64 } :=
  stepStage3_mmode_sb_uart_dec st (encSb rA0 rA1 0#12) b hPriv hH hT hLo hHi hPmp hMp hCfg hA0 hA1 hA2 hA3 hW
    (by decide) hBase hByte

private theorem spliceDriver_len (p : KernelPack) : (spliceDriver p).length = SPLICE_DRIVER_LEN := rfl

private theorem buildSplicedRom_len (p : KernelPack) :
    (buildSplicedRom p).length = SPLICE_DRIVER_LEN + p.totalInsns := by
  simp only [buildSplicedRom, KernelPack.totalInsns, List.length_append, spliceDriver_len]
  omega

private theorem buildSplicedRom_driver_get (p : KernelPack) (i : Nat) (hi : i < SPLICE_DRIVER_LEN) :
    (buildSplicedRom p)[i]? = (spliceDriver p)[i]? := by
  unfold buildSplicedRom
  simp only [List.append_assoc]
  rw [List.getElem?_append_left (by rw [spliceDriver_len]; exact hi)]

private theorem buildSplicedRom_napot_slice (p : KernelPack) :
    ∀ j w, p.napot4k[j]? = some w → (buildSplicedRom p)[napotOff p + j]? = some w := by
  intro j w hj
  have hlt : j < p.napot4k.length := (List.getElem?_eq_some_iff.mp hj).1
  unfold buildSplicedRom napotOff
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [spliceDriver_len]; omega)]
  rw [List.getElem?_append_left (by rw [spliceDriver_len]; omega)]
  simpa [spliceDriver_len] using hj

private theorem buildSplicedRom_wx_slice (p : KernelPack) :
    ∀ j w, p.wxLocked[j]? = some w → (buildSplicedRom p)[wxOff p + j]? = some w := by
  intro j w hj
  have hlt : j < p.wxLocked.length := (List.getElem?_eq_some_iff.mp hj).1
  unfold buildSplicedRom wxOff
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [spliceDriver_len]; omega)]
  rw [List.getElem?_append_right (by rw [spliceDriver_len]; omega)]
  rw [List.getElem?_append_left (by rw [spliceDriver_len]; omega)]
  have hidx : SPLICE_DRIVER_LEN + p.napot4k.length + j - (spliceDriver p).length - p.napot4k.length = j := by
    rw [spliceDriver_len]; omega
  rw [hidx]; exact hj

private theorem buildSplicedRom_reqCap_slice (p : KernelPack) :
    ∀ j w, p.reqCap[j]? = some w → (buildSplicedRom p)[reqCapOff p + j]? = some w := by
  intro j w hj
  have hlt : j < p.reqCap.length := (List.getElem?_eq_some_iff.mp hj).1
  unfold buildSplicedRom reqCapOff
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [spliceDriver_len]; omega)]
  rw [List.getElem?_append_right (by rw [spliceDriver_len]; omega)]
  rw [List.getElem?_append_right (by rw [spliceDriver_len]; omega)]
  rw [List.getElem?_append_left (by rw [spliceDriver_len]; omega)]
  have hidx : SPLICE_DRIVER_LEN + p.napot4k.length + p.wxLocked.length + j -
      (spliceDriver p).length - p.napot4k.length - p.wxLocked.length = j := by
    rw [spliceDriver_len]; omega
  rw [hidx]; exact hj

private theorem buildSplicedRom_sysAuth_slice (p : KernelPack) :
    ∀ j w, p.sysAuth[j]? = some w → (buildSplicedRom p)[sysAuthOff p + j]? = some w := by
  intro j w hj
  have hlt : j < p.sysAuth.length := (List.getElem?_eq_some_iff.mp hj).1
  unfold buildSplicedRom sysAuthOff
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [spliceDriver_len]; omega)]
  rw [List.getElem?_append_right (by rw [spliceDriver_len]; omega)]
  rw [List.getElem?_append_right (by rw [spliceDriver_len]; omega)]
  rw [List.getElem?_append_right (by rw [spliceDriver_len]; omega)]
  rw [List.getElem?_append_left (by rw [spliceDriver_len]; omega)]
  have hidx : SPLICE_DRIVER_LEN + p.napot4k.length + p.wxLocked.length + p.reqCap.length + j -
      (spliceDriver p).length - p.napot4k.length - p.wxLocked.length - p.reqCap.length = j := by
    rw [spliceDriver_len]; omega
  rw [hidx]; exact hj

private theorem buildSplicedRom_pteLeaf_slice (p : KernelPack) :
    ∀ j w, p.pteLeaf[j]? = some w → (buildSplicedRom p)[pteLeafOff p + j]? = some w := by
  intro j w hj
  have hlt : j < p.pteLeaf.length := (List.getElem?_eq_some_iff.mp hj).1
  unfold buildSplicedRom pteLeafOff
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by rw [spliceDriver_len]; omega)]
  rw [List.getElem?_append_right (by rw [spliceDriver_len]; omega)]
  rw [List.getElem?_append_right (by rw [spliceDriver_len]; omega)]
  rw [List.getElem?_append_right (by rw [spliceDriver_len]; omega)]
  rw [List.getElem?_append_right (by rw [spliceDriver_len]; omega)]
  have hidx : SPLICE_DRIVER_LEN + p.napot4k.length + p.wxLocked.length + p.reqCap.length + p.sysAuth.length + j -
      (spliceDriver p).length - p.napot4k.length - p.wxLocked.length - p.reqCap.length - p.sysAuth.length = j := by
    rw [spliceDriver_len]; omega
  rw [hidx]; exact hj

/-- Clean named-field driver invariant propagated symbolically across `spliceDriver`. -/
private structure DriverInv (p : KernelPack) (st : Stage3State) (idx cyc : Nat) : Prop where
  pc     : st.pc = MROM_BASE + BitVec.ofNat 64 (4 * idx)
  priv   : st.privMode = PRIV_M
  halted : st.halted = false
  trap   : st.trapped = false
  mem    : st.mem = initStage3Mem (buildSplicedRom p) [] []
  mcycle : st.mcycle = cyc
  pmpRdy : CtMModePmpReady st
  mprv   : st.mstatus.getLsbD 17 = false

private structure StepRegRes (p : KernelPack) (st : Stage3State) (idx cyc : Nat)
    (rd : BitVec 5) (v : BitVec 64) : Prop where
  inv   : DriverInv p (stepStage3 st) (idx + 1) (cyc + 1)
  regs  : ∀ r : BitVec 5, readReg3 (stepStage3 st) r = if r == 0#5 then 0#64 else if r == rd then v else readReg3 st r
  sysFr : SysFramePreserved st (stepStage3 st)
  pmpEq : PmpRegsEq (stepStage3 st) st

private theorem StepRegRes.read_eq {p st idx cyc rd v} (h : StepRegRes p st idx cyc rd v)
    (hNe0 : (rd == 0#5) = false) : readReg3 (stepStage3 st) rd = v := by
  have := h.regs rd
  simp only [hNe0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at this
  exact this

private theorem StepRegRes.read_ne {p st idx cyc rd v} (h : StepRegRes p st idx cyc rd v)
    (r : BitVec 5) (hNe0 : (r == 0#5) = false) (hNeRd : (r == rd) = false) :
    readReg3 (stepStage3 st) r = readReg3 st r := by
  have := h.regs r
  simp only [hNe0, hNeRd, Bool.false_eq_true, ↓reduceIte] at this
  exact this

private structure CallSubRes (p : KernelPack) (st : Stage3State) (callIdx cyc subSteps : Nat)
    (expectedA0 : BitVec 64) : Prop where
  inv   : DriverInv p (runStage3 (1 + subSteps) st) (callIdx + 1) (cyc + 1 + subSteps)
  a0    : readReg3 (runStage3 (1 + subSteps) st) rA0 = expectedA0
  cs    : ∀ r : BitVec 5, isCalleeSavedReg r = true → r ≠ 1#5 → readReg3 (runStage3 (1 + subSteps) st) r = readReg3 st r
  sysFr : SysFramePreserved st (runStage3 (1 + subSteps) st)
  pmpEq : PmpRegsEq (runStage3 (1 + subSteps) st) st

private theorem run_driver_jal_sub (p : KernelPack) (sub : List (BitVec 32))
    (callIdx targetOff fuel cyc subSteps : Nat) (st : Stage3State) (expectedA0 : BitVec 64)
    (hLenRom : 4 * (SPLICE_DRIVER_LEN + p.totalInsns) ≤ 0x1000)
    (hCallLt : callIdx + 1 < SPLICE_DRIVER_LEN)
    (hTgtGe : SPLICE_DRIVER_LEN ≤ targetOff)
    (hTgtHi : targetOff + sub.length ≤ SPLICE_DRIVER_LEN + p.totalInsns)
    (hSlice : ∀ j w, sub[j]? = some w → (buildSplicedRom p)[targetOff + j]? = some w)
    (hReloc : checkRelocFreeLeaf sub = true)
    (hInv : DriverInv p st callIdx cyc)
    (hWord : (spliceDriver p)[callIdx]? = some (encCallFrom callIdx targetOff))
    (hSpec :
      let refRegs : BitVec 5 → BitVec 64 := fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st r
      let st' := execRv64Func fuel (mkRv64CallState sub refRegs)
      st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = expectedA0)
    (hSubCyc :
      let refRegs : BitVec 5 → BitVec 64 := fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st r
      (execRv64Func fuel (mkRv64CallState sub refRegs)).mcycle = subSteps) :
    CallSubRes p st callIdx cyc subSteps expectedA0 := by
  have hRomLen : 4 * (buildSplicedRom p).length ≤ 0x1000 := by rw [buildSplicedRom_len]; exact hLenRom
  have hM : MROM_BASE.toNat = 0x80000000 := rfl
  have hLo : 0x80000000 ≤ st.pc.toNat := by
    rw [hInv.pc, BitVec.toNat_add, hM, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hHi : st.pc.toNat + 4 ≤ 0x80001000 := by
    rw [hInv.pc, BitVec.toNat_add, hM, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hW : readU32 st.mem st.pc = encCallFrom callIdx targetOff := by
    rw [hInv.mem, hInv.pc]
    exact readU32_initStage3Mem_at (buildSplicedRom p) callIdx _ hRomLen
      ((buildSplicedRom_driver_get p callIdx (by omega)).trans hWord)
  have hEven : (BitVec.ofNat 21 (4 * (targetOff - callIdx))).getLsbD 0 = false := by
    rw [BitVec.getLsbD_ofNat]
    simp only [show (0 : Nat) < 21 by omega, decide_true, Bool.true_and, Nat.testBit_zero,
               show 4 * (targetOff - callIdx) % 2 = 0 by omega]
    rfl
  have hDec : decodeStage3 (encCallFrom callIdx targetOff) =
      .base (.jal 1#5 (BitVec.ofNat 21 (4 * (targetOff - callIdx)))) :=
    decodeStage3_encJal_ra _ hEven
  have hSign : (BitVec.ofNat 21 (4 * (targetOff - callIdx))).signExtend 64 =
      BitVec.ofNat 64 (4 * (targetOff - callIdx)) := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · apply BitVec.eq_of_toNat_eq
      have hLt21 : 4 * (targetOff - callIdx) < 2 ^ 21 := by omega
      have hLt64 : 4 * (targetOff - callIdx) < 2 ^ 64 := by omega
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt21, Nat.mod_eq_of_lt hLt64]
    · rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : 4 * (targetOff - callIdx) / 2 ^ 20 = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
  have hRetPc : st.pc + 4#64 = MROM_BASE + BitVec.ofNat 64 (4 * (callIdx + 1)) := by
    rw [hInv.pc]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hM]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  have hSubPc : st.pc + (BitVec.ofNat 21 (4 * (targetOff - callIdx))).signExtend 64 =
      MROM_BASE + BitVec.ofNat 64 (4 * targetOff) := by
    rw [hSign, hInv.pc]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hM]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have ⟨hc, hb, ht, hd, hw⟩ := stepStage3_mmode_exec_fetch st _ hInv.priv hInv.halted hInv.trap hLo hHi hInv.pmpRdy hW
  let subBase := MROM_BASE + BitVec.ofNat 64 (4 * targetOff)
  let retAddr := MROM_BASE + BitVec.ofNat 64 (4 * (callIdx + 1))
  have hStepJal : stepStage3 st =
      { writeReg3 { st with mcycle := st.mcycle + 1 } 1#5 retAddr with pc := subBase } := by
    unfold stepStage3
    simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, ht, hd, Bool.not_true, hw, hDec]
    rw [hRetPc, hSubPc, mrom_word_aligned targetOff]; rfl
  let st1 := stepStage3 st
  have hSt1Priv : st1.privMode = PRIV_M := by dsimp only [st1]; rw [hStepJal]; exact hInv.priv
  have hSt1Halt : st1.halted = false := by dsimp only [st1]; rw [hStepJal]; exact hInv.halted
  have hSt1Trap : st1.trapped = false := by dsimp only [st1]; rw [hStepJal]; exact hInv.trap
  have hSt1Pc : st1.pc = subBase := by dsimp only [st1]; rw [hStepJal]
  have hSt1Mem : st1.mem = st.mem := by dsimp only [st1]; rw [hStepJal]; rfl
  have hSt1Cyc : st1.mcycle = st.mcycle + 1 := by dsimp only [st1]; rw [hStepJal]; rfl
  have hSt1Ra : readReg3 st1 1#5 = retAddr := by
    dsimp only [st1]; rw [hStepJal]; unfold readReg3 writeReg3
    simp only [show (1#5 == 0#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have hSt1Regs : ∀ r : BitVec 5, r ≠ 1#5 → readReg3 st1 r = readReg3 st r := by
    intro r hr; dsimp only [st1]; rw [hStepJal]; unfold readReg3 writeReg3
    by_cases h0 : (r == 0#5) = true
    · simp only [h0, ↓reduceIte]
    · have h0f : (r == 0#5) = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, show (1#5 == 0#5) = false by decide, beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]
  have hSt1Sys : SysFramePreserved st st1 := by
    dsimp only [st1]; rw [hStepJal]; exact sysFramePreserved_refl _
  have hSt1Pmp : PmpRegsEq st1 st := by
    dsimp only [st1]; rw [hStepJal]; exact pmpRegsEq_refl _
  have hRefEq : (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st1 r) =
      (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st r) := by
    funext r
    by_cases h1 : (r == 1#5) = true
    · simp only [h1, ↓reduceIte]
    · have h1f : (r == 1#5) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte, hSt1Regs r (fun heq => h1 (beq_iff_eq.mpr heq))]
  have hSubNat : subBase.toNat = 0x80000000 + 4 * targetOff := by
    simp only [subBase, BitVec.toNat_add, BitVec.toNat_ofNat, hM]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hRetNat : retAddr.toNat = 0x80000000 + 4 * (callIdx + 1) := by
    simp only [retAddr, BitVec.toNat_add, BitVec.toNat_ofNat, hM]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hCodeSub : ctCodeAt st1.mem subBase sub := by
    rw [hSt1Mem, hInv.mem]
    exact ctCodeAt_initStage3Mem_slice (buildSplicedRom p) sub targetOff hRomLen hSlice
  have hSim := exec_spliced_subroutine_refines_execRv64Func sub fuel subBase retAddr st1
    hReloc hSt1Priv hSt1Halt hSt1Trap hSt1Pc (by omega) (by omega) (mrom_word_aligned (callIdx + 1))
    (.inl (mrom_word_aligned targetOff)) (Or.inl (by omega))
    hSt1Ra (ctMModePmpReady_of_pmpRegsEq hSt1Pmp hInv.pmpRdy) hCodeSub
  dsimp only at hSim hSpec hSubCyc
  rw [hRefEq] at hSim
  have hRunSplit : runStage3 (1 + subSteps) st = execUntilRet retAddr fuel st1 := by
    rw [runStage3_add 1 subSteps st, ← hSubCyc]
    exact hSim.2.2
  have hPcEnd : (execUntilRet retAddr fuel st1).pc = retAddr := by
    rcases hSim.1.pcRel with ⟨_, hL⟩ | ⟨idx, hIdx, hR, _⟩
    · exact hL
    · exfalso
      have hLenS : 4 * sub.length ≤ 0x0F00 := by
        unfold checkRelocFreeLeaf at hReloc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hReloc; exact hReloc.1.2
      have h1 : (execRv64Func fuel (mkRv64CallState sub
          (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st r))).pc.toNat =
          0x80000000 + 4 * idx := by
        rw [hR]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h2 : RustcValidation.RET_ADDR.toNat = 0x80000F00 := rfl
      rw [hSpec.1, h2] at h1; omega
  have hPmpEnd : PmpRegsEq (execUntilRet retAddr fuel st1) st := pmpRegsEq_trans hSim.1.pmpEq hSt1Pmp
  exact
    { inv := by
        rw [hRunSplit]
        exact
          { pc := hPcEnd
          , priv := hSim.1.lPriv
          , halted := hSim.1.lHalted
          , trap := hSim.1.lTrap
          , mem := hSim.1.lMem.trans (hSt1Mem.trans hInv.mem)
          , mcycle := by rw [hSim.1.cycEq, hSt1Cyc, hInv.mcycle, hSubCyc]
          , pmpRdy := ctMModePmpReady_of_pmpRegsEq hPmpEnd hInv.pmpRdy
          , mprv := by
              rw [hSim.1.lMst]; dsimp only [st1]; rw [hStepJal]
              exact hInv.mprv }
    , a0 := by rw [hRunSplit]; exact (hSim.1.regsEq 10#5 (by decide)).trans hSpec.2.2.2
    , cs := fun r hrcs hrne => by rw [hRunSplit]; exact (hSim.1.csEq r hrcs hrne).trans (hSt1Regs r hrne)
    , sysFr := by rw [hRunSplit]; exact sysFramePreserved_trans hSt1Sys hSim.1.sysFr
    , pmpEq := by rw [hRunSplit]; exact hPmpEnd }

private theorem step_driver_reg (p : KernelPack) (idx cyc : Nat) (w : BitVec 32)
    (rd : BitVec 5) (v : BitVec 64) (st : Stage3State)
    (hLenRom : 4 * (SPLICE_DRIVER_LEN + p.totalInsns) ≤ 0x1000)
    (hIdxLt : idx < SPLICE_DRIVER_LEN)
    (hInv : DriverInv p st idx cyc)
    (hWord : (spliceDriver p)[idx]? = some w)
    (hEval : evalCtAluStep st (decodeStage3 w) = some (rd, v)) :
    StepRegRes p st idx cyc rd v := by
  have hRomLen : 4 * (buildSplicedRom p).length ≤ 0x1000 := by rw [buildSplicedRom_len]; exact hLenRom
  have hM : MROM_BASE.toNat = 0x80000000 := rfl
  have hLo : 0x80000000 ≤ st.pc.toNat := by
    rw [hInv.pc, BitVec.toNat_add, hM, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hHi : st.pc.toNat + 4 ≤ 0x80001000 := by
    rw [hInv.pc, BitVec.toNat_add, hM, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hW : readU32 st.mem st.pc = w := by
    rw [hInv.mem, hInv.pc]
    exact readU32_initStage3Mem_at (buildSplicedRom p) idx w hRomLen
      ((buildSplicedRom_driver_get p idx hIdxLt).trans hWord)
  have hStep := stepStage3_eq_of_evalCtAluStep_pmpAllow st w rd v hInv.priv hInv.halted hInv.trap hLo hHi hInv.pmpRdy.1 hW hEval
  have hNextPc : st.pc + 4#64 = MROM_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hInv.pc]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hM]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  have hMeta :
      (stepStage3 st).pc = MROM_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      (stepStage3 st).privMode = PRIV_M ∧
      (stepStage3 st).halted = false ∧
      (stepStage3 st).trapped = false ∧
      (stepStage3 st).mem = initStage3Mem (buildSplicedRom p) [] [] ∧
      (stepStage3 st).mcycle = cyc + 1 ∧
      SysFramePreserved st (stepStage3 st) ∧
      PmpRegsEq (stepStage3 st) st := by
    rw [hStep, hNextPc]
    unfold writeReg3 SysFramePreserved PmpRegsEq
    by_cases h0 : rd == 0#5 <;> simp [h0, hInv.priv, hInv.halted, hInv.trap, hInv.mem, hInv.mcycle]
  refine
    { inv :=
        { pc := hMeta.1, priv := hMeta.2.1, halted := hMeta.2.2.1, trap := hMeta.2.2.2.1
        , mem := hMeta.2.2.2.2.1, mcycle := hMeta.2.2.2.2.2.1
        , pmpRdy := ctMModePmpReady_of_pmpRegsEq hMeta.2.2.2.2.2.2.2 hInv.pmpRdy
        , mprv := by rw [hStep]; unfold writeReg3; split <;> exact hInv.mprv }
    , regs := fun r => by
        rw [hStep]
        unfold readReg3 writeReg3
        by_cases hr0 : (r == 0#5) = true
        · by_cases hrd0 : (rd == 0#5) = true <;> simp [hr0]
        · by_cases hrd0 : (rd == 0#5) = true
          · have := beq_iff_eq.mp hrd0; subst this; simp [hr0]
          · simp only [hr0, hrd0, Bool.false_eq_true, ↓reduceIte]
    , sysFr := hMeta.2.2.2.2.2.2.1
    , pmpEq := hMeta.2.2.2.2.2.2.2 }

private theorem step_driver_csrrw (p : KernelPack) (idx cyc : Nat) (rs1 : BitVec 5) (csr : BitVec 12)
    (st : Stage3State)
    (hLenRom : 4 * (SPLICE_DRIVER_LEN + p.totalInsns) ≤ 0x1000)
    (hIdxLt : idx < SPLICE_DRIVER_LEN)
    (hInv : DriverInv p st idx cyc)
    (hWord : (spliceDriver p)[idx]? = some (encCsrrw rX0 rs1 csr))
    (hDec : decodeStage3 (encCsrrw rX0 rs1 csr) = .base (.csrrw rX0 rs1 csr))
    (hRw : csrReadOnly csr = false) (hEx : csrExists csr = true) :
    stepStage3 st = { writeCsr3 { st with mcycle := st.mcycle + 1 } csr (readReg3 st rs1) with
                      pc := MROM_BASE + BitVec.ofNat 64 (4 * (idx + 1)) } := by
  have hRomLen : 4 * (buildSplicedRom p).length ≤ 0x1000 := by rw [buildSplicedRom_len]; exact hLenRom
  have hM : MROM_BASE.toNat = 0x80000000 := rfl
  have hLo : 0x80000000 ≤ st.pc.toNat := by
    rw [hInv.pc, BitVec.toNat_add, hM, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hHi : st.pc.toNat + 4 ≤ 0x80001000 := by
    rw [hInv.pc, BitVec.toNat_add, hM, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hW : readU32 st.mem st.pc = encCsrrw rX0 rs1 csr := by
    rw [hInv.mem, hInv.pc]
    exact readU32_initStage3Mem_at (buildSplicedRom p) idx _ hRomLen
      ((buildSplicedRom_driver_get p idx hIdxLt).trans hWord)
  have ⟨hc, hb, ht, hd, hw⟩ := stepStage3_mmode_exec_fetch st _ hInv.priv hInv.halted hInv.trap hLo hHi hInv.pmpRdy hW
  have hMin : decide (PRIV_M < csrMinPriv csr) = false := by
    apply decide_eq_false
    rw [BitVec.lt_def]
    have hP : PRIV_M.toNat = 3 := rfl
    have hLt := (csrMinPriv csr).isLt
    omega
  have hNextPc : st.pc + 4#64 = MROM_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hInv.pc]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hM]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  unfold stepStage3
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, ht, hd, Bool.not_true, hw, hDec]
  have hPr : ∀ q : BitVec 2, decide (PRIV_M < q) = false := by decide
  simp only [hInv.priv, hPr, hRw, hEx, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hNextPc, rX0, writeReg3, beq_self_eq_true]
  rfl

private theorem step_driver_assert_branch (p : KernelPack) (idx cyc : Nat) (w : BitVec 32)
    (rs1 rs2 : BitVec 5) (off : BitVec 13) (isBeq : Bool) (st : Stage3State)
    (hLenRom : 4 * (SPLICE_DRIVER_LEN + p.totalInsns) ≤ 0x1000)
    (hIdxLt : idx < SPLICE_DRIVER_LEN)
    (hInv : DriverInv p st idx cyc)
    (hWord : (spliceDriver p)[idx]? = some w)
    (hDec : decodeStage3 w = if isBeq then .base (.beq rs1 rs2 off) else .base (.bne rs1 rs2 off))
    (hNotTaken : (if isBeq then readReg3 st rs1 == readReg3 st rs2 else readReg3 st rs1 != readReg3 st rs2) = false) :
    stepStage3 st = { st with mcycle := st.mcycle + 1, pc := MROM_BASE + BitVec.ofNat 64 (4 * (idx + 1)) } ∧
    DriverInv p (stepStage3 st) (idx + 1) (cyc + 1) := by
  have hRomLen : 4 * (buildSplicedRom p).length ≤ 0x1000 := by rw [buildSplicedRom_len]; exact hLenRom
  have hM : MROM_BASE.toNat = 0x80000000 := rfl
  have hLo : 0x80000000 ≤ st.pc.toNat := by
    rw [hInv.pc, BitVec.toNat_add, hM, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hHi : st.pc.toNat + 4 ≤ 0x80001000 := by
    rw [hInv.pc, BitVec.toNat_add, hM, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hW : readU32 st.mem st.pc = w := by
    rw [hInv.mem, hInv.pc]
    exact readU32_initStage3Mem_at (buildSplicedRom p) idx w hRomLen
      ((buildSplicedRom_driver_get p idx hIdxLt).trans hWord)
  have ⟨hc, hb, ht, hd, hw⟩ := stepStage3_mmode_exec_fetch st w hInv.priv hInv.halted hInv.trap hLo hHi hInv.pmpRdy hW
  have hNextPc : st.pc + 4#64 = MROM_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hInv.pc]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hM]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  have hEq : stepStage3 st = { st with mcycle := st.mcycle + 1, pc := MROM_BASE + BitVec.ofNat 64 (4 * (idx + 1)) } := by
    cases isBeq
    · simp only [Bool.false_eq_true, ↓reduceIte] at hDec hNotTaken
      unfold stepStage3
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, ht, hd, Bool.not_true, hw, hDec]
      have hnt : (readReg3 { st with mcycle := st.mcycle + 1 } rs1 != readReg3 { st with mcycle := st.mcycle + 1 } rs2) = false := hNotTaken
      simp only [hnt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hNextPc]
    · simp only [↓reduceIte] at hDec hNotTaken
      unfold stepStage3
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, ht, hd, Bool.not_true, hw, hDec]
      have hnt : (readReg3 { st with mcycle := st.mcycle + 1 } rs1 == readReg3 { st with mcycle := st.mcycle + 1 } rs2) = false := hNotTaken
      simp only [hnt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hNextPc]
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact { pc := rfl, priv := hInv.priv, halted := hInv.halted, trap := hInv.trap
        , mem := hInv.mem, mcycle := by dsimp only; rw [hInv.mcycle]
        , pmpRdy := ctMModePmpReady_of_pmpRegsEq (pmpRegsEq_refl st) hInv.pmpRdy, mprv := hInv.mprv }

private structure UartEmitInv (p : KernelPack) (st : Stage3State) (idx cyc : Nat) (tx : List (BitVec 8)) : Prop where
  inv   : DriverInv p st idx cyc
  uart  : st.uartTx = tx
  cfg   : st.pmpcfg0 = STAGE1_PMPCFG0
  pa0   : st.pmpaddr0 = STAGE1_PMPADDR0
  pa1   : st.pmpaddr1 = STAGE1_PMPADDR1
  pa2   : st.pmpaddr2 = STAGE1_PMPADDR2
  pa3   : st.pmpaddr3 = STAGE1_PMPADDR3
  a0    : readReg3 st rA0 = UART0_BASE

private theorem run_driver_emit_uart_byte (p : KernelPack) (idx cyc : Nat) (ch : BitVec 12) (b : BitVec 8)
    (tx : List (BitVec 8)) (st : Stage3State)
    (hLenRom : 4 * (SPLICE_DRIVER_LEN + p.totalInsns) ≤ 0x1000)
    (hIdxLt : idx + 1 < SPLICE_DRIVER_LEN)
    (hU : UartEmitInv p st idx cyc tx)
    (hW0 : (spliceDriver p)[idx]? = some (encAddi rA1 rX0 ch))
    (hW1 : (spliceDriver p)[idx + 1]? = some (encSb rA0 rA1 0#12))
    (hDec0 : decodeStage3 (encAddi rA1 rX0 ch) = .base (.addi rA1 rX0 ch))
    (hByteEq : (0#64 + ch.signExtend 64).extractLsb' 0 8 = b) :
    UartEmitInv p (runStage3 2 st) (idx + 2) (cyc + 2) (tx ++ [b]) := by
  have hEv0 : evalCtAluStep st (decodeStage3 (encAddi rA1 rX0 ch)) = some (rA1, 0#64 + ch.signExtend 64) := by
    rw [hDec0]; rfl
  have hS0 := step_driver_reg p idx cyc (encAddi rA1 rX0 ch) rA1 (0#64 + ch.signExtend 64) st
    hLenRom (by omega) hU.inv hW0 hEv0
  let s1 := stepStage3 st
  have hCfg1 : s1.pmpcfg0 = STAGE1_PMPCFG0 := hS0.pmpEq.1.trans hU.cfg
  have hA01 : s1.pmpaddr0 = STAGE1_PMPADDR0 := hS0.pmpEq.2.1.trans hU.pa0
  have hA11 : s1.pmpaddr1 = STAGE1_PMPADDR1 := hS0.pmpEq.2.2.1.trans hU.pa1
  have hA21 : s1.pmpaddr2 = STAGE1_PMPADDR2 := hS0.pmpEq.2.2.2.1.trans hU.pa2
  have hA31 : s1.pmpaddr3 = STAGE1_PMPADDR3 := hS0.pmpEq.2.2.2.2.1.trans hU.pa3
  have hRomLen : 4 * (buildSplicedRom p).length ≤ 0x1000 := by rw [buildSplicedRom_len]; exact hLenRom
  have hM : MROM_BASE.toNat = 0x80000000 := rfl
  have hLo1 : 0x80000000 ≤ s1.pc.toNat := by
    rw [hS0.inv.pc, BitVec.toNat_add, hM, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hHi1 : s1.pc.toNat + 4 ≤ 0x80001000 := by
    rw [hS0.inv.pc, BitVec.toNat_add, hM, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hWSb : readU32 s1.mem s1.pc = encSb rA0 rA1 0#12 := by
    rw [hS0.inv.mem, hS0.inv.pc]
    exact readU32_initStage3Mem_at (buildSplicedRom p) (idx + 1) _ hRomLen
      ((buildSplicedRom_driver_get p (idx + 1) hIdxLt).trans hW1)
  have hRa0_1 : readReg3 s1 rA0 = UART0_BASE := (hS0.read_ne rA0 (by decide) (by decide)).trans hU.a0
  have hRa1_1 : readReg3 s1 rA1 = 0#64 + ch.signExtend 64 := hS0.read_eq (by decide)
  have hS1 := stepStage3_mmode_sb_uart s1 b hS0.inv.priv hS0.inv.halted hS0.inv.trap hLo1 hHi1 hS0.inv.pmpRdy hS0.inv.mprv
    hCfg1 hA01 hA11 hA21 hA31 hWSb hRa0_1 (by rw [hRa1_1]; exact hByteEq)
  have hPc2 : s1.pc + 4#64 = MROM_BASE + BitVec.ofNat 64 (4 * (idx + 2)) := by
    rw [hS0.inv.pc]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hM]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  change UartEmitInv p (stepStage3 s1) (idx + 2) (cyc + 2) (tx ++ [b])
  rw [hS1]
  exact
    { inv :=
        { pc := hPc2, priv := hS0.inv.priv, halted := hS0.inv.halted, trap := hS0.inv.trap
        , mem := hS0.inv.mem, mcycle := by dsimp only; rw [hS0.inv.mcycle]
        , pmpRdy := ctMModePmpReady_of_pmpRegsEq (pmpRegsEq_refl s1) hS0.inv.pmpRdy, mprv := hS0.inv.mprv }
    , uart := by dsimp only; rw [hS0.sysFr.1, hU.uart]
    , cfg := hCfg1, pa0 := hA01, pa1 := hA11, pa2 := hA21, pa3 := hA31, a0 := hRa0_1 }

/-- Exact dynamic cycle sum across all 10 spliced subroutine calls for any `KernelPack`. -/
def packCallCycles (p : KernelPack) (hSpec : KernelPackSpec p)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : Nat) : Prop :=
  (∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 0x80000000#64 →
    (execRv64Func hSpec.fuelNapot (mkRv64CallState p.napot4k regs)).mcycle = c1) ∧
  (∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 0x80001000#64 →
    (execRv64Func hSpec.fuelNapot (mkRv64CallState p.napot4k regs)).mcycle = c2) ∧
  (∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 0x80002000#64 →
    (execRv64Func hSpec.fuelNapot (mkRv64CallState p.napot4k regs)).mcycle = c3) ∧
  (∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 0x80003000#64 →
    (execRv64Func hSpec.fuelNapot (mkRv64CallState p.napot4k regs)).mcycle = c4) ∧
  (∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = STAGE1_PMPCFG0 →
    (execRv64Func hSpec.fuelWx (mkRv64CallState p.wxLocked regs)).mcycle = c5) ∧
  (∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 2#64 →
    (execRv64Func hSpec.fuelReqCap (mkRv64CallState p.reqCap regs)).mcycle = c6) ∧
  (∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 3#64 → regs 11#5 = 2#64 →
    (execRv64Func hSpec.fuelSysAuth (mkRv64CallState p.sysAuth regs)).mcycle = c7) ∧
  (∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 1#64 → regs 11#5 = 65#64 →
    (execRv64Func hSpec.fuelSysAuth (mkRv64CallState p.sysAuth regs)).mcycle = c8) ∧
  (∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 0x20000017#64 →
    (execRv64Func hSpec.fuelPteLeaf (mkRv64CallState p.pteLeaf regs)).mcycle = c9) ∧
  (∀ regs, regs 1#5 = RustcValidation.RET_ADDR → regs 10#5 = 0x20000015#64 →
    (execRv64Func hSpec.fuelPteLeaf (mkRv64CallState p.pteLeaf regs)).mcycle = c10)

private structure Phase1Done (p : KernelPack) (st : Stage3State) (cyc : Nat) : Prop where
  inv  : DriverInv p st 24 cyc
  uart : st.uartTx = []
  cfg  : st.pmpcfg0 = STAGE1_PMPCFG0
  pa0  : st.pmpaddr0 = STAGE1_PMPADDR0
  pa1  : st.pmpaddr1 = STAGE1_PMPADDR1
  pa2  : st.pmpaddr2 = STAGE1_PMPADDR2
  pa3  : st.pmpaddr3 = STAGE1_PMPADDR3

private structure Phase1aDone (p : KernelPack) (st : Stage3State) (cyc : Nat) : Prop where
  inv  : DriverInv p st 13 cyc
  s1   : readReg3 st rS1 = 0x80002000#64
  s2   : readReg3 st rS2 = 0x1000#64
  uart : st.uartTx = []
  cfg  : st.pmpcfg0 = 0#64
  pa0  : st.pmpaddr0 = STAGE1_PMPADDR0
  pa1  : st.pmpaddr1 = STAGE1_PMPADDR1
  pa2  : st.pmpaddr2 = STAGE1_PMPADDR2

private theorem spliced_rom_phase1a_pmp012 (p : KernelPack)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : Nat)
    (hCall : KernelPackCallSpec p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10)
    (st0 : Stage3State) (hInv0 : DriverInv p st0 0 0)
    (hCfg0 : st0.pmpcfg0 = 0#64) (hUart0 : st0.uartTx = []) :
    Phase1aDone p (runStage3 (13 + c1 + c2 + c3) st0) (13 + c1 + c2 + c3) := by
  have hLen := hCall.lenBound
  -- idx 0: auipc s1, 0 -> s1 = 0x8000_0000
  have h0 := step_driver_reg p 0 0 (encAuipc rS1 0#20) rS1 0x80000000#64 st0 hLen (by decide) hInv0 rfl
    (by rw [show decodeStage3 (encAuipc rS1 0#20) = .base (.auipc rS1 0#20) from rfl]
        dsimp only [evalCtAluStep]; rw [hInv0.pc]; decide)
  let st1 := stepStage3 st0
  have hS1_1 : readReg3 st1 rS1 = 0x80000000#64 := h0.read_eq (by decide)
  -- idx 1: lui s2, 1 -> s2 = 0x1000
  have h1 := step_driver_reg p 1 1 (encLui rS2 1#20) rS2 0x1000#64 st1 hLen (by decide) h0.inv rfl
    (by rw [show decodeStage3 (encLui rS2 1#20) = .base (.lui rS2 1#20) from rfl]; rfl)
  let st2 := stepStage3 st1
  have hS1_2 : readReg3 st2 rS1 = 0x80000000#64 := (h1.read_ne rS1 (by decide) (by decide)).trans hS1_1
  have hS2_2 : readReg3 st2 rS2 = 0x1000#64 := h1.read_eq (by decide)
  -- idx 2: addi a0, s1, 0
  have h2 := step_driver_reg p 2 2 (encAddi rA0 rS1 0#12) rA0 0x80000000#64 st2 hLen (by decide) h1.inv rfl
    (by rw [show decodeStage3 (encAddi rA0 rS1 0#12) = .base (.addi rA0 rS1 0#12) from rfl]
        dsimp only [evalCtAluStep]; rw [hS1_2]; rfl)
  let st3 := stepStage3 st2
  have hA0_3 : readReg3 st3 rA0 = 0x80000000#64 := h2.read_eq (by decide)
  have hS1_3 : readReg3 st3 rS1 = 0x80000000#64 := (h2.read_ne rS1 (by decide) (by decide)).trans hS1_2
  have hS2_3 : readReg3 st3 rS2 = 0x1000#64 := (h2.read_ne rS2 (by decide) (by decide)).trans hS2_2
  have hCfg3 : st3.pmpcfg0 = 0#64 := h2.pmpEq.1.trans (h1.pmpEq.1.trans (h0.pmpEq.1.trans hCfg0))
  have hUart3 : st3.uartTx = [] := h2.sysFr.1.trans (h1.sysFr.1.trans (h0.sysFr.1.trans hUart0))
  -- idx 3: Call 1 napot4k(0x8000_0000) -> STAGE1_PMPADDR0
  have hC1 := hCall.call1 (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st3 r) rfl hA0_3
  have hCall1 := run_driver_jal_sub p p.napot4k 3 (napotOff p) hCall.fuelNapot 3 c1 st3 STAGE1_PMPADDR0
    hLen (by decide) (Nat.le_refl _) (by unfold napotOff KernelPack.totalInsns; omega)
    (buildSplicedRom_napot_slice p) hCall.relocNapot h2.inv rfl
    ⟨hC1.1, hC1.2.1, hC1.2.2.1, hC1.2.2.2.1⟩ hC1.2.2.2.2
  let st4 := runStage3 (1 + c1) st3
  have hCfg4 : st4.pmpcfg0 = 0#64 := hCall1.pmpEq.1.trans hCfg3
  have hUart4 : st4.uartTx = [] := hCall1.sysFr.1.trans hUart3
  have hS1_4 : readReg3 st4 rS1 = 0x80000000#64 := (hCall1.cs rS1 (by decide) (by decide)).trans hS1_3
  have hS2_4 : readReg3 st4 rS2 = 0x1000#64 := (hCall1.cs rS2 (by decide) (by decide)).trans hS2_3
  have hA0_4 : readReg3 st4 rA0 = STAGE1_PMPADDR0 := hCall1.a0
  -- idx 4: csrrw x0, pmpaddr0, a0
  have hCsr4 := step_driver_csrrw p 4 (3 + 1 + c1) rA0 CSR_PMPADDR0 st4 hLen (by decide) hCall1.inv rfl (by decide) (by decide) (by decide)
  let st5 := stepStage3 st4
  have hSt5Def : st5 = { st4 with mcycle := st4.mcycle + 1, pmpaddr0 := STAGE1_PMPADDR0,
                                  pc := MROM_BASE + BitVec.ofNat 64 (4 * 5) } := by
    dsimp only [st5]; rw [hCsr4, hA0_4]
    unfold writeCsr3; simp only [hCfg4, show (CSR_PMPADDR0 == CSR_MSTATUS) = false by decide,
      show (CSR_PMPADDR0 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR0 == CSR_MEPC) = false by decide,
      show (CSR_PMPADDR0 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR0 == CSR_MTVAL) = false by decide,
      show (CSR_PMPADDR0 == CSR_PMPCFG0) = false by decide, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
      show pmpAddrLocked8 0#64 ⟨0, by decide⟩ = false by decide,
      show STAGE1_PMPADDR0 &&& 0x003FFFFFFFFFFFFF#64 = STAGE1_PMPADDR0 by decide]
  have hInv5 : DriverInv p st5 5 (5 + c1) := by
    rw [hSt5Def]
    exact { pc := rfl, priv := hCall1.inv.priv, halted := hCall1.inv.halted, trap := hCall1.inv.trap
          , mem := hCall1.inv.mem, mcycle := by dsimp only; rw [hCall1.inv.mcycle]; omega
          , pmpRdy := ctMModePmpReady_of_pmpOff _ hCfg4, mprv := hCall1.inv.mprv }
  -- idx 5..8: add s1, s1, s2; addi a0, s1, 0; Call 2 napot4k(0x8000_1000); csrrw pmpaddr1
  have hS1_5 : readReg3 st5 rS1 = 0x80000000#64 := by rw [hSt5Def]; exact hS1_4
  have hS2_5 : readReg3 st5 rS2 = 0x1000#64 := by rw [hSt5Def]; exact hS2_4
  have h5 := step_driver_reg p 5 (5 + c1) (encAdd rS1 rS1 rS2) rS1 0x80001000#64 st5 hLen (by decide) hInv5 rfl
    (by rw [show decodeStage3 (encAdd rS1 rS1 rS2) = .base (.add rS1 rS1 rS2) from rfl]
        dsimp only [evalCtAluStep]; rw [hS1_5, hS2_5]; rfl)
  let st6 := stepStage3 st5
  have hS1_6 : readReg3 st6 rS1 = 0x80001000#64 := h5.read_eq (by decide)
  have hS2_6 : readReg3 st6 rS2 = 0x1000#64 := (h5.read_ne rS2 (by decide) (by decide)).trans hS2_5
  have h6 := step_driver_reg p 6 (5 + c1 + 1) (encAddi rA0 rS1 0#12) rA0 0x80001000#64 st6 hLen (by decide) h5.inv rfl
    (by rw [show decodeStage3 (encAddi rA0 rS1 0#12) = .base (.addi rA0 rS1 0#12) from rfl]
        dsimp only [evalCtAluStep]; rw [hS1_6]; rfl)
  let st7 := stepStage3 st6
  have hA0_7 : readReg3 st7 rA0 = 0x80001000#64 := h6.read_eq (by decide)
  have hS1_7 : readReg3 st7 rS1 = 0x80001000#64 := (h6.read_ne rS1 (by decide) (by decide)).trans hS1_6
  have hS2_7 : readReg3 st7 rS2 = 0x1000#64 := (h6.read_ne rS2 (by decide) (by decide)).trans hS2_6
  have hC2 := hCall.call2 (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st7 r) rfl hA0_7
  have hCall2 := run_driver_jal_sub p p.napot4k 7 (napotOff p) hCall.fuelNapot (5 + c1 + 1 + 1) c2 st7 STAGE1_PMPADDR1
    hLen (by decide) (Nat.le_refl _) (by unfold napotOff KernelPack.totalInsns; omega)
    (buildSplicedRom_napot_slice p) hCall.relocNapot h6.inv rfl
    ⟨hC2.1, hC2.2.1, hC2.2.2.1, hC2.2.2.2.1⟩ hC2.2.2.2.2
  let st8 := runStage3 (1 + c2) st7
  have hPmpEq8_5 : PmpRegsEq st8 st5 := pmpRegsEq_trans hCall2.pmpEq (pmpRegsEq_trans h6.pmpEq h5.pmpEq)
  have hCfg8 : st8.pmpcfg0 = 0#64 := hPmpEq8_5.1.trans (by rw [hSt5Def]; exact hCfg4)
  have hPa0_8 : st8.pmpaddr0 = STAGE1_PMPADDR0 := hPmpEq8_5.2.1.trans (by rw [hSt5Def])
  have hUart8 : st8.uartTx = [] := hCall2.sysFr.1.trans (h6.sysFr.1.trans (h5.sysFr.1.trans (by rw [hSt5Def]; exact hUart4)))
  have hS1_8 : readReg3 st8 rS1 = 0x80001000#64 := (hCall2.cs rS1 (by decide) (by decide)).trans hS1_7
  have hS2_8 : readReg3 st8 rS2 = 0x1000#64 := (hCall2.cs rS2 (by decide) (by decide)).trans hS2_7
  have hA0_8 : readReg3 st8 rA0 = STAGE1_PMPADDR1 := hCall2.a0
  have hCsr8 := step_driver_csrrw p 8 (5 + c1 + 1 + 1 + 1 + c2) rA0 CSR_PMPADDR1 st8 hLen (by decide) hCall2.inv rfl (by decide) (by decide) (by decide)
  let st9 := stepStage3 st8
  have hSt9Def : st9 = { st8 with mcycle := st8.mcycle + 1, pmpaddr1 := STAGE1_PMPADDR1,
                                  pc := MROM_BASE + BitVec.ofNat 64 (4 * 9) } := by
    dsimp only [st9]; rw [hCsr8, hA0_8]
    unfold writeCsr3; simp only [hCfg8, show (CSR_PMPADDR1 == CSR_MSTATUS) = false by decide,
      show (CSR_PMPADDR1 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR1 == CSR_MEPC) = false by decide,
      show (CSR_PMPADDR1 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR1 == CSR_MTVAL) = false by decide,
      show (CSR_PMPADDR1 == CSR_PMPCFG0) = false by decide, show (CSR_PMPADDR1 == CSR_PMPADDR0) = false by decide,
      beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
      show pmpAddrLocked8 0#64 ⟨1, by decide⟩ = false by decide,
      show STAGE1_PMPADDR1 &&& 0x003FFFFFFFFFFFFF#64 = STAGE1_PMPADDR1 by decide]
  have hInv9 : DriverInv p st9 9 (9 + c1 + c2) := by
    rw [hSt9Def]
    exact { pc := rfl, priv := hCall2.inv.priv, halted := hCall2.inv.halted, trap := hCall2.inv.trap
          , mem := hCall2.inv.mem, mcycle := by dsimp only; rw [hCall2.inv.mcycle]; omega
          , pmpRdy := ctMModePmpReady_of_pmpOff _ hCfg8, mprv := hCall2.inv.mprv }
  -- idx 9..12: add s1, s1, s2; addi a0, s1, 0; Call 3 napot4k(0x8000_2000); csrrw pmpaddr2
  have hS1_9 : readReg3 st9 rS1 = 0x80001000#64 := by rw [hSt9Def]; exact hS1_8
  have hS2_9 : readReg3 st9 rS2 = 0x1000#64 := by rw [hSt9Def]; exact hS2_8
  have h9 := step_driver_reg p 9 (9 + c1 + c2) (encAdd rS1 rS1 rS2) rS1 0x80002000#64 st9 hLen (by decide) hInv9 rfl
    (by rw [show decodeStage3 (encAdd rS1 rS1 rS2) = .base (.add rS1 rS1 rS2) from rfl]
        dsimp only [evalCtAluStep]; rw [hS1_9, hS2_9]; rfl)
  let st10 := stepStage3 st9
  have hS1_10 : readReg3 st10 rS1 = 0x80002000#64 := h9.read_eq (by decide)
  have hS2_10 : readReg3 st10 rS2 = 0x1000#64 := (h9.read_ne rS2 (by decide) (by decide)).trans hS2_9
  have h10 := step_driver_reg p 10 (9 + c1 + c2 + 1) (encAddi rA0 rS1 0#12) rA0 0x80002000#64 st10 hLen (by decide) h9.inv rfl
    (by rw [show decodeStage3 (encAddi rA0 rS1 0#12) = .base (.addi rA0 rS1 0#12) from rfl]
        dsimp only [evalCtAluStep]; rw [hS1_10]; rfl)
  let st11 := stepStage3 st10
  have hA0_11 : readReg3 st11 rA0 = 0x80002000#64 := h10.read_eq (by decide)
  have hS1_11 : readReg3 st11 rS1 = 0x80002000#64 := (h10.read_ne rS1 (by decide) (by decide)).trans hS1_10
  have hS2_11 : readReg3 st11 rS2 = 0x1000#64 := (h10.read_ne rS2 (by decide) (by decide)).trans hS2_10
  have hC3 := hCall.call3 (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st11 r) rfl hA0_11
  have hCall3 := run_driver_jal_sub p p.napot4k 11 (napotOff p) hCall.fuelNapot (9 + c1 + c2 + 1 + 1) c3 st11 STAGE1_PMPADDR2
    hLen (by decide) (Nat.le_refl _) (by unfold napotOff KernelPack.totalInsns; omega)
    (buildSplicedRom_napot_slice p) hCall.relocNapot h10.inv rfl
    ⟨hC3.1, hC3.2.1, hC3.2.2.1, hC3.2.2.2.1⟩ hC3.2.2.2.2
  let st12 := runStage3 (1 + c3) st11
  have hPmpEq12_9 : PmpRegsEq st12 st9 := pmpRegsEq_trans hCall3.pmpEq (pmpRegsEq_trans h10.pmpEq h9.pmpEq)
  have hCfg12 : st12.pmpcfg0 = 0#64 := hPmpEq12_9.1.trans (by rw [hSt9Def]; exact hCfg8)
  have hPa0_12 : st12.pmpaddr0 = STAGE1_PMPADDR0 := hPmpEq12_9.2.1.trans (by rw [hSt9Def]; exact hPa0_8)
  have hPa1_12 : st12.pmpaddr1 = STAGE1_PMPADDR1 := hPmpEq12_9.2.2.1.trans (by rw [hSt9Def])
  have hUart12 : st12.uartTx = [] := hCall3.sysFr.1.trans (h10.sysFr.1.trans (h9.sysFr.1.trans (by rw [hSt9Def]; exact hUart8)))
  have hS1_12 : readReg3 st12 rS1 = 0x80002000#64 := (hCall3.cs rS1 (by decide) (by decide)).trans hS1_11
  have hS2_12 : readReg3 st12 rS2 = 0x1000#64 := (hCall3.cs rS2 (by decide) (by decide)).trans hS2_11
  have hA0_12 : readReg3 st12 rA0 = STAGE1_PMPADDR2 := hCall3.a0
  have hCsr12 := step_driver_csrrw p 12 (9 + c1 + c2 + 1 + 1 + 1 + c3) rA0 CSR_PMPADDR2 st12 hLen (by decide) hCall3.inv rfl (by decide) (by decide) (by decide)
  let st13 := stepStage3 st12
  have hSt13Def : st13 = { st12 with mcycle := st12.mcycle + 1, pmpaddr2 := STAGE1_PMPADDR2,
                                     pc := MROM_BASE + BitVec.ofNat 64 (4 * 13) } := by
    dsimp only [st13]; rw [hCsr12, hA0_12]
    unfold writeCsr3; simp only [hCfg12, show (CSR_PMPADDR2 == CSR_MSTATUS) = false by decide,
      show (CSR_PMPADDR2 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR2 == CSR_MEPC) = false by decide,
      show (CSR_PMPADDR2 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR2 == CSR_MTVAL) = false by decide,
      show (CSR_PMPADDR2 == CSR_PMPCFG0) = false by decide, show (CSR_PMPADDR2 == CSR_PMPADDR0) = false by decide,
      show (CSR_PMPADDR2 == CSR_PMPADDR1) = false by decide, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
      show pmpAddrLocked8 0#64 ⟨2, by decide⟩ = false by decide,
      show STAGE1_PMPADDR2 &&& 0x003FFFFFFFFFFFFF#64 = STAGE1_PMPADDR2 by decide]
  have hStepRun : ∀ k (s : Stage3State), stepStage3 (runStage3 k s) = runStage3 (k + 1) s := fun k s => by
    rw [runStage3_add]; rfl
  have hr13 : st13 = runStage3 (13 + c1 + c2 + c3) st0 := by
    have hr3 : st3 = runStage3 3 st0 := rfl
    have hr4 : st4 = runStage3 (4 + c1) st0 := by dsimp only [st4]; rw [hr3, ← runStage3_add]; congr 1; omega
    have hr8 : st8 = runStage3 (8 + c1 + c2) st0 := by
      dsimp only [st8, st7, st6, st5]; rw [hr4, hStepRun, hStepRun, hStepRun, ← runStage3_add]; congr 1; omega
    have hr12 : st12 = runStage3 (12 + c1 + c2 + c3) st0 := by
      dsimp only [st12, st11, st10, st9]; rw [hr8, hStepRun, hStepRun, hStepRun, ← runStage3_add]; congr 1; omega
    dsimp only [st13]; rw [hr12, hStepRun]; congr 1; omega
  have hRes : Phase1aDone p st13 (13 + c1 + c2 + c3) := by
    rw [hSt13Def]
    exact
      { inv :=
          { pc := rfl, priv := hCall3.inv.priv, halted := hCall3.inv.halted, trap := hCall3.inv.trap
          , mem := hCall3.inv.mem, mcycle := by dsimp only; rw [hCall3.inv.mcycle]; omega
          , pmpRdy := ctMModePmpReady_of_pmpOff _ hCfg12, mprv := hCall3.inv.mprv }
      , s1 := hS1_12, s2 := hS2_12, uart := hUart12, cfg := hCfg12
      , pa0 := hPa0_12, pa1 := hPa1_12, pa2 := rfl }
  rw [← hr13]; exact hRes

private theorem spliced_rom_phase1b_pmp3_lock (p : KernelPack)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : Nat)
    (hCall : KernelPackCallSpec p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10)
    (st13 : Stage3State) (cyc13 : Nat) (h1a : Phase1aDone p st13 cyc13) :
    Phase1Done p (runStage3 (11 + c4 + c5) st13) (cyc13 + (11 + c4 + c5)) := by
  have hLen := hCall.lenBound
  -- idx 13..16: add s1, s1, s2; addi a0, s1, 0; Call 4 napot4k(0x8000_3000); csrrw pmpaddr3
  have h13 := step_driver_reg p 13 cyc13 (encAdd rS1 rS1 rS2) rS1 0x80003000#64 st13 hLen (by decide) h1a.inv rfl
    (by rw [show decodeStage3 (encAdd rS1 rS1 rS2) = .base (.add rS1 rS1 rS2) from rfl]
        dsimp only [evalCtAluStep]; rw [h1a.s1, h1a.s2]; rfl)
  let st14 := stepStage3 st13
  have hS1_14 : readReg3 st14 rS1 = 0x80003000#64 := h13.read_eq (by decide)
  have h14 := step_driver_reg p 14 (cyc13 + 1) (encAddi rA0 rS1 0#12) rA0 0x80003000#64 st14 hLen (by decide) h13.inv rfl
    (by rw [show decodeStage3 (encAddi rA0 rS1 0#12) = .base (.addi rA0 rS1 0#12) from rfl]
        dsimp only [evalCtAluStep]; rw [hS1_14]; rfl)
  let st15 := stepStage3 st14
  have hA0_15 : readReg3 st15 rA0 = 0x80003000#64 := h14.read_eq (by decide)
  have hC4 := hCall.call4 (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st15 r) rfl hA0_15
  have hCall4 := run_driver_jal_sub p p.napot4k 15 (napotOff p) hCall.fuelNapot (cyc13 + 1 + 1) c4 st15 STAGE1_PMPADDR3
    hLen (by decide) (Nat.le_refl _) (by unfold napotOff KernelPack.totalInsns; omega)
    (buildSplicedRom_napot_slice p) hCall.relocNapot h14.inv rfl
    ⟨hC4.1, hC4.2.1, hC4.2.2.1, hC4.2.2.2.1⟩ hC4.2.2.2.2
  let st16 := runStage3 (1 + c4) st15
  have hPmpEq16_13 : PmpRegsEq st16 st13 := pmpRegsEq_trans hCall4.pmpEq (pmpRegsEq_trans h14.pmpEq h13.pmpEq)
  have hCfg16 : st16.pmpcfg0 = 0#64 := hPmpEq16_13.1.trans h1a.cfg
  have hPa0_16 : st16.pmpaddr0 = STAGE1_PMPADDR0 := hPmpEq16_13.2.1.trans h1a.pa0
  have hPa1_16 : st16.pmpaddr1 = STAGE1_PMPADDR1 := hPmpEq16_13.2.2.1.trans h1a.pa1
  have hPa2_16 : st16.pmpaddr2 = STAGE1_PMPADDR2 := hPmpEq16_13.2.2.2.1.trans h1a.pa2
  have hUart16 : st16.uartTx = [] := hCall4.sysFr.1.trans (h14.sysFr.1.trans (h13.sysFr.1.trans h1a.uart))
  have hA0_16 : readReg3 st16 rA0 = STAGE1_PMPADDR3 := hCall4.a0
  have hCsr16 := step_driver_csrrw p 16 (cyc13 + 1 + 1 + 1 + c4) rA0 CSR_PMPADDR3 st16 hLen (by decide) hCall4.inv rfl (by decide) (by decide) (by decide)
  let st17 := stepStage3 st16
  have hSt17Def : st17 = { st16 with mcycle := st16.mcycle + 1, pmpaddr3 := STAGE1_PMPADDR3,
                                     pc := MROM_BASE + BitVec.ofNat 64 (4 * 17) } := by
    dsimp only [st17]; rw [hCsr16, hA0_16]
    unfold writeCsr3; simp only [hCfg16, show (CSR_PMPADDR3 == CSR_MSTATUS) = false by decide,
      show (CSR_PMPADDR3 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR3 == CSR_MEPC) = false by decide,
      show (CSR_PMPADDR3 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR3 == CSR_MTVAL) = false by decide,
      show (CSR_PMPADDR3 == CSR_PMPCFG0) = false by decide, show (CSR_PMPADDR3 == CSR_PMPADDR0) = false by decide,
      show (CSR_PMPADDR3 == CSR_PMPADDR1) = false by decide, show (CSR_PMPADDR3 == CSR_PMPADDR2) = false by decide,
      beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
      show pmpAddrLocked8 0#64 ⟨3, by decide⟩ = false by decide,
      show STAGE1_PMPADDR3 &&& 0x003FFFFFFFFFFFFF#64 = STAGE1_PMPADDR3 by decide]
  have hInv17 : DriverInv p st17 17 (cyc13 + 4 + c4) := by
    rw [hSt17Def]
    exact { pc := rfl, priv := hCall4.inv.priv, halted := hCall4.inv.halted, trap := hCall4.inv.trap
          , mem := hCall4.inv.mem, mcycle := by dsimp only; rw [hCall4.inv.mcycle]; omega
          , pmpRdy := ctMModePmpReady_of_pmpOff _ hCfg16, mprv := hCall4.inv.mprv }
  -- idx 17..23: build STAGE1_PMPCFG0 in s0, Call 5 wxLocked, assert == 1, csrrw pmpcfg0 (LOCKS STAGE-1 PMP!)
  have h17 := step_driver_reg p 17 (cyc13 + 4 + c4) (encLui rS0 0x4DCE9#20) rS0 0x000000004DCE9000#64 st17 hLen (by decide) hInv17 rfl
    (by rw [show decodeStage3 (encLui rS0 0x4DCE9#20) = .base (.lui rS0 0x4DCE9#20) from rfl]; rfl)
  let st18 := stepStage3 st17
  have hS0_18 : readReg3 st18 rS0 = 0x000000004DCE9000#64 := h17.read_eq (by decide)
  have h18 := step_driver_reg p 18 (cyc13 + 4 + c4 + 1) (encSlli rS0 rS0 1#6) rS0 0x000000009B9D2000#64 st18 hLen (by decide) h17.inv rfl
    (by rw [show decodeStage3 (encSlli rS0 rS0 1#6) = .base (.slli rS0 rS0 1#6) from rfl]
        dsimp only [evalCtAluStep]; rw [hS0_18]; rfl)
  let st19 := stepStage3 st18
  have hS0_19 : readReg3 st19 rS0 = 0x000000009B9D2000#64 := h18.read_eq (by decide)
  have h19 := step_driver_reg p 19 (cyc13 + 4 + c4 + 1 + 1) (encAddi rS0 rS0 0x818#12) rS0 STAGE1_PMPCFG0 st19 hLen (by decide) h18.inv rfl
    (by rw [show decodeStage3 (encAddi rS0 rS0 0x818#12) = .base (.addi rS0 rS0 0x818#12) from rfl]
        dsimp only [evalCtAluStep]; rw [hS0_19]; rfl)
  let st20 := stepStage3 st19
  have hS0_20 : readReg3 st20 rS0 = STAGE1_PMPCFG0 := h19.read_eq (by decide)
  have h20 := step_driver_reg p 20 (cyc13 + 4 + c4 + 1 + 1 + 1) (encAddi rA0 rS0 0#12) rA0 STAGE1_PMPCFG0 st20 hLen (by decide) h19.inv rfl
    (by rw [show decodeStage3 (encAddi rA0 rS0 0#12) = .base (.addi rA0 rS0 0#12) from rfl]
        dsimp only [evalCtAluStep]; rw [hS0_20]; rfl)
  let st21 := stepStage3 st20
  have hA0_21 : readReg3 st21 rA0 = STAGE1_PMPCFG0 := h20.read_eq (by decide)
  have hS0_21 : readReg3 st21 rS0 = STAGE1_PMPCFG0 := (h20.read_ne rS0 (by decide) (by decide)).trans hS0_20
  have hC5 := hCall.call5 (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st21 r) rfl hA0_21
  have hCall5 := run_driver_jal_sub p p.wxLocked 21 (wxOff p) hCall.fuelWx (cyc13 + 4 + c4 + 1 + 1 + 1 + 1) c5 st21 1#64
    hLen (by decide) (by unfold wxOff; omega) (by unfold wxOff KernelPack.totalInsns; omega)
    (buildSplicedRom_wx_slice p) hCall.relocWx h20.inv rfl
    ⟨hC5.1, hC5.2.1, hC5.2.2.1, hC5.2.2.2.1⟩ hC5.2.2.2.2
  let st22 := runStage3 (1 + c5) st21
  have hPmpEq22_17 : PmpRegsEq st22 st17 :=
    pmpRegsEq_trans hCall5.pmpEq (pmpRegsEq_trans h20.pmpEq (pmpRegsEq_trans h19.pmpEq (pmpRegsEq_trans h18.pmpEq h17.pmpEq)))
  have hS0_22 : readReg3 st22 rS0 = STAGE1_PMPCFG0 := (hCall5.cs rS0 (by decide) (by decide)).trans hS0_21
  have hA0_22 : readReg3 st22 rA0 = 1#64 := hCall5.a0
  have hCfg22 : st22.pmpcfg0 = 0#64 := hPmpEq22_17.1.trans (by rw [hSt17Def]; exact hCfg16)
  have hPa0_22 : st22.pmpaddr0 = STAGE1_PMPADDR0 := hPmpEq22_17.2.1.trans (by rw [hSt17Def]; exact hPa0_16)
  have hPa1_22 : st22.pmpaddr1 = STAGE1_PMPADDR1 := hPmpEq22_17.2.2.1.trans (by rw [hSt17Def]; exact hPa1_16)
  have hPa2_22 : st22.pmpaddr2 = STAGE1_PMPADDR2 := hPmpEq22_17.2.2.2.1.trans (by rw [hSt17Def]; exact hPa2_16)
  have hPa3_22 : st22.pmpaddr3 = STAGE1_PMPADDR3 := hPmpEq22_17.2.2.2.2.1.trans (by rw [hSt17Def])
  have hUart22 : st22.uartTx = [] :=
    hCall5.sysFr.1.trans (h20.sysFr.1.trans (h19.sysFr.1.trans (h18.sysFr.1.trans (h17.sysFr.1.trans (by rw [hSt17Def]; exact hUart16)))))
  have hBr22 := step_driver_assert_branch p 22 (cyc13 + 4 + c4 + 1 + 1 + 1 + 1 + 1 + c5) _
    rA0 rX0 (BitVec.ofNat 13 (4 * (SPLICE_FAIL_IDX - 22))) true st22 hLen (by decide) hCall5.inv rfl (by decide)
    (by have hx0 : readReg3 st22 rX0 = 0#64 := rfl
        simp only [↓reduceIte, hA0_22, hx0]; decide)
  let st23 := stepStage3 st22
  have hCsr23 := step_driver_csrrw p 23 (cyc13 + 4 + c4 + 1 + 1 + 1 + 1 + 1 + c5 + 1) rS0 CSR_PMPCFG0 st23
    hLen (by decide) hBr22.2 rfl (by decide) (by decide) (by decide)
  let st24 := stepStage3 st23
  have hSt24Def : st24 = { st22 with mcycle := st22.mcycle + 1 + 1, pmpcfg0 := STAGE1_PMPCFG0,
                                     pc := MROM_BASE + BitVec.ofNat 64 (4 * 24) } := by
    dsimp only [st24]; rw [hCsr23]; dsimp only [st23]; rw [hBr22.1]
    have hs0 : readReg3 { st22 with mcycle := st22.mcycle + 1, pc := MROM_BASE + BitVec.ofNat 64 (4 * 23) } rS0 = STAGE1_PMPCFG0 := hS0_22
    rw [hs0]; unfold writeCsr3
    simp only [hCfg22, show (CSR_PMPCFG0 == CSR_MSTATUS) = false by decide,
      show (CSR_PMPCFG0 == CSR_MTVEC) = false by decide, show (CSR_PMPCFG0 == CSR_MEPC) = false by decide,
      show (CSR_PMPCFG0 == CSR_MCAUSE) = false by decide, show (CSR_PMPCFG0 == CSR_MTVAL) = false by decide,
      beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
      show writePmpCfg0Locked 0#64 STAGE1_PMPCFG0 = STAGE1_PMPCFG0 by decide]
  have hStepRun : ∀ k (s : Stage3State), stepStage3 (runStage3 k s) = runStage3 (k + 1) s := fun k s => by
    rw [runStage3_add]; rfl
  have hr24 : st24 = runStage3 (11 + c4 + c5) st13 := by
    have hr16 : st16 = runStage3 (3 + c4) st13 := by
      dsimp only [st16, st15, st14]; rw [show stepStage3 (stepStage3 st13) = runStage3 2 st13 from rfl, ← runStage3_add]; congr 1; omega
    have hr22 : st22 = runStage3 (9 + c4 + c5) st13 := by
      dsimp only [st22, st21, st20, st19, st18, st17]
      rw [hr16, hStepRun, hStepRun, hStepRun, hStepRun, hStepRun, ← runStage3_add]; congr 1; omega
    dsimp only [st24, st23]; rw [hr22, hStepRun, hStepRun]; congr 1; omega
  have hPhase1 : Phase1Done p st24 (cyc13 + (11 + c4 + c5)) := by
    rw [hSt24Def]
    exact
      { inv :=
          { pc := rfl, priv := hCall5.inv.priv, halted := hCall5.inv.halted, trap := hCall5.inv.trap
          , mem := hCall5.inv.mem, mcycle := by dsimp only; rw [hCall5.inv.mcycle]; omega
          , pmpRdy := ctMModePmpReady_of_stage1Pmp _ rfl hPa0_22, mprv := hCall5.inv.mprv }
      , uart := hUart22, cfg := rfl, pa0 := hPa0_22, pa1 := hPa1_22, pa2 := hPa2_22, pa3 := hPa3_22 }
  rw [← hr24]; exact hPhase1

private theorem spliced_rom_phase1_pmp_lock (p : KernelPack)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : Nat)
    (hCall : KernelPackCallSpec p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10) :
    let st0 := mkStage3State (buildSplicedRom p) [] []
    Phase1Done p (runStage3 (24 + c1 + c2 + c3 + c4 + c5) st0) (24 + c1 + c2 + c3 + c4 + c5) := by
  let st0 := mkStage3State (buildSplicedRom p) [] []
  have hInv0 : DriverInv p st0 0 0 :=
    { pc := by show MROM_BASE = MROM_BASE + BitVec.ofNat 64 (4 * 0); decide
    , priv := rfl, halted := rfl, trap := rfl, mem := rfl, mcycle := rfl
    , pmpRdy := ctMModePmpReady_of_pmpOff st0 rfl, mprv := (by change (0x0000000A00001800#64).getLsbD 17 = false; decide) }
  have h1a := spliced_rom_phase1a_pmp012 p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hCall st0 hInv0 rfl rfl
  have h1b := spliced_rom_phase1b_pmp3_lock p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hCall
    (runStage3 (13 + c1 + c2 + c3) st0) (13 + c1 + c2 + c3) h1a
  have hEq : 24 + c1 + c2 + c3 + c4 + c5 = (13 + c1 + c2 + c3) + (11 + c4 + c5) := by omega
  change Phase1Done p (runStage3 (24 + c1 + c2 + c3 + c4 + c5) st0) (24 + c1 + c2 + c3 + c4 + c5)
  rw [hEq, runStage3_add]
  exact h1b

private theorem spliced_rom_phase2_stage23_checks (p : KernelPack)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : Nat)
    (hCall : KernelPackCallSpec p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10)
    (st24 : Stage3State) (cyc24 : Nat) (hP1 : Phase1Done p st24 cyc24) :
    UartEmitInv p (runStage3 (23 + c6 + c7 + c8 + c9 + c10) st24) 47 (cyc24 + (23 + c6 + c7 + c8 + c9 + c10)) [] := by
  have hLen := hCall.lenBound
  -- === HARDWARE-LOCKED STAGE-1 PMP (`STAGE1_PMPCFG0`) IS LIVE THROUGHOUT PHASE 2 ===
  -- idx 24..27: Call 6 reqCap(2) == 2
  have h24 := step_driver_reg p 24 cyc24 (encAddi rA0 rX0 2#12) rA0 2#64 st24 hLen (by decide) hP1.inv rfl
    (by rw [show decodeStage3 (encAddi rA0 rX0 2#12) = .base (.addi rA0 rX0 2#12) from rfl]; rfl)
  let st25 := stepStage3 st24
  have hA0_25 : readReg3 st25 rA0 = 2#64 := h24.read_eq (by decide)
  have hC6 := hCall.call6 (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st25 r) rfl hA0_25
  have hCall6 := run_driver_jal_sub p p.reqCap 25 (reqCapOff p) hCall.fuelReqCap (cyc24 + 1) c6 st25 2#64
    hLen (by decide) (by unfold reqCapOff; omega) (by unfold reqCapOff KernelPack.totalInsns; omega)
    (buildSplicedRom_reqCap_slice p) hCall.relocReqCap h24.inv rfl
    ⟨hC6.1, hC6.2.1, hC6.2.2.1, hC6.2.2.2.1⟩ hC6.2.2.2.2
  let st26 := runStage3 (1 + c6) st25
  have hA0_26 : readReg3 st26 rA0 = 2#64 := hCall6.a0
  have h26 := step_driver_reg p 26 (cyc24 + 1 + 1 + c6) (encAddi rT0 rX0 2#12) rT0 2#64 st26 hLen (by decide) hCall6.inv rfl
    (by rw [show decodeStage3 (encAddi rT0 rX0 2#12) = .base (.addi rT0 rX0 2#12) from rfl]; rfl)
  let st27 := stepStage3 st26
  have hA0_27 : readReg3 st27 rA0 = 2#64 := (h26.read_ne rA0 (by decide) (by decide)).trans hA0_26
  have hT0_27 : readReg3 st27 rT0 = 2#64 := h26.read_eq (by decide)
  have hBr27 := step_driver_assert_branch p 27 (cyc24 + 1 + 1 + c6 + 1) _
    rA0 rT0 (BitVec.ofNat 13 (4 * (SPLICE_FAIL_IDX - 27))) false st27 hLen (by decide) h26.inv rfl (by decide)
    (by simp only [Bool.false_eq_true, ↓reduceIte, hA0_27, hT0_27]; decide)
  let st28 := stepStage3 st27
  have hPmpEq28_24 : PmpRegsEq st28 st24 := by
    dsimp only [st28]; rw [hBr27.1]; exact pmpRegsEq_trans h26.pmpEq (pmpRegsEq_trans hCall6.pmpEq h24.pmpEq)
  have hUart28 : st28.uartTx = [] := by
    dsimp only [st28]; rw [hBr27.1]
    exact h26.sysFr.1.trans (hCall6.sysFr.1.trans (h24.sysFr.1.trans hP1.uart))
  -- idx 28..32: Call 7 sysAuth(3, 2) == 1
  have h28 := step_driver_reg p 28 (cyc24 + 1 + 1 + c6 + 1 + 1) (encAddi rA0 rX0 3#12) rA0 3#64 st28 hLen (by decide) hBr27.2 rfl
    (by rw [show decodeStage3 (encAddi rA0 rX0 3#12) = .base (.addi rA0 rX0 3#12) from rfl]; rfl)
  let st29 := stepStage3 st28
  have hA0_29 : readReg3 st29 rA0 = 3#64 := h28.read_eq (by decide)
  have h29 := step_driver_reg p 29 (cyc24 + 1 + 1 + c6 + 1 + 1 + 1) (encAddi rA1 rX0 2#12) rA1 2#64 st29 hLen (by decide) h28.inv rfl
    (by rw [show decodeStage3 (encAddi rA1 rX0 2#12) = .base (.addi rA1 rX0 2#12) from rfl]; rfl)
  let st30 := stepStage3 st29
  have hA0_30 : readReg3 st30 rA0 = 3#64 := (h29.read_ne rA0 (by decide) (by decide)).trans hA0_29
  have hA1_30 : readReg3 st30 rA1 = 2#64 := h29.read_eq (by decide)
  have hC7 := hCall.call7 (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st30 r) rfl hA0_30 hA1_30
  have hCall7 := run_driver_jal_sub p p.sysAuth 30 (sysAuthOff p) hCall.fuelSysAuth
    (cyc24 + 1 + 1 + c6 + 1 + 1 + 1 + 1) c7 st30 1#64
    hLen (by decide) (by unfold sysAuthOff; omega) (by unfold sysAuthOff KernelPack.totalInsns; omega)
    (buildSplicedRom_sysAuth_slice p) hCall.relocAuth h29.inv rfl
    ⟨hC7.1, hC7.2.1, hC7.2.2.1, hC7.2.2.2.1⟩ hC7.2.2.2.2
  let st31 := runStage3 (1 + c7) st30
  have hA0_31 : readReg3 st31 rA0 = 1#64 := hCall7.a0
  have h31 := step_driver_reg p 31 (cyc24 + 1 + 1 + c6 + 1 + 1 + 1 + 1 + 1 + c7)
    (encAddi rT0 rX0 1#12) rT0 1#64 st31 hLen (by decide) hCall7.inv rfl
    (by rw [show decodeStage3 (encAddi rT0 rX0 1#12) = .base (.addi rT0 rX0 1#12) from rfl]; rfl)
  let st32 := stepStage3 st31
  have hA0_32 : readReg3 st32 rA0 = 1#64 := (h31.read_ne rA0 (by decide) (by decide)).trans hA0_31
  have hT0_32 : readReg3 st32 rT0 = 1#64 := h31.read_eq (by decide)
  have hBr32 := step_driver_assert_branch p 32 (cyc24 + 1 + 1 + c6 + 1 + 1 + 1 + 1 + 1 + c7 + 1) _
    rA0 rT0 (BitVec.ofNat 13 (4 * (SPLICE_FAIL_IDX - 32))) false st32 hLen (by decide) h31.inv rfl (by decide)
    (by simp only [Bool.false_eq_true, ↓reduceIte, hA0_32, hT0_32]; decide)
  let st33 := stepStage3 st32
  have hPmpEq33_24 : PmpRegsEq st33 st24 := by
    dsimp only [st33]; rw [hBr32.1]
    exact pmpRegsEq_trans h31.pmpEq (pmpRegsEq_trans hCall7.pmpEq (pmpRegsEq_trans h29.pmpEq (pmpRegsEq_trans h28.pmpEq hPmpEq28_24)))
  have hUart33 : st33.uartTx = [] := by
    dsimp only [st33]; rw [hBr32.1]
    exact h31.sysFr.1.trans (hCall7.sysFr.1.trans (h29.sysFr.1.trans (h28.sysFr.1.trans hUart28)))
  -- idx 33..36: Call 8 sysAuth(1, 65) == 0 (wraparound defense)
  have h33 := step_driver_reg p 33 (cyc24 + 1 + 1 + c6 + 1 + 1 + 1 + 1 + 1 + c7 + 1 + 1)
    (encAddi rA0 rX0 1#12) rA0 1#64 st33 hLen (by decide) hBr32.2 rfl
    (by rw [show decodeStage3 (encAddi rA0 rX0 1#12) = .base (.addi rA0 rX0 1#12) from rfl]; rfl)
  let st34 := stepStage3 st33
  have hA0_34 : readReg3 st34 rA0 = 1#64 := h33.read_eq (by decide)
  have h34 := step_driver_reg p 34 (cyc24 + 1 + 1 + c6 + 1 + 1 + 1 + 1 + 1 + c7 + 1 + 1 + 1)
    (encAddi rA1 rX0 65#12) rA1 65#64 st34 hLen (by decide) h33.inv rfl
    (by rw [show decodeStage3 (encAddi rA1 rX0 65#12) = .base (.addi rA1 rX0 65#12) from rfl]; rfl)
  let st35 := stepStage3 st34
  have hA0_35 : readReg3 st35 rA0 = 1#64 := (h34.read_ne rA0 (by decide) (by decide)).trans hA0_34
  have hA1_35 : readReg3 st35 rA1 = 65#64 := h34.read_eq (by decide)
  have hC8 := hCall.call8 (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st35 r) rfl hA0_35 hA1_35
  have hCall8 := run_driver_jal_sub p p.sysAuth 35 (sysAuthOff p) hCall.fuelSysAuth
    (cyc24 + 1 + 1 + c6 + 1 + 1 + 1 + 1 + 1 + c7 + 1 + 1 + 1 + 1) c8 st35 0#64
    hLen (by decide) (by unfold sysAuthOff; omega) (by unfold sysAuthOff KernelPack.totalInsns; omega)
    (buildSplicedRom_sysAuth_slice p) hCall.relocAuth h34.inv rfl
    ⟨hC8.1, hC8.2.1, hC8.2.2.1, hC8.2.2.2.1⟩ hC8.2.2.2.2
  let st36 := runStage3 (1 + c8) st35
  have hA0_36 : readReg3 st36 rA0 = 0#64 := hCall8.a0
  have hBr36 := step_driver_assert_branch p 36
    (cyc24 + 1 + 1 + c6 + 1 + 1 + 1 + 1 + 1 + c7 + 1 + 1 + 1 + 1 + 1 + c8) _
    rA0 rX0 (BitVec.ofNat 13 (4 * (SPLICE_FAIL_IDX - 36))) false st36 hLen (by decide) hCall8.inv rfl (by decide)
    (by have hx0 : readReg3 st36 rX0 = 0#64 := rfl
        simp only [Bool.false_eq_true, ↓reduceIte, hA0_36, hx0]; decide)
  let st37 := stepStage3 st36
  have hPmpEq37_24 : PmpRegsEq st37 st24 := by
    dsimp only [st37]; rw [hBr36.1]
    exact pmpRegsEq_trans hCall8.pmpEq (pmpRegsEq_trans h34.pmpEq (pmpRegsEq_trans h33.pmpEq hPmpEq33_24))
  have hUart37 : st37.uartTx = [] := by
    dsimp only [st37]; rw [hBr36.1]
    exact hCall8.sysFr.1.trans (h34.sysFr.1.trans (h33.sysFr.1.trans hUart33))
  have hInv37 : DriverInv p st37 37 (cyc24 + 13 + c6 + c7 + c8) :=
    { hBr36.2 with mcycle := by rw [hBr36.2.mcycle]; omega }
  -- idx 37..41: Call 9 pteLeaf(0x2000_0017) == 1
  have h37 := step_driver_reg p 37 (cyc24 + 13 + c6 + c7 + c8)
    (encLui rA0 0x20000#20) rA0 0x20000000#64 st37 hLen (by decide) hInv37 rfl
    (by rw [show decodeStage3 (encLui rA0 0x20000#20) = .base (.lui rA0 0x20000#20) from rfl]; rfl)
  let st38 := stepStage3 st37
  have hA0_38 : readReg3 st38 rA0 = 0x20000000#64 := h37.read_eq (by decide)
  have h38 := step_driver_reg p 38 (cyc24 + 13 + c6 + c7 + c8 + 1)
    (encOri rA0 rA0 0x017#12) rA0 0x20000017#64 st38 hLen (by decide) h37.inv rfl
    (by rw [show decodeStage3 (encOri rA0 rA0 0x017#12) = .base (.ori rA0 rA0 0x017#12) from rfl]
        dsimp only [evalCtAluStep]; rw [hA0_38]; rfl)
  let st39 := stepStage3 st38
  have hA0_39 : readReg3 st39 rA0 = 0x20000017#64 := h38.read_eq (by decide)
  have hC9 := hCall.call9 (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st39 r) rfl hA0_39
  have hCall9 := run_driver_jal_sub p p.pteLeaf 39 (pteLeafOff p) hCall.fuelPteLeaf
    (cyc24 + 13 + c6 + c7 + c8 + 1 + 1) c9 st39 1#64
    hLen (by decide) (by unfold pteLeafOff; omega) (by unfold pteLeafOff KernelPack.totalInsns; omega)
    (buildSplicedRom_pteLeaf_slice p) hCall.relocPte h38.inv rfl
    ⟨hC9.1, hC9.2.1, hC9.2.2.1, hC9.2.2.2.1⟩ hC9.2.2.2.2
  let st40 := runStage3 (1 + c9) st39
  have hA0_40 : readReg3 st40 rA0 = 1#64 := hCall9.a0
  have h40 := step_driver_reg p 40 (cyc24 + 13 + c6 + c7 + c8 + 1 + 1 + 1 + c9)
    (encAddi rT0 rX0 1#12) rT0 1#64 st40 hLen (by decide) hCall9.inv rfl
    (by rw [show decodeStage3 (encAddi rT0 rX0 1#12) = .base (.addi rT0 rX0 1#12) from rfl]; rfl)
  let st41 := stepStage3 st40
  have hA0_41 : readReg3 st41 rA0 = 1#64 := (h40.read_ne rA0 (by decide) (by decide)).trans hA0_40
  have hT0_41 : readReg3 st41 rT0 = 1#64 := h40.read_eq (by decide)
  have hBr41 := step_driver_assert_branch p 41 (cyc24 + 13 + c6 + c7 + c8 + 1 + 1 + 1 + c9 + 1) _
    rA0 rT0 (BitVec.ofNat 13 (4 * (SPLICE_FAIL_IDX - 41))) false st41 hLen (by decide) h40.inv rfl (by decide)
    (by simp only [Bool.false_eq_true, ↓reduceIte, hA0_41, hT0_41]; decide)
  let st42 := stepStage3 st41
  have hPmpEq42_24 : PmpRegsEq st42 st24 := by
    dsimp only [st42]; rw [hBr41.1]
    exact pmpRegsEq_trans h40.pmpEq (pmpRegsEq_trans hCall9.pmpEq (pmpRegsEq_trans h38.pmpEq (pmpRegsEq_trans h37.pmpEq hPmpEq37_24)))
  have hUart42 : st42.uartTx = [] := by
    dsimp only [st42]; rw [hBr41.1]
    exact h40.sysFr.1.trans (hCall9.sysFr.1.trans (h38.sysFr.1.trans (h37.sysFr.1.trans hUart37)))
  -- idx 42..45: Call 10 pteLeaf(0x2000_0015) == 0
  have h42 := step_driver_reg p 42 (cyc24 + 13 + c6 + c7 + c8 + 1 + 1 + 1 + c9 + 1 + 1)
    (encLui rA0 0x20000#20) rA0 0x20000000#64 st42 hLen (by decide) hBr41.2 rfl
    (by rw [show decodeStage3 (encLui rA0 0x20000#20) = .base (.lui rA0 0x20000#20) from rfl]; rfl)
  let st43 := stepStage3 st42
  have hA0_43 : readReg3 st43 rA0 = 0x20000000#64 := h42.read_eq (by decide)
  have h43 := step_driver_reg p 43 (cyc24 + 13 + c6 + c7 + c8 + 1 + 1 + 1 + c9 + 1 + 1 + 1)
    (encOri rA0 rA0 0x015#12) rA0 0x20000015#64 st43 hLen (by decide) h42.inv rfl
    (by rw [show decodeStage3 (encOri rA0 rA0 0x015#12) = .base (.ori rA0 rA0 0x015#12) from rfl]
        dsimp only [evalCtAluStep]; rw [hA0_43]; rfl)
  let st44 := stepStage3 st43
  have hA0_44 : readReg3 st44 rA0 = 0x20000015#64 := h43.read_eq (by decide)
  have hC10 := hCall.call10 (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 st44 r) rfl hA0_44
  have hCall10 := run_driver_jal_sub p p.pteLeaf 44 (pteLeafOff p) hCall.fuelPteLeaf
    (cyc24 + 13 + c6 + c7 + c8 + 1 + 1 + 1 + c9 + 1 + 1 + 1 + 1) c10 st44 0#64
    hLen (by decide) (by unfold pteLeafOff; omega) (by unfold pteLeafOff KernelPack.totalInsns; omega)
    (buildSplicedRom_pteLeaf_slice p) hCall.relocPte h43.inv rfl
    ⟨hC10.1, hC10.2.1, hC10.2.2.1, hC10.2.2.2.1⟩ hC10.2.2.2.2
  let st45 := runStage3 (1 + c10) st44
  have hA0_45 : readReg3 st45 rA0 = 0#64 := hCall10.a0
  have hBr45 := step_driver_assert_branch p 45
    (cyc24 + 13 + c6 + c7 + c8 + 1 + 1 + 1 + c9 + 1 + 1 + 1 + 1 + 1 + c10) _
    rA0 rX0 (BitVec.ofNat 13 (4 * (SPLICE_FAIL_IDX - 45))) false st45 hLen (by decide) hCall10.inv rfl (by decide)
    (by have hx0 : readReg3 st45 rX0 = 0#64 := rfl
        simp only [Bool.false_eq_true, ↓reduceIte, hA0_45, hx0]; decide)
  let st46 := stepStage3 st45
  have hInv46 : DriverInv p st46 46 (cyc24 + 22 + c6 + c7 + c8 + c9 + c10) :=
    { hBr45.2 with mcycle := by rw [hBr45.2.mcycle]; omega }
  have hPmpEq46_24 : PmpRegsEq st46 st24 := by
    dsimp only [st46]; rw [hBr45.1]
    exact pmpRegsEq_trans hCall10.pmpEq (pmpRegsEq_trans h43.pmpEq (pmpRegsEq_trans h42.pmpEq hPmpEq42_24))
  have hUart46 : st46.uartTx = [] := by
    dsimp only [st46]; rw [hBr45.1]
    exact hCall10.sysFr.1.trans (h43.sysFr.1.trans (h42.sysFr.1.trans hUart42))
  -- idx 46: lui a0, 0x10000 (UART0_BASE)
  have h46 := step_driver_reg p 46 (cyc24 + 22 + c6 + c7 + c8 + c9 + c10) (encLui rA0 0x10000#20) rA0 UART0_BASE st46 hLen (by decide) hInv46 rfl
    (by rw [show decodeStage3 (encLui rA0 0x10000#20) = .base (.lui rA0 0x10000#20) from rfl]; rfl)
  let st47 := stepStage3 st46
  have hPmpEq47_24 : PmpRegsEq st47 st24 := pmpRegsEq_trans h46.pmpEq hPmpEq46_24
  have hStepRun : ∀ k (s : Stage3State), stepStage3 (runStage3 k s) = runStage3 (k + 1) s := fun k s => by
    rw [runStage3_add]; rfl
  have hr47 : st47 = runStage3 (23 + c6 + c7 + c8 + c9 + c10) st24 := by
    have hr26 : st26 = runStage3 (2 + c6) st24 := by
      dsimp only [st26, st25]; rw [show stepStage3 st24 = runStage3 1 st24 from rfl, ← runStage3_add]; congr 1; omega
    have hr31 : st31 = runStage3 (7 + c6 + c7) st24 := by
      dsimp only [st31, st30, st29, st28, st27]
      rw [hr26, hStepRun, hStepRun, hStepRun, hStepRun, ← runStage3_add]; congr 1; omega
    have hr36 : st36 = runStage3 (12 + c6 + c7 + c8) st24 := by
      dsimp only [st36, st35, st34, st33, st32]
      rw [hr31, hStepRun, hStepRun, hStepRun, hStepRun, ← runStage3_add]; congr 1; omega
    have hr40 : st40 = runStage3 (16 + c6 + c7 + c8 + c9) st24 := by
      dsimp only [st40, st39, st38, st37]
      rw [hr36, hStepRun, hStepRun, hStepRun, ← runStage3_add]; congr 1; omega
    have hr45 : st45 = runStage3 (21 + c6 + c7 + c8 + c9 + c10) st24 := by
      dsimp only [st45, st44, st43, st42, st41]
      rw [hr40, hStepRun, hStepRun, hStepRun, hStepRun, ← runStage3_add]; congr 1; omega
    dsimp only [st47, st46]; rw [hr45, hStepRun, hStepRun]; congr 1; omega
  have hU0 : UartEmitInv p st47 47 (cyc24 + (23 + c6 + c7 + c8 + c9 + c10)) [] :=
    { inv := { h46.inv with mcycle := by rw [h46.inv.mcycle]; omega }
    , uart := h46.sysFr.1.trans hUart46
    , cfg := hPmpEq47_24.1.trans hP1.cfg
    , pa0 := hPmpEq47_24.2.1.trans hP1.pa0
    , pa1 := hPmpEq47_24.2.2.1.trans hP1.pa1
    , pa2 := hPmpEq47_24.2.2.2.1.trans hP1.pa2
    , pa3 := hPmpEq47_24.2.2.2.2.1.trans hP1.pa3
    , a0 := h46.read_eq (by decide) }
  rw [← hr47]; exact hU0

private theorem spliced_rom_phase3_uart_wfi (p : KernelPack)
    (hLen : 4 * (SPLICE_DRIVER_LEN + p.totalInsns) ≤ 0x1000)
    (st47 : Stage3State) (cyc47 : Nat) (hU0 : UartEmitInv p st47 47 cyc47 []) :
    let stEnd := runStage3 21 st47
    observeSplice stEnd = expectedSpliceObs ∧
    stEnd.mcycle = cyc47 + 21 ∧
    stEnd.halted = true := by
  -- idx 47..66: Emit "SPLICE_OK\n" (10 bytes × 2 insns = 20 cycles)
  have hu1 := run_driver_emit_uart_byte p 47 cyc47 0x053#12 0x53#8 _ st47 hLen (by decide) hU0 rfl rfl (by decide) (by decide)
  have hu2 := run_driver_emit_uart_byte p 49 _ 0x050#12 0x50#8 _ _ hLen (by decide) hu1 rfl rfl (by decide) (by decide)
  have hu3 := run_driver_emit_uart_byte p 51 _ 0x04C#12 0x4C#8 _ _ hLen (by decide) hu2 rfl rfl (by decide) (by decide)
  have hu4 := run_driver_emit_uart_byte p 53 _ 0x049#12 0x49#8 _ _ hLen (by decide) hu3 rfl rfl (by decide) (by decide)
  have hu5 := run_driver_emit_uart_byte p 55 _ 0x043#12 0x43#8 _ _ hLen (by decide) hu4 rfl rfl (by decide) (by decide)
  have hu6 := run_driver_emit_uart_byte p 57 _ 0x045#12 0x45#8 _ _ hLen (by decide) hu5 rfl rfl (by decide) (by decide)
  have hu7 := run_driver_emit_uart_byte p 59 _ 0x05F#12 0x5F#8 _ _ hLen (by decide) hu6 rfl rfl (by decide) (by decide)
  have hu8 := run_driver_emit_uart_byte p 61 _ 0x04F#12 0x4F#8 _ _ hLen (by decide) hu7 rfl rfl (by decide) (by decide)
  have hu9 := run_driver_emit_uart_byte p 63 _ 0x04B#12 0x4B#8 _ _ hLen (by decide) hu8 rfl rfl (by decide) (by decide)
  have hu10 := run_driver_emit_uart_byte p 65 _ 0x00A#12 0x0A#8 _ _ hLen (by decide) hu9 rfl rfl (by decide) (by decide)
  let st67 := runStage3 2 (runStage3 2 (runStage3 2 (runStage3 2 (runStage3 2
               (runStage3 2 (runStage3 2 (runStage3 2 (runStage3 2 (runStage3 2 st47)))))))))
  have hSt67Run : st67 = runStage3 20 st47 := by
    dsimp only [st67]; repeat rw [← runStage3_add]
  -- idx 67: wfi -> halts cleanly at cycle `cyc47 + 21`!
  have hRomLen : 4 * (buildSplicedRom p).length ≤ 0x1000 := by rw [buildSplicedRom_len]; exact hLen
  have hW67 : readU32 st67.mem st67.pc = encWfi := by
    rw [hu10.inv.mem, hu10.inv.pc]
    exact readU32_initStage3Mem_at (buildSplicedRom p) 67 encWfi hRomLen
      ((buildSplicedRom_driver_get p 67 (by decide)).trans rfl)
  have ⟨hc67, hb67, ht67, hd67, hw67⟩ := stepStage3_mmode_exec_fetch st67 encWfi
    hu10.inv.priv hu10.inv.halted hu10.inv.trap
    (by rw [hu10.inv.pc]; decide) (by rw [hu10.inv.pc]; decide) hu10.inv.pmpRdy hW67
  have hDecWfi : decodeStage3 encWfi = .base .wfi := rfl
  have hStepWfi : stepStage3 st67 = { st67 with mcycle := st67.mcycle + 1, halted := true, pc := st67.pc + 4#64 } := by
    have hPriv67 : st67.privMode = PRIV_M := hu10.inv.priv
    unfold stepStage3
    simp only [hc67, Bool.false_eq_true, ↓reduceIte, hb67, ht67, hd67, Bool.not_true, hw67, hDecWfi]
    simp only [hPriv67, show (PRIV_M == PRIV_U) = false by decide, show (PRIV_M == PRIV_S) = false by decide, wfiIllegal, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hEndEq : runStage3 21 st47 = { st67 with mcycle := st67.mcycle + 1, halted := true, pc := st67.pc + 4#64 } := by
    rw [show (21 : Nat) = 20 + 1 from rfl, runStage3_add, ← hSt67Run]; exact hStepWfi
  have hObs : observeSplice (runStage3 21 st47) = expectedSpliceObs := by
    rw [hEndEq]
    unfold observeSplice expectedSpliceObs
    dsimp only
    have hTx : st67.uartTx = expectedSpliceUart := hu10.uart
    have hCfg67 : st67.pmpcfg0 = STAGE1_PMPCFG0 := hu10.cfg
    have hPa067 : st67.pmpaddr0 = STAGE1_PMPADDR0 := hu10.pa0
    have hPa167 : st67.pmpaddr1 = STAGE1_PMPADDR1 := hu10.pa1
    have hPa267 : st67.pmpaddr2 = STAGE1_PMPADDR2 := hu10.pa2
    have hPa367 : st67.pmpaddr3 = STAGE1_PMPADDR3 := hu10.pa3
    have hPriv67 : st67.privMode = PRIV_M := hu10.inv.priv
    have hTrap67 : st67.trapped = false := hu10.inv.trap
    rw [hTx, hCfg67, hPa067, hPa167, hPa267, hPa367, hPriv67, hTrap67]
  have hCyc67 : st67.mcycle = cyc47 + 20 := by
    have hm : st67.mcycle = cyc47 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 := hu10.inv.mcycle
    omega
  have hCycEnd : (runStage3 21 st47).mcycle = cyc47 + 21 := by
    rw [hEndEq]; dsimp only; rw [hCyc67]
  have hHalt : (runStage3 21 st47).halted = true := by rw [hEndEq]
  exact ⟨hObs, hCycEnd, hHalt⟩

/-- Call-site compositional ROM-splicing boot theorem (`spliced_rom_boots_callSpec`). -/
theorem spliced_rom_boots_callSpec (p : KernelPack)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : Nat)
    (hCall : KernelPackCallSpec p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10) :
    let totalCycles := 68 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10
    let stEnd := runStage3 totalCycles (mkStage3State (buildSplicedRom p) [] [])
    observeSplice stEnd = expectedSpliceObs ∧
    stEnd.mcycle = totalCycles ∧
    ∀ N ≥ totalCycles,
      observeSplice (runStage3 N (mkStage3State (buildSplicedRom p) [] [])) = expectedSpliceObs ∧
      (runStage3 N (mkStage3State (buildSplicedRom p) [] [])).mcycle = totalCycles := by
  let st0 := mkStage3State (buildSplicedRom p) [] []
  let k1 := 24 + c1 + c2 + c3 + c4 + c5
  let k2 := 23 + c6 + c7 + c8 + c9 + c10
  have hP1 := spliced_rom_phase1_pmp_lock p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hCall
  dsimp only at hP1
  have hP2 := spliced_rom_phase2_stage23_checks p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hCall
    (runStage3 k1 st0) k1 hP1
  have hP3 := spliced_rom_phase3_uart_wfi p hCall.lenBound
    (runStage3 k2 (runStage3 k1 st0)) (k1 + k2) hP2
  dsimp only at hP3
  have hTotalEq : 68 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 = (k1 + k2) + 21 := by
    dsimp only [k1, k2]; omega
  have hRunEq : runStage3 (68 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10) st0 =
      runStage3 21 (runStage3 k2 (runStage3 k1 st0)) := by
    rw [hTotalEq, runStage3_add, runStage3_add]
  have hObs : observeSplice (runStage3 (68 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10) st0) =
      expectedSpliceObs := by rw [hRunEq]; exact hP3.1
  have hCycEnd : (runStage3 (68 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10) st0).mcycle =
      68 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 := by
    rw [hRunEq, hP3.2.1, ← hTotalEq]
  have hHalt : (runStage3 (68 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10) st0).halted = true := by
    rw [hRunEq]; exact hP3.2.2
  refine ⟨hObs, hCycEnd, fun N hN => ?_⟩
  rw [runStage3_halted_eq (68 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10) N st0 hHalt hN]
  exact ⟨hObs, hCycEnd⟩

/-- Any universal `KernelPackSpec` + `packCallCycles` discharges `KernelPackCallSpec`. -/
def kernelPackCallSpec_of_universal (p : KernelPack) (hSpec : KernelPackSpec p)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : Nat)
    (hCyc : packCallCycles p hSpec c1 c2 c3 c4 c5 c6 c7 c8 c9 c10) :
    KernelPackCallSpec p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 where
  fuelNapot   := hSpec.fuelNapot
  fuelWx      := hSpec.fuelWx
  fuelReqCap  := hSpec.fuelReqCap
  fuelSysAuth := hSpec.fuelSysAuth
  fuelPteLeaf := hSpec.fuelPteLeaf
  lenBound    := hSpec.lenBound
  relocNapot  := hSpec.relocNapot
  relocWx     := hSpec.relocWx
  relocReqCap := hSpec.relocReqCap
  relocAuth   := hSpec.relocAuth
  relocPte    := hSpec.relocPte
  call1 := fun regs hRa hA0 =>
    let h := hSpec.specNapot regs 0x80000000#64 hRa hA0
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (by decide), hCyc.1 regs hRa hA0⟩
  call2 := fun regs hRa hA0 =>
    let h := hSpec.specNapot regs 0x80001000#64 hRa hA0
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (by decide), hCyc.2.1 regs hRa hA0⟩
  call3 := fun regs hRa hA0 =>
    let h := hSpec.specNapot regs 0x80002000#64 hRa hA0
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (by decide), hCyc.2.2.1 regs hRa hA0⟩
  call4 := fun regs hRa hA0 =>
    let h := hSpec.specNapot regs 0x80003000#64 hRa hA0
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (by decide), hCyc.2.2.2.1 regs hRa hA0⟩
  call5 := fun regs hRa hA0 =>
    let h := hSpec.specWx regs STAGE1_PMPCFG0 hRa hA0
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (by decide), hCyc.2.2.2.2.1 regs hRa hA0⟩
  call6 := fun regs hRa hA0 =>
    let h := hSpec.specReqCap regs 2#64 hRa hA0
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (by decide), hCyc.2.2.2.2.2.1 regs hRa hA0⟩
  call7 := fun regs hRa hA0 hA1 =>
    let h := hSpec.specSysAuth regs 3#8 2#64 hRa (hA0.trans (by decide)) hA1
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (by decide), hCyc.2.2.2.2.2.2.1 regs hRa hA0 hA1⟩
  call8 := fun regs hRa hA0 hA1 =>
    let h := hSpec.specSysAuth regs 1#8 65#64 hRa (hA0.trans (by decide)) hA1
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (by decide), hCyc.2.2.2.2.2.2.2.1 regs hRa hA0 hA1⟩
  call9 := fun regs hRa hA0 =>
    let h := hSpec.specPte regs 0x20000017#64 hRa hA0
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (by decide), hCyc.2.2.2.2.2.2.2.2.1 regs hRa hA0⟩
  call10 := fun regs hRa hA0 =>
    let h := hSpec.specPte regs 0x20000015#64 hRa hA0
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (by decide), hCyc.2.2.2.2.2.2.2.2.2 regs hRa hA0⟩

/-- **Universal Compositional ROM-Splicing Correctness Theorem (`spliced_rom_boots_spec`):**
    For ANY `pack : KernelPack` satisfying `KernelPackSpec pack` with dynamic call latencies
    `(c1..c10)`, executing `buildSplicedRom pack` from bare-metal reset vector `0x8000_0000`
    takes EXACTLY `totalCycles = 68 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10` cycles
    to `wfi`, configures & hardware-locks `STAGE1_PMPCFG0` + `STAGE1_PMPADDR0..3`, runs all
    Stage-2 & Stage-3 spliced kernels under LIVE LOCKED PMP, emits `"SPLICE_OK\n"` over UART0,
    and halts cleanly with zero traps — so for ANY `N ≥ totalCycles`, `observeSplice` equals
    `expectedSpliceObs` and `mcycle = totalCycles`! -/
theorem spliced_rom_boots_spec (p : KernelPack) (hSpec : KernelPackSpec p)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : Nat)
    (hCyc : packCallCycles p hSpec c1 c2 c3 c4 c5 c6 c7 c8 c9 c10) :
    let totalCycles := 68 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10
    let stEnd := runStage3 totalCycles (mkStage3State (buildSplicedRom p) [] [])
    observeSplice stEnd = expectedSpliceObs ∧
    stEnd.mcycle = totalCycles ∧
    ∀ N ≥ totalCycles,
      observeSplice (runStage3 N (mkStage3State (buildSplicedRom p) [] [])) = expectedSpliceObs ∧
      (runStage3 N (mkStage3State (buildSplicedRom p) [] [])).mcycle = totalCycles :=
  spliced_rom_boots_callSpec p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
    (kernelPackCallSpec_of_universal p hSpec c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hCyc)

/-! ### Section 5: Instantiation on Live `rustc 1.100.0` vs Certified Superopt Packs -/

private theorem checkRelocFreeLeaf_rustc_napot : checkRelocFreeLeaf rv64_encode_pmp_napot_4k_words = true := by
  have hEq : rv64_encode_pmp_napot_4k_words = rv64_encode_pmp_napot_4k_words.take 5 ++ [0x00008067#32] := rfl
  rw [hEq]; exact checkRelocFreeLeaf_of_pure_ret _ (by decide) (by simp only [rv64_encode_pmp_napot_4k_words, List.take]; prove_all_decide)

private theorem checkRelocFreeLeaf_rustc_wx : checkRelocFreeLeaf rv64_stage1_pmpcfg0_is_wx_locked_words = true := by
  have h1 : (rv64_stage1_pmpcfg0_is_wx_locked_words.take 12).all isRelocFreeAluInstr = true := by decide
  have h2 : ((rv64_stage1_pmpcfg0_is_wx_locked_words.drop 12).take 12).all isRelocFreeAluInstr = true := by decide
  have hEq : rv64_stage1_pmpcfg0_is_wx_locked_words =
      (rv64_stage1_pmpcfg0_is_wx_locked_words.take 12 ++
       (rv64_stage1_pmpcfg0_is_wx_locked_words.drop 12).take 12) ++ [0x00008067#32] := rfl
  rw [hEq]; exact checkRelocFreeLeaf_of_pure_ret _ (by decide) (by rw [List.all_append, h1, h2]; rfl)

private theorem checkRelocFreeLeaf_rustc_reqCap : checkRelocFreeLeaf rv64_syscall_required_cap_words = true := by
  have hEq : rv64_syscall_required_cap_words = rv64_syscall_required_cap_words.take 8 ++ [0x00008067#32] := rfl
  rw [hEq]; exact checkRelocFreeLeaf_of_pure_ret _ (by decide) (by simp only [rv64_syscall_required_cap_words, List.take]; prove_all_decide)

private theorem checkRelocFreeLeaf_rustc_auth : checkRelocFreeLeaf rv64_syscall_authorized_words = true := by
  have hEq : rv64_syscall_authorized_words = rv64_syscall_authorized_words.take 11 ++ [0x00008067#32] := rfl
  rw [hEq]; exact checkRelocFreeLeaf_of_pure_ret _ (by decide) (by simp only [rv64_syscall_authorized_words, List.take]; prove_all_decide)

private theorem checkRelocFreeLeaf_rustc_pte : checkRelocFreeLeaf rv64_sv39_pte_is_valid_leaf_words = true := by
  unfold checkRelocFreeLeaf
  have h1 : decide (0 < rv64_sv39_pte_is_valid_leaf_words.length) = true := by decide
  have h2 : decide (4 * rv64_sv39_pte_is_valid_leaf_words.length ≤ 0x0F00) = true := by decide
  rw [h1, h2]; simp only [Bool.true_and]
  have hRng : List.range rv64_sv39_pte_is_valid_leaf_words.length = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := rfl
  rw [hRng]
  prove_all_decide

private theorem checkRelocFreeLeaf_opt_napot : checkRelocFreeLeaf opt_encode_pmp_napot_4k_words = true := by
  have hEq : opt_encode_pmp_napot_4k_words = opt_encode_pmp_napot_4k_words.take 4 ++ [0x00008067#32] := rfl
  rw [hEq]; exact checkRelocFreeLeaf_of_pure_ret _ (by decide) (by simp only [opt_encode_pmp_napot_4k_words, List.take]; prove_all_decide)

private theorem checkRelocFreeLeaf_opt_wx : checkRelocFreeLeaf opt_stage1_pmpcfg0_is_wx_locked_words = true := by
  have hEq : opt_stage1_pmpcfg0_is_wx_locked_words = opt_stage1_pmpcfg0_is_wx_locked_words.take 11 ++ [0x00008067#32] := rfl
  rw [hEq]; exact checkRelocFreeLeaf_of_pure_ret _ (by decide) (by simp only [opt_stage1_pmpcfg0_is_wx_locked_words, List.take]; prove_all_decide)

private theorem checkRelocFreeLeaf_opt_reqCap : checkRelocFreeLeaf opt_syscall_required_cap_words = true := by
  have hEq : opt_syscall_required_cap_words = opt_syscall_required_cap_words.take 6 ++ [0x00008067#32] := rfl
  rw [hEq]; exact checkRelocFreeLeaf_of_pure_ret _ (by decide) (by simp only [opt_syscall_required_cap_words, List.take]; prove_all_decide)

private theorem checkRelocFreeLeaf_opt_auth : checkRelocFreeLeaf opt_syscall_authorized_words = true := by
  have hEq : opt_syscall_authorized_words = opt_syscall_authorized_words.take 4 ++ [0x00008067#32] := rfl
  rw [hEq]; exact checkRelocFreeLeaf_of_pure_ret _ (by decide) (by simp only [opt_syscall_authorized_words, List.take]; prove_all_decide)

private theorem checkRelocFreeLeaf_opt_pte : checkRelocFreeLeaf sv39_pte_is_valid_leaf_branchless_words = true := by
  have hEq : sv39_pte_is_valid_leaf_branchless_words = sv39_pte_is_valid_leaf_branchless_words.take 5 ++ [0x00008067#32] := rfl
  rw [hEq]; exact checkRelocFreeLeaf_of_pure_ret _ (by decide) (by simp only [sv39_pte_is_valid_leaf_branchless_words, List.take]; prove_all_decide)

private def rustcKernelPackSpec : KernelPackSpec rustcKernelPack where
  fuelNapot   := 12
  fuelWx      := 32
  fuelReqCap  := 16
  fuelSysAuth := 16
  fuelPteLeaf := 16
  lenBound    := by decide
  relocNapot  := checkRelocFreeLeaf_rustc_napot
  relocWx     := checkRelocFreeLeaf_rustc_wx
  relocReqCap := checkRelocFreeLeaf_rustc_reqCap
  relocAuth   := checkRelocFreeLeaf_rustc_auth
  relocPte    := checkRelocFreeLeaf_rustc_pte
  specNapot   := fun regs base hRa hA0 => rustc_encode_pmp_napot_4k_valid regs base hRa hA0
  specWx      := fun regs cfg hRa hA0 => rustc_stage1_pmpcfg0_is_wx_locked_valid regs cfg hRa hA0
  specReqCap  := fun regs sid hRa hA0 => rustc_syscall_required_cap_valid regs sid hRa hA0
  specSysAuth := fun regs caps sid hRa hA0 hA1 => rustc_syscall_authorized_valid regs caps sid hRa hA0 hA1
  specPte     := fun regs pte hRa hA0 => rustc_sv39_pte_is_valid_leaf_valid regs pte hRa hA0

/-- Constructed purely compositionally from `rustcKernelPackSpec` via `kernelPackSpec_of_leafEquiv`
    and all 5 tightened `LeafFuncAbiEquiv` certificates! -/
private def superoptKernelPackSpec : KernelPackSpec superoptKernelPack :=
  kernelPackSpec_of_leafEquiv rustcKernelPackSpec 8 16 10 8 8
    (by decide) checkRelocFreeLeaf_opt_napot checkRelocFreeLeaf_opt_wx
    checkRelocFreeLeaf_opt_reqCap checkRelocFreeLeaf_opt_auth checkRelocFreeLeaf_opt_pte
    opt_encode_pmp_napot_4k_sys_ct_equiv.1
    opt_stage1_pmpcfg0_is_wx_locked_sys_ct_equiv.1
    opt_syscall_required_cap_sys_ct_equiv.1
    opt_syscall_authorized_sys_ct_equiv.1
    sv39_pte_leaf_branchless_sys_ct_equiv.1

private theorem rustc_pte_call_exact (regs : BitVec 5 → BitVec 64) (pte : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) (hA0 : regs 10#5 = pte)
    (hB0 : (pte &&& 1#64) ≠ 0#64) (hB2 : (pte &&& 4#64) ≠ 0#64) :
    let st' := execRv64Func 16 (mkRv64CallState rv64_sv39_pte_is_valid_leaf_words regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = (if BitVec.ult 0#64 (pte &&& 2#64) then 1#64 else 0#64) ∧
    st'.mcycle = 7 := by
  have hPte1 : (pte &&& 1#64 != 0#64) = true := bne_iff_ne.mpr hB0
  have hPte4 : (pte &&& 4#64 != 0#64) = true := bne_iff_ne.mpr hB2
  have hAt : ∀ i w, rv64_sv39_pte_is_valid_leaf_words[i]? = some w →
      readU32 (initStage3Mem rv64_sv39_pte_is_valid_leaf_words [] []) (MROM_BASE + BitVec.ofNat 64 (4 * i)) = w :=
    fun i w hi => readU32_initStage3Mem_at rv64_sv39_pte_is_valid_leaf_words i w (by decide) hi
  let s0 := mkRv64CallState rv64_sv39_pte_is_valid_leaf_words regs
  -- Step 0 (idx 0): andi a1, a0, 1
  have h0 : stepStage3 s0 = { writeReg3 { s0 with mcycle := 1 } 11#5 (pte &&& 1#64) with pc := MROM_BASE + 4#64 } := by
    have hw : readU32 s0.mem s0.pc = 0x00157593#32 := by simpa [s0, mkRv64CallState] using hAt 0 _ rfl
    have hev : evalCtAluStep s0 (decodeStage3 0x00157593#32) = some (11#5, pte &&& 1#64) := by
      rw [show decodeStage3 0x00157593#32 = .base (.andi 11#5 10#5 1#12) from rfl]
      dsimp only [evalCtAluStep]
      have ha0 : readReg3 s0 10#5 = pte := by unfold readReg3 s0 mkRv64CallState; simp [hA0]
      rw [ha0]; rfl
    exact stepStage3_eq_of_evalCtAluStep s0 0x00157593#32 11#5 (pte &&& 1#64) rfl rfl rfl
      (by show 0x80000000 ≤ MROM_BASE.toNat; decide) (by show MROM_BASE.toNat + 4 ≤ 0x80001000; decide) rfl hw hev
  let s1 := stepStage3 s0
  have hs1Pc : s1.pc = MROM_BASE + 4#64 := by dsimp only [s1]; rw [h0]
  have hs1Priv : s1.privMode = PRIV_M := by dsimp only [s1]; rw [h0]; rfl
  have hs1H : s1.halted = false := by dsimp only [s1]; rw [h0]; rfl
  have hs1T : s1.trapped = false := by dsimp only [s1]; rw [h0]; rfl
  have hs1Pmp : s1.pmpcfg0 = 0#64 := by dsimp only [s1]; rw [h0]; rfl
  have hs1Mem : s1.mem = s0.mem := by dsimp only [s1]; rw [h0]; rfl
  have hs1Cyc : s1.mcycle = 1 := by dsimp only [s1]; rw [h0]; rfl
  have hs1A1 : readReg3 s1 11#5 = pte &&& 1#64 := by dsimp only [s1]; rw [h0]; unfold readReg3 writeReg3; simp
  have hs1A0 : readReg3 s1 10#5 = pte := by dsimp only [s1]; rw [h0]; unfold readReg3 writeReg3 s0 mkRv64CallState; simp [hA0]
  have hs1Ra : readReg3 s1 1#5 = RustcValidation.RET_ADDR := by dsimp only [s1]; rw [h0]; unfold readReg3 writeReg3 s0 mkRv64CallState; simp [hRa]
  -- Step 1 (idx 1): bne a1, x0, +12 -> MROM_BASE + 16
  have h1 : stepStage3 s1 = { s1 with mcycle := 2, pc := MROM_BASE + 16#64 } := by
    have hw : readU32 s1.mem s1.pc = 0x00059663#32 := by rw [hs1Mem, hs1Pc]; exact hAt 1 _ rfl
    have hev : evalRelocBranch s1 (decodeStage3 0x00059663#32) = some (true, 12#13) := by
      rw [show decodeStage3 0x00059663#32 = .base (.bne 11#5 0#5 12#13) from rfl]
      dsimp only [evalRelocBranch]; rw [hs1A1]; change some (pte &&& 1#64 != 0#64, 12#13) = _; rw [hPte1]
    have hEq := stepStage3_mmode_branch_pmpAllow s1 0x00059663#32 true 12#13 hs1Priv hs1H hs1T
      (by rw [hs1Pc]; decide) (by rw [hs1Pc]; decide) (ctMModePmpReady_of_pmpOff s1 hs1Pmp).1 hw hev
      (fun _ => by rw [hs1Pc]; decide)
    rw [hEq, hs1Cyc, hs1Pc]; rfl
  let s2 := stepStage3 s1
  have hs2Pc : s2.pc = MROM_BASE + 16#64 := by dsimp only [s2]; rw [h1]
  have hs2Priv : s2.privMode = PRIV_M := by dsimp only [s2]; rw [h1]; exact hs1Priv
  have hs2H : s2.halted = false := by dsimp only [s2]; rw [h1]; exact hs1H
  have hs2T : s2.trapped = false := by dsimp only [s2]; rw [h1]; exact hs1T
  have hs2Pmp : s2.pmpcfg0 = 0#64 := by dsimp only [s2]; rw [h1]; exact hs1Pmp
  have hs2Mem : s2.mem = s0.mem := by dsimp only [s2]; rw [h1]; exact hs1Mem
  have hs2Cyc : s2.mcycle = 2 := by dsimp only [s2]; rw [h1]
  have hs2A0 : readReg3 s2 10#5 = pte := by dsimp only [s2]; rw [h1]; exact hs1A0
  have hs2Ra : readReg3 s2 1#5 = RustcValidation.RET_ADDR := by dsimp only [s2]; rw [h1]; exact hs1Ra
  -- Step 2 (idx 4): andi a1, a0, 4 -> pc := MROM_BASE + 20
  have h2 : stepStage3 s2 = { writeReg3 { s2 with mcycle := 3 } 11#5 (pte &&& 4#64) with pc := MROM_BASE + 20#64 } := by
    have hw : readU32 s2.mem s2.pc = 0x00457593#32 := by rw [hs2Mem, hs2Pc]; exact hAt 4 _ rfl
    have hev : evalCtAluStep s2 (decodeStage3 0x00457593#32) = some (11#5, pte &&& 4#64) := by
      rw [show decodeStage3 0x00457593#32 = .base (.andi 11#5 10#5 4#12) from rfl]
      dsimp only [evalCtAluStep]; rw [hs2A0]; rfl
    have hEq := stepStage3_eq_of_evalCtAluStep s2 0x00457593#32 11#5 (pte &&& 4#64)
      hs2Priv hs2H hs2T (by rw [hs2Pc]; decide) (by rw [hs2Pc]; decide) hs2Pmp hw hev
    rw [hEq, hs2Cyc, hs2Pc]; rfl
  let s3 := stepStage3 s2
  have hs3Pc : s3.pc = MROM_BASE + 20#64 := by dsimp only [s3]; rw [h2]
  have hs3Priv : s3.privMode = PRIV_M := by dsimp only [s3]; rw [h2]; exact hs2Priv
  have hs3H : s3.halted = false := by dsimp only [s3]; rw [h2]; exact hs2H
  have hs3T : s3.trapped = false := by dsimp only [s3]; rw [h2]; exact hs2T
  have hs3Pmp : s3.pmpcfg0 = 0#64 := by dsimp only [s3]; rw [h2]; exact hs2Pmp
  have hs3Mem : s3.mem = s0.mem := by dsimp only [s3]; rw [h2]; exact hs2Mem
  have hs3Cyc : s3.mcycle = 3 := by dsimp only [s3]; rw [h2]; rfl
  have hs3A1 : readReg3 s3 11#5 = pte &&& 4#64 := by dsimp only [s3]; rw [h2]; unfold readReg3 writeReg3; simp
  have hs3A0 : readReg3 s3 10#5 = pte := by
    dsimp only [s3]; rw [h2]; unfold readReg3 writeReg3
    simp only [show (10#5 == 0#5) = false by decide, show (11#5 == 0#5) = false by decide,
               show (10#5 == 11#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
    simpa [readReg3] using hs2A0
  have hs3Ra : readReg3 s3 1#5 = RustcValidation.RET_ADDR := by
    dsimp only [s3]; rw [h2]; unfold readReg3 writeReg3
    simp only [show (1#5 == 0#5) = false by decide, show (11#5 == 0#5) = false by decide,
               show (1#5 == 11#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
    simpa [readReg3] using hs2Ra
  -- Step 3 (idx 5): bne a1, x0, +16 -> MROM_BASE + 36
  have h3 : stepStage3 s3 = { s3 with mcycle := 4, pc := MROM_BASE + 36#64 } := by
    have hw : readU32 s3.mem s3.pc = 0x00059863#32 := by rw [hs3Mem, hs3Pc]; exact hAt 5 _ rfl
    have hev : evalRelocBranch s3 (decodeStage3 0x00059863#32) = some (true, 16#13) := by
      rw [show decodeStage3 0x00059863#32 = .base (.bne 11#5 0#5 16#13) from rfl]
      dsimp only [evalRelocBranch]; rw [hs3A1]; change some (pte &&& 4#64 != 0#64, 16#13) = _; rw [hPte4]
    have hEq := stepStage3_mmode_branch_pmpAllow s3 0x00059863#32 true 16#13 hs3Priv hs3H hs3T
      (by rw [hs3Pc]; decide) (by rw [hs3Pc]; decide) (ctMModePmpReady_of_pmpOff s3 hs3Pmp).1 hw hev
      (fun _ => by rw [hs3Pc]; decide)
    rw [hEq, hs3Cyc, hs3Pc]; rfl
  let s4 := stepStage3 s3
  have hs4Pc : s4.pc = MROM_BASE + 36#64 := by dsimp only [s4]; rw [h3]
  have hs4Priv : s4.privMode = PRIV_M := by dsimp only [s4]; rw [h3]; exact hs3Priv
  have hs4H : s4.halted = false := by dsimp only [s4]; rw [h3]; exact hs3H
  have hs4T : s4.trapped = false := by dsimp only [s4]; rw [h3]; exact hs3T
  have hs4Pmp : s4.pmpcfg0 = 0#64 := by dsimp only [s4]; rw [h3]; exact hs3Pmp
  have hs4Mem : s4.mem = s0.mem := by dsimp only [s4]; rw [h3]; exact hs3Mem
  have hs4Cyc : s4.mcycle = 4 := by dsimp only [s4]; rw [h3]
  have hs4A0 : readReg3 s4 10#5 = pte := by dsimp only [s4]; rw [h3]; exact hs3A0
  have hs4Ra : readReg3 s4 1#5 = RustcValidation.RET_ADDR := by dsimp only [s4]; rw [h3]; exact hs3Ra
  -- Step 4 (idx 9): andi a0, a0, 2 -> pc := MROM_BASE + 40
  have h4 : stepStage3 s4 = { writeReg3 { s4 with mcycle := 5 } 10#5 (pte &&& 2#64) with pc := MROM_BASE + 40#64 } := by
    have hw : readU32 s4.mem s4.pc = 0x00257513#32 := by rw [hs4Mem, hs4Pc]; exact hAt 9 _ rfl
    have hev : evalCtAluStep s4 (decodeStage3 0x00257513#32) = some (10#5, pte &&& 2#64) := by
      rw [show decodeStage3 0x00257513#32 = .base (.andi 10#5 10#5 2#12) from rfl]
      dsimp only [evalCtAluStep]; rw [hs4A0]; rfl
    have hEq := stepStage3_eq_of_evalCtAluStep s4 0x00257513#32 10#5 (pte &&& 2#64)
      hs4Priv hs4H hs4T (by rw [hs4Pc]; decide) (by rw [hs4Pc]; decide) hs4Pmp hw hev
    rw [hEq, hs4Cyc, hs4Pc]; rfl
  let s5 := stepStage3 s4
  have hs5Pc : s5.pc = MROM_BASE + 40#64 := by dsimp only [s5]; rw [h4]
  have hs5Priv : s5.privMode = PRIV_M := by dsimp only [s5]; rw [h4]; exact hs4Priv
  have hs5H : s5.halted = false := by dsimp only [s5]; rw [h4]; exact hs4H
  have hs5T : s5.trapped = false := by dsimp only [s5]; rw [h4]; exact hs4T
  have hs5Pmp : s5.pmpcfg0 = 0#64 := by dsimp only [s5]; rw [h4]; exact hs4Pmp
  have hs5Mem : s5.mem = s0.mem := by dsimp only [s5]; rw [h4]; exact hs4Mem
  have hs5Cyc : s5.mcycle = 5 := by dsimp only [s5]; rw [h4]; rfl
  have hs5A0 : readReg3 s5 10#5 = pte &&& 2#64 := by dsimp only [s5]; rw [h4]; unfold readReg3 writeReg3; simp
  have hs5Ra : readReg3 s5 1#5 = RustcValidation.RET_ADDR := by
    dsimp only [s5]; rw [h4]; unfold readReg3 writeReg3
    simp only [show (1#5 == 0#5) = false by decide, show (10#5 == 0#5) = false by decide,
               show (1#5 == 10#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
    simpa [readReg3] using hs4Ra
  -- Step 5 (idx 10): sltu a0, x0, a0 -> pc := MROM_BASE + 44
  have h5 : stepStage3 s5 =
      { writeReg3 { s5 with mcycle := 6 } 10#5 (if BitVec.ult 0#64 (pte &&& 2#64) then 1#64 else 0#64) with
        pc := MROM_BASE + 44#64 } := by
    have hw : readU32 s5.mem s5.pc = 0x00A03533#32 := by rw [hs5Mem, hs5Pc]; exact hAt 10 _ rfl
    have hev : evalCtAluStep s5 (decodeStage3 0x00A03533#32) =
        some (10#5, if BitVec.ult 0#64 (pte &&& 2#64) then 1#64 else 0#64) := by
      rw [show decodeStage3 0x00A03533#32 = .base (.sltu 10#5 0#5 10#5) from rfl]
      dsimp only [evalCtAluStep]; rw [hs5A0]; rfl
    have hEq := stepStage3_eq_of_evalCtAluStep s5 0x00A03533#32 10#5 _
      hs5Priv hs5H hs5T (by rw [hs5Pc]; decide) (by rw [hs5Pc]; decide) hs5Pmp hw hev
    rw [hEq, hs5Cyc, hs5Pc]; rfl
  let s6 := stepStage3 s5
  have hs6Pc : s6.pc = MROM_BASE + 44#64 := by dsimp only [s6]; rw [h5]
  have hs6Priv : s6.privMode = PRIV_M := by dsimp only [s6]; rw [h5]; exact hs5Priv
  have hs6H : s6.halted = false := by dsimp only [s6]; rw [h5]; exact hs5H
  have hs6T : s6.trapped = false := by dsimp only [s6]; rw [h5]; exact hs5T
  have hs6Pmp : s6.pmpcfg0 = 0#64 := by dsimp only [s6]; rw [h5]; exact hs5Pmp
  have hs6Mem : s6.mem = s0.mem := by dsimp only [s6]; rw [h5]; exact hs5Mem
  have hs6Cyc : s6.mcycle = 6 := by dsimp only [s6]; rw [h5]; rfl
  have hs6A0 : readReg3 s6 10#5 = (if BitVec.ult 0#64 (pte &&& 2#64) then 1#64 else 0#64) := by
    dsimp only [s6]; rw [h5]; unfold readReg3 writeReg3; simp
  have hs6Ra : readReg3 s6 1#5 = RustcValidation.RET_ADDR := by
    dsimp only [s6]; rw [h5]; unfold readReg3 writeReg3
    simp only [show (1#5 == 0#5) = false by decide, show (10#5 == 0#5) = false by decide,
               show (1#5 == 10#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
    simpa [readReg3] using hs5Ra
  -- Step 6 (idx 11): ret -> pc := RET_ADDR, mcycle := 7
  have h6 : stepStage3 s6 = { s6 with mcycle := 7, pc := RustcValidation.RET_ADDR } := by
    have hw : readU32 s6.mem s6.pc = 0x00008067#32 := by rw [hs6Mem, hs6Pc]; exact hAt 11 _ rfl
    have hEq := stepStage3_mmode_ret_pmpAllow s6 0x00008067#32 RustcValidation.RET_ADDR hs6Priv hs6H hs6T
      (by rw [hs6Pc]; decide) (by rw [hs6Pc]; decide) (ctMModePmpReady_of_pmpOff s6 hs6Pmp).1 hw dec_ret_splice hs6Ra (by decide)
    rw [hEq, hs6Cyc]
  have hExec : execRv64Func 16 s0 = { s6 with mcycle := 7, pc := RustcValidation.RET_ADDR } := by
    have hn0 : (s0.pc == RustcValidation.RET_ADDR) = false := by show (MROM_BASE == RustcValidation.RET_ADDR) = false; decide
    have hn1 : (s1.pc == RustcValidation.RET_ADDR) = false := by rw [hs1Pc]; decide
    have hn2 : (s2.pc == RustcValidation.RET_ADDR) = false := by rw [hs2Pc]; decide
    have hn3 : (s3.pc == RustcValidation.RET_ADDR) = false := by rw [hs3Pc]; decide
    have hn4 : (s4.pc == RustcValidation.RET_ADDR) = false := by rw [hs4Pc]; decide
    have hn5 : (s5.pc == RustcValidation.RET_ADDR) = false := by rw [hs5Pc]; decide
    have hn6 : (s6.pc == RustcValidation.RET_ADDR) = false := by rw [hs6Pc]; decide
    unfold execRv64Func; simp only [hn0, Bool.false_eq_true, ↓reduceIte]; change execRv64Func 15 s1 = _
    unfold execRv64Func; simp only [hn1, Bool.false_eq_true, ↓reduceIte]; change execRv64Func 14 s2 = _
    unfold execRv64Func; simp only [hn2, Bool.false_eq_true, ↓reduceIte]; change execRv64Func 13 s3 = _
    unfold execRv64Func; simp only [hn3, Bool.false_eq_true, ↓reduceIte]; change execRv64Func 12 s4 = _
    unfold execRv64Func; simp only [hn4, Bool.false_eq_true, ↓reduceIte]; change execRv64Func 11 s5 = _
    unfold execRv64Func; simp only [hn5, Bool.false_eq_true, ↓reduceIte]; change execRv64Func 10 s6 = _
    unfold execRv64Func; simp only [hn6, Bool.false_eq_true, ↓reduceIte, h6]
    unfold execRv64Func; simp
  dsimp only
  change (execRv64Func 16 s0).pc = _ ∧ (execRv64Func 16 s0).trapped = false ∧ (execRv64Func 16 s0).halted = false ∧
    readReg3 (execRv64Func 16 s0) 10#5 = _ ∧ (execRv64Func 16 s0).mcycle = 7
  rw [hExec]
  exact ⟨rfl, hs6T, hs6H, hs6A0, rfl⟩

private theorem rustc_pte_mcycle_7 (regs : BitVec 5 → BitVec 64) (pte : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) (hA0 : regs 10#5 = pte)
    (hB0 : (pte &&& 1#64) ≠ 0#64) (hB2 : (pte &&& 4#64) ≠ 0#64) :
    (execRv64Func 16 (mkRv64CallState rv64_sv39_pte_is_valid_leaf_words regs)).mcycle = 7 :=
  (rustc_pte_call_exact regs pte hRa hA0 hB0 hB2).2.2.2.2

private def rustcKernelPackCallSpec :
    KernelPackCallSpec rustcKernelPack 6 6 6 6 25 9 12 12 7 7 := by
  have hNapAll : (rv64_encode_pmp_napot_4k_words.take 5).all isRelocFreeAluInstr = true := by
    simp only [rv64_encode_pmp_napot_4k_words, List.take]; prove_all_decide
  have hNapKn : checkBlockAluKnown 0x00000401#32 (rv64_encode_pmp_napot_4k_words.take 5) = some 0x00000C01#32 := by decide
  have hWxAlu1 : (rv64_stage1_pmpcfg0_is_wx_locked_words.take 12).all isRelocFreeAluInstr = true := by decide
  have hWxAlu2 : ((rv64_stage1_pmpcfg0_is_wx_locked_words.drop 12).take 12).all isRelocFreeAluInstr = true := by decide
  have hWxKn1 : checkBlockAluKnown 0x00000401#32 (rv64_stage1_pmpcfg0_is_wx_locked_words.take 12) = some 0x00007C01#32 := by decide
  have hWxKn2 : checkBlockAluKnown 0x00007C01#32 ((rv64_stage1_pmpcfg0_is_wx_locked_words.drop 12).take 12) = some 0x00007C01#32 := by decide
  have hWxKn : checkBlockAluKnown 0x00000401#32 (rv64_stage1_pmpcfg0_is_wx_locked_words.take 12 ++ (rv64_stage1_pmpcfg0_is_wx_locked_words.drop 12).take 12) = some 0x00007C01#32 :=
    checkBlockAluKnown_append hWxKn1 hWxKn2
  have hWxVal : getRegList (evalAluList (rv64_stage1_pmpcfg0_is_wx_locked_words.take 12 ++ (rv64_stage1_pmpcfg0_is_wx_locked_words.drop 12).take 12) (mkRegs1 STAGE1_PMPCFG0)) 10#5 = 1#64 := by
    rw [evalAluList_append _ _ _ _ _ hWxKn1]
    decide
  have hReqAll : (rv64_syscall_required_cap_words.take 8).all isRelocFreeAluInstr = true := by
    simp only [rv64_syscall_required_cap_words, List.take]; prove_all_decide
  have hReqKn : checkBlockAluKnown 0x00000401#32 (rv64_syscall_required_cap_words.take 8) = some 0x00001C01#32 := by decide
  have hAuthAll : (rv64_syscall_authorized_words.take 11).all isRelocFreeAluInstr = true := by
    simp only [rv64_syscall_authorized_words, List.take]; prove_all_decide
  have hAuthKn : checkBlockAluKnown 0x00000C01#32 (rv64_syscall_authorized_words.take 11) = some 0x00003C01#32 := by decide
  exact
    { fuelNapot := 12, fuelWx := 32, fuelReqCap := 16, fuelSysAuth := 16, fuelPteLeaf := 16
    , lenBound := by decide
    , relocNapot := checkRelocFreeLeaf_rustc_napot
    , relocWx := checkRelocFreeLeaf_rustc_wx
    , relocReqCap := checkRelocFreeLeaf_rustc_reqCap
    , relocAuth := checkRelocFreeLeaf_rustc_auth
    , relocPte := checkRelocFreeLeaf_rustc_pte
    , call1 := fun regs hRa hA0 =>
        execRv64Func_straightLine_eval1 _ (rv64_encode_pmp_napot_4k_words.take 5) 12 0x00000C01#32
          0x80000000#64 STAGE1_PMPADDR0 regs rfl (by decide) (by decide) hNapAll hNapKn (by decide) (by decide) hRa hA0
    , call2 := fun regs hRa hA0 =>
        execRv64Func_straightLine_eval1 _ (rv64_encode_pmp_napot_4k_words.take 5) 12 0x00000C01#32
          0x80001000#64 STAGE1_PMPADDR1 regs rfl (by decide) (by decide) hNapAll hNapKn (by decide) (by decide) hRa hA0
    , call3 := fun regs hRa hA0 =>
        execRv64Func_straightLine_eval1 _ (rv64_encode_pmp_napot_4k_words.take 5) 12 0x00000C01#32
          0x80002000#64 STAGE1_PMPADDR2 regs rfl (by decide) (by decide) hNapAll hNapKn (by decide) (by decide) hRa hA0
    , call4 := fun regs hRa hA0 =>
        execRv64Func_straightLine_eval1 _ (rv64_encode_pmp_napot_4k_words.take 5) 12 0x00000C01#32
          0x80003000#64 STAGE1_PMPADDR3 regs rfl (by decide) (by decide) hNapAll hNapKn (by decide) (by decide) hRa hA0
    , call5 := fun regs hRa hA0 =>
        execRv64Func_straightLine_eval1 _ (rv64_stage1_pmpcfg0_is_wx_locked_words.take 12 ++ (rv64_stage1_pmpcfg0_is_wx_locked_words.drop 12).take 12) 32 0x00007C01#32
          STAGE1_PMPCFG0 1#64 regs rfl (by decide) (by decide) (by rw [List.all_append, hWxAlu1, hWxAlu2]; rfl) hWxKn (by decide) hWxVal hRa hA0
    , call6 := fun regs hRa hA0 =>
        execRv64Func_straightLine_eval1 _ (rv64_syscall_required_cap_words.take 8) 16 0x00001C01#32
          2#64 2#64 regs rfl (by decide) (by decide) hReqAll hReqKn (by decide) (by decide) hRa hA0
    , call7 := fun regs hRa hA0 hA1 =>
        execRv64Func_straightLine_eval2 _ (rv64_syscall_authorized_words.take 11) 16 0x00003C01#32
          3#64 2#64 1#64 regs rfl (by decide) (by decide) hAuthAll hAuthKn (by decide) (by decide) hRa hA0 hA1
    , call8 := fun regs hRa hA0 hA1 =>
        execRv64Func_straightLine_eval2 _ (rv64_syscall_authorized_words.take 11) 16 0x00003C01#32
          1#64 65#64 0#64 regs rfl (by decide) (by decide) hAuthAll hAuthKn (by decide) (by decide) hRa hA0 hA1
    , call9 := fun regs hRa hA0 => by
        have h := rustc_pte_call_exact regs 0x20000017#64 hRa hA0 (by decide) (by decide)
        dsimp only at h ⊢
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (by decide), h.2.2.2.2⟩
    , call10 := fun regs hRa hA0 => by
        have h := rustc_pte_call_exact regs 0x20000015#64 hRa hA0 (by decide) (by decide)
        dsimp only at h ⊢
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (by decide), h.2.2.2.2⟩ }

private def superoptKernelPackCallSpec :
    KernelPackCallSpec superoptKernelPack 5 5 5 5 12 7 5 5 6 6 := by
  have hNapAll : (opt_encode_pmp_napot_4k_words.take 4).all isRelocFreeAluInstr = true := by
    simp only [opt_encode_pmp_napot_4k_words, List.take]; prove_all_decide
  have hNapKn : checkBlockAluKnown 0x00000401#32 (opt_encode_pmp_napot_4k_words.take 4) = some 0x00000401#32 := by decide
  have hWxAll : (opt_stage1_pmpcfg0_is_wx_locked_words.take 11).all isRelocFreeAluInstr = true := by
    simp only [opt_stage1_pmpcfg0_is_wx_locked_words, List.take]; prove_all_decide
  have hWxKn : checkBlockAluKnown 0x00000401#32 (opt_stage1_pmpcfg0_is_wx_locked_words.take 11) = some 0x00001C01#32 := by decide
  have hReqAll : (opt_syscall_required_cap_words.take 6).all isRelocFreeAluInstr = true := by
    simp only [opt_syscall_required_cap_words, List.take]; prove_all_decide
  have hReqKn : checkBlockAluKnown 0x00000401#32 (opt_syscall_required_cap_words.take 6) = some 0x00001C01#32 := by decide
  have hAuthAll : (opt_syscall_authorized_words.take 4).all isRelocFreeAluInstr = true := by
    simp only [opt_syscall_authorized_words, List.take]; prove_all_decide
  have hAuthKn : checkBlockAluKnown 0x00000C01#32 (opt_syscall_authorized_words.take 4) = some 0x00001C01#32 := by decide
  have hPteAll : (sv39_pte_is_valid_leaf_branchless_words.take 5).all isRelocFreeAluInstr = true := by
    simp only [sv39_pte_is_valid_leaf_branchless_words, List.take]; prove_all_decide
  have hPteKn : checkBlockAluKnown 0x00000401#32 (sv39_pte_is_valid_leaf_branchless_words.take 5) = some 0x00000C01#32 := by decide
  exact
    { fuelNapot := 8, fuelWx := 16, fuelReqCap := 10, fuelSysAuth := 8, fuelPteLeaf := 8
    , lenBound := by decide
    , relocNapot := checkRelocFreeLeaf_opt_napot
    , relocWx := checkRelocFreeLeaf_opt_wx
    , relocReqCap := checkRelocFreeLeaf_opt_reqCap
    , relocAuth := checkRelocFreeLeaf_opt_auth
    , relocPte := checkRelocFreeLeaf_opt_pte
    , call1 := fun regs hRa hA0 =>
        execRv64Func_straightLine_eval1 _ (opt_encode_pmp_napot_4k_words.take 4) 8 0x00000401#32
          0x80000000#64 STAGE1_PMPADDR0 regs rfl (by decide) (by decide) hNapAll hNapKn (by decide) (by decide) hRa hA0
    , call2 := fun regs hRa hA0 =>
        execRv64Func_straightLine_eval1 _ (opt_encode_pmp_napot_4k_words.take 4) 8 0x00000401#32
          0x80001000#64 STAGE1_PMPADDR1 regs rfl (by decide) (by decide) hNapAll hNapKn (by decide) (by decide) hRa hA0
    , call3 := fun regs hRa hA0 =>
        execRv64Func_straightLine_eval1 _ (opt_encode_pmp_napot_4k_words.take 4) 8 0x00000401#32
          0x80002000#64 STAGE1_PMPADDR2 regs rfl (by decide) (by decide) hNapAll hNapKn (by decide) (by decide) hRa hA0
    , call4 := fun regs hRa hA0 =>
        execRv64Func_straightLine_eval1 _ (opt_encode_pmp_napot_4k_words.take 4) 8 0x00000401#32
          0x80003000#64 STAGE1_PMPADDR3 regs rfl (by decide) (by decide) hNapAll hNapKn (by decide) (by decide) hRa hA0
    , call5 := fun regs hRa hA0 =>
        execRv64Func_straightLine_eval1 _ (opt_stage1_pmpcfg0_is_wx_locked_words.take 11) 16 0x00001C01#32
          STAGE1_PMPCFG0 1#64 regs rfl (by decide) (by decide) hWxAll hWxKn (by decide) (by decide) hRa hA0
    , call6 := fun regs hRa hA0 =>
        execRv64Func_straightLine_eval1 _ (opt_syscall_required_cap_words.take 6) 10 0x00001C01#32
          2#64 2#64 regs rfl (by decide) (by decide) hReqAll hReqKn (by decide) (by decide) hRa hA0
    , call7 := fun regs hRa hA0 hA1 =>
        execRv64Func_straightLine_eval2 _ (opt_syscall_authorized_words.take 4) 8 0x00001C01#32
          3#64 2#64 1#64 regs rfl (by decide) (by decide) hAuthAll hAuthKn (by decide) (by decide) hRa hA0 hA1
    , call8 := fun regs hRa hA0 hA1 =>
        execRv64Func_straightLine_eval2 _ (opt_syscall_authorized_words.take 4) 8 0x00001C01#32
          1#64 65#64 0#64 regs rfl (by decide) (by decide) hAuthAll hAuthKn (by decide) (by decide) hRa hA0 hA1
    , call9 := fun regs hRa hA0 =>
        execRv64Func_straightLine_eval1 _ (sv39_pte_is_valid_leaf_branchless_words.take 5) 8 0x00000C01#32
          0x20000017#64 1#64 regs rfl (by decide) (by decide) hPteAll hPteKn (by decide) (by decide) hRa hA0
    , call10 := fun regs hRa hA0 =>
        execRv64Func_straightLine_eval1 _ (sv39_pte_is_valid_leaf_branchless_words.take 5) 8 0x00000C01#32
          0x20000015#64 0#64 regs rfl (by decide) (by decide) hPteAll hPteKn (by decide) (by decide) hRa hA0 }

private theorem rustcKernelPack_callCycles :
    packCallCycles rustcKernelPack rustcKernelPackSpec 6 6 6 6 25 9 12 12 7 7 := by
  have hNap : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR →
      (execRv64Func 12 (mkRv64CallState rv64_encode_pmp_napot_4k_words regs)).mcycle = 6 := fun regs hRa => by
    have hEq : rv64_encode_pmp_napot_4k_words = rv64_encode_pmp_napot_4k_words.take 5 ++ [0x00008067#32] := rfl
    rw [hEq]; exact execRv64Func_straightLine_mcycle _ 12 regs (by decide) (by decide)
      (by simp only [rv64_encode_pmp_napot_4k_words, List.take]; prove_all_decide) hRa
  have hWx : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR →
      (execRv64Func 32 (mkRv64CallState rv64_stage1_pmpcfg0_is_wx_locked_words regs)).mcycle = 25 := fun regs hRa => by
    have h1 : (rv64_stage1_pmpcfg0_is_wx_locked_words.take 12).all isRelocFreeAluInstr = true := by decide
    have h2 : ((rv64_stage1_pmpcfg0_is_wx_locked_words.drop 12).take 12).all isRelocFreeAluInstr = true := by decide
    have hEq : rv64_stage1_pmpcfg0_is_wx_locked_words =
        (rv64_stage1_pmpcfg0_is_wx_locked_words.take 12 ++
         (rv64_stage1_pmpcfg0_is_wx_locked_words.drop 12).take 12) ++ [0x00008067#32] := rfl
    rw [hEq]; exact execRv64Func_straightLine_mcycle _ 32 regs (by decide) (by decide)
      (by rw [List.all_append, h1, h2]; rfl) hRa
  have hReq : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR →
      (execRv64Func 16 (mkRv64CallState rv64_syscall_required_cap_words regs)).mcycle = 9 := fun regs hRa => by
    have hEq : rv64_syscall_required_cap_words = rv64_syscall_required_cap_words.take 8 ++ [0x00008067#32] := rfl
    rw [hEq]; exact execRv64Func_straightLine_mcycle _ 16 regs (by decide) (by decide)
      (by simp only [rv64_syscall_required_cap_words, List.take]; prove_all_decide) hRa
  have hAuth : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR →
      (execRv64Func 16 (mkRv64CallState rv64_syscall_authorized_words regs)).mcycle = 12 := fun regs hRa => by
    have hEq : rv64_syscall_authorized_words = rv64_syscall_authorized_words.take 11 ++ [0x00008067#32] := rfl
    rw [hEq]; exact execRv64Func_straightLine_mcycle _ 16 regs (by decide) (by decide)
      (by simp only [rv64_syscall_authorized_words, List.take]; prove_all_decide) hRa
  exact ⟨fun regs hRa _ => hNap regs hRa, fun regs hRa _ => hNap regs hRa,
         fun regs hRa _ => hNap regs hRa, fun regs hRa _ => hNap regs hRa,
         fun regs hRa _ => hWx regs hRa, fun regs hRa _ => hReq regs hRa,
         fun regs hRa _ _ => hAuth regs hRa, fun regs hRa _ _ => hAuth regs hRa,
         fun regs hRa hA0 => rustc_pte_mcycle_7 regs 0x20000017#64 hRa hA0 (by decide) (by decide),
         fun regs hRa hA0 => rustc_pte_mcycle_7 regs 0x20000015#64 hRa hA0 (by decide) (by decide)⟩

private theorem superoptKernelPack_callCycles :
    packCallCycles superoptKernelPack superoptKernelPackSpec 5 5 5 5 12 7 5 5 6 6 := by
  have hNap : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR →
      (execRv64Func 8 (mkRv64CallState opt_encode_pmp_napot_4k_words regs)).mcycle = 5 := fun regs hRa => by
    have hEq : opt_encode_pmp_napot_4k_words = opt_encode_pmp_napot_4k_words.take 4 ++ [0x00008067#32] := rfl
    rw [hEq]; exact execRv64Func_straightLine_mcycle _ 8 regs (by decide) (by decide)
      (by simp only [opt_encode_pmp_napot_4k_words, List.take]; prove_all_decide) hRa
  have hWx : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR →
      (execRv64Func 16 (mkRv64CallState opt_stage1_pmpcfg0_is_wx_locked_words regs)).mcycle = 12 := fun regs hRa => by
    have hEq : opt_stage1_pmpcfg0_is_wx_locked_words = opt_stage1_pmpcfg0_is_wx_locked_words.take 11 ++ [0x00008067#32] := rfl
    rw [hEq]; exact execRv64Func_straightLine_mcycle _ 16 regs (by decide) (by decide)
      (by simp only [opt_stage1_pmpcfg0_is_wx_locked_words, List.take]; prove_all_decide) hRa
  have hReq : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR →
      (execRv64Func 10 (mkRv64CallState opt_syscall_required_cap_words regs)).mcycle = 7 := fun regs hRa => by
    have hEq : opt_syscall_required_cap_words = opt_syscall_required_cap_words.take 6 ++ [0x00008067#32] := rfl
    rw [hEq]; exact execRv64Func_straightLine_mcycle _ 10 regs (by decide) (by decide)
      (by simp only [opt_syscall_required_cap_words, List.take]; prove_all_decide) hRa
  have hAuth : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR →
      (execRv64Func 8 (mkRv64CallState opt_syscall_authorized_words regs)).mcycle = 5 := fun regs hRa => by
    have hEq : opt_syscall_authorized_words = opt_syscall_authorized_words.take 4 ++ [0x00008067#32] := rfl
    rw [hEq]; exact execRv64Func_straightLine_mcycle _ 8 regs (by decide) (by decide)
      (by simp only [opt_syscall_authorized_words, List.take]; prove_all_decide) hRa
  have hPte : ∀ regs, regs 1#5 = RustcValidation.RET_ADDR →
      (execRv64Func 8 (mkRv64CallState sv39_pte_is_valid_leaf_branchless_words regs)).mcycle = 6 := fun regs hRa => by
    have hEq : sv39_pte_is_valid_leaf_branchless_words = sv39_pte_is_valid_leaf_branchless_words.take 5 ++ [0x00008067#32] := rfl
    rw [hEq]; exact execRv64Func_straightLine_mcycle _ 8 regs (by decide) (by decide)
      (by simp only [sv39_pte_is_valid_leaf_branchless_words, List.take]; prove_all_decide) hRa
  exact ⟨fun regs hRa _ => hNap regs hRa, fun regs hRa _ => hNap regs hRa,
         fun regs hRa _ => hNap regs hRa, fun regs hRa _ => hNap regs hRa,
         fun regs hRa _ => hWx regs hRa, fun regs hRa _ => hReq regs hRa,
         fun regs hRa _ _ => hAuth regs hRa, fun regs hRa _ _ => hAuth regs hRa,
         fun regs hRa _ => hPte regs hRa, fun regs hRa _ => hPte regs hRa⟩

/-! ### Section 6: Compact Sound Concrete Stepper for Browser `kernel.wasm` Boot Certificates -/

private theorem evalCtAluStep_congr (st1 st2 : Stage3State) (ins : Stage3Instr)
    (hPc : st1.pc = st2.pc) (hReg : ∀ r : BitVec 5, readReg3 st1 r = readReg3 st2 r) :
    evalCtAluStep st1 ins = evalCtAluStep st2 ins := by
  unfold evalCtAluStep
  cases ins with
  | mul _ _ _ | mulhu _ _ _ | mulDiv _ _ _ _
  | addiw _ _ _ | slliw _ _ _ | srliw _ _ _ | sraiw _ _ _
  | addw _ _ _ | subw _ _ _ | sllw _ _ _ | srlw _ _ _ | sraw _ _ _ =>
    simp only [hReg]
  | divu _ _ _ | remu _ _ _ | sfenceVma _ _ | fence | sret => rfl
  | base b =>
    cases b with
    | lui _ _ => rfl
    | auipc _ _ => simp only [hPc]
    | addi _ _ _ | slti _ _ _ | sltiu _ _ _ | xori _ _ _ | ori _ _ _ | andi _ _ _
    | slli _ _ _ | srli _ _ _ | srai _ _ _
    | add _ _ _ | sub _ _ _ | sll _ _ _ | slt _ _ _ | sltu _ _ _
    | xor _ _ _ | srl _ _ _ | sra _ _ _ | or _ _ _ | and _ _ _ =>
      simp only [hReg]
    | _ => rfl

private theorem evalRelocBranch_congr (st1 st2 : Stage3State) (ins : Stage3Instr)
    (hReg : ∀ r : BitVec 5, readReg3 st1 r = readReg3 st2 r) :
    evalRelocBranch st1 ins = evalRelocBranch st2 ins := by
  unfold evalRelocBranch
  cases ins with
  | base b =>
    cases b with
    | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
      simp only [hReg]
    | _ => rfl
  | _ => rfl

private theorem romTarget_eq (tgt : BitVec 64)
    (hLo : 0x80000000 ≤ tgt.toNat) (hHi : tgt.toNat < 0x80001000) (hMod : (tgt.toNat - 0x80000000) % 4 = 0) :
    MROM_BASE + BitVec.ofNat 64 (4 * ((tgt.toNat - 0x80000000) / 4)) = tgt ∧
    jumpMisaligned tgt = false := by
  have hM : MROM_BASE.toNat = 0x80000000 := rfl
  have hDivMod : 4 * ((tgt.toNat - 0x80000000) / 4) = tgt.toNat - 0x80000000 := by
    have hdm := Nat.div_add_mod (tgt.toNat - 0x80000000) 4
    omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hM, BitVec.toNat_ofNat, hDivMod,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [jumpMisaligned_eq_false_iff]; omega

private theorem stepStage3_mmode_jal_pmpAllow (st : Stage3State) (w : BitVec 32)
    (rd : BitVec 5) (off : BitVec 21)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : ∀ a : BitVec 64, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true)
    (hW : readU32 st.mem st.pc = w) (hDec : decodeStage3 w = .base (.jal rd off))
    (hAl : jumpMisaligned (st.pc + off.signExtend 64) = false) :
    stepStage3 st = { writeReg3 { st with mcycle := st.mcycle + 1 } rd (st.pc + 4#64) with
                      pc := st.pc + off.signExtend 64 } := by
  have ⟨hb, ht, hd⟩ := stepStage3_fetch_mmode_pmpAllow st hPriv hLo hHi hPmp
  have hc : st.stopped = false := hH
  unfold stepStage3
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, ht, hd, Bool.not_true, hW, hDec, hAl]

private theorem stepStage3_mmode_csrrw0_pmpAllow (st : Stage3State) (w : BitVec 32)
    (rs1 : BitVec 5) (csr : BitVec 12)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : ∀ a : BitVec 64, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true)
    (hW : readU32 st.mem st.pc = w) (hDec : decodeStage3 w = .base (.csrrw 0#5 rs1 csr))
    (hMin : ¬ (PRIV_M < csrMinPriv csr)) (hRo : csrReadOnly csr = false)
    (hEx : csrExists csr = true) :
    stepStage3 st = { writeCsr3 { st with mcycle := st.mcycle + 1 } csr (readReg3 st rs1) with
                      pc := st.pc + 4#64 } := by
  have ⟨hb, ht, hd⟩ := stepStage3_fetch_mmode_pmpAllow st hPriv hLo hHi hPmp
  have hc : st.stopped = false := hH
  unfold stepStage3
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, ht, hd, Bool.not_true, hW, hDec]
  have hPr : ∀ q : BitVec 2, decide (PRIV_M < q) = false := by decide
  simp only [hPriv, hPr, hRo, hEx, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, writeReg3, beq_self_eq_true]
  rfl

private theorem stepStage3_mmode_wfi_pmpAllow (st : Stage3State) (w : BitVec 32)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : ∀ a : BitVec 64, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true)
    (hW : readU32 st.mem st.pc = w) (hDec : decodeStage3 w = .base .wfi) :
    stepStage3 st = { st with mcycle := st.mcycle + 1, halted := true, pc := st.pc + 4#64 } := by
  have ⟨hb, ht, hd⟩ := stepStage3_fetch_mmode_pmpAllow st hPriv hLo hHi hPmp
  have hc : st.stopped = false := hH
  unfold stepStage3
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, ht, hd, Bool.not_true, hW, hDec]
  simp only [hPriv, show (PRIV_M == PRIV_U) = false by decide, show (PRIV_M == PRIV_S) = false by decide, wfiIllegal, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private structure SpliceFastState where
  pcIdx    : Nat
  regs     : List (BitVec 64)
  pmpcfg0  : BitVec 64
  pmpaddr0 : BitVec 64
  pmpaddr1 : BitVec 64
  pmpaddr2 : BitVec 64
  pmpaddr3 : BitVec 64
  mcycle   : Nat
  uartTx   : List (BitVec 8)
  halted   : Bool
  deriving DecidableEq, Repr

private def spliceFastInit : SpliceFastState :=
  { pcIdx := 0, regs := List.replicate 32 0#64
  , pmpcfg0 := 0#64, pmpaddr0 := 0#64, pmpaddr1 := 0#64, pmpaddr2 := 0#64, pmpaddr3 := 0#64
  , mcycle := 0, uartTx := [], halted := false }

private def spliceFastStep (rom : List (BitVec 32)) (f : SpliceFastState) : Option SpliceFastState :=
  if f.halted then some f
  else
    match rom[f.pcIdx]? with
    | none => none
    | some w =>
      let pc64 := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx)
      let ins := decodeStage3 w
      let refSt : Stage3State := { pc := pc64, regs := getRegList f.regs }
      match evalCtAluStep refSt ins with
      | some (rd, v) =>
        some { f with pcIdx := f.pcIdx + 1, regs := setRegList f.regs rd v, mcycle := f.mcycle + 1 }
      | none =>
        match evalRelocBranch refSt ins with
        | some (take, off) =>
          if !take then
            some { f with pcIdx := f.pcIdx + 1, mcycle := f.mcycle + 1 }
          else
            let tgt := pc64 + off.signExtend 64
            if 0x80000000 ≤ tgt.toNat && tgt.toNat < 0x80001000 && (tgt.toNat - 0x80000000) % 4 == 0 then
              some { f with pcIdx := (tgt.toNat - 0x80000000) / 4, mcycle := f.mcycle + 1 }
            else none
        | none =>
          match ins with
          | .base (.jal rd off) =>
            let tgt := pc64 + off.signExtend 64
            if 0x80000000 ≤ tgt.toNat && tgt.toNat < 0x80001000 && (tgt.toNat - 0x80000000) % 4 == 0 then
              some { f with pcIdx := (tgt.toNat - 0x80000000) / 4,
                            regs := setRegList f.regs rd (pc64 + 4#64),
                            mcycle := f.mcycle + 1 }
            else none
          | .base (.jalr rd rs1 imm) =>
            let tgt := getRegList f.regs 1#5
            if rd == 0#5 && rs1 == 1#5 && imm == 0#12 &&
               0x80000000 ≤ tgt.toNat && tgt.toNat < 0x80001000 && (tgt.toNat - 0x80000000) % 4 == 0 then
              some { f with pcIdx := (tgt.toNat - 0x80000000) / 4, mcycle := f.mcycle + 1 }
            else none
          | .base (.sb rs1 rs2 imm) =>
            if rs1 == 10#5 && rs2 == 11#5 && imm == 0#12 &&
               getRegList f.regs 10#5 == UART0_BASE &&
               f.pmpcfg0 == STAGE1_PMPCFG0 &&
               f.pmpaddr0 == STAGE1_PMPADDR0 && f.pmpaddr1 == STAGE1_PMPADDR1 &&
               f.pmpaddr2 == STAGE1_PMPADDR2 && f.pmpaddr3 == STAGE1_PMPADDR3 then
              let b := (getRegList f.regs 11#5).extractLsb' 0 8
              some { f with pcIdx := f.pcIdx + 1, mcycle := f.mcycle + 1, uartTx := f.uartTx ++ [b] }
            else none
          | .base (.csrrw rd rs1 csr) =>
            if rd == 0#5 && f.pmpcfg0 == 0#64 then
              let v := getRegList f.regs rs1
              if csr == CSR_PMPADDR0 then
                some { f with pcIdx := f.pcIdx + 1, mcycle := f.mcycle + 1, pmpaddr0 := v &&& 0x003FFFFFFFFFFFFF#64 }
              else if csr == CSR_PMPADDR1 then
                some { f with pcIdx := f.pcIdx + 1, mcycle := f.mcycle + 1, pmpaddr1 := v &&& 0x003FFFFFFFFFFFFF#64 }
              else if csr == CSR_PMPADDR2 then
                some { f with pcIdx := f.pcIdx + 1, mcycle := f.mcycle + 1, pmpaddr2 := v &&& 0x003FFFFFFFFFFFFF#64 }
              else if csr == CSR_PMPADDR3 then
                some { f with pcIdx := f.pcIdx + 1, mcycle := f.mcycle + 1, pmpaddr3 := v &&& 0x003FFFFFFFFFFFFF#64 }
              else if csr == CSR_PMPCFG0 && v == STAGE1_PMPCFG0 && f.pmpaddr0 == STAGE1_PMPADDR0 then
                some { f with pcIdx := f.pcIdx + 1, mcycle := f.mcycle + 1, pmpcfg0 := STAGE1_PMPCFG0 }
              else none
            else none
          | .base .wfi =>
            some { f with pcIdx := f.pcIdx + 1, mcycle := f.mcycle + 1, halted := true }
          | _ => none

private def spliceFastRun (rom : List (BitVec 32)) : Nat → SpliceFastState → Option SpliceFastState
  | 0, f => some f
  | n + 1, f =>
    match spliceFastStep rom f with
    | some f' => spliceFastRun rom n f'
    | none => none

private def spliceFastMatchesObs (rom : List (BitVec 32)) (steps expCycles : Nat) : Bool :=
  match spliceFastRun rom steps spliceFastInit with
  | none => false
  | some f =>
    f.uartTx == expectedSpliceUart &&
    f.pmpcfg0 == STAGE1_PMPCFG0 &&
    f.pmpaddr0 == STAGE1_PMPADDR0 &&
    f.pmpaddr1 == STAGE1_PMPADDR1 &&
    f.pmpaddr2 == STAGE1_PMPADDR2 &&
    f.pmpaddr3 == STAGE1_PMPADDR3 &&
    f.halted &&
    f.mcycle == expCycles

private structure FastRefines (rom : List (BitVec 32)) (f : SpliceFastState) (st : Stage3State) : Prop where
  rLen     : f.regs.length = 32
  priv     : st.privMode = PRIV_M
  trap     : st.trapped = false
  halted   : st.halted = f.halted
  mem      : st.mem = initStage3Mem rom [] []
  pc       : st.pc = MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx)
  regs     : ∀ r : BitVec 5, readReg3 st r = getRegList f.regs r
  cfg      : st.pmpcfg0 = f.pmpcfg0
  pa0      : st.pmpaddr0 = f.pmpaddr0
  pa1      : st.pmpaddr1 = f.pmpaddr1
  pa2      : st.pmpaddr2 = f.pmpaddr2
  pa3      : st.pmpaddr3 = f.pmpaddr3
  mcycle   : st.mcycle = f.mcycle
  uart     : st.uartTx = f.uartTx
  pmpRdy   : CtMModePmpReady st
  mprv     : st.mstatus.getLsbD 17 = false

private theorem spliceFastStep_refines (rom : List (BitVec 32)) (hRomLen : 4 * rom.length ≤ 0x1000)
    (f f' : SpliceFastState) (st : Stage3State)
    (hRef : FastRefines rom f st) (hStep : spliceFastStep rom f = some f') :
    FastRefines rom f' (stepStage3 st) := by
  unfold spliceFastStep at hStep
  by_cases hH : f.halted = true
  · simp only [hH, ↓reduceIte, Option.some.injEq] at hStep
    subst hStep
    have hStH : st.halted = true := hRef.halted.trans hH
    have hNoop : stepStage3 st = st := by
      rw [stepStage3, Stage3State.stopped, hStH]; rfl
    rw [hNoop]; exact hRef
  · have hHf : f.halted = false := Bool.eq_false_iff.mpr hH
    have hStHf : st.halted = false := hRef.halted.trans hHf
    rw [hHf, ite_eq_right (fun h => Bool.false_ne_true h)] at hStep
    cases hw : rom[f.pcIdx]? with
    | none => rw [hw] at hStep; cases hStep
    | some w =>
      rw [hw] at hStep
      dsimp only at hStep
      have hIdxLt : f.pcIdx < rom.length := (List.getElem?_eq_some_iff.mp hw).1
      have hM : MROM_BASE.toNat = 0x80000000 := rfl
      have hLo : 0x80000000 ≤ st.pc.toNat := by
        rw [hRef.pc, BitVec.toNat_add, hM, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hHi : st.pc.toNat + 4 ≤ 0x80001000 := by
        rw [hRef.pc, BitVec.toNat_add, hM, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hW : readU32 st.mem st.pc = w := by
        rw [hRef.mem, hRef.pc]; exact readU32_initStage3Mem_at rom f.pcIdx w hRomLen hw
      have hNextPc : st.pc + 4#64 = MROM_BASE + BitVec.ofNat 64 (4 * (f.pcIdx + 1)) := by
        rw [hRef.pc]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hM]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        omega
      let refSt : Stage3State := { pc := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx), regs := getRegList f.regs }
      have hRefRegs : ∀ r : BitVec 5, readReg3 st r = readReg3 refSt r := by
        intro r; rw [hRef.regs r]; unfold readReg3 refSt getRegList
        by_cases h0 : (r == 0#5) = true <;> simp [h0]
      have hReadWr : ∀ (rd : BitVec 5) (v : BitVec 64) (npc : BitVec 64) (r : BitVec 5),
          readReg3 ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := npc }) r =
            getRegList (setRegList f.regs rd v) r := by
        intro rd v npc r
        rw [getRegList_setRegList f.regs hRef.rLen rd r v, ← hRef.regs r]
        unfold readReg3 writeReg3
        by_cases hr0 : (r == 0#5) = true
        · by_cases hrd0 : (rd == 0#5) = true <;> simp [hr0]
        · by_cases hrd0 : (rd == 0#5) = true
          · have heq : rd = 0#5 := beq_iff_eq.mp hrd0; subst heq; simp [hr0]
          · simp only [hr0, hrd0, Bool.false_eq_true, ↓reduceIte]
      have hWrMeta : ∀ (rd : BitVec 5) (v : BitVec 64) (npc : BitVec 64),
          let s' := { writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := npc }
          s'.privMode = PRIV_M ∧ s'.trapped = false ∧ s'.halted = false ∧
          s'.mem = initStage3Mem rom [] [] ∧ s'.mcycle = f.mcycle + 1 ∧
          s'.uartTx = f.uartTx ∧ PmpRegsEq s' st := by
        intro rd v npc
        unfold writeReg3 PmpRegsEq
        by_cases h0 : (rd == 0#5) = true <;>
          simp [h0, hRef.priv, hRef.trap, hStHf, hRef.mem, hRef.mcycle, hRef.uart]
      cases hAlu : evalCtAluStep refSt (decodeStage3 w) with
      | some p =>
        rcases p with ⟨rd, v⟩
        rw [hAlu] at hStep; cases hStep
        have hEvSt : evalCtAluStep st (decodeStage3 w) = some (rd, v) :=
          (evalCtAluStep_congr st refSt (decodeStage3 w) hRef.pc hRefRegs).trans hAlu
        have hEq := stepStage3_eq_of_evalCtAluStep_pmpAllow st w rd v hRef.priv hStHf hRef.trap hLo hHi hRef.pmpRdy.1 hW hEvSt
        have hM' := hWrMeta rd v (st.pc + 4#64)
        rw [hEq]
        exact
          { rLen := by rw [setRegList_len]; exact hRef.rLen
          , priv := hM'.1, trap := hM'.2.1, halted := hM'.2.2.1
          , mem := hM'.2.2.2.1, pc := hNextPc
          , regs := hReadWr rd v (st.pc + 4#64)
          , cfg := hM'.2.2.2.2.2.2.1.trans hRef.cfg
          , pa0 := hM'.2.2.2.2.2.2.2.1.trans hRef.pa0
          , pa1 := hM'.2.2.2.2.2.2.2.2.1.trans hRef.pa1
          , pa2 := hM'.2.2.2.2.2.2.2.2.2.1.trans hRef.pa2
          , pa3 := hM'.2.2.2.2.2.2.2.2.2.2.1.trans hRef.pa3
          , mcycle := hM'.2.2.2.2.1, uart := hM'.2.2.2.2.2.1
          , pmpRdy := ctMModePmpReady_of_pmpRegsEq hM'.2.2.2.2.2.2 hRef.pmpRdy, mprv := (by unfold writeReg3; split <;> exact hRef.mprv) }
      | none =>
        rw [hAlu] at hStep
        cases hBr : evalRelocBranch refSt (decodeStage3 w) with
        | some p =>
          rcases p with ⟨take, off⟩
          rw [hBr] at hStep
          have hEvSt : evalRelocBranch st (decodeStage3 w) = some (take, off) :=
            (evalRelocBranch_congr st refSt (decodeStage3 w) hRefRegs).trans hBr
          have hStepBr := stepStage3_mmode_branch_pmpAllow st w take off hRef.priv hStHf hRef.trap hLo hHi hRef.pmpRdy.1 hW hEvSt
          cases take
          · simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hStep
            subst hStep
            rw [hStepBr (fun h => absurd h Bool.false_ne_true)]
            exact
              { rLen := hRef.rLen, priv := hRef.priv, trap := hRef.trap, halted := hStHf
              , mem := hRef.mem, pc := by simp only [Bool.false_eq_true, ↓reduceIte, hNextPc]
              , regs := hRef.regs, cfg := hRef.cfg, pa0 := hRef.pa0, pa1 := hRef.pa1
              , pa2 := hRef.pa2, pa3 := hRef.pa3, mcycle := by dsimp only; rw [hRef.mcycle]
              , uart := hRef.uart, pmpRdy := ctMModePmpReady_of_pmpRegsEq (pmpRegsEq_refl st) hRef.pmpRdy, mprv := hRef.mprv }
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
            split at hStep
            · rename_i hCond
              cases hStep
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
              have hTgt := romTarget_eq (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + off.signExtend 64) hCond.1.1 hCond.1.2 hCond.2
              rw [hStepBr (fun _ => by rw [hRef.pc]; exact hTgt.2)]
              exact
                { rLen := hRef.rLen, priv := hRef.priv, trap := hRef.trap, halted := hStHf
                , mem := hRef.mem, pc := by simp only [↓reduceIte, hRef.pc]; exact hTgt.1.symm
                , regs := hRef.regs, cfg := hRef.cfg, pa0 := hRef.pa0, pa1 := hRef.pa1
                , pa2 := hRef.pa2, pa3 := hRef.pa3, mcycle := by dsimp only; rw [hRef.mcycle]
                , uart := hRef.uart, pmpRdy := ctMModePmpReady_of_pmpRegsEq (pmpRegsEq_refl st) hRef.pmpRdy, mprv := hRef.mprv }
            · cases hStep
        | none =>
          rw [hBr] at hStep
          cases hDec : decodeStage3 w with
          | base b =>
            rw [hDec] at hStep
            cases b with
            | jal rd off =>
              dsimp only at hStep
              split at hStep
              · rename_i hCond
                cases hStep
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
                have hTgt := romTarget_eq (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + off.signExtend 64) hCond.1.1 hCond.1.2 hCond.2
                have hEq := stepStage3_mmode_jal_pmpAllow st w rd off hRef.priv hStHf hRef.trap hLo hHi hRef.pmpRdy.1 hW hDec
                  (by rw [hRef.pc]; exact hTgt.2)
                have hM' := hWrMeta rd (st.pc + 4#64) (st.pc + off.signExtend 64)
                rw [hEq]
                exact
                  { rLen := by rw [setRegList_len]; exact hRef.rLen
                  , priv := hM'.1, trap := hM'.2.1, halted := hM'.2.2.1
                  , mem := hM'.2.2.2.1, pc := by dsimp only; rw [hRef.pc]; exact hTgt.1.symm
                  , regs := fun r => by rw [hRef.pc] at *; exact hReadWr rd (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64) _ r
                  , cfg := hM'.2.2.2.2.2.2.1.trans hRef.cfg
                  , pa0 := hM'.2.2.2.2.2.2.2.1.trans hRef.pa0
                  , pa1 := hM'.2.2.2.2.2.2.2.2.1.trans hRef.pa1
                  , pa2 := hM'.2.2.2.2.2.2.2.2.2.1.trans hRef.pa2
                  , pa3 := hM'.2.2.2.2.2.2.2.2.2.2.1.trans hRef.pa3
                  , mcycle := hM'.2.2.2.2.1, uart := hM'.2.2.2.2.2.1
                  , pmpRdy := ctMModePmpReady_of_pmpRegsEq hM'.2.2.2.2.2.2 hRef.pmpRdy, mprv := (by unfold writeReg3; split <;> exact hRef.mprv) }
              · cases hStep
            | jalr rd rs1 imm =>
              dsimp only at hStep
              split at hStep
              · rename_i hCond
                cases hStep
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
                rcases hCond with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hLoT⟩, hHiT⟩, hModT⟩
                have hTgt := romTarget_eq (getRegList f.regs 1#5) hLoT hHiT hModT
                have hEq := stepStage3_mmode_ret_pmpAllow st w (getRegList f.regs 1#5) hRef.priv hStHf hRef.trap
                  hLo hHi hRef.pmpRdy.1 hW hDec (hRef.regs 1#5) hTgt.2
                rw [hEq]
                exact
                  { rLen := hRef.rLen, priv := hRef.priv, trap := hRef.trap, halted := hStHf
                  , mem := hRef.mem, pc := hTgt.1.symm
                  , regs := hRef.regs, cfg := hRef.cfg, pa0 := hRef.pa0, pa1 := hRef.pa1
                  , pa2 := hRef.pa2, pa3 := hRef.pa3, mcycle := by dsimp only; rw [hRef.mcycle]
                  , uart := hRef.uart, pmpRdy := ctMModePmpReady_of_pmpRegsEq (pmpRegsEq_refl st) hRef.pmpRdy, mprv := hRef.mprv }
              · cases hStep
            | sb rs1 rs2 imm =>
              dsimp only at hStep
              split at hStep
              · rename_i hCond
                cases hStep
                simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hA0⟩, hC⟩, hP0⟩, hP1⟩, hP2⟩, hP3⟩
                have hSbEq := stepStage3_mmode_sb_uart_dec st w ((getRegList f.regs 11#5).extractLsb' 0 8)
                  hRef.priv hStHf hRef.trap hLo hHi hRef.pmpRdy hRef.mprv
                  (hRef.cfg.trans hC) (hRef.pa0.trans hP0) (hRef.pa1.trans hP1)
                  (hRef.pa2.trans hP2) (hRef.pa3.trans hP3) hW hDec
                  ((hRef.regs 10#5).trans hA0) (congrArg (BitVec.extractLsb' 0 8) (hRef.regs 11#5))
                rw [hSbEq]
                exact
                  { rLen := hRef.rLen, priv := hRef.priv, trap := hRef.trap, halted := hStHf
                  , mem := hRef.mem, pc := hNextPc
                  , regs := hRef.regs, cfg := hRef.cfg, pa0 := hRef.pa0, pa1 := hRef.pa1
                  , pa2 := hRef.pa2, pa3 := hRef.pa3, mcycle := by dsimp only; rw [hRef.mcycle]
                  , uart := by dsimp only; rw [hRef.uart]
                  , pmpRdy := ctMModePmpReady_of_pmpRegsEq (pmpRegsEq_refl st) hRef.pmpRdy, mprv := hRef.mprv }
              · cases hStep
            | csrrw rd rs1 csr =>
              dsimp only at hStep
              split at hStep
              · rename_i hCsrPre
                simp only [Bool.and_eq_true, beq_iff_eq] at hCsrPre
                rcases hCsrPre with ⟨rfl, hCfg0⟩
                have hCfgEq : st.pmpcfg0 = 0#64 := hRef.cfg.trans hCfg0
                have hV : readReg3 st rs1 = getRegList f.regs rs1 := hRef.regs rs1
                by_cases hc0 : (csr == CSR_PMPADDR0) = true
                · simp only [hc0, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
                  have hCsrEq : csr = CSR_PMPADDR0 := beq_iff_eq.mp hc0; subst hCsrEq
                  have hEq := stepStage3_mmode_csrrw0_pmpAllow st w rs1 CSR_PMPADDR0 hRef.priv hStHf hRef.trap
                    hLo hHi hRef.pmpRdy.1 hW hDec (by decide) (by decide) (by decide)
                  rw [hEq, hV]
                  have hWr : writeCsr3 { st with mcycle := st.mcycle + 1 } CSR_PMPADDR0 (getRegList f.regs rs1) =
                      { st with mcycle := st.mcycle + 1, pmpaddr0 := getRegList f.regs rs1 &&& 0x003FFFFFFFFFFFFF#64 } := by
                    unfold writeCsr3; simp only [hCfgEq, show (CSR_PMPADDR0 == CSR_MSTATUS) = false by decide,
                      show (CSR_PMPADDR0 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR0 == CSR_MEPC) = false by decide,
                      show (CSR_PMPADDR0 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR0 == CSR_MTVAL) = false by decide,
                      show (CSR_PMPADDR0 == CSR_PMPCFG0) = false by decide, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
                      show pmpAddrLocked8 0#64 ⟨0, by decide⟩ = false by decide]
                  rw [hWr]
                  exact
                    { rLen := hRef.rLen, priv := hRef.priv, trap := hRef.trap, halted := hStHf
                    , mem := hRef.mem, pc := hNextPc, regs := hRef.regs, cfg := hRef.cfg
                    , pa0 := rfl, pa1 := hRef.pa1, pa2 := hRef.pa2, pa3 := hRef.pa3
                    , mcycle := by dsimp only; rw [hRef.mcycle]
                    , uart := hRef.uart, pmpRdy := ctMModePmpReady_of_pmpOff _ hCfgEq, mprv := hRef.mprv }
                · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hStep
                  by_cases hc1 : (csr == CSR_PMPADDR1) = true
                  · simp only [hc1, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
                    have hCsrEq : csr = CSR_PMPADDR1 := beq_iff_eq.mp hc1; subst hCsrEq
                    have hEq := stepStage3_mmode_csrrw0_pmpAllow st w rs1 CSR_PMPADDR1 hRef.priv hStHf hRef.trap
                      hLo hHi hRef.pmpRdy.1 hW hDec (by decide) (by decide) (by decide)
                    rw [hEq, hV]
                    have hWr : writeCsr3 { st with mcycle := st.mcycle + 1 } CSR_PMPADDR1 (getRegList f.regs rs1) =
                        { st with mcycle := st.mcycle + 1, pmpaddr1 := getRegList f.regs rs1 &&& 0x003FFFFFFFFFFFFF#64 } := by
                      unfold writeCsr3; simp only [hCfgEq, show (CSR_PMPADDR1 == CSR_MSTATUS) = false by decide,
                        show (CSR_PMPADDR1 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR1 == CSR_MEPC) = false by decide,
                        show (CSR_PMPADDR1 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR1 == CSR_MTVAL) = false by decide,
                        show (CSR_PMPADDR1 == CSR_PMPCFG0) = false by decide, show (CSR_PMPADDR1 == CSR_PMPADDR0) = false by decide,
                        beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
                        show pmpAddrLocked8 0#64 ⟨1, by decide⟩ = false by decide]
                    rw [hWr]
                    exact
                      { rLen := hRef.rLen, priv := hRef.priv, trap := hRef.trap, halted := hStHf
                      , mem := hRef.mem, pc := hNextPc, regs := hRef.regs, cfg := hRef.cfg
                      , pa0 := hRef.pa0, pa1 := rfl, pa2 := hRef.pa2, pa3 := hRef.pa3
                      , mcycle := by dsimp only; rw [hRef.mcycle]
                      , uart := hRef.uart, pmpRdy := ctMModePmpReady_of_pmpOff _ hCfgEq, mprv := hRef.mprv }
                  · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hStep
                    by_cases hc2 : (csr == CSR_PMPADDR2) = true
                    · simp only [hc2, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
                      have hCsrEq : csr = CSR_PMPADDR2 := beq_iff_eq.mp hc2; subst hCsrEq
                      have hEq := stepStage3_mmode_csrrw0_pmpAllow st w rs1 CSR_PMPADDR2 hRef.priv hStHf hRef.trap
                        hLo hHi hRef.pmpRdy.1 hW hDec (by decide) (by decide) (by decide)
                      rw [hEq, hV]
                      have hWr : writeCsr3 { st with mcycle := st.mcycle + 1 } CSR_PMPADDR2 (getRegList f.regs rs1) =
                          { st with mcycle := st.mcycle + 1, pmpaddr2 := getRegList f.regs rs1 &&& 0x003FFFFFFFFFFFFF#64 } := by
                        unfold writeCsr3; simp only [hCfgEq, show (CSR_PMPADDR2 == CSR_MSTATUS) = false by decide,
                          show (CSR_PMPADDR2 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR2 == CSR_MEPC) = false by decide,
                          show (CSR_PMPADDR2 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR2 == CSR_MTVAL) = false by decide,
                          show (CSR_PMPADDR2 == CSR_PMPCFG0) = false by decide, show (CSR_PMPADDR2 == CSR_PMPADDR0) = false by decide,
                          show (CSR_PMPADDR2 == CSR_PMPADDR1) = false by decide, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
                          show pmpAddrLocked8 0#64 ⟨2, by decide⟩ = false by decide]
                      rw [hWr]
                      exact
                        { rLen := hRef.rLen, priv := hRef.priv, trap := hRef.trap, halted := hStHf
                        , mem := hRef.mem, pc := hNextPc, regs := hRef.regs, cfg := hRef.cfg
                        , pa0 := hRef.pa0, pa1 := hRef.pa1, pa2 := rfl, pa3 := hRef.pa3
                        , mcycle := by dsimp only; rw [hRef.mcycle]
                        , uart := hRef.uart, pmpRdy := ctMModePmpReady_of_pmpOff _ hCfgEq, mprv := hRef.mprv }
                    · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hStep
                      by_cases hc3 : (csr == CSR_PMPADDR3) = true
                      · simp only [hc3, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
                        have hCsrEq : csr = CSR_PMPADDR3 := beq_iff_eq.mp hc3; subst hCsrEq
                        have hEq := stepStage3_mmode_csrrw0_pmpAllow st w rs1 CSR_PMPADDR3 hRef.priv hStHf hRef.trap
                          hLo hHi hRef.pmpRdy.1 hW hDec (by decide) (by decide) (by decide)
                        rw [hEq, hV]
                        have hWr : writeCsr3 { st with mcycle := st.mcycle + 1 } CSR_PMPADDR3 (getRegList f.regs rs1) =
                            { st with mcycle := st.mcycle + 1, pmpaddr3 := getRegList f.regs rs1 &&& 0x003FFFFFFFFFFFFF#64 } := by
                          unfold writeCsr3; simp only [hCfgEq, show (CSR_PMPADDR3 == CSR_MSTATUS) = false by decide,
                            show (CSR_PMPADDR3 == CSR_MTVEC) = false by decide, show (CSR_PMPADDR3 == CSR_MEPC) = false by decide,
                            show (CSR_PMPADDR3 == CSR_MCAUSE) = false by decide, show (CSR_PMPADDR3 == CSR_MTVAL) = false by decide,
                            show (CSR_PMPADDR3 == CSR_PMPCFG0) = false by decide, show (CSR_PMPADDR3 == CSR_PMPADDR0) = false by decide,
                            show (CSR_PMPADDR3 == CSR_PMPADDR1) = false by decide, show (CSR_PMPADDR3 == CSR_PMPADDR2) = false by decide,
                            beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
                            show pmpAddrLocked8 0#64 ⟨3, by decide⟩ = false by decide]
                        rw [hWr]
                        exact
                          { rLen := hRef.rLen, priv := hRef.priv, trap := hRef.trap, halted := hStHf
                          , mem := hRef.mem, pc := hNextPc, regs := hRef.regs, cfg := hRef.cfg
                          , pa0 := hRef.pa0, pa1 := hRef.pa1, pa2 := hRef.pa2, pa3 := rfl
                          , mcycle := by dsimp only; rw [hRef.mcycle]
                          , uart := hRef.uart, pmpRdy := ctMModePmpReady_of_pmpOff _ hCfgEq, mprv := hRef.mprv }
                      · simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hStep
                        split at hStep
                        · rename_i hLock
                          cases hStep
                          simp only [Bool.and_eq_true, beq_iff_eq] at hLock
                          rcases hLock with ⟨⟨hCsrCfg, hValCfg⟩, hPa0Eq⟩
                          subst hCsrCfg
                          have hEq := stepStage3_mmode_csrrw0_pmpAllow st w rs1 CSR_PMPCFG0 hRef.priv hStHf hRef.trap
                            hLo hHi hRef.pmpRdy.1 hW hDec (by decide) (by decide) (by decide)
                          rw [hEq, hV, hValCfg]
                          have hWr : writeCsr3 { st with mcycle := st.mcycle + 1 } CSR_PMPCFG0 STAGE1_PMPCFG0 =
                              { st with mcycle := st.mcycle + 1, pmpcfg0 := STAGE1_PMPCFG0 } := by
                            unfold writeCsr3; simp only [hCfgEq, show (CSR_PMPCFG0 == CSR_MSTATUS) = false by decide,
                              show (CSR_PMPCFG0 == CSR_MTVEC) = false by decide, show (CSR_PMPCFG0 == CSR_MEPC) = false by decide,
                              show (CSR_PMPCFG0 == CSR_MCAUSE) = false by decide, show (CSR_PMPCFG0 == CSR_MTVAL) = false by decide,
                              beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
                              show writePmpCfg0Locked 0#64 STAGE1_PMPCFG0 = STAGE1_PMPCFG0 by decide]
                          rw [hWr]
                          exact
                            { rLen := hRef.rLen, priv := hRef.priv, trap := hRef.trap, halted := hStHf
                            , mem := hRef.mem, pc := hNextPc, regs := hRef.regs, cfg := rfl
                            , pa0 := hRef.pa0, pa1 := hRef.pa1, pa2 := hRef.pa2, pa3 := hRef.pa3
                            , mcycle := by dsimp only; rw [hRef.mcycle]
                            , uart := hRef.uart
                            , pmpRdy := ctMModePmpReady_of_stage1Pmp _ rfl (hRef.pa0.trans hPa0Eq), mprv := hRef.mprv }
                        · cases hStep
              · cases hStep
            | wfi =>
              cases hStep
              have hEq := stepStage3_mmode_wfi_pmpAllow st w hRef.priv hStHf hRef.trap hLo hHi hRef.pmpRdy.1 hW hDec
              rw [hEq]
              exact
                { rLen := hRef.rLen, priv := hRef.priv, trap := hRef.trap, halted := rfl
                , mem := hRef.mem, pc := hNextPc, regs := hRef.regs, cfg := hRef.cfg
                , pa0 := hRef.pa0, pa1 := hRef.pa1, pa2 := hRef.pa2, pa3 := hRef.pa3
                , mcycle := by dsimp only; rw [hRef.mcycle]
                , uart := hRef.uart, pmpRdy := ctMModePmpReady_of_pmpRegsEq (pmpRegsEq_refl st) hRef.pmpRdy, mprv := hRef.mprv }
            | _ => cases hStep
          | _ => rw [hDec] at hStep; cases hStep

private theorem spliceFastRun_refines (rom : List (BitVec 32)) (hRomLen : 4 * rom.length ≤ 0x1000) :
    ∀ (n : Nat) (f f' : SpliceFastState) (st : Stage3State),
      FastRefines rom f st →
      spliceFastRun rom n f = some f' →
      FastRefines rom f' (runStage3 n st)
  | 0, f, f', st, hRef, hRun => by
    simp only [spliceFastRun, Option.some.injEq] at hRun
    subst hRun; exact hRef
  | n + 1, f, f', st, hRef, hRun => by
    simp only [spliceFastRun] at hRun
    cases hs : spliceFastStep rom f with
    | none => rw [hs] at hRun; cases hRun
    | some f1 =>
      rw [hs] at hRun
      exact spliceFastRun_refines rom hRomLen n f1 f' (stepStage3 st)
        (spliceFastStep_refines rom hRomLen f f1 st hRef hs) hRun

private theorem spliceFastRun_add (rom : List (BitVec 32)) :
    ∀ (m n : Nat) (f0 f1 f2 : SpliceFastState),
      spliceFastRun rom m f0 = some f1 →
      spliceFastRun rom n f1 = some f2 →
      spliceFastRun rom (m + n) f0 = some f2
  | 0, n, f0, f1, f2, hm, hn => by
    simp only [spliceFastRun, Option.some.injEq] at hm; subst hm; simpa using hn
  | m + 1, n, f0, f1, f2, hm, hn => by
    simp only [spliceFastRun] at hm
    cases hs : spliceFastStep rom f0 with
    | none => rw [hs] at hm; cases hm
    | some fa =>
      rw [hs] at hm
      rw [Nat.succ_add]; simp only [spliceFastRun, hs]
      exact spliceFastRun_add rom m n fa f1 f2 hm hn

private theorem spliceFastMatchesObs_of_run (rom : List (BitVec 32)) (steps nTotal expCycles : Nat)
    (f : SpliceFastState)
    (hRomLen : 4 * rom.length ≤ 0x1000) (hLe : steps ≤ nTotal)
    (hRun : spliceFastRun rom steps spliceFastInit = some f)
    (hObs : (f.uartTx == expectedSpliceUart &&
             f.pmpcfg0 == STAGE1_PMPCFG0 &&
             f.pmpaddr0 == STAGE1_PMPADDR0 &&
             f.pmpaddr1 == STAGE1_PMPADDR1 &&
             f.pmpaddr2 == STAGE1_PMPADDR2 &&
             f.pmpaddr3 == STAGE1_PMPADDR3 &&
             f.halted &&
             f.mcycle == expCycles) = true) :
    observeSplice (runStage3 nTotal (mkStage3State rom [] [])) = expectedSpliceObs ∧
    (runStage3 nTotal (mkStage3State rom [] [])).mcycle = expCycles := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hObs
  rcases hObs with ⟨⟨⟨⟨⟨⟨⟨hUart, hCfg⟩, hP0⟩, hP1⟩, hP2⟩, hP3⟩, hHalt⟩, hCyc⟩
  have hInit : FastRefines rom spliceFastInit (mkStage3State rom [] []) :=
    { rLen := by decide
    , priv := rfl, trap := rfl, halted := rfl, mem := rfl
    , pc := by show MROM_BASE = MROM_BASE + BitVec.ofNat 64 (4 * 0); decide
    , regs := fun r => by
        unfold readReg3 mkStage3State getRegList spliceFastInit
        by_cases h0 : (r == 0#5) = true
        · simp [h0]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
                     List.getElem?_replicate, r.isLt, ↓reduceIte, Option.getD_some]
    , cfg := rfl, pa0 := rfl, pa1 := rfl, pa2 := rfl, pa3 := rfl
    , mcycle := rfl, uart := rfl
    , pmpRdy := ctMModePmpReady_of_pmpOff _ rfl, mprv := (by change (0x0000000A00001800#64).getLsbD 17 = false; decide) }
  have hEnd := spliceFastRun_refines rom hRomLen steps spliceFastInit f (mkStage3State rom [] []) hInit hRun
  have hHaltEnd : (runStage3 steps (mkStage3State rom [] [])).halted = true := hEnd.halted.trans hHalt
  rw [runStage3_halted_eq steps nTotal (mkStage3State rom [] []) hHaltEnd hLe]
  refine ⟨?_, hEnd.mcycle.trans hCyc⟩
  unfold observeSplice expectedSpliceObs
  rw [hEnd.uart.trans hUart, hEnd.cfg.trans hCfg, hEnd.pa0.trans hP0, hEnd.pa1.trans hP1,
      hEnd.pa2.trans hP2, hEnd.pa3.trans hP3, hEnd.priv, hHaltEnd, hEnd.trap]

private def baseCk1 : SpliceFastState :=
  { pcIdx := 17
  , regs := [0x0#64, 0x80000040#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x80003000#64, 0x20000DFF#64, 0x3FFFFFFFFFFC00#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x1000#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64]
  , pmpcfg0 := 0x0#64, pmpaddr0 := 0x200001FF#64
  , pmpaddr1 := 0x200005FF#64, pmpaddr2 := 0x200009FF#64, pmpaddr3 := 0x20000DFF#64
  , mcycle := 41, uartTx := [], halted := false }

private def baseCk2 : SpliceFastState :=
  { pcIdx := 112
  , regs := [0x0#64, 0x80000068#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x9B9D1818#64, 0x80003000#64, 0x402#64, 0x40201FF#64, 0x0#64, 0x1#64, 0x1#64, 0x0#64, 0x0#64, 0x0#64, 0x1000#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64]
  , pmpcfg0 := 0x9B9D1818#64, pmpaddr0 := 0x200001FF#64
  , pmpaddr1 := 0x200005FF#64, pmpaddr2 := 0x200009FF#64, pmpaddr3 := 0x20000DFF#64
  , mcycle := 82, uartTx := [], halted := false }

private def baseCk3 : SpliceFastState :=
  { pcIdx := 127
  , regs := [0x0#64, 0x800000A0#64, 0x0#64, 0x0#64, 0x0#64, 0x1#64, 0x0#64, 0x0#64, 0x9B9D1818#64, 0x80003000#64, 0x20000017#64, 0x1#64, 0xFE#64, 0x200#64, 0x1#64, 0x0#64, 0x0#64, 0x0#64, 0x1000#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64]
  , pmpcfg0 := 0x9B9D1818#64, pmpaddr0 := 0x200001FF#64
  , pmpaddr1 := 0x200005FF#64, pmpaddr2 := 0x200009FF#64, pmpaddr3 := 0x20000DFF#64
  , mcycle := 123, uartTx := [], halted := false }

private def baseCk4 : SpliceFastState :=
  { pcIdx := 68
  , regs := [0x0#64, 0x800000B4#64, 0x0#64, 0x0#64, 0x0#64, 0x1#64, 0x0#64, 0x0#64, 0x9B9D1818#64, 0x80003000#64, 0x10000000#64, 0xA#64, 0xFE#64, 0x200#64, 0x1#64, 0x0#64, 0x0#64, 0x0#64, 0x1000#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64]
  , pmpcfg0 := 0x9B9D1818#64, pmpaddr0 := 0x200001FF#64
  , pmpaddr1 := 0x200005FF#64, pmpaddr2 := 0x200009FF#64, pmpaddr3 := 0x20000DFF#64
  , mcycle := 164, uartTx := [0x53#8, 0x50#8, 0x4C#8, 0x49#8, 0x43#8, 0x45#8, 0x5F#8, 0x4F#8, 0x4B#8, 0x0A#8], halted := true }

private def optCk1 : SpliceFastState :=
  { pcIdx := 80
  , regs := [0x0#64, 0x80000058#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x9B9D1818#64, 0x80003000#64, 0x9B9D1818#64, 0x4DCE8C0C#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x1000#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64]
  , pmpcfg0 := 0x0#64, pmpaddr0 := 0x200001FF#64
  , pmpaddr1 := 0x200005FF#64, pmpaddr2 := 0x200009FF#64, pmpaddr3 := 0x20000DFF#64
  , mcycle := 43, uartTx := [], halted := false }

private def optCk2 : SpliceFastState :=
  { pcIdx := 37
  , regs := [0x0#64, 0x80000090#64, 0x0#64, 0x0#64, 0x0#64, 0x1#64, 0x0#64, 0x0#64, 0x9B9D1818#64, 0x80003000#64, 0x0#64, 0x40#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x1000#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64]
  , pmpcfg0 := 0x9B9D1818#64, pmpaddr0 := 0x200001FF#64
  , pmpaddr1 := 0x200005FF#64, pmpaddr2 := 0x200009FF#64, pmpaddr3 := 0x20000DFF#64
  , mcycle := 86, uartTx := [], halted := false }

private def optCk3 : SpliceFastState :=
  { pcIdx := 68
  , regs := [0x0#64, 0x800000B4#64, 0x0#64, 0x0#64, 0x0#64, 0x1#64, 0x0#64, 0x0#64, 0x9B9D1818#64, 0x80003000#64, 0x10000000#64, 0xA#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x1000#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64]
  , pmpcfg0 := 0x9B9D1818#64, pmpaddr0 := 0x200001FF#64
  , pmpaddr1 := 0x200005FF#64, pmpaddr2 := 0x200009FF#64, pmpaddr3 := 0x20000DFF#64
  , mcycle := 129, uartTx := [0x53#8, 0x50#8, 0x4C#8, 0x49#8, 0x43#8, 0x45#8, 0x5F#8, 0x4F#8, 0x4B#8, 0x0A#8], halted := true }

/-- **Headline Theorem 1 (`baseline_spliced_rom_boots_ok`):**
    The live `rustc 1.100.0` spliced Stage-1/2/3 ROM (`138` insns / `552 B`) configures &
    hardware-locks `STAGE1_PMPCFG0` + `STAGE1_PMPADDR0..3`, runs all 5 `rustc` subroutines across
    10 live calls, emits `"SPLICE_OK\n"`, and halts cleanly in **164 cycles** with zero traps. -/
theorem baseline_spliced_rom_boots_ok :
    observeSplice (runStage3 200 (mkStage3State baselineSplicedRom [] [])) = expectedSpliceObs ∧
    (runStage3 200 (mkStage3State baselineSplicedRom [] [])).mcycle = 164 := by
  have h1 : spliceFastRun baselineSplicedRom 41 spliceFastInit = some baseCk1 := by decide
  have h2 : spliceFastRun baselineSplicedRom 41 baseCk1 = some baseCk2 := by decide
  have h3 : spliceFastRun baselineSplicedRom 41 baseCk2 = some baseCk3 := by decide
  have h4 : spliceFastRun baselineSplicedRom 41 baseCk3 = some baseCk4 := by decide
  have h12 := spliceFastRun_add baselineSplicedRom 41 41 spliceFastInit baseCk1 baseCk2 h1 h2
  have h123 := spliceFastRun_add baselineSplicedRom 82 41 spliceFastInit baseCk2 baseCk3 h12 h3
  have h1234 := spliceFastRun_add baselineSplicedRom 123 41 spliceFastInit baseCk3 baseCk4 h123 h4
  have hLen : 4 * baselineSplicedRom.length ≤ 0x1000 := by
    unfold baselineSplicedRom; rw [buildSplicedRom_len]; decide
  exact spliceFastMatchesObs_of_run baselineSplicedRom 164 200 164 baseCk4 hLen (by omega) h1234 (by decide)

/-- **Headline Theorem 2 (`superopt_spliced_rom_boots_ok`):**
    The superoptimized spliced Stage-1/2/3 ROM (`109` insns / `436 B`) configures &
    hardware-locks `STAGE1_PMPCFG0` + `STAGE1_PMPADDR0..3`, runs all 5 branchless CT superopt
    subroutines across 10 live calls under live locked PMP, emits `"SPLICE_OK\n"`, and halts
    cleanly in **129 cycles** with zero traps. -/
theorem superopt_spliced_rom_boots_ok :
    observeSplice (runStage3 200 (mkStage3State superoptSplicedRom [] [])) = expectedSpliceObs ∧
    (runStage3 200 (mkStage3State superoptSplicedRom [] [])).mcycle = 129 := by
  have h1 : spliceFastRun superoptSplicedRom 43 spliceFastInit = some optCk1 := by decide
  have h2 : spliceFastRun superoptSplicedRom 43 optCk1 = some optCk2 := by decide
  have h3 : spliceFastRun superoptSplicedRom 43 optCk2 = some optCk3 := by decide
  have h12 := spliceFastRun_add superoptSplicedRom 43 43 spliceFastInit optCk1 optCk2 h1 h2
  have h123 := spliceFastRun_add superoptSplicedRom 86 43 spliceFastInit optCk2 optCk3 h12 h3
  have hLen : 4 * superoptSplicedRom.length ≤ 0x1000 := by
    unfold superoptSplicedRom; rw [buildSplicedRom_len]; decide
  exact spliceFastMatchesObs_of_run superoptSplicedRom 129 200 129 optCk3 hLen (by omega) h123 (by decide)

/-- **Universal Compositional Transfer Witness (`superopt_spliced_rom_boots_via_universal_transfer`):**
    Explicitly proves `superoptSplicedRom` boot correctness directly via `kernelPackSpec_of_leafEquiv`
    + all 5 universally quantified `LeafFuncSysCtEquiv` certificates + `spliced_rom_boots_spec`! -/
theorem superopt_spliced_rom_boots_via_universal_transfer :
    observeSplice (runStage3 200 (mkStage3State superoptSplicedRom [] [])) = expectedSpliceObs ∧
    (runStage3 200 (mkStage3State superoptSplicedRom [] [])).mcycle = 129 :=
  (spliced_rom_boots_spec superoptKernelPack superoptKernelPackSpec 5 5 5 5 12 7 5 5 6 6
    superoptKernelPack_callCycles).2.2 200 (by omega)

/-- **Headline Theorem 3 (`spliced_rom_equiv_baseline_obs`):**
    End-to-end bit-for-bit observable UART/PMP/privilege/halt equivalence between the
    superoptimized spliced ROM (`109` insns) and the live `rustc 1.100.0` baseline ROM (`138` insns). -/
theorem spliced_rom_equiv_baseline_obs :
    observeSplice (runStage3 200 (mkStage3State superoptSplicedRom [] [])) =
      observeSplice (runStage3 200 (mkStage3State baselineSplicedRom [] [])) :=
  superopt_spliced_rom_boots_ok.1.trans baseline_spliced_rom_boots_ok.1.symm

/-- **Headline Theorem 4 (`spliced_rom_strictly_smaller_and_faster`):**
    The superoptimized spliced ROM is strictly smaller (`109 < 138` insns: `-29` insns / `-116 B`
    whole ROM, `35 < 64` spliced kernel insns = `-45.3%`) AND strictly faster (`129 < 164` cycles
    to `wfi`: `-35` cycles = `-21.3%` fewer cycles). -/
theorem spliced_rom_strictly_smaller_and_faster :
    superoptSplicedRom.length = 109 ∧
    baselineSplicedRom.length = 138 ∧
    superoptSplicedRom.length < baselineSplicedRom.length ∧
    superoptKernelPack.totalInsns = 35 ∧
    rustcKernelPack.totalInsns = 64 ∧
    (runStage3 200 (mkStage3State superoptSplicedRom [] [])).mcycle = 129 ∧
    (runStage3 200 (mkStage3State baselineSplicedRom [] [])).mcycle = 164 ∧
    (runStage3 200 (mkStage3State superoptSplicedRom [] [])).mcycle <
      (runStage3 200 (mkStage3State baselineSplicedRom [] [])).mcycle := by
  have hLenOpt : superoptSplicedRom.length = 109 := by
    unfold superoptSplicedRom; rw [buildSplicedRom_len]; rfl
  have hLenBase : baselineSplicedRom.length = 138 := by
    unfold baselineSplicedRom; rw [buildSplicedRom_len]; rfl
  exact ⟨hLenOpt, hLenBase, by omega, rfl, rfl,
    superopt_spliced_rom_boots_ok.2, baseline_spliced_rom_boots_ok.2,
    by rw [superopt_spliced_rom_boots_ok.2, baseline_spliced_rom_boots_ok.2]; omega⟩

/-- **Headline Bundle (`superopt_rom_splice_headline_bundle`):**
    Browser-Wasm-budgeted (`<= 22 MiB` raw NDJSON) pure-kernel certificate bundling:
    1. End-to-end executable Stage-1/2/3 spliced ROM correctness (`"SPLICE_OK\n"`, hardware-locked
       `STAGE1_PMPCFG0`, `STAGE1_PMPADDR0..3`, zero traps) via `superopt_spliced_rom_boots_ok`
       (the compositional universal-transfer derivation through `spliced_rom_boots_spec`,
       `splice_leaf_call_equiv`, and `superopt_5kernel_sys_ct_suite` is proved identically in the
       CI-axiom-gated sibling theorem `superopt_spliced_rom_boots_via_universal_transfer`),
    2. End-to-end observational equivalence `superoptSplicedRom ≡ baselineSplicedRom`,
    3. Strict instruction & cycle count reduction (`109 < 138` insns, `129 < 164` cycles). -/
theorem superopt_rom_splice_headline_bundle :
    observeSplice (runStage3 200 (mkStage3State superoptSplicedRom [] [])) = expectedSpliceObs ∧
    observeSplice (runStage3 200 (mkStage3State superoptSplicedRom [] [])) =
      observeSplice (runStage3 200 (mkStage3State baselineSplicedRom [] [])) ∧
    superoptSplicedRom.length < baselineSplicedRom.length ∧
    (runStage3 200 (mkStage3State superoptSplicedRom [] [])).mcycle <
      (runStage3 200 (mkStage3State baselineSplicedRom [] [])).mcycle :=
  ⟨superopt_spliced_rom_boots_ok.1,
   spliced_rom_equiv_baseline_obs,
   spliced_rom_strictly_smaller_and_faster.2.2.1,
   spliced_rom_strictly_smaller_and_faster.2.2.2.2.2.2.2⟩

/-! ### Section 7: Stage-3 ROM Splicing of the Shortened `P61` Kernels (`p61_mul` & `wc_mac_block_p61`) -/

private theorem checkBlockCt_append_splice {ws1 ws2 : List (BitVec 32)} {m0 m1 m2 : TaintMask}
    (hAlu : ws1.all isStraightLineCtAlu = true)
    (h1 : checkBlockCt ws1 m0 = some m1) (h2 : checkBlockCt ws2 m1 = some m2) :
    checkBlockCt (ws1 ++ ws2) m0 = some m2 := by
  induction ws1 generalizing m0 with
  | nil => cases h1; exact h2
  | cons w rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hAlu
    have hsw : isStraightLineCtStep w = true := by simp [isStraightLineCtStep, hAlu.1]
    cases rest with
    | nil =>
      cases ws2 with
      | nil => cases h2; exact h1
      | cons w2 ws2' =>
        simp only [List.cons_append, List.nil_append, checkBlockCt, hsw, ↓reduceIte]
        unfold checkBlockCt at h1
        rw [h1]; exact h2
    | cons r1 rs =>
      simp only [List.cons_append, checkBlockCt, hsw, ↓reduceIte] at h1 ⊢
      cases hw : checkInstrCt m0 w with
      | none => simp [hw] at h1
      | some m' =>
        simp only [hw] at h1
        exact ih hAlu.2 h1

private theorem list_all_take_drop_eq {α : Type} (p : α → Bool) (xs : List α) (k : Nat)
    (h1 : (xs.take k).all p = true) (h2 : (xs.drop k).all p = true) :
    xs.all p = true := by
  have hsp : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  rw [hsp, List.all_append, h1, h2]; rfl

theorem ref_p61_mul_body_reloc_free :
    P61Rv64Mac.p61MulRoutine.all isRelocFreeAluInstr = true := by
  apply list_all_take_drop_eq _ _ 8
  · simp only [P61Rv64Mac.p61MulRoutine, List.take]; prove_all_decide
  · simp only [P61Rv64Mac.p61MulRoutine, List.drop]; prove_all_decide

theorem opt_p61_mul_body_reloc_free :
    SuperoptCryptoCerts.opt_p61_mul_body.all isRelocFreeAluInstr = true := by
  simp only [SuperoptCryptoCerts.opt_p61_mul_body]; prove_all_decide

theorem ref_p61_mul_reloc_free :
    checkRelocFreeLeaf SuperoptCryptoCerts.ref_p61_mul_words = true :=
  checkRelocFreeLeaf_of_pure_ret P61Rv64Mac.p61MulRoutine (by decide) ref_p61_mul_body_reloc_free

theorem opt_p61_mul_reloc_free :
    checkRelocFreeLeaf SuperoptCryptoCerts.opt_p61_mul_words = true := by
  have hEq : SuperoptCryptoCerts.opt_p61_mul_words =
      SuperoptCryptoCerts.opt_p61_mul_body ++ [0x00008067#32] := rfl
  rw [hEq]
  exact checkRelocFreeLeaf_of_pure_ret SuperoptCryptoCerts.opt_p61_mul_body (by decide) opt_p61_mul_body_reloc_free

private def rv64_wc_mac_block_body : List (BitVec 32) :=
  RustcCryptoValidation.rv64_wc_mac_block_words.take 47

private theorem rv64_wc_mac_block_words_eq_body :
    RustcCryptoValidation.rv64_wc_mac_block_words = rv64_wc_mac_block_body ++ [0x00008067#32] := rfl

private theorem opt_wc_mac_block_words_eq_body :
    SuperoptCryptoCerts.opt_wc_mac_block_words =
      SuperoptCryptoCerts.opt_wc_mac_block_body ++ [0x00008067#32] := rfl

theorem rv64_wc_mac_block_body_reloc_free :
    rv64_wc_mac_block_body.all isRelocFreeAluInstr = true := by
  apply list_all_take_drop_eq _ _ 24
  · apply list_all_take_drop_eq _ _ 12
    · decide
    · decide
  · apply list_all_take_drop_eq _ _ 12
    · decide
    · decide

theorem opt_wc_mac_block_body_reloc_free :
    SuperoptCryptoCerts.opt_wc_mac_block_body.all isRelocFreeAluInstr = true := by
  apply list_all_take_drop_eq _ _ 7
  · decide
  · decide

theorem rv64_wc_mac_block_reloc_free :
    checkRelocFreeLeaf RustcCryptoValidation.rv64_wc_mac_block_words = true := by
  rw [rv64_wc_mac_block_words_eq_body]
  exact checkRelocFreeLeaf_of_pure_ret rv64_wc_mac_block_body (by decide) rv64_wc_mac_block_body_reloc_free

theorem opt_wc_mac_block_reloc_free :
    checkRelocFreeLeaf SuperoptCryptoCerts.opt_wc_mac_block_words = true := by
  rw [opt_wc_mac_block_words_eq_body]
  exact checkRelocFreeLeaf_of_pure_ret SuperoptCryptoCerts.opt_wc_mac_block_body (by decide) opt_wc_mac_block_body_reloc_free

/-- Upgraded `LeafFuncSysCtEquiv` certificate for `opt_p61_mul_words` (`17 → 9` insns,
    `-47.1%`, `0` branches) including locked-PMP (`CtMModePmpReady`) dynamic CT trace noninterference. -/
theorem opt_p61_mul_sys_ct_equiv :
    LeafFuncSysCtEquiv SuperoptCryptoCerts.ref_p61_mul_words SuperoptCryptoCerts.opt_p61_mul_words
      20 16 10#5 (taintMaskOf [10#5, 11#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧
        (regs 10#5).toNat < PhysProofISA.ItsCrypto.P61 ∧ (regs 11#5).toNat < PhysProofISA.ItsCrypto.P61) := by
  have hFrA : checkLeafAbiFrame SuperoptCryptoCerts.ref_p61_mul_words = true := by
    have h1 : (P61Rv64Mac.p61MulRoutine.take 8).all isPureStraightLineAbiInstr = true := by decide
    have h2 : (P61Rv64Mac.p61MulRoutine.drop 8).all isPureStraightLineAbiInstr = true := by decide
    exact checkLeafAbiFrame_of_pure_ret P61Rv64Mac.p61MulRoutine (by decide)
      (list_all_take_drop_eq _ _ 8 h1 h2)
  have hFrB : checkLeafAbiFrame SuperoptCryptoCerts.opt_p61_mul_words = true := by
    have hEq : SuperoptCryptoCerts.opt_p61_mul_words =
        SuperoptCryptoCerts.opt_p61_mul_body ++ [0x00008067#32] := rfl
    rw [hEq]
    exact checkLeafAbiFrame_of_pure_ret SuperoptCryptoCerts.opt_p61_mul_body (by decide) (by decide)
  have hAbi := leafFuncAbiEquiv_of_checkLeafAbiFrame SuperoptCryptoCerts.opt_p61_mul_abi_equiv
    hFrA hFrB (fun _ h => h.1)
  have hEq : SuperoptCryptoCerts.opt_p61_mul_words =
      SuperoptCryptoCerts.opt_p61_mul_body ++ [0x00008067#32] := rfl
  rw [hEq] at hAbi ⊢
  exact leafFuncSysCtEquiv_of_retLeaf hAbi (by decide)
    (mOut := taintMaskOf [10#5, 11#5, 12#5]) (by decide)

/-- Upgraded `LeafFuncSysCtEquiv` certificate for `opt_wc_mac_block_words`
    (`48 → 14` insns vs live `rustc 1.100.0`, `-70.8%`, `0` branches) including locked-PMP
    (`CtMModePmpReady`) dynamic CT trace noninterference. -/
theorem opt_wc_mac_block_p61_sys_ct_equiv :
    LeafFuncSysCtEquiv RustcCryptoValidation.rv64_wc_mac_block_words SuperoptCryptoCerts.opt_wc_mac_block_words
      48 18 10#5 (taintMaskOf [10#5, 11#5, 12#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧
        (regs 10#5).toNat < PhysProofISA.ItsCrypto.P61 ∧ (regs 11#5).toNat < PhysProofISA.ItsCrypto.P61 ∧
        (regs 12#5).toNat < PhysProofISA.ItsCrypto.P61) := by
  have hFrA : checkLeafAbiFrame RustcCryptoValidation.rv64_wc_mac_block_words = true := by
    rw [rv64_wc_mac_block_words_eq_body]
    have hPre : rv64_wc_mac_block_body.all isPureStraightLineAbiInstr = true := by
      apply list_all_take_drop_eq _ _ 24
      · apply list_all_take_drop_eq _ _ 12 <;> decide
      · apply list_all_take_drop_eq _ _ 12 <;> decide
    exact checkLeafAbiFrame_of_pure_ret rv64_wc_mac_block_body (by decide) hPre
  have hFrB : checkLeafAbiFrame SuperoptCryptoCerts.opt_wc_mac_block_words = true := by
    rw [opt_wc_mac_block_words_eq_body]
    have hPre : SuperoptCryptoCerts.opt_wc_mac_block_body.all isPureStraightLineAbiInstr = true := by
      apply list_all_take_drop_eq _ _ 7 <;> decide
    exact checkLeafAbiFrame_of_pure_ret SuperoptCryptoCerts.opt_wc_mac_block_body (by decide) hPre
  have hAbi := leafFuncAbiEquiv_of_checkLeafAbiFrame SuperoptCryptoCerts.opt_wc_mac_block_abi_equiv
    hFrA hFrB (fun _ h => h.1)
  have hAluB : SuperoptCryptoCerts.opt_wc_mac_block_body.all isStraightLineCtAlu = true := by
    apply list_all_take_drop_eq _ _ 7 <;> decide
  have hCtB : checkBlockCt (SuperoptCryptoCerts.opt_wc_mac_block_body ++ [0x00008067#32])
      (taintMaskOf [10#5, 11#5, 12#5]) = some (taintMaskOf [10#5, 11#5, 12#5, 13#5]) := by
    have hAlu1 : (SuperoptCryptoCerts.opt_wc_mac_block_body.take 7).all isStraightLineCtAlu = true := by decide
    have h1 : checkBlockCt (SuperoptCryptoCerts.opt_wc_mac_block_body.take 7)
        (taintMaskOf [10#5, 11#5, 12#5]) = some (taintMaskOf [10#5, 11#5, 12#5, 13#5]) := by decide
    have h2 : checkBlockCt (SuperoptCryptoCerts.opt_wc_mac_block_body.drop 7 ++ [0x00008067#32])
        (taintMaskOf [10#5, 11#5, 12#5, 13#5]) = some (taintMaskOf [10#5, 11#5, 12#5, 13#5]) := by decide
    have hsp : SuperoptCryptoCerts.opt_wc_mac_block_body ++ [0x00008067#32] =
        SuperoptCryptoCerts.opt_wc_mac_block_body.take 7 ++
          (SuperoptCryptoCerts.opt_wc_mac_block_body.drop 7 ++ [0x00008067#32]) := rfl
    rw [hsp]
    exact checkBlockCt_append_splice hAlu1 h1 h2
  rw [opt_wc_mac_block_words_eq_body] at hAbi ⊢
  exact leafFuncSysCtEquiv_of_retLeaf hAbi hAluB hCtB

/-- **Stage-3 ROM Splice Functional & Locked-PMP Constant-Time Equivalence for `p61_mul`
    (`opt_p61_mul_rom_splice_ct_equiv`):**
    Splicing `opt_p61_mul_words` (`9` insns) in place of `ref_p61_mul_words`
    (`17` insns, `-47.1%`) at ANY 4-byte-aligned M-mode Stage-3 ROM offset under ANY
    `CtMModePmpReady` configuration (including hardware-locked `STAGE3_PMPCFG0` + live Sv39 `satp`):
    1. Preserves bit-identical `a0` return value `(a * b) mod (2^61 - 1)` for ALL `a, b < P61`,
       clean return to `retAddr` (a multiple of 4), callee-saved regs, memory, `SysFramePreserved`, and `PmpRegsEq`,
    2. Strictly reduces call latency from `17` cycles down to `9` cycles (`-8` cycles),
    3. Satisfies static `ConstTime.checkBlockCtOk` AND locked-PMP dynamic `collectCtTrace`
       constant-time noninterference across secret `(a0, a1)` operands! -/
theorem opt_p61_mul_rom_splice_ct_equiv :
    (∀ (subBaseA subBaseB retAddrA retAddrB : BitVec 64) (stA stB : Stage3State),
      stA.privMode = PRIV_M → stA.halted = false → stA.trapped = false →
      stB.privMode = PRIV_M → stB.halted = false → stB.trapped = false →
      stA.pc = subBaseA → stB.pc = subBaseB →
      0x80000000 ≤ subBaseA.toNat → subBaseA.toNat + 4 * SuperoptCryptoCerts.ref_p61_mul_words.length ≤ 0x80001000 →
      0x80000000 ≤ subBaseB.toNat → subBaseB.toNat + 4 * SuperoptCryptoCerts.opt_p61_mul_words.length ≤ 0x80001000 →
      jumpMisaligned retAddrA = false → jumpMisaligned retAddrB = false →
      (retAddrA.toNat < subBaseA.toNat ∨ subBaseA.toNat + 4 * SuperoptCryptoCerts.ref_p61_mul_words.length ≤ retAddrA.toNat) →
      (retAddrB.toNat < subBaseB.toNat ∨ subBaseB.toNat + 4 * SuperoptCryptoCerts.opt_p61_mul_words.length ≤ retAddrB.toNat) →
      readReg3 stA 1#5 = retAddrA → readReg3 stB 1#5 = retAddrB →
      CtMModePmpReady stA → CtMModePmpReady stB →
      ctCodeAt stA.mem subBaseA SuperoptCryptoCerts.ref_p61_mul_words →
      ctCodeAt stB.mem subBaseB SuperoptCryptoCerts.opt_p61_mul_words →
      (∀ r : BitVec 5, r ≠ 1#5 → readReg3 stA r = readReg3 stB r) →
      (readReg3 stA 10#5).toNat < PhysProofISA.ItsCrypto.P61 →
      (readReg3 stA 11#5).toNat < PhysProofISA.ItsCrypto.P61 →
      let endA := execUntilRet retAddrA 20 stA
      let endB := execUntilRet retAddrB 16 stB
      endA.pc = retAddrA ∧ endB.pc = retAddrB ∧
      endA.trapped = false ∧ endB.trapped = false ∧
      endA.halted = false ∧ endB.halted = false ∧
      readReg3 endA 10#5 = readReg3 endB 10#5 ∧
      (∀ r : BitVec 5, isCalleeSavedReg r = true → r ≠ 1#5 →
        readReg3 endA r = readReg3 stA r ∧ readReg3 endB r = readReg3 stB r) ∧
      endA.mem = stA.mem ∧ endB.mem = stB.mem ∧
      SysFramePreserved stA endA ∧ SysFramePreserved stB endB ∧
      PmpRegsEq endA stA ∧ PmpRegsEq endB stB ∧
      stepsToRet retAddrA 20 stA = 17 ∧
      stepsToRet retAddrB 16 stB = 9) ∧
    checkBlockCtOk SuperoptCryptoCerts.opt_p61_mul_words (taintMaskOf [10#5, 11#5]) = true ∧
    (∀ st1 st2 : Stage3State,
      RegLowEquiv (taintMaskOf [10#5, 11#5]) st1 st2 →
      st1.privMode = PRIV_M → st1.halted = false → st1.trapped = false →
      0x80000000 ≤ st1.pc.toNat → st1.pc.toNat + 4 * SuperoptCryptoCerts.opt_p61_mul_words.length ≤ 0x80001000 →
      CtMModePmpReady st1 → CtMModePmpReady st2 →
      ctCodeAt st1.mem st1.pc SuperoptCryptoCerts.opt_p61_mul_words →
      ctCodeAt st2.mem st2.pc SuperoptCryptoCerts.opt_p61_mul_words →
      collectCtTrace SuperoptCryptoCerts.opt_p61_mul_words.length st1 =
        collectCtTrace SuperoptCryptoCerts.opt_p61_mul_words.length st2) := by
  refine ⟨?_, opt_p61_mul_sys_ct_equiv.2.1, opt_p61_mul_sys_ct_equiv.2.2⟩
  intro subBaseA subBaseB retAddrA retAddrB stA stB
    hPrivA hHA hTA hPrivB hHB hTB hPcA hPcB hLoA hHiA hLoB hHiB
    hAlA hAlB hDisjA hDisjB hRaA hRaB hPmpA hPmpB hCodeA hCodeB hRegsEq hA10 hA11
  have hPre : (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 stA r) 1#5 = RustcValidation.RET_ADDR ∧
      ((fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 stA r) 10#5).toNat < PhysProofISA.ItsCrypto.P61 ∧
      ((fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 stA r) 11#5).toNat < PhysProofISA.ItsCrypto.P61 :=
    ⟨rfl, hA10, hA11⟩
  have hSubAlA : jumpMisaligned subBaseA = false ∨
      isBranchFreeLeaf SuperoptCryptoCerts.ref_p61_mul_words = true :=
    .inr (isBranchFreeLeaf_of_pure_ret _ ref_p61_mul_body_reloc_free)
  have hSubAlB : jumpMisaligned subBaseB = false ∨
      isBranchFreeLeaf SuperoptCryptoCerts.opt_p61_mul_words = true :=
    .inr (isBranchFreeLeaf_of_pure_ret _ opt_p61_mul_body_reloc_free)
  have hSpl := splice_leaf_call_equiv opt_p61_mul_sys_ct_equiv.1 ref_p61_mul_reloc_free opt_p61_mul_reloc_free
    (by decide) subBaseA subBaseB retAddrA retAddrB stA stB
    hPrivA hHA hTA hPrivB hHB hTB hPcA hPcB hLoA hHiA hLoB hHiB
    hAlA hAlB hSubAlA hSubAlB hDisjA hDisjB hRaA hRaB hPmpA hPmpB hCodeA hCodeB hRegsEq hPre
  have hSimA := exec_spliced_subroutine_refines_execRv64Func SuperoptCryptoCerts.ref_p61_mul_words 20
    subBaseA retAddrA stA ref_p61_mul_reloc_free hPrivA hHA hTA hPcA hLoA hHiA hAlA hSubAlA hDisjA hRaA hPmpA hCodeA
  have hSimB := exec_spliced_subroutine_refines_execRv64Func SuperoptCryptoCerts.opt_p61_mul_words 16
    subBaseB retAddrB stB opt_p61_mul_reloc_free hPrivB hHB hTB hPcB hLoB hHiB hAlB hSubAlB hDisjB hRaB hPmpB hCodeB
  have hCycA : stepsToRet retAddrA 20 stA = 17 := by
    rw [hSimA.2.1]
    exact execRv64Func_straightLine_mcycle P61Rv64Mac.p61MulRoutine 20 _ (by decide) (by decide)
      ref_p61_mul_body_reloc_free rfl
  have hCycB : stepsToRet retAddrB 16 stB = 9 := by
    rw [hSimB.2.1]
    exact execRv64Func_straightLine_mcycle SuperoptCryptoCerts.opt_p61_mul_body 16 _ (by decide) (by decide)
      opt_p61_mul_body_reloc_free rfl
  exact ⟨hSpl.1, hSpl.2.1, hSpl.2.2.1, hSpl.2.2.2.1, hSpl.2.2.2.2.1, hSpl.2.2.2.2.2.1,
         hSpl.2.2.2.2.2.2.1, hSpl.2.2.2.2.2.2.2.1,
         hSpl.2.2.2.2.2.2.2.2.2.2.1, hSpl.2.2.2.2.2.2.2.2.2.2.2.1,
         hSpl.2.2.2.2.2.2.2.2.2.2.2.2.1, hSpl.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hSpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
         hCycA, hCycB⟩

/-- **Stage-3 ROM Splice Functional & Locked-PMP Constant-Time Equivalence for `wc_mac_block_p61`
    (`opt_wc_mac_block_p61_rom_splice_ct_equiv`):**
    Splicing `opt_wc_mac_block_words` (`14` insns) in place of live
    `rustc 1.100.0` `rv64_wc_mac_block_words` (`48` insns, `-70.8%` / `-136 B`) at ANY
    4-byte-aligned M-mode Stage-3 ROM offset under ANY `CtMModePmpReady` configuration
    (including hardware-locked `STAGE3_PMPCFG0` + live Sv39 `satp`):
    1. Preserves bit-identical `a0` MAC tag `(k1 * msg + k2) mod (2^61 - 1)` for ALL `k1, k2, msg < P61`,
       clean return to `retAddr` (a multiple of 4), callee-saved regs, memory, `SysFramePreserved`, and `PmpRegsEq`,
    2. Strictly reduces call latency from `48` cycles down to `14` cycles (`-34` cycles),
    3. Satisfies static `ConstTime.checkBlockCtOk` AND locked-PMP dynamic `collectCtTrace`
       constant-time noninterference across secret `(a0=k1, a1=k2, a2=msg)` operands! -/
theorem opt_wc_mac_block_p61_rom_splice_ct_equiv :
    (∀ (subBaseA subBaseB retAddrA retAddrB : BitVec 64) (stA stB : Stage3State),
      stA.privMode = PRIV_M → stA.halted = false → stA.trapped = false →
      stB.privMode = PRIV_M → stB.halted = false → stB.trapped = false →
      stA.pc = subBaseA → stB.pc = subBaseB →
      0x80000000 ≤ subBaseA.toNat → subBaseA.toNat + 4 * RustcCryptoValidation.rv64_wc_mac_block_words.length ≤ 0x80001000 →
      0x80000000 ≤ subBaseB.toNat → subBaseB.toNat + 4 * SuperoptCryptoCerts.opt_wc_mac_block_words.length ≤ 0x80001000 →
      jumpMisaligned retAddrA = false → jumpMisaligned retAddrB = false →
      (retAddrA.toNat < subBaseA.toNat ∨ subBaseA.toNat + 4 * RustcCryptoValidation.rv64_wc_mac_block_words.length ≤ retAddrA.toNat) →
      (retAddrB.toNat < subBaseB.toNat ∨ subBaseB.toNat + 4 * SuperoptCryptoCerts.opt_wc_mac_block_words.length ≤ retAddrB.toNat) →
      readReg3 stA 1#5 = retAddrA → readReg3 stB 1#5 = retAddrB →
      CtMModePmpReady stA → CtMModePmpReady stB →
      ctCodeAt stA.mem subBaseA RustcCryptoValidation.rv64_wc_mac_block_words →
      ctCodeAt stB.mem subBaseB SuperoptCryptoCerts.opt_wc_mac_block_words →
      (∀ r : BitVec 5, r ≠ 1#5 → readReg3 stA r = readReg3 stB r) →
      (readReg3 stA 10#5).toNat < PhysProofISA.ItsCrypto.P61 →
      (readReg3 stA 11#5).toNat < PhysProofISA.ItsCrypto.P61 →
      (readReg3 stA 12#5).toNat < PhysProofISA.ItsCrypto.P61 →
      let endA := execUntilRet retAddrA 48 stA
      let endB := execUntilRet retAddrB 18 stB
      endA.pc = retAddrA ∧ endB.pc = retAddrB ∧
      endA.trapped = false ∧ endB.trapped = false ∧
      endA.halted = false ∧ endB.halted = false ∧
      readReg3 endA 10#5 = readReg3 endB 10#5 ∧
      (∀ r : BitVec 5, isCalleeSavedReg r = true → r ≠ 1#5 →
        readReg3 endA r = readReg3 stA r ∧ readReg3 endB r = readReg3 stB r) ∧
      endA.mem = stA.mem ∧ endB.mem = stB.mem ∧
      SysFramePreserved stA endA ∧ SysFramePreserved stB endB ∧
      PmpRegsEq endA stA ∧ PmpRegsEq endB stB ∧
      stepsToRet retAddrA 48 stA = 48 ∧
      stepsToRet retAddrB 18 stB = 14) ∧
    checkBlockCtOk SuperoptCryptoCerts.opt_wc_mac_block_words (taintMaskOf [10#5, 11#5, 12#5]) = true ∧
    (∀ st1 st2 : Stage3State,
      RegLowEquiv (taintMaskOf [10#5, 11#5, 12#5]) st1 st2 →
      st1.privMode = PRIV_M → st1.halted = false → st1.trapped = false →
      0x80000000 ≤ st1.pc.toNat → st1.pc.toNat + 4 * SuperoptCryptoCerts.opt_wc_mac_block_words.length ≤ 0x80001000 →
      CtMModePmpReady st1 → CtMModePmpReady st2 →
      ctCodeAt st1.mem st1.pc SuperoptCryptoCerts.opt_wc_mac_block_words →
      ctCodeAt st2.mem st2.pc SuperoptCryptoCerts.opt_wc_mac_block_words →
      collectCtTrace SuperoptCryptoCerts.opt_wc_mac_block_words.length st1 =
        collectCtTrace SuperoptCryptoCerts.opt_wc_mac_block_words.length st2) := by
  refine ⟨?_, opt_wc_mac_block_p61_sys_ct_equiv.2.1, opt_wc_mac_block_p61_sys_ct_equiv.2.2⟩
  intro subBaseA subBaseB retAddrA retAddrB stA stB
    hPrivA hHA hTA hPrivB hHB hTB hPcA hPcB hLoA hHiA hLoB hHiB
    hAlA hAlB hDisjA hDisjB hRaA hRaB hPmpA hPmpB hCodeA hCodeB hRegsEq hA10 hA11 hA12
  have hPre : (fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 stA r) 1#5 = RustcValidation.RET_ADDR ∧
      ((fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 stA r) 10#5).toNat < PhysProofISA.ItsCrypto.P61 ∧
      ((fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 stA r) 11#5).toNat < PhysProofISA.ItsCrypto.P61 ∧
      ((fun r => if r == 1#5 then RustcValidation.RET_ADDR else readReg3 stA r) 12#5).toNat < PhysProofISA.ItsCrypto.P61 :=
    ⟨rfl, hA10, hA11, hA12⟩
  have hSubAlA : jumpMisaligned subBaseA = false ∨
      isBranchFreeLeaf RustcCryptoValidation.rv64_wc_mac_block_words = true :=
    .inr (isBranchFreeLeaf_of_pure_ret _ rv64_wc_mac_block_body_reloc_free)
  have hSubAlB : jumpMisaligned subBaseB = false ∨
      isBranchFreeLeaf SuperoptCryptoCerts.opt_wc_mac_block_words = true :=
    .inr (isBranchFreeLeaf_of_pure_ret _ opt_wc_mac_block_body_reloc_free)
  have hSpl := splice_leaf_call_equiv opt_wc_mac_block_p61_sys_ct_equiv.1
    rv64_wc_mac_block_reloc_free opt_wc_mac_block_reloc_free
    (by decide) subBaseA subBaseB retAddrA retAddrB stA stB
    hPrivA hHA hTA hPrivB hHB hTB hPcA hPcB hLoA hHiA hLoB hHiB
    hAlA hAlB hSubAlA hSubAlB hDisjA hDisjB hRaA hRaB hPmpA hPmpB hCodeA hCodeB hRegsEq hPre
  have hSimA := exec_spliced_subroutine_refines_execRv64Func RustcCryptoValidation.rv64_wc_mac_block_words 48
    subBaseA retAddrA stA rv64_wc_mac_block_reloc_free hPrivA hHA hTA hPcA hLoA hHiA hAlA hSubAlA hDisjA hRaA hPmpA hCodeA
  have hSimB := exec_spliced_subroutine_refines_execRv64Func SuperoptCryptoCerts.opt_wc_mac_block_words 18
    subBaseB retAddrB stB opt_wc_mac_block_reloc_free hPrivB hHB hTB hPcB hLoB hHiB hAlB hSubAlB hDisjB hRaB hPmpB hCodeB
  have hCycA : stepsToRet retAddrA 48 stA = 48 := by
    rw [hSimA.2.1, rv64_wc_mac_block_words_eq_body]
    exact execRv64Func_straightLine_mcycle rv64_wc_mac_block_body 48 _ (by decide) (by decide)
      rv64_wc_mac_block_body_reloc_free rfl
  have hCycB : stepsToRet retAddrB 18 stB = 14 := by
    rw [hSimB.2.1, opt_wc_mac_block_words_eq_body]
    exact execRv64Func_straightLine_mcycle SuperoptCryptoCerts.opt_wc_mac_block_body 18 _ (by decide) (by decide)
      opt_wc_mac_block_body_reloc_free rfl
  exact ⟨hSpl.1, hSpl.2.1, hSpl.2.2.1, hSpl.2.2.2.1, hSpl.2.2.2.2.1, hSpl.2.2.2.2.2.1,
         hSpl.2.2.2.2.2.2.1, hSpl.2.2.2.2.2.2.2.1,
         hSpl.2.2.2.2.2.2.2.2.2.2.1, hSpl.2.2.2.2.2.2.2.2.2.2.2.1,
         hSpl.2.2.2.2.2.2.2.2.2.2.2.2.1, hSpl.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hSpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hSpl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
         hCycA, hCycB⟩

/-- Concrete Stage-3 M-mode ROM with `opt_p61_mul_words` (`+0x1B4`, 9 insns) and
    `opt_wc_mac_block_words` (`+0x1D8`, 14 insns) placed directly after `superoptSplicedRom` (`109` insns),
    `132` insns in total (`528 B <= 4096 B` M-mode ROM). -/
def stage3P61SpliceRom : List (BitVec 32) :=
  superoptSplicedRom ++ SuperoptCryptoCerts.opt_p61_mul_words ++ SuperoptCryptoCerts.opt_wc_mac_block_words

/-- Concrete Stage-3 baseline M-mode ROM carrying `ref_p61_mul_words` (`17` insns) and live
    `rustc 1.100.0` `rv64_wc_mac_block_words` (`48` insns) after `baselineSplicedRom` (`138` insns). -/
def stage3P61BaselineRom : List (BitVec 32) :=
  baselineSplicedRom ++ SuperoptCryptoCerts.ref_p61_mul_words ++ RustcCryptoValidation.rv64_wc_mac_block_words

def STAGE3_P61_MUL_BASE : BitVec 64 := MROM_BASE + BitVec.ofNat 64 (4 * 109)
def STAGE3_WC_MAC_P61_BASE : BitVec 64 := MROM_BASE + BitVec.ofNat 64 (4 * 118)

/-- Concrete Stage-3 ROM layout & size-compression certificate for `stage3P61SpliceRom`
    (`132 < 203` insns, `-71` insns / `-284 B` = `-35.0%` whole ROM; `23 < 65` P61 crypto insns = `-64.6%`). -/
theorem stage3_p61_splice_rom_layout_ok :
    stage3P61SpliceRom.length = 132 ∧
    stage3P61BaselineRom.length = 203 ∧
    stage3P61SpliceRom.length < stage3P61BaselineRom.length ∧
    4 * stage3P61SpliceRom.length ≤ 0x1000 ∧
    ctCodeAt (initStage3Mem stage3P61SpliceRom [] []) STAGE3_P61_MUL_BASE SuperoptCryptoCerts.opt_p61_mul_words ∧
    ctCodeAt (initStage3Mem stage3P61SpliceRom [] []) STAGE3_WC_MAC_P61_BASE SuperoptCryptoCerts.opt_wc_mac_block_words := by
  have hLenOpt : superoptSplicedRom.length = 109 := by
    unfold superoptSplicedRom; rw [buildSplicedRom_len]; rfl
  have hLenBase : baselineSplicedRom.length = 138 := by
    unfold baselineSplicedRom; rw [buildSplicedRom_len]; rfl
  have hLenS : stage3P61SpliceRom.length = 132 := by
    simp [stage3P61SpliceRom, hLenOpt, SuperoptCryptoCerts.opt_p61_mul_words, SuperoptCryptoCerts.opt_wc_mac_block_words]
  have hLenB : stage3P61BaselineRom.length = 203 := by
    simp [stage3P61BaselineRom, hLenBase, SuperoptCryptoCerts.ref_p61_mul_words,
          P61Rv64Mac.p61MulRoutine, RustcCryptoValidation.rv64_wc_mac_block_words]
  refine ⟨hLenS, hLenB, by omega, by omega, ?_, ?_⟩
  · intro i w hi
    have hiLt : i < SuperoptCryptoCerts.opt_p61_mul_words.length :=
      Nat.lt_of_not_ge fun hGe => by rw [List.getElem?_eq_none hGe] at hi; cases hi
    have hAt : stage3P61SpliceRom[109 + i]? = some w := by
      unfold stage3P61SpliceRom
      rw [List.append_assoc, List.getElem?_append_right (by rw [hLenOpt]; omega)]
      have hSub : 109 + i - superoptSplicedRom.length = i := by rw [hLenOpt]; omega
      rw [hSub, List.getElem?_append_left hiLt]; exact hi
    have hAddr : STAGE3_P61_MUL_BASE + BitVec.ofNat 64 (4 * i) = MROM_BASE + BitVec.ofNat 64 (4 * (109 + i)) := by
      unfold STAGE3_P61_MUL_BASE MROM_BASE
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hLen9 : SuperoptCryptoCerts.opt_p61_mul_words.length = 9 := rfl
      omega
    rw [hAddr]
    exact readU32_initStage3Mem_at stage3P61SpliceRom (109 + i) w (by omega) hAt
  · intro i w hi
    have hAt : stage3P61SpliceRom[118 + i]? = some w := by
      unfold stage3P61SpliceRom
      have hPreLen : (superoptSplicedRom ++ SuperoptCryptoCerts.opt_p61_mul_words).length = 118 := by
        simp [hLenOpt, SuperoptCryptoCerts.opt_p61_mul_words]
      rw [List.getElem?_append_right (by omega)]
      have hSub : 118 + i - (superoptSplicedRom ++ SuperoptCryptoCerts.opt_p61_mul_words).length = i := by omega
      rw [hSub]; exact hi
    have hiLt : i < SuperoptCryptoCerts.opt_wc_mac_block_words.length :=
      Nat.lt_of_not_ge fun hGe => by rw [List.getElem?_eq_none hGe] at hi; cases hi
    have hAddr : STAGE3_WC_MAC_P61_BASE + BitVec.ofNat 64 (4 * i) = MROM_BASE + BitVec.ofNat 64 (4 * (118 + i)) := by
      unfold STAGE3_WC_MAC_P61_BASE MROM_BASE
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hLen14 : SuperoptCryptoCerts.opt_wc_mac_block_words.length = 14 := rfl
      omega
    rw [hAddr]
    exact readU32_initStage3Mem_at stage3P61SpliceRom (118 + i) w (by omega) hAt

end PhysProofOS.SuperoptRomSplice
