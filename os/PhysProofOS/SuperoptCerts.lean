import PhysProofISA.Rv64Isa
import PhysProofISA.Sv39Mmu
import PhysProofISA.Stage3Isa
import PhysProofISA.ConstTime
import PhysProofOS.Microkernel
import PhysProofOS.RustcValidation
import PhysProofOS.SuperoptEquiv

/-!
# PhysProofOS.SuperoptCerts — Auto-Generated Pure-Lean 4 Superoptimization Certificates

Generated deterministically by `os/scripts/rv64_superopt_search.py` (zero LLM, zero external
SMT solver in the Lean kernel). Every synthesized RV64I kernel is proved against the live
`rustc 1.100.0` machine-word definitions in `PhysProofOS.RustcValidation` under the C-ABI
frame-preserving & constant-time template `PhysProofOS.SuperoptEquiv.LeafFuncAbiCtEquiv`. The trace
part of this older template assumes `pmpcfg0 = 0`, so for the four kernels of this file nothing is stated
about traces once the PMP is locked (`LeafFuncSysCtEquiv` covers that for other kernels):

| Target Routine | `rustc 1.100.0` | Synthesized | Compression | Branches | CT & C-ABI Frame |
| :--- | ---: | ---: | ---: | ---: | :---: |
| `encode_pmp_napot_4k` | 6 insns (24 B) | 5 insns (20 B) | -16.7% | 0 | Verified |
| `syscall_authorized` | 12 insns (48 B) | 5 insns (20 B) | -58.3% | 0 | Verified |
| `syscall_required_cap` | 9 insns (36 B) | 7 insns (28 B) | -22.2% | 0 | Verified |
| `stage1_pmpcfg0_is_wx_locked` | 25 insns (100 B) | 12 insns (48 B) | -52.0% | 0 | Verified |
| `sv39_pte_is_valid_leaf` (in `SuperoptEquiv`) | 12 insns (48 B) | 6 insns (24 B) | -50.0% | 2 -> 0 | Verified |
| **Combined 5-Kernel Suite** | **64 insns (256 B)** | **35 insns (140 B)** | **-45.3%** | **0** | **100% Kernel-Checked** |

Strictly pure Lean 4 kernel: **0 `sorryAx`**, **0 `Lean.ofReduceBool` / `bv_decide` / `native_decide`**,
axioms `⊆ {propext, Classical.choice, Quot.sound}`.
-/

namespace PhysProofOS.SuperoptCerts

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.ConstTime
open PhysProofOS.Microkernel
open PhysProofOS.RustcValidation
open PhysProofOS.SuperoptEquiv

local macro "opt_step" t:term : tactic => `(tactic| (
  rw [execRv64Func_bare_step]
  all_goals first | ((with_reducible refine (?_ : decodeStage3 _ = _)); exact rfl) | decide | skip
  rw [$t:term]
  all_goals first | ((with_reducible refine (?_ : decodeStage3 _ = _)); exact rfl) | decide | skip
  simp only [readReg3_0_bare, readReg3_1_bare, readReg3_10_bare, readReg3_11_bare,
             readReg3_12_bare, readReg3_13_bare, readReg3_14_bare,
             writeReg3_10_bare, writeReg3_11_bare, writeReg3_12_bare,
             writeReg3_13_bare, writeReg3_14_bare]
))

local macro "opt_ret" : tactic => `(tactic| (
  rw [execRv64Func_bare_step]
  all_goals first | ((with_reducible refine (?_ : decodeStage3 _ = _)); exact rfl) | decide | skip
  rw [stepStage3_bare_ret]
  all_goals first | ((with_reducible refine (?_ : decodeStage3 _ = _)); exact rfl) | decide | (rw [readReg3_1_bare]; decide) | skip
  rw [readReg3_1_bare]
  have hpc_ret : (RustcValidation.RET_ADDR + 0#64) &&& ~~~1#64 = RustcValidation.RET_ADDR := by decide
  rw [hpc_ret, execRv64Func_at_ret _ _ rfl]
))

private theorem calleeSaved_not_a0_a4 (r : BitVec 5) (hr : isCalleeSavedReg r = true) :
    r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5 ∧ r ≠ 13#5 ∧ r ≠ 14#5 := by
  revert r hr; decide

private theorem bit64_testBit_ofNat_lt (n k : Nat) (h : n < 2 ^ k) (i : Nat) (hi : k ≤ i) :
    (BitVec.ofNat 64 n).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hdiv : n / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
  simp [hdiv]

/-! ### Synthesized Winner 1: `opt_encode_pmp_napot_4k_words` (`6 → 5` insns, `-16.7%`, clobbers only `a0`) -/

def opt_encode_pmp_napot_4k_words : List (BitVec 32) := [
  0x00851513#32,  -- +00: slli a0, a0, 8
  0x01455513#32,  -- +04: srli a0, a0, 20
  0x00A51513#32,  -- +08: slli a0, a0, 10
  0x1FF56513#32,  -- +0c: ori a0, a0, 511
  0x00008067#32  -- +10: ret
]

private theorem bv64_opt_napot_4k_exact (base : BitVec 64) :
    ((((base <<< 8) >>> 20) <<< 10) ||| 0x01FF#64) =
      (((base &&& ~~~0x0FFF#64) >>> 2) ||| 0x01FF#64) &&& 0x003FFFFFFFFFFFFF#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not]
  by_cases h10 : i < 10
  · have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · by_cases h54 : i < 54
    · have h01ff : (0x01FF#64).getLsbD i = false := bit64_testBit_ofNat_lt 0x01FF 9 (by decide) i (by omega)
      have hmask : (0x003FFFFFFFFFFFFF#64).getLsbD i = true := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
        have hv : (0x003FFFFFFFFFFFFF#64).toNat = 2 ^ 54 - 1 := by decide
        rw [hv, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h54
      have h0fff : (0x0FFF#64).getLsbD (2 + i) = false :=
        bit64_testBit_ofNat_lt 0x0FFF 12 (by decide) (2 + i) (by omega)
      have hi1 : ¬(i < 10) := h10
      have hi2 : 20 + (i - 10) < 64 := by omega
      have hi3 : ¬(20 + (i - 10) < 8) := by omega
      have hi4 : 2 + i < 64 := by omega
      have hidx : 20 + (i - 10) - 8 = 2 + i := by omega
      rw [h01ff, hmask, h0fff]
      simp [hi1, hi2, hi3, hi4, hidx, hi]
    · have h01ff : (0x01FF#64).getLsbD i = false := bit64_testBit_ofNat_lt 0x01FF 9 (by decide) i (by omega)
      have hmask : (0x003FFFFFFFFFFFFF#64).getLsbD i = false :=
        bit64_testBit_ofNat_lt 0x003FFFFFFFFFFFFF 54 (by decide) i (by omega)
      have hge64 : ¬(20 + (i - 10) < 64) := by omega
      simp [h01ff, hmask, hge64]

theorem opt_encode_pmp_napot_4k_valid_frame (regs : BitVec 5 → BitVec 64) (base : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) (hA0 : regs 10#5 = base) :
    let init := mkRv64CallState opt_encode_pmp_napot_4k_words regs
    let st' := execRv64Func 8 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = (((base &&& ~~~0x0FFF#64) >>> 2) ||| 0x01FF#64) &&& 0x003FFFFFFFFFFFFF#64 ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      readReg3 st' r = readReg3 init r) := by
  dsimp only [mkRv64CallState]
  have hFr : ∀ a0 a1 a2 a3 a4 (r : BitVec 5),
      r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      (if r == 0#5 then 0#64 else withAbiRegs regs RustcValidation.RET_ADDR a0 a1 a2 a3 a4 r) =
      (if r == 0#5 then 0#64 else regs r) :=
    fun a0 a1 a2 a3 a4 r h10 h11 h12 h13 h14 =>
      readReg3_withAbiRegs_preserved regs a0 a1 a2 a3 a4 hRa r ⟨h10, h11, h12, h13, h14⟩
  suffices hExec :
      let initW : Stage3State :=
        { pc := MROM_BASE,
          regs := withAbiRegs regs RustcValidation.RET_ADDR base (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5),
          mem := initStage3Mem opt_encode_pmp_napot_4k_words [] [] }
      let st' := execRv64Func 8 initW
      st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = (((base &&& ~~~0x0FFF#64) >>> 2) ||| 0x01FF#64) &&& 0x003FFFFFFFFFFFFF#64 ∧
      st'.mem = initStage3Mem opt_encode_pmp_napot_4k_words [] [] ∧
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        readReg3 st' r = (if r == 0#5 then 0#64 else regs r)) by
    have hEqR : regs = withAbiRegs regs RustcValidation.RET_ADDR base (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) := by
      rw [← hRa, ← hA0]; exact regs_eq_withAbiRegs regs
    dsimp only at hExec ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEqR]; exact hExec.1
    · rw [hEqR]; exact hExec.2.1
    · rw [hEqR]; exact hExec.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.2.1
    · intro r h10 h11 h12 h13 h14
      change readReg3 (execRv64Func 8 { pc := MROM_BASE, regs := regs, mem := initStage3Mem opt_encode_pmp_napot_4k_words [] [] }) r =
             (if r == 0#5 then 0#64 else regs r)
      conv => lhs; rw [hEqR]
      exact hExec.2.2.2.2.2 r h10 h11 h12 h13 h14
  dsimp only
  opt_step stepStage3_bare_slli 0x00851513#32 10#5 10#5 8#6
  opt_step stepStage3_bare_srli 0x01455513#32 10#5 10#5 20#6
  opt_step stepStage3_bare_slli 0x00A51513#32 10#5 10#5 10#6
  opt_step stepStage3_bare_ori  0x1FF56513#32 10#5 10#5 0x1FF#12
  opt_ret
  refine ⟨rfl, rfl, rfl, ?_, rfl, hFr _ _ _ _ _⟩
  rw [readReg3_10_bare]
  have hs8 : (8#6).toNat = 8 := rfl
  have hs20 : (20#6).toNat = 20 := rfl
  have hs10 : (10#6).toNat = 10 := rfl
  have h1ff : (0x1FF#12).signExtend 64 = 0x01FF#64 := by decide
  rw [hs8, hs20, hs10, h1ff]
  exact bv64_opt_napot_4k_exact base

theorem opt_encode_pmp_napot_4k_abi_equiv :
    LeafFuncEquiv rv64_encode_pmp_napot_4k_words opt_encode_pmp_napot_4k_words 12 8 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro regs hRa
  have hA := rustc_encode_pmp_napot_4k_valid_frame regs (regs 10#5) hRa rfl
  have hB := opt_encode_pmp_napot_4k_valid_frame regs (regs 10#5) hRa rfl
  dsimp only at hA hB ⊢
  exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
         hA.2.2.2.1.trans hB.2.2.2.1.symm,
         fun r hr =>
           have hna := calleeSaved_not_a0_a4 r hr
           ⟨hA.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2,
            hB.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2⟩,
         fun a _ => congrFun hA.2.2.2.2.1 a,
         fun a _ => congrFun hB.2.2.2.2.1 a⟩

theorem opt_encode_pmp_napot_4k_abi_ct_equiv :
    LeafFuncAbiCtEquiv rv64_encode_pmp_napot_4k_words opt_encode_pmp_napot_4k_words 12 8 10#5
      (taintMaskOf [10#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    opt_encode_pmp_napot_4k_words.length = 5 ∧
    rv64_encode_pmp_napot_4k_words.length = 6 ∧
    opt_encode_pmp_napot_4k_words.length < rv64_encode_pmp_napot_4k_words.length := by
  refine ⟨⟨opt_encode_pmp_napot_4k_abi_equiv, by decide, ?_⟩, rfl, rfl, by decide⟩
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  let pre := opt_encode_pmp_napot_4k_words.take 4
  have hEq : opt_encode_pmp_napot_4k_words = pre ++ [0x00008067#32] := rfl
  rw [hEq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound pre 0x00008067#32 0#5 1#5 0#12 (taintMaskOf [10#5])
    (taintMaskOf [10#5]) st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
    (by decide) (by decide) (by decide)).1

/-! ### Synthesized Winner 2: `opt_syscall_authorized_words` (`12 → 5` insns, `-58.3%`, 0 `lui`) -/

def opt_syscall_authorized_words : List (BitVec 32) := [
  0xFFF58593#32,  -- +00: addi a1, a1, -1
  0x0035B613#32,  -- +04: sltiu a2, a1, 3
  0x00B55533#32,  -- +08: srl a0, a0, a1
  0x00C57533#32,  -- +0c: and a0, a0, a2
  0x00008067#32  -- +10: ret
]

private theorem bv64_opt_syscall_auth_exact (caps : BitVec 8) (sid : BitVec 64) :
    ((caps.zeroExtend 64 >>> ((sid + (0xFFF#12).signExtend 64).extractLsb' 0 6).toNat) &&&
      (if BitVec.ult (sid + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) then 1#64 else 0#64)) =
      boolToBv64 (syscallAuthorizedSpec caps sid) := by
  by_cases h1 : sid = 1#64
  · subst h1
    have hlt : BitVec.ult (1#64 + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) = true := by decide
    have hsh : ((1#64 + (0xFFF#12).signExtend 64).extractLsb' 0 6).toNat = 0 := by decide
    rw [hlt, hsh]; simp only [↓reduceIte, syscallAuthorizedSpec, syscallRequiredCapSpec, SYS_UART_PUTC, CAP_UART_PUTC]
    revert caps; decide
  · by_cases h2 : sid = 2#64
    · subst h2
      have hlt : BitVec.ult (2#64 + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) = true := by decide
      have hsh : ((2#64 + (0xFFF#12).signExtend 64).extractLsb' 0 6).toNat = 1 := by decide
      rw [hlt, hsh]; simp only [↓reduceIte, syscallAuthorizedSpec, syscallRequiredCapSpec, SYS_UART_PUTC, SYS_OTP_SEAL, CAP_OTP_SEAL]
      revert caps; decide
    · by_cases h3 : sid = 3#64
      · subst h3
        have hlt : BitVec.ult (3#64 + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) = true := by decide
        have hsh : ((3#64 + (0xFFF#12).signExtend 64).extractLsb' 0 6).toNat = 2 := by decide
        rw [hlt, hsh]; simp only [↓reduceIte, syscallAuthorizedSpec, syscallRequiredCapSpec, SYS_UART_PUTC, SYS_OTP_SEAL, SYS_IPC_SEND, CAP_IPC_SEND]
        revert caps; decide
      · have hne1 : (sid == SYS_UART_PUTC) = false := beq_false_of_ne h1
        have hne2 : (sid == SYS_OTP_SEAL) = false := beq_false_of_ne h2
        have hne3 : (sid == SYS_IPC_SEND) = false := beq_false_of_ne h3
        have hult : BitVec.ult (sid + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) = false := by
          unfold BitVec.ult
          have h3v : ((3#12).signExtend 64).toNat = 3 := by decide
          have hm1 : ((0xFFF#12).signExtend 64).toNat = 2 ^ 64 - 1 := by decide
          rw [h3v, BitVec.toNat_add, hm1, decide_eq_false_iff_not]
          have hlt64 : sid.toNat < 2 ^ 64 := sid.isLt
          have hn1 : sid.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
          have hn2 : sid.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
          have hn3 : sid.toNat ≠ 3 := fun h => h3 (BitVec.eq_of_toNat_eq h)
          omega
        rw [hult]
        simp only [Bool.false_eq_true, ↓reduceIte, syscallAuthorizedSpec, syscallRequiredCapSpec,
                   hne1, hne2, hne3, beq_self_eq_true, boolToBv64]
        exact BitVec.and_zero

theorem opt_syscall_authorized_valid_frame (regs : BitVec 5 → BitVec 64)
    (caps : BitVec 8) (sid : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR)
    (hA0 : regs 10#5 = caps.zeroExtend 64) (hA1 : regs 11#5 = sid) :
    let init := mkRv64CallState opt_syscall_authorized_words regs
    let st' := execRv64Func 8 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (syscallAuthorizedSpec caps sid) ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      readReg3 st' r = readReg3 init r) := by
  dsimp only [mkRv64CallState]
  have hFr : ∀ a0 a1 a2 a3 a4 (r : BitVec 5),
      r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      (if r == 0#5 then 0#64 else withAbiRegs regs RustcValidation.RET_ADDR a0 a1 a2 a3 a4 r) =
      (if r == 0#5 then 0#64 else regs r) :=
    fun a0 a1 a2 a3 a4 r h10 h11 h12 h13 h14 =>
      readReg3_withAbiRegs_preserved regs a0 a1 a2 a3 a4 hRa r ⟨h10, h11, h12, h13, h14⟩
  suffices hExec :
      let initW : Stage3State :=
        { pc := MROM_BASE,
          regs := withAbiRegs regs RustcValidation.RET_ADDR (caps.zeroExtend 64) sid (regs 12#5) (regs 13#5) (regs 14#5),
          mem := initStage3Mem opt_syscall_authorized_words [] [] }
      let st' := execRv64Func 8 initW
      st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = boolToBv64 (syscallAuthorizedSpec caps sid) ∧
      st'.mem = initStage3Mem opt_syscall_authorized_words [] [] ∧
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        readReg3 st' r = (if r == 0#5 then 0#64 else regs r)) by
    have hEqR : regs = withAbiRegs regs RustcValidation.RET_ADDR (caps.zeroExtend 64) sid (regs 12#5) (regs 13#5) (regs 14#5) := by
      rw [← hRa, ← hA0, ← hA1]; exact regs_eq_withAbiRegs regs
    dsimp only at hExec ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEqR]; exact hExec.1
    · rw [hEqR]; exact hExec.2.1
    · rw [hEqR]; exact hExec.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.2.1
    · intro r h10 h11 h12 h13 h14
      change readReg3 (execRv64Func 8 { pc := MROM_BASE, regs := regs, mem := initStage3Mem opt_syscall_authorized_words [] [] }) r =
             (if r == 0#5 then 0#64 else regs r)
      conv => lhs; rw [hEqR]
      exact hExec.2.2.2.2.2 r h10 h11 h12 h13 h14
  dsimp only
  opt_step stepStage3_bare_addi  0xFFF58593#32 11#5 11#5 0xFFF#12
  opt_step stepStage3_bare_sltiu 0x0035B613#32 12#5 11#5 3#12
  opt_step stepStage3_bare_srl   0x00B55533#32 10#5 10#5 11#5
  opt_step stepStage3_bare_and   0x00C57533#32 10#5 10#5 12#5
  opt_ret
  refine ⟨rfl, rfl, rfl, ?_, rfl, hFr _ _ _ _ _⟩
  rw [readReg3_10_bare]
  exact bv64_opt_syscall_auth_exact caps sid

theorem opt_syscall_authorized_abi_equiv :
    LeafFuncEquiv rv64_syscall_authorized_words opt_syscall_authorized_words 16 8 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ ∃ caps : BitVec 8, regs 10#5 = caps.zeroExtend 64) := by
  intro regs ⟨hRa, caps, hCaps⟩
  have hA := rustc_syscall_authorized_valid_frame regs caps (regs 11#5) hRa hCaps rfl
  have hB := opt_syscall_authorized_valid_frame regs caps (regs 11#5) hRa hCaps rfl
  dsimp only at hA hB ⊢
  exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
         hA.2.2.2.1.trans hB.2.2.2.1.symm,
         fun r hr =>
           have hna := calleeSaved_not_a0_a4 r hr
           ⟨hA.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2,
            hB.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2⟩,
         fun a _ => congrFun hA.2.2.2.2.1 a,
         fun a _ => congrFun hB.2.2.2.2.1 a⟩

theorem opt_syscall_authorized_abi_ct_equiv :
    LeafFuncAbiCtEquiv rv64_syscall_authorized_words opt_syscall_authorized_words 16 8 10#5
      (taintMaskOf [10#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ ∃ caps : BitVec 8, regs 10#5 = caps.zeroExtend 64) ∧
    opt_syscall_authorized_words.length = 5 ∧
    rv64_syscall_authorized_words.length = 12 ∧
    opt_syscall_authorized_words.length < rv64_syscall_authorized_words.length := by
  refine ⟨⟨opt_syscall_authorized_abi_equiv, by decide, ?_⟩, rfl, rfl, by decide⟩
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  let pre := opt_syscall_authorized_words.take 4
  have hEq : opt_syscall_authorized_words = pre ++ [0x00008067#32] := rfl
  rw [hEq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound pre 0x00008067#32 0#5 1#5 0#12 (taintMaskOf [10#5])
    (taintMaskOf [10#5]) st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
    (by decide) (by decide) (by decide)).1

/-! ### Synthesized Winner 3: `opt_syscall_required_cap_words` (`9 → 7` insns, `-22.2%`, 0 `lui`, pure RV64I) -/

def opt_syscall_required_cap_words : List (BitVec 32) := [
  0xFFF50513#32,  -- +00: addi a0, a0, -1
  0x00353593#32,  -- +04: sltiu a1, a0, 3
  0x00A59633#32,  -- +08: sll a2, a1, a0
  0xFFF58593#32,  -- +0c: addi a1, a1, -1
  0x0FF5F593#32,  -- +10: andi a1, a1, 255
  0x00B66533#32,  -- +14: or a0, a2, a1
  0x00008067#32  -- +18: ret
]

private theorem bv64_opt_syscall_req_exact (sid : BitVec 64) :
    (((if BitVec.ult (sid + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) then 1#64 else 0#64) <<<
        ((sid + (0xFFF#12).signExtend 64).extractLsb' 0 6).toNat) |||
      (((if BitVec.ult (sid + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) then 1#64 else 0#64) +
        (0xFFF#12).signExtend 64) &&& (0x0FF#12).signExtend 64)) =
      (syscallRequiredCapSpec sid).zeroExtend 64 := by
  by_cases h1 : sid = 1#64
  · subst h1; decide
  · by_cases h2 : sid = 2#64
    · subst h2; decide
    · by_cases h3 : sid = 3#64
      · subst h3; decide
      · have hne1 : (sid == SYS_UART_PUTC) = false := beq_false_of_ne h1
        have hne2 : (sid == SYS_OTP_SEAL) = false := beq_false_of_ne h2
        have hne3 : (sid == SYS_IPC_SEND) = false := beq_false_of_ne h3
        have hult : BitVec.ult (sid + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) = false := by
          unfold BitVec.ult
          have h3v : ((3#12).signExtend 64).toNat = 3 := by decide
          have hm1 : ((0xFFF#12).signExtend 64).toNat = 2 ^ 64 - 1 := by decide
          rw [h3v, BitVec.toNat_add, hm1, decide_eq_false_iff_not]
          have hlt64 : sid.toNat < 2 ^ 64 := sid.isLt
          have hn1 : sid.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
          have hn2 : sid.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
          have hn3 : sid.toNat ≠ 3 := fun h => h3 (BitVec.eq_of_toNat_eq h)
          omega
        rw [hult]
        simp only [Bool.false_eq_true, ↓reduceIte, syscallRequiredCapSpec, hne1, hne2, hne3]
        have h0sh : ∀ n : Nat, (0#64 <<< n) = 0#64 := fun n => by
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp
        rw [h0sh]
        exact (by decide : (0#64 ||| ((0#64 + (0xFFF#12).signExtend 64) &&& (0x0FF#12).signExtend 64)) = (0xFF#8).zeroExtend 64)

theorem opt_syscall_required_cap_valid_frame (regs : BitVec 5 → BitVec 64) (sid : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) (hA0 : regs 10#5 = sid) :
    let init := mkRv64CallState opt_syscall_required_cap_words regs
    let st' := execRv64Func 10 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = (syscallRequiredCapSpec sid).zeroExtend 64 ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      readReg3 st' r = readReg3 init r) := by
  dsimp only [mkRv64CallState]
  have hFr : ∀ a0 a1 a2 a3 a4 (r : BitVec 5),
      r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      (if r == 0#5 then 0#64 else withAbiRegs regs RustcValidation.RET_ADDR a0 a1 a2 a3 a4 r) =
      (if r == 0#5 then 0#64 else regs r) :=
    fun a0 a1 a2 a3 a4 r h10 h11 h12 h13 h14 =>
      readReg3_withAbiRegs_preserved regs a0 a1 a2 a3 a4 hRa r ⟨h10, h11, h12, h13, h14⟩
  suffices hExec :
      let initW : Stage3State :=
        { pc := MROM_BASE,
          regs := withAbiRegs regs RustcValidation.RET_ADDR sid (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5),
          mem := initStage3Mem opt_syscall_required_cap_words [] [] }
      let st' := execRv64Func 10 initW
      st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = (syscallRequiredCapSpec sid).zeroExtend 64 ∧
      st'.mem = initStage3Mem opt_syscall_required_cap_words [] [] ∧
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        readReg3 st' r = (if r == 0#5 then 0#64 else regs r)) by
    have hEqR : regs = withAbiRegs regs RustcValidation.RET_ADDR sid (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) := by
      rw [← hRa, ← hA0]; exact regs_eq_withAbiRegs regs
    dsimp only at hExec ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEqR]; exact hExec.1
    · rw [hEqR]; exact hExec.2.1
    · rw [hEqR]; exact hExec.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.2.1
    · intro r h10 h11 h12 h13 h14
      change readReg3 (execRv64Func 10 { pc := MROM_BASE, regs := regs, mem := initStage3Mem opt_syscall_required_cap_words [] [] }) r =
             (if r == 0#5 then 0#64 else regs r)
      conv => lhs; rw [hEqR]
      exact hExec.2.2.2.2.2 r h10 h11 h12 h13 h14
  dsimp only
  opt_step stepStage3_bare_addi  0xFFF50513#32 10#5 10#5 0xFFF#12
  opt_step stepStage3_bare_sltiu 0x00353593#32 11#5 10#5 3#12
  opt_step stepStage3_bare_sll   0x00A59633#32 12#5 11#5 10#5
  opt_step stepStage3_bare_addi  0xFFF58593#32 11#5 11#5 0xFFF#12
  opt_step stepStage3_bare_andi  0x0FF5F593#32 11#5 11#5 0x0FF#12
  opt_step stepStage3_bare_or    0x00B66533#32 10#5 12#5 11#5
  opt_ret
  refine ⟨rfl, rfl, rfl, ?_, rfl, hFr _ _ _ _ _⟩
  rw [readReg3_10_bare]
  exact bv64_opt_syscall_req_exact sid

theorem opt_syscall_required_cap_abi_equiv :
    LeafFuncEquiv rv64_syscall_required_cap_words opt_syscall_required_cap_words 16 10 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro regs hRa
  have hA := rustc_syscall_required_cap_valid_frame regs (regs 10#5) hRa rfl
  have hB := opt_syscall_required_cap_valid_frame regs (regs 10#5) hRa rfl
  dsimp only at hA hB ⊢
  exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
         hA.2.2.2.1.trans hB.2.2.2.1.symm,
         fun r hr =>
           have hna := calleeSaved_not_a0_a4 r hr
           ⟨hA.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2,
            hB.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2⟩,
         fun a _ => congrFun hA.2.2.2.2.1 a,
         fun a _ => congrFun hB.2.2.2.2.1 a⟩

theorem opt_syscall_required_cap_abi_ct_equiv :
    LeafFuncAbiCtEquiv rv64_syscall_required_cap_words opt_syscall_required_cap_words 16 10 10#5
      (taintMaskOf [10#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    opt_syscall_required_cap_words.length = 7 ∧
    rv64_syscall_required_cap_words.length = 9 ∧
    opt_syscall_required_cap_words.length < rv64_syscall_required_cap_words.length := by
  refine ⟨⟨opt_syscall_required_cap_abi_equiv, by decide, ?_⟩, rfl, rfl, by decide⟩
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  let pre := opt_syscall_required_cap_words.take 6
  have hEq : opt_syscall_required_cap_words = pre ++ [0x00008067#32] := rfl
  rw [hEq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound pre 0x00008067#32 0#5 1#5 0#12 (taintMaskOf [10#5])
    (taintMaskOf [10#5, 11#5, 12#5]) st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
    (by decide) (by decide) (by decide)).1

/-! ### Synthesized Winner 4: `opt_stage1_pmpcfg0_is_wx_locked_words` (`25 → 12` insns, `-52.0%`, SWAR) -/

def opt_stage1_pmpcfg0_is_wx_locked_words : List (BitVec 32) := [
  0x00155593#32,  -- +00: srli a1, a0, 1
  0x00A5F5B3#32,  -- +04: and a1, a1, a0
  0x02020637#32,  -- +08: lui a2, 0x2020
  0x00C5F5B3#32,  -- +0c: and a1, a1, a2
  0x70757613#32,  -- +10: andi a2, a0, 1799
  0x00C5E5B3#32,  -- +14: or a1, a1, a2
  0x01755513#32,  -- +18: srli a0, a0, 23
  0x10154513#32,  -- +1c: xori a0, a0, 257
  0x10157513#32,  -- +20: andi a0, a0, 257
  0x00B56533#32,  -- +24: or a0, a0, a1
  0x00153513#32,  -- +28: sltiu a0, a0, 1
  0x00008067#32  -- +2c: ret
]

private theorem bv64_eq_zero_iff_bits_false (x : BitVec 64) :
    x = 0#64 ↔ ∀ i < 64, x.getLsbD i = false := by
  constructor
  · intro h i hi; subst h; simp
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [h i hi]

private theorem bv8_wx_iff_bits (b : BitVec 8) :
    ((b &&& (PMP_W ||| PMP_X)) != (PMP_W ||| PMP_X)) = !(b.getLsbD 1 && b.getLsbD 2) := by
  revert b; decide

private theorem bv8_m_only_iff_bits (b : BitVec 8) :
    ((b &&& (PMP_R ||| PMP_W ||| PMP_X)) == 0#8) = (!b.getLsbD 0 && !b.getLsbD 1 && !b.getLsbD 2) := by
  revert b; decide

private theorem bv8_lock_iff_bit7 (b : BitVec 8) :
    ((b &&& PMP_L) != 0#8) = b.getLsbD 7 := by
  revert b; decide

private theorem bv64_opt_stage1_pmpcfg0_exact (p : BitVec 64) :
    (if BitVec.ult
          ((((p >>> 23) ^^^ 0x101#64) &&& 0x101#64) |||
            ((((p >>> 1) &&& p) &&& 0x02020000#64) ||| (p &&& 0x0707#64)))
          1#64
     then 1#64 else 0#64) =
      boolToBv64 (stage1Pmpcfg0IsWxLockedSpec p) := by
  let acc : BitVec 64 :=
    (((p >>> 23) ^^^ 0x101#64) &&& 0x101#64) |||
      ((((p >>> 1) &&& p) &&& 0x02020000#64) ||| (p &&& 0x0707#64))
  have hUltEq : (if BitVec.ult acc 1#64 then 1#64 else 0#64) = boolToBv64 (acc == 0#64) := by
    unfold BitVec.ult boolToBv64
    by_cases h0 : acc = 0#64
    · rw [h0]; decide
    · have hne : acc.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      simp [beq_false_of_ne h0, hne]
  rw [hUltEq]
  congr 1
  have hSpecBits : stage1Pmpcfg0IsWxLockedSpec p =
      (!p.getLsbD 0 && !p.getLsbD 1 && !p.getLsbD 2 &&
       !p.getLsbD 8 && !p.getLsbD 9 && !p.getLsbD 10 &&
       !(p.getLsbD 17 && p.getLsbD 18) && !(p.getLsbD 25 && p.getLsbD 26) &&
       p.getLsbD 23 && p.getLsbD 31) := by
    unfold stage1Pmpcfg0IsWxLockedSpec
    dsimp only
    rw [bv8_wx_iff_bits, bv8_wx_iff_bits, bv8_wx_iff_bits, bv8_wx_iff_bits,
        bv8_m_only_iff_bits, bv8_m_only_iff_bits, bv8_lock_iff_bit7, bv8_lock_iff_bit7]
    simp only [BitVec.getLsbD_extractLsb', show 0 < 8 by omega, show 1 < 8 by omega,
               show 2 < 8 by omega, show 7 < 8 by omega, decide_true, Bool.true_and]
    have hMwx : ∀ x y z : Bool, (!(y && z) && (!x && !y && !z)) = (!x && !y && !z) := by
      decide
    generalize p.getLsbD 0 = b0; generalize p.getLsbD 1 = b1; generalize p.getLsbD 2 = b2
    generalize p.getLsbD 8 = b8; generalize p.getLsbD 9 = b9; generalize p.getLsbD 10 = b10
    generalize p.getLsbD 17 = b17; generalize p.getLsbD 18 = b18
    generalize p.getLsbD 25 = b25; generalize p.getLsbD 26 = b26
    generalize p.getLsbD 23 = b23; generalize p.getLsbD 31 = b31
    have hL :
        (!(b1 && b2) && !(b9 && b10) && !(b17 && b18) && !(b25 && b26) &&
         (!b0 && !b1 && !b2) && (!b8 && !b9 && !b10) && b23 && b31) =
        ((!(b1 && b2) && (!b0 && !b1 && !b2)) && (!(b9 && b10) && (!b8 && !b9 && !b10)) &&
         !(b17 && b18) && !(b25 && b26) && b23 && b31) := by
      simp only [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
    rw [hL, hMwx b0 b1 b2, hMwx b8 b9 b10]
    simp only [Bool.and_assoc]
  rw [hSpecBits]
  have hAccBit : ∀ i < 64, acc.getLsbD i =
      (((i == 0 && !p.getLsbD 23) || (i == 8 && !p.getLsbD 31)) ||
       ((i == 17 && (p.getLsbD 18 && p.getLsbD 17)) || (i == 25 && (p.getLsbD 26 && p.getLsbD 25))) ||
       ((i == 0 && p.getLsbD 0) || (i == 1 && p.getLsbD 1) || (i == 2 && p.getLsbD 2) ||
        (i == 8 && p.getLsbD 8) || (i == 9 && p.getLsbD 9) || (i == 10 && p.getLsbD 10))) := by
    have hZeroMasks : ∀ i < 64,
        i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 17 → i ≠ 25 →
        (0x101#64).getLsbD i = false ∧ (0x02020000#64).getLsbD i = false ∧ (0x0707#64).getLsbD i = false := by
      have hall : ∀ (k : BitVec 6),
          ((k.toNat == 0 || k.toNat == 1 || k.toNat == 2 || k.toNat == 8 ||
            k.toNat == 9 || k.toNat == 10 || k.toNat == 17 || k.toNat == 25) ||
           (!(0x101#64).getLsbD k.toNat && !(0x02020000#64).getLsbD k.toNat && !(0x0707#64).getLsbD k.toNat)) = true := by
        decide
      intro i hi h0 h1 h2 h8 h9 h10 h17 h25
      have hk := hall (BitVec.ofNat 6 i)
      have htn : (BitVec.ofNat 6 i).toNat = i := by simp [Nat.mod_eq_of_lt hi]
      rw [htn] at hk
      simp only [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8,
                 beq_false_of_ne h9, beq_false_of_ne h10, beq_false_of_ne h17, beq_false_of_ne h25,
                 Bool.or_self, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hk
      exact ⟨hk.1.1, hk.1.2, hk.2⟩
    intro i hi
    by_cases hIn : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 17 ∨ i = 25
    · rcases hIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [acc, Bool.and_comm]
    · simp only [not_or] at hIn
      rcases hIn with ⟨h0, h1, h2, h8, h9, h10, h17, h25⟩
      have ⟨m1, m2, m3⟩ := hZeroMasks i hi h0 h1 h2 h8 h9 h10 h17 h25
      simp only [acc, BitVec.getLsbD_or, BitVec.getLsbD_and, m1, m2, m3, Bool.and_false,
                 beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8,
                 beq_false_of_ne h9, beq_false_of_ne h10, beq_false_of_ne h17, beq_false_of_ne h25,
                 Bool.false_and, Bool.or_self]
  cases hEq : (acc == 0#64)
  · symm
    by_cases hR :
      (!p.getLsbD 0 && !p.getLsbD 1 && !p.getLsbD 2 &&
       !p.getLsbD 8 && !p.getLsbD 9 && !p.getLsbD 10 &&
       !(p.getLsbD 17 && p.getLsbD 18) && !(p.getLsbD 25 && p.getLsbD 26) &&
       p.getLsbD 23 && p.getLsbD 31) = true
    · exfalso
      have hz : acc = 0#64 := (bv64_eq_zero_iff_bits_false acc).mpr fun i hi => by
        rw [hAccBit i hi]
        have hR' := hR
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hR'
        rcases hR' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h8⟩, h9⟩, h10⟩, h17⟩, h25⟩, h23⟩, h31⟩
        have h17' : (p.getLsbD 18 && p.getLsbD 17) = false := by
          rw [Bool.and_comm]; exact h17
        have h25' : (p.getLsbD 26 && p.getLsbD 25) = false := by
          rw [Bool.and_comm]; exact h25
        rw [h0, h1, h2, h8, h9, h10, h17', h25', h23, h31]
        simp
      rw [hz] at hEq; cases hEq
    · exact Bool.eq_false_iff.mpr hR
  · have hz : acc = 0#64 := beq_iff_eq.mp hEq
    have hAll := (bv64_eq_zero_iff_bits_false acc).mp hz
    have g0 := hAll 0 (by omega); rw [hAccBit 0 (by omega)] at g0; simp at g0
    have g1 := hAll 1 (by omega); rw [hAccBit 1 (by omega)] at g1; simp at g1
    have g2 := hAll 2 (by omega); rw [hAccBit 2 (by omega)] at g2; simp at g2
    have g8 := hAll 8 (by omega); rw [hAccBit 8 (by omega)] at g8; simp at g8
    have g9 := hAll 9 (by omega); rw [hAccBit 9 (by omega)] at g9; simp at g9
    have g10 := hAll 10 (by omega); rw [hAccBit 10 (by omega)] at g10; simp at g10
    have g17 := hAll 17 (by omega); rw [hAccBit 17 (by omega)] at g17; simp at g17
    have g25 := hAll 25 (by omega); rw [hAccBit 25 (by omega)] at g25; simp at g25
    simp [g0.1, g0.2, g1, g2, g8.1, g8.2, g9, g10]
    exact ⟨by cases h18 : p[18] <;> simp_all,
           by cases h26 : p[26] <;> simp_all⟩

theorem opt_stage1_pmpcfg0_is_wx_locked_valid_frame (regs : BitVec 5 → BitVec 64) (p : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) (hA0 : regs 10#5 = p) :
    let init := mkRv64CallState opt_stage1_pmpcfg0_is_wx_locked_words regs
    let st' := execRv64Func 16 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (stage1Pmpcfg0IsWxLockedSpec p) ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      readReg3 st' r = readReg3 init r) := by
  dsimp only [mkRv64CallState]
  have hFr : ∀ a0 a1 a2 a3 a4 (r : BitVec 5),
      r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      (if r == 0#5 then 0#64 else withAbiRegs regs RustcValidation.RET_ADDR a0 a1 a2 a3 a4 r) =
      (if r == 0#5 then 0#64 else regs r) :=
    fun a0 a1 a2 a3 a4 r h10 h11 h12 h13 h14 =>
      readReg3_withAbiRegs_preserved regs a0 a1 a2 a3 a4 hRa r ⟨h10, h11, h12, h13, h14⟩
  suffices hExec :
      let initW : Stage3State :=
        { pc := MROM_BASE,
          regs := withAbiRegs regs RustcValidation.RET_ADDR p (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5),
          mem := initStage3Mem opt_stage1_pmpcfg0_is_wx_locked_words [] [] }
      let st' := execRv64Func 16 initW
      st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = boolToBv64 (stage1Pmpcfg0IsWxLockedSpec p) ∧
      st'.mem = initStage3Mem opt_stage1_pmpcfg0_is_wx_locked_words [] [] ∧
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        readReg3 st' r = (if r == 0#5 then 0#64 else regs r)) by
    have hEqR : regs = withAbiRegs regs RustcValidation.RET_ADDR p (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) := by
      rw [← hRa, ← hA0]; exact regs_eq_withAbiRegs regs
    dsimp only at hExec ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEqR]; exact hExec.1
    · rw [hEqR]; exact hExec.2.1
    · rw [hEqR]; exact hExec.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.2.1
    · intro r h10 h11 h12 h13 h14
      change readReg3 (execRv64Func 16 { pc := MROM_BASE, regs := regs, mem := initStage3Mem opt_stage1_pmpcfg0_is_wx_locked_words [] [] }) r =
             (if r == 0#5 then 0#64 else regs r)
      conv => lhs; rw [hEqR]
      exact hExec.2.2.2.2.2 r h10 h11 h12 h13 h14
  dsimp only
  opt_step stepStage3_bare_srli  0x00155593#32 11#5 10#5 1#6
  opt_step stepStage3_bare_and   0x00A5F5B3#32 11#5 11#5 10#5
  opt_step stepStage3_bare_lui   0x02020637#32 12#5 0x02020#20
  opt_step stepStage3_bare_and   0x00C5F5B3#32 11#5 11#5 12#5
  opt_step stepStage3_bare_andi  0x70757613#32 12#5 10#5 0x707#12
  opt_step stepStage3_bare_or    0x00C5E5B3#32 11#5 11#5 12#5
  opt_step stepStage3_bare_srli  0x01755513#32 10#5 10#5 23#6
  opt_step stepStage3_bare_xori  0x10154513#32 10#5 10#5 0x101#12
  opt_step stepStage3_bare_andi  0x10157513#32 10#5 10#5 0x101#12
  opt_step stepStage3_bare_or    0x00B56533#32 10#5 10#5 11#5
  opt_step stepStage3_bare_sltiu 0x00153513#32 10#5 10#5 1#12
  opt_ret
  refine ⟨rfl, rfl, rfl, ?_, rfl, hFr _ _ _ _ _⟩
  rw [readReg3_10_bare]
  have hs1 : (1#6).toNat = 1 := rfl
  have hs23 : (23#6).toNat = 23 := rfl
  have hk_wx : (0x02020#20 ++ 0#12).signExtend 64 = 0x02020000#64 := by decide
  have hk_707 : (0x707#12).signExtend 64 = 0x0707#64 := by decide
  have hk_101 : (0x101#12).signExtend 64 = 0x101#64 := by decide
  have hk_1 : (1#12).signExtend 64 = 1#64 := by decide
  rw [hs1, hs23, hk_wx, hk_707, hk_101, hk_1]
  exact bv64_opt_stage1_pmpcfg0_exact p

theorem opt_stage1_pmpcfg0_is_wx_locked_abi_equiv :
    LeafFuncEquiv rv64_stage1_pmpcfg0_is_wx_locked_words opt_stage1_pmpcfg0_is_wx_locked_words 32 16 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro regs hRa
  have hA := rustc_stage1_pmpcfg0_is_wx_locked_valid_frame regs (regs 10#5) hRa rfl
  have hB := opt_stage1_pmpcfg0_is_wx_locked_valid_frame regs (regs 10#5) hRa rfl
  dsimp only at hA hB ⊢
  exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
         hA.2.2.2.1.trans hB.2.2.2.1.symm,
         fun r hr =>
           have hna := calleeSaved_not_a0_a4 r hr
           ⟨hA.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2,
            hB.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2⟩,
         fun a _ => congrFun hA.2.2.2.2.1 a,
         fun a _ => congrFun hB.2.2.2.2.1 a⟩

theorem opt_stage1_pmpcfg0_is_wx_locked_abi_ct_equiv :
    LeafFuncAbiCtEquiv rv64_stage1_pmpcfg0_is_wx_locked_words opt_stage1_pmpcfg0_is_wx_locked_words 32 16 10#5
      (taintMaskOf [10#5])
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    opt_stage1_pmpcfg0_is_wx_locked_words.length = 12 ∧
    rv64_stage1_pmpcfg0_is_wx_locked_words.length = 25 ∧
    opt_stage1_pmpcfg0_is_wx_locked_words.length < rv64_stage1_pmpcfg0_is_wx_locked_words.length := by
  refine ⟨⟨opt_stage1_pmpcfg0_is_wx_locked_abi_equiv, by decide, ?_⟩, rfl, rfl, by decide⟩
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  let pre := opt_stage1_pmpcfg0_is_wx_locked_words.take 11
  have hEq : opt_stage1_pmpcfg0_is_wx_locked_words = pre ++ [0x00008067#32] := rfl
  rw [hEq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound pre 0x00008067#32 0#5 1#5 0#12 (taintMaskOf [10#5])
    (taintMaskOf [10#5, 11#5, 12#5]) st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
    (by decide) (by decide) (by decide)).1

/-! ### Negative-Control Rejected Superoptimizer Mutants (3 Kernel-Killed Counterexamples) -/

/-- Mutant 1: off-by-one shift (`srli a0, a0, 19` instead of `20`) breaks `encode_pmp_napot_4k`. -/
def mut_napot_wrong_shift_words : List (BitVec 32) := [
  0x00851513#32,  -- +00: slli a0, a0, 8
  0x01355513#32,  -- +04: srli a0, a0, 19
  0x00A51513#32,  -- +08: slli a0, a0, 10
  0x1FF56513#32,  -- +0c: ori a0, a0, 511
  0x00008067#32  -- +10: ret
]

theorem mutant_napot_wrong_shift_rejected :
    ¬ LeafFuncEquiv rv64_encode_pmp_napot_4k_words mut_napot_wrong_shift_words 12 8 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR
    else if r == 10#5 then 0x80001000#64
    else 0#64
  have hOut := (hEq regs rfl).2.2.2.2.2.2.1
  have hA := (rustc_encode_pmp_napot_4k_valid regs 0x80001000#64 rfl rfl).2.2.2
  have hB : readReg3 (execRv64Func 8 (mkRv64CallState mut_napot_wrong_shift_words regs)) 10#5 = 0x400009FF#64 := by
    decide
  rw [hA, hB] at hOut
  exact absurd hOut (by decide)

/-- Mutant 2: omitting `sltiu a2, a1, 3` allows RV64 `srl` shift-amount mod-64 wraparound (`sid = 65`
    aliases `SYS_UART_PUTC = 1`!) — caught immediately by the Lean 4 kernel! -/
def mut_syscall_auth_no_bounds_words : List (BitVec 32) := [
  0xFFF58593#32,  -- +00: addi a1, a1, -1
  0x00B55533#32,  -- +04: srl a0, a0, a1
  0x00157513#32,  -- +08: andi a0, a0, 1
  0x00008067#32  -- +0c: ret
]

theorem mutant_syscall_auth_no_bounds_rejected :
    ¬ LeafFuncEquiv rv64_syscall_authorized_words mut_syscall_auth_no_bounds_words 16 8 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ ∃ caps : BitVec 8, regs 10#5 = caps.zeroExtend 64) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR
    else if r == 10#5 then 1#64
    else if r == 11#5 then 65#64
    else 0#64
  have hPre : regs 1#5 = RustcValidation.RET_ADDR ∧ ∃ caps : BitVec 8, regs 10#5 = caps.zeroExtend 64 :=
    ⟨rfl, 1#8, by decide⟩
  have hOut := (hEq regs hPre).2.2.2.2.2.2.1
  have hA := (rustc_syscall_authorized_valid regs 1#8 65#64 rfl (by decide) rfl).2.2.2
  have hB : readReg3 (execRv64Func 8 (mkRv64CallState mut_syscall_auth_no_bounds_words regs)) 10#5 = 1#64 := by
    decide
  rw [hA, hB] at hOut
  exact absurd hOut (by decide)

/-- Mutant 3: functionally identical `encode_pmp_napot_4k` that clobbers C-ABI callee-saved `s1` (`x9`) —
    killed by our strengthened Phase 2 `LeafFuncEquiv` C-ABI frame predicate! -/
def mut_napot_clobber_s1_words : List (BitVec 32) := [
  0x00150493#32,  -- +00: addi s1, a0, 1
  0x00851513#32,  -- +04: slli a0, a0, 8
  0x01455513#32,  -- +08: srli a0, a0, 20
  0x00A51513#32,  -- +0c: slli a0, a0, 10
  0x1FF56513#32,  -- +10: ori a0, a0, 511
  0x00008067#32  -- +14: ret
]

theorem mutant_napot_clobber_s1_rejected :
    ¬ LeafFuncEquiv rv64_encode_pmp_napot_4k_words mut_napot_clobber_s1_words 12 8 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR else 0#64
  have hS1 := ((hEq regs rfl).2.2.2.2.2.2.2.1 9#5 (by decide)).2
  have hMut : readReg3 (execRv64Func 8 (mkRv64CallState mut_napot_clobber_s1_words regs)) 9#5 = 1#64 := by
    decide
  have hInit : readReg3 (mkRv64CallState mut_napot_clobber_s1_words regs) 9#5 = 0#64 := rfl
  rw [hMut, hInit] at hS1
  exact absurd hS1 (by decide)

/-! ### Bundled Phase 2 Superoptimizer Certificate Headline -/

/-- **Headline Bundle (`superopt_certs_headline_bundle`):**
    Combines all 4 newly synthesized pure-RV64I constant-time, C-ABI frame-preserving
    superoptimization certificates against live `rustc 1.100.0` binaries (`encode_pmp_napot_4k` 6→5,
    `syscall_authorized` 12→5, `syscall_required_cap` 9→7, `stage1_pmpcfg0_is_wx_locked` 25→12),
    plus 3 kernel-verified rejected mutants (wrong shift, dropped bounds check, callee-saved `s1` clobber).
    The statement contains no instruction counts, and for constant time only the static check
    `checkBlockCtOk`. `sv39_pte_is_valid_leaf` (12→6) is not part of it: see `SuperoptEquiv`. -/
theorem superopt_certs_headline_bundle :
    LeafFuncEquiv rv64_encode_pmp_napot_4k_words opt_encode_pmp_napot_4k_words 12 8 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncEquiv rv64_syscall_authorized_words opt_syscall_authorized_words 16 8 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ ∃ caps : BitVec 8, regs 10#5 = caps.zeroExtend 64) ∧
    LeafFuncEquiv rv64_syscall_required_cap_words opt_syscall_required_cap_words 16 10 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncEquiv rv64_stage1_pmpcfg0_is_wx_locked_words opt_stage1_pmpcfg0_is_wx_locked_words 32 16 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    checkBlockCtOk opt_encode_pmp_napot_4k_words (taintMaskOf [10#5]) = true ∧
    checkBlockCtOk opt_syscall_authorized_words (taintMaskOf [10#5]) = true ∧
    checkBlockCtOk opt_syscall_required_cap_words (taintMaskOf [10#5]) = true ∧
    checkBlockCtOk opt_stage1_pmpcfg0_is_wx_locked_words (taintMaskOf [10#5]) = true ∧
    ¬ LeafFuncEquiv rv64_encode_pmp_napot_4k_words mut_napot_wrong_shift_words 12 8 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    ¬ LeafFuncEquiv rv64_syscall_authorized_words mut_syscall_auth_no_bounds_words 16 8 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR ∧ ∃ caps : BitVec 8, regs 10#5 = caps.zeroExtend 64) ∧
    ¬ LeafFuncEquiv rv64_encode_pmp_napot_4k_words mut_napot_clobber_s1_words 12 8 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) :=
  ⟨opt_encode_pmp_napot_4k_abi_equiv,
   opt_syscall_authorized_abi_equiv,
   opt_syscall_required_cap_abi_equiv,
   opt_stage1_pmpcfg0_is_wx_locked_abi_equiv,
   by decide,
   by decide,
   by decide,
   by decide,
   mutant_napot_wrong_shift_rejected,
   mutant_syscall_auth_no_bounds_rejected,
   mutant_napot_clobber_s1_rejected⟩

end PhysProofOS.SuperoptCerts
