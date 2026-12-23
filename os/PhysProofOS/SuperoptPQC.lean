import PhysProofISA.Rv64Isa
import PhysProofISA.Stage3Isa
import PhysProofISA.ConstTime
import PhysProofOS.RustcValidation
import PhysProofOS.SuperoptEquiv

/-!
# PhysProofOS.SuperoptPQC — Post-Quantum & Modern Constant-Time RV64IM Certificates

Pure Lean 4 kernel formalization of superoptimized bare-metal constant-time RV64IM cryptographic
kernels across **NIST FIPS 203 `ML-KEM` (Kyber)**, **RFC 7748 `X25519` ($\mathbb{F}_{2^{255}-19}$)**,
and **NIST FIPS 202 `Keccak-f[1600]` (SHA-3 / SHAKE)** — strictly zero solver trust in Lean
(every 32-bit machine word decoded by `PhysProofISA.Stage3Isa.decodeStage3` and certified under
`PhysProofOS.SuperoptEquiv.LeafFuncSysCtEquiv` with locked-PMP `CtMModePmpReady` dynamic
`collectCtTrace` noninterference and `SysFramePreserved`):

| Target Kernel | Baseline | Superoptimized | Compression | Branches | CT & Frame |
| :--- | ---: | ---: | ---: | :---: | :---: |
| `mlkem_montgomery_reduce` (FIPS 203 $q=3329$, $\text{QINV}=3327$) | 14 insns (56 B) | 9 insns (36 B) | -35.7% | 0 -> 0 | Locked-PMP CT |
| `mlkem_barrett_reduce` (FIPS 203 $v=20159$, $|r| \le 1664$) | 15 insns (60 B) | 10 insns (40 B) | -33.3% | 0 -> 0 | Locked-PMP CT |
| `mlkem_ntt_butterfly` (FIPS 203 Cooley–Tukey NTT) | 18 insns (72 B) | 13 insns (52 B) | -27.8% | 0 -> 0 | Locked-PMP CT |
| `x25519_cswap_limb` (RFC 7748 §5 branchless `cswap`) | 10 insns (40 B) | 6 insns (24 B) | -40.0% | 0 -> 0 | Locked-PMP CT |
| `x25519_carry_fold_25519` (RFC 7748 $\mathbb{F}_{2^{255}-19}$ 5×51-bit) | 68 insns (272 B) | 55 insns (220 B) | -19.1% | 0 -> 0 | Locked-PMP CT |
| `keccak_chi_row` (FIPS 202 §3.2.4 5-lane $\chi$ row) | 21 insns (84 B) | 16 insns (64 B) | -23.8% | 0 -> 0 | Locked-PMP CT |
| `keccak_theta_d_step` (FIPS 202 §3.2.1 $\theta$ parity + $D$) | 11 insns (44 B) | 9 insns (36 B) | -18.2% | 0 -> 0 | Locked-PMP CT |
| **Combined 7-Kernel PQC Suite** | **157 insns (628 B)** | **118 insns (472 B)** | **-24.8%** | **0 -> 0** | **100% Kernel-Checked** |

Includes **5 constructive kernel-rejected adversarial PQC mutants**:
1. `mlkem_wrong_qinv_3328` (1-bit LSB flip `QINV: 3327 -> 3328`, refuted at `a = 20`: `51 ≠ 52`);
2. `mlkem_secret_branch_blt` (`blt a0, zero, +8` timing leak rejected by `checkBlockCtOk = false`);
3. `x25519_wrong_fold_const_17` (fold constant `19 -> 17`, refuted at `H = 2^255 - 19`);
4. `x25519_secret_cswap_branch` (`beq a2, zero, +8` scalar-bit leak rejected by `checkBlockCtOk = false`);
5. `keccak_chi_secret_load_ld` (`ld a5, 0(a0)` secret-indexed load rejected by `checkBlockCtOk = false`).

Strictly pure Lean 4 kernel: **0 `sorryAx`**, **0 `Lean.ofReduceBool` / `bv_decide` / `native_decide`**,
axioms `⊆ {propext, Classical.choice, Quot.sound}`.
-/

namespace PhysProofOS.SuperoptPQC

open PhysProofISA.Rv64
open PhysProofISA.Stage3Isa
open PhysProofISA.ConstTime
open PhysProofOS.P61Rv64Mac
open PhysProofOS.RustcValidation
open PhysProofOS.SuperoptEquiv

/-! ### Section 1: Compact Linear-Size RV64IM Symbolic Evaluator & Decode-Factored CT Helpers -/

private def regGetP (regs : BitVec 5 → BitVec 64) (r : BitVec 5) : BitVec 64 :=
  if r == 0#5 then 0#64 else regs r

private def regSetP (regs : BitVec 5 → BitVec 64) (rd : BitVec 5) (v : BitVec 64) :
    BitVec 5 → BitVec 64 :=
  if rd == 0#5 then regs else fun k => if k == rd then v else regs k

/-- All 15 caller-saved RISC-V LP64 psABI GPRs (`t0..t2`, `a0..a7`, `t3..t6`), strictly disjoint
    from `isCalleeSavedReg` (`ra, sp, gp, tp, s0..s11`). -/
private structure CallerRegs where
  t0 : BitVec 64
  t1 : BitVec 64
  t2 : BitVec 64
  a0 : BitVec 64
  a1 : BitVec 64
  a2 : BitVec 64
  a3 : BitVec 64
  a4 : BitVec 64
  a5 : BitVec 64
  a6 : BitVec 64
  a7 : BitVec 64
  t3 : BitVec 64
  t4 : BitVec 64
  t5 : BitVec 64
  t6 : BitVec 64

private structure CallerAgrees (r : CallerRegs) (regs : BitVec 5 → BitVec 64) : Prop where
  ht0 : r.t0 = regGetP regs 5#5
  ht1 : r.t1 = regGetP regs 6#5
  ht2 : r.t2 = regGetP regs 7#5
  ha0 : r.a0 = regGetP regs 10#5
  ha1 : r.a1 = regGetP regs 11#5
  ha2 : r.a2 = regGetP regs 12#5
  ha3 : r.a3 = regGetP regs 13#5
  ha4 : r.a4 = regGetP regs 14#5
  ha5 : r.a5 = regGetP regs 15#5
  ha6 : r.a6 = regGetP regs 16#5
  ha7 : r.a7 = regGetP regs 17#5
  ht3 : r.t3 = regGetP regs 28#5
  ht4 : r.t4 = regGetP regs 29#5
  ht5 : r.t5 = regGetP regs 30#5
  ht6 : r.t6 = regGetP regs 31#5

private theorem callerRegs_agrees_init (regs : BitVec 5 → BitVec 64) :
    CallerAgrees
      ⟨regs 5#5, regs 6#5, regs 7#5,
       regs 10#5, regs 11#5, regs 12#5, regs 13#5,
       regs 14#5, regs 15#5, regs 16#5, regs 17#5,
       regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩ regs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem g_z  {r} (regs) (_ : CallerAgrees r regs) : regGetP regs 0#5  = 0#64 := rfl
private theorem g_t0 {r} (regs) (h : CallerAgrees r regs) : regGetP regs 5#5  = r.t0 := h.ht0.symm
private theorem g_t1 {r} (regs) (h : CallerAgrees r regs) : regGetP regs 6#5  = r.t1 := h.ht1.symm
private theorem g_t2 {r} (regs) (h : CallerAgrees r regs) : regGetP regs 7#5  = r.t2 := h.ht2.symm
private theorem g_a0 {r} (regs) (h : CallerAgrees r regs) : regGetP regs 10#5 = r.a0 := h.ha0.symm
private theorem g_a1 {r} (regs) (h : CallerAgrees r regs) : regGetP regs 11#5 = r.a1 := h.ha1.symm
private theorem g_a2 {r} (regs) (h : CallerAgrees r regs) : regGetP regs 12#5 = r.a2 := h.ha2.symm
private theorem g_a3 {r} (regs) (h : CallerAgrees r regs) : regGetP regs 13#5 = r.a3 := h.ha3.symm
private theorem g_a4 {r} (regs) (h : CallerAgrees r regs) : regGetP regs 14#5 = r.a4 := h.ha4.symm
private theorem g_a5 {r} (regs) (h : CallerAgrees r regs) : regGetP regs 15#5 = r.a5 := h.ha5.symm
private theorem g_a6 {r} (regs) (h : CallerAgrees r regs) : regGetP regs 16#5 = r.a6 := h.ha6.symm
private theorem g_a7 {r} (regs) (h : CallerAgrees r regs) : regGetP regs 17#5 = r.a7 := h.ha7.symm
private theorem g_t3 {r} (regs) (h : CallerAgrees r regs) : regGetP regs 28#5 = r.t3 := h.ht3.symm
private theorem g_t4 {r} (regs) (h : CallerAgrees r regs) : regGetP regs 29#5 = r.t4 := h.ht4.symm
private theorem g_t5 {r} (regs) (h : CallerAgrees r regs) : regGetP regs 30#5 = r.t5 := h.ht5.symm
private theorem g_t6 {r} (regs) (h : CallerAgrees r regs) : regGetP regs 31#5 = r.t6 := h.ht6.symm

private theorem g_a0_s {r} {st : Stage3State} (h : CallerAgrees r st.regs) : readReg3 st 10#5 = r.a0 := h.ha0.symm
private theorem g_a1_s {r} {st : Stage3State} (h : CallerAgrees r st.regs) : readReg3 st 11#5 = r.a1 := h.ha1.symm
private theorem g_a2_s {r} {st : Stage3State} (h : CallerAgrees r st.regs) : readReg3 st 12#5 = r.a2 := h.ha2.symm
private theorem g_a3_s {r} {st : Stage3State} (h : CallerAgrees r st.regs) : readReg3 st 13#5 = r.a3 := h.ha3.symm
private theorem g_a4_s {r} {st : Stage3State} (h : CallerAgrees r st.regs) : readReg3 st 14#5 = r.a4 := h.ha4.symm

private theorem regSetP_callee_frame (regs : BitVec 5 → BitVec 64) (rd : BitVec 5) (v : BitVec 64)
    (hrd0 : (rd == 0#5) = false) (hrdCs : isCalleeSavedReg rd = false)
    (k : BitVec 5) (hk : isCalleeSavedReg k = true) :
    regGetP (regSetP regs rd v) k = regGetP regs k := by
  unfold regGetP regSetP
  by_cases hk0 : (k == 0#5) = true
  · simp [hk0]
  · simp only [hk0, hrd0, Bool.false_eq_true, ↓reduceIte]
    have hne : (k == rd) = false := by
      cases hkr : (k == rd)
      · rfl
      · have heq := beq_iff_eq.mp hkr; subst heq; rw [hrdCs] at hk; cases hk
    simp [hne]

private def SimWrite (rd : BitVec 5) (v : BitVec 64) (r r' : CallerRegs) : Prop :=
  ∀ regs, CallerAgrees r regs →
    CallerAgrees r' (regSetP regs rd v) ∧
    ∀ k, isCalleeSavedReg k = true → regGetP (regSetP regs rd v) k = regGetP regs k

private theorem sw_t0 {r : CallerRegs} (v : BitVec 64) : SimWrite 5#5 v r { r with t0 := v } := fun regs h =>
  ⟨⟨rfl, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetP_callee_frame regs 5#5 v (by decide) (by decide)⟩
private theorem sw_t1 {r : CallerRegs} (v : BitVec 64) : SimWrite 6#5 v r { r with t1 := v } := fun regs h =>
  ⟨⟨h.ht0, rfl, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetP_callee_frame regs 6#5 v (by decide) (by decide)⟩
private theorem sw_t2 {r : CallerRegs} (v : BitVec 64) : SimWrite 7#5 v r { r with t2 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, rfl, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetP_callee_frame regs 7#5 v (by decide) (by decide)⟩
private theorem sw_a0 {r : CallerRegs} (v : BitVec 64) : SimWrite 10#5 v r { r with a0 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, rfl, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetP_callee_frame regs 10#5 v (by decide) (by decide)⟩
private theorem sw_a1 {r : CallerRegs} (v : BitVec 64) : SimWrite 11#5 v r { r with a1 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, rfl, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetP_callee_frame regs 11#5 v (by decide) (by decide)⟩
private theorem sw_a2 {r : CallerRegs} (v : BitVec 64) : SimWrite 12#5 v r { r with a2 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, rfl, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetP_callee_frame regs 12#5 v (by decide) (by decide)⟩
private theorem sw_a3 {r : CallerRegs} (v : BitVec 64) : SimWrite 13#5 v r { r with a3 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, rfl, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetP_callee_frame regs 13#5 v (by decide) (by decide)⟩
private theorem sw_a4 {r : CallerRegs} (v : BitVec 64) : SimWrite 14#5 v r { r with a4 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, rfl, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetP_callee_frame regs 14#5 v (by decide) (by decide)⟩
private theorem sw_a5 {r : CallerRegs} (v : BitVec 64) : SimWrite 15#5 v r { r with a5 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, rfl, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetP_callee_frame regs 15#5 v (by decide) (by decide)⟩
private theorem sw_a6 {r : CallerRegs} (v : BitVec 64) : SimWrite 16#5 v r { r with a6 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, rfl, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetP_callee_frame regs 16#5 v (by decide) (by decide)⟩
private theorem sw_a7 {r : CallerRegs} (v : BitVec 64) : SimWrite 17#5 v r { r with a7 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, rfl, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetP_callee_frame regs 17#5 v (by decide) (by decide)⟩
private theorem sw_t3 {r : CallerRegs} (v : BitVec 64) : SimWrite 28#5 v r { r with t3 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, rfl, h.ht4, h.ht5, h.ht6⟩,
   regSetP_callee_frame regs 28#5 v (by decide) (by decide)⟩
private theorem sw_t4 {r : CallerRegs} (v : BitVec 64) : SimWrite 29#5 v r { r with t4 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, rfl, h.ht5, h.ht6⟩,
   regSetP_callee_frame regs 29#5 v (by decide) (by decide)⟩
private theorem sw_t5 {r : CallerRegs} (v : BitVec 64) : SimWrite 30#5 v r { r with t5 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, rfl, h.ht6⟩,
   regSetP_callee_frame regs 30#5 v (by decide) (by decide)⟩
private theorem sw_t6 {r : CallerRegs} (v : BitVec 64) : SimWrite 31#5 v r { r with t6 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, rfl⟩,
   regSetP_callee_frame regs 31#5 v (by decide) (by decide)⟩

private def SimStep (ins : Stage3Instr) (r r' : CallerRegs) : Prop :=
  ∀ (st : Stage3State), CallerAgrees r st.regs →
    ∃ rd v, evalCtAluStep st ins = some (rd, v) ∧
      CallerAgrees r' (regSetP st.regs rd v) ∧
      ∀ k, isCalleeSavedReg k = true → regGetP (regSetP st.regs rd v) k = regGetP st.regs k

private theorem sim_mul {rd rs1 rs2 : BitVec 5} {r r' : CallerRegs} {v1 v2 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetP regs rs1 = v1)
    (h2 : ∀ regs, CallerAgrees r regs → regGetP regs rs2 = v2)
    (hw : SimWrite rd (v1 * v2) r r') : SimStep (.mul rd rs1 rs2) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  have e2 : readReg3 st rs2 = v2 := h2 st.regs hAg
  rw [e1, e2]; exact hw st.regs hAg

private theorem sim_lui {rd : BitVec 5} {imm20 : BitVec 20} {r r' : CallerRegs}
    (hw : SimWrite rd ((imm20 ++ 0#12).signExtend 64) r r') :
    SimStep (.base (.lui rd imm20)) r r' := fun st hAg => ⟨rd, _, rfl, hw st.regs hAg⟩

private theorem sim_addi {rd rs1 : BitVec 5} {imm12 : BitVec 12} {r r' : CallerRegs} {v1 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetP regs rs1 = v1)
    (hw : SimWrite rd (v1 + imm12.signExtend 64) r r') :
    SimStep (.base (.addi rd rs1 imm12)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  rw [e1]; exact hw st.regs hAg

private theorem sim_xori {rd rs1 : BitVec 5} {imm12 : BitVec 12} {r r' : CallerRegs} {v1 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetP regs rs1 = v1)
    (hw : SimWrite rd (v1 ^^^ imm12.signExtend 64) r r') :
    SimStep (.base (.xori rd rs1 imm12)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  rw [e1]; exact hw st.regs hAg

private theorem sim_slli {rd rs1 : BitVec 5} {shamt : BitVec 6} {r r' : CallerRegs} {v1 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetP regs rs1 = v1)
    (hw : SimWrite rd (v1 <<< shamt.toNat) r r') :
    SimStep (.base (.slli rd rs1 shamt)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  rw [e1]; exact hw st.regs hAg

private theorem sim_srli {rd rs1 : BitVec 5} {shamt : BitVec 6} {r r' : CallerRegs} {v1 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetP regs rs1 = v1)
    (hw : SimWrite rd (v1 >>> shamt.toNat) r r') :
    SimStep (.base (.srli rd rs1 shamt)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  rw [e1]; exact hw st.regs hAg

private theorem sim_srai {rd rs1 : BitVec 5} {shamt : BitVec 6} {r r' : CallerRegs} {v1 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetP regs rs1 = v1)
    (hw : SimWrite rd (BitVec.sshiftRight v1 shamt.toNat) r r') :
    SimStep (.base (.srai rd rs1 shamt)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  rw [e1]; exact hw st.regs hAg

private theorem sim_add {rd rs1 rs2 : BitVec 5} {r r' : CallerRegs} {v1 v2 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetP regs rs1 = v1)
    (h2 : ∀ regs, CallerAgrees r regs → regGetP regs rs2 = v2)
    (hw : SimWrite rd (v1 + v2) r r') : SimStep (.base (.add rd rs1 rs2)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  have e2 : readReg3 st rs2 = v2 := h2 st.regs hAg
  rw [e1, e2]; exact hw st.regs hAg

private theorem sim_sub {rd rs1 rs2 : BitVec 5} {r r' : CallerRegs} {v1 v2 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetP regs rs1 = v1)
    (h2 : ∀ regs, CallerAgrees r regs → regGetP regs rs2 = v2)
    (hw : SimWrite rd (v1 - v2) r r') : SimStep (.base (.sub rd rs1 rs2)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  have e2 : readReg3 st rs2 = v2 := h2 st.regs hAg
  rw [e1, e2]; exact hw st.regs hAg

private theorem sim_xor {rd rs1 rs2 : BitVec 5} {r r' : CallerRegs} {v1 v2 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetP regs rs1 = v1)
    (h2 : ∀ regs, CallerAgrees r regs → regGetP regs rs2 = v2)
    (hw : SimWrite rd (v1 ^^^ v2) r r') : SimStep (.base (.xor rd rs1 rs2)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  have e2 : readReg3 st rs2 = v2 := h2 st.regs hAg
  rw [e1, e2]; exact hw st.regs hAg

private theorem sim_or {rd rs1 rs2 : BitVec 5} {r r' : CallerRegs} {v1 v2 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetP regs rs1 = v1)
    (h2 : ∀ regs, CallerAgrees r regs → regGetP regs rs2 = v2)
    (hw : SimWrite rd (v1 ||| v2) r r') : SimStep (.base (.or rd rs1 rs2)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  have e2 : readReg3 st rs2 = v2 := h2 st.regs hAg
  rw [e1, e2]; exact hw st.regs hAg

private theorem sim_and {rd rs1 rs2 : BitVec 5} {r r' : CallerRegs} {v1 v2 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetP regs rs1 = v1)
    (h2 : ∀ regs, CallerAgrees r regs → regGetP regs rs2 = v2)
    (hw : SimWrite rd (v1 &&& v2) r r') : SimStep (.base (.and rd rs1 rs2)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  have e2 : readReg3 st rs2 = v2 := h2 st.regs hAg
  rw [e1, e2]; exact hw st.regs hAg

private def SimBlock : List Stage3Instr → CallerRegs → CallerRegs → Prop
  | [], r0, r1 => r0 = r1
  | ins :: rest, r0, r2 => ∃ r1, SimStep ins r0 r1 ∧ SimBlock rest r1 r2

private theorem simBlock_nil {r : CallerRegs} : SimBlock [] r r := rfl

private theorem simBlock_cons {ins : Stage3Instr} {rest : List Stage3Instr} {r0 r1 r2 : CallerRegs}
    (h1 : SimStep ins r0 r1) (h2 : SimBlock rest r1 r2) : SimBlock (ins :: rest) r0 r2 :=
  ⟨r1, h1, h2⟩

local infixr:67 " ;; " => simBlock_cons

private theorem simBlock_append {xs ys : List Stage3Instr} {r0 r1 r2 : CallerRegs}
    (h1 : SimBlock xs r0 r1) (h2 : SimBlock ys r1 r2) : SimBlock (xs ++ ys) r0 r2 := by
  induction xs generalizing r0 with
  | nil => subst h1; exact h2
  | cons x rest ih =>
    rcases h1 with ⟨rm, hStep, hRest⟩
    exact ⟨rm, hStep, ih hRest⟩

private theorem dec_retP : decodeStage3 0x00008067#32 = .base (.jalr 0#5 1#5 0#12) := by decide

private theorem ite_false_p {α : Sort u} {b : Bool} {a c : α} (h : b = false) :
    (if b = true then a else c) = c := by rw [h]; rfl

private theorem ite_not_true_p {α : Sort u} {b : Bool} {a c : α} (h : b = true) :
    (if (!b) = true then a else c) = c := by rw [h]; rfl

private def setPcP (st : Stage3State) (pc : BitVec 64) : Stage3State := { st with pc := pc }

private theorem stepStage3_retP (st : Stage3State)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hPmp : st.pmpcfg0 = 0#64) (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hRa : readReg3 st 1#5 = RustcValidation.RET_ADDR)
    (hW : readU32 st.mem st.pc = 0x00008067#32) :
    stepStage3 st = setPcP { st with mcycle := st.mcycle + 1 } RustcValidation.RET_ADDR := by
  have ⟨hb, ht, hd⟩ := stepStage3_fetch_mmode_pmpOff st hPriv hLo hHi hPmp
  have hc : (st.halted || st.trapped) = false := by simp [hH, hT]
  have hW' : readU32 ({ st with mcycle := st.mcycle + 1 }).mem st.pc = 0x00008067#32 := hW
  have hReg : (readReg3 ({ st with mcycle := st.mcycle + 1 }) 1#5 + (0#12).signExtend 64) &&& (~~~1#64) =
      RustcValidation.RET_ADDR := by
    change (readReg3 st 1#5 + (0#12).signExtend 64) &&& (~~~1#64) = RustcValidation.RET_ADDR
    rw [hRa]; decide
  clear hPriv hH hT hPmp hLo hHi hRa hW
  unfold stepStage3
  rw [ite_false_p hc, hb]
  generalize ({ st with mcycle := st.mcycle + 1 } : Stage3State) = stf at ht hd hW' hReg ⊢
  dsimp only
  rw [ht]
  dsimp only
  rw [ite_not_true_p hd, hW', dec_retP]
  dsimp only [writeReg3]
  rw [hReg]; rfl

private theorem bv64_add4_step (pc : BitVec 64) (hHi : pc.toNat + 4 < 0x80000F00) :
    (pc + 4#64).toNat = pc.toNat + 4 := by
  rw [BitVec.toNat_add, show (4#64).toNat = 4 from rfl, Nat.mod_eq_of_lt (Nat.lt_trans hHi (by decide))]

private theorem bv64_add4_shift (pc : BitVec 64) (i : Nat) :
    pc + 4#64 + BitVec.ofNat 64 (4 * i) = pc + BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add, Nat.mul_one, Nat.add_comm 4]

private theorem pc_ne_ret_of_lt (pc : BitVec 64) (hHi : pc.toNat < 0x80000F00) :
    (pc == RustcValidation.RET_ADDR) = false := by
  apply beq_false_of_ne; intro heq
  have h1 := congrArg BitVec.toNat heq
  have h2 : 0x80000F00 ≤ RustcValidation.RET_ADDR.toNat := by decide
  exact Nat.not_lt_of_ge h2 (h1 ▸ hHi)

private theorem execRv64Func_simBlock_ret (body : List (BitVec 32)) (inss : List Stage3Instr)
    (extraFuel : Nat) (r0 r1 : CallerRegs) (regs : BitVec 5 → BitVec 64)
    (hLen : 4 * (body.length + 1) ≤ 0x0E00)
    (hMap : body.map decodeStage3 = inss)
    (hAg0 : CallerAgrees r0 regs)
    (hSim : SimBlock inss r0 r1)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) :
    let init := mkRv64CallState (body ++ [0x00008067#32]) regs
    let st' := execRv64Func (body.length + 1 + extraFuel) init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    CallerAgrees r1 st'.regs ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
    SysFramePreserved init st' := by
  have hLenTot : 4 * (body ++ [0x00008067#32]).length ≤ 4096 := by
    rw [List.length_append]; exact Nat.le_trans hLen (by decide)
  have hLoaded := codeLoadedAt_initStage3Mem (body ++ [0x00008067#32]) [] [] hLenTot
  have hRunBody : ∀ (ws : List (BitVec 32)) (is : List Stage3Instr) (st : Stage3State)
      (ra rb : CallerRegs) (rem : Nat),
      ws.map decodeStage3 = is →
      st.privMode = PRIV_M → st.halted = false → st.trapped = false → st.pmpcfg0 = 0#64 →
      0x80000000 ≤ st.pc.toNat → st.pc.toNat + 4 * ws.length < 0x80000F00 →
      codeLoadedAt st.mem st.pc ws →
      CallerAgrees ra st.regs →
      SimBlock is ra rb →
      ∃ regs',
        execRv64Func (ws.length + rem) st =
          execRv64Func rem { st with mcycle := st.mcycle + ws.length, pc := st.pc + BitVec.ofNat 64 (4 * ws.length), regs := regs' } ∧
        CallerAgrees rb regs' ∧
        ∀ k, isCalleeSavedReg k = true → regGetP regs' k = regGetP st.regs k := by
    intro ws
    induction ws with
    | nil =>
      intro is st ra rb rem hM _ _ _ _ _ _ _ hAg hS
      subst hM; unfold SimBlock at hS; subst hS
      refine ⟨st.regs, ?_, hAg, fun _ _ => rfl⟩
      simp only [List.length_nil, Nat.zero_add, Nat.add_zero, Nat.mul_zero, BitVec.add_zero]
    | cons w rest ih =>
      intro is st ra rb rem hM hP hH hT hPmp hLo hHi hCode hAg hS
      subst hM
      simp only [List.map_cons] at hS
      rcases hS with ⟨rm, hStepSim, hRestSim⟩
      rcases hStepSim st hAg with ⟨rd, v, hEval, hAg1, hFr1⟩
      have hHi4 : st.pc.toNat + 4 < 0x80000F00 := by
        rw [List.length_cons, Nat.mul_add, Nat.mul_one] at hHi
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_left 4 (4 * rest.length)) st.pc.toNat) hHi
      have hHiRom : st.pc.toNat + 4 ≤ 0x80001000 := Nat.le_of_lt (Nat.lt_trans hHi4 (by decide))
      have hNotRet : (st.pc == RustcValidation.RET_ADDR) = false :=
        pc_ne_ret_of_lt st.pc (Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 4)) hHi4)
      have hW0 : readU32 st.mem st.pc = w := by simpa using hCode 0 w rfl
      have hStepEq : stepStage3 st = { st with mcycle := st.mcycle + 1, pc := st.pc + 4#64, regs := regSetP st.regs rd v } := by
        rw [stepStage3_eq_of_evalCtAluStep_pmpAllow st w rd v hP hH hT hLo hHiRom
              (ctMModePmpReady_of_pmpOff st hPmp).1 hW0 hEval]
        unfold writeReg3 regSetP
        by_cases h : rd == 0#5 <;> simp [h]
      have hCodeRest : codeLoadedAt st.mem (st.pc + 4#64) rest := fun i wi hwi => by
        rw [bv64_add4_shift st.pc i]; exact hCode (i + 1) wi hwi
      have hPc1 : (st.pc + 4#64).toNat = st.pc.toNat + 4 := bv64_add4_step st.pc hHi4
      have hLo1 : 0x80000000 ≤ (st.pc + 4#64).toNat := by rw [hPc1]; exact Nat.le_trans hLo (Nat.le_add_right _ 4)
      have hHi1 : (st.pc + 4#64).toNat + 4 * rest.length < 0x80000F00 := by
        rw [hPc1, Nat.add_assoc, Nat.add_comm 4]
        simpa only [List.length_cons, Nat.mul_add, Nat.mul_one] using hHi
      rcases ih (rest.map decodeStage3)
          { st with mcycle := st.mcycle + 1, pc := st.pc + 4#64, regs := regSetP st.regs rd v }
          rm rb rem rfl hP hH hT hPmp hLo1 hHi1 hCodeRest hAg1 hRestSim with ⟨regs2, hExec2, hAg2, hFr2⟩
      refine ⟨regs2, ?_, hAg2, fun k hk => (hFr2 k hk).trans (hFr1 k hk)⟩
      have hStepLen : (w :: rest).length + rem = (rest.length + rem) + 1 := by
        rw [List.length_cons, Nat.add_right_comm]
      rw [hStepLen]; conv => lhs; unfold execRv64Func
      simp only [hNotRet, Bool.false_eq_true, ↓reduceIte, hStepEq]
      rw [hExec2]
      have hpcEq : st.pc + 4#64 + BitVec.ofNat 64 (4 * rest.length) = st.pc + BitVec.ofNat 64 (4 * (w :: rest).length) := by
        rw [List.length_cons]; exact bv64_add4_shift st.pc rest.length
      have hcycEq : st.mcycle + 1 + rest.length = st.mcycle + (w :: rest).length := by
        rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
      change execRv64Func rem { st with mcycle := st.mcycle + 1 + rest.length, pc := st.pc + 4#64 + BitVec.ofNat 64 (4 * rest.length), regs := regs2 } = _
      rw [hpcEq, hcycEq]
  have hCodeBody : codeLoadedAt (initStage3Mem (body ++ [0x00008067#32]) [] []) MROM_BASE body := by
    intro i w hw
    have hi : i < body.length := by
      cases h : body[i]? with
      | none => rw [h] at hw; cases hw
      | some _ => exact Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at h; cases h)
    exact hLoaded i w (by rw [List.getElem?_append_left hi]; exact hw)
  have hLenBody : 4 * body.length + 4 ≤ 0x0E00 := by simpa only [Nat.mul_add, Nat.mul_one] using hLen
  have hInitHiNat : 0x80000000 + 4 * body.length < 0x80000F00 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ 4) hLenBody) 0x80000000) (by decide)
  have hInitHi : MROM_BASE.toNat + 4 * body.length < 0x80000F00 := by
    rw [show MROM_BASE.toNat = 0x80000000 from rfl]; exact hInitHiNat
  let init := mkRv64CallState (body ++ [0x00008067#32]) regs
  rcases hRunBody body inss init r0 r1 (1 + extraFuel)
    hMap rfl rfl rfl rfl (Nat.le_refl _) hInitHi hCodeBody hAg0 hSim with ⟨regs', hExecBody, hAg', hFr⟩
  have hFuelEq : body.length + 1 + extraFuel = body.length + (1 + extraFuel) := Nat.add_assoc _ _ _
  dsimp only
  rw [hFuelEq, hExecBody]
  let stMid : Stage3State :=
    { init with pc := MROM_BASE + BitVec.ofNat 64 (4 * body.length), regs := regs', mcycle := 0 + body.length }
  have hPcMidNat : stMid.pc.toNat = 0x80000000 + 4 * body.length := by
    change (MROM_BASE + BitVec.ofNat 64 (4 * body.length)).toNat = _
    have h4b : 4 * body.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) hLenBody) (by decide)
    rw [BitVec.toNat_add, show MROM_BASE.toNat = 0x80000000 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4b,
        Nat.mod_eq_of_lt (Nat.lt_trans hInitHiNat (by decide))]
  have hNotRetMid : (stMid.pc == RustcValidation.RET_ADDR) = false :=
    pc_ne_ret_of_lt stMid.pc (by rw [hPcMidNat]; exact hInitHiNat)
  have hRetWord : readU32 stMid.mem stMid.pc = 0x00008067#32 := hLoaded body.length 0x00008067#32 (by simp)
  have hMidLo : 0x80000000 ≤ stMid.pc.toNat := by rw [hPcMidNat]; exact Nat.le_add_right _ _
  have hMidHi : stMid.pc.toNat + 4 ≤ 0x80001000 := by
    rw [hPcMidNat, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hLenBody 0x80000000) (by decide)
  have hRaMid : readReg3 stMid 1#5 = RustcValidation.RET_ADDR := by
    change regGetP regs' 1#5 = RustcValidation.RET_ADDR; rw [hFr 1#5 (by decide)]; exact hRa
  have hRetStep := stepStage3_retP stMid rfl rfl rfl rfl hMidLo hMidHi hRaMid hRetWord
  have hStep1 : 1 + extraFuel = extraFuel + 1 := Nat.add_comm 1 extraFuel
  change let st' := execRv64Func (1 + extraFuel) stMid
         st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
         CallerAgrees r1 st'.regs ∧
         st'.mem = init.mem ∧
         (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
         SysFramePreserved init st'
  dsimp only
  rw [hStep1]; unfold execRv64Func
  simp only [hNotRetMid, Bool.false_eq_true, ↓reduceIte, hRetStep]
  rw [execRv64Func_at_ret extraFuel _ rfl]
  exact ⟨rfl, rfl, rfl, hAg', rfl, fun r hr => hFr r hr, rfl, rfl, rfl, rfl, rfl⟩

/-! #### Decode-Factored Zero-Bloat CT Checkers -/

private def isStraightLineCtAluDec (ins : Stage3Instr) : Bool :=
  match ins with
  | .mul _ _ _ | .mulhu _ _ _
  | .base (.lui _ _) | .base (.auipc _ _)
  | .base (.addi _ _ _) | .base (.slti _ _ _) | .base (.sltiu _ _ _)
  | .base (.xori _ _ _) | .base (.ori _ _ _) | .base (.andi _ _ _)
  | .base (.slli _ _ _) | .base (.srli _ _ _) | .base (.srai _ _ _)
  | .base (.add _ _ _) | .base (.sub _ _ _) | .base (.sll _ _ _)
  | .base (.slt _ _ _) | .base (.sltu _ _ _) | .base (.xor _ _ _)
  | .base (.srl _ _ _) | .base (.sra _ _ _) | .base (.or _ _ _) | .base (.and _ _ _)
  | .addiw _ _ _ | .slliw _ _ _ | .srliw _ _ _ | .sraiw _ _ _
  | .addw _ _ _ | .subw _ _ _ | .sllw _ _ _ | .srlw _ _ _ | .sraw _ _ _ => true
  | _ => false

private def isStraightLineCtStepDec (ins : Stage3Instr) : Bool :=
  isStraightLineCtAluDec ins ||
  match ins with
  | .base (.ld _ _ _) => true
  | _ => false

private def checkInstrCtDec (m : TaintMask) (ins : Stage3Instr) : Option TaintMask :=
  match ins with
  | .base (.lui rd _) | .base (.auipc rd _) | .base (.jal rd _) =>
    some (setRegTaint m rd false)
  | .base (.jalr rd rs1 _) =>
    if isSecretReg m rs1 then none else some (setRegTaint m rd false)
  | .base (.beq rs1 rs2 _)  | .base (.bne rs1 rs2 _)
  | .base (.blt rs1 rs2 _)  | .base (.bge rs1 rs2 _)
  | .base (.bltu rs1 rs2 _) | .base (.bgeu rs1 rs2 _) =>
    if isSecretReg m rs1 || isSecretReg m rs2 then none else some m
  | .base (.lb rd rs1 _)  | .base (.lbu rd rs1 _)
  | .base (.lh rd rs1 _)  | .base (.lhu rd rs1 _)
  | .base (.lw rd rs1 _)  | .base (.lwu rd rs1 _)
  | .base (.ld rd rs1 _) =>
    if isSecretReg m rs1 then none else some (setRegTaint m rd true)
  | .base (.sb rs1 _ _) | .base (.sh rs1 _ _)
  | .base (.sw rs1 _ _) | .base (.sd rs1 _ _) =>
    if isSecretReg m rs1 then none else some m
  | .base (.addi rd rs1 _) | .base (.slti rd rs1 _) | .base (.sltiu rd rs1 _)
  | .base (.xori rd rs1 _) | .base (.ori rd rs1 _)  | .base (.andi rd rs1 _)
  | .base (.slli rd rs1 _) | .base (.srli rd rs1 _) | .base (.srai rd rs1 _)
  | .addiw rd rs1 _ | .slliw rd rs1 _ | .srliw rd rs1 _ | .sraiw rd rs1 _ =>
    some (setRegTaint m rd (isSecretReg m rs1))
  | .mul rd rs1 rs2 | .mulhu rd rs1 rs2
  | .base (.add rd rs1 rs2)  | .base (.sub rd rs1 rs2)  | .base (.sll rd rs1 rs2)
  | .base (.slt rd rs1 rs2)  | .base (.sltu rd rs1 rs2) | .base (.xor rd rs1 rs2)
  | .base (.srl rd rs1 rs2)  | .base (.sra rd rs1 rs2)  | .base (.or rd rs1 rs2)
  | .base (.and rd rs1 rs2)
  | .addw rd rs1 rs2 | .subw rd rs1 rs2 | .sllw rd rs1 rs2 | .srlw rd rs1 rs2 | .sraw rd rs1 rs2 =>
    some (setRegTaint m rd (isSecretReg m rs1 || isSecretReg m rs2))
  | .divu rd rs1 rs2 | .remu rd rs1 rs2 =>
    if isSecretReg m rs1 || isSecretReg m rs2 then none else some (setRegTaint m rd false)
  | _ => none

private def checkBlockCtDec : List Stage3Instr → TaintMask → Option TaintMask
  | [], m => some m
  | [ins], m => checkInstrCtDec m ins
  | ins :: ins2 :: rest, m =>
    if isStraightLineCtStepDec ins then
      match checkInstrCtDec m ins with
      | none => none
      | some m' => checkBlockCtDec (ins2 :: rest) m'
    else none

private def checkBlockCtPrefix : List Stage3Instr → TaintMask → Option TaintMask
  | [], m => some m
  | ins :: rest, m =>
    if isStraightLineCtStepDec ins then
      match checkInstrCtDec m ins with
      | none => none
      | some m' => checkBlockCtPrefix rest m'
    else none

private theorem all_straightLineCtAlu_eq_dec (ws : List (BitVec 32)) :
    ws.all isStraightLineCtAlu = (ws.map decodeStage3).all isStraightLineCtAluDec := by
  induction ws with
  | nil => rfl
  | cons w rest ih => simp only [List.all_cons, List.map_cons, ih]; rfl

private theorem checkBlockCtPrefix_append (xs ys : List Stage3Instr) :
    ∀ m, checkBlockCtPrefix (xs ++ ys) m =
      match checkBlockCtPrefix xs m with
      | none => none
      | some m' => checkBlockCtPrefix ys m' := by
  induction xs with
  | nil => intro m; rfl
  | cons x rest ih =>
    intro m
    simp only [List.cons_append]
    rw [checkBlockCtPrefix, checkBlockCtPrefix]
    cases isStraightLineCtStepDec x
    · rfl
    · simp only [↓reduceIte]
      cases checkInstrCtDec m x
      · rfl
      · dsimp only; exact ih _

private theorem checkBlockCtDec_append_singleton (xs : List Stage3Instr) (last : Stage3Instr) :
    ∀ m, checkBlockCtDec (xs ++ [last]) m =
      match checkBlockCtPrefix xs m with
      | none => none
      | some m' => checkInstrCtDec m' last := by
  induction xs with
  | nil => intro m; rfl
  | cons x rest ih =>
    intro m
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append]
      unfold checkBlockCtDec checkBlockCtPrefix
      cases isStraightLineCtStepDec x
      · rfl
      · simp only [↓reduceIte]; cases checkInstrCtDec m x <;> rfl
    | cons x2 rest2 =>
      simp only [List.cons_append]
      unfold checkBlockCtDec checkBlockCtPrefix
      cases isStraightLineCtStepDec x
      · rfl
      · simp only [↓reduceIte]
        cases checkInstrCtDec m x
        · rfl
        · simpa only [List.cons_append] using ih _

private theorem checkBlockCt_eq_dec (ws : List (BitVec 32)) :
    ∀ m, checkBlockCt ws m = checkBlockCtDec (ws.map decodeStage3) m := by
  induction ws with
  | nil => intro m; rfl
  | cons w rest ih =>
    intro m
    cases rest with
    | nil => rfl
    | cons w2 rest2 =>
      simp only [List.map_cons]
      unfold checkBlockCt checkBlockCtDec
      have hStep : isStraightLineCtStep w = isStraightLineCtStepDec (decodeStage3 w) := rfl
      have hIns : checkInstrCt m w = checkInstrCtDec m (decodeStage3 w) := rfl
      rw [hStep, hIns]
      cases isStraightLineCtStepDec (decodeStage3 w)
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        cases checkInstrCtDec m (decodeStage3 w)
        · rfl
        · exact ih _

-- Shared low-level BitVec 64 helpers
private theorem bv64_add_zero_imm (x : BitVec 64) : x + (0#12).signExtend 64 = x := by
  rw [show (0#12).signExtend 64 = 0#64 by decide, BitVec.add_zero]

private theorem bv64_xor_allOnes_imm (x : BitVec 64) : x ^^^ (-1#12).signExtend 64 = ~~~x := by
  rw [show (-1#12).signExtend 64 = BitVec.allOnes 64 by decide, BitVec.xor_allOnes]

private theorem bv64_sext16_via_shift (x : BitVec 64) :
    BitVec.sshiftRight (x <<< 48) 48 = (x.extractLsb' 0 16).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend]
  have hNotGe : ¬ (64 ≤ i) := by omega
  simp only [hi, hNotGe, decide_true, decide_false, Bool.not_false, Bool.true_and]
  by_cases hi16 : i < 16
  · have hlt64 : 48 + i < 64 := by omega
    simp only [hlt64, hi16, ↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
    have hnotlt48 : ¬ (48 + i < 48) := by omega
    have hsub : 48 + i - 48 = i := by omega
    simp [hnotlt48, hsub]
  · have hge64 : ¬ (48 + i < 64) := by omega
    simp only [hge64, hi16, ↓reduceIte]
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
    simp

private theorem bv64_toInt_add_no_ovf (x y : BitVec 64)
    (hLo : -(2 ^ 63 : Int) ≤ x.toInt + y.toInt) (hHi : x.toInt + y.toInt < 2 ^ 63) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_toInt_sub_no_ovf (x y : BitVec 64)
    (hLo : -(2 ^ 63 : Int) ≤ x.toInt - y.toInt) (hHi : x.toInt - y.toInt < 2 ^ 63) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_toInt_mul_no_ovf (x y : BitVec 64)
    (hLo : -(2 ^ 63 : Int) ≤ x.toInt * y.toInt) (hHi : x.toInt * y.toInt < 2 ^ 63) :
    (x * y).toInt = x.toInt * y.toInt := by
  rw [BitVec.toInt_mul, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_sext16_toInt_bounds_and_mod (x : BitVec 64) :
    let u := (x.extractLsb' 0 16).signExtend 64
    (-32768 ≤ u.toInt ∧ u.toInt ≤ 32767) ∧ u.toInt % 65536 = x.toInt % 65536 := by
  dsimp only
  have hSe : ((x.extractLsb' 0 16).signExtend 64).toInt = (x.extractLsb' 0 16).toInt :=
    BitVec.toInt_signExtend_of_le (by decide)
  rw [hSe]
  have hLo : -32768 ≤ (x.extractLsb' 0 16).toInt := by
    have h := (x.extractLsb' 0 16).le_toInt
    change -(2 ^ (16 - 1) : Int) ≤ _ at h
    omega
  have hHi : (x.extractLsb' 0 16).toInt ≤ 32767 := by
    have h := (x.extractLsb' 0 16).toInt_lt
    change _ < (2 ^ (16 - 1) : Int) at h
    omega
  refine ⟨⟨hLo, hHi⟩, ?_⟩
  have hModNat : (x.extractLsb' 0 16).toNat = x.toNat % 65536 := by
    simp [BitVec.extractLsb']
  have h16 : (x.extractLsb' 0 16).toInt % 65536 = ((x.extractLsb' 0 16).toNat : Int) % 65536 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have h64 : x.toInt % 65536 = (x.toNat : Int) % 65536 := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [h16, h64, hModNat]
  omega

private theorem bv64_sext16_id_of_bounds (x : BitVec 64)
    (hLo : -32768 ≤ x.toInt) (hHi : x.toInt ≤ 32767) :
    BitVec.sshiftRight (x <<< 48) 48 = x := by
  rw [bv64_sext16_via_shift]
  apply BitVec.eq_of_toInt_eq
  have h := bv64_sext16_toInt_bounds_and_mod x
  dsimp only at h
  omega

private theorem int_shiftRight_eq_ediv (x : Int) (k : Nat) : x >>> k = x / (2 ^ k : Int) := by
  cases x with
  | ofNat m =>
    change Int.ofNat (m >>> k) = Int.ofNat m / Int.ofNat (2 ^ k)
    rw [Nat.shiftRight_eq_div_pow]; rfl
  | negSucc m =>
    change Int.negSucc (m >>> k) = Int.negSucc m / Int.ofNat (2 ^ k)
    rw [Nat.shiftRight_eq_div_pow]
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos k))
    rw [hd]; rfl

/-! ### Section 2: NIST FIPS 203 `ML-KEM` Montgomery Reduction (`14 → 9` insns, `-35.7%`) -/

/-- NIST FIPS 203 ML-KEM prime modulus $q = 3329$ and Montgomery constant $\text{QINV} = 3327$
    ($q \cdot 3327 = 169 \cdot 2^{16} - 1 \equiv -1 \pmod{2^{16}}$). -/
def MLKEM_Q    : Int := 3329
def MLKEM_QINV : Int := 3327
def MLKEM_Q_BV    : BitVec 64 := 3329#64
def MLKEM_QINV_BV : BitVec 64 := 3327#64

/-- Pure BitVec 64 specification of FIPS 203 ML-KEM Montgomery reduction. -/
def mlkemMontSpec (a : BitVec 64) : BitVec 64 :=
  let u := BitVec.sshiftRight ((a * MLKEM_QINV_BV) <<< 48) 48
  BitVec.sshiftRight (a + u * MLKEM_Q_BV) 16

/-- Caller precondition for FIPS 203 ML-KEM Montgomery reduction (`a ∈ [-q*2^15 + 1, q*2^15]`). -/
def MlkemMontPre (regs : BitVec 5 → BitVec 64) : Prop :=
  regs 1#5 = RustcValidation.RET_ADDR ∧
  -(MLKEM_Q * 32768) + 1 ≤ (regs 10#5).toInt ∧
  (regs 10#5).toInt ≤ MLKEM_Q * 32768

def MLKEM_MONT_SECRET_MASK : TaintMask := taintMaskOf [10#5]

/-- Short RV64IM ML-KEM Montgomery reduction (9 insns / 36 B, 3 regs `a0..a2`), see `mlkemMontShortBv`. -/
def opt_mlkem_mont_words : List (BitVec 32) := [
  0x02351513#32,  -- +00: slli a0, a0, 35
  0x019FE5B7#32,  -- +04: lui a1, 6654
  0x02B505B3#32,  -- +08: mul a1, a0, a1
  0x4195D593#32,  -- +0c: srai a1, a1, 25
  0x00D01637#32,  -- +10: lui a2, 3329
  0x02C585B3#32,  -- +14: mul a1, a1, a2
  0x00B50533#32,  -- +18: add a0, a0, a1
  0x43355513#32,  -- +1c: srai a0, a0, 51
  0x00008067#32   -- +20: ret
]

/-- Baseline RV64IM ML-KEM Montgomery reduction (14 insns / 56 B, 6 regs `a0..a5`). -/
def ref_mlkem_mont_words : List (BitVec 32) := [
  0x000015B7#32,  -- +00: lui a1, 1
  0xCFF58593#32,  -- +04: addi a1, a1, -769
  0x02B50633#32,  -- +08: mul a2, a0, a1
  0x03061613#32,  -- +0c: slli a2, a2, 48
  0x43065613#32,  -- +10: srai a2, a2, 48
  0x000016B7#32,  -- +14: lui a3, 1
  0xD0168693#32,  -- +18: addi a3, a3, -767
  0x02D60733#32,  -- +1c: mul a4, a2, a3
  0x00E507B3#32,  -- +20: add a5, a0, a4
  0x4107D793#32,  -- +24: srai a5, a5, 16
  0x03079793#32,  -- +28: slli a5, a5, 48
  0x4307D793#32,  -- +2c: srai a5, a5, 48
  0x00078513#32,  -- +30: addi a0, a5, 0
  0x00008067#32   -- +34: ret
]

private def opt_mlkem_mont_body : List (BitVec 32) := opt_mlkem_mont_words.take 8
private def ref_mlkem_mont_body : List (BitVec 32) := ref_mlkem_mont_words.take 13
private theorem opt_mlkem_mont_words_eq : opt_mlkem_mont_words = opt_mlkem_mont_body ++ [0x00008067#32] := rfl
private theorem ref_mlkem_mont_words_eq : ref_mlkem_mont_words = ref_mlkem_mont_body ++ [0x00008067#32] := rfl

-- One-time decode lemmas for ML-KEM Montgomery
private theorem dec_ms_00 : decodeStage3 0x02351513#32 = .base (.slli 10#5 10#5 35#6) := by decide
private theorem dec_ms_01 : decodeStage3 0x019FE5B7#32 = .base (.lui 11#5 6654#20) := by decide
private theorem dec_ms_02 : decodeStage3 0x02B505B3#32 = .mul 11#5 10#5 11#5 := by decide
private theorem dec_ms_03 : decodeStage3 0x4195D593#32 = .base (.srai 11#5 11#5 25#6) := by decide
private theorem dec_ms_04 : decodeStage3 0x00D01637#32 = .base (.lui 12#5 3329#20) := by decide
private theorem dec_mb_mul2      : decodeStage3 0x02C585B3#32 = .mul 11#5 11#5 12#5 := by decide
private theorem dec_ms_06 : decodeStage3 0x00B50533#32 = .base (.add 10#5 10#5 11#5) := by decide
private theorem dec_ms_07 : decodeStage3 0x43355513#32 = .base (.srai 10#5 10#5 51#6) := by decide
private theorem dec_mm_lui_a1    : decodeStage3 0x000015B7#32 = .base (.lui 11#5 1#20) := by decide
private theorem dec_mm_addi_q    : decodeStage3 0xD0158593#32 = .base (.addi 11#5 11#5 (-767#12)) := by decide
private theorem dec_mm_slli48    : decodeStage3 0x03061613#32 = .base (.slli 12#5 12#5 48#6) := by decide
private theorem dec_mm_srai48    : decodeStage3 0x43065613#32 = .base (.srai 12#5 12#5 48#6) := by decide
private theorem dec_mm_mul2      : decodeStage3 0x02B60633#32 = .mul 12#5 12#5 11#5 := by decide

private theorem dec_mmr_qinv     : decodeStage3 0xCFF58593#32 = .base (.addi 11#5 11#5 (-769#12)) := by decide
private theorem dec_mmr_mul1     : decodeStage3 0x02B50633#32 = .mul 12#5 10#5 11#5 := by decide
private theorem dec_mmr_lui_a3   : decodeStage3 0x000016B7#32 = .base (.lui 13#5 1#20) := by decide
private theorem dec_mmr_addi_q   : decodeStage3 0xD0168693#32 = .base (.addi 13#5 13#5 (-767#12)) := by decide
private theorem dec_mmr_mul2     : decodeStage3 0x02D60733#32 = .mul 14#5 12#5 13#5 := by decide
private theorem dec_mmr_add5     : decodeStage3 0x00E507B3#32 = .base (.add 15#5 10#5 14#5) := by decide
private theorem dec_mmr_srai16   : decodeStage3 0x4107D793#32 = .base (.srai 15#5 15#5 16#6) := by decide
private theorem dec_mmr_slli48   : decodeStage3 0x03079793#32 = .base (.slli 15#5 15#5 48#6) := by decide
private theorem dec_mmr_srai48   : decodeStage3 0x4307D793#32 = .base (.srai 15#5 15#5 48#6) := by decide
private theorem dec_mmr_mov05    : decodeStage3 0x00078513#32 = .base (.addi 10#5 15#5 0#12) := by decide

private def opt_mlkem_mont_inss : List Stage3Instr := [
  .base (.slli 10#5 10#5 35#6), .base (.lui 11#5 6654#20), .mul 11#5 10#5 11#5,
  .base (.srai 11#5 11#5 25#6), .base (.lui 12#5 3329#20), .mul 11#5 11#5 12#5,
  .base (.add 10#5 10#5 11#5), .base (.srai 10#5 10#5 51#6)
]

private def ref_mlkem_mont_inss : List Stage3Instr := [
  .base (.lui 11#5 1#20), .base (.addi 11#5 11#5 (-769#12)), .mul 12#5 10#5 11#5,
  .base (.slli 12#5 12#5 48#6), .base (.srai 12#5 12#5 48#6),
  .base (.lui 13#5 1#20), .base (.addi 13#5 13#5 (-767#12)), .mul 14#5 12#5 13#5,
  .base (.add 15#5 10#5 14#5), .base (.srai 15#5 15#5 16#6),
  .base (.slli 15#5 15#5 48#6), .base (.srai 15#5 15#5 48#6), .base (.addi 10#5 15#5 0#12)
]

private theorem opt_mlkem_mont_map_decode : opt_mlkem_mont_body.map decodeStage3 = opt_mlkem_mont_inss := by
  simp only [opt_mlkem_mont_body, opt_mlkem_mont_words, opt_mlkem_mont_inss, List.take, List.map_cons, List.map_nil,
    dec_ms_00, dec_ms_01, dec_ms_02, dec_ms_03, dec_ms_04, dec_mb_mul2, dec_ms_06, dec_ms_07]

private theorem ref_mlkem_mont_map_decode : ref_mlkem_mont_body.map decodeStage3 = ref_mlkem_mont_inss := by
  simp only [ref_mlkem_mont_body, ref_mlkem_mont_words, ref_mlkem_mont_inss, List.take, List.map_cons, List.map_nil,
    dec_mm_lui_a1, dec_mmr_qinv, dec_mmr_mul1, dec_mm_slli48, dec_mm_srai48,
    dec_mmr_lui_a3, dec_mmr_addi_q, dec_mmr_mul2, dec_mmr_add5, dec_mmr_srai16,
    dec_mmr_slli48, dec_mmr_srai48, dec_mmr_mov05]

private theorem mlkem_qinv_const_eq : ((1#20 ++ 0#12).signExtend 64) + (-769#12).signExtend 64 = MLKEM_QINV_BV := by decide
private theorem mlkem_q_const_eq    : ((1#20 ++ 0#12).signExtend 64) + (-767#12).signExtend 64 = MLKEM_Q_BV := by decide

/-- **Pure-Kernel FIPS 203 Montgomery Congruence & Tight Bound (`mlkem_montgomery_congruence_and_bound`):**
    For ALL signed inputs $a \in [-q \cdot 2^{15} + 1, q \cdot 2^{15}]$,
    `r = mlkemMontSpec a` satisfies $r \cdot 2^{16} \equiv a \pmod{3329}$ AND strict $-3328 \le r \le 3328$. -/
theorem mlkem_montgomery_congruence_and_bound (a : BitVec 64)
    (hLo : -(MLKEM_Q * 32768) + 1 ≤ a.toInt) (hHi : a.toInt ≤ MLKEM_Q * 32768) :
    let r := mlkemMontSpec a
    (r.toInt * 65536 - a.toInt) % MLKEM_Q = 0 ∧
    -3328 ≤ r.toInt ∧ r.toInt ≤ 3328 := by
  dsimp only [mlkemMontSpec]
  have hQinvI : MLKEM_QINV_BV.toInt = 3327 := by decide
  have hQI    : MLKEM_Q_BV.toInt = 3329 := by decide
  rw [bv64_sext16_via_shift]
  let prod := a * MLKEM_QINV_BV
  let u := (prod.extractLsb' 0 16).signExtend 64
  have hProdI : prod.toInt = a.toInt * 3327 := by
    have h := bv64_toInt_mul_no_ovf a MLKEM_QINV_BV
      (by rw [hQinvI]; unfold MLKEM_Q at hLo hHi; omega)
      (by rw [hQinvI]; unfold MLKEM_Q at hLo hHi; omega)
    rw [hQinvI] at h; exact h
  have ⟨⟨huLo, huHi⟩, huMod⟩ := bv64_sext16_toInt_bounds_and_mod prod
  change -32768 ≤ u.toInt at huLo
  change u.toInt ≤ 32767 at huHi
  change u.toInt % 65536 = prod.toInt % 65536 at huMod
  have huqI : (u * MLKEM_Q_BV).toInt = u.toInt * 3329 := by
    have h := bv64_toInt_mul_no_ovf u MLKEM_Q_BV (by rw [hQI]; omega) (by rw [hQI]; omega)
    rw [hQI] at h; exact h
  have hSumI : (a + u * MLKEM_Q_BV).toInt = a.toInt + u.toInt * 3329 := by
    have h := bv64_toInt_add_no_ovf a (u * MLKEM_Q_BV)
      (by rw [huqI]; unfold MLKEM_Q at hLo hHi; omega)
      (by rw [huqI]; unfold MLKEM_Q at hLo hHi; omega)
    rw [huqI] at h; exact h
  have hDiv65536 : (a.toInt + u.toInt * 3329) % 65536 = 0 := by
    have h1 : (a.toInt + u.toInt * 3329) % 65536 = (a.toInt + (u.toInt % 65536) * 3329) % 65536 := by omega
    rw [h1, huMod, hProdI]
    have h2 : (a.toInt + (a.toInt * 3327 % 65536) * 3329) % 65536 = (a.toInt + a.toInt * 3327 * 3329) % 65536 := by omega
    rw [h2]
    have h3 : a.toInt + a.toInt * 3327 * 3329 = (a.toInt * 169) * 65536 := by omega
    rw [h3]; omega
  have hSra : (BitVec.sshiftRight (a + u * MLKEM_Q_BV) 16).toInt = (a + u * MLKEM_Q_BV).toInt / 65536 := by
    rw [BitVec.toInt_sshiftRight, int_shiftRight_eq_ediv]; rfl
  rw [hSra, hSumI]
  unfold MLKEM_Q at hLo hHi ⊢
  omega

/-- The same reduction on `a * 2^35`: `3327 * 2^13` and `3329 * 2^12` are one `lui` each, and the shift that
    selects the low 16 bits of `a * 3327` leaves them at the right place for the second product. Unlike
    `mlkemMontSpec` it needs `a + u * 3329 < 2^28`, so that nothing is shifted out. -/
private def mlkemMontShortBv (a : BitVec 64) : BitVec 64 :=
  let hi := a <<< 35
  let u := BitVec.sshiftRight (hi * ((6654#20 ++ 0#12).signExtend 64)) 25
  BitVec.sshiftRight (hi + u * ((3329#20 ++ 0#12).signExtend 64)) 51

private theorem mlkemMontShortBv_eq (a : BitVec 64)
    (hLo : -(MLKEM_Q * 32768) + 1 ≤ a.toInt) (hHi : a.toInt ≤ MLKEM_Q * 32768) :
    mlkemMontShortBv a = mlkemMontSpec a := by
  unfold mlkemMontShortBv mlkemMontSpec; dsimp only
  have h1 : (a <<< 35) * ((6654#20 ++ 0#12).signExtend 64) = (a * MLKEM_QINV_BV) <<< 48 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc, BitVec.mul_assoc]
    congr 1
  rw [h1]
  let u := BitVec.sshiftRight ((a * MLKEM_QINV_BV) <<< 48) 48
  have h2 : BitVec.sshiftRight ((a * MLKEM_QINV_BV) <<< 48) 25 = u <<< 23 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [u, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight, hi, decide_true, Bool.true_and,
      Nat.not_le.mpr hi, decide_false, Bool.not_false]
    by_cases h : i < 23
    · have h25 : 25 + i < 64 := by omega
      have h48 : 25 + i < 48 := by omega
      simp only [h, h25, h48, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
    · have hj : ¬ 64 ≤ i - 23 := by omega
      have hs : 48 + (i - 23) = 25 + i := by omega
      simp only [h, hj, hs, decide_false, Bool.not_false, Bool.true_and]
  rw [h2]
  have h3 : (u <<< 23) * ((3329#20 ++ 0#12).signExtend 64) = (u * MLKEM_Q_BV) <<< 35 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc, BitVec.mul_assoc]
    congr 1
  have h4 : a <<< 35 + (u * MLKEM_Q_BV) <<< 35 = (a + u * MLKEM_Q_BV) <<< 35 := by
    simp only [BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_mul]
  rw [h3, h4]
  have hQI : MLKEM_Q_BV.toInt = 3329 := by decide
  have hu : -32768 ≤ u.toInt ∧ u.toInt ≤ 32767 := by
    show -32768 ≤ (BitVec.sshiftRight _ 48).toInt ∧ (BitVec.sshiftRight _ 48).toInt ≤ 32767
    rw [bv64_sext16_via_shift]; exact (bv64_sext16_toInt_bounds_and_mod _).1
  have huq : (u * MLKEM_Q_BV).toInt = u.toInt * 3329 := by
    rw [bv64_toInt_mul_no_ovf _ _ (by rw [hQI]; omega) (by rw [hQI]; omega), hQI]
  unfold MLKEM_Q at hLo hHi
  have hsum : (a + u * MLKEM_Q_BV).toInt = a.toInt + u.toInt * 3329 := by
    rw [bv64_toInt_add_no_ovf _ _ (by rw [huq]; omega) (by rw [huq]; omega), huq]
  show BitVec.sshiftRight ((a + u * MLKEM_Q_BV) <<< 35) 51 = BitVec.sshiftRight (a + u * MLKEM_Q_BV) 16
  generalize a + u * MLKEM_Q_BV = z at hsum
  have h2p : (34359738368#64).toInt = 34359738368 := by decide
  have hz : (z <<< 35).toInt = z.toInt * 34359738368 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 35 = 34359738368#64 by decide,
        bv64_toInt_mul_no_ovf _ _ (by rw [h2p]; omega) (by rw [h2p]; omega), h2p]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_sshiftRight, int_shiftRight_eq_ediv, int_shiftRight_eq_ediv, hz]
  omega

private theorem simBlock_opt_mlkem_mont (r0 : CallerRegs) :
    ∃ r', SimBlock opt_mlkem_mont_inss r0 r' ∧ r'.a0 = mlkemMontShortBv r0.a0 := by
  refine ⟨_,
    sim_slli g_a0 (sw_a0 _) ;; sim_lui (sw_a1 _) ;; sim_mul g_a0 g_a1 (sw_a1 _) ;;
    sim_srai g_a1 (sw_a1 _) ;; sim_lui (sw_a2 _) ;; sim_mul g_a1 g_a2 (sw_a1 _) ;;
    sim_add g_a0 g_a1 (sw_a0 _) ;; sim_srai g_a0 (sw_a0 _) ;; simBlock_nil, rfl⟩

private theorem simBlock_ref_mlkem_mont (r0 : CallerRegs) :
    ∃ r', SimBlock ref_mlkem_mont_inss r0 r' ∧
      r'.a0 = BitVec.sshiftRight ((mlkemMontSpec r0.a0) <<< 48) 48 := by
  refine ⟨_,
    sim_lui (sw_a1 _) ;;
    sim_addi g_a1 (sw_a1 _) ;;
    sim_mul g_a0 g_a1 (sw_a2 _) ;;
    sim_slli g_a2 (sw_a2 _) ;;
    sim_srai g_a2 (sw_a2 _) ;;
    sim_lui (sw_a3 _) ;;
    sim_addi g_a3 (sw_a3 _) ;;
    sim_mul g_a2 g_a3 (sw_a4 _) ;;
    sim_add g_a0 g_a4 (sw_a5 _) ;;
    sim_srai g_a5 (sw_a5 _) ;;
    sim_slli g_a5 (sw_a5 _) ;;
    sim_srai g_a5 (sw_a5 _) ;;
    sim_addi g_a5 (sw_a0 _) ;; simBlock_nil, ?_⟩
  dsimp only [mlkemMontSpec]
  rw [bv64_add_zero_imm, mlkem_qinv_const_eq, mlkem_q_const_eq]; rfl

theorem opt_mlkem_mont_valid_frame (regs : BitVec 5 → BitVec 64) (hPre : MlkemMontPre regs) :
    let init := mkRv64CallState opt_mlkem_mont_words regs
    let st' := execRv64Func 11 init
    let r := readReg3 st' 10#5
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    r = mlkemMontSpec (regs 10#5) ∧
    (r.toInt * 65536 - (regs 10#5).toInt) % MLKEM_Q = 0 ∧
    -3328 ≤ r.toInt ∧ r.toInt ≤ 3328 ∧
    st'.mem = init.mem ∧
    (∀ reg : BitVec 5, isCalleeSavedReg reg = true → readReg3 st' reg = readReg3 init reg) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5, regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5, regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  rcases simBlock_opt_mlkem_mont r0 with ⟨r1, hSim, ha0⟩
  have hEx := execRv64Func_simBlock_ret opt_mlkem_mont_body opt_mlkem_mont_inss 2 r0 r1 regs
    (by decide) opt_mlkem_mont_map_decode (callerRegs_agrees_init regs) hSim hPre.1
  have hFuel : opt_mlkem_mont_body.length + 1 + 2 = 11 := rfl
  rw [hFuel] at hEx
  have ⟨hCong, hBLo, hBHi⟩ := mlkem_montgomery_congruence_and_bound (regs 10#5) hPre.2.1 hPre.2.2
  dsimp only at hEx ⊢
  rw [opt_mlkem_mont_words_eq]
  have hOutEq : readReg3 (execRv64Func 11 (mkRv64CallState (opt_mlkem_mont_body ++ [0x00008067#32]) regs)) 10#5 =
      mlkemMontSpec (regs 10#5) :=
    ((g_a0_s hEx.2.2.2.1).trans ha0).trans (mlkemMontShortBv_eq (regs 10#5) hPre.2.1 hPre.2.2)
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, hOutEq, ?_, ?_, ?_, hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩
  · rw [hOutEq]; exact hCong
  · rw [hOutEq]; exact hBLo
  · rw [hOutEq]; exact hBHi

theorem ref_mlkem_mont_valid_frame (regs : BitVec 5 → BitVec 64) (hPre : MlkemMontPre regs) :
    let init := mkRv64CallState ref_mlkem_mont_words regs
    let st' := execRv64Func 15 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = mlkemMontSpec (regs 10#5) ∧
    st'.mem = init.mem ∧
    (∀ reg : BitVec 5, isCalleeSavedReg reg = true → readReg3 st' reg = readReg3 init reg) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5, regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5, regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  rcases simBlock_ref_mlkem_mont r0 with ⟨r1, hSim, ha0⟩
  have hEx := execRv64Func_simBlock_ret ref_mlkem_mont_body ref_mlkem_mont_inss 1 r0 r1 regs
    (by decide) ref_mlkem_mont_map_decode (callerRegs_agrees_init regs) hSim hPre.1
  have hFuel : ref_mlkem_mont_body.length + 1 + 1 = 15 := rfl
  rw [hFuel] at hEx
  have ⟨_, hBLo, hBHi⟩ := mlkem_montgomery_congruence_and_bound (regs 10#5) hPre.2.1 hPre.2.2
  have hId := bv64_sext16_id_of_bounds (mlkemMontSpec (regs 10#5)) (by omega) (by omega)
  dsimp only at hEx ⊢
  rw [ref_mlkem_mont_words_eq]
  exact ⟨hEx.1, hEx.2.1, hEx.2.2.1, ((g_a0 _ hEx.2.2.2.1).trans ha0).trans hId,
         hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩

private theorem opt_mlkem_mont_body_alu : opt_mlkem_mont_body.all isStraightLineCtAlu = true := by
  rw [all_straightLineCtAlu_eq_dec, opt_mlkem_mont_map_decode]; decide

private theorem opt_mlkem_mont_ct_some :
    checkBlockCt (opt_mlkem_mont_body ++ [0x00008067#32]) MLKEM_MONT_SECRET_MASK =
      some (taintMaskOf [10#5, 11#5]) := by
  rw [checkBlockCt_eq_dec, List.map_append, opt_mlkem_mont_map_decode]
  simp only [List.map_cons, List.map_nil, dec_retP, checkBlockCtDec_append_singleton]; decide

/-- **Universal Locked-PMP `LeafFuncSysCtEquiv` for FIPS 203 ML-KEM Montgomery Reduction (`14 → 9` insns).** -/
theorem mlkem_montgomery_rv64_equiv :
    LeafFuncSysCtEquiv ref_mlkem_mont_words opt_mlkem_mont_words 15 11 10#5
      MLKEM_MONT_SECRET_MASK MlkemMontPre ∧
    opt_mlkem_mont_words.length = 9 ∧ ref_mlkem_mont_words.length = 14 ∧
    opt_mlkem_mont_words.length < ref_mlkem_mont_words.length := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl, rfl, by decide⟩
  · intro regs hPre
    have hA := ref_mlkem_mont_valid_frame regs hPre
    have hB := opt_mlkem_mont_valid_frame regs hPre
    dsimp only at hA hB ⊢
    exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
           hA.2.2.2.1.trans hB.2.2.2.1.symm,
           fun r hr => ⟨hA.2.2.2.2.2.1 r hr, hB.2.2.2.2.2.2.2.2.1 r hr⟩,
           fun a _ => congrFun hA.2.2.2.2.1 a,
           fun a _ => congrFun hB.2.2.2.2.2.2.2.1 a⟩
  · intro regs hPre
    exact ⟨(ref_mlkem_mont_valid_frame regs hPre).2.2.2.2.2.2,
           (opt_mlkem_mont_valid_frame regs hPre).2.2.2.2.2.2.2.2.2⟩
  · rw [opt_mlkem_mont_words_eq]; unfold checkBlockCtOk; rw [opt_mlkem_mont_ct_some]; rfl
  · intro st1 st2 hLow hP hH hT hLo hHi hP1 hP2 hC1 hC2
    rw [opt_mlkem_mont_words_eq] at hHi hC1 hC2 ⊢
    exact (checkLeafCt_trace_sound_pmp opt_mlkem_mont_body 0x00008067#32 0#5 1#5 0#12
      MLKEM_MONT_SECRET_MASK (taintMaskOf [10#5, 11#5])
      st1 st2 hLow hP hH hT hLo hHi hP1 hP2 hC1 hC2
      opt_mlkem_mont_body_alu dec_retP opt_mlkem_mont_ct_some).1

/-! ### Section 3: NIST FIPS 203 `ML-KEM` Barrett Reduction (`15 → 10`) & Cooley–Tukey NTT Butterfly (`18 → 13`) -/

def MLKEM_BARRETT_V_BV : BitVec 64 := 20159#64
def MLKEM_BARRETT_R_BV : BitVec 64 := 0x02000000#64

/-- Pure BitVec 64 specification of FIPS 203 ML-KEM centered Barrett reduction. -/
def mlkemBarrettSpec (a : BitVec 64) : BitVec 64 :=
  let t := BitVec.sshiftRight (a * MLKEM_BARRETT_V_BV + MLKEM_BARRETT_R_BV) 26
  a - t * MLKEM_Q_BV

/-- Caller precondition for FIPS 203 Barrett reduction (`int16_t` input `a ∈ [-32768, 32767]`). -/
def MlkemBarrettPre (regs : BitVec 5 → BitVec 64) : Prop :=
  regs 1#5 = RustcValidation.RET_ADDR ∧
  -32768 ≤ (regs 10#5).toInt ∧ (regs 10#5).toInt ≤ 32767

def MLKEM_BARRETT_SECRET_MASK : TaintMask := taintMaskOf [10#5]

/-- Short RV64IM ML-KEM Barrett reduction (10 insns / 40 B, 4 regs `a0..a3`), see `mlkemBarrettShortBv`. -/
def opt_mlkem_barrett_words : List (BitVec 32) := [
  0x000015B7#32,  -- +00: lui a1, 1
  0xD0158593#32,  -- +04: addi a1, a1, -767
  0x00A50633#32,  -- +08: add a2, a0, a0
  0x00B60633#32,  -- +0c: add a2, a2, a1
  0x4EBED6B7#32,  -- +10: lui a3, 322541
  0x02D60633#32,  -- +14: mul a2, a2, a3
  0x42B65613#32,  -- +18: srai a2, a2, 43
  0x02B60633#32,  -- +1c: mul a2, a2, a1
  0x40C50533#32,  -- +20: sub a0, a0, a2
  0x00008067#32   -- +24: ret
]

/-- Baseline RV64IM ML-KEM Barrett reduction (15 insns / 60 B, 6 regs `a0..a5`). -/
def ref_mlkem_barrett_words : List (BitVec 32) := [
  0x000055B7#32,  -- +00: lui a1, 5
  0xEBF58593#32,  -- +04: addi a1, a1, -321
  0x02B50633#32,  -- +08: mul a2, a0, a1
  0x00100693#32,  -- +0c: addi a3, zero, 1
  0x01969693#32,  -- +10: slli a3, a3, 25
  0x00D60633#32,  -- +14: add a2, a2, a3
  0x41A65613#32,  -- +18: srai a2, a2, 26
  0x00001737#32,  -- +1c: lui a4, 1
  0xD0170713#32,  -- +20: addi a4, a4, -767
  0x02E607B3#32,  -- +24: mul a5, a2, a4
  0x40F507B3#32,  -- +28: sub a5, a0, a5
  0x03079793#32,  -- +2c: slli a5, a5, 48
  0x4307D793#32,  -- +30: srai a5, a5, 48
  0x00078513#32,  -- +34: addi a0, a5, 0
  0x00008067#32   -- +38: ret
]

private def opt_mlkem_barrett_body : List (BitVec 32) := opt_mlkem_barrett_words.take 9
private def ref_mlkem_barrett_body : List (BitVec 32) := ref_mlkem_barrett_words.take 14
private theorem opt_mlkem_barrett_words_eq : opt_mlkem_barrett_words = opt_mlkem_barrett_body ++ [0x00008067#32] := rfl
private theorem ref_mlkem_barrett_words_eq : ref_mlkem_barrett_words = ref_mlkem_barrett_body ++ [0x00008067#32] := rfl

private theorem dec_mb_02 : decodeStage3 0x00A50633#32 = .base (.add 12#5 10#5 10#5) := by decide
private theorem dec_mb_03 : decodeStage3 0x00B60633#32 = .base (.add 12#5 12#5 11#5) := by decide
private theorem dec_mb_04 : decodeStage3 0x4EBED6B7#32 = .base (.lui 13#5 322541#20) := by decide
private theorem dec_mb_05 : decodeStage3 0x02D60633#32 = .mul 12#5 12#5 13#5 := by decide
private theorem dec_mb_06 : decodeStage3 0x42B65613#32 = .base (.srai 12#5 12#5 43#6) := by decide
private theorem dec_mb_08 : decodeStage3 0x40C50533#32 = .base (.sub 10#5 10#5 12#5) := by decide
private theorem dec_mb_lui5      : decodeStage3 0x000055B7#32 = .base (.lui 11#5 5#20) := by decide
private theorem dec_mb_addi_v    : decodeStage3 0xEBF58593#32 = .base (.addi 11#5 11#5 (-321#12)) := by decide
private theorem dec_mb_lui1_a2   : decodeStage3 0x00001637#32 = .base (.lui 12#5 1#20) := by decide
private theorem dec_mb_addi_q_a2 : decodeStage3 0xD0160613#32 = .base (.addi 12#5 12#5 (-767#12)) := by decide

private theorem dec_mbr_addi1    : decodeStage3 0x00100693#32 = .base (.addi 13#5 0#5 1#12) := by decide
private theorem dec_mbr_slli25   : decodeStage3 0x01969693#32 = .base (.slli 13#5 13#5 25#6) := by decide
private theorem dec_mbr_add_r    : decodeStage3 0x00D60633#32 = .base (.add 12#5 12#5 13#5) := by decide
private theorem dec_mbr_srai26   : decodeStage3 0x41A65613#32 = .base (.srai 12#5 12#5 26#6) := by decide
private theorem dec_mbr_lui1_a4  : decodeStage3 0x00001737#32 = .base (.lui 14#5 1#20) := by decide
private theorem dec_mbr_addi_q4  : decodeStage3 0xD0170713#32 = .base (.addi 14#5 14#5 (-767#12)) := by decide
private theorem dec_mbr_mul2     : decodeStage3 0x02E607B3#32 = .mul 15#5 12#5 14#5 := by decide
private theorem dec_mbr_sub5     : decodeStage3 0x40F507B3#32 = .base (.sub 15#5 10#5 15#5) := by decide

private def opt_mlkem_barrett_inss : List Stage3Instr := [
  .base (.lui 11#5 1#20), .base (.addi 11#5 11#5 (-767#12)), .base (.add 12#5 10#5 10#5),
  .base (.add 12#5 12#5 11#5), .base (.lui 13#5 322541#20), .mul 12#5 12#5 13#5,
  .base (.srai 12#5 12#5 43#6), .mul 12#5 12#5 11#5, .base (.sub 10#5 10#5 12#5)
]

private def ref_mlkem_barrett_inss : List Stage3Instr := [
  .base (.lui 11#5 5#20), .base (.addi 11#5 11#5 (-321#12)), .mul 12#5 10#5 11#5,
  .base (.addi 13#5 0#5 1#12), .base (.slli 13#5 13#5 25#6), .base (.add 12#5 12#5 13#5),
  .base (.srai 12#5 12#5 26#6), .base (.lui 14#5 1#20), .base (.addi 14#5 14#5 (-767#12)),
  .mul 15#5 12#5 14#5, .base (.sub 15#5 10#5 15#5),
  .base (.slli 15#5 15#5 48#6), .base (.srai 15#5 15#5 48#6), .base (.addi 10#5 15#5 0#12)
]

private theorem opt_mlkem_barrett_map_decode : opt_mlkem_barrett_body.map decodeStage3 = opt_mlkem_barrett_inss := by
  simp only [opt_mlkem_barrett_body, opt_mlkem_barrett_words, opt_mlkem_barrett_inss, List.take, List.map_cons, List.map_nil,
    dec_mm_lui_a1, dec_mm_addi_q, dec_mb_02, dec_mb_03, dec_mb_04, dec_mb_05, dec_mb_06, dec_mm_mul2,
    dec_mb_08]

private theorem ref_mlkem_barrett_map_decode : ref_mlkem_barrett_body.map decodeStage3 = ref_mlkem_barrett_inss := by
  simp only [ref_mlkem_barrett_body, ref_mlkem_barrett_words, ref_mlkem_barrett_inss, List.take, List.map_cons, List.map_nil,
    dec_mb_lui5, dec_mb_addi_v, dec_mmr_mul1, dec_mbr_addi1, dec_mbr_slli25, dec_mbr_add_r,
    dec_mbr_srai26, dec_mbr_lui1_a4, dec_mbr_addi_q4, dec_mbr_mul2, dec_mbr_sub5,
    dec_mmr_slli48, dec_mmr_srai48, dec_mmr_mov05]

private theorem mlkem_barrett_v_eq  : ((5#20 ++ 0#12).signExtend 64) + (-321#12).signExtend 64 = MLKEM_BARRETT_V_BV := by decide
private theorem mlkem_barrett_r2_eq : (0#64 + (1#12).signExtend 64) <<< (25#6).toNat = MLKEM_BARRETT_R_BV := by decide

/-- **Pure-Kernel FIPS 203 Barrett Congruence & Centered Bound (`mlkem_barrett_congruence_and_bound`):**
    For ALL `int16_t` inputs $a \in [-32768, 32767]$, `r = mlkemBarrettSpec a` satisfies
    $r \equiv a \pmod{3329}$ AND exact centered residue bound $-1664 \le r \le 1664$. -/
theorem mlkem_barrett_congruence_and_bound (a : BitVec 64)
    (hLo : -32768 ≤ a.toInt) (hHi : a.toInt ≤ 32767) :
    let r := mlkemBarrettSpec a
    (r.toInt - a.toInt) % MLKEM_Q = 0 ∧
    -1664 ≤ r.toInt ∧ r.toInt ≤ 1664 := by
  dsimp only [mlkemBarrettSpec]
  have hVI : MLKEM_BARRETT_V_BV.toInt = 20159 := by decide
  have hRI : MLKEM_BARRETT_R_BV.toInt = 33554432 := by decide
  have hQI : MLKEM_Q_BV.toInt = 3329 := by decide
  have hpI : (a * MLKEM_BARRETT_V_BV).toInt = a.toInt * 20159 := by
    have h := bv64_toInt_mul_no_ovf a MLKEM_BARRETT_V_BV (by rw [hVI]; omega) (by rw [hVI]; omega)
    rw [hVI] at h; exact h
  have hsI : (a * MLKEM_BARRETT_V_BV + MLKEM_BARRETT_R_BV).toInt = a.toInt * 20159 + 33554432 := by
    have h := bv64_toInt_add_no_ovf (a * MLKEM_BARRETT_V_BV) MLKEM_BARRETT_R_BV
      (by rw [hpI, hRI]; omega) (by rw [hpI, hRI]; omega)
    rw [hpI, hRI] at h; exact h
  let t := BitVec.sshiftRight (a * MLKEM_BARRETT_V_BV + MLKEM_BARRETT_R_BV) 26
  have htI : t.toInt = (a.toInt * 20159 + 33554432) / 67108864 := by
    show (BitVec.sshiftRight _ 26).toInt = _
    rw [BitVec.toInt_sshiftRight, int_shiftRight_eq_ediv, hsI]; rfl
  have htqI : (t * MLKEM_Q_BV).toInt = t.toInt * 3329 := by
    have h := bv64_toInt_mul_no_ovf t MLKEM_Q_BV (by rw [hQI]; omega) (by rw [hQI]; omega)
    rw [hQI] at h; exact h
  have hrI : (a - t * MLKEM_Q_BV).toInt = a.toInt - t.toInt * 3329 := by
    have h := bv64_toInt_sub_no_ovf a (t * MLKEM_Q_BV) (by rw [htqI]; omega) (by rw [htqI]; omega)
    rw [htqI] at h; exact h
  rw [hrI]; unfold MLKEM_Q; omega

/-- Reduction with the quotient `(2a + q) * 322541 * 2^12 / 2^43`. The factor is one `lui`, and the rounding
    term `q` is needed for the last product anyway. -/
private def mlkemBarrettShortBv (a : BitVec 64) : BitVec 64 :=
  a - BitVec.sshiftRight ((a + a + MLKEM_Q_BV) * ((322541#20 ++ 0#12).signExtend 64)) 43 * MLKEM_Q_BV

/-- Both quotients leave a remainder in `[-1664, 1664]`, and there is only one such multiple of `q`. -/
private theorem mlkemBarrettShortBv_eq (a : BitVec 64) (hLo : -32768 ≤ a.toInt) (hHi : a.toInt ≤ 32767) :
    mlkemBarrettShortBv a = mlkemBarrettSpec a := by
  have ⟨hCong, hBLo, hBHi⟩ := mlkem_barrett_congruence_and_bound a hLo hHi
  apply BitVec.eq_of_toInt_eq
  unfold mlkemBarrettShortBv
  have hMI : ((322541#20 ++ 0#12).signExtend 64).toInt = 1321127936 := by decide
  generalize (322541#20 ++ 0#12).signExtend 64 = m at hMI
  have hQI : MLKEM_Q_BV.toInt = 3329 := by decide
  have h2 : (a + a).toInt = a.toInt + a.toInt := bv64_toInt_add_no_ovf a a (by omega) (by omega)
  have h3 : (a + a + MLKEM_Q_BV).toInt = a.toInt + a.toInt + 3329 := by
    rw [bv64_toInt_add_no_ovf _ _ (by omega) (by omega), h2, hQI]
  have hp : ((a + a + MLKEM_Q_BV) * m).toInt = (a.toInt + a.toInt + 3329) * 1321127936 := by
    rw [bv64_toInt_mul_no_ovf _ _ (by rw [h3, hMI]; omega) (by rw [h3, hMI]; omega), h3, hMI]
  let t := BitVec.sshiftRight ((a + a + MLKEM_Q_BV) * m) 43
  have ht : t.toInt = (a.toInt + a.toInt + 3329) * 1321127936 / 8796093022208 := by
    show (BitVec.sshiftRight _ 43).toInt = _
    rw [BitVec.toInt_sshiftRight, int_shiftRight_eq_ediv, hp]; rfl
  have htq : (t * MLKEM_Q_BV).toInt = t.toInt * 3329 := by
    rw [bv64_toInt_mul_no_ovf _ _ (by rw [hQI]; omega) (by rw [hQI]; omega), hQI]
  show (a - t * MLKEM_Q_BV).toInt = _
  rw [bv64_toInt_sub_no_ovf _ _ (by rw [htq]; omega) (by rw [htq]; omega), htq]
  unfold MLKEM_Q at hCong
  omega

private theorem simBlock_opt_mlkem_barrett (r0 : CallerRegs) :
    ∃ r', SimBlock opt_mlkem_barrett_inss r0 r' ∧ r'.a0 = mlkemBarrettShortBv r0.a0 := by
  refine ⟨_,
    sim_lui (sw_a1 _) ;; sim_addi g_a1 (sw_a1 _) ;; sim_add g_a0 g_a0 (sw_a2 _) ;;
    sim_add g_a2 g_a1 (sw_a2 _) ;; sim_lui (sw_a3 _) ;; sim_mul g_a2 g_a3 (sw_a2 _) ;;
    sim_srai g_a2 (sw_a2 _) ;; sim_mul g_a2 g_a1 (sw_a2 _) ;; sim_sub g_a0 g_a2 (sw_a0 _) ;;
    simBlock_nil, ?_⟩
  dsimp only [mlkemBarrettShortBv]
  rw [mlkem_q_const_eq]; rfl

private theorem simBlock_ref_mlkem_barrett (r0 : CallerRegs) :
    ∃ r', SimBlock ref_mlkem_barrett_inss r0 r' ∧
      r'.a0 = BitVec.sshiftRight ((mlkemBarrettSpec r0.a0) <<< 48) 48 := by
  refine ⟨_,
    sim_lui (sw_a1 _) ;;
    sim_addi g_a1 (sw_a1 _) ;;
    sim_mul g_a0 g_a1 (sw_a2 _) ;;
    sim_addi g_z (sw_a3 _) ;;
    sim_slli g_a3 (sw_a3 _) ;;
    sim_add g_a2 g_a3 (sw_a2 _) ;;
    sim_srai g_a2 (sw_a2 _) ;;
    sim_lui (sw_a4 _) ;;
    sim_addi g_a4 (sw_a4 _) ;;
    sim_mul g_a2 g_a4 (sw_a5 _) ;;
    sim_sub g_a0 g_a5 (sw_a5 _) ;;
    sim_slli g_a5 (sw_a5 _) ;;
    sim_srai g_a5 (sw_a5 _) ;;
    sim_addi g_a5 (sw_a0 _) ;; simBlock_nil, ?_⟩
  dsimp only [mlkemBarrettSpec]
  rw [bv64_add_zero_imm, mlkem_barrett_v_eq, mlkem_barrett_r2_eq, mlkem_q_const_eq]; rfl

theorem opt_mlkem_barrett_valid_frame (regs : BitVec 5 → BitVec 64) (hPre : MlkemBarrettPre regs) :
    let init := mkRv64CallState opt_mlkem_barrett_words regs
    let st' := execRv64Func 12 init
    let r := readReg3 st' 10#5
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    r = mlkemBarrettSpec (regs 10#5) ∧
    (r.toInt - (regs 10#5).toInt) % MLKEM_Q = 0 ∧
    -1664 ≤ r.toInt ∧ r.toInt ≤ 1664 ∧
    st'.mem = init.mem ∧
    (∀ reg : BitVec 5, isCalleeSavedReg reg = true → readReg3 st' reg = readReg3 init reg) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5, regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5, regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  rcases simBlock_opt_mlkem_barrett r0 with ⟨r1, hSim, ha0⟩
  have hEx := execRv64Func_simBlock_ret opt_mlkem_barrett_body opt_mlkem_barrett_inss 2 r0 r1 regs
    (by decide) opt_mlkem_barrett_map_decode (callerRegs_agrees_init regs) hSim hPre.1
  have hFuel : opt_mlkem_barrett_body.length + 1 + 2 = 12 := rfl
  rw [hFuel] at hEx
  have ⟨hCong, hBLo, hBHi⟩ := mlkem_barrett_congruence_and_bound (regs 10#5) hPre.2.1 hPre.2.2
  dsimp only at hEx ⊢
  rw [opt_mlkem_barrett_words_eq]
  have hOutEq : readReg3 (execRv64Func 12 (mkRv64CallState (opt_mlkem_barrett_body ++ [0x00008067#32]) regs)) 10#5 =
      mlkemBarrettSpec (regs 10#5) :=
    ((g_a0_s hEx.2.2.2.1).trans ha0).trans (mlkemBarrettShortBv_eq (regs 10#5) hPre.2.1 hPre.2.2)
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, hOutEq, ?_, ?_, ?_,
          hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩
  · rw [hOutEq]; exact hCong
  · rw [hOutEq]; exact hBLo
  · rw [hOutEq]; exact hBHi

theorem ref_mlkem_barrett_valid_frame (regs : BitVec 5 → BitVec 64) (hPre : MlkemBarrettPre regs) :
    let init := mkRv64CallState ref_mlkem_barrett_words regs
    let st' := execRv64Func 16 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = mlkemBarrettSpec (regs 10#5) ∧
    st'.mem = init.mem ∧
    (∀ reg : BitVec 5, isCalleeSavedReg reg = true → readReg3 st' reg = readReg3 init reg) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5, regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5, regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  rcases simBlock_ref_mlkem_barrett r0 with ⟨r1, hSim, ha0⟩
  have hEx := execRv64Func_simBlock_ret ref_mlkem_barrett_body ref_mlkem_barrett_inss 1 r0 r1 regs
    (by decide) ref_mlkem_barrett_map_decode (callerRegs_agrees_init regs) hSim hPre.1
  have hFuel : ref_mlkem_barrett_body.length + 1 + 1 = 16 := rfl
  rw [hFuel] at hEx
  have ⟨_, hBLo, hBHi⟩ := mlkem_barrett_congruence_and_bound (regs 10#5) hPre.2.1 hPre.2.2
  have hId := bv64_sext16_id_of_bounds (mlkemBarrettSpec (regs 10#5)) (by omega) (by omega)
  dsimp only at hEx ⊢
  rw [ref_mlkem_barrett_words_eq]
  exact ⟨hEx.1, hEx.2.1, hEx.2.2.1, ((g_a0 _ hEx.2.2.2.1).trans ha0).trans hId,
         hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩

private theorem opt_mlkem_barrett_body_alu : opt_mlkem_barrett_body.all isStraightLineCtAlu = true := by
  rw [all_straightLineCtAlu_eq_dec, opt_mlkem_barrett_map_decode]; decide

private theorem opt_mlkem_barrett_ct_some :
    checkBlockCt (opt_mlkem_barrett_body ++ [0x00008067#32]) MLKEM_BARRETT_SECRET_MASK =
      some (taintMaskOf [10#5, 12#5]) := by
  rw [checkBlockCt_eq_dec, List.map_append, opt_mlkem_barrett_map_decode]
  simp only [List.map_cons, List.map_nil, dec_retP, checkBlockCtDec_append_singleton]; decide

/-- **Universal Locked-PMP `LeafFuncSysCtEquiv` for FIPS 203 ML-KEM Barrett Reduction (`15 → 10` insns).** -/
theorem mlkem_barrett_rv64_equiv :
    LeafFuncSysCtEquiv ref_mlkem_barrett_words opt_mlkem_barrett_words 16 12 10#5
      MLKEM_BARRETT_SECRET_MASK MlkemBarrettPre ∧
    opt_mlkem_barrett_words.length = 10 ∧ ref_mlkem_barrett_words.length = 15 ∧
    opt_mlkem_barrett_words.length < ref_mlkem_barrett_words.length := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl, rfl, by decide⟩
  · intro regs hPre
    have hA := ref_mlkem_barrett_valid_frame regs hPre
    have hB := opt_mlkem_barrett_valid_frame regs hPre
    dsimp only at hA hB ⊢
    exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
           hA.2.2.2.1.trans hB.2.2.2.1.symm,
           fun r hr => ⟨hA.2.2.2.2.2.1 r hr, hB.2.2.2.2.2.2.2.2.1 r hr⟩,
           fun a _ => congrFun hA.2.2.2.2.1 a,
           fun a _ => congrFun hB.2.2.2.2.2.2.2.1 a⟩
  · intro regs hPre
    exact ⟨(ref_mlkem_barrett_valid_frame regs hPre).2.2.2.2.2.2,
           (opt_mlkem_barrett_valid_frame regs hPre).2.2.2.2.2.2.2.2.2⟩
  · rw [opt_mlkem_barrett_words_eq]; unfold checkBlockCtOk; rw [opt_mlkem_barrett_ct_some]; rfl
  · intro st1 st2 hLow hP hH hT hLo hHi hP1 hP2 hC1 hC2
    rw [opt_mlkem_barrett_words_eq] at hHi hC1 hC2 ⊢
    exact (checkLeafCt_trace_sound_pmp opt_mlkem_barrett_body 0x00008067#32 0#5 1#5 0#12
      MLKEM_BARRETT_SECRET_MASK (taintMaskOf [10#5, 12#5])
      st1 st2 hLow hP hH hT hLo hHi hP1 hP2 hC1 hC2
      opt_mlkem_barrett_body_alu dec_retP opt_mlkem_barrett_ct_some).1

/-! #### FIPS 203 Cooley–Tukey NTT Butterfly (`mlkem_ntt_butterfly`, `18 → 13` insns, `-27.8%`) -/

def mlkemNttSpec (u v zeta : BitVec 64) : BitVec 64 × BitVec 64 :=
  let t := mlkemMontSpec (v * zeta)
  (u + t, u - t)

def MlkemNttPre (regs : BitVec 5 → BitVec 64) : Prop :=
  regs 1#5 = RustcValidation.RET_ADDR ∧
  -32768 ≤ (regs 10#5).toInt ∧ (regs 10#5).toInt ≤ 32767 ∧
  -32768 ≤ (regs 11#5).toInt ∧ (regs 11#5).toInt ≤ 32767 ∧
  -3328  ≤ (regs 12#5).toInt ∧ (regs 12#5).toInt ≤ 3328

def MLKEM_NTT_SECRET_MASK : TaintMask := taintMaskOf [10#5, 11#5]

/-- Superoptimized RV64IM ML-KEM Cooley–Tukey NTT butterfly (13 insns / 52 B, 4 regs `a0..a3`). -/
def opt_mlkem_ntt_words : List (BitVec 32) := [
  0x02C585B3#32,  -- +00: mul a1, a1, a2
  0x00001637#32,  -- +04: lui a2, 1
  0xCFF60693#32,  -- +08: addi a3, a2, -769
  0xD0160613#32,  -- +0c: addi a2, a2, -767
  0x02D586B3#32,  -- +10: mul a3, a1, a3
  0x03069693#32,  -- +14: slli a3, a3, 48
  0x4306D693#32,  -- +18: srai a3, a3, 48
  0x02C686B3#32,  -- +1c: mul a3, a3, a2
  0x00D586B3#32,  -- +20: add a3, a1, a3
  0x4106D693#32,  -- +24: srai a3, a3, 16
  0x40D505B3#32,  -- +28: sub a1, a0, a3
  0x00D50533#32,  -- +2c: add a0, a0, a3
  0x00008067#32   -- +30: ret
]

/-- Baseline RV64IM ML-KEM Cooley–Tukey NTT butterfly (18 insns / 72 B, 7 regs `a0..a6`). -/
def ref_mlkem_ntt_words : List (BitVec 32) := [
  0x02C586B3#32,  -- +00: mul a3, a1, a2
  0x00001737#32,  -- +04: lui a4, 1
  0xCFF70713#32,  -- +08: addi a4, a4, -769
  0x02E687B3#32,  -- +0c: mul a5, a3, a4
  0x03079793#32,  -- +10: slli a5, a5, 48
  0x4307D793#32,  -- +14: srai a5, a5, 48
  0x00001737#32,  -- +18: lui a4, 1
  0xD0170713#32,  -- +1c: addi a4, a4, -767
  0x02E787B3#32,  -- +20: mul a5, a5, a4
  0x00F687B3#32,  -- +24: add a5, a3, a5
  0x4107D793#32,  -- +28: srai a5, a5, 16
  0x03079793#32,  -- +2c: slli a5, a5, 48
  0x4307D793#32,  -- +30: srai a5, a5, 48
  0x00F50833#32,  -- +34: add a6, a0, a5
  0x40F50733#32,  -- +38: sub a4, a0, a5
  0x00080513#32,  -- +3c: addi a0, a6, 0
  0x00070593#32,  -- +40: addi a1, a4, 0
  0x00008067#32   -- +44: ret
]

private def opt_mlkem_ntt_body : List (BitVec 32) := opt_mlkem_ntt_words.take 12
private def ref_mlkem_ntt_body : List (BitVec 32) := ref_mlkem_ntt_words.take 17
private theorem opt_mlkem_ntt_words_eq : opt_mlkem_ntt_words = opt_mlkem_ntt_body ++ [0x00008067#32] := rfl
private theorem ref_mlkem_ntt_words_eq : ref_mlkem_ntt_words = ref_mlkem_ntt_body ++ [0x00008067#32] := rfl

private theorem dec_ntt_qinv3  : decodeStage3 0xCFF60693#32 = .base (.addi 13#5 12#5 (-769#12)) := by decide
private theorem dec_ntt_mul13  : decodeStage3 0x02D586B3#32 = .mul 13#5 11#5 13#5 := by decide
private theorem dec_ntt_sll3   : decodeStage3 0x03069693#32 = .base (.slli 13#5 13#5 48#6) := by decide
private theorem dec_ntt_sra3   : decodeStage3 0x4306D693#32 = .base (.srai 13#5 13#5 48#6) := by decide
private theorem dec_ntt_mul32  : decodeStage3 0x02C686B3#32 = .mul 13#5 13#5 12#5 := by decide
private theorem dec_ntt_add13  : decodeStage3 0x00D586B3#32 = .base (.add 13#5 11#5 13#5) := by decide
private theorem dec_ntt_sra16  : decodeStage3 0x4106D693#32 = .base (.srai 13#5 13#5 16#6) := by decide
private theorem dec_ntt_sub1   : decodeStage3 0x40D505B3#32 = .base (.sub 11#5 10#5 13#5) := by decide
private theorem dec_ntt_add0   : decodeStage3 0x00D50533#32 = .base (.add 10#5 10#5 13#5) := by decide

private theorem dec_nttr_mul0  : decodeStage3 0x02C586B3#32 = .mul 13#5 11#5 12#5 := by decide
private theorem dec_nttr_qinv4 : decodeStage3 0xCFF70713#32 = .base (.addi 14#5 14#5 (-769#12)) := by decide
private theorem dec_nttr_mul34 : decodeStage3 0x02E687B3#32 = .mul 15#5 13#5 14#5 := by decide
private theorem dec_nttr_mul54 : decodeStage3 0x02E787B3#32 = .mul 15#5 15#5 14#5 := by decide
private theorem dec_nttr_add35 : decodeStage3 0x00F687B3#32 = .base (.add 15#5 13#5 15#5) := by decide
private theorem dec_nttr_add6  : decodeStage3 0x00F50833#32 = .base (.add 16#5 10#5 15#5) := by decide
private theorem dec_nttr_sub4  : decodeStage3 0x40F50733#32 = .base (.sub 14#5 10#5 15#5) := by decide
private theorem dec_nttr_mov06 : decodeStage3 0x00080513#32 = .base (.addi 10#5 16#5 0#12) := by decide
private theorem dec_nttr_mov14 : decodeStage3 0x00070593#32 = .base (.addi 11#5 14#5 0#12) := by decide

private def opt_mlkem_ntt_inss : List Stage3Instr := [
  .mul 11#5 11#5 12#5, .base (.lui 12#5 1#20), .base (.addi 13#5 12#5 (-769#12)),
  .base (.addi 12#5 12#5 (-767#12)), .mul 13#5 11#5 13#5,
  .base (.slli 13#5 13#5 48#6), .base (.srai 13#5 13#5 48#6),
  .mul 13#5 13#5 12#5, .base (.add 13#5 11#5 13#5), .base (.srai 13#5 13#5 16#6),
  .base (.sub 11#5 10#5 13#5), .base (.add 10#5 10#5 13#5)
]

private def ref_mlkem_ntt_inss : List Stage3Instr := [
  .mul 13#5 11#5 12#5, .base (.lui 14#5 1#20), .base (.addi 14#5 14#5 (-769#12)),
  .mul 15#5 13#5 14#5, .base (.slli 15#5 15#5 48#6), .base (.srai 15#5 15#5 48#6),
  .base (.lui 14#5 1#20), .base (.addi 14#5 14#5 (-767#12)), .mul 15#5 15#5 14#5,
  .base (.add 15#5 13#5 15#5), .base (.srai 15#5 15#5 16#6),
  .base (.slli 15#5 15#5 48#6), .base (.srai 15#5 15#5 48#6),
  .base (.add 16#5 10#5 15#5), .base (.sub 14#5 10#5 15#5),
  .base (.addi 10#5 16#5 0#12), .base (.addi 11#5 14#5 0#12)
]

private theorem opt_mlkem_ntt_map_decode : opt_mlkem_ntt_body.map decodeStage3 = opt_mlkem_ntt_inss := by
  simp only [opt_mlkem_ntt_body, opt_mlkem_ntt_words, opt_mlkem_ntt_inss, List.take, List.map_cons, List.map_nil,
    dec_mb_mul2, dec_mb_lui1_a2, dec_ntt_qinv3, dec_mb_addi_q_a2, dec_ntt_mul13, dec_ntt_sll3,
    dec_ntt_sra3, dec_ntt_mul32, dec_ntt_add13, dec_ntt_sra16, dec_ntt_sub1, dec_ntt_add0]

private theorem ref_mlkem_ntt_map_decode : ref_mlkem_ntt_body.map decodeStage3 = ref_mlkem_ntt_inss := by
  simp only [ref_mlkem_ntt_body, ref_mlkem_ntt_words, ref_mlkem_ntt_inss, List.take, List.map_cons, List.map_nil,
    dec_nttr_mul0, dec_mbr_lui1_a4, dec_nttr_qinv4, dec_nttr_mul34, dec_mmr_slli48, dec_mmr_srai48,
    dec_mbr_addi_q4, dec_nttr_mul54, dec_nttr_add35, dec_mmr_srai16,
    dec_nttr_add6, dec_nttr_sub4, dec_nttr_mov06, dec_nttr_mov14]

private theorem simBlock_opt_mlkem_ntt (r0 : CallerRegs) :
    ∃ r', SimBlock opt_mlkem_ntt_inss r0 r' ∧
      (r'.a0, r'.a1) = mlkemNttSpec r0.a0 r0.a1 r0.a2 := by
  refine ⟨_,
    sim_mul g_a1 g_a2 (sw_a1 _) ;;
    sim_lui (sw_a2 _) ;;
    sim_addi g_a2 (sw_a3 _) ;;
    sim_addi g_a2 (sw_a2 _) ;;
    sim_mul g_a1 g_a3 (sw_a3 _) ;;
    sim_slli g_a3 (sw_a3 _) ;;
    sim_srai g_a3 (sw_a3 _) ;;
    sim_mul g_a3 g_a2 (sw_a3 _) ;;
    sim_add g_a1 g_a3 (sw_a3 _) ;;
    sim_srai g_a3 (sw_a3 _) ;;
    sim_sub g_a0 g_a3 (sw_a1 _) ;;
    sim_add g_a0 g_a3 (sw_a0 _) ;; simBlock_nil, ?_⟩
  dsimp only [mlkemNttSpec, mlkemMontSpec]
  rw [mlkem_qinv_const_eq, mlkem_q_const_eq]; rfl

private theorem simBlock_ref_mlkem_ntt (r0 : CallerRegs) :
    ∃ r', SimBlock ref_mlkem_ntt_inss r0 r' ∧
      r'.a0 = r0.a0 + BitVec.sshiftRight ((mlkemMontSpec (r0.a1 * r0.a2)) <<< 48) 48 ∧
      r'.a1 = r0.a0 - BitVec.sshiftRight ((mlkemMontSpec (r0.a1 * r0.a2)) <<< 48) 48 := by
  refine ⟨_,
    sim_mul g_a1 g_a2 (sw_a3 _) ;;
    sim_lui (sw_a4 _) ;;
    sim_addi g_a4 (sw_a4 _) ;;
    sim_mul g_a3 g_a4 (sw_a5 _) ;;
    sim_slli g_a5 (sw_a5 _) ;;
    sim_srai g_a5 (sw_a5 _) ;;
    sim_lui (sw_a4 _) ;;
    sim_addi g_a4 (sw_a4 _) ;;
    sim_mul g_a5 g_a4 (sw_a5 _) ;;
    sim_add g_a3 g_a5 (sw_a5 _) ;;
    sim_srai g_a5 (sw_a5 _) ;;
    sim_slli g_a5 (sw_a5 _) ;;
    sim_srai g_a5 (sw_a5 _) ;;
    sim_add g_a0 g_a5 (sw_a6 _) ;;
    sim_sub g_a0 g_a5 (sw_a4 _) ;;
    sim_addi g_a6 (sw_a0 _) ;;
    sim_addi g_a4 (sw_a1 _) ;; simBlock_nil, ?_, ?_⟩
  · dsimp only [mlkemMontSpec]; rw [bv64_add_zero_imm, mlkem_qinv_const_eq, mlkem_q_const_eq]; rfl
  · dsimp only [mlkemMontSpec]; rw [bv64_add_zero_imm, mlkem_qinv_const_eq, mlkem_q_const_eq]; rfl

private theorem int_mul_bounds_ntt (v z : Int)
    (hv1 : -32768 ≤ v) (hv2 : v ≤ 32767) (hz1 : -3328 ≤ z) (hz2 : z ≤ 3328) :
    -109051904 ≤ v * z ∧ v * z ≤ 109051904 := by
  have hva : v.natAbs ≤ 32768 := by omega
  have hza : z.natAbs ≤ 3328 := by omega
  have hpa : (v * z).natAbs ≤ 109051904 := by
    rw [Int.natAbs_mul]
    exact Nat.le_trans (Nat.mul_le_mul hva hza) (by decide)
  omega

theorem opt_mlkem_ntt_valid_frame (regs : BitVec 5 → BitVec 64) (hPre : MlkemNttPre regs) :
    let init := mkRv64CallState opt_mlkem_ntt_words regs
    let st' := execRv64Func 14 init
    let (u', v') := mlkemNttSpec (regs 10#5) (regs 11#5) (regs 12#5)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = u' ∧ readReg3 st' 11#5 = v' ∧
    (u'.toInt * 65536 - ((regs 10#5).toInt * 65536 + (regs 11#5).toInt * (regs 12#5).toInt)) % MLKEM_Q = 0 ∧
    (v'.toInt * 65536 - ((regs 10#5).toInt * 65536 - (regs 11#5).toInt * (regs 12#5).toInt)) % MLKEM_Q = 0 ∧
    st'.mem = init.mem ∧
    (∀ reg : BitVec 5, isCalleeSavedReg reg = true → readReg3 st' reg = readReg3 init reg) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5, regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5, regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  rcases simBlock_opt_mlkem_ntt r0 with ⟨r1, hSim, hPair⟩
  have ha0 : r1.a0 = (mlkemNttSpec (regs 10#5) (regs 11#5) (regs 12#5)).1 := congrArg Prod.fst hPair
  have ha1 : r1.a1 = (mlkemNttSpec (regs 10#5) (regs 11#5) (regs 12#5)).2 := congrArg Prod.snd hPair
  have hEx := execRv64Func_simBlock_ret opt_mlkem_ntt_body opt_mlkem_ntt_inss 1 r0 r1 regs
    (by decide) opt_mlkem_ntt_map_decode (callerRegs_agrees_init regs) hSim hPre.1
  have hFuel : opt_mlkem_ntt_body.length + 1 + 1 = 14 := rfl
  rw [hFuel] at hEx
  have ⟨hMulLo, hMulHi⟩ := int_mul_bounds_ntt (regs 11#5).toInt (regs 12#5).toInt
    hPre.2.2.2.1 hPre.2.2.2.2.1 hPre.2.2.2.2.2.1 hPre.2.2.2.2.2.2
  have hProdI : (regs 11#5 * regs 12#5).toInt = (regs 11#5).toInt * (regs 12#5).toInt :=
    bv64_toInt_mul_no_ovf (regs 11#5) (regs 12#5) (by omega) (by omega)
  have hProdBounds : -(MLKEM_Q * 32768) + 1 ≤ (regs 11#5 * regs 12#5).toInt ∧
      (regs 11#5 * regs 12#5).toInt ≤ MLKEM_Q * 32768 := by
    rw [hProdI]; unfold MLKEM_Q; omega
  have ⟨hMontC, hMontLo, hMontHi⟩ :=
    mlkem_montgomery_congruence_and_bound (regs 11#5 * regs 12#5) hProdBounds.1 hProdBounds.2
  rw [hProdI] at hMontC
  let t := mlkemMontSpec (regs 11#5 * regs 12#5)
  change (t.toInt * 65536 - (regs 11#5).toInt * (regs 12#5).toInt) % MLKEM_Q = 0 at hMontC
  change -3328 ≤ t.toInt at hMontLo
  change t.toInt ≤ 3328 at hMontHi
  have huAdd : (regs 10#5 + t).toInt = (regs 10#5).toInt + t.toInt :=
    bv64_toInt_add_no_ovf (regs 10#5) t (by rcases hPre with ⟨_, hu1, hu2, _⟩; omega)
      (by rcases hPre with ⟨_, hu1, hu2, _⟩; omega)
  have hvSub : (regs 10#5 - t).toInt = (regs 10#5).toInt - t.toInt :=
    bv64_toInt_sub_no_ovf (regs 10#5) t (by rcases hPre with ⟨_, hu1, hu2, _⟩; omega)
      (by rcases hPre with ⟨_, hu1, hu2, _⟩; omega)
  dsimp only [mlkemNttSpec] at ha0 ha1 hEx ⊢
  rw [opt_mlkem_ntt_words_eq]
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, (g_a0 _ hEx.2.2.2.1).trans ha0, (g_a1 _ hEx.2.2.2.1).trans ha1,
          ?_, ?_, hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩
  · change ((regs 10#5 + t).toInt * 65536 - ((regs 10#5).toInt * 65536 + (regs 11#5).toInt * (regs 12#5).toInt)) % MLKEM_Q = 0
    rw [huAdd]; unfold MLKEM_Q at hMontC ⊢; omega
  · change ((regs 10#5 - t).toInt * 65536 - ((regs 10#5).toInt * 65536 - (regs 11#5).toInt * (regs 12#5).toInt)) % MLKEM_Q = 0
    rw [hvSub]; unfold MLKEM_Q at hMontC ⊢; omega

theorem ref_mlkem_ntt_valid_frame (regs : BitVec 5 → BitVec 64) (hPre : MlkemNttPre regs) :
    let init := mkRv64CallState ref_mlkem_ntt_words regs
    let st' := execRv64Func 19 init
    let (u', v') := mlkemNttSpec (regs 10#5) (regs 11#5) (regs 12#5)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = u' ∧ readReg3 st' 11#5 = v' ∧
    st'.mem = init.mem ∧
    (∀ reg : BitVec 5, isCalleeSavedReg reg = true → readReg3 st' reg = readReg3 init reg) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5, regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5, regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  rcases simBlock_ref_mlkem_ntt r0 with ⟨r1, hSim, ha0, ha1⟩
  have hEx := execRv64Func_simBlock_ret ref_mlkem_ntt_body ref_mlkem_ntt_inss 1 r0 r1 regs
    (by decide) ref_mlkem_ntt_map_decode (callerRegs_agrees_init regs) hSim hPre.1
  have hFuel : ref_mlkem_ntt_body.length + 1 + 1 = 19 := rfl
  rw [hFuel] at hEx
  have ⟨hMulLo, hMulHi⟩ := int_mul_bounds_ntt (regs 11#5).toInt (regs 12#5).toInt
    hPre.2.2.2.1 hPre.2.2.2.2.1 hPre.2.2.2.2.2.1 hPre.2.2.2.2.2.2
  have hProdI : (regs 11#5 * regs 12#5).toInt = (regs 11#5).toInt * (regs 12#5).toInt :=
    bv64_toInt_mul_no_ovf (regs 11#5) (regs 12#5) (by omega) (by omega)
  have hProdBounds : -(MLKEM_Q * 32768) + 1 ≤ (regs 11#5 * regs 12#5).toInt ∧
      (regs 11#5 * regs 12#5).toInt ≤ MLKEM_Q * 32768 := by
    rw [hProdI]; unfold MLKEM_Q; omega
  have ⟨_, hMontLo, hMontHi⟩ :=
    mlkem_montgomery_congruence_and_bound (regs 11#5 * regs 12#5) hProdBounds.1 hProdBounds.2
  have hId := bv64_sext16_id_of_bounds (mlkemMontSpec (regs 11#5 * regs 12#5)) (by omega) (by omega)
  dsimp only [mlkemNttSpec] at ha0 ha1 hEx ⊢
  rw [hId] at ha0 ha1
  rw [ref_mlkem_ntt_words_eq]
  exact ⟨hEx.1, hEx.2.1, hEx.2.2.1, (g_a0 _ hEx.2.2.2.1).trans ha0, (g_a1 _ hEx.2.2.2.1).trans ha1,
         hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩

private theorem opt_mlkem_ntt_body_alu : opt_mlkem_ntt_body.all isStraightLineCtAlu = true := by
  rw [all_straightLineCtAlu_eq_dec, opt_mlkem_ntt_map_decode]; decide

private theorem opt_mlkem_ntt_ct_some :
    checkBlockCt (opt_mlkem_ntt_body ++ [0x00008067#32]) MLKEM_NTT_SECRET_MASK =
      some (taintMaskOf [10#5, 11#5, 13#5]) := by
  rw [checkBlockCt_eq_dec, List.map_append, opt_mlkem_ntt_map_decode]
  simp only [List.map_cons, List.map_nil, dec_retP, checkBlockCtDec_append_singleton]; decide

/-- **Universal Locked-PMP `LeafFuncSysCtEquiv` for FIPS 203 Cooley–Tukey NTT Butterfly (`18 → 13` insns).** -/
theorem mlkem_ntt_butterfly_rv64_equiv :
    LeafFuncSysCtEquiv ref_mlkem_ntt_words opt_mlkem_ntt_words 19 14 10#5
      MLKEM_NTT_SECRET_MASK MlkemNttPre ∧
    LeafFuncSysCtEquiv ref_mlkem_ntt_words opt_mlkem_ntt_words 19 14 11#5
      MLKEM_NTT_SECRET_MASK MlkemNttPre ∧
    opt_mlkem_ntt_words.length = 13 ∧ ref_mlkem_ntt_words.length = 18 ∧
    opt_mlkem_ntt_words.length < ref_mlkem_ntt_words.length := by
  have hCtOk : checkBlockCtOk opt_mlkem_ntt_words MLKEM_NTT_SECRET_MASK = true := by
    rw [opt_mlkem_ntt_words_eq]; unfold checkBlockCtOk; rw [opt_mlkem_ntt_ct_some]; rfl
  have hCtTr : ∀ st1 st2 : Stage3State,
      RegLowEquiv MLKEM_NTT_SECRET_MASK st1 st2 →
      st1.privMode = PRIV_M → st1.halted = false → st1.trapped = false →
      0x80000000 ≤ st1.pc.toNat → st1.pc.toNat + 4 * opt_mlkem_ntt_words.length ≤ 0x80001000 →
      CtMModePmpReady st1 → CtMModePmpReady st2 →
      ctCodeAt st1.mem st1.pc opt_mlkem_ntt_words → ctCodeAt st2.mem st2.pc opt_mlkem_ntt_words →
      collectCtTrace opt_mlkem_ntt_words.length st1 = collectCtTrace opt_mlkem_ntt_words.length st2 := by
    intro st1 st2 hLow hP hH hT hLo hHi hP1 hP2 hC1 hC2
    rw [opt_mlkem_ntt_words_eq] at hHi hC1 hC2 ⊢
    exact (checkLeafCt_trace_sound_pmp opt_mlkem_ntt_body 0x00008067#32 0#5 1#5 0#12
      MLKEM_NTT_SECRET_MASK (taintMaskOf [10#5, 11#5, 13#5])
      st1 st2 hLow hP hH hT hLo hHi hP1 hP2 hC1 hC2
      opt_mlkem_ntt_body_alu dec_retP opt_mlkem_ntt_ct_some).1
  have mkEq : ∀ (outReg : BitVec 5),
      (∀ regs, MlkemNttPre regs →
        readReg3 (execRv64Func 19 (mkRv64CallState ref_mlkem_ntt_words regs)) outReg =
        readReg3 (execRv64Func 14 (mkRv64CallState opt_mlkem_ntt_words regs)) outReg) →
      LeafFuncSysCtEquiv ref_mlkem_ntt_words opt_mlkem_ntt_words 19 14 outReg
        MLKEM_NTT_SECRET_MASK MlkemNttPre := by
    intro outReg hAg
    refine ⟨⟨?_, ?_⟩, hCtOk, hCtTr⟩
    · intro regs hPre
      have hA := ref_mlkem_ntt_valid_frame regs hPre
      have hB := opt_mlkem_ntt_valid_frame regs hPre
      dsimp only at hA hB ⊢
      exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
             hAg regs hPre,
             fun r hr => ⟨hA.2.2.2.2.2.2.1 r hr, hB.2.2.2.2.2.2.2.2.1 r hr⟩,
             fun a _ => congrFun hA.2.2.2.2.2.1 a,
             fun a _ => congrFun hB.2.2.2.2.2.2.2.1 a⟩
    · intro regs hPre
      exact ⟨(ref_mlkem_ntt_valid_frame regs hPre).2.2.2.2.2.2.2,
             (opt_mlkem_ntt_valid_frame regs hPre).2.2.2.2.2.2.2.2.2⟩
  refine ⟨mkEq 10#5 (fun regs hPre =>
            (ref_mlkem_ntt_valid_frame regs hPre).2.2.2.1.trans (opt_mlkem_ntt_valid_frame regs hPre).2.2.2.1.symm),
          mkEq 11#5 (fun regs hPre =>
            (ref_mlkem_ntt_valid_frame regs hPre).2.2.2.2.1.trans (opt_mlkem_ntt_valid_frame regs hPre).2.2.2.2.1.symm),
          rfl, rfl, by decide⟩

/-! ### Section 4: RFC 7748 `X25519` Constant-Time `cswap` (`10 → 6`) & $\mathbb{F}_{2^{255}-19}$ 5×51-bit Carry-Fold (`68 → 55`) -/

def x25519CswapSpec (a b swap : BitVec 64) : BitVec 64 × BitVec 64 :=
  if swap == 1#64 then (b, a) else (a, b)

def X25519CswapPre (regs : BitVec 5 → BitVec 64) : Prop :=
  regs 1#5 = RustcValidation.RET_ADDR ∧ (regs 12#5 = 0#64 ∨ regs 12#5 = 1#64)

def X25519_CSWAP_SECRET_MASK : TaintMask := taintMaskOf [10#5, 11#5, 12#5]

/-- Superoptimized RV64IM X25519 branchless conditional swap (6 insns / 24 B, 4 regs `a0..a3`). -/
def opt_x25519_cswap_words : List (BitVec 32) := [
  0x40C00633#32,  -- +00: sub a2, zero, a2
  0x00B546B3#32,  -- +04: xor a3, a0, a1
  0x00C6F6B3#32,  -- +08: and a3, a3, a2
  0x00D54533#32,  -- +0c: xor a0, a0, a3
  0x00D5C5B3#32,  -- +10: xor a1, a1, a3
  0x00008067#32   -- +14: ret
]

/-- Baseline RV64IM X25519 dual-mask AND/OR conditional swap (10 insns / 40 B, 8 regs `a0..a7`). -/
def ref_x25519_cswap_words : List (BitVec 32) := [
  0x40C006B3#32,  -- +00: sub a3, zero, a2
  0xFFF6C713#32,  -- +04: xori a4, a3, -1
  0x00E577B3#32,  -- +08: and a5, a0, a4
  0x00D5F833#32,  -- +0c: and a6, a1, a3
  0x0107E7B3#32,  -- +10: or a5, a5, a6
  0x00E5F833#32,  -- +14: and a6, a1, a4
  0x00D578B3#32,  -- +18: and a7, a0, a3
  0x011865B3#32,  -- +1c: or a1, a6, a7
  0x00078513#32,  -- +20: addi a0, a5, 0
  0x00008067#32   -- +24: ret
]

private def opt_x25519_cswap_body : List (BitVec 32) := opt_x25519_cswap_words.take 5
private def ref_x25519_cswap_body : List (BitVec 32) := ref_x25519_cswap_words.take 9
private theorem opt_x25519_cswap_words_eq : opt_x25519_cswap_words = opt_x25519_cswap_body ++ [0x00008067#32] := rfl
private theorem ref_x25519_cswap_words_eq : ref_x25519_cswap_words = ref_x25519_cswap_body ++ [0x00008067#32] := rfl

private theorem dec_cs_sub2  : decodeStage3 0x40C00633#32 = .base (.sub 12#5 0#5 12#5) := by decide
private theorem dec_cs_xor3  : decodeStage3 0x00B546B3#32 = .base (.xor 13#5 10#5 11#5) := by decide
private theorem dec_cs_and3  : decodeStage3 0x00C6F6B3#32 = .base (.and 13#5 13#5 12#5) := by decide
private theorem dec_cs_xor0  : decodeStage3 0x00D54533#32 = .base (.xor 10#5 10#5 13#5) := by decide
private theorem dec_cs_xor1  : decodeStage3 0x00D5C5B3#32 = .base (.xor 11#5 11#5 13#5) := by decide

private theorem dec_csr_sub3 : decodeStage3 0x40C006B3#32 = .base (.sub 13#5 0#5 12#5) := by decide
private theorem dec_csr_not4 : decodeStage3 0xFFF6C713#32 = .base (.xori 14#5 13#5 (-1#12)) := by decide
private theorem dec_csr_and5 : decodeStage3 0x00E577B3#32 = .base (.and 15#5 10#5 14#5) := by decide
private theorem dec_csr_and6 : decodeStage3 0x00D5F833#32 = .base (.and 16#5 11#5 13#5) := by decide
private theorem dec_csr_or5  : decodeStage3 0x0107E7B3#32 = .base (.or 15#5 15#5 16#5) := by decide
private theorem dec_csr_an6b : decodeStage3 0x00E5F833#32 = .base (.and 16#5 11#5 14#5) := by decide
private theorem dec_csr_and7 : decodeStage3 0x00D578B3#32 = .base (.and 17#5 10#5 13#5) := by decide
private theorem dec_csr_or1  : decodeStage3 0x011865B3#32 = .base (.or 11#5 16#5 17#5) := by decide

private def opt_x25519_cswap_inss : List Stage3Instr := [
  .base (.sub 12#5 0#5 12#5), .base (.xor 13#5 10#5 11#5), .base (.and 13#5 13#5 12#5),
  .base (.xor 10#5 10#5 13#5), .base (.xor 11#5 11#5 13#5)
]

private def ref_x25519_cswap_inss : List Stage3Instr := [
  .base (.sub 13#5 0#5 12#5), .base (.xori 14#5 13#5 (-1#12)),
  .base (.and 15#5 10#5 14#5), .base (.and 16#5 11#5 13#5), .base (.or 15#5 15#5 16#5),
  .base (.and 16#5 11#5 14#5), .base (.and 17#5 10#5 13#5), .base (.or 11#5 16#5 17#5),
  .base (.addi 10#5 15#5 0#12)
]

private theorem opt_x25519_cswap_map_decode : opt_x25519_cswap_body.map decodeStage3 = opt_x25519_cswap_inss := by
  simp only [opt_x25519_cswap_body, opt_x25519_cswap_words, opt_x25519_cswap_inss, List.take, List.map_cons, List.map_nil,
    dec_cs_sub2, dec_cs_xor3, dec_cs_and3, dec_cs_xor0, dec_cs_xor1]

private theorem ref_x25519_cswap_map_decode : ref_x25519_cswap_body.map decodeStage3 = ref_x25519_cswap_inss := by
  simp only [ref_x25519_cswap_body, ref_x25519_cswap_words, ref_x25519_cswap_inss, List.take, List.map_cons, List.map_nil,
    dec_csr_sub3, dec_csr_not4, dec_csr_and5, dec_csr_and6, dec_csr_or5, dec_csr_an6b, dec_csr_and7,
    dec_csr_or1, dec_mmr_mov05]

private theorem bv64_xor_cancel_l (a b : BitVec 64) : a ^^^ (a ^^^ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_xor]

private theorem bv64_xor_cancel_r (a b : BitVec 64) : b ^^^ (a ^^^ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem simBlock_opt_x25519_cswap (r0 : CallerRegs) (hSw : r0.a2 = 0#64 ∨ r0.a2 = 1#64) :
    ∃ r', SimBlock opt_x25519_cswap_inss r0 r' ∧ (r'.a0, r'.a1) = x25519CswapSpec r0.a0 r0.a1 r0.a2 := by
  refine ⟨_,
    sim_sub g_z g_a2 (sw_a2 _) ;;
    sim_xor g_a0 g_a1 (sw_a3 _) ;;
    sim_and g_a3 g_a2 (sw_a3 _) ;;
    sim_xor g_a0 g_a3 (sw_a0 _) ;;
    sim_xor g_a1 g_a3 (sw_a1 _) ;; simBlock_nil, ?_⟩
  rcases hSw with h0 | h1
  · rw [h0]; dsimp only [x25519CswapSpec]
    rw [show (0#64 - 0#64) = 0#64 by decide, BitVec.and_zero, BitVec.xor_zero, BitVec.xor_zero]; rfl
  · rw [h1]; dsimp only [x25519CswapSpec]
    rw [show (0#64 - 1#64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes,
        bv64_xor_cancel_l, bv64_xor_cancel_r]; rfl

private theorem simBlock_ref_x25519_cswap (r0 : CallerRegs) (hSw : r0.a2 = 0#64 ∨ r0.a2 = 1#64) :
    ∃ r', SimBlock ref_x25519_cswap_inss r0 r' ∧ (r'.a0, r'.a1) = x25519CswapSpec r0.a0 r0.a1 r0.a2 := by
  refine ⟨_,
    sim_sub g_z g_a2 (sw_a3 _) ;;
    sim_xori g_a3 (sw_a4 _) ;;
    sim_and g_a0 g_a4 (sw_a5 _) ;;
    sim_and g_a1 g_a3 (sw_a6 _) ;;
    sim_or g_a5 g_a6 (sw_a5 _) ;;
    sim_and g_a1 g_a4 (sw_a6 _) ;;
    sim_and g_a0 g_a3 (sw_a7 _) ;;
    sim_or g_a6 g_a7 (sw_a1 _) ;;
    sim_addi g_a5 (sw_a0 _) ;; simBlock_nil, ?_⟩
  dsimp only [x25519CswapSpec]
  rw [bv64_add_zero_imm]
  rcases hSw with h0 | h1
  · rw [h0, show (0#64 - 0#64) = 0#64 by decide,
        show (0#64 ^^^ (-1#12).signExtend 64) = BitVec.allOnes 64 by decide,
        BitVec.and_allOnes, BitVec.and_allOnes, BitVec.and_zero, BitVec.and_zero,
        BitVec.or_zero, BitVec.or_zero]
    rfl
  · rw [h1, show (0#64 - 1#64) = BitVec.allOnes 64 by decide,
        show (BitVec.allOnes 64 ^^^ (-1#12).signExtend 64) = 0#64 by decide,
        BitVec.and_allOnes, BitVec.and_allOnes, BitVec.and_zero, BitVec.and_zero,
        BitVec.zero_or, BitVec.zero_or]
    rfl

theorem opt_x25519_cswap_valid_frame (regs : BitVec 5 → BitVec 64) (hPre : X25519CswapPre regs) :
    let init := mkRv64CallState opt_x25519_cswap_words regs
    let st' := execRv64Func 7 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    (readReg3 st' 10#5, readReg3 st' 11#5) = x25519CswapSpec (regs 10#5) (regs 11#5) (regs 12#5) ∧
    st'.mem = init.mem ∧
    (∀ reg : BitVec 5, isCalleeSavedReg reg = true → readReg3 st' reg = readReg3 init reg) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5, regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5, regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  rcases simBlock_opt_x25519_cswap r0 hPre.2 with ⟨r1, hSim, hPair⟩
  have hEx := execRv64Func_simBlock_ret opt_x25519_cswap_body opt_x25519_cswap_inss 1 r0 r1 regs
    (by decide) opt_x25519_cswap_map_decode (callerRegs_agrees_init regs) hSim hPre.1
  have hFuel : opt_x25519_cswap_body.length + 1 + 1 = 7 := rfl
  rw [hFuel] at hEx
  dsimp only at hEx ⊢
  rw [opt_x25519_cswap_words_eq]
  exact ⟨hEx.1, hEx.2.1, hEx.2.2.1,
         by rw [g_a0_s hEx.2.2.2.1, g_a1_s hEx.2.2.2.1]; exact hPair,
         hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩

theorem ref_x25519_cswap_valid_frame (regs : BitVec 5 → BitVec 64) (hPre : X25519CswapPre regs) :
    let init := mkRv64CallState ref_x25519_cswap_words regs
    let st' := execRv64Func 11 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    (readReg3 st' 10#5, readReg3 st' 11#5) = x25519CswapSpec (regs 10#5) (regs 11#5) (regs 12#5) ∧
    st'.mem = init.mem ∧
    (∀ reg : BitVec 5, isCalleeSavedReg reg = true → readReg3 st' reg = readReg3 init reg) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5, regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5, regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  rcases simBlock_ref_x25519_cswap r0 hPre.2 with ⟨r1, hSim, hPair⟩
  have hEx := execRv64Func_simBlock_ret ref_x25519_cswap_body ref_x25519_cswap_inss 1 r0 r1 regs
    (by decide) ref_x25519_cswap_map_decode (callerRegs_agrees_init regs) hSim hPre.1
  have hFuel : ref_x25519_cswap_body.length + 1 + 1 = 11 := rfl
  rw [hFuel] at hEx
  dsimp only at hEx ⊢
  rw [ref_x25519_cswap_words_eq]
  exact ⟨hEx.1, hEx.2.1, hEx.2.2.1,
         by rw [g_a0_s hEx.2.2.2.1, g_a1_s hEx.2.2.2.1]; exact hPair,
         hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩

private theorem opt_x25519_cswap_body_alu : opt_x25519_cswap_body.all isStraightLineCtAlu = true := by
  rw [all_straightLineCtAlu_eq_dec, opt_x25519_cswap_map_decode]; decide

private theorem opt_x25519_cswap_ct_some :
    checkBlockCt (opt_x25519_cswap_body ++ [0x00008067#32]) X25519_CSWAP_SECRET_MASK =
      some (taintMaskOf [10#5, 11#5, 12#5, 13#5]) := by
  rw [checkBlockCt_eq_dec, List.map_append, opt_x25519_cswap_map_decode]
  simp only [List.map_cons, List.map_nil, dec_retP, checkBlockCtDec_append_singleton]; decide

/-- **Universal Locked-PMP `LeafFuncSysCtEquiv` for RFC 7748 X25519 `cswap` (`10 → 6` insns, `-40.0%`).** -/
theorem x25519_cswap_rv64_equiv :
    LeafFuncSysCtEquiv ref_x25519_cswap_words opt_x25519_cswap_words 11 7 10#5
      X25519_CSWAP_SECRET_MASK X25519CswapPre ∧
    LeafFuncSysCtEquiv ref_x25519_cswap_words opt_x25519_cswap_words 11 7 11#5
      X25519_CSWAP_SECRET_MASK X25519CswapPre ∧
    opt_x25519_cswap_words.length = 6 ∧ ref_x25519_cswap_words.length = 10 ∧
    opt_x25519_cswap_words.length < ref_x25519_cswap_words.length := by
  have hCtOk : checkBlockCtOk opt_x25519_cswap_words X25519_CSWAP_SECRET_MASK = true := by
    rw [opt_x25519_cswap_words_eq]; unfold checkBlockCtOk; rw [opt_x25519_cswap_ct_some]; rfl
  have hCtTr : ∀ st1 st2 : Stage3State,
      RegLowEquiv X25519_CSWAP_SECRET_MASK st1 st2 →
      st1.privMode = PRIV_M → st1.halted = false → st1.trapped = false →
      0x80000000 ≤ st1.pc.toNat → st1.pc.toNat + 4 * opt_x25519_cswap_words.length ≤ 0x80001000 →
      CtMModePmpReady st1 → CtMModePmpReady st2 →
      ctCodeAt st1.mem st1.pc opt_x25519_cswap_words → ctCodeAt st2.mem st2.pc opt_x25519_cswap_words →
      collectCtTrace opt_x25519_cswap_words.length st1 = collectCtTrace opt_x25519_cswap_words.length st2 := by
    intro st1 st2 hLow hP hH hT hLo hHi hP1 hP2 hC1 hC2
    rw [opt_x25519_cswap_words_eq] at hHi hC1 hC2 ⊢
    exact (checkLeafCt_trace_sound_pmp opt_x25519_cswap_body 0x00008067#32 0#5 1#5 0#12
      X25519_CSWAP_SECRET_MASK (taintMaskOf [10#5, 11#5, 12#5, 13#5])
      st1 st2 hLow hP hH hT hLo hHi hP1 hP2 hC1 hC2
      opt_x25519_cswap_body_alu dec_retP opt_x25519_cswap_ct_some).1
  have mkEq : ∀ (outReg : BitVec 5),
      (∀ regs, X25519CswapPre regs →
        readReg3 (execRv64Func 11 (mkRv64CallState ref_x25519_cswap_words regs)) outReg =
        readReg3 (execRv64Func 7 (mkRv64CallState opt_x25519_cswap_words regs)) outReg) →
      LeafFuncSysCtEquiv ref_x25519_cswap_words opt_x25519_cswap_words 11 7 outReg
        X25519_CSWAP_SECRET_MASK X25519CswapPre := by
    intro outReg hAg
    refine ⟨⟨?_, ?_⟩, hCtOk, hCtTr⟩
    · intro regs hPre
      have hA := ref_x25519_cswap_valid_frame regs hPre
      have hB := opt_x25519_cswap_valid_frame regs hPre
      dsimp only at hA hB ⊢
      exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1, hAg regs hPre,
             fun r hr => ⟨hA.2.2.2.2.2.1 r hr, hB.2.2.2.2.2.1 r hr⟩,
             fun a _ => congrFun hA.2.2.2.2.1 a,
             fun a _ => congrFun hB.2.2.2.2.1 a⟩
    · intro regs hPre
      exact ⟨(ref_x25519_cswap_valid_frame regs hPre).2.2.2.2.2.2,
             (opt_x25519_cswap_valid_frame regs hPre).2.2.2.2.2.2⟩
  refine ⟨mkEq 10#5 (fun regs hPre =>
            (congrArg Prod.fst (ref_x25519_cswap_valid_frame regs hPre).2.2.2.1).trans
              (congrArg Prod.fst (opt_x25519_cswap_valid_frame regs hPre).2.2.2.1).symm),
          mkEq 11#5 (fun regs hPre =>
            (congrArg Prod.snd (ref_x25519_cswap_valid_frame regs hPre).2.2.2.1).trans
              (congrArg Prod.snd (opt_x25519_cswap_valid_frame regs hPre).2.2.2.1).symm),
          rfl, rfl, by decide⟩

/-! #### RFC 7748 $\mathbb{F}_{2^{255}-19}$ 5×51-bit Canonical Carry-Fold (`x25519_carry_fold_25519`, `68 → 55` insns, `-19.1%`) -/

def X25519_P  : Nat := 2 ^ 255 - 19
def MASK51_BV : BitVec 64 := 0x0007FFFFFFFFFFFF#64
def POW51_BV  : BitVec 64 := 0x0008000000000000#64

/-- Radix-$2^{51}$ natural integer value of 5 X25519 limbs `(h0, h1, h2, h3, h4)`. -/
def x25519Val (h0 h1 h2 h3 h4 : BitVec 64) : Nat :=
  h0.toNat + h1.toNat * 2 ^ 51 + h2.toNat * 2 ^ 102 + h3.toNat * 2 ^ 153 + h4.toNat * 2 ^ 204

/-- Canonical 5×51-bit $\mathbb{F}_{2^{255}-19}$ reduction specification. -/
def x25519ReduceSpec (h0 h1 h2 h3 h4 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let r := x25519Val h0 h1 h2 h3 h4 % X25519_P
  (BitVec.ofNat 64 (r % 2 ^ 51),
   BitVec.ofNat 64 ((r / 2 ^ 51) % 2 ^ 51),
   BitVec.ofNat 64 ((r / 2 ^ 102) % 2 ^ 51),
   BitVec.ofNat 64 ((r / 2 ^ 153) % 2 ^ 51),
   BitVec.ofNat 64 ((r / 2 ^ 204) % 2 ^ 51))

/-- Caller precondition for X25519 5×51-bit carry-fold reduction over bounded 56-bit limbs (`< 2^56`). -/
def X25519FoldPre (regs : BitVec 5 → BitVec 64) : Prop :=
  regs 1#5 = RustcValidation.RET_ADDR ∧
  (regs 10#5).toNat < 2 ^ 56 ∧
  (regs 11#5).toNat < 2 ^ 56 ∧
  (regs 12#5).toNat < 2 ^ 56 ∧
  (regs 13#5).toNat < 2 ^ 56 ∧
  (regs 14#5).toNat < 2 ^ 56

def X25519_FOLD_SECRET_MASK : TaintMask := taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5]

/-- Superoptimized RV64IM $\mathbb{F}_{2^{255}-19}$ 5×51-bit carry-fold + zero-`POW51` carry-bit
    canonical conditional subtraction (55 insns / 220 B, 10 regs, 0 branches, 0 memory ops). -/
def opt_x25519_fold51_words : List (BitVec 32) := [
  0xFFF00293#32, 0x00D2D293#32, 0x01300313#32,
  0x03355793#32, 0x00557533#32, 0x00F585B3#32,
  0x0335D793#32, 0x0055F5B3#32, 0x00F60633#32,
  0x03365793#32, 0x00567633#32, 0x00F686B3#32,
  0x0336D793#32, 0x0056F6B3#32, 0x00F70733#32,
  0x03375793#32, 0x00577733#32, 0x026787B3#32, 0x00F50533#32,
  0x03355793#32, 0x00557533#32, 0x00F585B3#32,
  0x0335D793#32, 0x0055F5B3#32, 0x00F60633#32,
  0x03365793#32, 0x00567633#32, 0x00F686B3#32,
  0x0336D793#32, 0x0056F6B3#32, 0x00F70733#32,
  0x03375793#32, 0x00577733#32, 0x026787B3#32, 0x00F50533#32,
  0x01350813#32, 0x03385793#32, 0x00587833#32,
  0x00F587B3#32, 0x0337D793#32,
  0x00F607B3#32, 0x0337D793#32,
  0x00F687B3#32, 0x0337D793#32,
  0x00F707B3#32, 0x0337D793#32,
  0xFFF78893#32,
  0x010547B3#32, 0x0117F7B3#32, 0x00F84533#32,
  0x0115F5B3#32, 0x01167633#32, 0x0116F6B3#32, 0x01177733#32,
  0x00008067#32
]

/-- Baseline RV64IM $\mathbb{F}_{2^{255}-19}$ 5×51-bit carry-fold + dual-mask conditional subtraction
    (68 insns / 272 B, 15 regs, 0 branches, 0 memory ops). -/
def ref_x25519_fold51_words : List (BitVec 32) := [
  0x00100393#32, 0x03339393#32, 0xFFF38293#32, 0x01300313#32,
  0x03355793#32, 0x00557533#32, 0x00F585B3#32,
  0x0335D793#32, 0x0055F5B3#32, 0x00F60633#32,
  0x03365793#32, 0x00567633#32, 0x00F686B3#32,
  0x0336D793#32, 0x0056F6B3#32, 0x00F70733#32,
  0x03375793#32, 0x00577733#32, 0x026787B3#32, 0x00F50533#32,
  0x03355793#32, 0x00557533#32, 0x00F585B3#32,
  0x0335D793#32, 0x0055F5B3#32, 0x00F60633#32,
  0x03365793#32, 0x00567633#32, 0x00F686B3#32,
  0x0336D793#32, 0x0056F6B3#32, 0x00F70733#32,
  0x03375793#32, 0x00577733#32, 0x026787B3#32, 0x00F50533#32,
  0x01350813#32, 0x03385793#32, 0x00587833#32,
  0x00F58E33#32, 0x033E5793#32, 0x005E7E33#32,
  0x00F60EB3#32, 0x033ED793#32, 0x005EFEB3#32,
  0x00F68F33#32, 0x033F5793#32, 0x005F7F33#32,
  0x00F70FB3#32, 0x407F8FB3#32, 0x43FFD893#32, 0xFFF8C313#32,
  0x01157533#32, 0x006877B3#32, 0x00F56533#32,
  0x0115F5B3#32, 0x006E77B3#32, 0x00F5E5B3#32,
  0x01167633#32, 0x006EF7B3#32, 0x00F66633#32,
  0x0116F6B3#32, 0x006F77B3#32, 0x00F6E6B3#32,
  0x01177733#32, 0x006FF7B3#32, 0x00F76733#32,
  0x00008067#32
]

private def opt_x25519_fold51_body : List (BitVec 32) := opt_x25519_fold51_words.take 54
private def ref_x25519_fold51_body : List (BitVec 32) := ref_x25519_fold51_words.take 67
private theorem opt_x25519_fold51_words_eq : opt_x25519_fold51_words = opt_x25519_fold51_body ++ [0x00008067#32] := rfl
private theorem ref_x25519_fold51_words_eq : ref_x25519_fold51_words = ref_x25519_fold51_body ++ [0x00008067#32] := rfl

-- One-time decode lemmas for X25519 5x51-bit carry-fold
private theorem dec_x_ad_t0m1  : decodeStage3 0xFFF00293#32 = .base (.addi 5#5 0#5 (-1#12)) := by decide
private theorem dec_x_srl_t0   : decodeStage3 0x00D2D293#32 = .base (.srli 5#5 5#5 13#6) := by decide
private theorem dec_x_ad_19    : decodeStage3 0x01300313#32 = .base (.addi 6#5 0#5 19#12) := by decide
private theorem dec_x_ad_t2_1  : decodeStage3 0x00100393#32 = .base (.addi 7#5 0#5 1#12) := by decide
private theorem dec_x_sll_t2   : decodeStage3 0x03339393#32 = .base (.slli 7#5 7#5 51#6) := by decide
private theorem dec_x_ad_t0_t2 : decodeStage3 0xFFF38293#32 = .base (.addi 5#5 7#5 (-1#12)) := by decide

private theorem dec_x_srl_a0   : decodeStage3 0x03355793#32 = .base (.srli 15#5 10#5 51#6) := by decide
private theorem dec_x_and_a0   : decodeStage3 0x00557533#32 = .base (.and 10#5 10#5 5#5) := by decide
private theorem dec_x_add_a1   : decodeStage3 0x00F585B3#32 = .base (.add 11#5 11#5 15#5) := by decide
private theorem dec_x_srl_a1   : decodeStage3 0x0335D793#32 = .base (.srli 15#5 11#5 51#6) := by decide
private theorem dec_x_and_a1   : decodeStage3 0x0055F5B3#32 = .base (.and 11#5 11#5 5#5) := by decide
private theorem dec_x_add_a2   : decodeStage3 0x00F60633#32 = .base (.add 12#5 12#5 15#5) := by decide
private theorem dec_x_srl_a2   : decodeStage3 0x03365793#32 = .base (.srli 15#5 12#5 51#6) := by decide
private theorem dec_x_and_a2   : decodeStage3 0x00567633#32 = .base (.and 12#5 12#5 5#5) := by decide
private theorem dec_x_add_a3   : decodeStage3 0x00F686B3#32 = .base (.add 13#5 13#5 15#5) := by decide
private theorem dec_x_srl_a3   : decodeStage3 0x0336D793#32 = .base (.srli 15#5 13#5 51#6) := by decide
private theorem dec_x_and_a3   : decodeStage3 0x0056F6B3#32 = .base (.and 13#5 13#5 5#5) := by decide
private theorem dec_x_add_a4   : decodeStage3 0x00F70733#32 = .base (.add 14#5 14#5 15#5) := by decide
private theorem dec_x_srl_a4   : decodeStage3 0x03375793#32 = .base (.srli 15#5 14#5 51#6) := by decide
private theorem dec_x_and_a4   : decodeStage3 0x00577733#32 = .base (.and 14#5 14#5 5#5) := by decide
private theorem dec_x_mul_a5   : decodeStage3 0x026787B3#32 = .mul 15#5 15#5 6#5 := by decide
private theorem dec_x_add_a0   : decodeStage3 0x00F50533#32 = .base (.add 10#5 10#5 15#5) := by decide

private theorem dec_xo_ad_a6   : decodeStage3 0x01350813#32 = .base (.addi 16#5 10#5 19#12) := by decide
private theorem dec_xo_srl_a6  : decodeStage3 0x03385793#32 = .base (.srli 15#5 16#5 51#6) := by decide
private theorem dec_xo_and_a6  : decodeStage3 0x00587833#32 = .base (.and 16#5 16#5 5#5) := by decide
private theorem dec_xo_add_c1  : decodeStage3 0x00F587B3#32 = .base (.add 15#5 11#5 15#5) := by decide
private theorem dec_xo_srl_c   : decodeStage3 0x0337D793#32 = .base (.srli 15#5 15#5 51#6) := by decide
private theorem dec_xo_add_c2  : decodeStage3 0x00F607B3#32 = .base (.add 15#5 12#5 15#5) := by decide
private theorem dec_xo_add_c3  : decodeStage3 0x00F687B3#32 = .base (.add 15#5 13#5 15#5) := by decide
private theorem dec_xo_add_c4  : decodeStage3 0x00F707B3#32 = .base (.add 15#5 14#5 15#5) := by decide
private theorem dec_xo_ad_m    : decodeStage3 0xFFF78893#32 = .base (.addi 17#5 15#5 (-1#12)) := by decide
private theorem dec_xo_xor_a5  : decodeStage3 0x010547B3#32 = .base (.xor 15#5 10#5 16#5) := by decide
private theorem dec_xo_and_a5  : decodeStage3 0x0117F7B3#32 = .base (.and 15#5 15#5 17#5) := by decide
private theorem dec_xo_xor_a0  : decodeStage3 0x00F84533#32 = .base (.xor 10#5 16#5 15#5) := by decide
private theorem dec_xo_and_a1m : decodeStage3 0x0115F5B3#32 = .base (.and 11#5 11#5 17#5) := by decide
private theorem dec_xo_and_a2m : decodeStage3 0x01167633#32 = .base (.and 12#5 12#5 17#5) := by decide
private theorem dec_xo_and_a3m : decodeStage3 0x0116F6B3#32 = .base (.and 13#5 13#5 17#5) := by decide
private theorem dec_xo_and_a4m : decodeStage3 0x01177733#32 = .base (.and 14#5 14#5 17#5) := by decide

private theorem dec_xr_add_t3  : decodeStage3 0x00F58E33#32 = .base (.add 28#5 11#5 15#5) := by decide
private theorem dec_xr_srl_t3  : decodeStage3 0x033E5793#32 = .base (.srli 15#5 28#5 51#6) := by decide
private theorem dec_xr_and_t3  : decodeStage3 0x005E7E33#32 = .base (.and 28#5 28#5 5#5) := by decide
private theorem dec_xr_add_t4  : decodeStage3 0x00F60EB3#32 = .base (.add 29#5 12#5 15#5) := by decide
private theorem dec_xr_srl_t4  : decodeStage3 0x033ED793#32 = .base (.srli 15#5 29#5 51#6) := by decide
private theorem dec_xr_and_t4  : decodeStage3 0x005EFEB3#32 = .base (.and 29#5 29#5 5#5) := by decide
private theorem dec_xr_add_t5  : decodeStage3 0x00F68F33#32 = .base (.add 30#5 13#5 15#5) := by decide
private theorem dec_xr_srl_t5  : decodeStage3 0x033F5793#32 = .base (.srli 15#5 30#5 51#6) := by decide
private theorem dec_xr_and_t5  : decodeStage3 0x005F7F33#32 = .base (.and 30#5 30#5 5#5) := by decide
private theorem dec_xr_add_t6  : decodeStage3 0x00F70FB3#32 = .base (.add 31#5 14#5 15#5) := by decide
private theorem dec_xr_sub_t6  : decodeStage3 0x407F8FB3#32 = .base (.sub 31#5 31#5 7#5) := by decide
private theorem dec_xr_sra_a7  : decodeStage3 0x43FFD893#32 = .base (.srai 17#5 31#5 63#6) := by decide
private theorem dec_xr_not_t1  : decodeStage3 0xFFF8C313#32 = .base (.xori 6#5 17#5 (-1#12)) := by decide
private theorem dec_xr_and_a0m : decodeStage3 0x01157533#32 = .base (.and 10#5 10#5 17#5) := by decide
private theorem dec_xr_and_g0  : decodeStage3 0x006877B3#32 = .base (.and 15#5 16#5 6#5) := by decide
private theorem dec_xr_or_a0   : decodeStage3 0x00F56533#32 = .base (.or 10#5 10#5 15#5) := by decide
private theorem dec_xr_and_g1  : decodeStage3 0x006E77B3#32 = .base (.and 15#5 28#5 6#5) := by decide
private theorem dec_xr_or_a1   : decodeStage3 0x00F5E5B3#32 = .base (.or 11#5 11#5 15#5) := by decide
private theorem dec_xr_and_g2  : decodeStage3 0x006EF7B3#32 = .base (.and 15#5 29#5 6#5) := by decide
private theorem dec_xr_or_a2   : decodeStage3 0x00F66633#32 = .base (.or 12#5 12#5 15#5) := by decide
private theorem dec_xr_and_g3  : decodeStage3 0x006F77B3#32 = .base (.and 15#5 30#5 6#5) := by decide
private theorem dec_xr_or_a3   : decodeStage3 0x00F6E6B3#32 = .base (.or 13#5 13#5 15#5) := by decide
private theorem dec_xr_and_g4  : decodeStage3 0x006FF7B3#32 = .base (.and 15#5 31#5 6#5) := by decide
private theorem dec_xr_or_a4   : decodeStage3 0x00F76733#32 = .base (.or 14#5 14#5 15#5) := by decide

private def x25519_opt_setup_inss : List Stage3Instr := [
  .base (.addi 5#5 0#5 (-1#12)), .base (.srli 5#5 5#5 13#6), .base (.addi 6#5 0#5 19#12)
]
private def x25519_ref_setup_inss : List Stage3Instr := [
  .base (.addi 7#5 0#5 1#12), .base (.slli 7#5 7#5 51#6),
  .base (.addi 5#5 7#5 (-1#12)), .base (.addi 6#5 0#5 19#12)
]
private def x25519_pass_inss : List Stage3Instr := [
  .base (.srli 15#5 10#5 51#6), .base (.and 10#5 10#5 5#5), .base (.add 11#5 11#5 15#5),
  .base (.srli 15#5 11#5 51#6), .base (.and 11#5 11#5 5#5), .base (.add 12#5 12#5 15#5),
  .base (.srli 15#5 12#5 51#6), .base (.and 12#5 12#5 5#5), .base (.add 13#5 13#5 15#5),
  .base (.srli 15#5 13#5 51#6), .base (.and 13#5 13#5 5#5), .base (.add 14#5 14#5 15#5),
  .base (.srli 15#5 14#5 51#6), .base (.and 14#5 14#5 5#5), .mul 15#5 15#5 6#5, .base (.add 10#5 10#5 15#5)
]
private def opt_x25519_step3_inss : List Stage3Instr := [
  .base (.addi 16#5 10#5 19#12), .base (.srli 15#5 16#5 51#6), .base (.and 16#5 16#5 5#5),
  .base (.add 15#5 11#5 15#5), .base (.srli 15#5 15#5 51#6),
  .base (.add 15#5 12#5 15#5), .base (.srli 15#5 15#5 51#6),
  .base (.add 15#5 13#5 15#5), .base (.srli 15#5 15#5 51#6),
  .base (.add 15#5 14#5 15#5), .base (.srli 15#5 15#5 51#6),
  .base (.addi 17#5 15#5 (-1#12)),
  .base (.xor 15#5 10#5 16#5), .base (.and 15#5 15#5 17#5), .base (.xor 10#5 16#5 15#5),
  .base (.and 11#5 11#5 17#5), .base (.and 12#5 12#5 17#5),
  .base (.and 13#5 13#5 17#5), .base (.and 14#5 14#5 17#5)
]
private def ref_x25519_step3_inss : List Stage3Instr := [
  .base (.addi 16#5 10#5 19#12), .base (.srli 15#5 16#5 51#6), .base (.and 16#5 16#5 5#5),
  .base (.add 28#5 11#5 15#5), .base (.srli 15#5 28#5 51#6), .base (.and 28#5 28#5 5#5),
  .base (.add 29#5 12#5 15#5), .base (.srli 15#5 29#5 51#6), .base (.and 29#5 29#5 5#5),
  .base (.add 30#5 13#5 15#5), .base (.srli 15#5 30#5 51#6), .base (.and 30#5 30#5 5#5),
  .base (.add 31#5 14#5 15#5), .base (.sub 31#5 31#5 7#5), .base (.srai 17#5 31#5 63#6),
  .base (.xori 6#5 17#5 (-1#12)),
  .base (.and 10#5 10#5 17#5), .base (.and 15#5 16#5 6#5), .base (.or 10#5 10#5 15#5),
  .base (.and 11#5 11#5 17#5), .base (.and 15#5 28#5 6#5), .base (.or 11#5 11#5 15#5),
  .base (.and 12#5 12#5 17#5), .base (.and 15#5 29#5 6#5), .base (.or 12#5 12#5 15#5),
  .base (.and 13#5 13#5 17#5), .base (.and 15#5 30#5 6#5), .base (.or 13#5 13#5 15#5),
  .base (.and 14#5 14#5 17#5), .base (.and 15#5 31#5 6#5), .base (.or 14#5 14#5 15#5)
]

private def opt_x25519_inss : List Stage3Instr :=
  x25519_opt_setup_inss ++ x25519_pass_inss ++ x25519_pass_inss ++ opt_x25519_step3_inss
private def ref_x25519_inss : List Stage3Instr :=
  x25519_ref_setup_inss ++ x25519_pass_inss ++ x25519_pass_inss ++ ref_x25519_step3_inss

private theorem opt_x25519_map_decode : opt_x25519_fold51_body.map decodeStage3 = opt_x25519_inss := by
  simp only [opt_x25519_fold51_body, opt_x25519_fold51_words, opt_x25519_inss,
    x25519_opt_setup_inss, x25519_pass_inss, opt_x25519_step3_inss,
    List.take, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    dec_x_ad_t0m1, dec_x_srl_t0, dec_x_ad_19,
    dec_x_srl_a0, dec_x_and_a0, dec_x_add_a1, dec_x_srl_a1, dec_x_and_a1, dec_x_add_a2,
    dec_x_srl_a2, dec_x_and_a2, dec_x_add_a3, dec_x_srl_a3, dec_x_and_a3, dec_x_add_a4,
    dec_x_srl_a4, dec_x_and_a4, dec_x_mul_a5, dec_x_add_a0,
    dec_xo_ad_a6, dec_xo_srl_a6, dec_xo_and_a6, dec_xo_add_c1, dec_xo_srl_c,
    dec_xo_add_c2, dec_xo_add_c3, dec_xo_add_c4, dec_xo_ad_m,
    dec_xo_xor_a5, dec_xo_and_a5, dec_xo_xor_a0,
    dec_xo_and_a1m, dec_xo_and_a2m, dec_xo_and_a3m, dec_xo_and_a4m]

private theorem ref_x25519_map_decode : ref_x25519_fold51_body.map decodeStage3 = ref_x25519_inss := by
  simp only [ref_x25519_fold51_body, ref_x25519_fold51_words, ref_x25519_inss,
    x25519_ref_setup_inss, x25519_pass_inss, ref_x25519_step3_inss,
    List.take, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    dec_x_ad_t2_1, dec_x_sll_t2, dec_x_ad_t0_t2, dec_x_ad_19,
    dec_x_srl_a0, dec_x_and_a0, dec_x_add_a1, dec_x_srl_a1, dec_x_and_a1, dec_x_add_a2,
    dec_x_srl_a2, dec_x_and_a2, dec_x_add_a3, dec_x_srl_a3, dec_x_and_a3, dec_x_add_a4,
    dec_x_srl_a4, dec_x_and_a4, dec_x_mul_a5, dec_x_add_a0,
    dec_xo_ad_a6, dec_xo_srl_a6, dec_xo_and_a6,
    dec_xr_add_t3, dec_xr_srl_t3, dec_xr_and_t3,
    dec_xr_add_t4, dec_xr_srl_t4, dec_xr_and_t4,
    dec_xr_add_t5, dec_xr_srl_t5, dec_xr_and_t5,
    dec_xr_add_t6, dec_xr_sub_t6, dec_xr_sra_a7, dec_xr_not_t1,
    dec_xr_and_a0m, dec_xr_and_g0, dec_xr_or_a0,
    dec_xo_and_a1m, dec_xr_and_g1, dec_xr_or_a1,
    dec_xo_and_a2m, dec_xr_and_g2, dec_xr_or_a2,
    dec_xo_and_a3m, dec_xr_and_g3, dec_xr_or_a3,
    dec_xo_and_a4m, dec_xr_and_g4, dec_xr_or_a4]

-- Exact BitVec 64 arithmetic lemmas for X25519 5x51-bit carry & zero-POW51 canonical reduction
private theorem x_mask51_opt_eq : (0#64 + (-1#12).signExtend 64) >>> 13 = MASK51_BV := by decide
private theorem x_pow51_ref_eq  : (0#64 + (1#12).signExtend 64) <<< 51 = POW51_BV := by decide
private theorem x_mask51_ref_eq : POW51_BV + (-1#12).signExtend 64 = MASK51_BV := by decide
private theorem x_c19_const_eq  : 0#64 + (19#12).signExtend 64 = 19#64 := by decide
private theorem x_c19_imm_eq    : (19#12).signExtend 64 = 19#64 := by decide
private theorem x_allOnes_eq    : (-1#12).signExtend 64 = BitVec.allOnes 64 := by decide

private theorem bv64_and_mask51_toNat (x : BitVec 64) : (x &&& MASK51_BV).toNat = x.toNat % 2 ^ 51 := by
  rw [BitVec.toNat_and, show MASK51_BV.toNat = 2 ^ 51 - 1 by decide]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases hi : i < 51 <;> simp [hi]

private theorem bv64_srli51_toNat (x : BitVec 64) : (x >>> 51).toNat = x.toNat / 2 ^ 51 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_sshiftRight63_sub_pow51 (x : BitVec 64) (hx : x.toNat ≤ 2 ^ 51) :
    BitVec.sshiftRight (x - POW51_BV) 63 =
      if x.toNat = 2 ^ 51 then 0#64 else BitVec.allOnes 64 := by
  by_cases hEq : x.toNat = 2 ^ 51
  · have hxEq : x = POW51_BV := BitVec.eq_of_toNat_eq (by rw [hEq]; decide)
    rw [hxEq, BitVec.sub_self]; decide
  · simp only [hEq, ↓reduceIte]
    have hlt : x.toNat < 2 ^ 51 := by omega
    have hSubNat : (x - POW51_BV).toNat = 2 ^ 64 - 2 ^ 51 + x.toNat := by
      rw [BitVec.toNat_sub, show POW51_BV.toNat = 2 ^ 51 by decide]; omega
    have hMsb : (x - POW51_BV).msb = true := by
      rw [BitVec.msb_eq_decide]; simp only [decide_eq_true_eq, hSubNat]; omega
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_allOnes]
    have hNotGe : ¬ (64 ≤ i) := by omega
    simp only [hi, hNotGe, decide_true, decide_false, Bool.not_false, Bool.true_and]
    by_cases h0 : i = 0
    · simp only [h0, Nat.add_zero, show (63 : Nat) < 64 by decide, ↓reduceIte]
      simpa [BitVec.msb_eq_getLsbD_last] using hMsb
    · have hge : ¬ (63 + i < 64) := by omega
      simp only [hge, ↓reduceIte, hMsb]

private def x25519PassBv (cFold : BitVec 64) (h0 h1 h2 h3 h4 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let c0 := h0 >>> 51; let a0 := h0 &&& MASK51_BV
  let b1 := h1 + c0; let c1 := b1 >>> 51; let a1 := b1 &&& MASK51_BV
  let b2 := h2 + c1; let c2 := b2 >>> 51; let a2 := b2 &&& MASK51_BV
  let b3 := h3 + c2; let c3 := b3 >>> 51; let a3 := b3 &&& MASK51_BV
  let b4 := h4 + c3; let c4 := b4 >>> 51; let a4 := b4 &&& MASK51_BV
  (a0 + c4 * cFold, a1, a2, a3, a4)

private def x25519OptStep3Bv (cImm : BitVec 12) (h0 h1 h2 h3 h4 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let g0_raw := h0 + cImm.signExtend 64
  let c0 := g0_raw >>> 51
  let g0 := g0_raw &&& MASK51_BV
  let c1 := (h1 + c0) >>> 51
  let c2 := (h2 + c1) >>> 51
  let c3 := (h3 + c2) >>> 51
  let c4 := (h4 + c3) >>> 51
  let mask := c4 + (-1#12).signExtend 64
  let o0 := g0 ^^^ ((h0 ^^^ g0) &&& mask)
  (o0, h1 &&& mask, h2 &&& mask, h3 &&& mask, h4 &&& mask)

private def x25519RefStep3Bv (h0 h1 h2 h3 h4 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let g0_raw := h0 + 19#64; let c0 := g0_raw >>> 51; let g0 := g0_raw &&& MASK51_BV
  let g1_raw := h1 + c0; let c1 := g1_raw >>> 51; let g1 := g1_raw &&& MASK51_BV
  let g2_raw := h2 + c1; let c2 := g2_raw >>> 51; let g2 := g2_raw &&& MASK51_BV
  let g3_raw := h3 + c2; let c3 := g3_raw >>> 51; let g3 := g3_raw &&& MASK51_BV
  let g4 := (h4 + c3) - POW51_BV
  let mask := BitVec.sshiftRight g4 63
  let nmask := mask ^^^ BitVec.allOnes 64
  ((h0 &&& mask) ||| (g0 &&& nmask),
   (h1 &&& mask) ||| (g1 &&& nmask),
   (h2 &&& mask) ||| (g2 &&& nmask),
   (h3 &&& mask) ||| (g3 &&& nmask),
   (h4 &&& mask) ||| (g4 &&& nmask))

private theorem nat_pow51_pos : 0 < 2 ^ 51 := by decide
private theorem nat_mod_pow51_lt (x : Nat) : x % 2 ^ 51 < 2 ^ 51 := Nat.mod_lt x nat_pow51_pos
private theorem nat_div_pow51_lt {x B : Nat} (h : x < B * 2 ^ 51) : x / 2 ^ 51 < B :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
private theorem nat_div_pow51_le {x B : Nat} (h : x < (B + 1) * 2 ^ 51) : x / 2 ^ 51 ≤ B :=
  Nat.le_of_lt_succ (nat_div_pow51_lt h)
private theorem bv64_add_toNat_lt {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem x_carry_step_scale (x h k : Nat) :
    x * k + h * (2 ^ 51 * k) = (x % 2 ^ 51) * k + (h + x / 2 ^ 51) * (2 ^ 51 * k) := by
  have hdm : x % 2 ^ 51 + 2 ^ 51 * (x / 2 ^ 51) = x := Nat.mod_add_div x (2 ^ 51)
  conv => lhs; rw [← hdm]
  rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (2 ^ 51) (x / 2 ^ 51), Nat.mul_assoc,
      ← Nat.add_mul, Nat.add_comm (x / 2 ^ 51) h]

private theorem x_carry_chain4_nat (x0 h1 h2 h3 h4 : Nat) :
    let c0 := x0 / 2 ^ 51; let a0 := x0 % 2 ^ 51
    let x1 := h1 + c0; let c1 := x1 / 2 ^ 51; let a1 := x1 % 2 ^ 51
    let x2 := h2 + c1; let c2 := x2 / 2 ^ 51; let a2 := x2 % 2 ^ 51
    let x3 := h3 + c2; let c3 := x3 / 2 ^ 51; let a3 := x3 % 2 ^ 51
    let x4 := h4 + c3
    x0 + h1 * 2 ^ 51 + h2 * 2 ^ 102 + h3 * 2 ^ 153 + h4 * 2 ^ 204 =
      a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102 + a3 * 2 ^ 153 + x4 * 2 ^ 204 := by
  dsimp only
  let a0 := x0 % 2 ^ 51; let x1 := h1 + x0 / 2 ^ 51
  let a1 := x1 % 2 ^ 51; let x2 := h2 + x1 / 2 ^ 51
  let a2 := x2 % 2 ^ 51; let x3 := h3 + x2 / 2 ^ 51
  let a3 := x3 % 2 ^ 51; let x4 := h4 + x3 / 2 ^ 51
  have h0 : x0 + h1 * 2 ^ 51 = a0 + x1 * 2 ^ 51 := by
    simpa only [Nat.mul_one] using x_carry_step_scale x0 h1 1
  have h1s : x1 * 2 ^ 51 + h2 * 2 ^ 102 = a1 * 2 ^ 51 + x2 * 2 ^ 102 := by
    simpa only [show (2 ^ 51 : Nat) * 2 ^ 51 = 2 ^ 102 by decide] using x_carry_step_scale x1 h2 (2 ^ 51)
  have h2s : x2 * 2 ^ 102 + h3 * 2 ^ 153 = a2 * 2 ^ 102 + x3 * 2 ^ 153 := by
    simpa only [show (2 ^ 51 : Nat) * 2 ^ 102 = 2 ^ 153 by decide] using x_carry_step_scale x2 h3 (2 ^ 102)
  have h3s : x3 * 2 ^ 153 + h4 * 2 ^ 204 = a3 * 2 ^ 153 + x4 * 2 ^ 204 := by
    simpa only [show (2 ^ 51 : Nat) * 2 ^ 153 = 2 ^ 204 by decide] using x_carry_step_scale x3 h4 (2 ^ 153)
  calc
    x0 + h1 * 2 ^ 51 + h2 * 2 ^ 102 + h3 * 2 ^ 153 + h4 * 2 ^ 204
      = a0 + (x1 * 2 ^ 51 + h2 * 2 ^ 102) + h3 * 2 ^ 153 + h4 * 2 ^ 204 := by rw [h0, Nat.add_assoc a0]
    _ = a0 + a1 * 2 ^ 51 + (x2 * 2 ^ 102 + h3 * 2 ^ 153) + h4 * 2 ^ 204 := by
          rw [h1s, ← Nat.add_assoc a0, Nat.add_assoc (a0 + a1 * 2 ^ 51)]
    _ = a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102 + (x3 * 2 ^ 153 + h4 * 2 ^ 204) := by
          rw [h2s, ← Nat.add_assoc (a0 + a1 * 2 ^ 51), Nat.add_assoc (a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102)]
    _ = a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102 + a3 * 2 ^ 153 + x4 * 2 ^ 204 := by
          rw [h3s, ← Nat.add_assoc (a0 + a1 * 2 ^ 51 + a2 * 2 ^ 102)]

private theorem x25519_pass_alg_eq (h0 h1 h2 h3 h4 : Nat) :
    let c0 := h0 / 2 ^ 51; let a0 := h0 % 2 ^ 51
    let x1 := h1 + c0; let c1 := x1 / 2 ^ 51; let a1 := x1 % 2 ^ 51
    let x2 := h2 + c1; let c2 := x2 / 2 ^ 51; let a2 := x2 % 2 ^ 51
    let x3 := h3 + c2; let c3 := x3 / 2 ^ 51; let a3 := x3 % 2 ^ 51
    let x4 := h4 + c3; let c4 := x4 / 2 ^ 51; let a4 := x4 % 2 ^ 51
    h0 + h1 * 2 ^ 51 + h2 * 2 ^ 102 + h3 * 2 ^ 153 + h4 * 2 ^ 204 =
      (a0 + c4 * 19) + a1 * 2 ^ 51 + a2 * 2 ^ 102 + a3 * 2 ^ 153 + a4 * 2 ^ 204 + c4 * X25519_P := by
  dsimp only
  rw [x_carry_chain4_nat h0 h1 h2 h3 h4]
  let x4 := h4 + (h3 + (h2 + (h1 + h0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51
  have hdm : x4 % 2 ^ 51 + 2 ^ 51 * (x4 / 2 ^ 51) = x4 := Nat.mod_add_div x4 (2 ^ 51)
  have hPow255 : (2 ^ 51 : Nat) * 2 ^ 204 = 19 + X25519_P := by decide
  have hx4Mul : x4 * 2 ^ 204 = (x4 % 2 ^ 51) * 2 ^ 204 + (x4 / 2 ^ 51) * 19 + (x4 / 2 ^ 51) * X25519_P := by
    conv => lhs; rw [← hdm]
    rw [Nat.add_mul, Nat.mul_comm (2 ^ 51) (x4 / 2 ^ 51), Nat.mul_assoc, hPow255, Nat.mul_add, Nat.add_assoc]
  change _ + x4 * 2 ^ 204 = _
  rw [hx4Mul]; simp only [Nat.add_assoc]
  have hShift : ∀ u v w : Nat, u + (v + w) = v + (u + w) := fun u v w => by
    rw [← Nat.add_assoc, Nat.add_comm u v, Nat.add_assoc]
  rw [hShift ((x4 % 2 ^ 51) * 2 ^ 204) ((x4 / 2 ^ 51) * 19),
      hShift (_ * 2 ^ 153) ((x4 / 2 ^ 51) * 19),
      hShift (_ * 2 ^ 102) ((x4 / 2 ^ 51) * 19),
      hShift (_ * 2 ^ 51) ((x4 / 2 ^ 51) * 19)]

private theorem x25519Pass_mod_and_bounds (h0 h1 h2 h3 h4 : BitVec 64)
    (hh0 : h0.toNat < 2 ^ 57) (hh1 : h1.toNat < 2 ^ 57) (hh2 : h2.toNat < 2 ^ 57)
    (hh3 : h3.toNat < 2 ^ 57) (hh4 : h4.toNat < 2 ^ 57) :
    let (a0, a1, a2, a3, a4) := x25519PassBv 19#64 h0 h1 h2 h3 h4
    x25519Val a0 a1 a2 a3 a4 % X25519_P = x25519Val h0 h1 h2 h3 h4 % X25519_P ∧
    a0.toNat = h0.toNat % 2 ^ 51 + ((h4.toNat + (h3.toNat + (h2.toNat + (h1.toNat + h0.toNat / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) * 19 ∧
    a1.toNat < 2 ^ 51 ∧ a2.toNat < 2 ^ 51 ∧ a3.toNat < 2 ^ 51 ∧ a4.toNat < 2 ^ 51 := by
  dsimp only [x25519PassBv]
  let c0 := h0 >>> 51; let a0 := h0 &&& MASK51_BV
  let x1 := h1 + c0; let c1 := x1 >>> 51; let a1 := x1 &&& MASK51_BV
  let x2 := h2 + c1; let c2 := x2 >>> 51; let a2 := x2 &&& MASK51_BV
  let x3 := h3 + c2; let c3 := x3 >>> 51; let a3 := x3 &&& MASK51_BV
  let x4 := h4 + c3; let c4 := x4 >>> 51; let a4 := x4 &&& MASK51_BV
  let a0' := a0 + c4 * 19#64
  have hc0 : c0.toNat = h0.toNat / 2 ^ 51 := bv64_srli51_toNat h0
  have ha0 : a0.toNat = h0.toNat % 2 ^ 51 := bv64_and_mask51_toNat h0
  have hc0Lt : c0.toNat < 64 := by
    rw [hc0]; exact nat_div_pow51_lt (by simpa only [show (2 ^ 57 : Nat) = 64 * 2 ^ 51 by decide] using hh0)
  have hx1 : x1.toNat = h1.toNat + c0.toNat := bv64_add_toNat_lt (by omega)
  have hc1 : c1.toNat = x1.toNat / 2 ^ 51 := bv64_srli51_toNat x1
  have ha1 : a1.toNat = x1.toNat % 2 ^ 51 := bv64_and_mask51_toNat x1
  have hc1Lt : c1.toNat < 65 := by
    rw [hc1]; apply nat_div_pow51_lt; rw [hx1]; have : (2 ^ 57 : Nat) + 64 < 65 * 2 ^ 51 := by decide
    omega
  have hx2 : x2.toNat = h2.toNat + c1.toNat := bv64_add_toNat_lt (by omega)
  have hc2 : c2.toNat = x2.toNat / 2 ^ 51 := bv64_srli51_toNat x2
  have ha2 : a2.toNat = x2.toNat % 2 ^ 51 := bv64_and_mask51_toNat x2
  have hc2Lt : c2.toNat < 65 := by
    rw [hc2]; apply nat_div_pow51_lt; rw [hx2]; have : (2 ^ 57 : Nat) + 65 < 65 * 2 ^ 51 := by decide
    omega
  have hx3 : x3.toNat = h3.toNat + c2.toNat := bv64_add_toNat_lt (by omega)
  have hc3 : c3.toNat = x3.toNat / 2 ^ 51 := bv64_srli51_toNat x3
  have ha3 : a3.toNat = x3.toNat % 2 ^ 51 := bv64_and_mask51_toNat x3
  have hc3Lt : c3.toNat < 65 := by
    rw [hc3]; apply nat_div_pow51_lt; rw [hx3]; have : (2 ^ 57 : Nat) + 65 < 65 * 2 ^ 51 := by decide
    omega
  have hx4 : x4.toNat = h4.toNat + c3.toNat := bv64_add_toNat_lt (by omega)
  have hc4 : c4.toNat = x4.toNat / 2 ^ 51 := bv64_srli51_toNat x4
  have ha4 : a4.toNat = x4.toNat % 2 ^ 51 := bv64_and_mask51_toNat x4
  have hc4Lt : c4.toNat < 65 := by
    rw [hc4]; apply nat_div_pow51_lt; rw [hx4]; have : (2 ^ 57 : Nat) + 65 < 65 * 2 ^ 51 := by decide
    omega
  have hMul19 : (c4 * 19#64).toNat = c4.toNat * 19 := by
    rw [BitVec.toNat_mul, show (19#64).toNat = 19 from rfl, Nat.mod_eq_of_lt (by omega)]
  have ha0' : a0'.toNat = a0.toNat + c4.toNat * 19 := by
    rw [bv64_add_toNat_lt (by rw [ha0, hMul19]; have := nat_mod_pow51_lt h0.toNat; omega), hMul19]
  have hAlg := x25519_pass_alg_eq h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat
  dsimp only at hAlg
  have hValEq : x25519Val h0 h1 h2 h3 h4 = x25519Val a0' a1 a2 a3 a4 + c4.toNat * X25519_P := by
    unfold x25519Val
    rw [ha0', ha0, ha1, ha2, ha3, ha4, hc4, hx4, hc3, hx3, hc2, hx2, hc1, hx1, hc0]
    exact hAlg
  refine ⟨?_, ?_, ha1 ▸ nat_mod_pow51_lt _, ha2 ▸ nat_mod_pow51_lt _, ha3 ▸ nat_mod_pow51_lt _, ha4 ▸ nat_mod_pow51_lt _⟩
  · rw [hValEq, Nat.add_mul_mod_self_right]
  · rw [ha0', ha0, hc4, hx4, hc3, hx3, hc2, hx2, hc1, hx1, hc0]

private theorem x_carry_le_one {h c : Nat} (hh : h < 2 ^ 51) (hc : c ≤ 1) : (h + c) / 2 ^ 51 ≤ 1 :=
  nat_div_pow51_le (by omega)

private theorem x_div_eq_one {h c : Nat} (hh : h < 2 ^ 51) (hc : c ≤ 1) (hd : (h + c) / 2 ^ 51 = 1) :
    h = 2 ^ 51 - 1 ∧ c = 1 ∧ (h + c) % 2 ^ 51 = 0 := by
  have hge : 2 ^ 51 ≤ h + c := by
    have hdm := Nat.mod_add_div (h + c) (2 ^ 51)
    rw [hd, Nat.mul_one] at hdm; omega
  have hhe : h = 2 ^ 51 - 1 := by omega
  have hce : c = 1 := by omega
  exact ⟨hhe, hce, by rw [hhe, hce, show 2 ^ 51 - 1 + 1 = 2 ^ 51 by decide, Nat.mod_self]⟩

private theorem x_pass2_b0_lt_pow51 {a0 a1 a2 a3 a4 : Nat}
    (ha0 : a0 < 2 ^ 51 + 1235) (ha1 : a1 < 2 ^ 51) (ha2 : a2 < 2 ^ 51) (ha3 : a3 < 2 ^ 51) (ha4 : a4 < 2 ^ 51) :
    a0 % 2 ^ 51 + ((a4 + (a3 + (a2 + (a1 + a0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) * 19 < 2 ^ 51 := by
  have hc0Le : a0 / 2 ^ 51 ≤ 1 := nat_div_pow51_le (by omega)
  have hc1Le : (a1 + a0 / 2 ^ 51) / 2 ^ 51 ≤ 1 := x_carry_le_one ha1 hc0Le
  have hc2Le : (a2 + (a1 + a0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 ≤ 1 := x_carry_le_one ha2 hc1Le
  have hc3Le : (a3 + (a2 + (a1 + a0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 ≤ 1 := x_carry_le_one ha3 hc2Le
  have hc4Le : (a4 + (a3 + (a2 + (a1 + a0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 ≤ 1 := x_carry_le_one ha4 hc3Le
  rcases Nat.eq_zero_or_pos ((a4 + (a3 + (a2 + (a1 + a0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) with hc4z | hc4pos
  · rw [hc4z, Nat.zero_mul, Nat.add_zero]; exact nat_mod_pow51_lt a0
  · have hc4 : (a4 + (a3 + (a2 + (a1 + a0 / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 = 1 := Nat.le_antisymm hc4Le hc4pos
    have hc3 := (x_div_eq_one ha4 hc3Le hc4).2.1
    have hc2 := (x_div_eq_one ha3 hc2Le hc3).2.1
    have hc1 := (x_div_eq_one ha2 hc1Le hc2).2.1
    have hc0 := (x_div_eq_one ha1 hc0Le hc1).2.1
    have hdm := Nat.mod_add_div a0 (2 ^ 51)
    rw [hc0, Nat.mul_one] at hdm
    rw [hc4, Nat.one_mul]; omega

private theorem x_step3_wrap_nat {b0 b1 b2 b3 b4 : Nat}
    (hb0 : b0 < 2 ^ 51) (hb1 : b1 < 2 ^ 51) (hb2 : b2 < 2 ^ 51) (hb3 : b3 < 2 ^ 51) (hb4 : b4 < 2 ^ 51)
    (hWrap : (b4 + (b3 + (b2 + (b1 + (b0 + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 = 1) :
    let g0 := (b0 + 19) % 2 ^ 51
    let g1 := (b1 + (b0 + 19) / 2 ^ 51) % 2 ^ 51
    let g2 := (b2 + (b1 + (b0 + 19) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51
    let g3 := (b3 + (b2 + (b1 + (b0 + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51
    let s4 := b4 + (b3 + (b2 + (b1 + (b0 + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51
    g0 < 19 ∧ g1 = 0 ∧ g2 = 0 ∧ g3 = 0 ∧ s4 = 2 ^ 51 ∧
    b0 + b1 * 2 ^ 51 + b2 * 2 ^ 102 + b3 * 2 ^ 153 + b4 * 2 ^ 204 = g0 + X25519_P := by
  dsimp only
  have hc0Le : (b0 + 19) / 2 ^ 51 ≤ 1 := nat_div_pow51_le (by omega)
  have hc1Le : (b1 + (b0 + 19) / 2 ^ 51) / 2 ^ 51 ≤ 1 := x_carry_le_one hb1 hc0Le
  have hc2Le : (b2 + (b1 + (b0 + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 ≤ 1 := x_carry_le_one hb2 hc1Le
  have hc3Le : (b3 + (b2 + (b1 + (b0 + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 ≤ 1 := x_carry_le_one hb3 hc2Le
  have ⟨hb4e, hc3e, _⟩ := x_div_eq_one hb4 hc3Le hWrap
  have ⟨hb3e, hc2e, hg3⟩ := x_div_eq_one hb3 hc2Le hc3e
  have ⟨hb2e, hc1e, hg2⟩ := x_div_eq_one hb2 hc1Le hc2e
  have ⟨hb1e, hc0e, hg1⟩ := x_div_eq_one hb1 hc0Le hc1e
  have hdm0 := Nat.mod_add_div (b0 + 19) (2 ^ 51)
  rw [hc0e, Nat.mul_one] at hdm0
  have hg0lt : (b0 + 19) % 2 ^ 51 < 19 := by omega
  have hs4eq : b4 + (b3 + (b2 + (b1 + (b0 + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 = 2 ^ 51 := by
    rw [hc3e, hb4e]
  have hSum : b0 + b1 * 2 ^ 51 + b2 * 2 ^ 102 + b3 * 2 ^ 153 + b4 * 2 ^ 204 =
      (b0 + 19) % 2 ^ 51 + X25519_P := by
    rw [hb1e, hb2e, hb3e, hb4e]
    have hUpper : (2 ^ 51 - 1) * 2 ^ 51 + (2 ^ 51 - 1) * 2 ^ 102 + (2 ^ 51 - 1) * 2 ^ 153 + (2 ^ 51 - 1) * 2 ^ 204 =
        2 ^ 255 - 2 ^ 51 := by decide
    have hXP : X25519_P + 19 = 2 ^ 255 := by decide
    omega
  exact ⟨hg0lt, hg1, hg2, hg3, hs4eq, hSum⟩

private theorem x_step3_nowrap_nat {b0 b1 b2 b3 b4 : Nat}
    (hNoWrap : (b4 + (b3 + (b2 + (b1 + (b0 + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) < 2 ^ 51) :
    b0 + b1 * 2 ^ 51 + b2 * 2 ^ 102 + b3 * 2 ^ 153 + b4 * 2 ^ 204 < X25519_P := by
  have hChain := x_carry_chain4_nat (b0 + 19) b1 b2 b3 b4
  dsimp only at hChain
  have hLe0 : (b0 + 19) % 2 ^ 51 ≤ 2 ^ 51 - 1 := Nat.le_pred_of_lt (nat_mod_pow51_lt _)
  have hLe1 : (b1 + (b0 + 19) / 2 ^ 51) % 2 ^ 51 ≤ 2 ^ 51 - 1 := Nat.le_pred_of_lt (nat_mod_pow51_lt _)
  have hLe2 : (b2 + (b1 + (b0 + 19) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51 ≤ 2 ^ 51 - 1 := Nat.le_pred_of_lt (nat_mod_pow51_lt _)
  have hLe3 : (b3 + (b2 + (b1 + (b0 + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) % 2 ^ 51 ≤ 2 ^ 51 - 1 := Nat.le_pred_of_lt (nat_mod_pow51_lt _)
  have hLe4 : b4 + (b3 + (b2 + (b1 + (b0 + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 ≤ 2 ^ 51 - 1 := Nat.le_pred_of_lt hNoWrap
  have hMax : (2 ^ 51 - 1) + (2 ^ 51 - 1) * 2 ^ 51 + (2 ^ 51 - 1) * 2 ^ 102 + (2 ^ 51 - 1) * 2 ^ 153 + (2 ^ 51 - 1) * 2 ^ 204 <
      X25519_P + 19 := by decide
  have hRhsLt := Nat.lt_of_le_of_lt
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hLe0 (Nat.mul_le_mul_right _ hLe1))
      (Nat.mul_le_mul_right _ hLe2)) (Nat.mul_le_mul_right _ hLe3)) (Nat.mul_le_mul_right _ hLe4)) hMax
  rw [← hChain] at hRhsLt; omega

private theorem base51_mod_div (a q : Nat) (ha : a < 2 ^ 51) :
    (a + q * 2 ^ 51) % 2 ^ 51 = a ∧ (a + q * 2 ^ 51) / 2 ^ 51 = q :=
  ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha],
   by rw [Nat.add_mul_div_right _ _ nat_pow51_pos, Nat.div_eq_of_lt ha, Nat.zero_add]⟩

private theorem x25519_limbs_extract_nat {b0 b1 b2 b3 b4 : Nat}
    (hb0 : b0 < 2 ^ 51) (hb1 : b1 < 2 ^ 51) (hb2 : b2 < 2 ^ 51) (hb3 : b3 < 2 ^ 51) (hb4 : b4 < 2 ^ 51) :
    let v := b0 + b1 * 2 ^ 51 + b2 * 2 ^ 102 + b3 * 2 ^ 153 + b4 * 2 ^ 204
    v % 2 ^ 51 = b0 ∧ v / 2 ^ 51 % 2 ^ 51 = b1 ∧ v / 2 ^ 102 % 2 ^ 51 = b2 ∧
    v / 2 ^ 153 % 2 ^ 51 = b3 ∧ v / 2 ^ 204 % 2 ^ 51 = b4 := by
  dsimp only
  have hv : b0 + b1 * 2 ^ 51 + b2 * 2 ^ 102 + b3 * 2 ^ 153 + b4 * 2 ^ 204 =
      b0 + (b1 + (b2 + (b3 + b4 * 2 ^ 51) * 2 ^ 51) * 2 ^ 51) * 2 ^ 51 := by
    simp only [Nat.add_mul, Nat.mul_assoc]
    rw [show (2 ^ 51 : Nat) * 2 ^ 51 = 2 ^ 102 by decide,
        show (2 ^ 51 : Nat) * 2 ^ 102 = 2 ^ 153 by decide,
        show (2 ^ 51 : Nat) * 2 ^ 153 = 2 ^ 204 by decide]
    simp only [Nat.add_assoc]
  rw [hv]
  have h0 := base51_mod_div b0 (b1 + (b2 + (b3 + b4 * 2 ^ 51) * 2 ^ 51) * 2 ^ 51) hb0
  have h1 := base51_mod_div b1 (b2 + (b3 + b4 * 2 ^ 51) * 2 ^ 51) hb1
  have h2 := base51_mod_div b2 (b3 + b4 * 2 ^ 51) hb2
  have h3 := base51_mod_div b3 b4 hb3
  have hd102 : (b0 + (b1 + (b2 + (b3 + b4 * 2 ^ 51) * 2 ^ 51) * 2 ^ 51) * 2 ^ 51) / 2 ^ 102 =
      b2 + (b3 + b4 * 2 ^ 51) * 2 ^ 51 := by
    rw [show (2 ^ 102 : Nat) = 2 ^ 51 * 2 ^ 51 by decide, ← Nat.div_div_eq_div_mul, h0.2, h1.2]
  have hd153 : (b0 + (b1 + (b2 + (b3 + b4 * 2 ^ 51) * 2 ^ 51) * 2 ^ 51) * 2 ^ 51) / 2 ^ 153 =
      b3 + b4 * 2 ^ 51 := by
    rw [show (2 ^ 153 : Nat) = 2 ^ 102 * 2 ^ 51 by decide, ← Nat.div_div_eq_div_mul, hd102, h2.2]
  have hd204 : (b0 + (b1 + (b2 + (b3 + b4 * 2 ^ 51) * 2 ^ 51) * 2 ^ 51) * 2 ^ 51) / 2 ^ 204 = b4 := by
    rw [show (2 ^ 204 : Nat) = 2 ^ 153 * 2 ^ 51 by decide, ← Nat.div_div_eq_div_mul, hd153, h3.2]
  exact ⟨h0.1, by rw [h0.2, h1.1], by rw [hd102, h2.1], by rw [hd153, h3.1], by rw [hd204, Nat.mod_eq_of_lt hb4]⟩

/-- **Pure-Kernel $\mathbb{F}_{2^{255}-19}$ Reduction Theorem (`x25519_two_pass_and_step3_exact`):**
    Two carry-fold passes + zero-`POW51` carry-bit conditional subtraction (`x25519OptStep3Bv 19#12`)
    equals exact `x25519ReduceSpec` AND agrees identically with baseline `x25519RefStep3Bv` for ALL
    56-bit unreduced input limbs `h0..h4 < 2^56`. -/
theorem x25519_two_pass_and_step3_exact (h0 h1 h2 h3 h4 : BitVec 64)
    (hh0 : h0.toNat < 2 ^ 56) (hh1 : h1.toNat < 2 ^ 56) (hh2 : h2.toNat < 2 ^ 56)
    (hh3 : h3.toNat < 2 ^ 56) (hh4 : h4.toNat < 2 ^ 56) :
    let (a0, a1, a2, a3, a4) := x25519PassBv 19#64 h0 h1 h2 h3 h4
    let (b0, b1, b2, b3, b4) := x25519PassBv 19#64 a0 a1 a2 a3 a4
    let opt := x25519OptStep3Bv 19#12 b0 b1 b2 b3 b4
    let ref := x25519RefStep3Bv b0 b1 b2 b3 b4
    opt = x25519ReduceSpec h0 h1 h2 h3 h4 ∧
    ref = opt ∧
    x25519Val opt.1 opt.2.1 opt.2.2.1 opt.2.2.2.1 opt.2.2.2.2 % X25519_P =
      x25519Val h0 h1 h2 h3 h4 % X25519_P ∧
    x25519Val opt.1 opt.2.1 opt.2.2.1 opt.2.2.2.1 opt.2.2.2.2 < X25519_P ∧
    opt.1.toNat < 2 ^ 51 ∧ opt.2.1.toNat < 2 ^ 51 ∧ opt.2.2.1.toNat < 2 ^ 51 ∧
    opt.2.2.2.1.toNat < 2 ^ 51 ∧ opt.2.2.2.2.toNat < 2 ^ 51 := by
  have hP1 := x25519Pass_mod_and_bounds h0 h1 h2 h3 h4
    (Nat.lt_trans hh0 (by decide)) (Nat.lt_trans hh1 (by decide)) (Nat.lt_trans hh2 (by decide))
    (Nat.lt_trans hh3 (by decide)) (Nat.lt_trans hh4 (by decide))
  match hp1 : x25519PassBv 19#64 h0 h1 h2 h3 h4 with
  | (a0, a1, a2, a3, a4) =>
  rw [hp1] at hP1
  dsimp only at hP1 ⊢
  rcases hP1 with ⟨hMod1, ha0Eq, ha1, ha2, ha3, ha4⟩
  have ha0Lt : a0.toNat < 2 ^ 51 + 1235 := by
    have hLim32 : (2 ^ 56 : Nat) + 32 < 33 * 2 ^ 51 := by decide
    have hLim33 : (2 ^ 56 : Nat) + 33 < 33 * 2 ^ 51 := by decide
    have hc0 : h0.toNat / 2 ^ 51 < 32 := nat_div_pow51_lt (by simpa only [show (2 ^ 56 : Nat) = 32 * 2 ^ 51 by decide] using hh0)
    have hc1 : (h1.toNat + h0.toNat / 2 ^ 51) / 2 ^ 51 < 33 := nat_div_pow51_lt (by omega)
    have hc2 : (h2.toNat + (h1.toNat + h0.toNat / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 < 33 := nat_div_pow51_lt (by omega)
    have hc3 : (h3.toNat + (h2.toNat + (h1.toNat + h0.toNat / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 < 33 := nat_div_pow51_lt (by omega)
    have hc4 : (h4.toNat + (h3.toNat + (h2.toNat + (h1.toNat + h0.toNat / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 < 33 := nat_div_pow51_lt (by omega)
    have hmod := nat_mod_pow51_lt h0.toNat
    omega
  have hP2 := x25519Pass_mod_and_bounds a0 a1 a2 a3 a4
    (Nat.lt_trans ha0Lt (by decide)) (Nat.lt_trans ha1 (by decide)) (Nat.lt_trans ha2 (by decide))
    (Nat.lt_trans ha3 (by decide)) (Nat.lt_trans ha4 (by decide))
  match hp2 : x25519PassBv 19#64 a0 a1 a2 a3 a4 with
  | (b0, b1, b2, b3, b4) =>
  rw [hp2] at hP2
  dsimp only at hP2 ⊢
  rcases hP2 with ⟨hMod2, hb0Eq, hb1, hb2, hb3, hb4⟩
  have hb0 : b0.toNat < 2 ^ 51 := hb0Eq ▸ x_pass2_b0_lt_pow51 ha0Lt ha1 ha2 ha3 ha4
  have hMod12 : x25519Val b0 b1 b2 b3 b4 % X25519_P = x25519Val h0 h1 h2 h3 h4 % X25519_P :=
    hMod2.trans hMod1
  dsimp only [x25519OptStep3Bv, x25519RefStep3Bv]
  rw [x_c19_imm_eq, x_allOnes_eq]
  have h19 : (19#64).toNat = 19 := rfl
  have hg0Raw : (b0 + 19#64).toNat = b0.toNat + 19 := by
    rw [bv64_add_toNat_lt (by rw [h19]; omega), h19]
  have hc0 : ((b0 + 19#64) >>> 51).toNat = (b0.toNat + 19) / 2 ^ 51 := by rw [bv64_srli51_toNat, hg0Raw]
  have hc0Le : ((b0 + 19#64) >>> 51).toNat ≤ 1 := by rw [hc0]; exact nat_div_pow51_le (by omega)
  have hx1 : (b1 + (b0 + 19#64) >>> 51).toNat = b1.toNat + (b0.toNat + 19) / 2 ^ 51 := by
    rw [bv64_add_toNat_lt (by omega), hc0]
  have hc1 : ((b1 + (b0 + 19#64) >>> 51) >>> 51).toNat = (b1.toNat + (b0.toNat + 19) / 2 ^ 51) / 2 ^ 51 := by
    rw [bv64_srli51_toNat, hx1]
  have hc1Le : ((b1 + (b0 + 19#64) >>> 51) >>> 51).toNat ≤ 1 := by rw [hc1]; exact x_carry_le_one hb1 (by omega)
  have hx2 : (b2 + (b1 + (b0 + 19#64) >>> 51) >>> 51).toNat = b2.toNat + (b1.toNat + (b0.toNat + 19) / 2 ^ 51) / 2 ^ 51 := by
    rw [bv64_add_toNat_lt (by omega), hc1]
  have hc2 : ((b2 + (b1 + (b0 + 19#64) >>> 51) >>> 51) >>> 51).toNat =
      (b2.toNat + (b1.toNat + (b0.toNat + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 := by rw [bv64_srli51_toNat, hx2]
  have hc2Le : ((b2 + (b1 + (b0 + 19#64) >>> 51) >>> 51) >>> 51).toNat ≤ 1 := by rw [hc2]; exact x_carry_le_one hb2 (by omega)
  have hx3 : (b3 + (b2 + (b1 + (b0 + 19#64) >>> 51) >>> 51) >>> 51).toNat =
      b3.toNat + (b2.toNat + (b1.toNat + (b0.toNat + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 := by
    rw [bv64_add_toNat_lt (by omega), hc2]
  have hc3 : ((b3 + (b2 + (b1 + (b0 + 19#64) >>> 51) >>> 51) >>> 51) >>> 51).toNat =
      (b3.toNat + (b2.toNat + (b1.toNat + (b0.toNat + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 := by
    rw [bv64_srli51_toNat, hx3]
  have hc3Le : ((b3 + (b2 + (b1 + (b0 + 19#64) >>> 51) >>> 51) >>> 51) >>> 51).toNat ≤ 1 := by
    rw [hc3]; exact x_carry_le_one hb3 (by omega)
  let s4bv := b4 + (b3 + (b2 + (b1 + (b0 + 19#64) >>> 51) >>> 51) >>> 51) >>> 51
  have hs4Nat : s4bv.toNat = b4.toNat + (b3.toNat + (b2.toNat + (b1.toNat + (b0.toNat + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 := by
    rw [bv64_add_toNat_lt (by omega), hc3]
  have hs4Le : s4bv.toNat ≤ 2 ^ 51 := by omega
  have hMaskRef := bv64_sshiftRight63_sub_pow51 s4bv hs4Le
  have hC4Nat : (s4bv >>> 51).toNat = s4bv.toNat / 2 ^ 51 := bv64_srli51_toNat s4bv
  by_cases hEq : s4bv.toNat = 2 ^ 51
  · -- Wrap case: H >= 2^255 - 19
    have hC4One : s4bv >>> 51 = 1#64 := BitVec.eq_of_toNat_eq (by rw [hC4Nat, hEq]; decide)
    have hMaskOpt : (s4bv >>> 51) + BitVec.allOnes 64 = 0#64 := by rw [hC4One]; decide
    simp only [hEq, ↓reduceIte] at hMaskRef
    have hWrapDiv : (b4.toNat + (b3.toNat + (b2.toNat + (b1.toNat + (b0.toNat + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 = 1 := by
      rw [← hs4Nat, hEq]
    have ⟨hg0lt, hg1z, hg2z, hg3z, _, hSum⟩ := x_step3_wrap_nat hb0 hb1 hb2 hb3 hb4 hWrapDiv
    have hg0Nat : ((b0 + 19#64) &&& MASK51_BV).toNat = (b0.toNat + 19) % 2 ^ 51 := by
      rw [bv64_and_mask51_toNat, hg0Raw]
    have hg1bv : (b1 + (b0 + 19#64) >>> 51) &&& MASK51_BV = 0#64 :=
      BitVec.eq_of_toNat_eq (by rw [bv64_and_mask51_toNat, hx1, hg1z]; rfl)
    have hg2bv : (b2 + (b1 + (b0 + 19#64) >>> 51) >>> 51) &&& MASK51_BV = 0#64 :=
      BitVec.eq_of_toNat_eq (by rw [bv64_and_mask51_toNat, hx2, hg2z]; rfl)
    have hg3bv : (b3 + (b2 + (b1 + (b0 + 19#64) >>> 51) >>> 51) >>> 51) &&& MASK51_BV = 0#64 :=
      BitVec.eq_of_toNat_eq (by rw [bv64_and_mask51_toNat, hx3, hg3z]; rfl)
    have hg4bv : s4bv - POW51_BV = 0#64 := by
      have hs4Eq : s4bv = POW51_BV := BitVec.eq_of_toNat_eq (by rw [hEq]; decide)
      rw [hs4Eq, BitVec.sub_self]
    rw [hMaskOpt, hMaskRef, hg1bv, hg2bv, hg3bv, hg4bv]
    simp only [BitVec.and_zero, BitVec.xor_zero, BitVec.zero_or,
               show (0#64 ^^^ BitVec.allOnes 64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
    have hRemEq : x25519Val h0 h1 h2 h3 h4 % X25519_P = (b0.toNat + 19) % 2 ^ 51 := by
      rw [← hMod12]; unfold x25519Val; rw [hSum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hg0EqOfNat : (b0 + 19#64) &&& MASK51_BV = BitVec.ofNat 64 ((b0.toNat + 19) % 2 ^ 51) :=
      BitVec.eq_of_toNat_eq (by rw [hg0Nat, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm)
    have hValOut : x25519Val ((b0 + 19#64) &&& MASK51_BV) 0#64 0#64 0#64 0#64 = (b0.toNat + 19) % 2 ^ 51 := by
      unfold x25519Val; rw [hg0Nat]; simp
    refine ⟨?_, trivial, ?_, by rw [hValOut]; omega, by rw [hg0Nat]; omega, by decide, by decide, by decide, by decide⟩
    · unfold x25519ReduceSpec; dsimp only; rw [hRemEq, hg0EqOfNat]
      have hm0 : ((b0.toNat + 19) % 2 ^ 51) % 2 ^ 51 = (b0.toNat + 19) % 2 ^ 51 := Nat.mod_eq_of_lt (by omega)
      have hd1 : ((b0.toNat + 19) % 2 ^ 51) / 2 ^ 51 = 0 := Nat.div_eq_of_lt (by omega)
      have hd2 : ((b0.toNat + 19) % 2 ^ 51) / 2 ^ 102 = 0 := Nat.div_eq_of_lt (by omega)
      have hd3 : ((b0.toNat + 19) % 2 ^ 51) / 2 ^ 153 = 0 := Nat.div_eq_of_lt (by omega)
      have hd4 : ((b0.toNat + 19) % 2 ^ 51) / 2 ^ 204 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hm0, hd1, hd2, hd3, hd4]
    · rw [hValOut, hRemEq, Nat.mod_eq_of_lt (by omega)]
  · -- No-wrap case: H < 2^255 - 19
    have hs4Lt : s4bv.toNat < 2 ^ 51 := by omega
    have hC4Zero : s4bv >>> 51 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hC4Nat, Nat.div_eq_of_lt hs4Lt]; rfl)
    have hMaskOpt : (s4bv >>> 51) + BitVec.allOnes 64 = BitVec.allOnes 64 := by rw [hC4Zero]; decide
    simp only [hEq, ↓reduceIte] at hMaskRef
    rw [hMaskOpt, hMaskRef]
    simp only [BitVec.and_allOnes, bv64_xor_cancel_r,
               show (BitVec.allOnes 64 ^^^ BitVec.allOnes 64) = 0#64 by decide,
               BitVec.and_zero, BitVec.or_zero]
    have hValLtP : x25519Val b0 b1 b2 b3 b4 < X25519_P :=
      x_step3_nowrap_nat (hs4Nat ▸ hs4Lt)
    have hRemEq : x25519Val h0 h1 h2 h3 h4 % X25519_P = x25519Val b0 b1 b2 b3 b4 := by
      rw [← hMod12, Nat.mod_eq_of_lt hValLtP]
    have ⟨he0, he1, he2, he3, he4⟩ := x25519_limbs_extract_nat hb0 hb1 hb2 hb3 hb4
    have hBvEq : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x =>
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
    refine ⟨?_, trivial, hMod12, hValLtP, hb0, hb1, hb2, hb3, hb4⟩
    unfold x25519ReduceSpec; dsimp only; rw [hRemEq]; unfold x25519Val
    rw [he0, he1, he2, he3, he4, hBvEq b0, hBvEq b1, hBvEq b2, hBvEq b3, hBvEq b4]

private theorem simBlock_x25519_pass (r0 : CallerRegs) (cFold : BitVec 64)
    (ht0 : r0.t0 = MASK51_BV) (ht1 : r0.t1 = cFold) :
    ∃ r', SimBlock x25519_pass_inss r0 r' ∧
      r'.t0 = MASK51_BV ∧ r'.t1 = cFold ∧ r'.t2 = r0.t2 ∧
      (r'.a0, r'.a1, r'.a2, r'.a3, r'.a4) = x25519PassBv cFold r0.a0 r0.a1 r0.a2 r0.a3 r0.a4 := by
  refine ⟨_,
    sim_srli g_a0 (sw_a5 _) ;; sim_and g_a0 g_t0 (sw_a0 _) ;; sim_add g_a1 g_a5 (sw_a1 _) ;;
    sim_srli g_a1 (sw_a5 _) ;; sim_and g_a1 g_t0 (sw_a1 _) ;; sim_add g_a2 g_a5 (sw_a2 _) ;;
    sim_srli g_a2 (sw_a5 _) ;; sim_and g_a2 g_t0 (sw_a2 _) ;; sim_add g_a3 g_a5 (sw_a3 _) ;;
    sim_srli g_a3 (sw_a5 _) ;; sim_and g_a3 g_t0 (sw_a3 _) ;; sim_add g_a4 g_a5 (sw_a4 _) ;;
    sim_srli g_a4 (sw_a5 _) ;; sim_and g_a4 g_t0 (sw_a4 _) ;; sim_mul g_a5 g_t1 (sw_a5 _) ;;
    sim_add g_a0 g_a5 (sw_a0 _) ;; simBlock_nil, ht0, ht1, rfl, ?_⟩
  dsimp only [x25519PassBv]; rw [ht0, ht1]; rfl

private theorem simBlock_x25519_opt_setup (r0 : CallerRegs) :
    SimBlock x25519_opt_setup_inss r0 { r0 with t0 := MASK51_BV, t1 := 19#64 } := by
  have h : SimBlock x25519_opt_setup_inss r0
      { r0 with t0 := (0#64 + (-1#12).signExtend 64) >>> 13, t1 := 0#64 + (19#12).signExtend 64 } :=
    sim_addi g_z (sw_t0 _) ;; sim_srli g_t0 (sw_t0 _) ;; sim_addi g_z (sw_t1 _) ;; simBlock_nil
  rw [x_mask51_opt_eq, x_c19_const_eq] at h; exact h

private theorem simBlock_x25519_ref_setup (r0 : CallerRegs) :
    SimBlock x25519_ref_setup_inss r0 { r0 with t0 := MASK51_BV, t1 := 19#64, t2 := POW51_BV } := by
  have h : SimBlock x25519_ref_setup_inss r0
      { r0 with
        t0 := ((0#64 + (1#12).signExtend 64) <<< 51) + (-1#12).signExtend 64,
        t1 := 0#64 + (19#12).signExtend 64,
        t2 := (0#64 + (1#12).signExtend 64) <<< 51 } :=
    sim_addi g_z (sw_t2 _) ;; sim_slli g_t2 (sw_t2 _) ;;
    sim_addi g_t2 (sw_t0 _) ;; sim_addi g_z (sw_t1 _) ;; simBlock_nil
  rw [x_pow51_ref_eq, x_mask51_ref_eq, x_c19_const_eq] at h; exact h

private theorem simBlock_x25519_opt_step3 (r0 : CallerRegs) (cImm : BitVec 12)
    (ht0 : r0.t0 = MASK51_BV) :
    ∃ r', SimBlock (.base (.addi 16#5 10#5 cImm) :: opt_x25519_step3_inss.drop 1) r0 r' ∧
      (r'.a0, r'.a1, r'.a2, r'.a3, r'.a4) = x25519OptStep3Bv cImm r0.a0 r0.a1 r0.a2 r0.a3 r0.a4 := by
  refine ⟨_,
    sim_addi g_a0 (sw_a6 _) ;; sim_srli g_a6 (sw_a5 _) ;; sim_and g_a6 g_t0 (sw_a6 _) ;;
    sim_add g_a1 g_a5 (sw_a5 _) ;; sim_srli g_a5 (sw_a5 _) ;;
    sim_add g_a2 g_a5 (sw_a5 _) ;; sim_srli g_a5 (sw_a5 _) ;;
    sim_add g_a3 g_a5 (sw_a5 _) ;; sim_srli g_a5 (sw_a5 _) ;;
    sim_add g_a4 g_a5 (sw_a5 _) ;; sim_srli g_a5 (sw_a5 _) ;;
    sim_addi g_a5 (sw_a7 _) ;;
    sim_xor g_a0 g_a6 (sw_a5 _) ;; sim_and g_a5 g_a7 (sw_a5 _) ;; sim_xor g_a6 g_a5 (sw_a0 _) ;;
    sim_and g_a1 g_a7 (sw_a1 _) ;; sim_and g_a2 g_a7 (sw_a2 _) ;;
    sim_and g_a3 g_a7 (sw_a3 _) ;; sim_and g_a4 g_a7 (sw_a4 _) ;; simBlock_nil, ?_⟩
  dsimp only [x25519OptStep3Bv]; rw [ht0]; rfl

private theorem simBlock_x25519_ref_step3 (r0 : CallerRegs)
    (ht0 : r0.t0 = MASK51_BV) (ht2 : r0.t2 = POW51_BV) :
    ∃ r', SimBlock ref_x25519_step3_inss r0 r' ∧
      (r'.a0, r'.a1, r'.a2, r'.a3, r'.a4) = x25519RefStep3Bv r0.a0 r0.a1 r0.a2 r0.a3 r0.a4 := by
  refine ⟨_,
    sim_addi g_a0 (sw_a6 _) ;; sim_srli g_a6 (sw_a5 _) ;; sim_and g_a6 g_t0 (sw_a6 _) ;;
    sim_add g_a1 g_a5 (sw_t3 _) ;; sim_srli g_t3 (sw_a5 _) ;; sim_and g_t3 g_t0 (sw_t3 _) ;;
    sim_add g_a2 g_a5 (sw_t4 _) ;; sim_srli g_t4 (sw_a5 _) ;; sim_and g_t4 g_t0 (sw_t4 _) ;;
    sim_add g_a3 g_a5 (sw_t5 _) ;; sim_srli g_t5 (sw_a5 _) ;; sim_and g_t5 g_t0 (sw_t5 _) ;;
    sim_add g_a4 g_a5 (sw_t6 _) ;; sim_sub g_t6 g_t2 (sw_t6 _) ;; sim_srai g_t6 (sw_a7 _) ;;
    sim_xori g_a7 (sw_t1 _) ;;
    sim_and g_a0 g_a7 (sw_a0 _) ;; sim_and g_a6 g_t1 (sw_a5 _) ;; sim_or g_a0 g_a5 (sw_a0 _) ;;
    sim_and g_a1 g_a7 (sw_a1 _) ;; sim_and g_t3 g_t1 (sw_a5 _) ;; sim_or g_a1 g_a5 (sw_a1 _) ;;
    sim_and g_a2 g_a7 (sw_a2 _) ;; sim_and g_t4 g_t1 (sw_a5 _) ;; sim_or g_a2 g_a5 (sw_a2 _) ;;
    sim_and g_a3 g_a7 (sw_a3 _) ;; sim_and g_t5 g_t1 (sw_a5 _) ;; sim_or g_a3 g_a5 (sw_a3 _) ;;
    sim_and g_a4 g_a7 (sw_a4 _) ;; sim_and g_t6 g_t1 (sw_a5 _) ;; sim_or g_a4 g_a5 (sw_a4 _) ;; simBlock_nil, ?_⟩
  dsimp only [x25519RefStep3Bv]; rw [ht0, ht2, x_c19_imm_eq, x_allOnes_eq]; rfl

theorem opt_x25519_fold51_valid_frame (regs : BitVec 5 → BitVec 64) (hPre : X25519FoldPre regs) :
    let init := mkRv64CallState opt_x25519_fold51_words regs
    let st' := execRv64Func 56 init
    let o0 := readReg3 st' 10#5; let o1 := readReg3 st' 11#5; let o2 := readReg3 st' 12#5
    let o3 := readReg3 st' 13#5; let o4 := readReg3 st' 14#5
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    (o0, o1, o2, o3, o4) = x25519ReduceSpec (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) ∧
    x25519Val o0 o1 o2 o3 o4 % X25519_P = x25519Val (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) % X25519_P ∧
    x25519Val o0 o1 o2 o3 o4 < X25519_P ∧
    o0.toNat < 2 ^ 51 ∧ o1.toNat < 2 ^ 51 ∧ o2.toNat < 2 ^ 51 ∧ o3.toNat < 2 ^ 51 ∧ o4.toNat < 2 ^ 51 ∧
    st'.mem = init.mem ∧
    (∀ reg : BitVec 5, isCalleeSavedReg reg = true → readReg3 st' reg = readReg3 init reg) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5, regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5, regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  have hS := simBlock_x25519_opt_setup r0
  rcases simBlock_x25519_pass { r0 with t0 := MASK51_BV, t1 := 19#64 } 19#64 rfl rfl with ⟨r1, hP1, ht01, ht11, _, hTup1⟩
  rcases simBlock_x25519_pass r1 19#64 ht01 ht11 with ⟨r2, hP2, ht02, _, _, hTup2⟩
  rcases simBlock_x25519_opt_step3 r2 19#12 ht02 with ⟨r3, hP3, hTup3⟩
  have hSim : SimBlock opt_x25519_inss r0 r3 :=
    simBlock_append (simBlock_append (simBlock_append hS hP1) hP2) hP3
  have hEx := execRv64Func_simBlock_ret opt_x25519_fold51_body opt_x25519_inss 1 r0 r3 regs
    (by decide) opt_x25519_map_decode (callerRegs_agrees_init regs) hSim hPre.1
  have hFuel : opt_x25519_fold51_body.length + 1 + 1 = 56 := rfl
  rw [hFuel] at hEx
  have hExact := x25519_two_pass_and_step3_exact (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5)
    hPre.2.1 hPre.2.2.1 hPre.2.2.2.1 hPre.2.2.2.2.1 hPre.2.2.2.2.2
  have hR3Eq : (r3.a0, r3.a1, r3.a2, r3.a3, r3.a4) =
      let (a0, a1, a2, a3, a4) := x25519PassBv 19#64 (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5)
      let (b0, b1, b2, b3, b4) := x25519PassBv 19#64 a0 a1 a2 a3 a4
      x25519OptStep3Bv 19#12 b0 b1 b2 b3 b4 := by
    rw [hTup3]
    have e0 := congrArg Prod.fst hTup1
    have e1 := congrArg (fun p => p.2.1) hTup1
    have e2 := congrArg (fun p => p.2.2.1) hTup1
    have e3 := congrArg (fun p => p.2.2.2.1) hTup1
    have e4 := congrArg (fun p => p.2.2.2.2) hTup1
    have f0 := congrArg Prod.fst hTup2
    have f1 := congrArg (fun p => p.2.1) hTup2
    have f2 := congrArg (fun p => p.2.2.1) hTup2
    have f3 := congrArg (fun p => p.2.2.2.1) hTup2
    have f4 := congrArg (fun p => p.2.2.2.2) hTup2
    dsimp only at e0 e1 e2 e3 e4 f0 f1 f2 f3 f4 ⊢
    rw [f0, f1, f2, f3, f4, e0, e1, e2, e3, e4]
  dsimp only at hExact hR3Eq hEx ⊢
  rw [opt_x25519_fold51_words_eq]
  have hOut : (readReg3 (execRv64Func 56 (mkRv64CallState (opt_x25519_fold51_body ++ [0x00008067#32]) regs)) 10#5,
               readReg3 (execRv64Func 56 (mkRv64CallState (opt_x25519_fold51_body ++ [0x00008067#32]) regs)) 11#5,
               readReg3 (execRv64Func 56 (mkRv64CallState (opt_x25519_fold51_body ++ [0x00008067#32]) regs)) 12#5,
               readReg3 (execRv64Func 56 (mkRv64CallState (opt_x25519_fold51_body ++ [0x00008067#32]) regs)) 13#5,
               readReg3 (execRv64Func 56 (mkRv64CallState (opt_x25519_fold51_body ++ [0x00008067#32]) regs)) 14#5) =
      let (a0, a1, a2, a3, a4) := x25519PassBv 19#64 (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5)
      let (b0, b1, b2, b3, b4) := x25519PassBv 19#64 a0 a1 a2 a3 a4
      x25519OptStep3Bv 19#12 b0 b1 b2 b3 b4 := by
    rw [g_a0_s hEx.2.2.2.1, g_a1_s hEx.2.2.2.1, g_a2_s hEx.2.2.2.1, g_a3_s hEx.2.2.2.1, g_a4_s hEx.2.2.2.1]
    exact hR3Eq
  have o0e := congrArg Prod.fst hOut
  have o1e := congrArg (fun p => p.2.1) hOut
  have o2e := congrArg (fun p => p.2.2.1) hOut
  have o3e := congrArg (fun p => p.2.2.2.1) hOut
  have o4e := congrArg (fun p => p.2.2.2.2) hOut
  dsimp only at o0e o1e o2e o3e o4e
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, hOut.trans hExact.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩
  · rw [o0e, o1e, o2e, o3e, o4e]; exact hExact.2.2.1
  · rw [o0e, o1e, o2e, o3e, o4e]; exact hExact.2.2.2.1
  · rw [o0e]; exact hExact.2.2.2.2.1
  · rw [o1e]; exact hExact.2.2.2.2.2.1
  · rw [o2e]; exact hExact.2.2.2.2.2.2.1
  · rw [o3e]; exact hExact.2.2.2.2.2.2.2.1
  · rw [o4e]; exact hExact.2.2.2.2.2.2.2.2

theorem ref_x25519_fold51_valid_frame (regs : BitVec 5 → BitVec 64) (hPre : X25519FoldPre regs) :
    let init := mkRv64CallState ref_x25519_fold51_words regs
    let st' := execRv64Func 69 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    (readReg3 st' 10#5, readReg3 st' 11#5, readReg3 st' 12#5, readReg3 st' 13#5, readReg3 st' 14#5) =
      x25519ReduceSpec (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) ∧
    st'.mem = init.mem ∧
    (∀ reg : BitVec 5, isCalleeSavedReg reg = true → readReg3 st' reg = readReg3 init reg) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5, regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5, regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  have hS := simBlock_x25519_ref_setup r0
  rcases simBlock_x25519_pass { r0 with t0 := MASK51_BV, t1 := 19#64, t2 := POW51_BV } 19#64 rfl rfl with
    ⟨r1, hP1, ht01, ht11, ht21, hTup1⟩
  rcases simBlock_x25519_pass r1 19#64 ht01 ht11 with ⟨r2, hP2, ht02, _, ht22, hTup2⟩
  rcases simBlock_x25519_ref_step3 r2 ht02 (ht22.trans ht21) with ⟨r3, hP3, hTup3⟩
  have hSim : SimBlock ref_x25519_inss r0 r3 :=
    simBlock_append (simBlock_append (simBlock_append hS hP1) hP2) hP3
  have hEx := execRv64Func_simBlock_ret ref_x25519_fold51_body ref_x25519_inss 1 r0 r3 regs
    (by decide) ref_x25519_map_decode (callerRegs_agrees_init regs) hSim hPre.1
  have hFuel : ref_x25519_fold51_body.length + 1 + 1 = 69 := rfl
  rw [hFuel] at hEx
  have hExact := x25519_two_pass_and_step3_exact (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5)
    hPre.2.1 hPre.2.2.1 hPre.2.2.2.1 hPre.2.2.2.2.1 hPre.2.2.2.2.2
  have hR3Eq : (r3.a0, r3.a1, r3.a2, r3.a3, r3.a4) =
      x25519ReduceSpec (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) := by
    rw [hTup3]
    have e0 := congrArg Prod.fst hTup1
    have e1 := congrArg (fun p => p.2.1) hTup1
    have e2 := congrArg (fun p => p.2.2.1) hTup1
    have e3 := congrArg (fun p => p.2.2.2.1) hTup1
    have e4 := congrArg (fun p => p.2.2.2.2) hTup1
    have f0 := congrArg Prod.fst hTup2
    have f1 := congrArg (fun p => p.2.1) hTup2
    have f2 := congrArg (fun p => p.2.2.1) hTup2
    have f3 := congrArg (fun p => p.2.2.2.1) hTup2
    have f4 := congrArg (fun p => p.2.2.2.2) hTup2
    dsimp only at e0 e1 e2 e3 e4 f0 f1 f2 f3 f4
    rw [f0, f1, f2, f3, f4, e0, e1, e2, e3, e4]
    exact hExact.2.1.trans hExact.1
  dsimp only at hEx ⊢
  rw [ref_x25519_fold51_words_eq]
  exact ⟨hEx.1, hEx.2.1, hEx.2.2.1,
         by rw [g_a0_s hEx.2.2.2.1, g_a1_s hEx.2.2.2.1, g_a2_s hEx.2.2.2.1, g_a3_s hEx.2.2.2.1, g_a4_s hEx.2.2.2.1]; exact hR3Eq,
         hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩

private theorem opt_x25519_fold51_body_alu : opt_x25519_fold51_body.all isStraightLineCtAlu = true := by
  rw [all_straightLineCtAlu_eq_dec, opt_x25519_map_decode]; decide

private theorem opt_x25519_fold51_ct_some :
    checkBlockCt (opt_x25519_fold51_body ++ [0x00008067#32]) X25519_FOLD_SECRET_MASK =
      some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) := by
  rw [checkBlockCt_eq_dec, List.map_append, opt_x25519_map_decode]
  simp only [List.map_cons, List.map_nil, dec_retP, checkBlockCtDec_append_singleton]
  have hPass : ∀ m0, m0 = X25519_FOLD_SECRET_MASK ∨ m0 = taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5] →
      checkBlockCtPrefix x25519_pass_inss m0 = some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) := by
    intro m0 hm0
    rw [show x25519_pass_inss = x25519_pass_inss.take 8 ++ x25519_pass_inss.drop 8 by rfl, checkBlockCtPrefix_append]
    rcases hm0 with rfl | rfl
    · have ha : checkBlockCtPrefix (x25519_pass_inss.take 8) X25519_FOLD_SECRET_MASK =
          some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) := by decide
      rw [ha]; dsimp only; decide
    · have ha : checkBlockCtPrefix (x25519_pass_inss.take 8) (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) =
          some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) := by decide
      rw [ha]; dsimp only; decide
  have hStep3 : checkBlockCtPrefix opt_x25519_step3_inss (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) =
      some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) := by
    rw [show opt_x25519_step3_inss = opt_x25519_step3_inss.take 10 ++ opt_x25519_step3_inss.drop 10 by rfl,
        checkBlockCtPrefix_append]
    have ha : checkBlockCtPrefix (opt_x25519_step3_inss.take 10) (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) =
        some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5]) := by decide
    rw [ha]; dsimp only; decide
  have hP : checkBlockCtPrefix opt_x25519_inss X25519_FOLD_SECRET_MASK =
      some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) := by
    unfold opt_x25519_inss
    rw [checkBlockCtPrefix_append, checkBlockCtPrefix_append, checkBlockCtPrefix_append]
    have h0 : checkBlockCtPrefix x25519_opt_setup_inss X25519_FOLD_SECRET_MASK = some X25519_FOLD_SECRET_MASK := by decide
    rw [h0]; dsimp only
    rw [hPass _ (Or.inl rfl)]; dsimp only
    rw [hPass _ (Or.inr rfl)]; dsimp only
    exact hStep3
  rw [hP]; decide

/-- **Universal Locked-PMP `LeafFuncSysCtEquiv` for RFC 7748 $\mathbb{F}_{2^{255}-19}$ 5×51-bit
    Carry-Fold Reduction (`68 → 55` insns, `-19.1%`) across ALL 5 output limbs.** -/
theorem x25519_fold51_rv64_equiv :
    LeafFuncSysCtEquiv ref_x25519_fold51_words opt_x25519_fold51_words 69 56 10#5 X25519_FOLD_SECRET_MASK X25519FoldPre ∧
    LeafFuncSysCtEquiv ref_x25519_fold51_words opt_x25519_fold51_words 69 56 11#5 X25519_FOLD_SECRET_MASK X25519FoldPre ∧
    LeafFuncSysCtEquiv ref_x25519_fold51_words opt_x25519_fold51_words 69 56 12#5 X25519_FOLD_SECRET_MASK X25519FoldPre ∧
    LeafFuncSysCtEquiv ref_x25519_fold51_words opt_x25519_fold51_words 69 56 13#5 X25519_FOLD_SECRET_MASK X25519FoldPre ∧
    LeafFuncSysCtEquiv ref_x25519_fold51_words opt_x25519_fold51_words 69 56 14#5 X25519_FOLD_SECRET_MASK X25519FoldPre ∧
    opt_x25519_fold51_words.length = 55 ∧ ref_x25519_fold51_words.length = 68 ∧
    opt_x25519_fold51_words.length < ref_x25519_fold51_words.length := by
  have hCtOk : checkBlockCtOk opt_x25519_fold51_words X25519_FOLD_SECRET_MASK = true := by
    rw [opt_x25519_fold51_words_eq]; unfold checkBlockCtOk; rw [opt_x25519_fold51_ct_some]; rfl
  have hCtTr : ∀ st1 st2 : Stage3State,
      RegLowEquiv X25519_FOLD_SECRET_MASK st1 st2 →
      st1.privMode = PRIV_M → st1.halted = false → st1.trapped = false →
      0x80000000 ≤ st1.pc.toNat → st1.pc.toNat + 4 * opt_x25519_fold51_words.length ≤ 0x80001000 →
      CtMModePmpReady st1 → CtMModePmpReady st2 →
      ctCodeAt st1.mem st1.pc opt_x25519_fold51_words → ctCodeAt st2.mem st2.pc opt_x25519_fold51_words →
      collectCtTrace opt_x25519_fold51_words.length st1 = collectCtTrace opt_x25519_fold51_words.length st2 := by
    intro st1 st2 hLow hP hH hT hLo hHi hP1 hP2 hC1 hC2
    rw [opt_x25519_fold51_words_eq] at hHi hC1 hC2 ⊢
    exact (checkLeafCt_trace_sound_pmp opt_x25519_fold51_body 0x00008067#32 0#5 1#5 0#12
      X25519_FOLD_SECRET_MASK (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5])
      st1 st2 hLow hP hH hT hLo hHi hP1 hP2 hC1 hC2
      opt_x25519_fold51_body_alu dec_retP opt_x25519_fold51_ct_some).1
  have mkEq : ∀ (outReg : BitVec 5),
      (∀ regs, X25519FoldPre regs →
        readReg3 (execRv64Func 69 (mkRv64CallState ref_x25519_fold51_words regs)) outReg =
        readReg3 (execRv64Func 56 (mkRv64CallState opt_x25519_fold51_words regs)) outReg) →
      LeafFuncSysCtEquiv ref_x25519_fold51_words opt_x25519_fold51_words 69 56 outReg
        X25519_FOLD_SECRET_MASK X25519FoldPre := by
    intro outReg hAg
    refine ⟨⟨?_, ?_⟩, hCtOk, hCtTr⟩
    · intro regs hPre
      have hA := ref_x25519_fold51_valid_frame regs hPre
      have hB := opt_x25519_fold51_valid_frame regs hPre
      dsimp only at hA hB ⊢
      exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1, hAg regs hPre,
             fun r hr => ⟨hA.2.2.2.2.2.1 r hr, hB.2.2.2.2.2.2.2.2.2.2.2.2.1 r hr⟩,
             fun a _ => congrFun hA.2.2.2.2.1 a,
             fun a _ => congrFun hB.2.2.2.2.2.2.2.2.2.2.2.1 a⟩
    · intro regs hPre
      exact ⟨(ref_x25519_fold51_valid_frame regs hPre).2.2.2.2.2.2,
             (opt_x25519_fold51_valid_frame regs hPre).2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨mkEq 10#5 (fun regs hPre =>
            (congrArg Prod.fst (ref_x25519_fold51_valid_frame regs hPre).2.2.2.1).trans
              (congrArg Prod.fst (opt_x25519_fold51_valid_frame regs hPre).2.2.2.1).symm),
          mkEq 11#5 (fun regs hPre =>
            (congrArg (fun p => p.2.1) (ref_x25519_fold51_valid_frame regs hPre).2.2.2.1).trans
              (congrArg (fun p => p.2.1) (opt_x25519_fold51_valid_frame regs hPre).2.2.2.1).symm),
          mkEq 12#5 (fun regs hPre =>
            (congrArg (fun p => p.2.2.1) (ref_x25519_fold51_valid_frame regs hPre).2.2.2.1).trans
              (congrArg (fun p => p.2.2.1) (opt_x25519_fold51_valid_frame regs hPre).2.2.2.1).symm),
          mkEq 13#5 (fun regs hPre =>
            (congrArg (fun p => p.2.2.2.1) (ref_x25519_fold51_valid_frame regs hPre).2.2.2.1).trans
              (congrArg (fun p => p.2.2.2.1) (opt_x25519_fold51_valid_frame regs hPre).2.2.2.1).symm),
          mkEq 14#5 (fun regs hPre =>
            (congrArg (fun p => p.2.2.2.2) (ref_x25519_fold51_valid_frame regs hPre).2.2.2.1).trans
              (congrArg (fun p => p.2.2.2.2) (opt_x25519_fold51_valid_frame regs hPre).2.2.2.1).symm),
          rfl, rfl, by decide⟩

/-! ### Section 5: NIST FIPS 202 `Keccak-f[1600]` $\chi$ 5-Lane Row (`21 → 16`) & $\theta$ Parity (`11 → 9`) -/

/-- Exact FIPS 202 §3.2.4 Keccak-f[1600] 5-lane nonlinear $\chi$ row mixing specification. -/
def keccakChiRowSpec (a0 a1 a2 a3 a4 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  (a0 ^^^ ((~~~a1) &&& a2),
   a1 ^^^ ((~~~a2) &&& a3),
   a2 ^^^ ((~~~a3) &&& a4),
   a3 ^^^ ((~~~a4) &&& a0),
   a4 ^^^ ((~~~a0) &&& a1))

def KECCAK_CHI_SECRET_MASK : TaintMask := taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5]

/-- Short RV64IM Keccak-f[1600] 5-lane $\chi$ row (16 insns / 64 B, 10 regs `a0..a7`, `t0`, `t1`): all five
    terms `~a & b` first, so that no lane has to be copied. -/
def opt_keccak_chi_words : List (BitVec 32) := [
  0xFFF5C793#32,  -- +00: xori a5, a1, -1
  0x00C7F7B3#32,  -- +04: and a5, a5, a2
  0xFFF64813#32,  -- +08: xori a6, a2, -1
  0x00D87833#32,  -- +0c: and a6, a6, a3
  0xFFF6C893#32,  -- +10: xori a7, a3, -1
  0x00E8F8B3#32,  -- +14: and a7, a7, a4
  0xFFF74293#32,  -- +18: xori t0, a4, -1
  0x00A2F2B3#32,  -- +1c: and t0, t0, a0
  0xFFF54313#32,  -- +20: xori t1, a0, -1
  0x00B37333#32,  -- +24: and t1, t1, a1
  0x00F54533#32,  -- +28: xor a0, a0, a5
  0x0105C5B3#32,  -- +2c: xor a1, a1, a6
  0x01164633#32,  -- +30: xor a2, a2, a7
  0x0056C6B3#32,  -- +34: xor a3, a3, t0
  0x00674733#32,  -- +38: xor a4, a4, t1
  0x00008067#32   -- +3c: ret
]

/-- Baseline RV64IM Keccak-f[1600] 5-lane $\chi$ row (21 insns / 84 B, 11 regs). -/
def ref_keccak_chi_words : List (BitVec 32) := [
  0x00050293#32, 0x00058313#32, 0x00060393#32, 0x00068E13#32, 0x00070E93#32,
  0xFFF34793#32, 0x0077F7B3#32, 0x00F2C533#32,
  0xFFF3C793#32, 0x01C7F7B3#32, 0x00F345B3#32,
  0xFFFE4793#32, 0x01D7F7B3#32, 0x00F3C633#32,
  0xFFFEC793#32, 0x0057F7B3#32, 0x00FE46B3#32,
  0xFFF2C793#32, 0x0067F7B3#32, 0x00FEC733#32,
  0x00008067#32
]

private def opt_keccak_chi_body : List (BitVec 32) := opt_keccak_chi_words.take 15
private def ref_keccak_chi_body : List (BitVec 32) := ref_keccak_chi_words.take 20
private theorem opt_keccak_chi_words_eq : opt_keccak_chi_words = opt_keccak_chi_body ++ [0x00008067#32] := rfl
private theorem ref_keccak_chi_words_eq : ref_keccak_chi_words = ref_keccak_chi_body ++ [0x00008067#32] := rfl

private theorem dec_kc_00 : decodeStage3 0xFFF5C793#32 = .base (.xori 15#5 11#5 (-1#12)) := by decide
private theorem dec_kc_01 : decodeStage3 0x00C7F7B3#32 = .base (.and 15#5 15#5 12#5) := by decide
private theorem dec_kc_02 : decodeStage3 0xFFF64813#32 = .base (.xori 16#5 12#5 (-1#12)) := by decide
private theorem dec_kc_03 : decodeStage3 0x00D87833#32 = .base (.and 16#5 16#5 13#5) := by decide
private theorem dec_kc_04 : decodeStage3 0xFFF6C893#32 = .base (.xori 17#5 13#5 (-1#12)) := by decide
private theorem dec_kc_05 : decodeStage3 0x00E8F8B3#32 = .base (.and 17#5 17#5 14#5) := by decide
private theorem dec_kc_06 : decodeStage3 0xFFF74293#32 = .base (.xori 5#5 14#5 (-1#12)) := by decide
private theorem dec_kc_07 : decodeStage3 0x00A2F2B3#32 = .base (.and 5#5 5#5 10#5) := by decide
private theorem dec_kc_08 : decodeStage3 0xFFF54313#32 = .base (.xori 6#5 10#5 (-1#12)) := by decide
private theorem dec_kc_09 : decodeStage3 0x00B37333#32 = .base (.and 6#5 6#5 11#5) := by decide
private theorem dec_kc_10 : decodeStage3 0x00F54533#32 = .base (.xor 10#5 10#5 15#5) := by decide
private theorem dec_kc_11 : decodeStage3 0x0105C5B3#32 = .base (.xor 11#5 11#5 16#5) := by decide
private theorem dec_kc_12 : decodeStage3 0x01164633#32 = .base (.xor 12#5 12#5 17#5) := by decide
private theorem dec_kc_13 : decodeStage3 0x0056C6B3#32 = .base (.xor 13#5 13#5 5#5) := by decide
private theorem dec_kc_14 : decodeStage3 0x00674733#32 = .base (.xor 14#5 14#5 6#5) := by decide

private theorem dec_kcr_m0   : decodeStage3 0x00050293#32 = .base (.addi 5#5 10#5 0#12) := by decide
private theorem dec_kcr_m1   : decodeStage3 0x00058313#32 = .base (.addi 6#5 11#5 0#12) := by decide
private theorem dec_kcr_m2   : decodeStage3 0x00060393#32 = .base (.addi 7#5 12#5 0#12) := by decide
private theorem dec_kcr_m3   : decodeStage3 0x00068E13#32 = .base (.addi 28#5 13#5 0#12) := by decide
private theorem dec_kcr_m4   : decodeStage3 0x00070E93#32 = .base (.addi 29#5 14#5 0#12) := by decide
private theorem dec_kcr_n1   : decodeStage3 0xFFF34793#32 = .base (.xori 15#5 6#5 (-1#12)) := by decide
private theorem dec_kcr_a2   : decodeStage3 0x0077F7B3#32 = .base (.and 15#5 15#5 7#5) := by decide
private theorem dec_kcr_x0   : decodeStage3 0x00F2C533#32 = .base (.xor 10#5 5#5 15#5) := by decide
private theorem dec_kcr_n2   : decodeStage3 0xFFF3C793#32 = .base (.xori 15#5 7#5 (-1#12)) := by decide
private theorem dec_kcr_a3   : decodeStage3 0x01C7F7B3#32 = .base (.and 15#5 15#5 28#5) := by decide
private theorem dec_kcr_x1   : decodeStage3 0x00F345B3#32 = .base (.xor 11#5 6#5 15#5) := by decide
private theorem dec_kcr_n3   : decodeStage3 0xFFFE4793#32 = .base (.xori 15#5 28#5 (-1#12)) := by decide
private theorem dec_kcr_a4   : decodeStage3 0x01D7F7B3#32 = .base (.and 15#5 15#5 29#5) := by decide
private theorem dec_kcr_x2   : decodeStage3 0x00F3C633#32 = .base (.xor 12#5 7#5 15#5) := by decide
private theorem dec_kcr_n4   : decodeStage3 0xFFFEC793#32 = .base (.xori 15#5 29#5 (-1#12)) := by decide
private theorem dec_kcr_a0   : decodeStage3 0x0057F7B3#32 = .base (.and 15#5 15#5 5#5) := by decide
private theorem dec_kcr_x3   : decodeStage3 0x00FE46B3#32 = .base (.xor 13#5 28#5 15#5) := by decide
private theorem dec_kcr_n0   : decodeStage3 0xFFF2C793#32 = .base (.xori 15#5 5#5 (-1#12)) := by decide
private theorem dec_kcr_a1   : decodeStage3 0x0067F7B3#32 = .base (.and 15#5 15#5 6#5) := by decide
private theorem dec_kcr_x4   : decodeStage3 0x00FEC733#32 = .base (.xor 14#5 29#5 15#5) := by decide

private def opt_keccak_chi_inss : List Stage3Instr := [
  .base (.xori 15#5 11#5 (-1#12)), .base (.and 15#5 15#5 12#5), .base (.xori 16#5 12#5 (-1#12)),
  .base (.and 16#5 16#5 13#5), .base (.xori 17#5 13#5 (-1#12)), .base (.and 17#5 17#5 14#5),
  .base (.xori 5#5 14#5 (-1#12)), .base (.and 5#5 5#5 10#5), .base (.xori 6#5 10#5 (-1#12)),
  .base (.and 6#5 6#5 11#5), .base (.xor 10#5 10#5 15#5), .base (.xor 11#5 11#5 16#5),
  .base (.xor 12#5 12#5 17#5), .base (.xor 13#5 13#5 5#5), .base (.xor 14#5 14#5 6#5)
]

private def ref_keccak_chi_inss : List Stage3Instr := [
  .base (.addi 5#5 10#5 0#12), .base (.addi 6#5 11#5 0#12), .base (.addi 7#5 12#5 0#12),
  .base (.addi 28#5 13#5 0#12), .base (.addi 29#5 14#5 0#12),
  .base (.xori 15#5 6#5 (-1#12)), .base (.and 15#5 15#5 7#5), .base (.xor 10#5 5#5 15#5),
  .base (.xori 15#5 7#5 (-1#12)), .base (.and 15#5 15#5 28#5), .base (.xor 11#5 6#5 15#5),
  .base (.xori 15#5 28#5 (-1#12)), .base (.and 15#5 15#5 29#5), .base (.xor 12#5 7#5 15#5),
  .base (.xori 15#5 29#5 (-1#12)), .base (.and 15#5 15#5 5#5), .base (.xor 13#5 28#5 15#5),
  .base (.xori 15#5 5#5 (-1#12)), .base (.and 15#5 15#5 6#5), .base (.xor 14#5 29#5 15#5)
]

private theorem opt_keccak_chi_map_decode : opt_keccak_chi_body.map decodeStage3 = opt_keccak_chi_inss := by
  simp only [opt_keccak_chi_body, opt_keccak_chi_words, opt_keccak_chi_inss, List.take, List.map_cons, List.map_nil,
    dec_kc_00, dec_kc_01, dec_kc_02, dec_kc_03, dec_kc_04, dec_kc_05, dec_kc_06, dec_kc_07, dec_kc_08,
    dec_kc_09, dec_kc_10, dec_kc_11, dec_kc_12, dec_kc_13, dec_kc_14]

private theorem ref_keccak_chi_map_decode : ref_keccak_chi_body.map decodeStage3 = ref_keccak_chi_inss := by
  simp only [ref_keccak_chi_body, ref_keccak_chi_words, ref_keccak_chi_inss, List.take, List.map_cons, List.map_nil,
    dec_kcr_m0, dec_kcr_m1, dec_kcr_m2, dec_kcr_m3, dec_kcr_m4,
    dec_kcr_n1, dec_kcr_a2, dec_kcr_x0, dec_kcr_n2, dec_kcr_a3, dec_kcr_x1,
    dec_kcr_n3, dec_kcr_a4, dec_kcr_x2, dec_kcr_n4, dec_kcr_a0, dec_kcr_x3,
    dec_kcr_n0, dec_kcr_a1, dec_kcr_x4]

private theorem simBlock_opt_keccak_chi (r0 : CallerRegs) :
    ∃ r', SimBlock opt_keccak_chi_inss r0 r' ∧
      (r'.a0, r'.a1, r'.a2, r'.a3, r'.a4) = keccakChiRowSpec r0.a0 r0.a1 r0.a2 r0.a3 r0.a4 := by
  refine ⟨_,
    sim_xori g_a1 (sw_a5 _) ;; sim_and g_a5 g_a2 (sw_a5 _) ;; sim_xori g_a2 (sw_a6 _) ;;
    sim_and g_a6 g_a3 (sw_a6 _) ;; sim_xori g_a3 (sw_a7 _) ;; sim_and g_a7 g_a4 (sw_a7 _) ;;
    sim_xori g_a4 (sw_t0 _) ;; sim_and g_t0 g_a0 (sw_t0 _) ;; sim_xori g_a0 (sw_t1 _) ;;
    sim_and g_t1 g_a1 (sw_t1 _) ;; sim_xor g_a0 g_a5 (sw_a0 _) ;; sim_xor g_a1 g_a6 (sw_a1 _) ;;
    sim_xor g_a2 g_a7 (sw_a2 _) ;; sim_xor g_a3 g_t0 (sw_a3 _) ;; sim_xor g_a4 g_t1 (sw_a4 _) ;;
    simBlock_nil, ?_⟩
  dsimp only [keccakChiRowSpec]
  simp only [bv64_xor_allOnes_imm]

private theorem simBlock_ref_keccak_chi (r0 : CallerRegs) :
    ∃ r', SimBlock ref_keccak_chi_inss r0 r' ∧
      (r'.a0, r'.a1, r'.a2, r'.a3, r'.a4) = keccakChiRowSpec r0.a0 r0.a1 r0.a2 r0.a3 r0.a4 := by
  refine ⟨_,
    sim_addi g_a0 (sw_t0 _) ;; sim_addi g_a1 (sw_t1 _) ;; sim_addi g_a2 (sw_t2 _) ;;
    sim_addi g_a3 (sw_t3 _) ;; sim_addi g_a4 (sw_t4 _) ;;
    sim_xori g_t1 (sw_a5 _) ;; sim_and g_a5 g_t2 (sw_a5 _) ;; sim_xor g_t0 g_a5 (sw_a0 _) ;;
    sim_xori g_t2 (sw_a5 _) ;; sim_and g_a5 g_t3 (sw_a5 _) ;; sim_xor g_t1 g_a5 (sw_a1 _) ;;
    sim_xori g_t3 (sw_a5 _) ;; sim_and g_a5 g_t4 (sw_a5 _) ;; sim_xor g_t2 g_a5 (sw_a2 _) ;;
    sim_xori g_t4 (sw_a5 _) ;; sim_and g_a5 g_t0 (sw_a5 _) ;; sim_xor g_t3 g_a5 (sw_a3 _) ;;
    sim_xori g_t0 (sw_a5 _) ;; sim_and g_a5 g_t1 (sw_a5 _) ;; sim_xor g_t4 g_a5 (sw_a4 _) ;; simBlock_nil, ?_⟩
  dsimp only [keccakChiRowSpec]
  simp only [bv64_add_zero_imm, bv64_xor_allOnes_imm]

theorem opt_keccak_chi_valid_frame (regs : BitVec 5 → BitVec 64) (hRa : regs 1#5 = RustcValidation.RET_ADDR) :
    let init := mkRv64CallState opt_keccak_chi_words regs
    let st' := execRv64Func 19 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    (readReg3 st' 10#5, readReg3 st' 11#5, readReg3 st' 12#5, readReg3 st' 13#5, readReg3 st' 14#5) =
      keccakChiRowSpec (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) ∧
    st'.mem = init.mem ∧
    (∀ reg : BitVec 5, isCalleeSavedReg reg = true → readReg3 st' reg = readReg3 init reg) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5, regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5, regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  rcases simBlock_opt_keccak_chi r0 with ⟨r1, hSim, hTup⟩
  have hEx := execRv64Func_simBlock_ret opt_keccak_chi_body opt_keccak_chi_inss 3 r0 r1 regs
    (by decide) opt_keccak_chi_map_decode (callerRegs_agrees_init regs) hSim hRa
  have hFuel : opt_keccak_chi_body.length + 1 + 3 = 19 := rfl
  rw [hFuel] at hEx
  dsimp only at hEx ⊢
  rw [opt_keccak_chi_words_eq]
  exact ⟨hEx.1, hEx.2.1, hEx.2.2.1,
         by rw [g_a0_s hEx.2.2.2.1, g_a1_s hEx.2.2.2.1, g_a2_s hEx.2.2.2.1, g_a3_s hEx.2.2.2.1, g_a4_s hEx.2.2.2.1]; exact hTup,
         hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩

theorem ref_keccak_chi_valid_frame (regs : BitVec 5 → BitVec 64) (hRa : regs 1#5 = RustcValidation.RET_ADDR) :
    let init := mkRv64CallState ref_keccak_chi_words regs
    let st' := execRv64Func 22 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    (readReg3 st' 10#5, readReg3 st' 11#5, readReg3 st' 12#5, readReg3 st' 13#5, readReg3 st' 14#5) =
      keccakChiRowSpec (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) ∧
    st'.mem = init.mem ∧
    (∀ reg : BitVec 5, isCalleeSavedReg reg = true → readReg3 st' reg = readReg3 init reg) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5, regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5, regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  rcases simBlock_ref_keccak_chi r0 with ⟨r1, hSim, hTup⟩
  have hEx := execRv64Func_simBlock_ret ref_keccak_chi_body ref_keccak_chi_inss 1 r0 r1 regs
    (by decide) ref_keccak_chi_map_decode (callerRegs_agrees_init regs) hSim hRa
  have hFuel : ref_keccak_chi_body.length + 1 + 1 = 22 := rfl
  rw [hFuel] at hEx
  dsimp only at hEx ⊢
  rw [ref_keccak_chi_words_eq]
  exact ⟨hEx.1, hEx.2.1, hEx.2.2.1,
         by rw [g_a0_s hEx.2.2.2.1, g_a1_s hEx.2.2.2.1, g_a2_s hEx.2.2.2.1, g_a3_s hEx.2.2.2.1, g_a4_s hEx.2.2.2.1]; exact hTup,
         hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩

private theorem opt_keccak_chi_body_alu : opt_keccak_chi_body.all isStraightLineCtAlu = true := by
  rw [all_straightLineCtAlu_eq_dec, opt_keccak_chi_map_decode]; decide

private theorem opt_keccak_chi_ct_some :
    checkBlockCt (opt_keccak_chi_body ++ [0x00008067#32]) KECCAK_CHI_SECRET_MASK =
      some (taintMaskOf [5#5, 6#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) := by
  rw [checkBlockCt_eq_dec, List.map_append, opt_keccak_chi_map_decode]
  simp only [List.map_cons, List.map_nil, dec_retP, checkBlockCtDec_append_singleton]
  have hP : checkBlockCtPrefix opt_keccak_chi_inss KECCAK_CHI_SECRET_MASK =
      some (taintMaskOf [5#5, 6#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) := by
    have hSplit : opt_keccak_chi_inss = opt_keccak_chi_inss.take 8 ++ opt_keccak_chi_inss.drop 8 := rfl
    rw [hSplit, checkBlockCtPrefix_append]
    have h1 : checkBlockCtPrefix (opt_keccak_chi_inss.take 8) KECCAK_CHI_SECRET_MASK =
        some (taintMaskOf [5#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) := by decide
    rw [h1]; decide
  rw [hP]; decide

/-- **Universal Single-Lane Keccak $\chi$ Projection (`keccak_chi_lane_rv64_equiv`):**
    For ALL `a0, a1, a2 : BitVec 64` (and arbitrary remaining lanes), output `a0` equals
    `a0 ^^^ ((~~~a1) &&& a2)` under locked-PMP `LeafFuncSysCtEquiv`. -/
theorem keccak_chi_lane_rv64_equiv :
    (∀ regs : BitVec 5 → BitVec 64, regs 1#5 = RustcValidation.RET_ADDR →
      readReg3 (execRv64Func 19 (mkRv64CallState opt_keccak_chi_words regs)) 10#5 =
        regs 10#5 ^^^ ((~~~(regs 11#5)) &&& regs 12#5)) ∧
    LeafFuncSysCtEquiv ref_keccak_chi_words opt_keccak_chi_words 22 19 10#5
      KECCAK_CHI_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  refine ⟨fun regs hRa => congrArg Prod.fst (opt_keccak_chi_valid_frame regs hRa).2.2.2.1, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · intro regs hRa
    have hA := ref_keccak_chi_valid_frame regs hRa
    have hB := opt_keccak_chi_valid_frame regs hRa
    dsimp only at hA hB ⊢
    exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
           (congrArg Prod.fst hA.2.2.2.1).trans (congrArg Prod.fst hB.2.2.2.1).symm,
           fun r hr => ⟨hA.2.2.2.2.2.1 r hr, hB.2.2.2.2.2.1 r hr⟩,
           fun a _ => congrFun hA.2.2.2.2.1 a,
           fun a _ => congrFun hB.2.2.2.2.1 a⟩
  · intro regs hRa
    exact ⟨(ref_keccak_chi_valid_frame regs hRa).2.2.2.2.2.2,
           (opt_keccak_chi_valid_frame regs hRa).2.2.2.2.2.2⟩
  · rw [opt_keccak_chi_words_eq]; unfold checkBlockCtOk; rw [opt_keccak_chi_ct_some]; rfl
  · intro st1 st2 hLow hP hH hT hLo hHi hP1 hP2 hC1 hC2
    rw [opt_keccak_chi_words_eq] at hHi hC1 hC2 ⊢
    exact (checkLeafCt_trace_sound_pmp opt_keccak_chi_body 0x00008067#32 0#5 1#5 0#12
      KECCAK_CHI_SECRET_MASK (taintMaskOf [5#5, 6#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5])
      st1 st2 hLow hP hH hT hLo hHi hP1 hP2 hC1 hC2
      opt_keccak_chi_body_alu dec_retP opt_keccak_chi_ct_some).1

/-- **Full 5-Lane Universal Locked-PMP `LeafFuncSysCtEquiv` for Keccak-f[1600] $\chi$ Row (`21 → 16` insns).** -/
theorem keccak_chi_row_rv64_equiv :
    LeafFuncSysCtEquiv ref_keccak_chi_words opt_keccak_chi_words 22 19 10#5 KECCAK_CHI_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncSysCtEquiv ref_keccak_chi_words opt_keccak_chi_words 22 19 11#5 KECCAK_CHI_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncSysCtEquiv ref_keccak_chi_words opt_keccak_chi_words 22 19 12#5 KECCAK_CHI_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncSysCtEquiv ref_keccak_chi_words opt_keccak_chi_words 22 19 13#5 KECCAK_CHI_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncSysCtEquiv ref_keccak_chi_words opt_keccak_chi_words 22 19 14#5 KECCAK_CHI_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    opt_keccak_chi_words.length = 16 ∧ ref_keccak_chi_words.length = 21 ∧
    opt_keccak_chi_words.length < ref_keccak_chi_words.length := by
  have mkEq : ∀ (outReg : BitVec 5),
      (∀ regs, regs 1#5 = RustcValidation.RET_ADDR →
        readReg3 (execRv64Func 22 (mkRv64CallState ref_keccak_chi_words regs)) outReg =
        readReg3 (execRv64Func 19 (mkRv64CallState opt_keccak_chi_words regs)) outReg) →
      LeafFuncSysCtEquiv ref_keccak_chi_words opt_keccak_chi_words 22 19 outReg
        KECCAK_CHI_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
    intro outReg hAg
    refine ⟨⟨?_, ?_⟩, keccak_chi_lane_rv64_equiv.2.2.1, keccak_chi_lane_rv64_equiv.2.2.2⟩
    · intro regs hRa
      have hA := ref_keccak_chi_valid_frame regs hRa
      have hB := opt_keccak_chi_valid_frame regs hRa
      dsimp only at hA hB ⊢
      exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1, hAg regs hRa,
             fun r hr => ⟨hA.2.2.2.2.2.1 r hr, hB.2.2.2.2.2.1 r hr⟩,
             fun a _ => congrFun hA.2.2.2.2.1 a,
             fun a _ => congrFun hB.2.2.2.2.1 a⟩
    · intro regs hRa
      exact ⟨(ref_keccak_chi_valid_frame regs hRa).2.2.2.2.2.2,
             (opt_keccak_chi_valid_frame regs hRa).2.2.2.2.2.2⟩
  refine ⟨keccak_chi_lane_rv64_equiv.2,
          mkEq 11#5 (fun regs hRa => (congrArg (fun p => p.2.1) (ref_keccak_chi_valid_frame regs hRa).2.2.2.1).trans
            (congrArg (fun p => p.2.1) (opt_keccak_chi_valid_frame regs hRa).2.2.2.1).symm),
          mkEq 12#5 (fun regs hRa => (congrArg (fun p => p.2.2.1) (ref_keccak_chi_valid_frame regs hRa).2.2.2.1).trans
            (congrArg (fun p => p.2.2.1) (opt_keccak_chi_valid_frame regs hRa).2.2.2.1).symm),
          mkEq 13#5 (fun regs hRa => (congrArg (fun p => p.2.2.2.1) (ref_keccak_chi_valid_frame regs hRa).2.2.2.1).trans
            (congrArg (fun p => p.2.2.2.1) (opt_keccak_chi_valid_frame regs hRa).2.2.2.1).symm),
          mkEq 14#5 (fun regs hRa => (congrArg (fun p => p.2.2.2.2) (ref_keccak_chi_valid_frame regs hRa).2.2.2.1).trans
            (congrArg (fun p => p.2.2.2.2) (opt_keccak_chi_valid_frame regs hRa).2.2.2.1).symm),
          rfl, rfl, by decide⟩

/-! #### FIPS 202 Keccak-f[1600] $\theta$ Column-Parity & $D$-Step (`keccak_theta_d_step`, `11 → 9` insns, `-18.2%`) -/

def rotl64_1 (x : BitVec 64) : BitVec 64 := (x <<< 1) ||| (x >>> 63)

def keccakThetaDSpec (s0 s1 s2 s3 s4 cPrev : BitVec 64) : BitVec 64 × BitVec 64 :=
  let c := (((s0 ^^^ s1) ^^^ s2) ^^^ s3) ^^^ s4
  (c, cPrev ^^^ rotl64_1 c)

def KECCAK_THETA_SECRET_MASK : TaintMask := taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]

/-- Superoptimized RV64IM Keccak-f[1600] $\theta$ column-parity + $D_x$ step (9 insns / 36 B, 6 regs `a0..a5`). -/
def opt_keccak_theta_words : List (BitVec 32) := [
  0x00B54533#32,  -- +00: xor a0, a0, a1
  0x00D64633#32,  -- +04: xor a2, a2, a3
  0x00E54533#32,  -- +08: xor a0, a0, a4
  0x00C54533#32,  -- +0c: xor a0, a0, a2
  0x00151593#32,  -- +10: slli a1, a0, 1
  0x03F55613#32,  -- +14: srli a2, a0, 63
  0x00C5E5B3#32,  -- +18: or a1, a1, a2
  0x00B7C5B3#32,  -- +1c: xor a1, a5, a1
  0x00008067#32   -- +20: ret
]

/-- Baseline RV64IM Keccak-f[1600] $\theta$ column-parity + $D_x$ step (11 insns / 44 B, 9 regs). -/
def ref_keccak_theta_words : List (BitVec 32) := [
  0x00B54833#32, 0x00C84833#32, 0x00D84833#32, 0x00E84833#32,
  0x00181893#32, 0x03F85293#32, 0x0058E8B3#32, 0x0117C8B3#32,
  0x00080513#32, 0x00088593#32,
  0x00008067#32
]

private def opt_keccak_theta_body : List (BitVec 32) := opt_keccak_theta_words.take 8
private def ref_keccak_theta_body : List (BitVec 32) := ref_keccak_theta_words.take 10
private theorem opt_keccak_theta_words_eq : opt_keccak_theta_words = opt_keccak_theta_body ++ [0x00008067#32] := rfl
private theorem ref_keccak_theta_words_eq : ref_keccak_theta_words = ref_keccak_theta_body ++ [0x00008067#32] := rfl

private theorem dec_kt_x01   : decodeStage3 0x00B54533#32 = .base (.xor 10#5 10#5 11#5) := by decide
private theorem dec_kt_x23   : decodeStage3 0x00D64633#32 = .base (.xor 12#5 12#5 13#5) := by decide
private theorem dec_kt_x04   : decodeStage3 0x00E54533#32 = .base (.xor 10#5 10#5 14#5) := by decide
private theorem dec_kt_x02   : decodeStage3 0x00C54533#32 = .base (.xor 10#5 10#5 12#5) := by decide
private theorem dec_kt_sll1  : decodeStage3 0x00151593#32 = .base (.slli 11#5 10#5 1#6) := by decide
private theorem dec_kt_srl63 : decodeStage3 0x03F55613#32 = .base (.srli 12#5 10#5 63#6) := by decide
private theorem dec_kt_or12  : decodeStage3 0x00C5E5B3#32 = .base (.or 11#5 11#5 12#5) := by decide
private theorem dec_kt_x51   : decodeStage3 0x00B7C5B3#32 = .base (.xor 11#5 15#5 11#5) := by decide

private theorem dec_ktr_x01  : decodeStage3 0x00B54833#32 = .base (.xor 16#5 10#5 11#5) := by decide
private theorem dec_ktr_x62  : decodeStage3 0x00C84833#32 = .base (.xor 16#5 16#5 12#5) := by decide
private theorem dec_ktr_x63  : decodeStage3 0x00D84833#32 = .base (.xor 16#5 16#5 13#5) := by decide
private theorem dec_ktr_x64  : decodeStage3 0x00E84833#32 = .base (.xor 16#5 16#5 14#5) := by decide
private theorem dec_ktr_sll  : decodeStage3 0x00181893#32 = .base (.slli 17#5 16#5 1#6) := by decide
private theorem dec_ktr_srl  : decodeStage3 0x03F85293#32 = .base (.srli 5#5 16#5 63#6) := by decide
private theorem dec_ktr_or   : decodeStage3 0x0058E8B3#32 = .base (.or 17#5 17#5 5#5) := by decide
private theorem dec_ktr_x57  : decodeStage3 0x0117C8B3#32 = .base (.xor 17#5 15#5 17#5) := by decide
private theorem dec_ktr_m17  : decodeStage3 0x00088593#32 = .base (.addi 11#5 17#5 0#12) := by decide

private def opt_keccak_theta_inss : List Stage3Instr := [
  .base (.xor 10#5 10#5 11#5), .base (.xor 12#5 12#5 13#5),
  .base (.xor 10#5 10#5 14#5), .base (.xor 10#5 10#5 12#5),
  .base (.slli 11#5 10#5 1#6), .base (.srli 12#5 10#5 63#6),
  .base (.or 11#5 11#5 12#5), .base (.xor 11#5 15#5 11#5)
]

private def ref_keccak_theta_inss : List Stage3Instr := [
  .base (.xor 16#5 10#5 11#5), .base (.xor 16#5 16#5 12#5),
  .base (.xor 16#5 16#5 13#5), .base (.xor 16#5 16#5 14#5),
  .base (.slli 17#5 16#5 1#6), .base (.srli 5#5 16#5 63#6),
  .base (.or 17#5 17#5 5#5), .base (.xor 17#5 15#5 17#5),
  .base (.addi 10#5 16#5 0#12), .base (.addi 11#5 17#5 0#12)
]

private theorem opt_keccak_theta_map_decode : opt_keccak_theta_body.map decodeStage3 = opt_keccak_theta_inss := by
  simp only [opt_keccak_theta_body, opt_keccak_theta_words, opt_keccak_theta_inss, List.take, List.map_cons, List.map_nil,
    dec_kt_x01, dec_kt_x23, dec_kt_x04, dec_kt_x02, dec_kt_sll1, dec_kt_srl63, dec_kt_or12, dec_kt_x51]

private theorem ref_keccak_theta_map_decode : ref_keccak_theta_body.map decodeStage3 = ref_keccak_theta_inss := by
  simp only [ref_keccak_theta_body, ref_keccak_theta_words, ref_keccak_theta_inss, List.take, List.map_cons, List.map_nil,
    dec_ktr_x01, dec_ktr_x62, dec_ktr_x63, dec_ktr_x64, dec_ktr_sll, dec_ktr_srl, dec_ktr_or,
    dec_ktr_x57, dec_nttr_mov06, dec_ktr_m17]

private theorem bv64_xor_tree_eq (s0 s1 s2 s3 s4 : BitVec 64) :
    ((s0 ^^^ s1) ^^^ s4) ^^^ (s2 ^^^ s3) = (((s0 ^^^ s1) ^^^ s2) ^^^ s3) ^^^ s4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor]
  cases s0.getLsbD i <;> cases s1.getLsbD i <;> cases s2.getLsbD i <;> cases s3.getLsbD i <;> cases s4.getLsbD i <;> rfl

private theorem simBlock_opt_keccak_theta (r0 : CallerRegs) :
    ∃ r', SimBlock opt_keccak_theta_inss r0 r' ∧
      (r'.a0, r'.a1) = keccakThetaDSpec r0.a0 r0.a1 r0.a2 r0.a3 r0.a4 r0.a5 := by
  refine ⟨_,
    sim_xor g_a0 g_a1 (sw_a0 _) ;; sim_xor g_a2 g_a3 (sw_a2 _) ;;
    sim_xor g_a0 g_a4 (sw_a0 _) ;; sim_xor g_a0 g_a2 (sw_a0 _) ;;
    sim_slli g_a0 (sw_a1 _) ;; sim_srli g_a0 (sw_a2 _) ;;
    sim_or g_a1 g_a2 (sw_a1 _) ;; sim_xor g_a5 g_a1 (sw_a1 _) ;; simBlock_nil, ?_⟩
  dsimp only [keccakThetaDSpec, rotl64_1]
  rw [bv64_xor_tree_eq]; rfl

private theorem simBlock_ref_keccak_theta (r0 : CallerRegs) :
    ∃ r', SimBlock ref_keccak_theta_inss r0 r' ∧
      (r'.a0, r'.a1) = keccakThetaDSpec r0.a0 r0.a1 r0.a2 r0.a3 r0.a4 r0.a5 := by
  refine ⟨_,
    sim_xor g_a0 g_a1 (sw_a6 _) ;; sim_xor g_a6 g_a2 (sw_a6 _) ;;
    sim_xor g_a6 g_a3 (sw_a6 _) ;; sim_xor g_a6 g_a4 (sw_a6 _) ;;
    sim_slli g_a6 (sw_a7 _) ;; sim_srli g_a6 (sw_t0 _) ;;
    sim_or g_a7 g_t0 (sw_a7 _) ;; sim_xor g_a5 g_a7 (sw_a7 _) ;;
    sim_addi g_a6 (sw_a0 _) ;; sim_addi g_a7 (sw_a1 _) ;; simBlock_nil, ?_⟩
  dsimp only [keccakThetaDSpec, rotl64_1]
  simp only [bv64_add_zero_imm]; rfl

theorem opt_keccak_theta_valid_frame (regs : BitVec 5 → BitVec 64) (hRa : regs 1#5 = RustcValidation.RET_ADDR) :
    let init := mkRv64CallState opt_keccak_theta_words regs
    let st' := execRv64Func 10 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    (readReg3 st' 10#5, readReg3 st' 11#5) =
      keccakThetaDSpec (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) (regs 15#5) ∧
    st'.mem = init.mem ∧
    (∀ reg : BitVec 5, isCalleeSavedReg reg = true → readReg3 st' reg = readReg3 init reg) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5, regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5, regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  rcases simBlock_opt_keccak_theta r0 with ⟨r1, hSim, hPair⟩
  have hEx := execRv64Func_simBlock_ret opt_keccak_theta_body opt_keccak_theta_inss 1 r0 r1 regs
    (by decide) opt_keccak_theta_map_decode (callerRegs_agrees_init regs) hSim hRa
  have hFuel : opt_keccak_theta_body.length + 1 + 1 = 10 := rfl
  rw [hFuel] at hEx
  dsimp only at hEx ⊢
  rw [opt_keccak_theta_words_eq]
  exact ⟨hEx.1, hEx.2.1, hEx.2.2.1,
         by rw [g_a0_s hEx.2.2.2.1, g_a1_s hEx.2.2.2.1]; exact hPair,
         hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩

theorem ref_keccak_theta_valid_frame (regs : BitVec 5 → BitVec 64) (hRa : regs 1#5 = RustcValidation.RET_ADDR) :
    let init := mkRv64CallState ref_keccak_theta_words regs
    let st' := execRv64Func 12 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    (readReg3 st' 10#5, readReg3 st' 11#5) =
      keccakThetaDSpec (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) (regs 15#5) ∧
    st'.mem = init.mem ∧
    (∀ reg : BitVec 5, isCalleeSavedReg reg = true → readReg3 st' reg = readReg3 init reg) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5, regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5, regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  rcases simBlock_ref_keccak_theta r0 with ⟨r1, hSim, hPair⟩
  have hEx := execRv64Func_simBlock_ret ref_keccak_theta_body ref_keccak_theta_inss 1 r0 r1 regs
    (by decide) ref_keccak_theta_map_decode (callerRegs_agrees_init regs) hSim hRa
  have hFuel : ref_keccak_theta_body.length + 1 + 1 = 12 := rfl
  rw [hFuel] at hEx
  dsimp only at hEx ⊢
  rw [ref_keccak_theta_words_eq]
  exact ⟨hEx.1, hEx.2.1, hEx.2.2.1,
         by rw [g_a0_s hEx.2.2.2.1, g_a1_s hEx.2.2.2.1]; exact hPair,
         hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩

private theorem opt_keccak_theta_body_alu : opt_keccak_theta_body.all isStraightLineCtAlu = true := by
  rw [all_straightLineCtAlu_eq_dec, opt_keccak_theta_map_decode]; decide

private theorem opt_keccak_theta_ct_some :
    checkBlockCt (opt_keccak_theta_body ++ [0x00008067#32]) KECCAK_THETA_SECRET_MASK =
      some KECCAK_THETA_SECRET_MASK := by
  rw [checkBlockCt_eq_dec, List.map_append, opt_keccak_theta_map_decode]
  simp only [List.map_cons, List.map_nil, dec_retP, checkBlockCtDec_append_singleton]; decide

/-- **Universal Locked-PMP `LeafFuncSysCtEquiv` for Keccak-f[1600] $\theta$ Parity + $D$ Step (`11 → 9` insns).** -/
theorem keccak_theta_d_rv64_equiv :
    LeafFuncSysCtEquiv ref_keccak_theta_words opt_keccak_theta_words 12 10 10#5 KECCAK_THETA_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncSysCtEquiv ref_keccak_theta_words opt_keccak_theta_words 12 10 11#5 KECCAK_THETA_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    opt_keccak_theta_words.length = 9 ∧ ref_keccak_theta_words.length = 11 ∧
    opt_keccak_theta_words.length < ref_keccak_theta_words.length := by
  have hCtOk : checkBlockCtOk opt_keccak_theta_words KECCAK_THETA_SECRET_MASK = true := by
    rw [opt_keccak_theta_words_eq]; unfold checkBlockCtOk; rw [opt_keccak_theta_ct_some]; rfl
  have hCtTr : ∀ st1 st2 : Stage3State,
      RegLowEquiv KECCAK_THETA_SECRET_MASK st1 st2 →
      st1.privMode = PRIV_M → st1.halted = false → st1.trapped = false →
      0x80000000 ≤ st1.pc.toNat → st1.pc.toNat + 4 * opt_keccak_theta_words.length ≤ 0x80001000 →
      CtMModePmpReady st1 → CtMModePmpReady st2 →
      ctCodeAt st1.mem st1.pc opt_keccak_theta_words → ctCodeAt st2.mem st2.pc opt_keccak_theta_words →
      collectCtTrace opt_keccak_theta_words.length st1 = collectCtTrace opt_keccak_theta_words.length st2 := by
    intro st1 st2 hLow hP hH hT hLo hHi hP1 hP2 hC1 hC2
    rw [opt_keccak_theta_words_eq] at hHi hC1 hC2 ⊢
    exact (checkLeafCt_trace_sound_pmp opt_keccak_theta_body 0x00008067#32 0#5 1#5 0#12
      KECCAK_THETA_SECRET_MASK KECCAK_THETA_SECRET_MASK
      st1 st2 hLow hP hH hT hLo hHi hP1 hP2 hC1 hC2
      opt_keccak_theta_body_alu dec_retP opt_keccak_theta_ct_some).1
  have mkEq : ∀ (outReg : BitVec 5),
      (∀ regs, regs 1#5 = RustcValidation.RET_ADDR →
        readReg3 (execRv64Func 12 (mkRv64CallState ref_keccak_theta_words regs)) outReg =
        readReg3 (execRv64Func 10 (mkRv64CallState opt_keccak_theta_words regs)) outReg) →
      LeafFuncSysCtEquiv ref_keccak_theta_words opt_keccak_theta_words 12 10 outReg
        KECCAK_THETA_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
    intro outReg hAg
    refine ⟨⟨?_, ?_⟩, hCtOk, hCtTr⟩
    · intro regs hRa
      have hA := ref_keccak_theta_valid_frame regs hRa
      have hB := opt_keccak_theta_valid_frame regs hRa
      dsimp only at hA hB ⊢
      exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1, hAg regs hRa,
             fun r hr => ⟨hA.2.2.2.2.2.1 r hr, hB.2.2.2.2.2.1 r hr⟩,
             fun a _ => congrFun hA.2.2.2.2.1 a,
             fun a _ => congrFun hB.2.2.2.2.1 a⟩
    · intro regs hRa
      exact ⟨(ref_keccak_theta_valid_frame regs hRa).2.2.2.2.2.2,
             (opt_keccak_theta_valid_frame regs hRa).2.2.2.2.2.2⟩
  refine ⟨mkEq 10#5 (fun regs hRa => (congrArg Prod.fst (ref_keccak_theta_valid_frame regs hRa).2.2.2.1).trans
            (congrArg Prod.fst (opt_keccak_theta_valid_frame regs hRa).2.2.2.1).symm),
          mkEq 11#5 (fun regs hRa => (congrArg Prod.snd (ref_keccak_theta_valid_frame regs hRa).2.2.2.1).trans
            (congrArg Prod.snd (opt_keccak_theta_valid_frame regs hRa).2.2.2.1).symm),
          rfl, rfl, by decide⟩

/-! ### Section 6: 5 Constructive Kernel-Rejected Adversarial PQC Mutants -/

/-- Mutant 1 (`mlkem_wrong_qinv_3328`): changes `QINV` from `3327` (`lui 6654`) to `3328` (`lui 6656`).
    Refuted constructively at `a = 20`: true ML-KEM yields `51` while mutant yields `52`! -/
def mut_mlkem_qinv_3328_words : List (BitVec 32) :=
  [0x02351513#32, 0x01A005B7#32] ++ opt_mlkem_mont_words.drop 2

private def mut_mlkem_qinv_3328_body : List (BitVec 32) := mut_mlkem_qinv_3328_words.take 8
private theorem mut_mlkem_qinv_3328_words_eq :
    mut_mlkem_qinv_3328_words = mut_mlkem_qinv_3328_body ++ [0x00008067#32] := rfl
private theorem dec_mut1_qinv3328 : decodeStage3 0x01A005B7#32 = .base (.lui 11#5 6656#20) := by decide

private def mut_mlkem_qinv_3328_inss : List Stage3Instr :=
  [.base (.slli 10#5 10#5 35#6), .base (.lui 11#5 6656#20)] ++ opt_mlkem_mont_inss.drop 2

private theorem mut_mlkem_qinv_3328_map_decode :
    mut_mlkem_qinv_3328_body.map decodeStage3 = mut_mlkem_qinv_3328_inss := by
  simp only [mut_mlkem_qinv_3328_body, mut_mlkem_qinv_3328_words, opt_mlkem_mont_words,
    mut_mlkem_qinv_3328_inss, opt_mlkem_mont_inss, List.take, List.drop, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil,
    dec_ms_00, dec_mut1_qinv3328, dec_ms_02, dec_ms_03, dec_ms_04, dec_mb_mul2, dec_ms_06, dec_ms_07]

theorem mutant_mlkem_wrong_qinv_3328_rejected :
    ¬ LeafFuncEquiv ref_mlkem_mont_words mut_mlkem_qinv_3328_words 15 11 10#5 MlkemMontPre := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR else if r == 10#5 then 20#64 else 0#64
  have hPre : MlkemMontPre regs := ⟨rfl, by decide, by decide⟩
  have hOut := (hEq regs hPre).2.2.2.2.2.2.1
  have hA : readReg3 (execRv64Func 15 (mkRv64CallState ref_mlkem_mont_words regs)) 10#5 = 51#64 := by
    rw [(ref_mlkem_mont_valid_frame regs hPre).2.2.2.1]; decide
  let r0 : CallerRegs := ⟨0#64, 0#64, 0#64, 20#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hSimM : ∃ r', SimBlock mut_mlkem_qinv_3328_inss r0 r' ∧ r'.a0 = 52#64 := by
    refine ⟨_,
      sim_slli g_a0 (sw_a0 _) ;; sim_lui (sw_a1 _) ;; sim_mul g_a0 g_a1 (sw_a1 _) ;;
      sim_srai g_a1 (sw_a1 _) ;; sim_lui (sw_a2 _) ;; sim_mul g_a1 g_a2 (sw_a1 _) ;;
      sim_add g_a0 g_a1 (sw_a0 _) ;; sim_srai g_a0 (sw_a0 _) ;; simBlock_nil,
      by decide⟩
  rcases hSimM with ⟨rM, hSM, hMa0⟩
  have hExM := execRv64Func_simBlock_ret mut_mlkem_qinv_3328_body mut_mlkem_qinv_3328_inss 2 r0 rM regs
    (by decide) mut_mlkem_qinv_3328_map_decode (callerRegs_agrees_init regs) hSM rfl
  have hFuelM : mut_mlkem_qinv_3328_body.length + 1 + 2 = 11 := rfl
  rw [hFuelM] at hExM
  have hB : readReg3 (execRv64Func 11 (mkRv64CallState mut_mlkem_qinv_3328_words regs)) 10#5 = 52#64 := by
    rw [mut_mlkem_qinv_3328_words_eq]; exact (g_a0 _ hExM.2.2.2.1).trans hMa0
  rw [hA, hB] at hOut; exact absurd hOut (by decide)

/-- Mutant 2 (`mlkem_secret_branch_blt`): injects secret branch `blt a0, zero, +8` (`0x00054463`)
    onto ML-KEM Barrett reduction — immediately rejected by `checkBlockCtOk = false` and `¬ LeafFuncSysCtEquiv`. -/
def mut_mlkem_secret_blt_words : List (BitVec 32) :=
  0x00054463#32 :: opt_mlkem_barrett_words

private theorem dec_mut2_blt : decodeStage3 0x00054463#32 = .base (.blt 10#5 0#5 8#13) := by decide

theorem mutant_mlkem_secret_branch_blt_rejected :
    checkBlockCtOk mut_mlkem_secret_blt_words MLKEM_BARRETT_SECRET_MASK = false ∧
    ¬ LeafFuncSysCtEquiv ref_mlkem_barrett_words mut_mlkem_secret_blt_words 16 13 10#5
        MLKEM_BARRETT_SECRET_MASK MlkemBarrettPre := by
  have hCtFalse : checkBlockCtOk mut_mlkem_secret_blt_words MLKEM_BARRETT_SECRET_MASK = false := by
    unfold checkBlockCtOk mut_mlkem_secret_blt_words opt_mlkem_barrett_words checkBlockCt
    have hNotStep : isStraightLineCtStep 0x00054463#32 = false := by
      unfold isStraightLineCtStep isStraightLineCtAlu; rw [dec_mut2_blt]; rfl
    rw [hNotStep]; rfl
  refine ⟨hCtFalse, fun hSys => ?_⟩
  have hTrue := hSys.2.1; rw [hCtFalse] at hTrue; cases hTrue

/-- Mutant 3 (`x25519_wrong_fold_const_17`): corrupts X25519 fold constant `19 -> 17` in BOTH
    carry wrap and final conditional subtraction. Refuted constructively at `H = 2^255 - 19`
    where true $\mathbb{F}_{2^{255}-19}$ returns `0` while mutant leaves `0x0007FFFFFFFFFFED` unreduced! -/
def mut_x25519_fold17_words : List (BitVec 32) :=
  opt_x25519_fold51_words.take 2 ++ [0x01100313#32] ++
  (opt_x25519_fold51_words.drop 3).take 32 ++ [0x01150813#32] ++
  opt_x25519_fold51_words.drop 36

private def mut_x25519_fold17_body : List (BitVec 32) := mut_x25519_fold17_words.take 54
private theorem mut_x25519_fold17_words_eq :
    mut_x25519_fold17_words = mut_x25519_fold17_body ++ [0x00008067#32] := rfl
private theorem dec_mut3_t1_17 : decodeStage3 0x01100313#32 = .base (.addi 6#5 0#5 17#12) := by decide
private theorem dec_mut3_a6_17 : decodeStage3 0x01150813#32 = .base (.addi 16#5 10#5 17#12) := by decide

private def mut_x25519_setup_inss : List Stage3Instr := [
  .base (.addi 5#5 0#5 (-1#12)), .base (.srli 5#5 5#5 13#6), .base (.addi 6#5 0#5 17#12)
]
private def mut_x25519_step3_inss : List Stage3Instr :=
  .base (.addi 16#5 10#5 17#12) :: opt_x25519_step3_inss.drop 1
private def mut_x25519_fold17_inss : List Stage3Instr :=
  mut_x25519_setup_inss ++ x25519_pass_inss ++ x25519_pass_inss ++ mut_x25519_step3_inss

private theorem mut_x25519_fold17_map_decode :
    mut_x25519_fold17_body.map decodeStage3 = mut_x25519_fold17_inss := by
  simp only [mut_x25519_fold17_body, mut_x25519_fold17_words, opt_x25519_fold51_words,
    mut_x25519_fold17_inss, mut_x25519_setup_inss, x25519_pass_inss, mut_x25519_step3_inss, opt_x25519_step3_inss,
    List.take, List.drop, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    dec_x_ad_t0m1, dec_x_srl_t0, dec_mut3_t1_17,
    dec_x_srl_a0, dec_x_and_a0, dec_x_add_a1, dec_x_srl_a1, dec_x_and_a1, dec_x_add_a2,
    dec_x_srl_a2, dec_x_and_a2, dec_x_add_a3, dec_x_srl_a3, dec_x_and_a3, dec_x_add_a4,
    dec_x_srl_a4, dec_x_and_a4, dec_x_mul_a5, dec_x_add_a0,
    dec_mut3_a6_17, dec_xo_srl_a6, dec_xo_and_a6, dec_xo_add_c1, dec_xo_srl_c,
    dec_xo_add_c2, dec_xo_add_c3, dec_xo_add_c4, dec_xo_ad_m,
    dec_xo_xor_a5, dec_xo_and_a5, dec_xo_xor_a0,
    dec_xo_and_a1m, dec_xo_and_a2m, dec_xo_and_a3m, dec_xo_and_a4m]

theorem mutant_x25519_wrong_fold_const_17_rejected :
    ¬ LeafFuncEquiv ref_x25519_fold51_words mut_x25519_fold17_words 69 56 10#5 X25519FoldPre := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR
    else if r == 10#5 then 0x0007FFFFFFFFFFED#64
    else if r == 11#5 then MASK51_BV
    else if r == 12#5 then MASK51_BV
    else if r == 13#5 then MASK51_BV
    else if r == 14#5 then MASK51_BV
    else 0#64
  have hPre : X25519FoldPre regs := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
  have hOut := (hEq regs hPre).2.2.2.2.2.2.1
  have hA : readReg3 (execRv64Func 69 (mkRv64CallState ref_x25519_fold51_words regs)) 10#5 = 0#64 := by
    have hV := congrArg Prod.fst (ref_x25519_fold51_valid_frame regs hPre).2.2.2.1
    dsimp only at hV; rw [hV]; decide
  let r0 : CallerRegs :=
    ⟨0#64, 0#64, 0#64, 0x0007FFFFFFFFFFED#64, MASK51_BV, MASK51_BV, MASK51_BV, MASK51_BV,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hS : SimBlock mut_x25519_setup_inss r0 { r0 with t0 := MASK51_BV, t1 := 17#64 } := by
    have h : SimBlock mut_x25519_setup_inss r0
        { r0 with t0 := (0#64 + (-1#12).signExtend 64) >>> 13, t1 := 0#64 + (17#12).signExtend 64 } :=
      sim_addi g_z (sw_t0 _) ;; sim_srli g_t0 (sw_t0 _) ;; sim_addi g_z (sw_t1 _) ;; simBlock_nil
    rw [x_mask51_opt_eq, show (0#64 + (17#12).signExtend 64) = 17#64 by decide] at h; exact h
  rcases simBlock_x25519_pass { r0 with t0 := MASK51_BV, t1 := 17#64 } 17#64 rfl rfl with
    ⟨r1, hP1, ht01, ht11, _, hTup1⟩
  have hFix : x25519PassBv 17#64 0x0007FFFFFFFFFFED#64 MASK51_BV MASK51_BV MASK51_BV MASK51_BV =
      (0x0007FFFFFFFFFFED#64, MASK51_BV, MASK51_BV, MASK51_BV, MASK51_BV) := by decide
  rw [hFix] at hTup1
  have ⟨e0, e1, e2, e3, e4⟩ :
      r1.a0 = 0x0007FFFFFFFFFFED#64 ∧ r1.a1 = MASK51_BV ∧ r1.a2 = MASK51_BV ∧ r1.a3 = MASK51_BV ∧ r1.a4 = MASK51_BV := by
    simpa only [Prod.mk.injEq] using hTup1
  rcases simBlock_x25519_pass r1 17#64 ht01 ht11 with ⟨r2, hP2, ht02, _, _, hTup2⟩
  rw [e0, e1, e2, e3, e4, hFix] at hTup2
  have ⟨f0, f1, f2, f3, f4⟩ :
      r2.a0 = 0x0007FFFFFFFFFFED#64 ∧ r2.a1 = MASK51_BV ∧ r2.a2 = MASK51_BV ∧ r2.a3 = MASK51_BV ∧ r2.a4 = MASK51_BV := by
    simpa only [Prod.mk.injEq] using hTup2
  rcases simBlock_x25519_opt_step3 r2 17#12 ht02 with ⟨rM, hP3, hTup3⟩
  have hSimM : SimBlock mut_x25519_fold17_inss r0 rM :=
    simBlock_append (simBlock_append (simBlock_append hS hP1) hP2) hP3
  have hMa0 : rM.a0 = 0x0007FFFFFFFFFFED#64 := by
    have h0 := congrArg Prod.fst hTup3; dsimp only at h0
    rw [f0, f1, f2, f3, f4] at h0; rw [h0]; decide
  have hExM := execRv64Func_simBlock_ret mut_x25519_fold17_body mut_x25519_fold17_inss 1 r0 rM regs
    (by decide) mut_x25519_fold17_map_decode (callerRegs_agrees_init regs) hSimM rfl
  have hFuelM : mut_x25519_fold17_body.length + 1 + 1 = 56 := rfl
  rw [hFuelM] at hExM
  have hB : readReg3 (execRv64Func 56 (mkRv64CallState mut_x25519_fold17_words regs)) 10#5 = 0x0007FFFFFFFFFFED#64 := by
    rw [mut_x25519_fold17_words_eq]; exact (g_a0 _ hExM.2.2.2.1).trans hMa0
  rw [hA, hB] at hOut; exact absurd hOut (by decide)

/-- Mutant 4 (`x25519_secret_cswap_branch`): injects secret scalar-bit branch `beq a2, zero, +8`
    (`0x00060463`) onto X25519 `cswap` — immediately rejected by `checkBlockCtOk = false` and `¬ LeafFuncSysCtEquiv`. -/
def mut_x25519_secret_beq_words : List (BitVec 32) :=
  0x00060463#32 :: opt_x25519_cswap_words

private theorem dec_mut4_beq : decodeStage3 0x00060463#32 = .base (.beq 12#5 0#5 8#13) := by decide

theorem mutant_x25519_secret_cswap_branch_rejected :
    checkBlockCtOk mut_x25519_secret_beq_words X25519_CSWAP_SECRET_MASK = false ∧
    ¬ LeafFuncSysCtEquiv ref_x25519_cswap_words mut_x25519_secret_beq_words 11 8 10#5
        X25519_CSWAP_SECRET_MASK X25519CswapPre := by
  have hCtFalse : checkBlockCtOk mut_x25519_secret_beq_words X25519_CSWAP_SECRET_MASK = false := by
    unfold checkBlockCtOk mut_x25519_secret_beq_words opt_x25519_cswap_words checkBlockCt
    have hNotStep : isStraightLineCtStep 0x00060463#32 = false := by
      unfold isStraightLineCtStep isStraightLineCtAlu; rw [dec_mut4_beq]; rfl
    rw [hNotStep]; rfl
  refine ⟨hCtFalse, fun hSys => ?_⟩
  have hTrue := hSys.2.1; rw [hCtFalse] at hTrue; cases hTrue

/-- Mutant 5 (`keccak_chi_secret_load_ld`): injects secret-indexed load `ld a5, 0(a0)` (`0x00053783`)
    onto Keccak-f[1600] $\chi$ row — immediately rejected by `checkBlockCtOk = false` and `¬ LeafFuncSysCtEquiv`. -/
def mut_keccak_chi_secret_ld_words : List (BitVec 32) :=
  0x00053783#32 :: opt_keccak_chi_words

private theorem dec_mut5_ld : decodeStage3 0x00053783#32 = .base (.ld 15#5 10#5 0#12) := by decide

theorem mutant_keccak_chi_secret_load_ld_rejected :
    checkBlockCtOk mut_keccak_chi_secret_ld_words KECCAK_CHI_SECRET_MASK = false ∧
    ¬ LeafFuncSysCtEquiv ref_keccak_chi_words mut_keccak_chi_secret_ld_words 22 20 10#5
        KECCAK_CHI_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  have hCtFalse : checkBlockCtOk mut_keccak_chi_secret_ld_words KECCAK_CHI_SECRET_MASK = false := by
    unfold checkBlockCtOk mut_keccak_chi_secret_ld_words opt_keccak_chi_words checkBlockCt
    have hStep : isStraightLineCtStep 0x00053783#32 = true := by
      unfold isStraightLineCtStep isStraightLineCtAlu; rw [dec_mut5_ld]; rfl
    have hIns : checkInstrCt KECCAK_CHI_SECRET_MASK 0x00053783#32 = none := by
      unfold checkInstrCt; rw [dec_mut5_ld]; decide
    simp only [hStep, ↓reduceIte, hIns]; rfl
  refine ⟨hCtFalse, fun hSys => ?_⟩
  have hTrue := hSys.2.1; rw [hCtFalse] at hTrue; cases hTrue

/-! ### Section 7: Unified PQC Headline Bundle & Explicit Axiom Verification -/

/-- **Unified Post-Quantum & Modern Constant-Time RV64IM Headline Bundle:**
    Composes all 7 universal locked-PMP `LeafFuncSysCtEquiv` certificates (`157 → 118` insns,
    `-24.8%`, 0 branches, 0 memory ops, 0 `DIV`/`REM`) + all 5 constructive kernel-rejected
    adversarial PQC mutants. -/
theorem superopt_pqc_headline_bundle :
    (LeafFuncSysCtEquiv ref_mlkem_mont_words opt_mlkem_mont_words 15 11 10#5 MLKEM_MONT_SECRET_MASK MlkemMontPre ∧
     opt_mlkem_mont_words.length = 9 ∧ ref_mlkem_mont_words.length = 14 ∧ opt_mlkem_mont_words.length < ref_mlkem_mont_words.length) ∧
    (LeafFuncSysCtEquiv ref_mlkem_barrett_words opt_mlkem_barrett_words 16 12 10#5 MLKEM_BARRETT_SECRET_MASK MlkemBarrettPre ∧
     opt_mlkem_barrett_words.length = 10 ∧ ref_mlkem_barrett_words.length = 15 ∧ opt_mlkem_barrett_words.length < ref_mlkem_barrett_words.length) ∧
    (LeafFuncSysCtEquiv ref_mlkem_ntt_words opt_mlkem_ntt_words 19 14 10#5 MLKEM_NTT_SECRET_MASK MlkemNttPre ∧
     LeafFuncSysCtEquiv ref_mlkem_ntt_words opt_mlkem_ntt_words 19 14 11#5 MLKEM_NTT_SECRET_MASK MlkemNttPre ∧
     opt_mlkem_ntt_words.length = 13 ∧ ref_mlkem_ntt_words.length = 18 ∧ opt_mlkem_ntt_words.length < ref_mlkem_ntt_words.length) ∧
    (LeafFuncSysCtEquiv ref_x25519_cswap_words opt_x25519_cswap_words 11 7 10#5 X25519_CSWAP_SECRET_MASK X25519CswapPre ∧
     LeafFuncSysCtEquiv ref_x25519_cswap_words opt_x25519_cswap_words 11 7 11#5 X25519_CSWAP_SECRET_MASK X25519CswapPre ∧
     opt_x25519_cswap_words.length = 6 ∧ ref_x25519_cswap_words.length = 10 ∧ opt_x25519_cswap_words.length < ref_x25519_cswap_words.length) ∧
    (LeafFuncSysCtEquiv ref_x25519_fold51_words opt_x25519_fold51_words 69 56 10#5 X25519_FOLD_SECRET_MASK X25519FoldPre ∧
     LeafFuncSysCtEquiv ref_x25519_fold51_words opt_x25519_fold51_words 69 56 11#5 X25519_FOLD_SECRET_MASK X25519FoldPre ∧
     LeafFuncSysCtEquiv ref_x25519_fold51_words opt_x25519_fold51_words 69 56 12#5 X25519_FOLD_SECRET_MASK X25519FoldPre ∧
     LeafFuncSysCtEquiv ref_x25519_fold51_words opt_x25519_fold51_words 69 56 13#5 X25519_FOLD_SECRET_MASK X25519FoldPre ∧
     LeafFuncSysCtEquiv ref_x25519_fold51_words opt_x25519_fold51_words 69 56 14#5 X25519_FOLD_SECRET_MASK X25519FoldPre ∧
     opt_x25519_fold51_words.length = 55 ∧ ref_x25519_fold51_words.length = 68 ∧ opt_x25519_fold51_words.length < ref_x25519_fold51_words.length) ∧
    (LeafFuncSysCtEquiv ref_keccak_chi_words opt_keccak_chi_words 22 19 10#5 KECCAK_CHI_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     LeafFuncSysCtEquiv ref_keccak_chi_words opt_keccak_chi_words 22 19 11#5 KECCAK_CHI_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     LeafFuncSysCtEquiv ref_keccak_chi_words opt_keccak_chi_words 22 19 12#5 KECCAK_CHI_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     LeafFuncSysCtEquiv ref_keccak_chi_words opt_keccak_chi_words 22 19 13#5 KECCAK_CHI_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     LeafFuncSysCtEquiv ref_keccak_chi_words opt_keccak_chi_words 22 19 14#5 KECCAK_CHI_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     opt_keccak_chi_words.length = 16 ∧ ref_keccak_chi_words.length = 21 ∧ opt_keccak_chi_words.length < ref_keccak_chi_words.length) ∧
    (LeafFuncSysCtEquiv ref_keccak_theta_words opt_keccak_theta_words 12 10 10#5 KECCAK_THETA_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     LeafFuncSysCtEquiv ref_keccak_theta_words opt_keccak_theta_words 12 10 11#5 KECCAK_THETA_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     opt_keccak_theta_words.length = 9 ∧ ref_keccak_theta_words.length = 11 ∧ opt_keccak_theta_words.length < ref_keccak_theta_words.length) ∧
    (¬ LeafFuncEquiv ref_mlkem_mont_words mut_mlkem_qinv_3328_words 15 11 10#5 MlkemMontPre) ∧
    (checkBlockCtOk mut_mlkem_secret_blt_words MLKEM_BARRETT_SECRET_MASK = false ∧
     ¬ LeafFuncSysCtEquiv ref_mlkem_barrett_words mut_mlkem_secret_blt_words 16 13 10#5 MLKEM_BARRETT_SECRET_MASK MlkemBarrettPre) ∧
    (¬ LeafFuncEquiv ref_x25519_fold51_words mut_x25519_fold17_words 69 56 10#5 X25519FoldPre) ∧
    (checkBlockCtOk mut_x25519_secret_beq_words X25519_CSWAP_SECRET_MASK = false ∧
     ¬ LeafFuncSysCtEquiv ref_x25519_cswap_words mut_x25519_secret_beq_words 11 8 10#5 X25519_CSWAP_SECRET_MASK X25519CswapPre) ∧
    (checkBlockCtOk mut_keccak_chi_secret_ld_words KECCAK_CHI_SECRET_MASK = false ∧
     ¬ LeafFuncSysCtEquiv ref_keccak_chi_words mut_keccak_chi_secret_ld_words 22 20 10#5 KECCAK_CHI_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR)) :=
  ⟨mlkem_montgomery_rv64_equiv,
   mlkem_barrett_rv64_equiv,
   mlkem_ntt_butterfly_rv64_equiv,
   x25519_cswap_rv64_equiv,
   x25519_fold51_rv64_equiv,
   keccak_chi_row_rv64_equiv,
   keccak_theta_d_rv64_equiv,
   mutant_mlkem_wrong_qinv_3328_rejected,
   mutant_mlkem_secret_branch_blt_rejected,
   mutant_x25519_wrong_fold_const_17_rejected,
   mutant_x25519_secret_cswap_branch_rejected,
   mutant_keccak_chi_secret_load_ld_rejected⟩

#print axioms mlkem_montgomery_rv64_equiv
#print axioms mlkem_barrett_rv64_equiv
#print axioms mlkem_ntt_butterfly_rv64_equiv
#print axioms x25519_cswap_rv64_equiv
#print axioms x25519_fold51_rv64_equiv
#print axioms keccak_chi_lane_rv64_equiv
#print axioms keccak_chi_row_rv64_equiv
#print axioms keccak_theta_d_rv64_equiv
#print axioms superopt_pqc_headline_bundle

end PhysProofOS.SuperoptPQC
