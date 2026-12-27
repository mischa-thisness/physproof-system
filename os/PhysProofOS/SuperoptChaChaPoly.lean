import PhysProofISA.Rv64Isa
import PhysProofISA.Stage3Isa
import PhysProofISA.ConstTime
import PhysProofOS.RustcValidation
import PhysProofOS.SuperoptEquiv

/-!
# PhysProofOS.SuperoptChaChaPoly — RFC 8439 ChaCha20-Poly1305 Constant-Time RV64IM Certificates

Pure Lean 4 kernel formalization of hand-optimized bare-metal RV64IM cryptographic kernels
for RFC 8439 `ChaCha20-Poly1305` (zero solver trust in Lean; every machine word decoded by
`PhysProofISA.Stage3Isa.decodeStage3` and certified under `PhysProofOS.SuperoptEquiv.LeafFuncSysCtEquiv`
with locked-PMP `CtMModePmpReady` dynamic `collectCtTrace` noninterference and `SysFramePreserved`):

| Target Kernel | Baseline | Superoptimized | Compression | Branches | CT & Frame |
| :--- | ---: | ---: | ---: | :---: | :---: |
| `chacha20_qr` (RFC 8439 §2.1 ARX QR) | 25 insns (100 B) | 21 insns (84 B) | -16.0% | 0 -> 0 | Locked-PMP CT |
| `poly1305_reduce` ($\mathbb{F}_{2^{130}-5}$ 5x26-bit) | 67 insns (268 B) | 55 insns (220 B) | -17.9% | 0 -> 0 | Locked-PMP CT |
| **Combined ChaCha20-Poly1305 Suite** | **92 insns (368 B)** | **76 insns (304 B)** | **-17.4%** | **0 -> 0** | **100% Kernel-Checked** |

The baselines are the `ref_*` words written in this file. Nothing here ties them to the output of a
compiler, so the compression says nothing about compiled code. The four instructions saved in `chacha20_qr` are register moves
(`addi a3, a6, 0` / `addi a1, a6, 0`) that only this baseline needs, because it computes into `a6`.

Includes the official RFC 8439 §2.1.1 quarter-round test vector, exact $\mathbb{F}_{2^{130}-5}$
modular congruence and canonical `[0, 2^130 - 5)` bounds, and **4 constructive kernel-rejected
mutants**: (1) 1-bit ChaCha20 rotation error (`rotl 15` vs `16`), (2) secret-dependent `beq`
branch injected into ChaCha20, (3) Poly1305 off-by-one modulus (`2^130 - 4` vs `2^130 - 5`)
refuted at exact boundary `c = 2^130 - 5`, and (4) secret-indexed memory load `ld` injected into
Poly1305.

Strictly pure Lean 4 kernel: **0 `sorryAx`**, **0 `Lean.ofReduceBool` / `bv_decide` / `native_decide`**,
axioms `⊆ {propext, Classical.choice, Quot.sound}`.
-/

namespace PhysProofOS.SuperoptChaChaPoly

open PhysProofISA.Rv64
open PhysProofISA.Stage3Isa
open PhysProofISA.ConstTime
open PhysProofOS.P61Rv64Mac
open PhysProofOS.RustcValidation
open PhysProofOS.SuperoptEquiv

/-! ### Section 1: Compact Linear-Size RV64IMW Symbolic Evaluator & Decode-Factored CT Helpers -/

private def regGetCP (regs : BitVec 5 → BitVec 64) (r : BitVec 5) : BitVec 64 :=
  if r == 0#5 then 0#64 else regs r

private def regSetCP (regs : BitVec 5 → BitVec 64) (rd : BitVec 5) (v : BitVec 64) :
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
  ht0 : r.t0 = regGetCP regs 5#5
  ht1 : r.t1 = regGetCP regs 6#5
  ht2 : r.t2 = regGetCP regs 7#5
  ha0 : r.a0 = regGetCP regs 10#5
  ha1 : r.a1 = regGetCP regs 11#5
  ha2 : r.a2 = regGetCP regs 12#5
  ha3 : r.a3 = regGetCP regs 13#5
  ha4 : r.a4 = regGetCP regs 14#5
  ha5 : r.a5 = regGetCP regs 15#5
  ha6 : r.a6 = regGetCP regs 16#5
  ha7 : r.a7 = regGetCP regs 17#5
  ht3 : r.t3 = regGetCP regs 28#5
  ht4 : r.t4 = regGetCP regs 29#5
  ht5 : r.t5 = regGetCP regs 30#5
  ht6 : r.t6 = regGetCP regs 31#5

private theorem callerRegs_agrees_init (regs : BitVec 5 → BitVec 64) :
    CallerAgrees
      ⟨regs 5#5, regs 6#5, regs 7#5,
       regs 10#5, regs 11#5, regs 12#5, regs 13#5,
       regs 14#5, regs 15#5, regs 16#5, regs 17#5,
       regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩ regs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem g_z  {r} : ∀ regs, CallerAgrees r regs → regGetCP regs 0#5  = 0#64 := fun _ _ => rfl
private theorem g_t0 {r} (regs) (h : CallerAgrees r regs) : regGetCP regs 5#5  = r.t0 := h.ht0.symm
private theorem g_t1 {r} (regs) (h : CallerAgrees r regs) : regGetCP regs 6#5  = r.t1 := h.ht1.symm
private theorem g_t2 {r} (regs) (h : CallerAgrees r regs) : regGetCP regs 7#5  = r.t2 := h.ht2.symm
private theorem g_a0 {r} (regs) (h : CallerAgrees r regs) : regGetCP regs 10#5 = r.a0 := h.ha0.symm
private theorem g_a1 {r} (regs) (h : CallerAgrees r regs) : regGetCP regs 11#5 = r.a1 := h.ha1.symm
private theorem g_a2 {r} (regs) (h : CallerAgrees r regs) : regGetCP regs 12#5 = r.a2 := h.ha2.symm
private theorem g_a3 {r} (regs) (h : CallerAgrees r regs) : regGetCP regs 13#5 = r.a3 := h.ha3.symm
private theorem g_a4 {r} (regs) (h : CallerAgrees r regs) : regGetCP regs 14#5 = r.a4 := h.ha4.symm
private theorem g_a5 {r} (regs) (h : CallerAgrees r regs) : regGetCP regs 15#5 = r.a5 := h.ha5.symm
private theorem g_a6 {r} (regs) (h : CallerAgrees r regs) : regGetCP regs 16#5 = r.a6 := h.ha6.symm
private theorem g_a7 {r} (regs) (h : CallerAgrees r regs) : regGetCP regs 17#5 = r.a7 := h.ha7.symm
private theorem g_t3 {r} (regs) (h : CallerAgrees r regs) : regGetCP regs 28#5 = r.t3 := h.ht3.symm
private theorem g_t4 {r} (regs) (h : CallerAgrees r regs) : regGetCP regs 29#5 = r.t4 := h.ht4.symm
private theorem g_t5 {r} (regs) (h : CallerAgrees r regs) : regGetCP regs 30#5 = r.t5 := h.ht5.symm
private theorem g_t6 {r} (regs) (h : CallerAgrees r regs) : regGetCP regs 31#5 = r.t6 := h.ht6.symm

private theorem regSetCP_callee_frame (regs : BitVec 5 → BitVec 64) (rd : BitVec 5) (v : BitVec 64)
    (hrd0 : (rd == 0#5) = false) (hrdCs : isCalleeSavedReg rd = false)
    (k : BitVec 5) (hk : isCalleeSavedReg k = true) :
    regGetCP (regSetCP regs rd v) k = regGetCP regs k := by
  unfold regGetCP regSetCP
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
    CallerAgrees r' (regSetCP regs rd v) ∧
    ∀ k, isCalleeSavedReg k = true → regGetCP (regSetCP regs rd v) k = regGetCP regs k

private theorem sw_t0 {r : CallerRegs} (v : BitVec 64) : SimWrite 5#5 v r { r with t0 := v } := fun regs h =>
  ⟨⟨rfl, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetCP_callee_frame regs 5#5 v (by decide) (by decide)⟩
private theorem sw_t1 {r : CallerRegs} (v : BitVec 64) : SimWrite 6#5 v r { r with t1 := v } := fun regs h =>
  ⟨⟨h.ht0, rfl, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetCP_callee_frame regs 6#5 v (by decide) (by decide)⟩
private theorem sw_t2 {r : CallerRegs} (v : BitVec 64) : SimWrite 7#5 v r { r with t2 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, rfl, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetCP_callee_frame regs 7#5 v (by decide) (by decide)⟩
private theorem sw_a0 {r : CallerRegs} (v : BitVec 64) : SimWrite 10#5 v r { r with a0 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, rfl, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetCP_callee_frame regs 10#5 v (by decide) (by decide)⟩
private theorem sw_a1 {r : CallerRegs} (v : BitVec 64) : SimWrite 11#5 v r { r with a1 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, rfl, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetCP_callee_frame regs 11#5 v (by decide) (by decide)⟩
private theorem sw_a2 {r : CallerRegs} (v : BitVec 64) : SimWrite 12#5 v r { r with a2 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, rfl, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetCP_callee_frame regs 12#5 v (by decide) (by decide)⟩
private theorem sw_a3 {r : CallerRegs} (v : BitVec 64) : SimWrite 13#5 v r { r with a3 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, rfl, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetCP_callee_frame regs 13#5 v (by decide) (by decide)⟩
private theorem sw_a4 {r : CallerRegs} (v : BitVec 64) : SimWrite 14#5 v r { r with a4 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, rfl, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetCP_callee_frame regs 14#5 v (by decide) (by decide)⟩
private theorem sw_a5 {r : CallerRegs} (v : BitVec 64) : SimWrite 15#5 v r { r with a5 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, rfl, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetCP_callee_frame regs 15#5 v (by decide) (by decide)⟩
private theorem sw_a6 {r : CallerRegs} (v : BitVec 64) : SimWrite 16#5 v r { r with a6 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, rfl, h.ha7, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetCP_callee_frame regs 16#5 v (by decide) (by decide)⟩
private theorem sw_a7 {r : CallerRegs} (v : BitVec 64) : SimWrite 17#5 v r { r with a7 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, rfl, h.ht3, h.ht4, h.ht5, h.ht6⟩,
   regSetCP_callee_frame regs 17#5 v (by decide) (by decide)⟩
private theorem sw_t3 {r : CallerRegs} (v : BitVec 64) : SimWrite 28#5 v r { r with t3 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, rfl, h.ht4, h.ht5, h.ht6⟩,
   regSetCP_callee_frame regs 28#5 v (by decide) (by decide)⟩
private theorem sw_t4 {r : CallerRegs} (v : BitVec 64) : SimWrite 29#5 v r { r with t4 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, rfl, h.ht5, h.ht6⟩,
   regSetCP_callee_frame regs 29#5 v (by decide) (by decide)⟩
private theorem sw_t5 {r : CallerRegs} (v : BitVec 64) : SimWrite 30#5 v r { r with t5 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, rfl, h.ht6⟩,
   regSetCP_callee_frame regs 30#5 v (by decide) (by decide)⟩
private theorem sw_t6 {r : CallerRegs} (v : BitVec 64) : SimWrite 31#5 v r { r with t6 := v } := fun regs h =>
  ⟨⟨h.ht0, h.ht1, h.ht2, h.ha0, h.ha1, h.ha2, h.ha3, h.ha4, h.ha5, h.ha6, h.ha7, h.ht3, h.ht4, h.ht5, rfl⟩,
   regSetCP_callee_frame regs 31#5 v (by decide) (by decide)⟩

private def SimStep (ins : Stage3Instr) (r r' : CallerRegs) : Prop :=
  ∀ (st : Stage3State), CallerAgrees r st.regs →
    ∃ rd v, evalCtAluStep st ins = some (rd, v) ∧
      CallerAgrees r' (regSetCP st.regs rd v) ∧
      ∀ k, isCalleeSavedReg k = true → regGetCP (regSetCP st.regs rd v) k = regGetCP st.regs k

private theorem sim_mul {rd rs1 rs2 : BitVec 5} {r r' : CallerRegs} {v1 v2 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetCP regs rs1 = v1)
    (h2 : ∀ regs, CallerAgrees r regs → regGetCP regs rs2 = v2)
    (hw : SimWrite rd (v1 * v2) r r') : SimStep (.mul rd rs1 rs2) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  have e2 : readReg3 st rs2 = v2 := h2 st.regs hAg
  rw [e1, e2]; exact hw st.regs hAg

private theorem sim_addw {rd rs1 rs2 : BitVec 5} {r r' : CallerRegs} {v1 v2 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetCP regs rs1 = v1)
    (h2 : ∀ regs, CallerAgrees r regs → regGetCP regs rs2 = v2)
    (hw : SimWrite rd ((v1.extractLsb' 0 32 + v2.extractLsb' 0 32).signExtend 64) r r') :
    SimStep (.addw rd rs1 rs2) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  have e2 : readReg3 st rs2 = v2 := h2 st.regs hAg
  rw [e1, e2]; exact hw st.regs hAg

private theorem sim_slliw {rd rs1 shamt : BitVec 5} {r r' : CallerRegs} {v1 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetCP regs rs1 = v1)
    (hw : SimWrite rd ((v1.extractLsb' 0 32 <<< shamt.toNat).signExtend 64) r r') :
    SimStep (.slliw rd rs1 shamt) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  rw [e1]; exact hw st.regs hAg

private theorem sim_srliw {rd rs1 shamt : BitVec 5} {r r' : CallerRegs} {v1 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetCP regs rs1 = v1)
    (hw : SimWrite rd ((v1.extractLsb' 0 32 >>> shamt.toNat).signExtend 64) r r') :
    SimStep (.srliw rd rs1 shamt) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  rw [e1]; exact hw st.regs hAg

private theorem sim_lui {rd : BitVec 5} {imm20 : BitVec 20} {r r' : CallerRegs}
    (hw : SimWrite rd ((imm20 ++ 0#12).signExtend 64) r r') :
    SimStep (.base (.lui rd imm20)) r r' := fun st hAg => ⟨rd, _, rfl, hw st.regs hAg⟩

private theorem sim_addi {rd rs1 : BitVec 5} {imm12 : BitVec 12} {r r' : CallerRegs} {v1 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetCP regs rs1 = v1)
    (hw : SimWrite rd (v1 + imm12.signExtend 64) r r') :
    SimStep (.base (.addi rd rs1 imm12)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  rw [e1]; exact hw st.regs hAg

private theorem sim_xori {rd rs1 : BitVec 5} {imm12 : BitVec 12} {r r' : CallerRegs} {v1 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetCP regs rs1 = v1)
    (hw : SimWrite rd (v1 ^^^ imm12.signExtend 64) r r') :
    SimStep (.base (.xori rd rs1 imm12)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  rw [e1]; exact hw st.regs hAg

private theorem sim_srli {rd rs1 : BitVec 5} {shamt : BitVec 6} {r r' : CallerRegs} {v1 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetCP regs rs1 = v1)
    (hw : SimWrite rd (v1 >>> shamt.toNat) r r') :
    SimStep (.base (.srli rd rs1 shamt)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  rw [e1]; exact hw st.regs hAg

private theorem sim_srai {rd rs1 : BitVec 5} {shamt : BitVec 6} {r r' : CallerRegs} {v1 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetCP regs rs1 = v1)
    (hw : SimWrite rd (BitVec.sshiftRight v1 shamt.toNat) r r') :
    SimStep (.base (.srai rd rs1 shamt)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  rw [e1]; exact hw st.regs hAg

private theorem sim_add {rd rs1 rs2 : BitVec 5} {r r' : CallerRegs} {v1 v2 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetCP regs rs1 = v1)
    (h2 : ∀ regs, CallerAgrees r regs → regGetCP regs rs2 = v2)
    (hw : SimWrite rd (v1 + v2) r r') : SimStep (.base (.add rd rs1 rs2)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  have e2 : readReg3 st rs2 = v2 := h2 st.regs hAg
  rw [e1, e2]; exact hw st.regs hAg

private theorem sim_sub {rd rs1 rs2 : BitVec 5} {r r' : CallerRegs} {v1 v2 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetCP regs rs1 = v1)
    (h2 : ∀ regs, CallerAgrees r regs → regGetCP regs rs2 = v2)
    (hw : SimWrite rd (v1 - v2) r r') : SimStep (.base (.sub rd rs1 rs2)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  have e2 : readReg3 st rs2 = v2 := h2 st.regs hAg
  rw [e1, e2]; exact hw st.regs hAg

private theorem sim_xor {rd rs1 rs2 : BitVec 5} {r r' : CallerRegs} {v1 v2 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetCP regs rs1 = v1)
    (h2 : ∀ regs, CallerAgrees r regs → regGetCP regs rs2 = v2)
    (hw : SimWrite rd (v1 ^^^ v2) r r') : SimStep (.base (.xor rd rs1 rs2)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  have e2 : readReg3 st rs2 = v2 := h2 st.regs hAg
  rw [e1, e2]; exact hw st.regs hAg

private theorem sim_or {rd rs1 rs2 : BitVec 5} {r r' : CallerRegs} {v1 v2 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetCP regs rs1 = v1)
    (h2 : ∀ regs, CallerAgrees r regs → regGetCP regs rs2 = v2)
    (hw : SimWrite rd (v1 ||| v2) r r') : SimStep (.base (.or rd rs1 rs2)) r r' := fun st hAg => by
  refine ⟨rd, _, rfl, ?_⟩
  have e1 : readReg3 st rs1 = v1 := h1 st.regs hAg
  have e2 : readReg3 st rs2 = v2 := h2 st.regs hAg
  rw [e1, e2]; exact hw st.regs hAg

private theorem sim_and {rd rs1 rs2 : BitVec 5} {r r' : CallerRegs} {v1 v2 : BitVec 64}
    (h1 : ∀ regs, CallerAgrees r regs → regGetCP regs rs1 = v1)
    (h2 : ∀ regs, CallerAgrees r regs → regGetCP regs rs2 = v2)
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

private theorem dec_retCP : decodeStage3 0x00008067#32 = .base (.jalr 0#5 1#5 0#12) := rfl

private theorem ite_false_cp {α : Sort u} {b : Bool} {a c : α} (h : b = false) :
    (if b = true then a else c) = c := by rw [h]; rfl

private theorem ite_not_true_cp {α : Sort u} {b : Bool} {a c : α} (h : b = true) :
    (if (!b) = true then a else c) = c := by rw [h]; rfl

private def setPcCP (st : Stage3State) (pc : BitVec 64) : Stage3State := { st with pc := pc }

private theorem stepStage3_retCP (st : Stage3State)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false)
    (hPmp : st.pmpcfg0 = 0#64) (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hRa : readReg3 st 1#5 = RustcValidation.RET_ADDR)
    (hW : readU32 st.mem st.pc = 0x00008067#32) :
    stepStage3 st = setPcCP { st with mcycle := st.mcycle + 1 } RustcValidation.RET_ADDR := by
  have ⟨hb, ht, hd⟩ := stepStage3_fetch_mmode_pmpOff st hPriv hLo hHi hPmp
  have hc : st.stopped = false := hH
  have hW' : readU32 ({ st with mcycle := st.mcycle + 1 }).mem st.pc = 0x00008067#32 := hW
  have hReg : (readReg3 ({ st with mcycle := st.mcycle + 1 }) 1#5 + (0#12).signExtend 64) &&& (~~~1#64) =
      RustcValidation.RET_ADDR := by
    change (readReg3 st 1#5 + (0#12).signExtend 64) &&& (~~~1#64) = RustcValidation.RET_ADDR
    rw [hRa]; decide
  clear hPriv hH hPmp hLo hHi hRa hW
  unfold stepStage3
  rw [ite_false_cp hc, hb]
  generalize ({ st with mcycle := st.mcycle + 1 } : Stage3State) = stf at ht hd hW' hReg ⊢
  dsimp only
  rw [ht]
  dsimp only
  rw [ite_not_true_cp hd, hW', dec_retCP]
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
        ∀ k, isCalleeSavedReg k = true → regGetCP regs' k = regGetCP st.regs k := by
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
      have hStepEq : stepStage3 st = { st with mcycle := st.mcycle + 1, pc := st.pc + 4#64, regs := regSetCP st.regs rd v } := by
        rw [stepStage3_eq_of_evalCtAluStep_pmpAllow st w rd v hP hH hT hLo hHiRom
              (ctMModePmpReady_of_pmpOff st hPmp).1 hW0 hEval]
        unfold writeReg3 regSetCP
        by_cases h : rd == 0#5 <;> simp [h]
      have hCodeRest : codeLoadedAt st.mem (st.pc + 4#64) rest := fun i wi hwi => by
        rw [bv64_add4_shift st.pc i]; exact hCode (i + 1) wi hwi
      have hPc1 : (st.pc + 4#64).toNat = st.pc.toNat + 4 := bv64_add4_step st.pc hHi4
      have hLo1 : 0x80000000 ≤ (st.pc + 4#64).toNat := by rw [hPc1]; exact Nat.le_trans hLo (Nat.le_add_right _ 4)
      have hHi1 : (st.pc + 4#64).toNat + 4 * rest.length < 0x80000F00 := by
        rw [hPc1, Nat.add_assoc, Nat.add_comm 4]
        simpa only [List.length_cons, Nat.mul_add, Nat.mul_one] using hHi
      rcases ih (rest.map decodeStage3)
          { st with mcycle := st.mcycle + 1, pc := st.pc + 4#64, regs := regSetCP st.regs rd v }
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
    change regGetCP regs' 1#5 = RustcValidation.RET_ADDR; rw [hFr 1#5 (by decide)]; exact hRa
  have hRetStep := stepStage3_retCP stMid rfl rfl rfl hMidLo hMidHi hRaMid hRetWord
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

/-! #### Decode-Factored Zero-Bloat CT Checkers (Avoids WHNF Re-Decoding in `con-ron` & Wasm) -/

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
  | .mulDiv op _ _ _ => op.isMul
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
  | .mulDiv op rd rs1 rs2 =>
    if op.isMul then some (setRegTaint m rd (isSecretReg m rs1 || isSecretReg m rs2))
    else if isSecretReg m rs1 || isSecretReg m rs2 then none else some (setRegTaint m rd false)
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

private theorem all_straightLineCtAlu_eq_dec (ws : List (BitVec 32)) :
    ws.all isStraightLineCtAlu = (ws.map decodeStage3).all isStraightLineCtAluDec := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.all_cons, List.map_cons, ih]
    rfl

private def checkBlockCtPrefix : List Stage3Instr → TaintMask → Option TaintMask
  | [], m => some m
  | ins :: rest, m =>
    if isStraightLineCtStepDec ins then
      match checkInstrCtDec m ins with
      | none => none
      | some m' => checkBlockCtPrefix rest m'
    else none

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
      · simp only [↓reduceIte]
        cases checkInstrCtDec m x <;> rfl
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

/-! ### Section 2: RFC 8439 `ChaCha20` ARX Quarter-Round (`25 → 21` insns, `-16.0%`) -/

/-- Exact 32-bit left rotation (`ROTL32`). -/
def rotl32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x <<< n) ||| (x >>> (32 - n))

/-- Exact RFC 8439 §2.1 ChaCha20 ARX quarter-round specification over 4×`BitVec 32`. -/
def chacha20QuarterRoundSpec (a b c d : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := a + b
  let d1 := rotl32 (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := rotl32 (b ^^^ c1) 12
  let a2 := a1 + b1
  let d2 := rotl32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := rotl32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

/-- Secret register taint mask for ChaCha20 quarter-round inputs (`a0..a3` = `x10..x13`). -/
def CHACHA20_SECRET_MASK : TaintMask := taintMaskOf [10#5, 11#5, 12#5, 13#5]

/-- Shortened constant-time RV64IM ChaCha20 quarter-round (21 insns / 84 B, 6 regs `a0..a5`,
    0 branches, 0 memory ops, 0 callee-saved clobbers). -/
def opt_chacha20_qr_words : List (BitVec 32) := [
  0x00B5053B#32,  -- +00: addw a0, a0, a1
  0x00A6C6B3#32,  -- +04: xor a3, a3, a0
  0x0106971B#32,  -- +08: slliw a4, a3, 16
  0x0106D79B#32,  -- +0c: srliw a5, a3, 16
  0x00F766B3#32,  -- +10: or a3, a4, a5
  0x00D6063B#32,  -- +14: addw a2, a2, a3
  0x00C5C5B3#32,  -- +18: xor a1, a1, a2
  0x00C5971B#32,  -- +1c: slliw a4, a1, 12
  0x0145D79B#32,  -- +20: srliw a5, a1, 20
  0x00F765B3#32,  -- +24: or a1, a4, a5
  0x00B5053B#32,  -- +28: addw a0, a0, a1
  0x00A6C6B3#32,  -- +2c: xor a3, a3, a0
  0x0086971B#32,  -- +30: slliw a4, a3, 8
  0x0186D79B#32,  -- +34: srliw a5, a3, 24
  0x00F766B3#32,  -- +38: or a3, a4, a5
  0x00D6063B#32,  -- +3c: addw a2, a2, a3
  0x00C5C5B3#32,  -- +40: xor a1, a1, a2
  0x0075971B#32,  -- +44: slliw a4, a1, 7
  0x0195D79B#32,  -- +48: srliw a5, a1, 25
  0x00F765B3#32,  -- +4c: or a1, a4, a5
  0x00008067#32   -- +50: ret
]

/-- Baseline RV64IM ChaCha20 quarter-round written for this file, not taken from a compiler (25 insns /
    100 B, 7 regs `a0..a6`). Four of its instructions are register moves out of `a6`. -/
def ref_chacha20_qr_words : List (BitVec 32) := [
  0x00B5053B#32,  -- +00: addw a0, a0, a1
  0x00A6C833#32,  -- +04: xor a6, a3, a0
  0x0108171B#32,  -- +08: slliw a4, a6, 16
  0x0108579B#32,  -- +0c: srliw a5, a6, 16
  0x00F76833#32,  -- +10: or a6, a4, a5
  0x00080693#32,  -- +14: addi a3, a6, 0
  0x00D6063B#32,  -- +18: addw a2, a2, a3
  0x00C5C833#32,  -- +1c: xor a6, a1, a2
  0x00C8171B#32,  -- +20: slliw a4, a6, 12
  0x0148579B#32,  -- +24: srliw a5, a6, 20
  0x00F76833#32,  -- +28: or a6, a4, a5
  0x00080593#32,  -- +2c: addi a1, a6, 0
  0x00B5053B#32,  -- +30: addw a0, a0, a1
  0x00A6C833#32,  -- +34: xor a6, a3, a0
  0x0088171B#32,  -- +38: slliw a4, a6, 8
  0x0188579B#32,  -- +3c: srliw a5, a6, 24
  0x00F76833#32,  -- +40: or a6, a4, a5
  0x00080693#32,  -- +44: addi a3, a6, 0
  0x00D6063B#32,  -- +48: addw a2, a2, a3
  0x00C5C833#32,  -- +4c: xor a6, a1, a2
  0x0078171B#32,  -- +50: slliw a4, a6, 7
  0x0198579B#32,  -- +54: srliw a5, a6, 25
  0x00F76833#32,  -- +58: or a6, a4, a5
  0x00080593#32,  -- +5c: addi a1, a6, 0
  0x00008067#32   -- +60: ret
]

private def opt_chacha20_qr_body : List (BitVec 32) := opt_chacha20_qr_words.take 20
private def ref_chacha20_qr_body : List (BitVec 32) := ref_chacha20_qr_words.take 24

private theorem opt_chacha20_qr_words_eq :
    opt_chacha20_qr_words = opt_chacha20_qr_body ++ [0x00008067#32] := rfl
private theorem ref_chacha20_qr_words_eq :
    ref_chacha20_qr_words = ref_chacha20_qr_body ++ [0x00008067#32] := rfl

-- One-time per-word RV64IMW decode lemmas for ChaCha20
private theorem dec_cc_addw01  : decodeStage3 0x00B5053B#32 = .addw 10#5 10#5 11#5 := rfl
private theorem dec_cc_xor30   : decodeStage3 0x00A6C6B3#32 = .base (.xor 13#5 13#5 10#5) := rfl
private theorem dec_cc_sll3_16 : decodeStage3 0x0106971B#32 = .slliw 14#5 13#5 16#5 := rfl
private theorem dec_cc_srl3_16 : decodeStage3 0x0106D79B#32 = .srliw 15#5 13#5 16#5 := rfl
private theorem dec_cc_or3     : decodeStage3 0x00F766B3#32 = .base (.or 13#5 14#5 15#5) := rfl
private theorem dec_cc_addw23  : decodeStage3 0x00D6063B#32 = .addw 12#5 12#5 13#5 := rfl
private theorem dec_cc_xor12   : decodeStage3 0x00C5C5B3#32 = .base (.xor 11#5 11#5 12#5) := rfl
private theorem dec_cc_sll1_12 : decodeStage3 0x00C5971B#32 = .slliw 14#5 11#5 12#5 := rfl
private theorem dec_cc_srl1_20 : decodeStage3 0x0145D79B#32 = .srliw 15#5 11#5 20#5 := rfl
private theorem dec_cc_or1     : decodeStage3 0x00F765B3#32 = .base (.or 11#5 14#5 15#5) := rfl
private theorem dec_cc_sll3_8  : decodeStage3 0x0086971B#32 = .slliw 14#5 13#5 8#5 := rfl
private theorem dec_cc_srl3_24 : decodeStage3 0x0186D79B#32 = .srliw 15#5 13#5 24#5 := rfl
private theorem dec_cc_sll1_7  : decodeStage3 0x0075971B#32 = .slliw 14#5 11#5 7#5 := rfl
private theorem dec_cc_srl1_25 : decodeStage3 0x0195D79B#32 = .srliw 15#5 11#5 25#5 := rfl

private theorem dec_ccr_xor6_30  : decodeStage3 0x00A6C833#32 = .base (.xor 16#5 13#5 10#5) := rfl
private theorem dec_ccr_sll6_16  : decodeStage3 0x0108171B#32 = .slliw 14#5 16#5 16#5 := rfl
private theorem dec_ccr_srl6_16  : decodeStage3 0x0108579B#32 = .srliw 15#5 16#5 16#5 := rfl
private theorem dec_ccr_or6      : decodeStage3 0x00F76833#32 = .base (.or 16#5 14#5 15#5) := rfl
private theorem dec_ccr_mov36    : decodeStage3 0x00080693#32 = .base (.addi 13#5 16#5 0#12) := rfl
private theorem dec_ccr_xor6_12  : decodeStage3 0x00C5C833#32 = .base (.xor 16#5 11#5 12#5) := rfl
private theorem dec_ccr_sll6_12  : decodeStage3 0x00C8171B#32 = .slliw 14#5 16#5 12#5 := rfl
private theorem dec_ccr_srl6_20  : decodeStage3 0x0148579B#32 = .srliw 15#5 16#5 20#5 := rfl
private theorem dec_ccr_mov16    : decodeStage3 0x00080593#32 = .base (.addi 11#5 16#5 0#12) := rfl
private theorem dec_ccr_sll6_8   : decodeStage3 0x0088171B#32 = .slliw 14#5 16#5 8#5 := rfl
private theorem dec_ccr_srl6_24  : decodeStage3 0x0188579B#32 = .srliw 15#5 16#5 24#5 := rfl
private theorem dec_ccr_sll6_7   : decodeStage3 0x0078171B#32 = .slliw 14#5 16#5 7#5 := rfl
private theorem dec_ccr_srl6_25  : decodeStage3 0x0198579B#32 = .srliw 15#5 16#5 25#5 := rfl

private def opt_chacha20_qr_inss : List Stage3Instr := [
  .addw 10#5 10#5 11#5, .base (.xor 13#5 13#5 10#5), .slliw 14#5 13#5 16#5, .srliw 15#5 13#5 16#5, .base (.or 13#5 14#5 15#5),
  .addw 12#5 12#5 13#5, .base (.xor 11#5 11#5 12#5), .slliw 14#5 11#5 12#5, .srliw 15#5 11#5 20#5, .base (.or 11#5 14#5 15#5),
  .addw 10#5 10#5 11#5, .base (.xor 13#5 13#5 10#5), .slliw 14#5 13#5 8#5,  .srliw 15#5 13#5 24#5, .base (.or 13#5 14#5 15#5),
  .addw 12#5 12#5 13#5, .base (.xor 11#5 11#5 12#5), .slliw 14#5 11#5 7#5,  .srliw 15#5 11#5 25#5, .base (.or 11#5 14#5 15#5)
]

private def ref_chacha20_qr_inss : List Stage3Instr := [
  .addw 10#5 10#5 11#5, .base (.xor 16#5 13#5 10#5), .slliw 14#5 16#5 16#5, .srliw 15#5 16#5 16#5, .base (.or 16#5 14#5 15#5), .base (.addi 13#5 16#5 0#12),
  .addw 12#5 12#5 13#5, .base (.xor 16#5 11#5 12#5), .slliw 14#5 16#5 12#5, .srliw 15#5 16#5 20#5, .base (.or 16#5 14#5 15#5), .base (.addi 11#5 16#5 0#12),
  .addw 10#5 10#5 11#5, .base (.xor 16#5 13#5 10#5), .slliw 14#5 16#5 8#5,  .srliw 15#5 16#5 24#5, .base (.or 16#5 14#5 15#5), .base (.addi 13#5 16#5 0#12),
  .addw 12#5 12#5 13#5, .base (.xor 16#5 11#5 12#5), .slliw 14#5 16#5 7#5,  .srliw 15#5 16#5 25#5, .base (.or 16#5 14#5 15#5), .base (.addi 11#5 16#5 0#12)
]

private theorem opt_chacha20_map_decode :
    opt_chacha20_qr_body.map decodeStage3 = opt_chacha20_qr_inss := by
  simp only [opt_chacha20_qr_body, opt_chacha20_qr_words, opt_chacha20_qr_inss,
    List.take, List.map_cons, List.map_nil,
    dec_cc_addw01, dec_cc_xor30, dec_cc_sll3_16, dec_cc_srl3_16, dec_cc_or3,
    dec_cc_addw23, dec_cc_xor12, dec_cc_sll1_12, dec_cc_srl1_20, dec_cc_or1,
    dec_cc_sll3_8, dec_cc_srl3_24, dec_cc_sll1_7, dec_cc_srl1_25]

private theorem ref_chacha20_map_decode :
    ref_chacha20_qr_body.map decodeStage3 = ref_chacha20_qr_inss := by
  simp only [ref_chacha20_qr_body, ref_chacha20_qr_words, ref_chacha20_qr_inss,
    List.take, List.map_cons, List.map_nil,
    dec_cc_addw01, dec_ccr_xor6_30, dec_ccr_sll6_16, dec_ccr_srl6_16, dec_ccr_or6, dec_ccr_mov36,
    dec_cc_addw23, dec_ccr_xor6_12, dec_ccr_sll6_12, dec_ccr_srl6_20, dec_ccr_mov16,
    dec_ccr_sll6_8, dec_ccr_srl6_24, dec_ccr_sll6_7, dec_ccr_srl6_25]

-- Exact 32->64 bitvector bridge lemmas for RV64IMW ChaCha20 ARX steps
private theorem extractLsb'_signExtend_32_64 (x : BitVec 32) :
    (x.signExtend 64).extractLsb' 0 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend]
  simp only [Nat.zero_add, hi, decide_true, Bool.true_and, show i < 64 by omega, ↓reduceIte]

private theorem extractLsb'_xor_32 (x y : BitVec 64) :
    (x ^^^ y).extractLsb' 0 32 = x.extractLsb' 0 32 ^^^ y.extractLsb' 0 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_xor, hi]

private theorem or_signExtend_rotl32 (x : BitVec 32) (k : Nat) (hk1 : 1 ≤ k) (hk31 : k ≤ 31) :
    ((x <<< k).signExtend 64) ||| ((x >>> (32 - k)).signExtend 64) = (rotl32 x k).signExtend 64 := by
  have hmsbZero : (x >>> (32 - k)).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ushiftRight]
    change x.toNat.testBit (32 - k + (32 - 1)) = false
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  have hmsbOr : (rotl32 x k).msb = (x <<< k).msb := by
    unfold rotl32
    rw [BitVec.msb_or, hmsbZero, Bool.or_false]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hi32 : i < 32
  · simp only [hi32, ↓reduceIte, rotl32, BitVec.getLsbD_or]
  · simp only [hi32, ↓reduceIte, hmsbZero, hmsbOr, Bool.or_false]

private theorem bv64_add_zero_imm (x : BitVec 64) : x + (0#12).signExtend 64 = x := by
  have h0 : (0#12).signExtend 64 = 0#64 := by decide
  rw [h0, BitVec.add_zero]

private theorem chacha20_arx_step_opt (da sb dx : BitVec 64) (k : Nat) (hk1 : 1 ≤ k) (hk31 : k ≤ 31) :
    let da1 := (da.extractLsb' 0 32 + sb.extractLsb' 0 32).signExtend 64
    let dx1 := dx ^^^ da1
    let s1  := (dx1.extractLsb' 0 32 <<< k).signExtend 64
    let s2  := (dx1.extractLsb' 0 32 >>> (32 - k)).signExtend 64
    let dx2 := s1 ||| s2
    da1 = (da.extractLsb' 0 32 + sb.extractLsb' 0 32).signExtend 64 ∧
    dx2 = (rotl32 (dx.extractLsb' 0 32 ^^^ (da.extractLsb' 0 32 + sb.extractLsb' 0 32)) k).signExtend 64 := by
  dsimp only
  refine ⟨rfl, ?_⟩
  rw [extractLsb'_xor_32, extractLsb'_signExtend_32_64]
  exact or_signExtend_rotl32 _ k hk1 hk31

private theorem simBlock_opt_arx_ad (r : CallerRegs) (shl shr : BitVec 5)
    (hshr : shr.toNat = 32 - shl.toNat) (hk1 : 1 ≤ shl.toNat) (hk31 : shl.toNat ≤ 31) :
    let a1 := r.a0.extractLsb' 0 32 + r.a1.extractLsb' 0 32
    let d1 := rotl32 (r.a3.extractLsb' 0 32 ^^^ a1) shl.toNat
    ∃ r', SimBlock [.addw 10#5 10#5 11#5, .base (.xor 13#5 13#5 10#5),
                    .slliw 14#5 13#5 shl, .srliw 15#5 13#5 shr, .base (.or 13#5 14#5 15#5)] r r' ∧
      r'.a0 = a1.signExtend 64 ∧ r'.a1 = r.a1 ∧ r'.a2 = r.a2 ∧ r'.a3 = d1.signExtend 64 := by
  refine ⟨_,
    simBlock_cons (sim_addw g_a0 g_a1 (sw_a0 _))
    (simBlock_cons (sim_xor g_a3 g_a0 (sw_a3 _))
    (simBlock_cons (sim_slliw g_a3 (sw_a4 _))
    (simBlock_cons (sim_srliw g_a3 (sw_a5 _))
    (simBlock_cons (sim_or g_a4 g_a5 (sw_a3 _)) simBlock_nil)))),
    rfl, rfl, rfl, ?_⟩
  dsimp only; rw [hshr]; exact (chacha20_arx_step_opt r.a0 r.a1 r.a3 shl.toNat hk1 hk31).2

private theorem simBlock_opt_arx_cb (r : CallerRegs) (shl shr : BitVec 5)
    (hshr : shr.toNat = 32 - shl.toNat) (hk1 : 1 ≤ shl.toNat) (hk31 : shl.toNat ≤ 31) :
    let c1 := r.a2.extractLsb' 0 32 + r.a3.extractLsb' 0 32
    let b1 := rotl32 (r.a1.extractLsb' 0 32 ^^^ c1) shl.toNat
    ∃ r', SimBlock [.addw 12#5 12#5 13#5, .base (.xor 11#5 11#5 12#5),
                    .slliw 14#5 11#5 shl, .srliw 15#5 11#5 shr, .base (.or 11#5 14#5 15#5)] r r' ∧
      r'.a0 = r.a0 ∧ r'.a1 = b1.signExtend 64 ∧ r'.a2 = c1.signExtend 64 ∧ r'.a3 = r.a3 := by
  refine ⟨_,
    simBlock_cons (sim_addw g_a2 g_a3 (sw_a2 _))
    (simBlock_cons (sim_xor g_a1 g_a2 (sw_a1 _))
    (simBlock_cons (sim_slliw g_a1 (sw_a4 _))
    (simBlock_cons (sim_srliw g_a1 (sw_a5 _))
    (simBlock_cons (sim_or g_a4 g_a5 (sw_a1 _)) simBlock_nil)))),
    rfl, ?_, rfl, rfl⟩
  dsimp only; rw [hshr]; exact (chacha20_arx_step_opt r.a2 r.a3 r.a1 shl.toNat hk1 hk31).2

private theorem simBlock_ref_arx_ad (r : CallerRegs) (shl shr : BitVec 5)
    (hshr : shr.toNat = 32 - shl.toNat) (hk1 : 1 ≤ shl.toNat) (hk31 : shl.toNat ≤ 31) :
    let a1 := r.a0.extractLsb' 0 32 + r.a1.extractLsb' 0 32
    let d1 := rotl32 (r.a3.extractLsb' 0 32 ^^^ a1) shl.toNat
    ∃ r', SimBlock [.addw 10#5 10#5 11#5, .base (.xor 16#5 13#5 10#5),
                    .slliw 14#5 16#5 shl, .srliw 15#5 16#5 shr, .base (.or 16#5 14#5 15#5),
                    .base (.addi 13#5 16#5 0#12)] r r' ∧
      r'.a0 = a1.signExtend 64 ∧ r'.a1 = r.a1 ∧ r'.a2 = r.a2 ∧ r'.a3 = d1.signExtend 64 := by
  refine ⟨_,
    simBlock_cons (sim_addw g_a0 g_a1 (sw_a0 _))
    (simBlock_cons (sim_xor g_a3 g_a0 (sw_a6 _))
    (simBlock_cons (sim_slliw g_a6 (sw_a4 _))
    (simBlock_cons (sim_srliw g_a6 (sw_a5 _))
    (simBlock_cons (sim_or g_a4 g_a5 (sw_a6 _))
    (simBlock_cons (sim_addi g_a6 (sw_a3 _)) simBlock_nil))))),
    rfl, rfl, rfl, ?_⟩
  dsimp only; rw [bv64_add_zero_imm, hshr]; exact (chacha20_arx_step_opt r.a0 r.a1 r.a3 shl.toNat hk1 hk31).2

private theorem simBlock_ref_arx_cb (r : CallerRegs) (shl shr : BitVec 5)
    (hshr : shr.toNat = 32 - shl.toNat) (hk1 : 1 ≤ shl.toNat) (hk31 : shl.toNat ≤ 31) :
    let c1 := r.a2.extractLsb' 0 32 + r.a3.extractLsb' 0 32
    let b1 := rotl32 (r.a1.extractLsb' 0 32 ^^^ c1) shl.toNat
    ∃ r', SimBlock [.addw 12#5 12#5 13#5, .base (.xor 16#5 11#5 12#5),
                    .slliw 14#5 16#5 shl, .srliw 15#5 16#5 shr, .base (.or 16#5 14#5 15#5),
                    .base (.addi 11#5 16#5 0#12)] r r' ∧
      r'.a0 = r.a0 ∧ r'.a1 = b1.signExtend 64 ∧ r'.a2 = c1.signExtend 64 ∧ r'.a3 = r.a3 := by
  refine ⟨_,
    simBlock_cons (sim_addw g_a2 g_a3 (sw_a2 _))
    (simBlock_cons (sim_xor g_a1 g_a2 (sw_a6 _))
    (simBlock_cons (sim_slliw g_a6 (sw_a4 _))
    (simBlock_cons (sim_srliw g_a6 (sw_a5 _))
    (simBlock_cons (sim_or g_a4 g_a5 (sw_a6 _))
    (simBlock_cons (sim_addi g_a6 (sw_a1 _)) simBlock_nil))))),
    rfl, ?_, rfl, rfl⟩
  dsimp only; rw [bv64_add_zero_imm, hshr]; exact (chacha20_arx_step_opt r.a2 r.a3 r.a1 shl.toNat hk1 hk31).2

private theorem simBlock_chacha20_exact (r0 : CallerRegs) :
    let (a', b', c', d') :=
      chacha20QuarterRoundSpec (r0.a0.extractLsb' 0 32) (r0.a1.extractLsb' 0 32)
                               (r0.a2.extractLsb' 0 32) (r0.a3.extractLsb' 0 32)
    (∃ rOpt, SimBlock opt_chacha20_qr_inss r0 rOpt ∧
      rOpt.a0 = a'.signExtend 64 ∧ rOpt.a1 = b'.signExtend 64 ∧
      rOpt.a2 = c'.signExtend 64 ∧ rOpt.a3 = d'.signExtend 64) ∧
    (∃ rRef, SimBlock ref_chacha20_qr_inss r0 rRef ∧
      rRef.a0 = a'.signExtend 64 ∧ rRef.a1 = b'.signExtend 64 ∧
      rRef.a2 = c'.signExtend 64 ∧ rRef.a3 = d'.signExtend 64) := by
  dsimp only [chacha20QuarterRoundSpec]
  constructor
  · rcases simBlock_opt_arx_ad r0 16#5 16#5 rfl (by decide) (by decide) with ⟨r1, hr1, ha1, hb1, hc1, hd1⟩
    rcases simBlock_opt_arx_cb r1 12#5 20#5 rfl (by decide) (by decide) with ⟨r2, hr2, ha2, hb2, hc2, hd2⟩
    rcases simBlock_opt_arx_ad r2 8#5 24#5 rfl (by decide) (by decide) with ⟨r3, hr3, ha3, hb3, hc3, hd3⟩
    rcases simBlock_opt_arx_cb r3 7#5 25#5 rfl (by decide) (by decide) with ⟨r4, hr4, ha4, hb4, hc4, hd4⟩
    refine ⟨r4, simBlock_append (simBlock_append (simBlock_append hr1 hr2) hr3) hr4, ?_, ?_, ?_, ?_⟩
    · simp only [ha4, ha3, ha2, ha1, hb2, hc1, hd1, hb1, extractLsb'_signExtend_32_64]; rfl
    · simp only [hb4, hc3, hc2, hc1, hd3, hd2, hd1, ha2, ha1, hb3, hb2, hb1, extractLsb'_signExtend_32_64]; rfl
    · simp only [hc4, hc3, hc2, hc1, hd3, hd2, hd1, ha2, ha1, hb2, hb1, extractLsb'_signExtend_32_64]; rfl
    · simp only [hd4, hd3, hd2, hd1, ha2, ha1, hb2, hc1, hb1, extractLsb'_signExtend_32_64]; rfl
  · rcases simBlock_ref_arx_ad r0 16#5 16#5 rfl (by decide) (by decide) with ⟨r1, hr1, ha1, hb1, hc1, hd1⟩
    rcases simBlock_ref_arx_cb r1 12#5 20#5 rfl (by decide) (by decide) with ⟨r2, hr2, ha2, hb2, hc2, hd2⟩
    rcases simBlock_ref_arx_ad r2 8#5 24#5 rfl (by decide) (by decide) with ⟨r3, hr3, ha3, hb3, hc3, hd3⟩
    rcases simBlock_ref_arx_cb r3 7#5 25#5 rfl (by decide) (by decide) with ⟨r4, hr4, ha4, hb4, hc4, hd4⟩
    refine ⟨r4, simBlock_append (simBlock_append (simBlock_append hr1 hr2) hr3) hr4, ?_, ?_, ?_, ?_⟩
    · simp only [ha4, ha3, ha2, ha1, hb2, hc1, hd1, hb1, extractLsb'_signExtend_32_64]; rfl
    · simp only [hb4, hc3, hc2, hc1, hd3, hd2, hd1, ha2, ha1, hb3, hb2, hb1, extractLsb'_signExtend_32_64]; rfl
    · simp only [hc4, hc3, hc2, hc1, hd3, hd2, hd1, ha2, ha1, hb2, hb1, extractLsb'_signExtend_32_64]; rfl
    · simp only [hd4, hd3, hd2, hd1, ha2, ha1, hb2, hc1, hb1, extractLsb'_signExtend_32_64]; rfl

/-- **Universal Functional & Frame Certificate (`opt_chacha20_qr_valid_frame`):**
    For ALL caller register banks (`2^256` 4-tuples of 64-bit inputs, regardless of upper-32 bits),
    `opt_chacha20_qr_words` (21 insns) returns cleanly to `RET_ADDR` with all 4 output registers
    `a0..a3` equal to the sign-extended RFC 8439 §2.1 `chacha20QuarterRoundSpec` outputs, while
    preserving data memory, all 16 LP64 callee-saved registers, `uartTx`, and privileged CSRs. -/
theorem opt_chacha20_qr_valid_frame (regs : BitVec 5 → BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) :
    let init := mkRv64CallState opt_chacha20_qr_words regs
    let st' := execRv64Func 22 init
    let (a', b', c', d') :=
      chacha20QuarterRoundSpec ((regs 10#5).extractLsb' 0 32) ((regs 11#5).extractLsb' 0 32)
                               ((regs 12#5).extractLsb' 0 32) ((regs 13#5).extractLsb' 0 32)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = a'.signExtend 64 ∧
    readReg3 st' 11#5 = b'.signExtend 64 ∧
    readReg3 st' 12#5 = c'.signExtend 64 ∧
    readReg3 st' 13#5 = d'.signExtend 64 ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5,
     regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5,
     regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  rcases (simBlock_chacha20_exact r0).1 with ⟨rOpt, hSim, ha, hb, hc, hd⟩
  have hEx := execRv64Func_simBlock_ret opt_chacha20_qr_body opt_chacha20_qr_inss 1 r0 rOpt regs
    (by decide) opt_chacha20_map_decode (callerRegs_agrees_init regs) hSim hRa
  have hFuel : opt_chacha20_qr_body.length + 1 + 1 = 22 := rfl
  rw [hFuel] at hEx
  dsimp only at hEx ⊢
  rw [opt_chacha20_qr_words_eq]
  exact ⟨hEx.1, hEx.2.1, hEx.2.2.1, (g_a0 _ hEx.2.2.2.1).trans ha, (g_a1 _ hEx.2.2.2.1).trans hb,
         (g_a2 _ hEx.2.2.2.1).trans hc, (g_a3 _ hEx.2.2.2.1).trans hd,
         hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩

/-- Companion universal functional & frame certificate for baseline 25-insn `ref_chacha20_qr_words`. -/
theorem ref_chacha20_qr_valid_frame (regs : BitVec 5 → BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) :
    let init := mkRv64CallState ref_chacha20_qr_words regs
    let st' := execRv64Func 26 init
    let (a', b', c', d') :=
      chacha20QuarterRoundSpec ((regs 10#5).extractLsb' 0 32) ((regs 11#5).extractLsb' 0 32)
                               ((regs 12#5).extractLsb' 0 32) ((regs 13#5).extractLsb' 0 32)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = a'.signExtend 64 ∧
    readReg3 st' 11#5 = b'.signExtend 64 ∧
    readReg3 st' 12#5 = c'.signExtend 64 ∧
    readReg3 st' 13#5 = d'.signExtend 64 ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
    SysFramePreserved init st' := by
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5,
     regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5,
     regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  rcases (simBlock_chacha20_exact r0).2 with ⟨rRef, hSim, ha, hb, hc, hd⟩
  have hEx := execRv64Func_simBlock_ret ref_chacha20_qr_body ref_chacha20_qr_inss 1 r0 rRef regs
    (by decide) ref_chacha20_map_decode (callerRegs_agrees_init regs) hSim hRa
  have hFuel : ref_chacha20_qr_body.length + 1 + 1 = 26 := rfl
  rw [hFuel] at hEx
  dsimp only at hEx ⊢
  rw [ref_chacha20_qr_words_eq]
  exact ⟨hEx.1, hEx.2.1, hEx.2.2.1, (g_a0 _ hEx.2.2.2.1).trans ha, (g_a1 _ hEx.2.2.2.1).trans hb,
         (g_a2 _ hEx.2.2.2.1).trans hc, (g_a3 _ hEx.2.2.2.1).trans hd,
         hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩

/-- Official RFC 8439 §2.1.1 ChaCha20 quarter-round test vector verified on live RV64IM execution:
    `(0x11111111, 0x01020304, 0x9b8d6f43, 0x01234567) -> (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb)`. -/
theorem opt_chacha20_qr_rfc8439_test_vector (regs : BitVec 5 → BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR)
    (hA : (regs 10#5).extractLsb' 0 32 = 0x11111111#32)
    (hB : (regs 11#5).extractLsb' 0 32 = 0x01020304#32)
    (hC : (regs 12#5).extractLsb' 0 32 = 0x9B8D6F43#32)
    (hD : (regs 13#5).extractLsb' 0 32 = 0x01234567#32) :
    let st' := execRv64Func 22 (mkRv64CallState opt_chacha20_qr_words regs)
    (readReg3 st' 10#5).extractLsb' 0 32 = 0xEA2A92F4#32 ∧
    (readReg3 st' 11#5).extractLsb' 0 32 = 0xCB1CF8CE#32 ∧
    (readReg3 st' 12#5).extractLsb' 0 32 = 0x4581472E#32 ∧
    (readReg3 st' 13#5).extractLsb' 0 32 = 0x5881C4BB#32 := by
  have hSpec : chacha20QuarterRoundSpec 0x11111111#32 0x01020304#32 0x9B8D6F43#32 0x01234567#32 =
      (0xEA2A92F4#32, 0xCB1CF8CE#32, 0x4581472E#32, 0x5881C4BB#32) := by decide
  have hV := opt_chacha20_qr_valid_frame regs hRa
  dsimp only at hV ⊢
  rw [hA, hB, hC, hD, hSpec] at hV
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hV.2.2.2.1]; exact extractLsb'_signExtend_32_64 0xEA2A92F4#32
  · rw [hV.2.2.2.2.1]; exact extractLsb'_signExtend_32_64 0xCB1CF8CE#32
  · rw [hV.2.2.2.2.2.1]; exact extractLsb'_signExtend_32_64 0x4581472E#32
  · rw [hV.2.2.2.2.2.2.1]; exact extractLsb'_signExtend_32_64 0x5881C4BB#32

private theorem opt_chacha20_qr_body_alu :
    opt_chacha20_qr_body.all isStraightLineCtAlu = true := by
  rw [all_straightLineCtAlu_eq_dec, opt_chacha20_map_decode]; decide

private theorem opt_chacha20_qr_ct_some :
    checkBlockCt (opt_chacha20_qr_body ++ [0x00008067#32]) CHACHA20_SECRET_MASK =
      some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) := by
  rw [checkBlockCt_eq_dec, List.map_append, opt_chacha20_map_decode]
  simp only [List.map_cons, List.map_nil, dec_retCP]
  rw [checkBlockCtDec_append_singleton]
  have hP : checkBlockCtPrefix opt_chacha20_qr_inss CHACHA20_SECRET_MASK =
      some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) := by
    have hSplit : opt_chacha20_qr_inss = opt_chacha20_qr_inss.take 10 ++ opt_chacha20_qr_inss.drop 10 := rfl
    rw [hSplit, checkBlockCtPrefix_append]
    have h1 : checkBlockCtPrefix (opt_chacha20_qr_inss.take 10) CHACHA20_SECRET_MASK =
        some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) := by decide
    rw [h1]; decide
  rw [hP]; decide

theorem opt_chacha20_qr_ct_ok :
    checkBlockCtOk opt_chacha20_qr_words CHACHA20_SECRET_MASK = true := by
  rw [opt_chacha20_qr_words_eq]
  unfold checkBlockCtOk; rw [opt_chacha20_qr_ct_some]; rfl

theorem opt_chacha20_qr_ct_trace_pmp :
    ∀ st1 st2 : Stage3State,
      RegLowEquiv CHACHA20_SECRET_MASK st1 st2 →
      st1.privMode = PRIV_M → st1.halted = false → st1.trapped = false →
      0x80000000 ≤ st1.pc.toNat → st1.pc.toNat + 4 * opt_chacha20_qr_words.length ≤ 0x80001000 →
      CtMModePmpReady st1 → CtMModePmpReady st2 →
      ctCodeAt st1.mem st1.pc opt_chacha20_qr_words → ctCodeAt st2.mem st2.pc opt_chacha20_qr_words →
      collectCtTrace opt_chacha20_qr_words.length st1 = collectCtTrace opt_chacha20_qr_words.length st2 := by
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  rw [opt_chacha20_qr_words_eq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound_pmp opt_chacha20_qr_body 0x00008067#32 0#5 1#5 0#12
    CHACHA20_SECRET_MASK (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5])
    st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
    opt_chacha20_qr_body_alu dec_retCP opt_chacha20_qr_ct_some).1

/-- Full locked-PMP `LeafFuncSysCtEquiv` for `opt_chacha20_qr_words` across all 4 output words
    (`a0`, `a1`, `a2`, `a3`) + code-size reduction (`21 < 25`). -/
theorem opt_chacha20_qr_sys_ct_equiv :
    LeafFuncSysCtEquiv ref_chacha20_qr_words opt_chacha20_qr_words 26 22 10#5
      CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncSysCtEquiv ref_chacha20_qr_words opt_chacha20_qr_words 26 22 11#5
      CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncSysCtEquiv ref_chacha20_qr_words opt_chacha20_qr_words 26 22 12#5
      CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    LeafFuncSysCtEquiv ref_chacha20_qr_words opt_chacha20_qr_words 26 22 13#5
      CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    opt_chacha20_qr_words.length = 21 ∧
    ref_chacha20_qr_words.length = 25 ∧
    opt_chacha20_qr_words.length < ref_chacha20_qr_words.length := by
  have mkEquiv : ∀ (outReg : BitVec 5),
      (∀ regs, regs 1#5 = RustcValidation.RET_ADDR →
        readReg3 (execRv64Func 26 (mkRv64CallState ref_chacha20_qr_words regs)) outReg =
        readReg3 (execRv64Func 22 (mkRv64CallState opt_chacha20_qr_words regs)) outReg) →
      LeafFuncSysCtEquiv ref_chacha20_qr_words opt_chacha20_qr_words 26 22 outReg
        CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
    intro outReg hAgree
    refine ⟨⟨?_, ?_⟩, opt_chacha20_qr_ct_ok, opt_chacha20_qr_ct_trace_pmp⟩
    · intro regs hRa
      have hA := ref_chacha20_qr_valid_frame regs hRa
      have hB := opt_chacha20_qr_valid_frame regs hRa
      dsimp only at hA hB ⊢
      exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
             hAgree regs hRa,
             fun r hr => ⟨hA.2.2.2.2.2.2.2.2.1 r hr, hB.2.2.2.2.2.2.2.2.1 r hr⟩,
             fun a _ => congrFun hA.2.2.2.2.2.2.2.1 a,
             fun a _ => congrFun hB.2.2.2.2.2.2.2.1 a⟩
    · intro regs hRa
      exact ⟨(ref_chacha20_qr_valid_frame regs hRa).2.2.2.2.2.2.2.2.2,
             (opt_chacha20_qr_valid_frame regs hRa).2.2.2.2.2.2.2.2.2⟩
  refine ⟨mkEquiv 10#5 (fun regs hRa => ?_),
          mkEquiv 11#5 (fun regs hRa => ?_),
          mkEquiv 12#5 (fun regs hRa => ?_),
          mkEquiv 13#5 (fun regs hRa => ?_),
          rfl, rfl, by decide⟩
  · exact (ref_chacha20_qr_valid_frame regs hRa).2.2.2.1.trans (opt_chacha20_qr_valid_frame regs hRa).2.2.2.1.symm
  · exact (ref_chacha20_qr_valid_frame regs hRa).2.2.2.2.1.trans (opt_chacha20_qr_valid_frame regs hRa).2.2.2.2.1.symm
  · exact (ref_chacha20_qr_valid_frame regs hRa).2.2.2.2.2.1.trans (opt_chacha20_qr_valid_frame regs hRa).2.2.2.2.2.1.symm
  · exact (ref_chacha20_qr_valid_frame regs hRa).2.2.2.2.2.2.1.trans (opt_chacha20_qr_valid_frame regs hRa).2.2.2.2.2.2.1.symm

/-! ### Section 3: `Poly1305` $\mathbb{F}_{2^{130}-5}$ 5×26-bit Carry Propagation & Conditional Subtraction (`67 → 55` insns, `-17.9%`) -/

/-- Poly1305 prime modulus $P_{130} = 2^{130} - 5$. -/
def POLY1305_P : Nat := 2 ^ 130 - 5

/-- 26-bit limb mask `0x03FFFFFF = 2^26 - 1` and radix `2^26 = 0x04000000`. -/
def MASK26_BV : BitVec 64 := 0x03FFFFFF#64
def POW26_BV  : BitVec 64 := 0x04000000#64

/-- Radix-$2^{26}$ natural integer value of 5 Poly1305 limbs `(h0, h1, h2, h3, h4)`. -/
def poly1305Val (h0 h1 h2 h3 h4 : BitVec 64) : Nat :=
  h0.toNat + h1.toNat * 2 ^ 26 + h2.toNat * 2 ^ 52 + h3.toNat * 2 ^ 78 + h4.toNat * 2 ^ 104

/-- Canonical 5×26-bit $\mathbb{F}_{2^{130}-5}$ reduction specification. -/
def poly1305ReduceSpec (h0 h1 h2 h3 h4 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let r := poly1305Val h0 h1 h2 h3 h4 % POLY1305_P
  (BitVec.ofNat 64 (r % 2 ^ 26),
   BitVec.ofNat 64 ((r / 2 ^ 26) % 2 ^ 26),
   BitVec.ofNat 64 ((r / 2 ^ 52) % 2 ^ 26),
   BitVec.ofNat 64 ((r / 2 ^ 78) % 2 ^ 26),
   BitVec.ofNat 64 ((r / 2 ^ 104) % 2 ^ 26))

/-- Caller precondition for 5×26-bit Poly1305 reduction over arbitrary bounded 32-bit limbs (`< 2^32`). -/
def Poly1305Pre (regs : BitVec 5 → BitVec 64) : Prop :=
  regs 1#5 = RustcValidation.RET_ADDR ∧
  (regs 10#5).toNat < 2 ^ 32 ∧
  (regs 11#5).toNat < 2 ^ 32 ∧
  (regs 12#5).toNat < 2 ^ 32 ∧
  (regs 13#5).toNat < 2 ^ 32 ∧
  (regs 14#5).toNat < 2 ^ 32

/-- Secret register taint mask for Poly1305 5-limb accumulator inputs (`a0..a4` = `x10..x14`). -/
def POLY1305_SECRET_MASK : TaintMask := taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5]

/-- Shortened constant-time RV64IM Poly1305 5×26-bit carry propagation + branchless
    conditional subtraction modulo $2^{130}-5$ (55 insns / 220 B, 11 regs, 0 branches, 0 memory ops). -/
def opt_poly1305_reduce_words : List (BitVec 32) := [
  0x04000337#32,  -- +00: lui t1, 0x04000
  0xFFF30293#32,  -- +04: addi t0, t1, -1
  0x00500393#32,  -- +08: addi t2, zero, 5
  0x01A55793#32,  -- +0c: srli a5, a0, 26
  0x00557533#32,  -- +10: and a0, a0, t0
  0x00F585B3#32,  -- +14: add a1, a1, a5
  0x01A5D793#32,  -- +18: srli a5, a1, 26
  0x0055F5B3#32,  -- +1c: and a1, a1, t0
  0x00F60633#32,  -- +20: add a2, a2, a5
  0x01A65793#32,  -- +24: srli a5, a2, 26
  0x00567633#32,  -- +28: and a2, a2, t0
  0x00F686B3#32,  -- +2c: add a3, a3, a5
  0x01A6D793#32,  -- +30: srli a5, a3, 26
  0x0056F6B3#32,  -- +34: and a3, a3, t0
  0x00F70733#32,  -- +38: add a4, a4, a5
  0x01A75793#32,  -- +3c: srli a5, a4, 26
  0x00577733#32,  -- +40: and a4, a4, t0
  0x027787B3#32,  -- +44: mul a5, a5, t2
  0x00F50533#32,  -- +48: add a0, a0, a5
  0x01A55793#32,  -- +4c: srli a5, a0, 26
  0x00557533#32,  -- +50: and a0, a0, t0
  0x00F585B3#32,  -- +54: add a1, a1, a5
  0x01A5D793#32,  -- +58: srli a5, a1, 26
  0x0055F5B3#32,  -- +5c: and a1, a1, t0
  0x00F60633#32,  -- +60: add a2, a2, a5
  0x01A65793#32,  -- +64: srli a5, a2, 26
  0x00567633#32,  -- +68: and a2, a2, t0
  0x00F686B3#32,  -- +6c: add a3, a3, a5
  0x01A6D793#32,  -- +70: srli a5, a3, 26
  0x0056F6B3#32,  -- +74: and a3, a3, t0
  0x00F70733#32,  -- +78: add a4, a4, a5
  0x01A75793#32,  -- +7c: srli a5, a4, 26
  0x00577733#32,  -- +80: and a4, a4, t0
  0x027787B3#32,  -- +84: mul a5, a5, t2
  0x00F50533#32,  -- +88: add a0, a0, a5
  0x00550813#32,  -- +8c: addi a6, a0, 5
  0x01A85793#32,  -- +90: srli a5, a6, 26
  0x00587833#32,  -- +94: and a6, a6, t0
  0x00F587B3#32,  -- +98: add a5, a1, a5
  0x01A7D793#32,  -- +9c: srli a5, a5, 26
  0x00F607B3#32,  -- +a0: add a5, a2, a5
  0x01A7D793#32,  -- +a4: srli a5, a5, 26
  0x00F687B3#32,  -- +a8: add a5, a3, a5
  0x01A7D793#32,  -- +ac: srli a5, a5, 26
  0x00F707B3#32,  -- +b0: add a5, a4, a5
  0x406787B3#32,  -- +b4: sub a5, a5, t1
  0x43F7D893#32,  -- +b8: srai a7, a5, 63
  0x010547B3#32,  -- +bc: xor a5, a0, a6
  0x0117F7B3#32,  -- +c0: and a5, a5, a7
  0x00F84533#32,  -- +c4: xor a0, a6, a5
  0x0115F5B3#32,  -- +c8: and a1, a1, a7
  0x01167633#32,  -- +cc: and a2, a2, a7
  0x0116F6B3#32,  -- +d0: and a3, a3, a7
  0x01177733#32,  -- +d4: and a4, a4, a7
  0x00008067#32   -- +d8: ret
]

/-- Baseline dual-mask RV64IM Poly1305 5×26-bit reduction (67 insns / 268 B, 15 regs). -/
def ref_poly1305_reduce_words : List (BitVec 32) := [
  0x04000337#32,  -- +00: lui t1, 0x04000
  0xFFF30293#32,  -- +04: addi t0, t1, -1
  0x00500393#32,  -- +08: addi t2, zero, 5
  0x01A55793#32,  -- +0c: srli a5, a0, 26
  0x00557533#32,  -- +10: and a0, a0, t0
  0x00F585B3#32,  -- +14: add a1, a1, a5
  0x01A5D793#32,  -- +18: srli a5, a1, 26
  0x0055F5B3#32,  -- +1c: and a1, a1, t0
  0x00F60633#32,  -- +20: add a2, a2, a5
  0x01A65793#32,  -- +24: srli a5, a2, 26
  0x00567633#32,  -- +28: and a2, a2, t0
  0x00F686B3#32,  -- +2c: add a3, a3, a5
  0x01A6D793#32,  -- +30: srli a5, a3, 26
  0x0056F6B3#32,  -- +34: and a3, a3, t0
  0x00F70733#32,  -- +38: add a4, a4, a5
  0x01A75793#32,  -- +3c: srli a5, a4, 26
  0x00577733#32,  -- +40: and a4, a4, t0
  0x027787B3#32,  -- +44: mul a5, a5, t2
  0x00F50533#32,  -- +48: add a0, a0, a5
  0x01A55793#32,  -- +4c: srli a5, a0, 26
  0x00557533#32,  -- +50: and a0, a0, t0
  0x00F585B3#32,  -- +54: add a1, a1, a5
  0x01A5D793#32,  -- +58: srli a5, a1, 26
  0x0055F5B3#32,  -- +5c: and a1, a1, t0
  0x00F60633#32,  -- +60: add a2, a2, a5
  0x01A65793#32,  -- +64: srli a5, a2, 26
  0x00567633#32,  -- +68: and a2, a2, t0
  0x00F686B3#32,  -- +6c: add a3, a3, a5
  0x01A6D793#32,  -- +70: srli a5, a3, 26
  0x0056F6B3#32,  -- +74: and a3, a3, t0
  0x00F70733#32,  -- +78: add a4, a4, a5
  0x01A75793#32,  -- +7c: srli a5, a4, 26
  0x00577733#32,  -- +80: and a4, a4, t0
  0x027787B3#32,  -- +84: mul a5, a5, t2
  0x00F50533#32,  -- +88: add a0, a0, a5
  0x00550813#32,  -- +8c: addi a6, a0, 5
  0x01A85793#32,  -- +90: srli a5, a6, 26
  0x00587833#32,  -- +94: and a6, a6, t0
  0x00F58E33#32,  -- +98: add t3, a1, a5
  0x01AE5793#32,  -- +9c: srli a5, t3, 26
  0x005E7E33#32,  -- +a0: and t3, t3, t0
  0x00F60EB3#32,  -- +a4: add t4, a2, a5
  0x01AED793#32,  -- +a8: srli a5, t4, 26
  0x005EFEB3#32,  -- +ac: and t4, t4, t0
  0x00F68F33#32,  -- +b0: add t5, a3, a5
  0x01AF5793#32,  -- +b4: srli a5, t5, 26
  0x005F7F33#32,  -- +b8: and t5, t5, t0
  0x00F70FB3#32,  -- +bc: add t6, a4, a5
  0x406F8FB3#32,  -- +c0: sub t6, t6, t1
  0x43FFD893#32,  -- +c4: srai a7, t6, 63
  0xFFF8C293#32,  -- +c8: xori t0, a7, -1
  0x01157533#32,  -- +cc: and a0, a0, a7
  0x00587333#32,  -- +d0: and t1, a6, t0
  0x00656533#32,  -- +d4: or a0, a0, t1
  0x0115F5B3#32,  -- +d8: and a1, a1, a7
  0x005E7333#32,  -- +dc: and t1, t3, t0
  0x0065E5B3#32,  -- +e0: or a1, a1, t1
  0x01167633#32,  -- +e4: and a2, a2, a7
  0x005EF333#32,  -- +e8: and t1, t4, t0
  0x00666633#32,  -- +ec: or a2, a2, t1
  0x0116F6B3#32,  -- +f0: and a3, a3, a7
  0x005F7333#32,  -- +f4: and t1, t5, t0
  0x0066E6B3#32,  -- +f8: or a3, a3, t1
  0x01177733#32,  -- +fc: and a4, a4, a7
  0x005FF333#32,  -- +100: and t1, t6, t0
  0x00676733#32,  -- +104: or a4, a4, t1
  0x00008067#32   -- +108: ret
]

private def opt_poly1305_reduce_body : List (BitVec 32) := opt_poly1305_reduce_words.take 54
private def ref_poly1305_reduce_body : List (BitVec 32) := ref_poly1305_reduce_words.take 66

private theorem opt_poly1305_reduce_words_eq :
    opt_poly1305_reduce_words = opt_poly1305_reduce_body ++ [0x00008067#32] := rfl
private theorem ref_poly1305_reduce_words_eq :
    ref_poly1305_reduce_words = ref_poly1305_reduce_body ++ [0x00008067#32] := rfl

-- One-time per-word RV64IM decode lemmas for Poly1305
private theorem dec_p_lui_t1    : decodeStage3 0x04000337#32 = .base (.lui 6#5 0x04000#20) := rfl
private theorem dec_p_addi_t0   : decodeStage3 0xFFF30293#32 = .base (.addi 5#5 6#5 (-1#12)) := rfl
private theorem dec_p_addi_t2   : decodeStage3 0x00500393#32 = .base (.addi 7#5 0#5 5#12) := rfl
private theorem dec_p_srli_a0   : decodeStage3 0x01A55793#32 = .base (.srli 15#5 10#5 26#6) := rfl
private theorem dec_p_and_a0    : decodeStage3 0x00557533#32 = .base (.and 10#5 10#5 5#5) := rfl
private theorem dec_p_add_a1    : decodeStage3 0x00F585B3#32 = .base (.add 11#5 11#5 15#5) := rfl
private theorem dec_p_srli_a1   : decodeStage3 0x01A5D793#32 = .base (.srli 15#5 11#5 26#6) := rfl
private theorem dec_p_and_a1    : decodeStage3 0x0055F5B3#32 = .base (.and 11#5 11#5 5#5) := rfl
private theorem dec_p_add_a2    : decodeStage3 0x00F60633#32 = .base (.add 12#5 12#5 15#5) := rfl
private theorem dec_p_srli_a2   : decodeStage3 0x01A65793#32 = .base (.srli 15#5 12#5 26#6) := rfl
private theorem dec_p_and_a2    : decodeStage3 0x00567633#32 = .base (.and 12#5 12#5 5#5) := rfl
private theorem dec_p_add_a3    : decodeStage3 0x00F686B3#32 = .base (.add 13#5 13#5 15#5) := rfl
private theorem dec_p_srli_a3   : decodeStage3 0x01A6D793#32 = .base (.srli 15#5 13#5 26#6) := rfl
private theorem dec_p_and_a3    : decodeStage3 0x0056F6B3#32 = .base (.and 13#5 13#5 5#5) := rfl
private theorem dec_p_add_a4    : decodeStage3 0x00F70733#32 = .base (.add 14#5 14#5 15#5) := rfl
private theorem dec_p_srli_a4   : decodeStage3 0x01A75793#32 = .base (.srli 15#5 14#5 26#6) := rfl
private theorem dec_p_and_a4    : decodeStage3 0x00577733#32 = .base (.and 14#5 14#5 5#5) := rfl
private theorem dec_p_mul_a5    : decodeStage3 0x027787B3#32 = .mul 15#5 15#5 7#5 := rfl
private theorem dec_p_add_a0    : decodeStage3 0x00F50533#32 = .base (.add 10#5 10#5 15#5) := rfl

private theorem dec_po_addi_a6  : decodeStage3 0x00550813#32 = .base (.addi 16#5 10#5 5#12) := rfl
private theorem dec_po_srli_a6  : decodeStage3 0x01A85793#32 = .base (.srli 15#5 16#5 26#6) := rfl
private theorem dec_po_and_a6   : decodeStage3 0x00587833#32 = .base (.and 16#5 16#5 5#5) := rfl
private theorem dec_po_add_c1   : decodeStage3 0x00F587B3#32 = .base (.add 15#5 11#5 15#5) := rfl
private theorem dec_po_srli_c   : decodeStage3 0x01A7D793#32 = .base (.srli 15#5 15#5 26#6) := rfl
private theorem dec_po_add_c2   : decodeStage3 0x00F607B3#32 = .base (.add 15#5 12#5 15#5) := rfl
private theorem dec_po_add_c3   : decodeStage3 0x00F687B3#32 = .base (.add 15#5 13#5 15#5) := rfl
private theorem dec_po_add_c4   : decodeStage3 0x00F707B3#32 = .base (.add 15#5 14#5 15#5) := rfl
private theorem dec_po_sub_c4   : decodeStage3 0x406787B3#32 = .base (.sub 15#5 15#5 6#5) := rfl
private theorem dec_po_srai_a7  : decodeStage3 0x43F7D893#32 = .base (.srai 17#5 15#5 63#6) := rfl
private theorem dec_po_xor_a5   : decodeStage3 0x010547B3#32 = .base (.xor 15#5 10#5 16#5) := rfl
private theorem dec_po_and_a5   : decodeStage3 0x0117F7B3#32 = .base (.and 15#5 15#5 17#5) := rfl
private theorem dec_po_xor_a0   : decodeStage3 0x00F84533#32 = .base (.xor 10#5 16#5 15#5) := rfl
private theorem dec_po_and_a1m  : decodeStage3 0x0115F5B3#32 = .base (.and 11#5 11#5 17#5) := rfl
private theorem dec_po_and_a2m  : decodeStage3 0x01167633#32 = .base (.and 12#5 12#5 17#5) := rfl
private theorem dec_po_and_a3m  : decodeStage3 0x0116F6B3#32 = .base (.and 13#5 13#5 17#5) := rfl
private theorem dec_po_and_a4m  : decodeStage3 0x01177733#32 = .base (.and 14#5 14#5 17#5) := rfl

private theorem dec_pr_add_t3   : decodeStage3 0x00F58E33#32 = .base (.add 28#5 11#5 15#5) := rfl
private theorem dec_pr_srli_t3  : decodeStage3 0x01AE5793#32 = .base (.srli 15#5 28#5 26#6) := rfl
private theorem dec_pr_and_t3   : decodeStage3 0x005E7E33#32 = .base (.and 28#5 28#5 5#5) := rfl
private theorem dec_pr_add_t4   : decodeStage3 0x00F60EB3#32 = .base (.add 29#5 12#5 15#5) := rfl
private theorem dec_pr_srli_t4  : decodeStage3 0x01AED793#32 = .base (.srli 15#5 29#5 26#6) := rfl
private theorem dec_pr_and_t4   : decodeStage3 0x005EFEB3#32 = .base (.and 29#5 29#5 5#5) := rfl
private theorem dec_pr_add_t5   : decodeStage3 0x00F68F33#32 = .base (.add 30#5 13#5 15#5) := rfl
private theorem dec_pr_srli_t5  : decodeStage3 0x01AF5793#32 = .base (.srli 15#5 30#5 26#6) := rfl
private theorem dec_pr_and_t5   : decodeStage3 0x005F7F33#32 = .base (.and 30#5 30#5 5#5) := rfl
private theorem dec_pr_add_t6   : decodeStage3 0x00F70FB3#32 = .base (.add 31#5 14#5 15#5) := rfl
private theorem dec_pr_sub_t6   : decodeStage3 0x406F8FB3#32 = .base (.sub 31#5 31#5 6#5) := rfl
private theorem dec_pr_srai_a7  : decodeStage3 0x43FFD893#32 = .base (.srai 17#5 31#5 63#6) := rfl
private theorem dec_pr_xori_t0  : decodeStage3 0xFFF8C293#32 = .base (.xori 5#5 17#5 (-1#12)) := rfl
private theorem dec_pr_and_a0m  : decodeStage3 0x01157533#32 = .base (.and 10#5 10#5 17#5) := rfl
private theorem dec_pr_and_g0   : decodeStage3 0x00587333#32 = .base (.and 6#5 16#5 5#5) := rfl
private theorem dec_pr_or_a0    : decodeStage3 0x00656533#32 = .base (.or 10#5 10#5 6#5) := rfl
private theorem dec_pr_and_g1   : decodeStage3 0x005E7333#32 = .base (.and 6#5 28#5 5#5) := rfl
private theorem dec_pr_or_a1    : decodeStage3 0x0065E5B3#32 = .base (.or 11#5 11#5 6#5) := rfl
private theorem dec_pr_and_g2   : decodeStage3 0x005EF333#32 = .base (.and 6#5 29#5 5#5) := rfl
private theorem dec_pr_or_a2    : decodeStage3 0x00666633#32 = .base (.or 12#5 12#5 6#5) := rfl
private theorem dec_pr_and_g3   : decodeStage3 0x005F7333#32 = .base (.and 6#5 30#5 5#5) := rfl
private theorem dec_pr_or_a3    : decodeStage3 0x0066E6B3#32 = .base (.or 13#5 13#5 6#5) := rfl
private theorem dec_pr_and_g4   : decodeStage3 0x005FF333#32 = .base (.and 6#5 31#5 5#5) := rfl
private theorem dec_pr_or_a4    : decodeStage3 0x00676733#32 = .base (.or 14#5 14#5 6#5) := rfl

private def poly1305_pass_inss : List Stage3Instr := [
  .base (.srli 15#5 10#5 26#6), .base (.and 10#5 10#5 5#5), .base (.add 11#5 11#5 15#5),
  .base (.srli 15#5 11#5 26#6), .base (.and 11#5 11#5 5#5), .base (.add 12#5 12#5 15#5),
  .base (.srli 15#5 12#5 26#6), .base (.and 12#5 12#5 5#5), .base (.add 13#5 13#5 15#5),
  .base (.srli 15#5 13#5 26#6), .base (.and 13#5 13#5 5#5), .base (.add 14#5 14#5 15#5),
  .base (.srli 15#5 14#5 26#6), .base (.and 14#5 14#5 5#5), .mul 15#5 15#5 7#5, .base (.add 10#5 10#5 15#5)
]

private def poly1305_setup_inss : List Stage3Instr := [
  .base (.lui 6#5 0x04000#20),
  .base (.addi 5#5 6#5 (-1#12)),
  .base (.addi 7#5 0#5 5#12)
]

private def opt_poly1305_step3_inss : List Stage3Instr := [
  .base (.addi 16#5 10#5 5#12), .base (.srli 15#5 16#5 26#6), .base (.and 16#5 16#5 5#5),
  .base (.add 15#5 11#5 15#5), .base (.srli 15#5 15#5 26#6),
  .base (.add 15#5 12#5 15#5), .base (.srli 15#5 15#5 26#6),
  .base (.add 15#5 13#5 15#5), .base (.srli 15#5 15#5 26#6),
  .base (.add 15#5 14#5 15#5), .base (.sub 15#5 15#5 6#5), .base (.srai 17#5 15#5 63#6),
  .base (.xor 15#5 10#5 16#5), .base (.and 15#5 15#5 17#5), .base (.xor 10#5 16#5 15#5),
  .base (.and 11#5 11#5 17#5), .base (.and 12#5 12#5 17#5),
  .base (.and 13#5 13#5 17#5), .base (.and 14#5 14#5 17#5)
]

private def ref_poly1305_step3_inss : List Stage3Instr := [
  .base (.addi 16#5 10#5 5#12), .base (.srli 15#5 16#5 26#6), .base (.and 16#5 16#5 5#5),
  .base (.add 28#5 11#5 15#5), .base (.srli 15#5 28#5 26#6), .base (.and 28#5 28#5 5#5),
  .base (.add 29#5 12#5 15#5), .base (.srli 15#5 29#5 26#6), .base (.and 29#5 29#5 5#5),
  .base (.add 30#5 13#5 15#5), .base (.srli 15#5 30#5 26#6), .base (.and 30#5 30#5 5#5),
  .base (.add 31#5 14#5 15#5), .base (.sub 31#5 31#5 6#5), .base (.srai 17#5 31#5 63#6),
  .base (.xori 5#5 17#5 (-1#12)),
  .base (.and 10#5 10#5 17#5), .base (.and 6#5 16#5 5#5), .base (.or 10#5 10#5 6#5),
  .base (.and 11#5 11#5 17#5), .base (.and 6#5 28#5 5#5), .base (.or 11#5 11#5 6#5),
  .base (.and 12#5 12#5 17#5), .base (.and 6#5 29#5 5#5), .base (.or 12#5 12#5 6#5),
  .base (.and 13#5 13#5 17#5), .base (.and 6#5 30#5 5#5), .base (.or 13#5 13#5 6#5),
  .base (.and 14#5 14#5 17#5), .base (.and 6#5 31#5 5#5), .base (.or 14#5 14#5 6#5)
]

private def opt_poly1305_inss : List Stage3Instr :=
  poly1305_setup_inss ++ poly1305_pass_inss ++ poly1305_pass_inss ++ opt_poly1305_step3_inss

private def ref_poly1305_inss : List Stage3Instr :=
  poly1305_setup_inss ++ poly1305_pass_inss ++ poly1305_pass_inss ++ ref_poly1305_step3_inss

private theorem opt_poly1305_map_decode :
    opt_poly1305_reduce_body.map decodeStage3 = opt_poly1305_inss := by
  simp only [opt_poly1305_reduce_body, opt_poly1305_reduce_words, opt_poly1305_inss,
    poly1305_setup_inss, poly1305_pass_inss, opt_poly1305_step3_inss,
    List.take, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    dec_p_lui_t1, dec_p_addi_t0, dec_p_addi_t2,
    dec_p_srli_a0, dec_p_and_a0, dec_p_add_a1,
    dec_p_srli_a1, dec_p_and_a1, dec_p_add_a2,
    dec_p_srli_a2, dec_p_and_a2, dec_p_add_a3,
    dec_p_srli_a3, dec_p_and_a3, dec_p_add_a4,
    dec_p_srli_a4, dec_p_and_a4, dec_p_mul_a5, dec_p_add_a0,
    dec_po_addi_a6, dec_po_srli_a6, dec_po_and_a6,
    dec_po_add_c1, dec_po_srli_c, dec_po_add_c2, dec_po_add_c3, dec_po_add_c4,
    dec_po_sub_c4, dec_po_srai_a7, dec_po_xor_a5, dec_po_and_a5, dec_po_xor_a0,
    dec_po_and_a1m, dec_po_and_a2m, dec_po_and_a3m, dec_po_and_a4m]

private theorem ref_poly1305_map_decode :
    ref_poly1305_reduce_body.map decodeStage3 = ref_poly1305_inss := by
  simp only [ref_poly1305_reduce_body, ref_poly1305_reduce_words, ref_poly1305_inss,
    poly1305_setup_inss, poly1305_pass_inss, ref_poly1305_step3_inss,
    List.take, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    dec_p_lui_t1, dec_p_addi_t0, dec_p_addi_t2,
    dec_p_srli_a0, dec_p_and_a0, dec_p_add_a1,
    dec_p_srli_a1, dec_p_and_a1, dec_p_add_a2,
    dec_p_srli_a2, dec_p_and_a2, dec_p_add_a3,
    dec_p_srli_a3, dec_p_and_a3, dec_p_add_a4,
    dec_p_srli_a4, dec_p_and_a4, dec_p_mul_a5, dec_p_add_a0,
    dec_po_addi_a6, dec_po_srli_a6, dec_po_and_a6,
    dec_pr_add_t3, dec_pr_srli_t3, dec_pr_and_t3,
    dec_pr_add_t4, dec_pr_srli_t4, dec_pr_and_t4,
    dec_pr_add_t5, dec_pr_srli_t5, dec_pr_and_t5,
    dec_pr_add_t6, dec_pr_sub_t6, dec_pr_srai_a7, dec_pr_xori_t0,
    dec_pr_and_a0m, dec_pr_and_g0, dec_pr_or_a0,
    dec_po_and_a1m, dec_pr_and_g1, dec_pr_or_a1,
    dec_po_and_a2m, dec_pr_and_g2, dec_pr_or_a2,
    dec_po_and_a3m, dec_pr_and_g3, dec_pr_or_a3,
    dec_po_and_a4m, dec_pr_and_g4, dec_pr_or_a4]

-- Exact BitVec 64 arithmetic lemmas for Poly1305 5x26-bit carry & branchless conditional subtraction
private theorem pow26_const_eq : ((0x04000#20 ++ 0#12).signExtend 64) = POW26_BV := by decide
private theorem mask26_const_eq : POW26_BV + (-1#12).signExtend 64 = MASK26_BV := by decide
private theorem five_const_eq : 0#64 + (5#12).signExtend 64 = 5#64 := by decide
private theorem five_imm_eq : (5#12).signExtend 64 = 5#64 := by decide
private theorem allOnes_imm_eq : (-1#12).signExtend 64 = BitVec.allOnes 64 := by decide

private theorem bv64_and_mask26_toNat (x : BitVec 64) :
    (x &&& MASK26_BV).toNat = x.toNat % 2 ^ 26 := by
  rw [BitVec.toNat_and, show MASK26_BV.toNat = 2 ^ 26 - 1 by decide]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases hi : i < 26 <;> simp [hi]

private theorem bv64_srli26_toNat (x : BitVec 64) :
    (x >>> 26).toNat = x.toNat / 2 ^ 26 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_sshiftRight63_sub_pow26 (x : BitVec 64) (hx : x.toNat ≤ 2 ^ 26) :
    BitVec.sshiftRight (x - POW26_BV) 63 =
      if x.toNat = 2 ^ 26 then 0#64 else BitVec.allOnes 64 := by
  by_cases hEq : x.toNat = 2 ^ 26
  · have hxEq : x = POW26_BV := BitVec.eq_of_toNat_eq (by rw [hEq]; decide)
    rw [hxEq, BitVec.sub_self]; decide
  · simp only [hEq, ↓reduceIte]
    have hlt : x.toNat < 2 ^ 26 := by omega
    have hSubNat : (x - POW26_BV).toNat = 2 ^ 64 - 2 ^ 26 + x.toNat := by
      rw [BitVec.toNat_sub, show POW26_BV.toNat = 2 ^ 26 by decide]; omega
    have hMsb : (x - POW26_BV).msb = true := by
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

private def poly1305PassBv (h0 h1 h2 h3 h4 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let c0 := h0 >>> 26
  let a0 := h0 &&& MASK26_BV
  let b1 := h1 + c0
  let c1 := b1 >>> 26
  let a1 := b1 &&& MASK26_BV
  let b2 := h2 + c1
  let c2 := b2 >>> 26
  let a2 := b2 &&& MASK26_BV
  let b3 := h3 + c2
  let c3 := b3 >>> 26
  let a3 := b3 &&& MASK26_BV
  let b4 := h4 + c3
  let c4 := b4 >>> 26
  let a4 := b4 &&& MASK26_BV
  let a0' := a0 + (c4 * 5#64)
  (a0', a1, a2, a3, a4)

private def poly1305OptStep3Bv (h0 h1 h2 h3 h4 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let g0_raw := h0 + 5#64
  let c0 := g0_raw >>> 26
  let g0 := g0_raw &&& MASK26_BV
  let c1 := (h1 + c0) >>> 26
  let c2 := (h2 + c1) >>> 26
  let c3 := (h3 + c2) >>> 26
  let g4 := (h4 + c3) - POW26_BV
  let mask := BitVec.sshiftRight g4 63
  let o0 := g0 ^^^ ((h0 ^^^ g0) &&& mask)
  (o0, h1 &&& mask, h2 &&& mask, h3 &&& mask, h4 &&& mask)

private def poly1305RefStep3Bv (h0 h1 h2 h3 h4 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let g0_raw := h0 + 5#64
  let c0 := g0_raw >>> 26
  let g0 := g0_raw &&& MASK26_BV
  let g1_raw := h1 + c0
  let c1 := g1_raw >>> 26
  let g1 := g1_raw &&& MASK26_BV
  let g2_raw := h2 + c1
  let c2 := g2_raw >>> 26
  let g2 := g2_raw &&& MASK26_BV
  let g3_raw := h3 + c2
  let c3 := g3_raw >>> 26
  let g3 := g3_raw &&& MASK26_BV
  let g4 := (h4 + c3) - POW26_BV
  let mask := BitVec.sshiftRight g4 63
  let nmask := mask ^^^ BitVec.allOnes 64
  ((h0 &&& mask) ||| (g0 &&& nmask),
   (h1 &&& mask) ||| (g1 &&& nmask),
   (h2 &&& mask) ||| (g2 &&& nmask),
   (h3 &&& mask) ||| (g3 &&& nmask),
   (h4 &&& mask) ||| (g4 &&& nmask))

private theorem nat_pow26_pos : 0 < 2 ^ 26 := by decide
private theorem nat_mod_pow26_lt (x : Nat) : x % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt x nat_pow26_pos
private theorem nat_div_pow26_lt {x B : Nat} (h : x < B * 2 ^ 26) : x / 2 ^ 26 < B :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
private theorem nat_div_pow26_le {x B : Nat} (h : x < (B + 1) * 2 ^ 26) : x / 2 ^ 26 ≤ B :=
  Nat.le_of_lt_succ (nat_div_pow26_lt h)
private theorem nat_add_lt_2_64 {a b : Nat} (ha : a < 2 ^ 34) (hb : b < 2 ^ 34) : a + b < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add ha hb) (by decide)
private theorem nat_mul5_lt_2_64 {c : Nat} (hc : c < 2 ^ 34) : c * 5 < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hc (by decide)) (by decide)
private theorem bv64_add_toNat_of_lt {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem carry_step_scale (x h k : Nat) :
    x * k + h * (2 ^ 26 * k) = (x % 2 ^ 26) * k + (h + x / 2 ^ 26) * (2 ^ 26 * k) := by
  have hdm : x % 2 ^ 26 + 2 ^ 26 * (x / 2 ^ 26) = x := Nat.mod_add_div x (2 ^ 26)
  conv => lhs; rw [← hdm]
  rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (2 ^ 26) (x / 2 ^ 26), Nat.mul_assoc,
      ← Nat.add_mul, Nat.add_comm (x / 2 ^ 26) h]

private theorem carry_chain4_nat (x0 h1 h2 h3 h4 : Nat) :
    let c0 := x0 / 2 ^ 26; let a0 := x0 % 2 ^ 26
    let x1 := h1 + c0; let c1 := x1 / 2 ^ 26; let a1 := x1 % 2 ^ 26
    let x2 := h2 + c1; let c2 := x2 / 2 ^ 26; let a2 := x2 % 2 ^ 26
    let x3 := h3 + c2; let c3 := x3 / 2 ^ 26; let a3 := x3 % 2 ^ 26
    let x4 := h4 + c3
    x0 + h1 * 2 ^ 26 + h2 * 2 ^ 52 + h3 * 2 ^ 78 + h4 * 2 ^ 104 =
      a0 + a1 * 2 ^ 26 + a2 * 2 ^ 52 + a3 * 2 ^ 78 + x4 * 2 ^ 104 := by
  dsimp only
  let a0 := x0 % 2 ^ 26; let x1 := h1 + x0 / 2 ^ 26
  let a1 := x1 % 2 ^ 26; let x2 := h2 + x1 / 2 ^ 26
  let a2 := x2 % 2 ^ 26; let x3 := h3 + x2 / 2 ^ 26
  let a3 := x3 % 2 ^ 26; let x4 := h4 + x3 / 2 ^ 26
  have h0 : x0 + h1 * 2 ^ 26 = a0 + x1 * 2 ^ 26 := by
    have := carry_step_scale x0 h1 1; simpa only [Nat.mul_one] using this
  have h1s : x1 * 2 ^ 26 + h2 * 2 ^ 52 = a1 * 2 ^ 26 + x2 * 2 ^ 52 := by
    have := carry_step_scale x1 h2 (2 ^ 26)
    simpa only [show (2 ^ 26 : Nat) * 2 ^ 26 = 2 ^ 52 by decide] using this
  have h2s : x2 * 2 ^ 52 + h3 * 2 ^ 78 = a2 * 2 ^ 52 + x3 * 2 ^ 78 := by
    have := carry_step_scale x2 h3 (2 ^ 52)
    simpa only [show (2 ^ 26 : Nat) * 2 ^ 52 = 2 ^ 78 by decide] using this
  have h3s : x3 * 2 ^ 78 + h4 * 2 ^ 104 = a3 * 2 ^ 78 + x4 * 2 ^ 104 := by
    have := carry_step_scale x3 h4 (2 ^ 78)
    simpa only [show (2 ^ 26 : Nat) * 2 ^ 78 = 2 ^ 104 by decide] using this
  calc
    x0 + h1 * 2 ^ 26 + h2 * 2 ^ 52 + h3 * 2 ^ 78 + h4 * 2 ^ 104
      = a0 + (x1 * 2 ^ 26 + h2 * 2 ^ 52) + h3 * 2 ^ 78 + h4 * 2 ^ 104 := by
        rw [h0, Nat.add_assoc a0]
    _ = a0 + a1 * 2 ^ 26 + (x2 * 2 ^ 52 + h3 * 2 ^ 78) + h4 * 2 ^ 104 := by
        rw [h1s, ← Nat.add_assoc a0, Nat.add_assoc (a0 + a1 * 2 ^ 26)]
    _ = a0 + a1 * 2 ^ 26 + a2 * 2 ^ 52 + (x3 * 2 ^ 78 + h4 * 2 ^ 104) := by
        rw [h2s, ← Nat.add_assoc (a0 + a1 * 2 ^ 26), Nat.add_assoc (a0 + a1 * 2 ^ 26 + a2 * 2 ^ 52)]
    _ = a0 + a1 * 2 ^ 26 + a2 * 2 ^ 52 + a3 * 2 ^ 78 + x4 * 2 ^ 104 := by
        rw [h3s, ← Nat.add_assoc (a0 + a1 * 2 ^ 26 + a2 * 2 ^ 52)]

private theorem poly1305_pass_alg_eq (h0 h1 h2 h3 h4 : Nat) :
    let c0 := h0 / 2 ^ 26; let a0 := h0 % 2 ^ 26
    let x1 := h1 + c0; let c1 := x1 / 2 ^ 26; let a1 := x1 % 2 ^ 26
    let x2 := h2 + c1; let c2 := x2 / 2 ^ 26; let a2 := x2 % 2 ^ 26
    let x3 := h3 + c2; let c3 := x3 / 2 ^ 26; let a3 := x3 % 2 ^ 26
    let x4 := h4 + c3; let c4 := x4 / 2 ^ 26; let a4 := x4 % 2 ^ 26
    h0 + h1 * 2 ^ 26 + h2 * 2 ^ 52 + h3 * 2 ^ 78 + h4 * 2 ^ 104 =
      (a0 + c4 * 5) + a1 * 2 ^ 26 + a2 * 2 ^ 52 + a3 * 2 ^ 78 + a4 * 2 ^ 104 + c4 * POLY1305_P := by
  dsimp only
  rw [carry_chain4_nat h0 h1 h2 h3 h4]
  let x4 := h4 + (h3 + (h2 + (h1 + h0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26
  have hdm : x4 % 2 ^ 26 + 2 ^ 26 * (x4 / 2 ^ 26) = x4 := Nat.mod_add_div x4 (2 ^ 26)
  have hPow130 : (2 ^ 26 : Nat) * 2 ^ 104 = 5 + POLY1305_P := by decide
  have hx4Mul : x4 * 2 ^ 104 = (x4 % 2 ^ 26) * 2 ^ 104 + (x4 / 2 ^ 26) * 5 + (x4 / 2 ^ 26) * POLY1305_P := by
    conv => lhs; rw [← hdm]
    rw [Nat.add_mul, Nat.mul_comm (2 ^ 26) (x4 / 2 ^ 26), Nat.mul_assoc,
        hPow130, Nat.mul_add, Nat.add_assoc]
  change _ + x4 * 2 ^ 104 = _
  rw [hx4Mul]
  simp only [Nat.add_assoc]
  have hShift : ∀ u v w : Nat, u + (v + w) = v + (u + w) := fun u v w => by
    rw [← Nat.add_assoc, Nat.add_comm u v, Nat.add_assoc]
  rw [hShift ((x4 % 2 ^ 26) * 2 ^ 104) ((x4 / 2 ^ 26) * 5),
      hShift (_ * 2 ^ 78) ((x4 / 2 ^ 26) * 5),
      hShift (_ * 2 ^ 52) ((x4 / 2 ^ 26) * 5),
      hShift (_ * 2 ^ 26) ((x4 / 2 ^ 26) * 5)]

private theorem poly1305Pass_mod_and_bounds (h0 h1 h2 h3 h4 : BitVec 64)
    (hh0 : h0.toNat < 2 ^ 33) (hh1 : h1.toNat < 2 ^ 33) (hh2 : h2.toNat < 2 ^ 33)
    (hh3 : h3.toNat < 2 ^ 33) (hh4 : h4.toNat < 2 ^ 33) :
    let (a0, a1, a2, a3, a4) := poly1305PassBv h0 h1 h2 h3 h4
    poly1305Val a0 a1 a2 a3 a4 % POLY1305_P = poly1305Val h0 h1 h2 h3 h4 % POLY1305_P ∧
    a0.toNat = h0.toNat % 2 ^ 26 + ((h4.toNat + (h3.toNat + (h2.toNat + (h1.toNat + h0.toNat / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) * 5 ∧
    a1.toNat < 2 ^ 26 ∧ a2.toNat < 2 ^ 26 ∧ a3.toNat < 2 ^ 26 ∧ a4.toNat < 2 ^ 26 := by
  dsimp only [poly1305PassBv]
  let c0 := h0 >>> 26
  let a0 := h0 &&& MASK26_BV
  let x1 := h1 + c0
  let c1 := x1 >>> 26
  let a1 := x1 &&& MASK26_BV
  let x2 := h2 + c1
  let c2 := x2 >>> 26
  let a2 := x2 &&& MASK26_BV
  let x3 := h3 + c2
  let c3 := x3 >>> 26
  let a3 := x3 &&& MASK26_BV
  let x4 := h4 + c3
  let c4 := x4 >>> 26
  let a4 := x4 &&& MASK26_BV
  let a0' := a0 + (c4 * 5#64)
  have h33_34 : ∀ n, n < 2 ^ 33 → n < 2 ^ 34 := fun _ hn => Nat.lt_trans hn (by decide)
  have hc0 : c0.toNat = h0.toNat / 2 ^ 26 := bv64_srli26_toNat h0
  have ha0 : a0.toNat = h0.toNat % 2 ^ 26 := bv64_and_mask26_toNat h0
  have hc0Lt : c0.toNat < 2 ^ 7 := by
    rw [hc0]; exact nat_div_pow26_lt (by simpa only [show (2 ^ 33 : Nat) = 2 ^ 7 * 2 ^ 26 by decide] using hh0)
  have hx1 : x1.toNat = h1.toNat + c0.toNat :=
    bv64_add_toNat_of_lt (nat_add_lt_2_64 (h33_34 _ hh1) (Nat.lt_trans hc0Lt (by decide)))
  have hx1Lt : x1.toNat < 129 * 2 ^ 26 := by rw [hx1]; exact Nat.lt_trans (Nat.add_lt_add hh1 hc0Lt) (by decide)
  have hc1 : c1.toNat = x1.toNat / 2 ^ 26 := bv64_srli26_toNat x1
  have ha1 : a1.toNat = x1.toNat % 2 ^ 26 := bv64_and_mask26_toNat x1
  have hc1Lt : c1.toNat < 129 := by rw [hc1]; exact nat_div_pow26_lt hx1Lt
  have hx2 : x2.toNat = h2.toNat + c1.toNat :=
    bv64_add_toNat_of_lt (nat_add_lt_2_64 (h33_34 _ hh2) (Nat.lt_trans hc1Lt (by decide)))
  have hx2Lt : x2.toNat < 129 * 2 ^ 26 := by rw [hx2]; exact Nat.lt_trans (Nat.add_lt_add hh2 hc1Lt) (by decide)
  have hc2 : c2.toNat = x2.toNat / 2 ^ 26 := bv64_srli26_toNat x2
  have ha2 : a2.toNat = x2.toNat % 2 ^ 26 := bv64_and_mask26_toNat x2
  have hc2Lt : c2.toNat < 129 := by rw [hc2]; exact nat_div_pow26_lt hx2Lt
  have hx3 : x3.toNat = h3.toNat + c2.toNat :=
    bv64_add_toNat_of_lt (nat_add_lt_2_64 (h33_34 _ hh3) (Nat.lt_trans hc2Lt (by decide)))
  have hx3Lt : x3.toNat < 129 * 2 ^ 26 := by rw [hx3]; exact Nat.lt_trans (Nat.add_lt_add hh3 hc2Lt) (by decide)
  have hc3 : c3.toNat = x3.toNat / 2 ^ 26 := bv64_srli26_toNat x3
  have ha3 : a3.toNat = x3.toNat % 2 ^ 26 := bv64_and_mask26_toNat x3
  have hc3Lt : c3.toNat < 129 := by rw [hc3]; exact nat_div_pow26_lt hx3Lt
  have hx4 : x4.toNat = h4.toNat + c3.toNat :=
    bv64_add_toNat_of_lt (nat_add_lt_2_64 (h33_34 _ hh4) (Nat.lt_trans hc3Lt (by decide)))
  have hx4Lt : x4.toNat < 129 * 2 ^ 26 := by rw [hx4]; exact Nat.lt_trans (Nat.add_lt_add hh4 hc3Lt) (by decide)
  have hc4 : c4.toNat = x4.toNat / 2 ^ 26 := bv64_srli26_toNat x4
  have ha4 : a4.toNat = x4.toNat % 2 ^ 26 := bv64_and_mask26_toNat x4
  have hc4Lt : c4.toNat < 129 := by rw [hc4]; exact nat_div_pow26_lt hx4Lt
  have hm5 : (c4 * 5#64).toNat = c4.toNat * 5 := by
    rw [BitVec.toNat_mul, show (5#64).toNat = 5 from rfl,
        Nat.mod_eq_of_lt (nat_mul5_lt_2_64 (Nat.lt_trans hc4Lt (by decide)))]
  have ha0Lt : a0.toNat < 2 ^ 26 := by rw [ha0]; exact nat_mod_pow26_lt _
  have hm5Lt : (c4 * 5#64).toNat < 645 := by rw [hm5]; exact Nat.mul_lt_mul_of_pos_right hc4Lt (by decide)
  have ha0' : a0'.toNat = a0.toNat + c4.toNat * 5 := by
    show (a0 + (c4 * 5#64)).toNat = _
    rw [bv64_add_toNat_of_lt (nat_add_lt_2_64 (Nat.lt_trans ha0Lt (by decide)) (Nat.lt_trans hm5Lt (by decide))), hm5]
  have ha0'Eq : a0'.toNat =
      h0.toNat % 2 ^ 26 + ((h4.toNat + (h3.toNat + (h2.toNat + (h1.toNat + h0.toNat / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) * 5 := by
    rw [ha0', ha0, hc4, hx4, hc3, hx3, hc2, hx2, hc1, hx1, hc0]
  have hModEq : poly1305Val h0 h1 h2 h3 h4 = poly1305Val a0' a1 a2 a3 a4 + c4.toNat * POLY1305_P := by
    unfold poly1305Val
    rw [ha0'Eq, ha1, hx1, hc0, ha2, hx2, hc1, hx1, hc0, ha3, hx3, hc2, hx2, hc1, hx1, hc0,
        ha4, hx4, hc3, hx3, hc2, hx2, hc1, hx1, hc0, hc4, hx4, hc3, hx3, hc2, hx2, hc1, hx1, hc0]
    exact poly1305_pass_alg_eq h0.toNat h1.toNat h2.toNat h3.toNat h4.toNat
  show poly1305Val a0' a1 a2 a3 a4 % POLY1305_P = poly1305Val h0 h1 h2 h3 h4 % POLY1305_P ∧
    a0'.toNat = h0.toNat % 2 ^ 26 + ((h4.toNat + (h3.toNat + (h2.toNat + (h1.toNat + h0.toNat / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) * 5 ∧
    a1.toNat < 2 ^ 26 ∧ a2.toNat < 2 ^ 26 ∧ a3.toNat < 2 ^ 26 ∧ a4.toNat < 2 ^ 26
  refine ⟨?_, ha0'Eq, by rw [ha1]; exact nat_mod_pow26_lt _, by rw [ha2]; exact nat_mod_pow26_lt _,
          by rw [ha3]; exact nat_mod_pow26_lt _, by rw [ha4]; exact nat_mod_pow26_lt _⟩
  rw [hModEq, Nat.add_mul_mod_self_right]

private theorem step3_carry_le_one {b c : Nat} (hb : b < 2 ^ 26) (hc : c ≤ 1) :
    (b + c) / 2 ^ 26 ≤ 1 :=
  nat_div_pow26_le (Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_pred_of_lt hb) hc) (by decide))

private theorem step3_carry_eq_one {b c : Nat} (hb : b < 2 ^ 26) (hc : c ≤ 1)
    (heq : b + c = 2 ^ 26) : b = 2 ^ 26 - 1 ∧ c = 1 := by
  have hc1 : c = 1 := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · exact absurd heq (Nat.ne_of_lt (by simpa using hb))
    · exact Nat.le_antisymm hc hpos
  subst hc1
  exact ⟨Nat.eq_sub_of_add_eq heq, rfl⟩

private theorem step3_div_eq_one {b c : Nat} (hb : b < 2 ^ 26) (hc : c ≤ 1)
    (hdiv : (b + c) / 2 ^ 26 = 1) : b = 2 ^ 26 - 1 ∧ c = 1 ∧ (b + c) % 2 ^ 26 = 0 := by
  have hle : b + c ≤ 2 ^ 26 := Nat.le_trans (Nat.add_le_add (Nat.le_pred_of_lt hb) hc) (by decide)
  have hge : 2 ^ 26 ≤ b + c := by
    have := Nat.mod_add_div (b + c) (2 ^ 26)
    rw [hdiv, Nat.mul_one] at this
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq this)
  have heq : b + c = 2 ^ 26 := Nat.le_antisymm hle hge
  have ⟨hb', hc'⟩ := step3_carry_eq_one hb hc heq
  exact ⟨hb', hc', by rw [heq]⟩

private theorem poly1305_step3_wrap_nat {b0 b1 b2 b3 b4 g0 g1 g2 g3 s4 : Nat}
    (hb0 : b0 < 2 ^ 26) (hb1 : b1 < 2 ^ 26) (hb2 : b2 < 2 ^ 26) (hb3 : b3 < 2 ^ 26) (hb4 : b4 < 2 ^ 26)
    (hg0 : g0 = (b0 + 5) % 2 ^ 26)
    (hg1 : g1 = (b1 + (b0 + 5) / 2 ^ 26) % 2 ^ 26)
    (hg2 : g2 = (b2 + (b1 + (b0 + 5) / 2 ^ 26) / 2 ^ 26) % 2 ^ 26)
    (hg3 : g3 = (b3 + (b2 + (b1 + (b0 + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) % 2 ^ 26)
    (hs4 : s4 = b4 + (b3 + (b2 + (b1 + (b0 + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26)
    (hWrap : s4 = 2 ^ 26) :
    g0 < 5 ∧ g1 = 0 ∧ g2 = 0 ∧ g3 = 0 ∧
    b0 + b1 * 2 ^ 26 + b2 * 2 ^ 52 + b3 * 2 ^ 78 + b4 * 2 ^ 104 = g0 + POLY1305_P := by
  have hc0Le : (b0 + 5) / 2 ^ 26 ≤ 1 :=
    nat_div_pow26_le (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_pred_of_lt hb0) 5) (by decide))
  have hc1Le : (b1 + (b0 + 5) / 2 ^ 26) / 2 ^ 26 ≤ 1 := step3_carry_le_one hb1 hc0Le
  have hc2Le : (b2 + (b1 + (b0 + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 ≤ 1 := step3_carry_le_one hb2 hc1Le
  have hc3Le : (b3 + (b2 + (b1 + (b0 + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 ≤ 1 := step3_carry_le_one hb3 hc2Le
  have ⟨hb4e, hc3⟩ := step3_carry_eq_one hb4 hc3Le (hs4.symm.trans hWrap)
  have ⟨hb3e, hc2, hg3m⟩ := step3_div_eq_one hb3 hc2Le hc3
  have ⟨hb2e, hc1, hg2m⟩ := step3_div_eq_one hb2 hc1Le hc2
  have ⟨hb1e, hc0, hg1m⟩ := step3_div_eq_one hb1 hc0Le hc1
  have hb0Add : g0 + 2 ^ 26 = b0 + 5 := by
    have := Nat.mod_add_div (b0 + 5) (2 ^ 26)
    rw [← hg0, hc0, Nat.mul_one] at this; exact this
  have hg0lt : g0 < 5 :=
    Nat.lt_of_add_lt_add_right (by rw [hb0Add, Nat.add_comm 5]; exact Nat.add_lt_add_right hb0 5)
  have hUpper : (2 ^ 26 - 1) * 2 ^ 26 + (2 ^ 26 - 1) * 2 ^ 52 + (2 ^ 26 - 1) * 2 ^ 78 + (2 ^ 26 - 1) * 2 ^ 104 =
      2 ^ 130 - 2 ^ 26 := by decide
  have hSum5 : b0 + b1 * 2 ^ 26 + b2 * 2 ^ 52 + b3 * 2 ^ 78 + b4 * 2 ^ 104 + 5 = g0 + POLY1305_P + 5 := by
    rw [hb1e, hb2e, hb3e, hb4e]
    simp only [Nat.add_assoc]
    have hGrp : (2 ^ 26 - 1) * 2 ^ 26 + ((2 ^ 26 - 1) * 2 ^ 52 + ((2 ^ 26 - 1) * 2 ^ 78 + ((2 ^ 26 - 1) * 2 ^ 104 + 5))) =
        (2 ^ 130 - 2 ^ 26) + 5 := by
      rw [← Nat.add_assoc ((2 ^ 26 - 1) * 2 ^ 78), ← Nat.add_assoc ((2 ^ 26 - 1) * 2 ^ 52),
          ← Nat.add_assoc ((2 ^ 26 - 1) * 2 ^ 26), hUpper]
    rw [hGrp, ← Nat.add_assoc b0, Nat.add_comm b0 (2 ^ 130 - 2 ^ 26), Nat.add_assoc (2 ^ 130 - 2 ^ 26),
        ← hb0Add, ← Nat.add_assoc (2 ^ 130 - 2 ^ 26), Nat.add_comm (2 ^ 130 - 2 ^ 26) g0,
        Nat.add_assoc g0, show (2 ^ 130 - 2 ^ 26) + 2 ^ 26 = POLY1305_P + 5 by decide]
  exact ⟨hg0lt, hg1.trans hg1m, hg2.trans hg2m, hg3.trans hg3m, Nat.add_right_cancel hSum5⟩

private theorem poly1305_step3_nowrap_nat {b0 b1 b2 b3 b4 s4 : Nat}
    (hs4 : s4 = b4 + (b3 + (b2 + (b1 + (b0 + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26)
    (hNoWrap : s4 < 2 ^ 26) :
    b0 + b1 * 2 ^ 26 + b2 * 2 ^ 52 + b3 * 2 ^ 78 + b4 * 2 ^ 104 < POLY1305_P := by
  have hChain := carry_chain4_nat (b0 + 5) b1 b2 b3 b4
  dsimp only at hChain
  rw [← hs4] at hChain
  have hLe0 : (b0 + 5) % 2 ^ 26 ≤ 2 ^ 26 - 1 := Nat.le_pred_of_lt (nat_mod_pow26_lt _)
  have hLe1 : (b1 + (b0 + 5) / 2 ^ 26) % 2 ^ 26 ≤ 2 ^ 26 - 1 := Nat.le_pred_of_lt (nat_mod_pow26_lt _)
  have hLe2 : (b2 + (b1 + (b0 + 5) / 2 ^ 26) / 2 ^ 26) % 2 ^ 26 ≤ 2 ^ 26 - 1 := Nat.le_pred_of_lt (nat_mod_pow26_lt _)
  have hLe3 : (b3 + (b2 + (b1 + (b0 + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) % 2 ^ 26 ≤ 2 ^ 26 - 1 := Nat.le_pred_of_lt (nat_mod_pow26_lt _)
  have hLe4 : s4 ≤ 2 ^ 26 - 1 := Nat.le_pred_of_lt hNoWrap
  have hMax : (2 ^ 26 - 1) + (2 ^ 26 - 1) * 2 ^ 26 + (2 ^ 26 - 1) * 2 ^ 52 + (2 ^ 26 - 1) * 2 ^ 78 + (2 ^ 26 - 1) * 2 ^ 104 <
      POLY1305_P + 5 := by decide
  have hRhsLt : (b0 + 5) % 2 ^ 26 +
      (b1 + (b0 + 5) / 2 ^ 26) % 2 ^ 26 * 2 ^ 26 +
      (b2 + (b1 + (b0 + 5) / 2 ^ 26) / 2 ^ 26) % 2 ^ 26 * 2 ^ 52 +
      (b3 + (b2 + (b1 + (b0 + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) % 2 ^ 26 * 2 ^ 78 +
      s4 * 2 ^ 104 < POLY1305_P + 5 :=
    Nat.lt_of_le_of_lt
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add hLe0 (Nat.mul_le_mul_right _ hLe1))
            (Nat.mul_le_mul_right _ hLe2))
          (Nat.mul_le_mul_right _ hLe3))
        (Nat.mul_le_mul_right _ hLe4)) hMax
  rw [← hChain] at hRhsLt
  have hPlus5 : b0 + b1 * 2 ^ 26 + b2 * 2 ^ 52 + b3 * 2 ^ 78 + b4 * 2 ^ 104 + 5 =
      b0 + 5 + b1 * 2 ^ 26 + b2 * 2 ^ 52 + b3 * 2 ^ 78 + b4 * 2 ^ 104 := by
    simp only [Nat.add_assoc]
    rw [Nat.add_comm (b4 * 2 ^ 104) 5, ← Nat.add_assoc (b3 * 2 ^ 78), Nat.add_comm (b3 * 2 ^ 78) 5,
        Nat.add_assoc 5, ← Nat.add_assoc (b2 * 2 ^ 52), Nat.add_comm (b2 * 2 ^ 52) 5,
        Nat.add_assoc 5, ← Nat.add_assoc (b1 * 2 ^ 26), Nat.add_comm (b1 * 2 ^ 26) 5, Nat.add_assoc 5]
  exact Nat.lt_of_add_lt_add_right (hPlus5 ▸ hRhsLt)

private theorem base26_mod_div (a q : Nat) (ha : a < 2 ^ 26) :
    (a + q * 2 ^ 26) % 2 ^ 26 = a ∧ (a + q * 2 ^ 26) / 2 ^ 26 = q :=
  ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha],
   by rw [Nat.add_mul_div_right _ _ nat_pow26_pos, Nat.div_eq_of_lt ha, Nat.zero_add]⟩

private theorem poly1305_limbs_extract_nat {b0 b1 b2 b3 b4 : Nat}
    (hb0 : b0 < 2 ^ 26) (hb1 : b1 < 2 ^ 26) (hb2 : b2 < 2 ^ 26) (hb3 : b3 < 2 ^ 26) (hb4 : b4 < 2 ^ 26) :
    let v := b0 + b1 * 2 ^ 26 + b2 * 2 ^ 52 + b3 * 2 ^ 78 + b4 * 2 ^ 104
    v % 2 ^ 26 = b0 ∧ v / 2 ^ 26 % 2 ^ 26 = b1 ∧ v / 2 ^ 52 % 2 ^ 26 = b2 ∧
    v / 2 ^ 78 % 2 ^ 26 = b3 ∧ v / 2 ^ 104 % 2 ^ 26 = b4 := by
  dsimp only
  have hv : b0 + b1 * 2 ^ 26 + b2 * 2 ^ 52 + b3 * 2 ^ 78 + b4 * 2 ^ 104 =
      b0 + (b1 + (b2 + (b3 + b4 * 2 ^ 26) * 2 ^ 26) * 2 ^ 26) * 2 ^ 26 := by
    simp only [Nat.add_mul, Nat.mul_assoc]
    rw [show (2 ^ 26 : Nat) * 2 ^ 26 = 2 ^ 52 by decide,
        show (2 ^ 26 : Nat) * 2 ^ 52 = 2 ^ 78 by decide,
        show (2 ^ 26 : Nat) * 2 ^ 78 = 2 ^ 104 by decide]
    simp only [Nat.add_assoc]
  rw [hv]
  have h0 := base26_mod_div b0 (b1 + (b2 + (b3 + b4 * 2 ^ 26) * 2 ^ 26) * 2 ^ 26) hb0
  have h1 := base26_mod_div b1 (b2 + (b3 + b4 * 2 ^ 26) * 2 ^ 26) hb1
  have h2 := base26_mod_div b2 (b3 + b4 * 2 ^ 26) hb2
  have h3 := base26_mod_div b3 b4 hb3
  have hd52 : (b0 + (b1 + (b2 + (b3 + b4 * 2 ^ 26) * 2 ^ 26) * 2 ^ 26) * 2 ^ 26) / 2 ^ 52 =
      b2 + (b3 + b4 * 2 ^ 26) * 2 ^ 26 := by
    rw [show (2 ^ 52 : Nat) = 2 ^ 26 * 2 ^ 26 by decide, ← Nat.div_div_eq_div_mul, h0.2, h1.2]
  have hd78 : (b0 + (b1 + (b2 + (b3 + b4 * 2 ^ 26) * 2 ^ 26) * 2 ^ 26) * 2 ^ 26) / 2 ^ 78 =
      b3 + b4 * 2 ^ 26 := by
    rw [show (2 ^ 78 : Nat) = 2 ^ 52 * 2 ^ 26 by decide, ← Nat.div_div_eq_div_mul, hd52, h2.2]
  have hd104 : (b0 + (b1 + (b2 + (b3 + b4 * 2 ^ 26) * 2 ^ 26) * 2 ^ 26) * 2 ^ 26) / 2 ^ 104 = b4 := by
    rw [show (2 ^ 104 : Nat) = 2 ^ 78 * 2 ^ 26 by decide, ← Nat.div_div_eq_div_mul, hd78, h3.2]
  exact ⟨h0.1, by rw [h0.2, h1.1], by rw [hd52, h2.1], by rw [hd78, h3.1], by rw [hd104, Nat.mod_eq_of_lt hb4]⟩

private theorem pass2_b0_lt_pow26 {a0 a1 a2 a3 a4 : Nat}
    (ha0 : a0 < 2 ^ 26 + 645) (ha1 : a1 < 2 ^ 26) (ha2 : a2 < 2 ^ 26) (ha3 : a3 < 2 ^ 26) (ha4 : a4 < 2 ^ 26) :
    a0 % 2 ^ 26 + ((a4 + (a3 + (a2 + (a1 + a0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) * 5 < 2 ^ 26 := by
  have hc0Le : a0 / 2 ^ 26 ≤ 1 := nat_div_pow26_le (Nat.lt_trans ha0 (by decide))
  have hc1Le : (a1 + a0 / 2 ^ 26) / 2 ^ 26 ≤ 1 := step3_carry_le_one ha1 hc0Le
  have hc2Le : (a2 + (a1 + a0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 ≤ 1 := step3_carry_le_one ha2 hc1Le
  have hc3Le : (a3 + (a2 + (a1 + a0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 ≤ 1 := step3_carry_le_one ha3 hc2Le
  have hc4Le : (a4 + (a3 + (a2 + (a1 + a0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 ≤ 1 := step3_carry_le_one ha4 hc3Le
  rcases Nat.eq_zero_or_pos ((a4 + (a3 + (a2 + (a1 + a0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) with hc4z | hc4pos
  · rw [hc4z, Nat.zero_mul, Nat.add_zero]; exact nat_mod_pow26_lt a0
  · have hc4 : (a4 + (a3 + (a2 + (a1 + a0 / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 = 1 :=
      Nat.le_antisymm hc4Le hc4pos
    have hc3 := (step3_div_eq_one ha4 hc3Le hc4).2.1
    have hc2 := (step3_div_eq_one ha3 hc2Le hc3).2.1
    have hc1 := (step3_div_eq_one ha2 hc1Le hc2).2.1
    have hc0 := (step3_div_eq_one ha1 hc0Le hc1).2.1
    have ha0ModLt : a0 % 2 ^ 26 < 645 := by
      have hdm := Nat.mod_add_div a0 (2 ^ 26)
      rw [hc0, Nat.mul_one] at hdm
      exact Nat.lt_of_add_lt_add_right (by rw [hdm, Nat.add_comm 645]; exact ha0)
    rw [hc4, Nat.one_mul]
    exact Nat.lt_trans (Nat.add_lt_add_right ha0ModLt 5) (by decide)

/-- Pure-kernel $\mathbb{F}_{2^{130}-5}$ reduction theorem: two carry passes + superoptimized
    XOR-select conditional subtraction (`poly1305OptStep3Bv`) equals exact `poly1305ReduceSpec`
    AND agrees identically with baseline dual-mask `poly1305RefStep3Bv` for ALL `h0..h4 < 2^32`. -/
theorem poly1305_two_pass_and_step3_exact (h0 h1 h2 h3 h4 : BitVec 64)
    (hh0 : h0.toNat < 2 ^ 32) (hh1 : h1.toNat < 2 ^ 32) (hh2 : h2.toNat < 2 ^ 32)
    (hh3 : h3.toNat < 2 ^ 32) (hh4 : h4.toNat < 2 ^ 32) :
    let (a0, a1, a2, a3, a4) := poly1305PassBv h0 h1 h2 h3 h4
    let (b0, b1, b2, b3, b4) := poly1305PassBv a0 a1 a2 a3 a4
    let opt := poly1305OptStep3Bv b0 b1 b2 b3 b4
    let ref := poly1305RefStep3Bv b0 b1 b2 b3 b4
    opt = poly1305ReduceSpec h0 h1 h2 h3 h4 ∧
    ref = opt ∧
    poly1305Val opt.1 opt.2.1 opt.2.2.1 opt.2.2.2.1 opt.2.2.2.2 % POLY1305_P =
      poly1305Val h0 h1 h2 h3 h4 % POLY1305_P ∧
    poly1305Val opt.1 opt.2.1 opt.2.2.1 opt.2.2.2.1 opt.2.2.2.2 < POLY1305_P ∧
    opt.1.toNat < 2 ^ 26 ∧ opt.2.1.toNat < 2 ^ 26 ∧ opt.2.2.1.toNat < 2 ^ 26 ∧
    opt.2.2.2.1.toNat < 2 ^ 26 ∧ opt.2.2.2.2.toNat < 2 ^ 26 := by
  have h32_33 : ∀ n, n < 2 ^ 32 → n < 2 ^ 33 := fun _ hn => Nat.lt_trans hn (by decide)
  have h26_33 : ∀ n, n < 2 ^ 26 → n < 2 ^ 33 := fun _ hn => Nat.lt_trans hn (by decide)
  have h26_34 : ∀ n, n < 2 ^ 26 → n < 2 ^ 34 := fun _ hn => Nat.lt_trans hn (by decide)
  have h26_64 : ∀ n, n < 2 ^ 26 → n < 2 ^ 64 := fun _ hn => Nat.lt_trans hn (by decide)
  have hp1 := poly1305Pass_mod_and_bounds h0 h1 h2 h3 h4
    (h32_33 _ hh0) (h32_33 _ hh1) (h32_33 _ hh2) (h32_33 _ hh3) (h32_33 _ hh4)
  rcases hP1Eq : poly1305PassBv h0 h1 h2 h3 h4 with ⟨a0, a1, a2, a3, a4⟩
  rw [hP1Eq] at hp1
  rcases hp1 with ⟨hp1Mod, hp1a0, hp1a1, hp1a2, hp1a3, hp1a4⟩
  have ha0Lt : a0.toNat < 2 ^ 26 + 645 := by
    rw [hp1a0]
    have hq0 : h0.toNat / 2 ^ 26 < 128 := nat_div_pow26_lt (Nat.lt_trans hh0 (by decide))
    have hq1 : (h1.toNat + h0.toNat / 2 ^ 26) / 2 ^ 26 < 129 :=
      nat_div_pow26_lt (Nat.lt_trans (Nat.add_lt_add hh1 hq0) (by decide))
    have hq2 : (h2.toNat + (h1.toNat + h0.toNat / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 < 129 :=
      nat_div_pow26_lt (Nat.lt_trans (Nat.add_lt_add hh2 hq1) (by decide))
    have hq3 : (h3.toNat + (h2.toNat + (h1.toNat + h0.toNat / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 < 129 :=
      nat_div_pow26_lt (Nat.lt_trans (Nat.add_lt_add hh3 hq2) (by decide))
    have hq4 : (h4.toNat + (h3.toNat + (h2.toNat + (h1.toNat + h0.toNat / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 < 129 :=
      nat_div_pow26_lt (Nat.lt_trans (Nat.add_lt_add hh4 hq3) (by decide))
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.le_pred_of_lt (nat_mod_pow26_lt _)) (Nat.mul_le_mul_right 5 (Nat.le_pred_of_lt hq4)))
      (by decide)
  have hp2 := poly1305Pass_mod_and_bounds a0 a1 a2 a3 a4
    (Nat.lt_trans ha0Lt (by decide)) (h26_33 _ hp1a1) (h26_33 _ hp1a2) (h26_33 _ hp1a3) (h26_33 _ hp1a4)
  rcases hP2Eq : poly1305PassBv a0 a1 a2 a3 a4 with ⟨b0, b1, b2, b3, b4⟩
  rw [hP2Eq] at hp2
  rcases hp2 with ⟨hp2Mod, hp2b0, hp2b1, hp2b2, hp2b3, hp2b4⟩
  have hb0Lt : b0.toNat < 2 ^ 26 := by
    rw [hp2b0]; exact pass2_b0_lt_pow26 ha0Lt hp1a1 hp1a2 hp1a3 hp1a4
  have hModB : poly1305Val b0 b1 b2 b3 b4 % POLY1305_P = poly1305Val h0 h1 h2 h3 h4 % POLY1305_P :=
    hp2Mod.trans hp1Mod
  dsimp only
  rw [hP2Eq]
  dsimp only
  let g0_raw := b0 + 5#64
  let c0 := g0_raw >>> 26
  let g0 := g0_raw &&& MASK26_BV
  let g1_raw := b1 + c0
  let c1 := g1_raw >>> 26
  let g1 := g1_raw &&& MASK26_BV
  let g2_raw := b2 + c1
  let c2 := g2_raw >>> 26
  let g2 := g2_raw &&& MASK26_BV
  let g3_raw := b3 + c2
  let c3 := g3_raw >>> 26
  let g3 := g3_raw &&& MASK26_BV
  let s4 := b4 + c3
  let g4 := s4 - POW26_BV
  let mask := BitVec.sshiftRight g4 63
  let nmask := mask ^^^ BitVec.allOnes 64
  have hg0r : g0_raw.toNat = b0.toNat + 5 :=
    bv64_add_toNat_of_lt (nat_add_lt_2_64 (h26_34 _ hb0Lt) (by decide))
  have hc0 : c0.toNat = g0_raw.toNat / 2 ^ 26 := bv64_srli26_toNat g0_raw
  have hg0 : g0.toNat = g0_raw.toNat % 2 ^ 26 := bv64_and_mask26_toNat g0_raw
  have hc0Le : c0.toNat ≤ 1 := by
    rw [hc0, hg0r]; exact nat_div_pow26_le (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_pred_of_lt hb0Lt) 5) (by decide))
  have hg1r : g1_raw.toNat = b1.toNat + c0.toNat :=
    bv64_add_toNat_of_lt (nat_add_lt_2_64 (h26_34 _ hp2b1) (Nat.lt_of_le_of_lt hc0Le (by decide)))
  have hc1 : c1.toNat = g1_raw.toNat / 2 ^ 26 := bv64_srli26_toNat g1_raw
  have hg1 : g1.toNat = g1_raw.toNat % 2 ^ 26 := bv64_and_mask26_toNat g1_raw
  have hc1Le : c1.toNat ≤ 1 := by rw [hc1, hg1r]; exact step3_carry_le_one hp2b1 hc0Le
  have hg2r : g2_raw.toNat = b2.toNat + c1.toNat :=
    bv64_add_toNat_of_lt (nat_add_lt_2_64 (h26_34 _ hp2b2) (Nat.lt_of_le_of_lt hc1Le (by decide)))
  have hc2 : c2.toNat = g2_raw.toNat / 2 ^ 26 := bv64_srli26_toNat g2_raw
  have hg2 : g2.toNat = g2_raw.toNat % 2 ^ 26 := bv64_and_mask26_toNat g2_raw
  have hc2Le : c2.toNat ≤ 1 := by rw [hc2, hg2r]; exact step3_carry_le_one hp2b2 hc1Le
  have hg3r : g3_raw.toNat = b3.toNat + c2.toNat :=
    bv64_add_toNat_of_lt (nat_add_lt_2_64 (h26_34 _ hp2b3) (Nat.lt_of_le_of_lt hc2Le (by decide)))
  have hc3 : c3.toNat = g3_raw.toNat / 2 ^ 26 := bv64_srli26_toNat g3_raw
  have hg3 : g3.toNat = g3_raw.toNat % 2 ^ 26 := bv64_and_mask26_toNat g3_raw
  have hc3Le : c3.toNat ≤ 1 := by rw [hc3, hg3r]; exact step3_carry_le_one hp2b3 hc2Le
  have hs4 : s4.toNat = b4.toNat + c3.toNat :=
    bv64_add_toNat_of_lt (nat_add_lt_2_64 (h26_34 _ hp2b4) (Nat.lt_of_le_of_lt hc3Le (by decide)))
  have hs4Le : s4.toNat ≤ 2 ^ 26 := by
    rw [hs4]; exact Nat.le_trans (Nat.add_le_add (Nat.le_pred_of_lt hp2b4) hc3Le) (by decide)
  have hMask := bv64_sshiftRight63_sub_pow26 s4 hs4Le
  change mask = if s4.toNat = 2 ^ 26 then 0#64 else BitVec.allOnes 64 at hMask
  have hg0e : g0.toNat = (b0.toNat + 5) % 2 ^ 26 := by rw [hg0, hg0r]
  have hg1e : g1.toNat = (b1.toNat + (b0.toNat + 5) / 2 ^ 26) % 2 ^ 26 := by rw [hg1, hg1r, hc0, hg0r]
  have hg2e : g2.toNat = (b2.toNat + (b1.toNat + (b0.toNat + 5) / 2 ^ 26) / 2 ^ 26) % 2 ^ 26 := by
    rw [hg2, hg2r, hc1, hg1r, hc0, hg0r]
  have hg3e : g3.toNat = (b3.toNat + (b2.toNat + (b1.toNat + (b0.toNat + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) % 2 ^ 26 := by
    rw [hg3, hg3r, hc2, hg2r, hc1, hg1r, hc0, hg0r]
  have hs4e : s4.toNat = b4.toNat + (b3.toNat + (b2.toNat + (b1.toNat + (b0.toNat + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 := by
    rw [hs4, hc3, hg3r, hc2, hg2r, hc1, hg1r, hc0, hg0r]
  by_cases hWrap : s4.toNat = 2 ^ 26
  · simp only [hWrap, ↓reduceIte] at hMask
    have hNmask : nmask = BitVec.allOnes 64 := by
      show mask ^^^ BitVec.allOnes 64 = _; rw [hMask, BitVec.zero_xor]
    have ⟨hg0lt5, hg1n0, hg2n0, hg3n0, hSubNat⟩ :=
      poly1305_step3_wrap_nat hb0Lt hp2b1 hp2b2 hp2b3 hp2b4 hg0e hg1e hg2e hg3e hs4e hWrap
    have hg0LtP : g0.toNat < POLY1305_P := Nat.lt_trans hg0lt5 (by decide)
    have hg0Lt26 : g0.toNat < 2 ^ 26 := Nat.lt_trans hg0lt5 (by decide)
    have hg1z : g1 = 0#64 := BitVec.eq_of_toNat_eq hg1n0
    have hg2z : g2 = 0#64 := BitVec.eq_of_toNat_eq hg2n0
    have hg3z : g3 = 0#64 := BitVec.eq_of_toNat_eq hg3n0
    have hg4z : g4 = 0#64 := BitVec.eq_of_toNat_eq (by
      show (s4 - POW26_BV).toNat = 0
      rw [BitVec.toNat_sub, show POW26_BV.toNat = 2 ^ 26 by decide, hWrap])
    have hRedEq : poly1305Val b0 b1 b2 b3 b4 % POLY1305_P = g0.toNat := by
      have hSub : poly1305Val b0 b1 b2 b3 b4 = g0.toNat + POLY1305_P := hSubNat
      rw [hSub, Nat.add_mod_right, Nat.mod_eq_of_lt hg0LtP]
    have hModH : poly1305Val h0 h1 h2 h3 h4 % POLY1305_P = g0.toNat := hModB.symm.trans hRedEq
    have hOptEq : poly1305OptStep3Bv b0 b1 b2 b3 b4 = (g0, 0#64, 0#64, 0#64, 0#64) := by
      dsimp only [poly1305OptStep3Bv]
      change (g0 ^^^ ((b0 ^^^ g0) &&& mask), b1 &&& mask, b2 &&& mask, b3 &&& mask, b4 &&& mask) = _
      rw [hMask]
      simp only [BitVec.and_zero, BitVec.xor_zero]
    have hRefEq : poly1305RefStep3Bv b0 b1 b2 b3 b4 = (g0, 0#64, 0#64, 0#64, 0#64) := by
      dsimp only [poly1305RefStep3Bv]
      change ((b0 &&& mask) ||| (g0 &&& nmask),
              (b1 &&& mask) ||| (g1 &&& nmask),
              (b2 &&& mask) ||| (g2 &&& nmask),
              (b3 &&& mask) ||| (g3 &&& nmask),
              (b4 &&& mask) ||| (g4 &&& nmask)) = _
      rw [hMask, hNmask, hg1z, hg2z, hg3z, hg4z]
      simp only [BitVec.and_zero, BitVec.and_allOnes, BitVec.zero_or]
    have hSpecEq : poly1305ReduceSpec h0 h1 h2 h3 h4 = (g0, 0#64, 0#64, 0#64, 0#64) := by
      dsimp only [poly1305ReduceSpec]
      rw [hModH]
      have hd1 : g0.toNat / 2 ^ 26 = 0 := Nat.div_eq_of_lt hg0Lt26
      have hd2 : g0.toNat / 2 ^ 52 = 0 := Nat.div_eq_of_lt (Nat.lt_trans hg0lt5 (by decide))
      have hd3 : g0.toNat / 2 ^ 78 = 0 := Nat.div_eq_of_lt (Nat.lt_trans hg0lt5 (by decide))
      have hd4 : g0.toNat / 2 ^ 104 = 0 := Nat.div_eq_of_lt (Nat.lt_trans hg0lt5 (by decide))
      have hm0 : BitVec.ofNat 64 (g0.toNat % 2 ^ 26) = g0 :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg0Lt26, Nat.mod_eq_of_lt (h26_64 _ hg0Lt26)])
      simp only [hd1, hd2, hd3, hd4, hm0]
    have hValG0 : poly1305Val g0 0#64 0#64 0#64 0#64 = g0.toNat := by
      unfold poly1305Val; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero]
    rw [hOptEq, hRefEq, hSpecEq]
    dsimp only
    refine ⟨rfl, rfl, ?_, ?_, hg0Lt26, by decide, by decide, by decide, by decide⟩
    · rw [hModH, hValG0, Nat.mod_eq_of_lt hg0LtP]
    · rw [hValG0]; exact hg0LtP
  · simp only [hWrap, ↓reduceIte] at hMask
    have hNmask : nmask = 0#64 := by
      show mask ^^^ BitVec.allOnes 64 = _; rw [hMask, BitVec.xor_self]
    have hValLtP : poly1305Val b0 b1 b2 b3 b4 < POLY1305_P :=
      poly1305_step3_nowrap_nat hs4e (Nat.lt_of_le_of_ne hs4Le hWrap)
    have hModH : poly1305Val h0 h1 h2 h3 h4 % POLY1305_P = poly1305Val b0 b1 b2 b3 b4 := by
      rw [← hModB, Nat.mod_eq_of_lt hValLtP]
    have hXorSel : g0 ^^^ ((b0 ^^^ g0) &&& mask) = b0 := by
      rw [hMask, BitVec.and_allOnes, BitVec.xor_comm b0 g0, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have hOptEq : poly1305OptStep3Bv b0 b1 b2 b3 b4 = (b0, b1, b2, b3, b4) := by
      dsimp only [poly1305OptStep3Bv]
      change (g0 ^^^ ((b0 ^^^ g0) &&& mask), b1 &&& mask, b2 &&& mask, b3 &&& mask, b4 &&& mask) = _
      rw [hXorSel, hMask]
      simp only [BitVec.and_allOnes]
    have hRefEq : poly1305RefStep3Bv b0 b1 b2 b3 b4 = (b0, b1, b2, b3, b4) := by
      dsimp only [poly1305RefStep3Bv]
      change ((b0 &&& mask) ||| (g0 &&& nmask),
              (b1 &&& mask) ||| (g1 &&& nmask),
              (b2 &&& mask) ||| (g2 &&& nmask),
              (b3 &&& mask) ||| (g3 &&& nmask),
              (b4 &&& mask) ||| (g4 &&& nmask)) = _
      rw [hMask, hNmask]
      simp only [BitVec.and_zero, BitVec.and_allOnes, BitVec.or_zero]
    have hSpecEq : poly1305ReduceSpec h0 h1 h2 h3 h4 = (b0, b1, b2, b3, b4) := by
      dsimp only [poly1305ReduceSpec]
      rw [hModH]
      have ⟨hm0, hm1, hm2, hm3, hm4⟩ := poly1305_limbs_extract_nat hb0Lt hp2b1 hp2b2 hp2b3 hp2b4
      have mkEq : ∀ {n : Nat} {b : BitVec 64}, n = b.toNat → b.toNat < 2 ^ 26 → BitVec.ofNat 64 n = b :=
        fun heq hlt => BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, heq, Nat.mod_eq_of_lt (h26_64 _ hlt)])
      unfold poly1305Val
      rw [mkEq hm0 hb0Lt, mkEq hm1 hp2b1, mkEq hm2 hp2b2, mkEq hm3 hp2b3, mkEq hm4 hp2b4]
    rw [hOptEq, hRefEq, hSpecEq]
    exact ⟨rfl, rfl, hModB, hValLtP, hb0Lt, hp2b1, hp2b2, hp2b3, hp2b4⟩

private theorem simBlock_poly1305_setup (r0 : CallerRegs) :
    SimBlock poly1305_setup_inss r0 { r0 with t0 := MASK26_BV, t1 := POW26_BV, t2 := 5#64 } :=
  sim_lui (by rw [pow26_const_eq]; exact sw_t1 POW26_BV) ;;
  sim_addi g_t1 (by rw [mask26_const_eq]; exact sw_t0 MASK26_BV) ;;
  sim_addi g_z (by rw [five_const_eq]; exact sw_t2 5#64) ;;
  simBlock_nil

private theorem simBlock_poly1305_pass (r : CallerRegs)
    (ht0 : r.t0 = MASK26_BV) (ht2 : r.t2 = 5#64) :
    ∃ r', SimBlock poly1305_pass_inss r r' ∧
      r'.t0 = MASK26_BV ∧ r'.t1 = r.t1 ∧ r'.t2 = 5#64 ∧
      (r'.a0, r'.a1, r'.a2, r'.a3, r'.a4) = poly1305PassBv r.a0 r.a1 r.a2 r.a3 r.a4 := by
  have gt0 : ∀ {s : CallerRegs}, s.t0 = MASK26_BV → ∀ regs, CallerAgrees s regs → regGetCP regs 5#5 = MASK26_BV :=
    fun hs regs h => (g_t0 regs h).trans hs
  have gt2 : ∀ {s : CallerRegs}, s.t2 = 5#64 → ∀ regs, CallerAgrees s regs → regGetCP regs 7#5 = 5#64 :=
    fun hs regs h => (g_t2 regs h).trans hs
  refine ⟨_,
    sim_srli g_a0 (sw_a5 _) ;;
    sim_and g_a0 (gt0 ht0) (sw_a0 _) ;;
    sim_add g_a1 g_a5 (sw_a1 _) ;;
    sim_srli g_a1 (sw_a5 _) ;;
    sim_and g_a1 (gt0 ht0) (sw_a1 _) ;;
    sim_add g_a2 g_a5 (sw_a2 _) ;;
    sim_srli g_a2 (sw_a5 _) ;;
    sim_and g_a2 (gt0 ht0) (sw_a2 _) ;;
    sim_add g_a3 g_a5 (sw_a3 _) ;;
    sim_srli g_a3 (sw_a5 _) ;;
    sim_and g_a3 (gt0 ht0) (sw_a3 _) ;;
    sim_add g_a4 g_a5 (sw_a4 _) ;;
    sim_srli g_a4 (sw_a5 _) ;;
    sim_and g_a4 (gt0 ht0) (sw_a4 _) ;;
    sim_mul g_a5 (gt2 ht2) (sw_a5 _) ;;
    sim_add g_a0 g_a5 (sw_a0 _) ;;
    simBlock_nil,
    ht0, rfl, ht2, rfl⟩

private theorem simBlock_poly1305_opt_step3_imm (r : CallerRegs) (imm : BitVec 12)
    (ht0 : r.t0 = MASK26_BV) (ht1 : r.t1 = POW26_BV) :
    let g0_raw := r.a0 + imm.signExtend 64
    let c0 := g0_raw >>> 26
    let g0 := g0_raw &&& MASK26_BV
    let c1 := (r.a1 + c0) >>> 26
    let c2 := (r.a2 + c1) >>> 26
    let c3 := (r.a3 + c2) >>> 26
    let g4 := (r.a4 + c3) - POW26_BV
    let mask := BitVec.sshiftRight g4 63
    ∃ r', SimBlock (.base (.addi 16#5 10#5 imm) :: opt_poly1305_step3_inss.drop 1) r r' ∧
      (r'.a0, r'.a1, r'.a2, r'.a3, r'.a4) =
        (g0 ^^^ ((r.a0 ^^^ g0) &&& mask), r.a1 &&& mask, r.a2 &&& mask, r.a3 &&& mask, r.a4 &&& mask) := by
  have gt0 : ∀ {s : CallerRegs}, s.t0 = MASK26_BV → ∀ regs, CallerAgrees s regs → regGetCP regs 5#5 = MASK26_BV :=
    fun hs regs h => (g_t0 regs h).trans hs
  have gt1 : ∀ {s : CallerRegs}, s.t1 = POW26_BV → ∀ regs, CallerAgrees s regs → regGetCP regs 6#5 = POW26_BV :=
    fun hs regs h => (g_t1 regs h).trans hs
  exact ⟨_,
    sim_addi g_a0 (sw_a6 _) ;;
    sim_srli g_a6 (sw_a5 _) ;;
    sim_and g_a6 (gt0 ht0) (sw_a6 _) ;;
    sim_add g_a1 g_a5 (sw_a5 _) ;;
    sim_srli g_a5 (sw_a5 _) ;;
    sim_add g_a2 g_a5 (sw_a5 _) ;;
    sim_srli g_a5 (sw_a5 _) ;;
    sim_add g_a3 g_a5 (sw_a5 _) ;;
    sim_srli g_a5 (sw_a5 _) ;;
    sim_add g_a4 g_a5 (sw_a5 _) ;;
    sim_sub g_a5 (gt1 ht1) (sw_a5 _) ;;
    sim_srai g_a5 (sw_a7 _) ;;
    sim_xor g_a0 g_a6 (sw_a5 _) ;;
    sim_and g_a5 g_a7 (sw_a5 _) ;;
    sim_xor g_a6 g_a5 (sw_a0 _) ;;
    sim_and g_a1 g_a7 (sw_a1 _) ;;
    sim_and g_a2 g_a7 (sw_a2 _) ;;
    sim_and g_a3 g_a7 (sw_a3 _) ;;
    sim_and g_a4 g_a7 (sw_a4 _) ;;
    simBlock_nil,
    rfl⟩

private theorem simBlock_poly1305_opt_step3 (r : CallerRegs)
    (ht0 : r.t0 = MASK26_BV) (ht1 : r.t1 = POW26_BV) :
    ∃ r', SimBlock opt_poly1305_step3_inss r r' ∧
      (r'.a0, r'.a1, r'.a2, r'.a3, r'.a4) = poly1305OptStep3Bv r.a0 r.a1 r.a2 r.a3 r.a4 := by
  rcases simBlock_poly1305_opt_step3_imm r 5#12 ht0 ht1 with ⟨r', hSim, hOut⟩
  exact ⟨r', hSim, by rw [hOut]; dsimp only [poly1305OptStep3Bv]; rw [five_imm_eq]⟩

private theorem simBlock_poly1305_ref_step3 (r : CallerRegs)
    (ht0 : r.t0 = MASK26_BV) (ht1 : r.t1 = POW26_BV) :
    ∃ r', SimBlock ref_poly1305_step3_inss r r' ∧
      (r'.a0, r'.a1, r'.a2, r'.a3, r'.a4) = poly1305RefStep3Bv r.a0 r.a1 r.a2 r.a3 r.a4 := by
  have gt0 : ∀ {s : CallerRegs}, s.t0 = MASK26_BV → ∀ regs, CallerAgrees s regs → regGetCP regs 5#5 = MASK26_BV :=
    fun hs regs h => (g_t0 regs h).trans hs
  have gt1 : ∀ {s : CallerRegs}, s.t1 = POW26_BV → ∀ regs, CallerAgrees s regs → regGetCP regs 6#5 = POW26_BV :=
    fun hs regs h => (g_t1 regs h).trans hs
  refine ⟨_,
    sim_addi g_a0 (sw_a6 _) ;;
    sim_srli g_a6 (sw_a5 _) ;;
    sim_and g_a6 (gt0 ht0) (sw_a6 _) ;;
    sim_add g_a1 g_a5 (sw_t3 _) ;;
    sim_srli g_t3 (sw_a5 _) ;;
    sim_and g_t3 (gt0 ht0) (sw_t3 _) ;;
    sim_add g_a2 g_a5 (sw_t4 _) ;;
    sim_srli g_t4 (sw_a5 _) ;;
    sim_and g_t4 (gt0 ht0) (sw_t4 _) ;;
    sim_add g_a3 g_a5 (sw_t5 _) ;;
    sim_srli g_t5 (sw_a5 _) ;;
    sim_and g_t5 (gt0 ht0) (sw_t5 _) ;;
    sim_add g_a4 g_a5 (sw_t6 _) ;;
    sim_sub g_t6 (gt1 ht1) (sw_t6 _) ;;
    sim_srai g_t6 (sw_a7 _) ;;
    sim_xori g_a7 (sw_t0 _) ;;
    sim_and g_a0 g_a7 (sw_a0 _) ;;
    sim_and g_a6 g_t0 (sw_t1 _) ;;
    sim_or g_a0 g_t1 (sw_a0 _) ;;
    sim_and g_a1 g_a7 (sw_a1 _) ;;
    sim_and g_t3 g_t0 (sw_t1 _) ;;
    sim_or g_a1 g_t1 (sw_a1 _) ;;
    sim_and g_a2 g_a7 (sw_a2 _) ;;
    sim_and g_t4 g_t0 (sw_t1 _) ;;
    sim_or g_a2 g_t1 (sw_a2 _) ;;
    sim_and g_a3 g_a7 (sw_a3 _) ;;
    sim_and g_t5 g_t0 (sw_t1 _) ;;
    sim_or g_a3 g_t1 (sw_a3 _) ;;
    sim_and g_a4 g_a7 (sw_a4 _) ;;
    sim_and g_t6 g_t0 (sw_t1 _) ;;
    sim_or g_a4 g_t1 (sw_a4 _) ;;
    simBlock_nil,
    ?_⟩
  dsimp only [poly1305RefStep3Bv]; rw [five_imm_eq, allOnes_imm_eq]; rfl

/-- **Universal Functional & Modular Congruence Certificate (`opt_poly1305_reduce_valid_frame`):**
    For ALL caller register banks satisfying `Poly1305Pre` (arbitrary bounded 5×32-bit limbs),
    `opt_poly1305_reduce_words` (55 insns) returns cleanly to `RET_ADDR` with 5 output limbs
    `a0..a4` satisfying exact modular congruence `mod (2^130 - 5)`, canonical range `< 2^130 - 5`,
    per-limb 26-bit bounds `< 2^26`, and exact equality to `poly1305ReduceSpec`, while preserving
    data memory, all 16 LP64 callee-saved registers, `uartTx`, and privileged CSRs. -/
theorem opt_poly1305_reduce_valid_frame (regs : BitVec 5 → BitVec 64)
    (hPre : Poly1305Pre regs) :
    let init := mkRv64CallState opt_poly1305_reduce_words regs
    let st' := execRv64Func 56 init
    let o0 := readReg3 st' 10#5
    let o1 := readReg3 st' 11#5
    let o2 := readReg3 st' 12#5
    let o3 := readReg3 st' 13#5
    let o4 := readReg3 st' 14#5
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    (o0, o1, o2, o3, o4) =
      poly1305ReduceSpec (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) ∧
    poly1305Val o0 o1 o2 o3 o4 % POLY1305_P =
      poly1305Val (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) % POLY1305_P ∧
    poly1305Val o0 o1 o2 o3 o4 < POLY1305_P ∧
    o0.toNat < 2 ^ 26 ∧ o1.toNat < 2 ^ 26 ∧ o2.toNat < 2 ^ 26 ∧
    o3.toNat < 2 ^ 26 ∧ o4.toNat < 2 ^ 26 ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
    SysFramePreserved init st' := by
  rcases hPre with ⟨hRa, hh0, hh1, hh2, hh3, hh4⟩
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5,
     regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5,
     regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  have hS := simBlock_poly1305_setup r0
  rcases simBlock_poly1305_pass { r0 with t0 := MASK26_BV, t1 := POW26_BV, t2 := 5#64 } rfl rfl with
    ⟨r2, hP1, ht0_2, ht1_2, ht2_2, hTup1⟩
  rcases simBlock_poly1305_pass r2 ht0_2 ht2_2 with ⟨r3, hP2, ht0_3, ht1_3, _, hTup2⟩
  rcases simBlock_poly1305_opt_step3 r3 ht0_3 (ht1_3.trans ht1_2) with ⟨r4, hP3, hTup3⟩
  have hSim : SimBlock opt_poly1305_inss r0 r4 :=
    simBlock_append (simBlock_append (simBlock_append hS hP1) hP2) hP3
  have hEx := execRv64Func_simBlock_ret opt_poly1305_reduce_body opt_poly1305_inss 1 r0 r4 regs
    (by decide) opt_poly1305_map_decode (callerRegs_agrees_init regs) hSim hRa
  have hFuel : opt_poly1305_reduce_body.length + 1 + 1 = 56 := rfl
  rw [hFuel] at hEx
  have hMath := poly1305_two_pass_and_step3_exact (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5)
    hh0 hh1 hh2 hh3 hh4
  rcases hP1Eq : poly1305PassBv (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) with ⟨a0, a1, a2, a3, a4⟩
  rcases hP2Eq : poly1305PassBv a0 a1 a2 a3 a4 with ⟨b0, b1, b2, b3, b4⟩
  rcases hOptEq : poly1305OptStep3Bv b0 b1 b2 b3 b4 with ⟨u0, u1, u2, u3, u4⟩
  dsimp only at hEx hMath ⊢
  rw [hP1Eq] at hMath hTup1
  dsimp only at hMath
  rw [hP2Eq] at hMath
  dsimp only at hMath
  rw [hOptEq] at hMath
  dsimp only at hMath
  have ⟨e20, e21, e22, e23, e24⟩ : r2.a0 = a0 ∧ r2.a1 = a1 ∧ r2.a2 = a2 ∧ r2.a3 = a3 ∧ r2.a4 = a4 := by
    simpa only [Prod.mk.injEq] using hTup1
  rw [e20, e21, e22, e23, e24, hP2Eq] at hTup2
  have ⟨e30, e31, e32, e33, e34⟩ : r3.a0 = b0 ∧ r3.a1 = b1 ∧ r3.a2 = b2 ∧ r3.a3 = b3 ∧ r3.a4 = b4 := by
    simpa only [Prod.mk.injEq] using hTup2
  rw [e30, e31, e32, e33, e34, hOptEq] at hTup3
  have ⟨e40, e41, e42, e43, e44⟩ : r4.a0 = u0 ∧ r4.a1 = u1 ∧ r4.a2 = u2 ∧ r4.a3 = u3 ∧ r4.a4 = u4 := by
    simpa only [Prod.mk.injEq] using hTup3
  rw [opt_poly1305_reduce_words_eq]
  have hAg' := hEx.2.2.2.1
  have hO0 : readReg3 (execRv64Func 56 (mkRv64CallState (opt_poly1305_reduce_body ++ [0x00008067#32]) regs)) 10#5 = u0 :=
    (g_a0 _ hAg').trans e40
  have hO1 : readReg3 (execRv64Func 56 (mkRv64CallState (opt_poly1305_reduce_body ++ [0x00008067#32]) regs)) 11#5 = u1 :=
    (g_a1 _ hAg').trans e41
  have hO2 : readReg3 (execRv64Func 56 (mkRv64CallState (opt_poly1305_reduce_body ++ [0x00008067#32]) regs)) 12#5 = u2 :=
    (g_a2 _ hAg').trans e42
  have hO3 : readReg3 (execRv64Func 56 (mkRv64CallState (opt_poly1305_reduce_body ++ [0x00008067#32]) regs)) 13#5 = u3 :=
    (g_a3 _ hAg').trans e43
  have hO4 : readReg3 (execRv64Func 56 (mkRv64CallState (opt_poly1305_reduce_body ++ [0x00008067#32]) regs)) 14#5 = u4 :=
    (g_a4 _ hAg').trans e44
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩
  · rw [hO0, hO1, hO2, hO3, hO4]; exact hMath.1
  · rw [hO0, hO1, hO2, hO3, hO4]; exact hMath.2.2.1
  · rw [hO0, hO1, hO2, hO3, hO4]; exact hMath.2.2.2.1
  · rw [hO0]; exact hMath.2.2.2.2.1
  · rw [hO1]; exact hMath.2.2.2.2.2.1
  · rw [hO2]; exact hMath.2.2.2.2.2.2.1
  · rw [hO3]; exact hMath.2.2.2.2.2.2.2.1
  · rw [hO4]; exact hMath.2.2.2.2.2.2.2.2

/-- Companion universal functional & frame certificate for baseline 67-insn `ref_poly1305_reduce_words`. -/
theorem ref_poly1305_reduce_valid_frame (regs : BitVec 5 → BitVec 64)
    (hPre : Poly1305Pre regs) :
    let init := mkRv64CallState ref_poly1305_reduce_words regs
    let st' := execRv64Func 68 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    (readReg3 st' 10#5, readReg3 st' 11#5, readReg3 st' 12#5, readReg3 st' 13#5, readReg3 st' 14#5) =
      poly1305ReduceSpec (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
    SysFramePreserved init st' := by
  rcases hPre with ⟨hRa, hh0, hh1, hh2, hh3, hh4⟩
  let r0 : CallerRegs :=
    ⟨regs 5#5, regs 6#5, regs 7#5,
     regs 10#5, regs 11#5, regs 12#5, regs 13#5,
     regs 14#5, regs 15#5, regs 16#5, regs 17#5,
     regs 28#5, regs 29#5, regs 30#5, regs 31#5⟩
  have hS := simBlock_poly1305_setup r0
  rcases simBlock_poly1305_pass { r0 with t0 := MASK26_BV, t1 := POW26_BV, t2 := 5#64 } rfl rfl with
    ⟨r2, hP1, ht0_2, ht1_2, ht2_2, hTup1⟩
  rcases simBlock_poly1305_pass r2 ht0_2 ht2_2 with ⟨r3, hP2, ht0_3, ht1_3, _, hTup2⟩
  rcases simBlock_poly1305_ref_step3 r3 ht0_3 (ht1_3.trans ht1_2) with ⟨r4, hP3, hTup3⟩
  have hSim : SimBlock ref_poly1305_inss r0 r4 :=
    simBlock_append (simBlock_append (simBlock_append hS hP1) hP2) hP3
  have hEx := execRv64Func_simBlock_ret ref_poly1305_reduce_body ref_poly1305_inss 1 r0 r4 regs
    (by decide) ref_poly1305_map_decode (callerRegs_agrees_init regs) hSim hRa
  have hFuel : ref_poly1305_reduce_body.length + 1 + 1 = 68 := rfl
  rw [hFuel] at hEx
  have hMath := poly1305_two_pass_and_step3_exact (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5)
    hh0 hh1 hh2 hh3 hh4
  rcases hP1Eq : poly1305PassBv (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) with ⟨a0, a1, a2, a3, a4⟩
  rcases hP2Eq : poly1305PassBv a0 a1 a2 a3 a4 with ⟨b0, b1, b2, b3, b4⟩
  dsimp only at hEx hMath ⊢
  rw [hP1Eq] at hMath hTup1
  dsimp only at hMath
  rw [hP2Eq] at hMath
  dsimp only at hMath
  have ⟨e20, e21, e22, e23, e24⟩ : r2.a0 = a0 ∧ r2.a1 = a1 ∧ r2.a2 = a2 ∧ r2.a3 = a3 ∧ r2.a4 = a4 := by
    simpa only [Prod.mk.injEq] using hTup1
  rw [e20, e21, e22, e23, e24, hP2Eq] at hTup2
  have ⟨e30, e31, e32, e33, e34⟩ : r3.a0 = b0 ∧ r3.a1 = b1 ∧ r3.a2 = b2 ∧ r3.a3 = b3 ∧ r3.a4 = b4 := by
    simpa only [Prod.mk.injEq] using hTup2
  rw [e30, e31, e32, e33, e34] at hTup3
  rw [ref_poly1305_reduce_words_eq]
  have hAg' := hEx.2.2.2.1
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, ?_, hEx.2.2.2.2.1, hEx.2.2.2.2.2.1, hEx.2.2.2.2.2.2⟩
  change (regGetCP _ 10#5, regGetCP _ 11#5, regGetCP _ 12#5, regGetCP _ 13#5, regGetCP _ 14#5) = _
  rw [g_a0 _ hAg', g_a1 _ hAg', g_a2 _ hAg', g_a3 _ hAg', g_a4 _ hAg', hTup3]
  exact hMath.2.1.trans hMath.1

private theorem poly1305ReduceSpec_at_P :
    poly1305ReduceSpec 0x03FFFFFB#64 MASK26_BV MASK26_BV MASK26_BV MASK26_BV =
      (0#64, 0#64, 0#64, 0#64, 0#64) := by
  have hVal : poly1305Val 0x03FFFFFB#64 MASK26_BV MASK26_BV MASK26_BV MASK26_BV = POLY1305_P := by decide
  unfold poly1305ReduceSpec
  rw [hVal, Nat.mod_self]

/-- Exact Poly1305 modulus boundary witness: `c = 2^130 - 5` reduces canonically to `(0, 0, 0, 0, 0)`. -/
theorem opt_poly1305_reduce_boundary_zero (regs : BitVec 5 → BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR)
    (h0 : regs 10#5 = 0x03FFFFFB#64) (h1 : regs 11#5 = MASK26_BV) (h2 : regs 12#5 = MASK26_BV)
    (h3 : regs 13#5 = MASK26_BV) (h4 : regs 14#5 = MASK26_BV) :
    let st' := execRv64Func 56 (mkRv64CallState opt_poly1305_reduce_words regs)
    (readReg3 st' 10#5, readReg3 st' 11#5, readReg3 st' 12#5, readReg3 st' 13#5, readReg3 st' 14#5) =
      (0#64, 0#64, 0#64, 0#64, 0#64) := by
  have hPre : Poly1305Pre regs :=
    ⟨hRa, by rw [h0]; decide, by rw [h1]; decide, by rw [h2]; decide, by rw [h3]; decide, by rw [h4]; decide⟩
  have hV := (opt_poly1305_reduce_valid_frame regs hPre).2.2.2.1
  dsimp only at hV ⊢
  rw [hV, h0, h1, h2, h3, h4]
  exact poly1305ReduceSpec_at_P

private theorem opt_poly1305_reduce_body_alu :
    opt_poly1305_reduce_body.all isStraightLineCtAlu = true := by
  rw [all_straightLineCtAlu_eq_dec, opt_poly1305_map_decode]; decide

private theorem opt_poly1305_reduce_ct_some :
    checkBlockCt (opt_poly1305_reduce_body ++ [0x00008067#32]) POLY1305_SECRET_MASK =
      some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) := by
  rw [checkBlockCt_eq_dec, List.map_append, opt_poly1305_map_decode]
  simp only [List.map_cons, List.map_nil, dec_retCP]
  rw [checkBlockCtDec_append_singleton]
  have hP : checkBlockCtPrefix opt_poly1305_inss POLY1305_SECRET_MASK =
      some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) := by
    unfold opt_poly1305_inss
    rw [checkBlockCtPrefix_append, checkBlockCtPrefix_append, checkBlockCtPrefix_append]
    have hS : checkBlockCtPrefix poly1305_setup_inss POLY1305_SECRET_MASK =
        some POLY1305_SECRET_MASK := by decide
    have hPass : ∀ m, m = POLY1305_SECRET_MASK ∨ m = taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5] →
        checkBlockCtPrefix poly1305_pass_inss m =
          some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) := by
      intro m hm
      have hSp : poly1305_pass_inss = poly1305_pass_inss.take 8 ++ poly1305_pass_inss.drop 8 := rfl
      rw [hSp, checkBlockCtPrefix_append]
      rcases hm with rfl | rfl
      · have h1 : checkBlockCtPrefix (poly1305_pass_inss.take 8) POLY1305_SECRET_MASK =
            some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) := by decide
        rw [h1]; decide
      · have h1 : checkBlockCtPrefix (poly1305_pass_inss.take 8)
            (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) =
            some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) := by decide
        rw [h1]; decide
    have hSt3 : checkBlockCtPrefix opt_poly1305_step3_inss
        (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) =
        some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) := by
      have hSp : opt_poly1305_step3_inss =
          opt_poly1305_step3_inss.take 10 ++ opt_poly1305_step3_inss.drop 10 := rfl
      rw [hSp, checkBlockCtPrefix_append]
      have h1 : checkBlockCtPrefix (opt_poly1305_step3_inss.take 10)
          (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) =
          some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5]) := by decide
      rw [h1]; decide
    rw [hS]; dsimp only
    rw [hPass _ (Or.inl rfl)]; dsimp only
    rw [hPass _ (Or.inr rfl)]; dsimp only
    rw [hSt3]
  rw [hP]; decide

theorem opt_poly1305_reduce_ct_ok :
    checkBlockCtOk opt_poly1305_reduce_words POLY1305_SECRET_MASK = true := by
  rw [opt_poly1305_reduce_words_eq]
  unfold checkBlockCtOk; rw [opt_poly1305_reduce_ct_some]; rfl

theorem opt_poly1305_reduce_ct_trace_pmp :
    ∀ st1 st2 : Stage3State,
      RegLowEquiv POLY1305_SECRET_MASK st1 st2 →
      st1.privMode = PRIV_M → st1.halted = false → st1.trapped = false →
      0x80000000 ≤ st1.pc.toNat → st1.pc.toNat + 4 * opt_poly1305_reduce_words.length ≤ 0x80001000 →
      CtMModePmpReady st1 → CtMModePmpReady st2 →
      ctCodeAt st1.mem st1.pc opt_poly1305_reduce_words → ctCodeAt st2.mem st2.pc opt_poly1305_reduce_words →
      collectCtTrace opt_poly1305_reduce_words.length st1 = collectCtTrace opt_poly1305_reduce_words.length st2 := by
  intro st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
  rw [opt_poly1305_reduce_words_eq] at hHi hC1 hC2 ⊢
  exact (checkLeafCt_trace_sound_pmp opt_poly1305_reduce_body 0x00008067#32 0#5 1#5 0#12
    POLY1305_SECRET_MASK (taintMaskOf [10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5])
    st1 st2 hLow hPriv hH hT hLo hHi hP1 hP2 hC1 hC2
    opt_poly1305_reduce_body_alu dec_retCP opt_poly1305_reduce_ct_some).1

/-- Full locked-PMP `LeafFuncSysCtEquiv` for `opt_poly1305_reduce_words` across all 5 reduced limbs
    (`a0..a4`) + code-size reduction (`55 < 67`). -/
theorem opt_poly1305_reduce_sys_ct_equiv :
    LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 10#5
      POLY1305_SECRET_MASK Poly1305Pre ∧
    LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 11#5
      POLY1305_SECRET_MASK Poly1305Pre ∧
    LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 12#5
      POLY1305_SECRET_MASK Poly1305Pre ∧
    LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 13#5
      POLY1305_SECRET_MASK Poly1305Pre ∧
    LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 14#5
      POLY1305_SECRET_MASK Poly1305Pre ∧
    opt_poly1305_reduce_words.length = 55 ∧
    ref_poly1305_reduce_words.length = 67 ∧
    opt_poly1305_reduce_words.length < ref_poly1305_reduce_words.length := by
  have mkEquiv : ∀ (outReg : BitVec 5),
      (∀ regs, Poly1305Pre regs →
        readReg3 (execRv64Func 68 (mkRv64CallState ref_poly1305_reduce_words regs)) outReg =
        readReg3 (execRv64Func 56 (mkRv64CallState opt_poly1305_reduce_words regs)) outReg) →
      LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 outReg
        POLY1305_SECRET_MASK Poly1305Pre := by
    intro outReg hAgree
    refine ⟨⟨?_, ?_⟩, opt_poly1305_reduce_ct_ok, opt_poly1305_reduce_ct_trace_pmp⟩
    · intro regs hPre
      have hA := ref_poly1305_reduce_valid_frame regs hPre
      have hB := opt_poly1305_reduce_valid_frame regs hPre
      dsimp only at hA hB ⊢
      exact ⟨hA.1, hB.1, hA.2.1, hB.2.1, hA.2.2.1, hB.2.2.1,
             hAgree regs hPre,
             fun r hr => ⟨hA.2.2.2.2.2.1 r hr, hB.2.2.2.2.2.2.2.2.2.2.2.2.1 r hr⟩,
             fun a _ => congrFun hA.2.2.2.2.1 a,
             fun a _ => congrFun hB.2.2.2.2.2.2.2.2.2.2.2.1 a⟩
    · intro regs hPre
      exact ⟨(ref_poly1305_reduce_valid_frame regs hPre).2.2.2.2.2.2,
             (opt_poly1305_reduce_valid_frame regs hPre).2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hPair : ∀ regs, Poly1305Pre regs →
      (readReg3 (execRv64Func 68 (mkRv64CallState ref_poly1305_reduce_words regs)) 10#5,
       readReg3 (execRv64Func 68 (mkRv64CallState ref_poly1305_reduce_words regs)) 11#5,
       readReg3 (execRv64Func 68 (mkRv64CallState ref_poly1305_reduce_words regs)) 12#5,
       readReg3 (execRv64Func 68 (mkRv64CallState ref_poly1305_reduce_words regs)) 13#5,
       readReg3 (execRv64Func 68 (mkRv64CallState ref_poly1305_reduce_words regs)) 14#5) =
      (readReg3 (execRv64Func 56 (mkRv64CallState opt_poly1305_reduce_words regs)) 10#5,
       readReg3 (execRv64Func 56 (mkRv64CallState opt_poly1305_reduce_words regs)) 11#5,
       readReg3 (execRv64Func 56 (mkRv64CallState opt_poly1305_reduce_words regs)) 12#5,
       readReg3 (execRv64Func 56 (mkRv64CallState opt_poly1305_reduce_words regs)) 13#5,
       readReg3 (execRv64Func 56 (mkRv64CallState opt_poly1305_reduce_words regs)) 14#5) := fun regs hPre =>
    (ref_poly1305_reduce_valid_frame regs hPre).2.2.2.1.trans
      (opt_poly1305_reduce_valid_frame regs hPre).2.2.2.1.symm
  refine ⟨mkEquiv 10#5 (fun regs hPre => congrArg Prod.fst (hPair regs hPre)),
          mkEquiv 11#5 (fun regs hPre => congrArg (fun p => p.2.1) (hPair regs hPre)),
          mkEquiv 12#5 (fun regs hPre => congrArg (fun p => p.2.2.1) (hPair regs hPre)),
          mkEquiv 13#5 (fun regs hPre => congrArg (fun p => p.2.2.2.1) (hPair regs hPre)),
          mkEquiv 14#5 (fun regs hPre => congrArg (fun p => p.2.2.2.2) (hPair regs hPre)),
          rfl, rfl, by decide⟩

/-! ### Section 4: 4 Constructive Kernel-Rejected Mutants -/

/-- Mutant 1 (1-Bit ChaCha20 Rotation Error): rotates by `15` instead of `16` in Step 1
    (`slliw a4, a3, 15; srliw a5, a3, 17`). Refuted constructively on RFC 8439 §2.1.1 witness. -/
def mut_chacha20_rot15_words : List (BitVec 32) := [
  0x00B5053B#32,  -- +00: addw a0, a0, a1
  0x00A6C6B3#32,  -- +04: xor a3, a3, a0
  0x00F6971B#32,  -- +08: slliw a4, a3, 15  (MUTANT: 15 vs 16)
  0x0116D79B#32,  -- +0c: srliw a5, a3, 17  (MUTANT: 17 vs 16)
  0x00F766B3#32,  -- +10: or a3, a4, a5
  0x00D6063B#32,  -- +14: addw a2, a2, a3
  0x00C5C5B3#32,  -- +18: xor a1, a1, a2
  0x00C5971B#32,  -- +1c: slliw a4, a1, 12
  0x0145D79B#32,  -- +20: srliw a5, a1, 20
  0x00F765B3#32,  -- +24: or a1, a4, a5
  0x00B5053B#32,  -- +28: addw a0, a0, a1
  0x00A6C6B3#32,  -- +2c: xor a3, a3, a0
  0x0086971B#32,  -- +30: slliw a4, a3, 8
  0x0186D79B#32,  -- +34: srliw a5, a3, 24
  0x00F766B3#32,  -- +38: or a3, a4, a5
  0x00D6063B#32,  -- +3c: addw a2, a2, a3
  0x00C5C5B3#32,  -- +40: xor a1, a1, a2
  0x0075971B#32,  -- +44: slliw a4, a1, 7
  0x0195D79B#32,  -- +48: srliw a5, a1, 25
  0x00F765B3#32,  -- +4c: or a1, a4, a5
  0x00008067#32   -- +50: ret
]

private def mut_chacha20_rot15_body : List (BitVec 32) := mut_chacha20_rot15_words.take 20
private theorem mut_chacha20_rot15_words_eq :
    mut_chacha20_rot15_words = mut_chacha20_rot15_body ++ [0x00008067#32] := rfl
private theorem dec_mut1_sll : decodeStage3 0x00F6971B#32 = .slliw 14#5 13#5 15#5 := rfl
private theorem dec_mut1_srl : decodeStage3 0x0116D79B#32 = .srliw 15#5 13#5 17#5 := rfl

private def mut_chacha20_rot15_inss : List Stage3Instr := [
  .addw 10#5 10#5 11#5, .base (.xor 13#5 13#5 10#5), .slliw 14#5 13#5 15#5, .srliw 15#5 13#5 17#5, .base (.or 13#5 14#5 15#5),
  .addw 12#5 12#5 13#5, .base (.xor 11#5 11#5 12#5), .slliw 14#5 11#5 12#5, .srliw 15#5 11#5 20#5, .base (.or 11#5 14#5 15#5),
  .addw 10#5 10#5 11#5, .base (.xor 13#5 13#5 10#5), .slliw 14#5 13#5 8#5,  .srliw 15#5 13#5 24#5, .base (.or 13#5 14#5 15#5),
  .addw 12#5 12#5 13#5, .base (.xor 11#5 11#5 12#5), .slliw 14#5 11#5 7#5,  .srliw 15#5 11#5 25#5, .base (.or 11#5 14#5 15#5)
]

private theorem mut_chacha20_rot15_map_decode :
    mut_chacha20_rot15_body.map decodeStage3 = mut_chacha20_rot15_inss := by
  simp only [mut_chacha20_rot15_body, mut_chacha20_rot15_words, mut_chacha20_rot15_inss,
    List.take, List.map_cons, List.map_nil,
    dec_cc_addw01, dec_cc_xor30, dec_mut1_sll, dec_mut1_srl, dec_cc_or3,
    dec_cc_addw23, dec_cc_xor12, dec_cc_sll1_12, dec_cc_srl1_20, dec_cc_or1,
    dec_cc_sll3_8, dec_cc_srl3_24, dec_cc_sll1_7, dec_cc_srl1_25]

theorem mutant_chacha20_rot15_rejected :
    ¬ LeafFuncEquiv ref_chacha20_qr_words mut_chacha20_rot15_words 26 22 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR
    else if r == 10#5 then 0x11111111#64
    else if r == 11#5 then 0x01020304#64
    else if r == 12#5 then 0x9B8D6F43#64
    else if r == 13#5 then 0x01234567#64
    else 0#64
  have hOut := (hEq regs rfl).2.2.2.2.2.2.1
  have hA : readReg3 (execRv64Func 26 (mkRv64CallState ref_chacha20_qr_words regs)) 10#5 =
      (0xEA2A92F4#32).signExtend 64 := by
    have hV := (ref_chacha20_qr_valid_frame regs rfl).2.2.2.1
    rw [hV]; decide
  let r0 : CallerRegs :=
    ⟨0#64, 0#64, 0#64, 0x11111111#64, 0x01020304#64, 0x9B8D6F43#64, 0x01234567#64,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hAg0 : CallerAgrees r0 regs := callerRegs_agrees_init regs
  rcases simBlock_opt_arx_ad r0 15#5 17#5 rfl (by decide) (by decide) with ⟨r1, hr1, ha1, hb1, hc1, hd1⟩
  rcases simBlock_opt_arx_cb r1 12#5 20#5 rfl (by decide) (by decide) with ⟨r2, hr2, ha2, hb2, hc2, hd2⟩
  rcases simBlock_opt_arx_ad r2 8#5 24#5 rfl (by decide) (by decide) with ⟨r3, hr3, ha3, hb3, hc3, hd3⟩
  rcases simBlock_opt_arx_cb r3 7#5 25#5 rfl (by decide) (by decide) with ⟨r4, hr4, ha4, _, _, _⟩
  have hSimM : SimBlock mut_chacha20_rot15_inss r0 r4 :=
    simBlock_append (simBlock_append (simBlock_append hr1 hr2) hr3) hr4
  have hMa0 : r4.a0 = 0x59D11069#64 := by
    simp only [ha4, ha3, ha2, ha1, hb2, hc1, hd1, hb1, extractLsb'_signExtend_32_64]; decide
  have hExM := execRv64Func_simBlock_ret mut_chacha20_rot15_body mut_chacha20_rot15_inss 1 r0 r4 regs
    (by decide) mut_chacha20_rot15_map_decode hAg0 hSimM rfl
  have hFuelM : mut_chacha20_rot15_body.length + 1 + 1 = 22 := rfl
  rw [hFuelM] at hExM
  have hB : readReg3 (execRv64Func 22 (mkRv64CallState mut_chacha20_rot15_words regs)) 10#5 = 0x59D11069#64 := by
    rw [mut_chacha20_rot15_words_eq]
    exact (g_a0 _ hExM.2.2.2.1).trans hMa0
  rw [hA, hB] at hOut
  exact absurd hOut (by decide)

/-- Mutant 2 (Secret-Dependent Branch Injection): prepends `beq a0, zero, +8` (`0x00050463`) onto
    ChaCha20 — immediately rejected by `checkBlockCtOk = false` and `¬ LeafFuncSysCtEquiv`. -/
def mut_chacha20_secret_branch_words : List (BitVec 32) :=
  0x00050463#32 :: opt_chacha20_qr_words

private theorem dec_mut2_beq : decodeStage3 0x00050463#32 = .base (.beq 10#5 0#5 8#13) := rfl

theorem mutant_chacha20_secret_branch_rejected :
    checkInstrCt CHACHA20_SECRET_MASK 0x00050463#32 = none ∧
    checkBlockCtOk mut_chacha20_secret_branch_words CHACHA20_SECRET_MASK = false ∧
    ¬ LeafFuncSysCtEquiv ref_chacha20_qr_words mut_chacha20_secret_branch_words 26 23 10#5
        CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  have hInsNone : checkInstrCt CHACHA20_SECRET_MASK 0x00050463#32 = none := by
    unfold checkInstrCt; rw [dec_mut2_beq]; decide
  have hCtFalse : checkBlockCtOk mut_chacha20_secret_branch_words CHACHA20_SECRET_MASK = false := by
    unfold checkBlockCtOk mut_chacha20_secret_branch_words opt_chacha20_qr_words checkBlockCt
    have hNotStep : isStraightLineCtStep 0x00050463#32 = false := by
      unfold isStraightLineCtStep isStraightLineCtAlu; rw [dec_mut2_beq]; rfl
    rw [hNotStep]; rfl
  refine ⟨hInsNone, hCtFalse, fun hSys => ?_⟩
  have hTrue := hSys.2.1
  rw [hCtFalse] at hTrue; cases hTrue

/-- Mutant 3 (Poly1305 Off-By-One Modulus `2^130 - 4` vs `2^130 - 5`): replaces `addi a6, a0, 5`
    with `addi a6, a0, 4` (`0x00450813`). Refuted constructively at exact boundary `c = 2^130 - 5`
    where true Poly1305 returns `0` while mutant leaves `0x03FFFFFB` unreduced. -/
def mut_poly1305_mod_minus4_words : List (BitVec 32) :=
  opt_poly1305_reduce_words.take 35 ++ [0x00450813#32] ++ opt_poly1305_reduce_words.drop 36

private def mut_poly1305_mod_minus4_body : List (BitVec 32) := mut_poly1305_mod_minus4_words.take 54
private theorem mut_poly1305_mod_minus4_words_eq :
    mut_poly1305_mod_minus4_words = mut_poly1305_mod_minus4_body ++ [0x00008067#32] := rfl
private theorem dec_mut3_addi4 : decodeStage3 0x00450813#32 = .base (.addi 16#5 10#5 4#12) := rfl

private def mut_poly1305_step3_inss : List Stage3Instr :=
  .base (.addi 16#5 10#5 4#12) :: opt_poly1305_step3_inss.drop 1

private def mut_poly1305_inss : List Stage3Instr :=
  poly1305_setup_inss ++ poly1305_pass_inss ++ poly1305_pass_inss ++ mut_poly1305_step3_inss

private theorem mut_poly1305_map_decode :
    mut_poly1305_mod_minus4_body.map decodeStage3 = mut_poly1305_inss := by
  simp only [mut_poly1305_mod_minus4_body, mut_poly1305_mod_minus4_words, opt_poly1305_reduce_words,
    mut_poly1305_inss, poly1305_setup_inss, poly1305_pass_inss, mut_poly1305_step3_inss, opt_poly1305_step3_inss,
    List.take, List.drop, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    dec_p_lui_t1, dec_p_addi_t0, dec_p_addi_t2,
    dec_p_srli_a0, dec_p_and_a0, dec_p_add_a1,
    dec_p_srli_a1, dec_p_and_a1, dec_p_add_a2,
    dec_p_srli_a2, dec_p_and_a2, dec_p_add_a3,
    dec_p_srli_a3, dec_p_and_a3, dec_p_add_a4,
    dec_p_srli_a4, dec_p_and_a4, dec_p_mul_a5, dec_p_add_a0,
    dec_mut3_addi4, dec_po_srli_a6, dec_po_and_a6,
    dec_po_add_c1, dec_po_srli_c, dec_po_add_c2, dec_po_add_c3, dec_po_add_c4,
    dec_po_sub_c4, dec_po_srai_a7, dec_po_xor_a5, dec_po_and_a5, dec_po_xor_a0,
    dec_po_and_a1m, dec_po_and_a2m, dec_po_and_a3m, dec_po_and_a4m]

theorem mutant_poly1305_mod_minus4_rejected :
    ¬ LeafFuncEquiv ref_poly1305_reduce_words mut_poly1305_mod_minus4_words 68 56 10#5 Poly1305Pre := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR
    else if r == 10#5 then 0x03FFFFFB#64
    else if r == 11#5 then MASK26_BV
    else if r == 12#5 then MASK26_BV
    else if r == 13#5 then MASK26_BV
    else if r == 14#5 then MASK26_BV
    else 0#64
  have hPre : Poly1305Pre regs := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
  have hOut := (hEq regs hPre).2.2.2.2.2.2.1
  have hA : readReg3 (execRv64Func 68 (mkRv64CallState ref_poly1305_reduce_words regs)) 10#5 = 0#64 := by
    have hV := congrArg Prod.fst (ref_poly1305_reduce_valid_frame regs hPre).2.2.2.1
    dsimp only at hV
    rw [hV]
    exact congrArg Prod.fst poly1305ReduceSpec_at_P
  let r0 : CallerRegs :=
    ⟨0#64, 0#64, 0#64, 0x03FFFFFB#64, MASK26_BV, MASK26_BV, MASK26_BV, MASK26_BV,
     0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hAg0 : CallerAgrees r0 regs := callerRegs_agrees_init regs
  have hS := simBlock_poly1305_setup r0
  rcases simBlock_poly1305_pass { r0 with t0 := MASK26_BV, t1 := POW26_BV, t2 := 5#64 } rfl rfl with
    ⟨r1, hP1, ht01, ht11, ht21, hTup1⟩
  have hPassFixed : poly1305PassBv 0x03FFFFFB#64 MASK26_BV MASK26_BV MASK26_BV MASK26_BV =
      (0x03FFFFFB#64, MASK26_BV, MASK26_BV, MASK26_BV, MASK26_BV) := by decide
  rw [hPassFixed] at hTup1
  have ⟨hr1_0, hr1_1, hr1_2, hr1_3, hr1_4⟩ :
      r1.a0 = 0x03FFFFFB#64 ∧ r1.a1 = MASK26_BV ∧ r1.a2 = MASK26_BV ∧ r1.a3 = MASK26_BV ∧ r1.a4 = MASK26_BV := by
    simpa only [Prod.mk.injEq] using hTup1
  rcases simBlock_poly1305_pass r1 ht01 ht21 with ⟨r2, hP2, ht02, ht12, _, hTup2⟩
  rw [hr1_0, hr1_1, hr1_2, hr1_3, hr1_4, hPassFixed] at hTup2
  have ⟨hr2_0, hr2_1, hr2_2, hr2_3, hr2_4⟩ :
      r2.a0 = 0x03FFFFFB#64 ∧ r2.a1 = MASK26_BV ∧ r2.a2 = MASK26_BV ∧ r2.a3 = MASK26_BV ∧ r2.a4 = MASK26_BV := by
    simpa only [Prod.mk.injEq] using hTup2
  rcases simBlock_poly1305_opt_step3_imm r2 4#12 ht02 (ht12.trans ht11) with ⟨rM, hP3, hTup3⟩
  have hSimM : SimBlock mut_poly1305_inss r0 rM :=
    simBlock_append (simBlock_append (simBlock_append hS hP1) hP2) hP3
  have hMa0 : rM.a0 = 0x03FFFFFB#64 := by
    have h0 := congrArg Prod.fst hTup3
    dsimp only at h0
    rw [hr2_0, hr2_1, hr2_2, hr2_3, hr2_4] at h0
    rw [h0]; decide
  have hExM := execRv64Func_simBlock_ret mut_poly1305_mod_minus4_body mut_poly1305_inss 1 r0 rM regs
    (by decide) mut_poly1305_map_decode hAg0 hSimM rfl
  have hFuelM : mut_poly1305_mod_minus4_body.length + 1 + 1 = 56 := rfl
  rw [hFuelM] at hExM
  have hB : readReg3 (execRv64Func 56 (mkRv64CallState mut_poly1305_mod_minus4_words regs)) 10#5 = 0x03FFFFFB#64 := by
    rw [mut_poly1305_mod_minus4_words_eq]
    exact (g_a0 _ hExM.2.2.2.1).trans hMa0
  rw [hA, hB] at hOut
  exact absurd hOut (by decide)

/-- Mutant 4 (Secret-Indexed Memory Load Injection): prepends `ld a5, 0(a0)` (`0x00053783`) onto
    Poly1305 — immediately rejected by `checkBlockCtOk = false` and `¬ LeafFuncSysCtEquiv`. -/
def mut_poly1305_secret_load_words : List (BitVec 32) :=
  0x00053783#32 :: opt_poly1305_reduce_words

private theorem dec_mut4_ld : decodeStage3 0x00053783#32 = .base (.ld 15#5 10#5 0#12) := rfl

theorem mutant_poly1305_secret_load_rejected :
    checkBlockCtOk mut_poly1305_secret_load_words POLY1305_SECRET_MASK = false ∧
    ¬ LeafFuncSysCtEquiv ref_poly1305_reduce_words mut_poly1305_secret_load_words 68 57 10#5
        POLY1305_SECRET_MASK Poly1305Pre := by
  have hCtFalse : checkBlockCtOk mut_poly1305_secret_load_words POLY1305_SECRET_MASK = false := by
    unfold checkBlockCtOk mut_poly1305_secret_load_words opt_poly1305_reduce_words checkBlockCt
    have hStep : isStraightLineCtStep 0x00053783#32 = true := by
      unfold isStraightLineCtStep isStraightLineCtAlu; rw [dec_mut4_ld]; rfl
    have hIns : checkInstrCt POLY1305_SECRET_MASK 0x00053783#32 = none := by
      unfold checkInstrCt; rw [dec_mut4_ld]; decide
    simp only [hStep, ↓reduceIte, hIns]
    rfl
  refine ⟨hCtFalse, fun hSys => ?_⟩
  have hTrue := hSys.2.1
  rw [hCtFalse] at hTrue; cases hTrue

/-! ### Section 5: Dedicated & Unified Headline Bundles (`superopt_chacha20_headline_bundle`, `superopt_poly1305_headline_bundle`, `superopt_chacha_poly_headline_bundle`) -/

/-- **RFC 8439 ChaCha20 ARX Quarter-Round Constant-Time RV64IM Headline Bundle (`#120`):**
    Universal RFC 8439 §2.1 correctness (`21` insns / `84 B` vs `25` insns / `100 B`, `-16.0%`),
    official §2.1.1 test vector, locked-PMP `LeafFuncSysCtEquiv` across all 4 words, and both
    constructive kernel-rejected mutants (`rotl 15` and secret `beq` branch). -/
theorem superopt_chacha20_headline_bundle :
    (∀ regs : BitVec 5 → BitVec 64, regs 1#5 = RustcValidation.RET_ADDR →
      let init := mkRv64CallState opt_chacha20_qr_words regs
      let st' := execRv64Func 22 init
      let (a', b', c', d') :=
        chacha20QuarterRoundSpec ((regs 10#5).extractLsb' 0 32) ((regs 11#5).extractLsb' 0 32)
                                 ((regs 12#5).extractLsb' 0 32) ((regs 13#5).extractLsb' 0 32)
      st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = a'.signExtend 64 ∧ readReg3 st' 11#5 = b'.signExtend 64 ∧
      readReg3 st' 12#5 = c'.signExtend 64 ∧ readReg3 st' 13#5 = d'.signExtend 64 ∧
      st'.mem = init.mem ∧
      (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
      SysFramePreserved init st') ∧
    (∀ regs : BitVec 5 → BitVec 64,
      regs 1#5 = RustcValidation.RET_ADDR →
      (regs 10#5).extractLsb' 0 32 = 0x11111111#32 →
      (regs 11#5).extractLsb' 0 32 = 0x01020304#32 →
      (regs 12#5).extractLsb' 0 32 = 0x9B8D6F43#32 →
      (regs 13#5).extractLsb' 0 32 = 0x01234567#32 →
      let st' := execRv64Func 22 (mkRv64CallState opt_chacha20_qr_words regs)
      (readReg3 st' 10#5).extractLsb' 0 32 = 0xEA2A92F4#32 ∧
      (readReg3 st' 11#5).extractLsb' 0 32 = 0xCB1CF8CE#32 ∧
      (readReg3 st' 12#5).extractLsb' 0 32 = 0x4581472E#32 ∧
      (readReg3 st' 13#5).extractLsb' 0 32 = 0x5881C4BB#32) ∧
    (LeafFuncSysCtEquiv ref_chacha20_qr_words opt_chacha20_qr_words 26 22 10#5
       CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     LeafFuncSysCtEquiv ref_chacha20_qr_words opt_chacha20_qr_words 26 22 11#5
       CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     LeafFuncSysCtEquiv ref_chacha20_qr_words opt_chacha20_qr_words 26 22 12#5
       CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     LeafFuncSysCtEquiv ref_chacha20_qr_words opt_chacha20_qr_words 26 22 13#5
       CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     opt_chacha20_qr_words.length = 21 ∧ ref_chacha20_qr_words.length = 25 ∧
     opt_chacha20_qr_words.length < ref_chacha20_qr_words.length) ∧
    (¬ LeafFuncEquiv ref_chacha20_qr_words mut_chacha20_rot15_words 26 22 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR)) ∧
    (checkInstrCt CHACHA20_SECRET_MASK 0x00050463#32 = none ∧
     checkBlockCtOk mut_chacha20_secret_branch_words CHACHA20_SECRET_MASK = false ∧
     ¬ LeafFuncSysCtEquiv ref_chacha20_qr_words mut_chacha20_secret_branch_words 26 23 10#5
         CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR)) :=
  ⟨opt_chacha20_qr_valid_frame,
   opt_chacha20_qr_rfc8439_test_vector,
   opt_chacha20_qr_sys_ct_equiv,
   mutant_chacha20_rot15_rejected,
   mutant_chacha20_secret_branch_rejected⟩

/-- **RFC 8439 Poly1305 $\mathbb{F}_{2^{130}-5}$ Constant-Time RV64IM Headline Bundle (`#121`):**
    Universal 5×26-bit carry propagation + branchless conditional subtraction (`55` insns / `220 B`
    vs `67` insns / `268 B`, `-17.9%`), exact boundary `c = 2^130 - 5 -> 0` witness, locked-PMP
    `LeafFuncSysCtEquiv` across all 5 limbs, and both constructive kernel-rejected mutants
    (`2^130 - 4` off-by-one modulus and secret-indexed `ld` memory load). -/
theorem superopt_poly1305_headline_bundle :
    (∀ regs : BitVec 5 → BitVec 64, Poly1305Pre regs →
      let init := mkRv64CallState opt_poly1305_reduce_words regs
      let st' := execRv64Func 56 init
      let o0 := readReg3 st' 10#5
      let o1 := readReg3 st' 11#5
      let o2 := readReg3 st' 12#5
      let o3 := readReg3 st' 13#5
      let o4 := readReg3 st' 14#5
      st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      (o0, o1, o2, o3, o4) =
        poly1305ReduceSpec (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) ∧
      poly1305Val o0 o1 o2 o3 o4 % POLY1305_P =
        poly1305Val (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) % POLY1305_P ∧
      poly1305Val o0 o1 o2 o3 o4 < POLY1305_P ∧
      o0.toNat < 2 ^ 26 ∧ o1.toNat < 2 ^ 26 ∧ o2.toNat < 2 ^ 26 ∧
      o3.toNat < 2 ^ 26 ∧ o4.toNat < 2 ^ 26 ∧
      st'.mem = init.mem ∧
      (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
      SysFramePreserved init st') ∧
    (∀ regs : BitVec 5 → BitVec 64,
      regs 1#5 = RustcValidation.RET_ADDR →
      regs 10#5 = 0x03FFFFFB#64 → regs 11#5 = MASK26_BV → regs 12#5 = MASK26_BV →
      regs 13#5 = MASK26_BV → regs 14#5 = MASK26_BV →
      let st' := execRv64Func 56 (mkRv64CallState opt_poly1305_reduce_words regs)
      (readReg3 st' 10#5, readReg3 st' 11#5, readReg3 st' 12#5, readReg3 st' 13#5, readReg3 st' 14#5) =
        (0#64, 0#64, 0#64, 0#64, 0#64)) ∧
    (LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 10#5
       POLY1305_SECRET_MASK Poly1305Pre ∧
     LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 11#5
       POLY1305_SECRET_MASK Poly1305Pre ∧
     LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 12#5
       POLY1305_SECRET_MASK Poly1305Pre ∧
     LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 13#5
       POLY1305_SECRET_MASK Poly1305Pre ∧
     LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 14#5
       POLY1305_SECRET_MASK Poly1305Pre ∧
     opt_poly1305_reduce_words.length = 55 ∧ ref_poly1305_reduce_words.length = 67 ∧
     opt_poly1305_reduce_words.length < ref_poly1305_reduce_words.length) ∧
    (¬ LeafFuncEquiv ref_poly1305_reduce_words mut_poly1305_mod_minus4_words 68 56 10#5 Poly1305Pre) ∧
    (checkBlockCtOk mut_poly1305_secret_load_words POLY1305_SECRET_MASK = false ∧
     ¬ LeafFuncSysCtEquiv ref_poly1305_reduce_words mut_poly1305_secret_load_words 68 57 10#5
         POLY1305_SECRET_MASK Poly1305Pre) :=
  ⟨opt_poly1305_reduce_valid_frame,
   opt_poly1305_reduce_boundary_zero,
   opt_poly1305_reduce_sys_ct_equiv,
   mutant_poly1305_mod_minus4_rejected,
   mutant_poly1305_secret_load_rejected⟩

/-- **Unified RFC 8439 ChaCha20-Poly1305 Constant-Time RV64IM Headline Bundle:**
    Combines:
    1. Universal RFC 8439 §2.1 `ChaCha20` ARX quarter-round correctness (`opt_chacha20_qr_valid_frame`,
       21 insns / 84 B vs 25 insns / 100 B, `-16.0%`), official RFC 8439 §2.1.1 test vector
       (`opt_chacha20_qr_rfc8439_test_vector`), and locked-PMP `LeafFuncSysCtEquiv` across all 4 words;
    2. Universal `Poly1305` $\mathbb{F}_{2^{130}-5}$ 5×26-bit carry propagation + branchless
       conditional subtraction (`opt_poly1305_reduce_valid_frame`, 55 insns / 220 B vs 67 insns / 268 B,
       `-17.9%`), exact boundary `c = 2^130 - 5 -> 0` witness, and locked-PMP `LeafFuncSysCtEquiv`
       across all 5 output limbs;
    3. All 4 constructive kernel-rejected mutants (`rotl 15`, secret `beq` branch, `2^130 - 4`
       off-by-one modulus, and secret-indexed `ld` memory load). -/
theorem superopt_chacha_poly_headline_bundle :
    (∀ regs : BitVec 5 → BitVec 64, regs 1#5 = RustcValidation.RET_ADDR →
      let init := mkRv64CallState opt_chacha20_qr_words regs
      let st' := execRv64Func 22 init
      let (a', b', c', d') :=
        chacha20QuarterRoundSpec ((regs 10#5).extractLsb' 0 32) ((regs 11#5).extractLsb' 0 32)
                                 ((regs 12#5).extractLsb' 0 32) ((regs 13#5).extractLsb' 0 32)
      st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = a'.signExtend 64 ∧ readReg3 st' 11#5 = b'.signExtend 64 ∧
      readReg3 st' 12#5 = c'.signExtend 64 ∧ readReg3 st' 13#5 = d'.signExtend 64 ∧
      st'.mem = init.mem ∧
      (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
      SysFramePreserved init st') ∧
    (∀ regs : BitVec 5 → BitVec 64,
      regs 1#5 = RustcValidation.RET_ADDR →
      (regs 10#5).extractLsb' 0 32 = 0x11111111#32 →
      (regs 11#5).extractLsb' 0 32 = 0x01020304#32 →
      (regs 12#5).extractLsb' 0 32 = 0x9B8D6F43#32 →
      (regs 13#5).extractLsb' 0 32 = 0x01234567#32 →
      let st' := execRv64Func 22 (mkRv64CallState opt_chacha20_qr_words regs)
      (readReg3 st' 10#5).extractLsb' 0 32 = 0xEA2A92F4#32 ∧
      (readReg3 st' 11#5).extractLsb' 0 32 = 0xCB1CF8CE#32 ∧
      (readReg3 st' 12#5).extractLsb' 0 32 = 0x4581472E#32 ∧
      (readReg3 st' 13#5).extractLsb' 0 32 = 0x5881C4BB#32) ∧
    (LeafFuncSysCtEquiv ref_chacha20_qr_words opt_chacha20_qr_words 26 22 10#5
       CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     LeafFuncSysCtEquiv ref_chacha20_qr_words opt_chacha20_qr_words 26 22 11#5
       CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     LeafFuncSysCtEquiv ref_chacha20_qr_words opt_chacha20_qr_words 26 22 12#5
       CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     LeafFuncSysCtEquiv ref_chacha20_qr_words opt_chacha20_qr_words 26 22 13#5
       CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     opt_chacha20_qr_words.length = 21 ∧ ref_chacha20_qr_words.length = 25 ∧
     opt_chacha20_qr_words.length < ref_chacha20_qr_words.length) ∧
    (∀ regs : BitVec 5 → BitVec 64, Poly1305Pre regs →
      let init := mkRv64CallState opt_poly1305_reduce_words regs
      let st' := execRv64Func 56 init
      let o0 := readReg3 st' 10#5
      let o1 := readReg3 st' 11#5
      let o2 := readReg3 st' 12#5
      let o3 := readReg3 st' 13#5
      let o4 := readReg3 st' 14#5
      st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      (o0, o1, o2, o3, o4) =
        poly1305ReduceSpec (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) ∧
      poly1305Val o0 o1 o2 o3 o4 % POLY1305_P =
        poly1305Val (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) % POLY1305_P ∧
      poly1305Val o0 o1 o2 o3 o4 < POLY1305_P ∧
      o0.toNat < 2 ^ 26 ∧ o1.toNat < 2 ^ 26 ∧ o2.toNat < 2 ^ 26 ∧
      o3.toNat < 2 ^ 26 ∧ o4.toNat < 2 ^ 26 ∧
      st'.mem = init.mem ∧
      (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
      SysFramePreserved init st') ∧
    (∀ regs : BitVec 5 → BitVec 64,
      regs 1#5 = RustcValidation.RET_ADDR →
      regs 10#5 = 0x03FFFFFB#64 → regs 11#5 = MASK26_BV → regs 12#5 = MASK26_BV →
      regs 13#5 = MASK26_BV → regs 14#5 = MASK26_BV →
      let st' := execRv64Func 56 (mkRv64CallState opt_poly1305_reduce_words regs)
      (readReg3 st' 10#5, readReg3 st' 11#5, readReg3 st' 12#5, readReg3 st' 13#5, readReg3 st' 14#5) =
        (0#64, 0#64, 0#64, 0#64, 0#64)) ∧
    (LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 10#5
       POLY1305_SECRET_MASK Poly1305Pre ∧
     LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 11#5
       POLY1305_SECRET_MASK Poly1305Pre ∧
     LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 12#5
       POLY1305_SECRET_MASK Poly1305Pre ∧
     LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 13#5
       POLY1305_SECRET_MASK Poly1305Pre ∧
     LeafFuncSysCtEquiv ref_poly1305_reduce_words opt_poly1305_reduce_words 68 56 14#5
       POLY1305_SECRET_MASK Poly1305Pre ∧
     opt_poly1305_reduce_words.length = 55 ∧ ref_poly1305_reduce_words.length = 67 ∧
     opt_poly1305_reduce_words.length < ref_poly1305_reduce_words.length) ∧
    (¬ LeafFuncEquiv ref_chacha20_qr_words mut_chacha20_rot15_words 26 22 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR)) ∧
    (checkInstrCt CHACHA20_SECRET_MASK 0x00050463#32 = none ∧
     checkBlockCtOk mut_chacha20_secret_branch_words CHACHA20_SECRET_MASK = false ∧
     ¬ LeafFuncSysCtEquiv ref_chacha20_qr_words mut_chacha20_secret_branch_words 26 23 10#5
         CHACHA20_SECRET_MASK (fun regs => regs 1#5 = RustcValidation.RET_ADDR)) ∧
    (¬ LeafFuncEquiv ref_poly1305_reduce_words mut_poly1305_mod_minus4_words 68 56 10#5 Poly1305Pre) ∧
    (checkBlockCtOk mut_poly1305_secret_load_words POLY1305_SECRET_MASK = false ∧
     ¬ LeafFuncSysCtEquiv ref_poly1305_reduce_words mut_poly1305_secret_load_words 68 57 10#5
         POLY1305_SECRET_MASK Poly1305Pre) :=
  ⟨opt_chacha20_qr_valid_frame,
   opt_chacha20_qr_rfc8439_test_vector,
   opt_chacha20_qr_sys_ct_equiv,
   opt_poly1305_reduce_valid_frame,
   opt_poly1305_reduce_boundary_zero,
   opt_poly1305_reduce_sys_ct_equiv,
   mutant_chacha20_rot15_rejected,
   mutant_chacha20_secret_branch_rejected,
   mutant_poly1305_mod_minus4_rejected,
   mutant_poly1305_secret_load_rejected⟩

end PhysProofOS.SuperoptChaChaPoly
