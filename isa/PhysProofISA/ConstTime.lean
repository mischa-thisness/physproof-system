import PhysProofISA.Rv64Isa
import PhysProofISA.Stage3Isa
import PhysProofISA.ExecView

/-!
# PhysProofISA.ConstTime — Reflective Constant-Time Leakage Checker for Scalar RV64GC

Standalone, zero-`PhysProofOS`-dependency constant-time (CT) side-channel leakage model and
kernel-verified reflective taint checker over `PhysProofISA.Stage3Isa`, hoisted cleanly into
Layer 3 `isa/` so both `PhysProofOS` and `PhysProofSoC` share one canonical constant-time
specification without violating the 4-package diamond architecture.

## Threat Model & Honest Scope
- **Covered (Scalar Architectural RV64GC + `Zkt` Constant-Time):**
  - Control-flow PC traces (`beq`, `bne`, `blt`, `bge`, `bltu`, `bgeu`, `jal`, `jalr` indirect target)
  - Effective memory access addresses (`lb`/`lh`/`lw`/`ld`/`lbu`/`lhu`/`lwu`, `sb`/`sh`/`sw`/`sd`)
  - Variable-latency integer divider/remainder operands (`div`, `divu`, `rem`, `remu` and their `*w` forms)
  - Fixed-latency integer multiply (`mul`, `mulh`, `mulhsu`, `mulhu`, `mulw`) per RISC-V `Zkt` and `PhysProof-SoC` (4-cycle fixed RTL FSM); scalar RV64GC cores with data-dependent early-exit multipliers are outside this model.
  - Timing-channel leakage only (`CtLeakEvent`); explicit data exfiltration to MMIO (e.g., `sb` to `UART0_BASE`) is governed separately by hardware PMP/Vault noninterference (`SecurityProof.umode_secret_noninterference`).
- **Explicitly Out of Scope (Non-Goals):**
  - Speculative transient execution (Spectre v1/v2/v4, Meltdown)
  - Data-memory-dependent prefetchers (DMP)
  - Microarchitectural power / EM / cache-line eviction beyond architectural address traces

Verified strictly in the pure Lean 4 kernel: **0 `sorryAx`**, **0 `Lean.ofReduceBool` /
`bv_decide` / `native_decide`**, **0 custom axioms** (`⊆ [propext, Classical.choice, Quot.sound]`).
-/

namespace PhysProofISA.ConstTime

open PhysProofISA.Rv64
open PhysProofISA.Stage3Isa

/-! ### Section 1: Architectural Leakage Event Model -/

/-- Architectural constant-time leakage observation emitted on each RV64GC instruction retirement. -/
inductive CtLeakEvent where
  | alu        (pc : BitVec 64)
  | mem        (pc : BitVec 64) (addr : BitVec 64)
  | branch     (pc : BitVec 64) (taken : Bool)
  | jalrTarget (pc : BitVec 64) (target : BitVec 64)
  | varLat     (pc : BitVec 64) (v1 v2 : BitVec 64)
  | trap       (pc : BitVec 64)
  deriving DecidableEq, Repr

/-- Extract the architectural CT leakage event emitted when retiring 32-bit word `w` in state `st`. -/
def stepCtEvent (st : Stage3State) (w : BitVec 32) : CtLeakEvent :=
  match decodeStage3 w with
  | .mul _ _ _ | .mulhu _ _ _
  | .base (.lui _ _) | .base (.auipc _ _) | .base (.jal _ _)
  | .base (.addi _ _ _) | .base (.slti _ _ _) | .base (.sltiu _ _ _)
  | .base (.xori _ _ _) | .base (.ori _ _ _) | .base (.andi _ _ _)
  | .base (.slli _ _ _) | .base (.srli _ _ _) | .base (.srai _ _ _)
  | .base (.add _ _ _) | .base (.sub _ _ _) | .base (.sll _ _ _)
  | .base (.slt _ _ _) | .base (.sltu _ _ _) | .base (.xor _ _ _)
  | .base (.srl _ _ _) | .base (.sra _ _ _) | .base (.or _ _ _) | .base (.and _ _ _)
  | .addiw _ _ _ | .slliw _ _ _ | .srliw _ _ _ | .sraiw _ _ _
  | .addw _ _ _ | .subw _ _ _ | .sllw _ _ _ | .srlw _ _ _ | .sraw _ _ _ =>
    .alu st.pc
  | .divu _ rs1 rs2 | .remu _ rs1 rs2 =>
    .varLat st.pc (readReg3 st rs1) (readReg3 st rs2)
  | .mulDiv op _ rs1 rs2 =>
    if op.isMul then .alu st.pc else .varLat st.pc (readReg3 st rs1) (readReg3 st rs2)
  | .base (.jalr _ rs1 imm12) =>
    .jalrTarget st.pc ((readReg3 st rs1 + imm12.signExtend 64) &&& ~~~1#64)
  | .base (.lb _ rs1 imm) | .base (.lbu _ rs1 imm)
  | .base (.lh _ rs1 imm) | .base (.lhu _ rs1 imm)
  | .base (.lw _ rs1 imm) | .base (.lwu _ rs1 imm)
  | .base (.ld _ rs1 imm)
  | .base (.sb rs1 _ imm) | .base (.sh rs1 _ imm)
  | .base (.sw rs1 _ imm) | .base (.sd rs1 _ imm) =>
    .mem st.pc (readReg3 st rs1 + imm.signExtend 64)
  | .base (.beq rs1 rs2 _)  => .branch st.pc (readReg3 st rs1 == readReg3 st rs2)
  | .base (.bne rs1 rs2 _)  => .branch st.pc (readReg3 st rs1 != readReg3 st rs2)
  | .base (.blt rs1 rs2 _)  => .branch st.pc (BitVec.slt (readReg3 st rs1) (readReg3 st rs2))
  | .base (.bge rs1 rs2 _)  => .branch st.pc (!BitVec.slt (readReg3 st rs1) (readReg3 st rs2))
  | .base (.bltu rs1 rs2 _) => .branch st.pc (BitVec.ult (readReg3 st rs1) (readReg3 st rs2))
  | .base (.bgeu rs1 rs2 _) => .branch st.pc (!BitVec.ult (readReg3 st rs1) (readReg3 st rs2))
  | _ => .trap st.pc

/-- Collect the architectural CT leakage trace across `n` steps of `stepStage3`. -/
def collectCtTrace : Nat → Stage3State → List CtLeakEvent
  | 0, _ => []
  | n + 1, st =>
    let w := readU32 st.mem st.pc
    stepCtEvent st w :: collectCtTrace n (stepStage3 st)

/-! ### Section 2: Register Taint Lattice & Low-Equivalence Relation -/

/-- 32-bit register taint bitmask: bit `i` (`1 ≤ i < 32`) is `1` iff GPR `x_i` may hold secret data. -/
abbrev TaintMask := BitVec 32

/-- Returns `true` iff register `r` is marked secret in taint mask `m` (`x0` is always public `0`). -/
def isSecretReg (m : TaintMask) (r : BitVec 5) : Bool :=
  if r == 0#5 then false else m.getLsbD r.toNat

/-- Update the taint bit of destination register `rd` (`x0` writes are architectural no-ops). -/
def setRegTaint (m : TaintMask) (rd : BitVec 5) (t : Bool) : TaintMask :=
  if rd == 0#5 then m
  else if t then m ||| (1#32 <<< rd.toNat)
  else m &&& ~~~(1#32 <<< rd.toNat)

/-- Build a `TaintMask` marking every register in `regs` as secret. -/
def taintMaskOf (regs : List (BitVec 5)) : TaintMask :=
  regs.foldl (fun acc r => setRegTaint acc r true) 0#32

/-- `m1 ⊆ m2`: every secret bit in `m1` is also marked secret in `m2`. -/
def taintSubset (m1 m2 : TaintMask) : Bool :=
  (m1 &&& ~~~m2) == 0#32

/-- Two `Stage3State`s are low-equivalent under taint mask `m` iff their control state
    (`pc`, `mcycle`, `privMode`, `halted`, `trapped`) and all non-secret registers agree identically. -/
def RegLowEquiv (m : TaintMask) (st1 st2 : Stage3State) : Prop :=
  st1.pc = st2.pc ∧
  st1.mcycle = st2.mcycle ∧
  st1.privMode = st2.privMode ∧
  st1.halted = st2.halted ∧
  st1.trapped = st2.trapped ∧
  ∀ r : BitVec 5, isSecretReg m r = false → readReg3 st1 r = readReg3 st2 r

theorem regLowEquiv_mono {m1 m2 : TaintMask} {st1 st2 : Stage3State}
    (hSub : taintSubset m1 m2 = true) (hLow : RegLowEquiv m1 st1 st2) :
    RegLowEquiv m2 st1 st2 := by
  refine ⟨hLow.1, hLow.2.1, hLow.2.2.1, hLow.2.2.2.1, hLow.2.2.2.2.1, ?_⟩
  intro r hr
  apply hLow.2.2.2.2.2 r
  unfold isSecretReg at hr ⊢
  by_cases h0 : (r == 0#5) = true
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    unfold taintSubset at hSub
    have hzero : (m1 &&& ~~~m2) = 0#32 := beq_iff_eq.mp hSub
    have hbit : (m1 &&& ~~~m2).getLsbD r.toNat = false := by rw [hzero]; simp
    have hlt : r.toNat < 32 := r.isLt
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hlt, decide_true,
               hr, Bool.not_false, Bool.and_true] at hbit
    exact hbit

private theorem isSecretReg_setRegTaint (m : TaintMask) (rd r : BitVec 5) (t : Bool) :
    isSecretReg (setRegTaint m rd t) r =
      if r == 0#5 then false
      else if r == rd then t
      else isSecretReg m r := by
  unfold isSecretReg setRegTaint
  by_cases hr0 : r = 0#5
  · subst hr0; simp
  · have hr0b : (r == 0#5) = false := beq_false_of_ne hr0
    simp only [hr0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hrd0 : rd = 0#5
    · subst hrd0
      have hne : (r == 0#5) = false := hr0b
      simp [hne]
    · have hrd0b : (rd == 0#5) = false := beq_false_of_ne hrd0
      simp only [hrd0b, Bool.false_eq_true, ↓reduceIte]
      have hltR : r.toNat < 32 := r.isLt
      have hltD : rd.toNat < 32 := rd.isLt
      have hshift : (1#32 <<< rd.toNat).getLsbD r.toNat = (r == rd) := by
        rw [BitVec.getLsbD_shiftLeft]
        by_cases heq : r = rd
        · subst heq
          simp [hltR]
        · have hneNat : r.toNat ≠ rd.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
          have hneb : (r == rd) = false := beq_false_of_ne heq
          rw [hneb]
          by_cases hge : r.toNat < rd.toNat
          · have : decide (r.toNat < rd.toNat) = true := decide_eq_true hge
            simp [this]
          · have hgt : 0 < r.toNat - rd.toNat := by omega
            have h1 : (1#32).getLsbD (r.toNat - rd.toNat) = false := by
              rw [BitVec.getLsbD_ofNat]
              simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have hpow : 2 ≤ 2 ^ (r.toNat - rd.toNat) := by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hgt
                simpa using this
              have hdiv0 : 1 / 2 ^ (r.toNat - rd.toNat) = 0 := Nat.div_eq_of_lt (by omega)
              simp [hdiv0]
            simp [h1]
      cases t
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_not,
                   hltR, decide_true, Bool.true_and, hshift]
        cases (r == rd) <;> simp
      · simp only [↓reduceIte, BitVec.getLsbD_or, hshift]
        cases (r == rd) <;> simp

/-! ### Section 3: Reflective Constant-Time Instruction, Block & Loop Checkers -/

/-- Reflective per-instruction constant-time taint checker.
    Returns `some m'` iff `w` leaks zero secret bits under taint mask `m`, yielding post-state
    taint mask `m'`. Rejects (`none`):
    - secret-dependent conditional branches (`beq`/`bne`/`blt`/`bge`/`bltu`/`bgeu`)
    - secret-dependent memory addresses (all loads and stores; loads conservatively taint `rd`)
    - secret-dependent indirect jump targets (`jalr`, while allowing public `ret`)
    - secret-dependent variable-latency dividers (`divu`, `remu` and those of `MulDivOp`)
    - privileged / trapping / illegal instructions. -/
def checkInstrCt (m : TaintMask) (w : BitVec 32) : Option TaintMask :=
  match decodeStage3 w with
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

/-- Predicate identifying pure straight-line ALU/M-ext/W-ext instructions (no branches/jumps/mem)
    that advance `pc := pc + 4` unconditionally in M-mode ROM. -/
def isStraightLineCtAlu (w : BitVec 32) : Bool :=
  match decodeStage3 w with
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

/-- Straight-line non-control-flow instruction accepted inside a basic-block interior
    (`isStraightLineCtAlu` plus `ld` doubleword loads). Excludes ALL internal branches,
    jumps (`jal`/`jalr`), stores, variable-latency dividers, CSRs, and traps. -/
def isStraightLineCtStep (w : BitVec 32) : Bool :=
  isStraightLineCtAlu w ||
  match decodeStage3 w with
  | .base (.ld _ _ _) => true
  | _ => false

/-- True iff `w` is a conditional branch whose sign-extended byte offset equals `expectedOff`. -/
def isBackBranchWithOff (w : BitVec 32) (expectedOff : BitVec 64) : Bool :=
  match decodeStage3 w with
  | .base (.beq _ _ off)  | .base (.bne _ _ off)
  | .base (.blt _ _ off)  | .base (.bge _ _ off)
  | .base (.bltu _ _ off) | .base (.bgeu _ _ off) =>
    off.signExtend 64 == expectedOff
  | _ => false

/-- Check a single-entry, single-exit basic block of 32-bit RV64GC words.
    Every non-final instruction MUST satisfy `isStraightLineCtStep` (no internal branches/jumps),
    ruling out internal-branch taint-clearing bypasses structurally; only the final word may be
    a public branch or `jalr`/`ret` terminator. -/
def checkBlockCt : List (BitVec 32) → TaintMask → Option TaintMask
  | [], m => some m
  | [w], m => checkInstrCt m w
  | w :: w2 :: ws, m =>
    if isStraightLineCtStep w then
      match checkInstrCt m w with
      | none => none
      | some m' => checkBlockCt (w2 :: ws) m'
    else none

/-- Boolean wrapper for `checkBlockCt`. -/
def checkBlockCtOk (ws : List (BitVec 32)) (m : TaintMask) : Bool :=
  (checkBlockCt ws m).isSome

/-- Verify a constant-time fixpoint invariant `mInv` for a single-entry, single-exit loop
    `preBody ++ [backBranch]`:
    1. `mInit ⊆ mInv`
    2. Every instruction in `preBody` is strictly non-control-flow (`isStraightLineCtStep`)
    3. `backBranch` is a conditional branch with relative offset `-(4 * preBody.length)`
    4. `checkBlockCt preBody mInv = some mEnd`, `checkInstrCt mEnd backBranch = some mAfter`,
       and `mAfter ⊆ mInv`. -/
def checkLoopCt (mInit mInv : TaintMask) (preBody : List (BitVec 32)) (backBranch : BitVec 32) : Bool :=
  taintSubset mInit mInv &&
  preBody.all isStraightLineCtStep &&
  isBackBranchWithOff backBranch (-(BitVec.ofNat 64 (4 * preBody.length))) &&
  match checkBlockCt preBody mInv with
  | none => false
  | some mEnd =>
    match checkInstrCt mEnd backBranch with
    | none => false
    | some mAfter => taintSubset mAfter mInv

/-! ### Section 4: Kernel-Proved Soundness Theorems -/

/-- **Single-Instruction Event Soundness (`checkInstrCt_event_sound`):**
    If `checkInstrCt m w = some m'`, then ANY two low-equivalent states `st1`, `st2`
    (arbitrarily differing on all secret-tainted registers!) emit the EXACT same architectural
    `CtLeakEvent` on word `w`. -/
theorem checkInstrCt_event_sound (m m' : TaintMask) (w : BitVec 32)
    (h : checkInstrCt m w = some m') (st1 st2 : Stage3State) (hLow : RegLowEquiv m st1 st2) :
    stepCtEvent st1 w = stepCtEvent st2 w := by
  have hPc : st1.pc = st2.pc := hLow.1
  have hReg : ∀ r : BitVec 5, isSecretReg m r = false → readReg3 st1 r = readReg3 st2 r := hLow.2.2.2.2.2
  clear hLow
  unfold checkInstrCt at h
  unfold stepCtEvent
  generalize decodeStage3 w = ins at h ⊢
  clear w
  cases ins with
  | mul _ _ _ | mulhu _ _ _
  | addiw _ _ _ | slliw _ _ _ | srliw _ _ _ | sraiw _ _ _
  | addw _ _ _ | subw _ _ _ | sllw _ _ _ | srlw _ _ _ | sraw _ _ _ =>
    dsimp only; rw [hPc]
  | mulDiv op _ rs1 rs2 =>
    dsimp only at h ⊢
    cases hop : op.isMul
    · rw [hop] at h
      cases h1 : isSecretReg m rs1 <;> cases h2 : isSecretReg m rs2
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hPc, hReg rs1 h1, hReg rs2 h2]
      all_goals (rw [h1, h2] at h; cases h)
    · simp only [↓reduceIte]; rw [hPc]
  | divu _ rs1 rs2 | remu _ rs1 rs2 =>
    dsimp only at h ⊢
    cases h1 : isSecretReg m rs1 <;> cases h2 : isSecretReg m rs2
    · rw [hPc, hReg rs1 h1, hReg rs2 h2]
    · rw [h1, h2] at h; cases h
    · rw [h1, h2] at h; cases h
    · rw [h1, h2] at h; cases h
  | sfenceVma _ _ | fence | sret => dsimp only at h; cases h
  | base b =>
    cases b with
    | jalr _ rs1 _ =>
      dsimp only at h ⊢
      cases h1 : isSecretReg m rs1
      · rw [hPc, hReg rs1 h1]
      · rw [h1] at h; cases h
    | beq rs1 rs2 _ | bne rs1 rs2 _ | blt rs1 rs2 _ | bge rs1 rs2 _ | bltu rs1 rs2 _ | bgeu rs1 rs2 _ =>
      dsimp only at h ⊢
      cases h1 : isSecretReg m rs1 <;> cases h2 : isSecretReg m rs2
      · rw [hPc, hReg rs1 h1, hReg rs2 h2]
      · rw [h1, h2] at h; cases h
      · rw [h1, h2] at h; cases h
      · rw [h1, h2] at h; cases h
    | lb _ rs1 _ | lbu _ rs1 _ | lh _ rs1 _ | lhu _ rs1 _ | lw _ rs1 _ | lwu _ rs1 _ | ld _ rs1 _
    | sb rs1 _ _ | sh rs1 _ _ | sw rs1 _ _ | sd rs1 _ _ =>
      dsimp only at h ⊢
      cases h1 : isSecretReg m rs1
      · rw [hPc, hReg rs1 h1]
      · rw [h1] at h; cases h
    | lui _ _ | auipc _ _ | jal _ _
    | addi _ _ _ | slti _ _ _ | sltiu _ _ _ | xori _ _ _ | ori _ _ _ | andi _ _ _
    | slli _ _ _ | srli _ _ _ | srai _ _ _
    | add _ _ _ | sub _ _ _ | sll _ _ _ | slt _ _ _ | sltu _ _ _ | xor _ _ _
    | srl _ _ _ | sra _ _ _ | or _ _ _ | and _ _ _ =>
      dsimp only; rw [hPc]
    | csrrw _ _ _ | csrrs _ _ _ | csrrc _ _ _
    | csrrwi _ _ _ | csrrsi _ _ _ | csrrci _ _ _
    | ecall | ebreak | wfi | mret | illegal _ =>
      dsimp only at h; cases h

private theorem readReg3_writeReg3 (st : Stage3State) (rd r : BitVec 5) (v : BitVec 64) :
    readReg3 (writeReg3 st rd v) r =
      if r == 0#5 then 0#64
      else if r == rd then v
      else readReg3 st r := by
  unfold readReg3 writeReg3
  by_cases hr0 : r = 0#5
  · subst hr0; simp
  · have hr0b : (r == 0#5) = false := beq_false_of_ne hr0
    by_cases hrd0 : rd = 0#5
    · subst hrd0; simp [hr0b]
    · have hrd0b : (rd == 0#5) = false := beq_false_of_ne hrd0
      simp [hr0b, hrd0b]

private theorem regLowEquiv_writeReg3_pub {m : TaintMask} {st1 st2 : Stage3State}
    (hLow : RegLowEquiv m st1 st2) (rd : BitVec 5) (v1 v2 : BitVec 64)
    (t : Bool) (hPub : t = false → v1 = v2) (nextPc : BitVec 64) :
    RegLowEquiv (setRegTaint m rd t)
      { writeReg3 { st1 with mcycle := st1.mcycle + 1 } rd v1 with pc := nextPc }
      { writeReg3 { st2 with mcycle := st2.mcycle + 1 } rd v2 with pc := nextPc } := by
  refine ⟨rfl, by simp [writeReg3, hLow.2.1]; split <;> rfl,
          by simp [writeReg3, hLow.2.2.1]; split <;> rfl,
          by simp [writeReg3, hLow.2.2.2.1]; split <;> rfl,
          by simp [writeReg3, hLow.2.2.2.2.1]; split <;> rfl, ?_⟩
  intro r hr
  rw [isSecretReg_setRegTaint] at hr
  have h1 : readReg3 { writeReg3 { st1 with mcycle := st1.mcycle + 1 } rd v1 with pc := nextPc } r =
            readReg3 (writeReg3 st1 rd v1) r := by
    unfold readReg3 writeReg3; by_cases h : rd == 0#5 <;> simp [h]
  have h2 : readReg3 { writeReg3 { st2 with mcycle := st2.mcycle + 1 } rd v2 with pc := nextPc } r =
            readReg3 (writeReg3 st2 rd v2) r := by
    unfold readReg3 writeReg3; by_cases h : rd == 0#5 <;> simp [h]
  rw [h1, h2, readReg3_writeReg3, readReg3_writeReg3]
  by_cases hr0 : (r == 0#5) = true
  · simp [hr0]
  · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    by_cases hrrd : (r == rd) = true
    · simp only [hrrd, ↓reduceIte] at hr ⊢
      exact hPub hr
    · simp only [hrrd, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      exact hLow.2.2.2.2.2 r hr

/-- Equality of all 9 Stage-3 PMP configuration/address CSRs (`pmpcfg0`, `pmpaddr0..7`). -/
def PmpRegsEq (st1 st2 : Stage3State) : Prop :=
  st1.pmpcfg0  = st2.pmpcfg0 ∧
  st1.pmpaddr0 = st2.pmpaddr0 ∧
  st1.pmpaddr1 = st2.pmpaddr1 ∧
  st1.pmpaddr2 = st2.pmpaddr2 ∧
  st1.pmpaddr3 = st2.pmpaddr3 ∧
  st1.pmpaddr4 = st2.pmpaddr4 ∧
  st1.pmpaddr5 = st2.pmpaddr5 ∧
  st1.pmpaddr6 = st2.pmpaddr6 ∧
  st1.pmpaddr7 = st2.pmpaddr7

theorem pmpRegsEq_refl (st : Stage3State) : PmpRegsEq st st :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pmpRegsEq_trans {a b c : Stage3State} (h1 : PmpRegsEq a b) (h2 : PmpRegsEq b c) :
    PmpRegsEq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2.2⟩

theorem pmpAllow8_of_pmpRegsEq {st1 st2 : Stage3State} (hEq : PmpRegsEq st1 st2)
    (priv : BitVec 2) (a : BitVec 64) (acc : BitVec 8) :
    pmpAllow8 st1 priv a acc = pmpAllow8 st2 priv a acc := by
  rcases hEq with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  unfold pmpAllow8
  rw [hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]

theorem stage3PmpActive_of_pmpRegsEq {st1 st2 : Stage3State} (hEq : PmpRegsEq st1 st2)
    (hAct : stage3PmpActive st2) : stage3PmpActive st1 :=
  ⟨hEq.1.trans hAct.1, hEq.2.1.trans hAct.2.1, hEq.2.2.1.trans hAct.2.2.1,
   hEq.2.2.2.1.trans hAct.2.2.2.1, hEq.2.2.2.2.1.trans hAct.2.2.2.2.1,
   hEq.2.2.2.2.2.1.trans hAct.2.2.2.2.2.1, hEq.2.2.2.2.2.2.1.trans hAct.2.2.2.2.2.2.1,
   hEq.2.2.2.2.2.2.2.1.trans hAct.2.2.2.2.2.2.2.1, hEq.2.2.2.2.2.2.2.2.trans hAct.2.2.2.2.2.2.2.2⟩

/-- Abstract M-mode ROM PMP readiness predicate covering unlocked PMP (`pmpcfg0 = 0`),
    locked Stage-1 PMP (`STAGE1_PMPCFG0`), and live 7-entry locked Stage-3 PMP
    (`stage3PmpActive` with `STAGE3_PMPCFG0 = 0x0099_9B9D_9B9D_1818` and arbitrary `satp` —
    either Bare or active 3-level Sv39!). Requires M-mode execute permission across M-mode ROM
    (`0x8000_0000..0x8000_0FFF`), M-mode read permission across DRAM, and that every PMP entry is
    off or NAPOT, so that no aligned 8-byte read is split between two entries. -/
def CtMModePmpReady (st : Stage3State) : Prop :=
  (∀ a : BitVec 64, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true) ∧
  (∀ a : BitVec 64, inDram a = true → pmpAllow8 st PRIV_M a PMP_R = true) ∧
  PmpNapotOnly st.pmpcfg0

theorem ctMModePmpReady_of_pmpRegsEq {st1 st2 : Stage3State} (hEq : PmpRegsEq st1 st2)
    (h : CtMModePmpReady st2) : CtMModePmpReady st1 :=
  ⟨fun a ha => (pmpAllow8_of_pmpRegsEq hEq PRIV_M a PMP_X).trans (h.1 a ha),
   fun a ha => (pmpAllow8_of_pmpRegsEq hEq PRIV_M a PMP_R).trans (h.2.1 a ha),
   hEq.1 ▸ h.2.2⟩

/-- Unlocked reset PMP (`pmpcfg0 = 0`) satisfies `CtMModePmpReady`. -/
theorem ctMModePmpReady_of_pmpOff (st : Stage3State) (hOff : st.pmpcfg0 = 0#64) :
    CtMModePmpReady st :=
  ⟨fun a _ => by unfold pmpAllow8 pmpAllow8Raw; simp [hOff, pmpEntryMatch, PRIV_M],
   fun a _ => by unfold pmpAllow8 pmpAllow8Raw; simp [hOff, pmpEntryMatch, PRIV_M],
   by rw [hOff]; unfold PmpNapotOnly; decide⟩

/-- Locked Stage-1 4-entry PMP (`STAGE1_PMPCFG0 = 0x9B9D_1818`, `STAGE1_PMPADDR0`) satisfies
    `CtMModePmpReady` for ANY `satp` (Bare or active Sv39). -/
theorem ctMModePmpReady_of_stage1Pmp (st : Stage3State)
    (hCfg : st.pmpcfg0 = STAGE1_PMPCFG0) (hA0 : st.pmpaddr0 = STAGE1_PMPADDR0) :
    CtMModePmpReady st := by
  refine ⟨?_, ?_, by rw [hCfg]; unfold PmpNapotOnly; decide⟩
  · intro a ha
    unfold pmpAllow8 pmpAllow8Raw
    rw [hCfg, hA0]
    dsimp only
    have hm0 : pmpEntryMatch (STAGE1_PMPCFG0.extractLsb' 0 8) 0#64 STAGE1_PMPADDR0 a = inMModeRom a := by
      change napotMatch STAGE1_PMPADDR0 a = inMModeRom a
      exact stage1_napot0_iff a
    rw [hm0, ha]; simp only [ite_true]; decide
  · intro a _
    unfold pmpAllow8 pmpAllow8Raw
    rw [hCfg]
    dsimp only
    have hc0 : pmpCheckCfg PRIV_M (STAGE1_PMPCFG0.extractLsb' 0 8) PMP_R = true := by decide
    have hc1 : pmpCheckCfg PRIV_M (STAGE1_PMPCFG0.extractLsb' 8 8) PMP_R = true := by decide
    have hc2 : pmpCheckCfg PRIV_M (STAGE1_PMPCFG0.extractLsb' 16 8) PMP_R = true := by decide
    have hc3 : pmpCheckCfg PRIV_M (STAGE1_PMPCFG0.extractLsb' 24 8) PMP_R = true := by decide
    have hm4 : STAGE1_PMPCFG0.extractLsb' 32 8 = 0#8 := by decide
    have hm5 : STAGE1_PMPCFG0.extractLsb' 40 8 = 0#8 := by decide
    have hm6 : STAGE1_PMPCFG0.extractLsb' 48 8 = 0#8 := by decide
    have hm7 : STAGE1_PMPCFG0.extractLsb' 56 8 = 0#8 := by decide
    rw [hc0, hc1, hc2, hc3, hm4, hm5, hm6, hm7]
    simp [pmpEntryMatch, PRIV_M]

/-- Active 7-entry locked Stage-3 PMP (`stage3PmpActive`: `STAGE3_PMPCFG0 = 0x0099_9B9D_9B9D_1818`
    and `STAGE3_PMPADDR0..7`, with `pmp2..pmp6` hardware-locked `L = 1`) satisfies `CtMModePmpReady`
    for ANY `st.satp` (Bare OR live 3-level Sv39!). -/
theorem ctMModePmpReady_of_stage3PmpActive (st : Stage3State) (hPmp : stage3PmpActive st) :
    CtMModePmpReady st := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  refine ⟨?_, ?_, by rw [hcfg]; unfold PmpNapotOnly; decide⟩
  · intro a ha
    unfold pmpAllow8 pmpAllow8Raw
    rw [hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
    dsimp only
    have hm0 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 0 8) 0#64 STAGE3_PMPADDR0 a = inMModeRom a := by
      change napotMatch STAGE1_PMPADDR0 a = inMModeRom a
      exact stage1_napot0_iff a
    rw [hm0, ha]; simp only [ite_true]; decide
  · intro a _
    unfold pmpAllow8 pmpAllow8Raw
    rw [hcfg]
    dsimp only
    have hc0 : pmpCheckCfg PRIV_M (STAGE3_PMPCFG0.extractLsb' 0 8) PMP_R = true := by decide
    have hc1 : pmpCheckCfg PRIV_M (STAGE3_PMPCFG0.extractLsb' 8 8) PMP_R = true := by decide
    have hc2 : pmpCheckCfg PRIV_M (STAGE3_PMPCFG0.extractLsb' 16 8) PMP_R = true := by decide
    have hc3 : pmpCheckCfg PRIV_M (STAGE3_PMPCFG0.extractLsb' 24 8) PMP_R = true := by decide
    have hc4 : pmpCheckCfg PRIV_M (STAGE3_PMPCFG0.extractLsb' 32 8) PMP_R = true := by decide
    have hc5 : pmpCheckCfg PRIV_M (STAGE3_PMPCFG0.extractLsb' 40 8) PMP_R = true := by decide
    have hc6 : pmpCheckCfg PRIV_M (STAGE3_PMPCFG0.extractLsb' 48 8) PMP_R = true := by decide
    have hm7 : STAGE3_PMPCFG0.extractLsb' 56 8 = 0#8 := by decide
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hm7]
    simp [pmpEntryMatch, PRIV_M]

theorem stepStage3_fetch_mmode_pmpAllow (st : Stage3State)
    (hPriv : st.privMode = PRIV_M) (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmpAllow : ∀ a : BitVec 64, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true) :
    bumpWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } ∧
    translateStage3 { st with mcycle := st.mcycle + 1 } st.pc 4 .exec = .ok st.pc ∧
    inDramRange st.pc 4 = true := by
  have hbump : bumpWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } := by
    unfold bumpWalk; simp [hPriv]
  have hpmpK : ∀ k < 4, pmpAllow8 { st with mcycle := st.mcycle + 1 } PRIV_M (st.pc + BitVec.ofNat 64 k) PMP_X = true := fun k hk => by
    have hk_nat : (st.pc + BitVec.ofNat 64 k).toNat = st.pc.toNat + k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hRom : inMModeRom (st.pc + BitVec.ofNat 64 k) = true := by
      unfold inMModeRom
      simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, hk_nat]
      omega
    exact hPmpAllow (st.pc + BitVec.ofNat 64 k) hRom
  have hpmp4 : pmpAllow8Range { st with mcycle := st.mcycle + 1 } PRIV_M st.pc 4 PMP_X = true := by
    unfold pmpAllow8Range
    have h0 := hpmpK 0 (by omega); simp only [BitVec.add_zero] at h0
    simp only [h0, hpmpK 1 (by omega), hpmpK 2 (by omega), hpmpK 3 (by omega), Bool.and_self]
  have htrans : translateStage3 { st with mcycle := st.mcycle + 1 } st.pc 4 .exec = .ok st.pc := by
    cases st with
    | mk pc regs mem pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 mstatus mtvec mepc mcause mtval satp mcycle mmuWalks privMode uartTx halted trapped =>
      simp only at hPriv hpmp4
      subst hPriv
      change (if pmpAllow8Range _ PRIV_M pc 4 PMP_X then TransResult.ok pc else TransResult.accessFault) = _
      rw [hpmp4]; rfl
  have hdram : inDramRange st.pc 4 = true := by
    have hb : ∀ k < 4, inDram (st.pc + BitVec.ofNat 64 k) = true := fun k hk => by
      unfold inDram DRAM_BASE RESET_PC DRAM_SIZE
      simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def,
                 BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    unfold inDramRange
    have h0 := hb 0 (by omega); simp only [BitVec.add_zero] at h0
    simp only [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), Bool.and_self]
  exact ⟨hbump, htrans, hdram⟩

theorem stepStage3_fetch_mmode_pmpOff (st : Stage3State)
    (hPriv : st.privMode = PRIV_M) (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : st.pmpcfg0 = 0#64) :
    bumpWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } ∧
    translateStage3 { st with mcycle := st.mcycle + 1 } st.pc 4 .exec = .ok st.pc ∧
    inDramRange st.pc 4 = true :=
  stepStage3_fetch_mmode_pmpAllow st hPriv hLo hHi fun a _ => by
    unfold pmpAllow8 pmpAllow8Raw; simp [hPmp, pmpEntryMatch, PRIV_M]

def evalCtAluStep (st : Stage3State) (ins : Stage3Instr) : Option (BitVec 5 × BitVec 64) :=
  match ins with
  | .mul rd rs1 rs2 => some (rd, readReg3 st rs1 * readReg3 st rs2)
  | .mulhu rd rs1 rs2 => some (rd, BitVec.ofNat 64 (((readReg3 st rs1).toNat * (readReg3 st rs2).toNat) >>> 64))
  | .mulDiv op rd rs1 rs2 => if op.isMul then some (rd, op.eval (readReg3 st rs1) (readReg3 st rs2)) else none
  | .addiw rd rs1 imm12 => some (rd, ((readReg3 st rs1).extractLsb' 0 32 + imm12.signExtend 32).signExtend 64)
  | .slliw rd rs1 shamt => some (rd, ((readReg3 st rs1).extractLsb' 0 32 <<< shamt.toNat).signExtend 64)
  | .srliw rd rs1 shamt => some (rd, ((readReg3 st rs1).extractLsb' 0 32 >>> shamt.toNat).signExtend 64)
  | .sraiw rd rs1 shamt => some (rd, (BitVec.sshiftRight ((readReg3 st rs1).extractLsb' 0 32) shamt.toNat).signExtend 64)
  | .addw rd rs1 rs2 => some (rd, ((readReg3 st rs1).extractLsb' 0 32 + (readReg3 st rs2).extractLsb' 0 32).signExtend 64)
  | .subw rd rs1 rs2 => some (rd, ((readReg3 st rs1).extractLsb' 0 32 - (readReg3 st rs2).extractLsb' 0 32).signExtend 64)
  | .sllw rd rs1 rs2 => some (rd, ((readReg3 st rs1).extractLsb' 0 32 <<< ((readReg3 st rs2).extractLsb' 0 5).toNat).signExtend 64)
  | .srlw rd rs1 rs2 => some (rd, ((readReg3 st rs1).extractLsb' 0 32 >>> ((readReg3 st rs2).extractLsb' 0 5).toNat).signExtend 64)
  | .sraw rd rs1 rs2 => some (rd, (BitVec.sshiftRight ((readReg3 st rs1).extractLsb' 0 32) ((readReg3 st rs2).extractLsb' 0 5).toNat).signExtend 64)
  | .base (.lui rd imm20) => some (rd, (imm20 ++ 0#12).signExtend 64)
  | .base (.auipc rd imm20) => some (rd, st.pc + (imm20 ++ 0#12).signExtend 64)
  | .base (.addi rd rs1 imm12) => some (rd, readReg3 st rs1 + imm12.signExtend 64)
  | .base (.slti rd rs1 imm12) => some (rd, if BitVec.slt (readReg3 st rs1) (imm12.signExtend 64) then 1#64 else 0#64)
  | .base (.sltiu rd rs1 imm12) => some (rd, if BitVec.ult (readReg3 st rs1) (imm12.signExtend 64) then 1#64 else 0#64)
  | .base (.xori rd rs1 imm12) => some (rd, readReg3 st rs1 ^^^ imm12.signExtend 64)
  | .base (.ori rd rs1 imm12) => some (rd, readReg3 st rs1 ||| imm12.signExtend 64)
  | .base (.andi rd rs1 imm12) => some (rd, readReg3 st rs1 &&& imm12.signExtend 64)
  | .base (.slli rd rs1 shamt) => some (rd, readReg3 st rs1 <<< shamt.toNat)
  | .base (.srli rd rs1 shamt) => some (rd, readReg3 st rs1 >>> shamt.toNat)
  | .base (.srai rd rs1 shamt) => some (rd, BitVec.sshiftRight (readReg3 st rs1) shamt.toNat)
  | .base (.add rd rs1 rs2) => some (rd, readReg3 st rs1 + readReg3 st rs2)
  | .base (.sub rd rs1 rs2) => some (rd, readReg3 st rs1 - readReg3 st rs2)
  | .base (.sll rd rs1 rs2) => some (rd, readReg3 st rs1 <<< ((readReg3 st rs2).extractLsb' 0 6).toNat)
  | .base (.slt rd rs1 rs2) => some (rd, if BitVec.slt (readReg3 st rs1) (readReg3 st rs2) then 1#64 else 0#64)
  | .base (.sltu rd rs1 rs2) => some (rd, if BitVec.ult (readReg3 st rs1) (readReg3 st rs2) then 1#64 else 0#64)
  | .base (.xor rd rs1 rs2) => some (rd, readReg3 st rs1 ^^^ readReg3 st rs2)
  | .base (.srl rd rs1 rs2) => some (rd, readReg3 st rs1 >>> ((readReg3 st rs2).extractLsb' 0 6).toNat)
  | .base (.sra rd rs1 rs2) => some (rd, BitVec.sshiftRight (readReg3 st rs1) ((readReg3 st rs2).extractLsb' 0 6).toNat)
  | .base (.or rd rs1 rs2) => some (rd, readReg3 st rs1 ||| readReg3 st rs2)
  | .base (.and rd rs1 rs2) => some (rd, readReg3 st rs1 &&& readReg3 st rs2)
  | _ => none

private theorem ite_false_eq {α : Sort u} {b : Bool} {a c : α} (h : b = false) :
    (if b = true then a else c) = c := by rw [h]; rfl

private theorem ite_not_true_eq {α : Sort u} {b : Bool} {a c : α} (h : b = true) :
    (if (!b) = true then a else c) = c := by rw [h]; rfl

/-- One instruction at a time: the goal of each case names only this predicate. -/
private def AluOk (st stf : Stage3State) (w : BitVec 32) (ins : Stage3Instr) : Prop :=
  ∀ rd v, evalCtAluStep stf ins = some (rd, v) →
    s3ExecBody st stf w ins = { writeReg3 stf rd v with pc := st.pc + 4#64 }

private theorem aluOk_some {st stf : Stage3State} {w : BitVec 32} {ins : Stage3Instr} (rd : BitVec 5) (v : BitVec 64)
    (h : evalCtAluStep stf ins = some (rd, v))
    (k : s3ExecBody st stf w ins = { writeReg3 stf rd v with pc := st.pc + 4#64 }) : AluOk st stf w ins := by
  intro rd' v' h'
  cases h.symm.trans h'; exact k

private theorem aluOk_none {st stf : Stage3State} {w : BitVec 32} {ins : Stage3Instr}
    (h : evalCtAluStep stf ins = none) : AluOk st stf w ins := by
  intro _ _ h'; rw [h] at h'; cases h'

private theorem aluOk (st stf : Stage3State) (hPc : stf.pc = st.pc) (w : BitVec 32) (ins : Stage3Instr) :
    AluOk st stf w ins := by
  cases ins with
  | base b =>
    cases b <;> first
      | exact aluOk_none rfl
      | exact aluOk_some _ _ rfl rfl
      | exact aluOk_some _ _ (congrArg (fun p => some (_, p + _)) hPc) rfl
  | mulDiv op _ _ _ =>
    intro rd v h
    dsimp only [evalCtAluStep] at h
    cases hop : op.isMul <;> rw [hop] at h <;> cases h
    rfl
  | _ => first | exact aluOk_none rfl | exact aluOk_some _ _ rfl rfl

theorem stepStage3_eq_of_evalCtAluStep_pmpAllow (st : Stage3State) (w : BitVec 32)
    (rd : BitVec 5) (v : BitVec 64)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (_hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmpAllow : ∀ a : BitVec 64, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true)
    (hW : readU32 st.mem st.pc = w)
    (hEval : evalCtAluStep st (decodeStage3 w) = some (rd, v)) :
    stepStage3 st = { writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 } :=
  have ⟨hb, ht, hd⟩ := stepStage3_fetch_mmode_pmpAllow st hPriv hLo hHi hPmpAllow
  (stepStage3_eq_execBody st _ _ w hH hb ht hd hW).trans
    (aluOk st { st with mcycle := st.mcycle + 1 } rfl w (decodeStage3 w) rd v hEval)

theorem stepStage3_eq_of_evalCtAluStep (st : Stage3State) (w : BitVec 32)
    (rd : BitVec 5) (v : BitVec 64)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : st.pmpcfg0 = 0#64) (hW : readU32 st.mem st.pc = w)
    (hEval : evalCtAluStep st (decodeStage3 w) = some (rd, v)) :
    stepStage3 st = { writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 } :=
  stepStage3_eq_of_evalCtAluStep_pmpAllow st w rd v hPriv hH hT hLo hHi
    (fun a _ => by unfold pmpAllow8 pmpAllow8Raw; simp [hPmp, pmpEntryMatch, PRIV_M]) hW hEval

private theorem evalCtAluStep_ct_pair (m m' : TaintMask) (w : BitVec 32)
    (st1 st2 : Stage3State) (hLow : RegLowEquiv m st1 st2)
    (hAlu : isStraightLineCtAlu w = true) (hCt : checkInstrCt m w = some m') :
    ∃ rd v1 v2 t,
      m' = setRegTaint m rd t ∧
      evalCtAluStep st1 (decodeStage3 w) = some (rd, v1) ∧
      evalCtAluStep st2 (decodeStage3 w) = some (rd, v2) ∧
      (t = false → v1 = v2) := by
  have hPc : st1.pc = st2.pc := hLow.1
  have hReg : ∀ r : BitVec 5, isSecretReg m r = false → readReg3 st1 r = readReg3 st2 r := hLow.2.2.2.2.2
  clear hLow
  unfold checkInstrCt at hCt
  unfold isStraightLineCtAlu at hAlu
  generalize decodeStage3 w = ins at hCt hAlu ⊢
  clear w
  unfold evalCtAluStep
  cases ins with
  | mul rd rs1 rs2 | mulhu rd rs1 rs2
  | addw rd rs1 rs2 | subw rd rs1 rs2 | sllw rd rs1 rs2 | srlw rd rs1 rs2 | sraw rd rs1 rs2 =>
    dsimp only at hCt ⊢
    cases hCt
    refine ⟨rd, _, _, isSecretReg m rs1 || isSecretReg m rs2, rfl, rfl, rfl, fun h => ?_⟩
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
    rw [hReg rs1 h1, hReg rs2 h2]
  | addiw rd rs1 _ | slliw rd rs1 _ | srliw rd rs1 _ | sraiw rd rs1 _ =>
    dsimp only at hCt ⊢
    cases hCt
    refine ⟨rd, _, _, isSecretReg m rs1, rfl, rfl, rfl, fun h => ?_⟩
    rw [hReg rs1 h]
  | mulDiv op rd rs1 rs2 =>
    dsimp only at hCt hAlu ⊢
    rw [hAlu] at hCt ⊢
    cases hCt
    refine ⟨rd, _, _, isSecretReg m rs1 || isSecretReg m rs2, rfl, rfl, rfl, fun h => ?_⟩
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
    rw [hReg rs1 h1, hReg rs2 h2]
  | divu _ _ _ | remu _ _ _ | sfenceVma _ _ | fence | sret =>
    dsimp only at hAlu; cases hAlu
  | base b =>
    cases b with
    | lui rd _ =>
      dsimp only at hCt ⊢; cases hCt
      exact ⟨rd, _, _, false, rfl, rfl, rfl, fun _ => rfl⟩
    | auipc rd _ =>
      dsimp only at hCt ⊢; cases hCt
      exact ⟨rd, _, _, false, rfl, rfl, rfl, fun _ => by rw [hPc]⟩
    | addi rd rs1 _ | slti rd rs1 _ | sltiu rd rs1 _ | xori rd rs1 _ | ori rd rs1 _ | andi rd rs1 _
    | slli rd rs1 _ | srli rd rs1 _ | srai rd rs1 _ =>
      dsimp only at hCt ⊢; cases hCt
      refine ⟨rd, _, _, isSecretReg m rs1, rfl, rfl, rfl, fun h => ?_⟩
      rw [hReg rs1 h]
    | add rd rs1 rs2 | sub rd rs1 rs2 | sll rd rs1 rs2 | slt rd rs1 rs2 | sltu rd rs1 rs2
    | xor rd rs1 rs2 | srl rd rs1 rs2 | sra rd rs1 rs2 | or rd rs1 rs2 | and rd rs1 rs2 =>
      dsimp only at hCt ⊢; cases hCt
      refine ⟨rd, _, _, isSecretReg m rs1 || isSecretReg m rs2, rfl, rfl, rfl, fun h => ?_⟩
      have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
      rw [hReg rs1 h1, hReg rs2 h2]
    | _ => dsimp only at hAlu; cases hAlu

/-- **Generalized Single-Step Taint-Preservation Theorem (`checkInstrCt_step_alu_sound_pmp`):**
    Executing any straight-line constant-time ALU/M-ext/W-ext word `w` in M-mode ROM under
    ANY `CtMModePmpReady` configuration (including unlocked PMP, Stage-1 locked PMP, and
    7-entry locked Stage-3 `stage3PmpActive` with Bare or live Sv39 `satp`) preserves
    `RegLowEquiv m'`, all 9 PMP CSRs (`PmpRegsEq`), `mem`, and advances `pc` identically by `+4`. -/
theorem checkInstrCt_step_alu_sound_pmp (m m' : TaintMask) (w : BitVec 32)
    (st1 st2 : Stage3State)
    (hLow : RegLowEquiv m st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 ≤ 0x80001000)
    (hPmp1 : CtMModePmpReady st1) (hPmp2 : CtMModePmpReady st2)
    (hW1 : readU32 st1.mem st1.pc = w) (hW2 : readU32 st2.mem st2.pc = w)
    (hAlu : isStraightLineCtAlu w = true)
    (hCt : checkInstrCt m w = some m') :
    stepCtEvent st1 w = stepCtEvent st2 w ∧
    RegLowEquiv m' (stepStage3 st1) (stepStage3 st2) ∧
    (stepStage3 st1).pc = st1.pc + 4#64 ∧
    (stepStage3 st1).mem = st1.mem ∧ (stepStage3 st2).mem = st2.mem ∧
    PmpRegsEq (stepStage3 st1) st1 ∧ PmpRegsEq (stepStage3 st2) st2 ∧
    (stepStage3 st1).privMode = PRIV_M ∧ (stepStage3 st1).halted = false ∧ (stepStage3 st1).trapped = false := by
  have hEv := checkInstrCt_event_sound m m' w hCt st1 st2 hLow
  rcases evalCtAluStep_ct_pair m m' w st1 st2 hLow hAlu hCt with ⟨rd, v1, v2, t, hm', he1, he2, hPub⟩
  subst hm'
  have hPriv2 : st2.privMode = PRIV_M := hLow.2.2.1.symm.trans hPriv
  have hH2 : st2.halted = false := hLow.2.2.2.1.symm.trans hH
  have hT2 : st2.trapped = false := hLow.2.2.2.2.1.symm.trans hT
  have hLo2 : 0x80000000 ≤ st2.pc.toNat := by rw [← hLow.1]; exact hLo
  have hHi2 : st2.pc.toNat + 4 ≤ 0x80001000 := by rw [← hLow.1]; exact hHi
  have hs1 := stepStage3_eq_of_evalCtAluStep_pmpAllow st1 w rd v1 hPriv hH hT hLo hHi hPmp1.1 hW1 he1
  have hs2 := stepStage3_eq_of_evalCtAluStep_pmpAllow st2 w rd v2 hPriv2 hH2 hT2 hLo2 hHi2 hPmp2.1 hW2 he2
  rw [hs1, hs2]
  have hpcEq : st2.pc + 4#64 = st1.pc + 4#64 := by rw [hLow.1]
  have hWriteMeta : ∀ (st : Stage3State) (v : BitVec 64),
      ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).mem = st.mem ∧
      PmpRegsEq ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }) st ∧
      ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).privMode = st.privMode ∧
      ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).halted = st.halted ∧
      ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).trapped = st.trapped := by
    intro st v; unfold writeReg3 PmpRegsEq; by_cases h : rd == 0#5 <;> simp [h]
  refine ⟨hEv, ?_, rfl, (hWriteMeta st1 v1).1, (hWriteMeta st2 v2).1,
          (hWriteMeta st1 v1).2.1, (hWriteMeta st2 v2).2.1,
          (hWriteMeta st1 v1).2.2.1.trans hPriv, (hWriteMeta st1 v1).2.2.2.1.trans hH,
          (hWriteMeta st1 v1).2.2.2.2.trans hT⟩
  rw [hpcEq]
  exact regLowEquiv_writeReg3_pub hLow rd v1 v2 t hPub (st1.pc + 4#64)

/-- **Single-Step Taint-Preservation Theorem (`checkInstrCt_step_alu_sound`):**
    Executing any straight-line constant-time ALU/M-ext/W-ext word `w` in M-mode ROM preserves
    `RegLowEquiv m'`, `pmpcfg0 = 0`, `mem`, and advances `pc` identically by `+4`. -/
theorem checkInstrCt_step_alu_sound (m m' : TaintMask) (w : BitVec 32)
    (st1 st2 : Stage3State)
    (hLow : RegLowEquiv m st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 ≤ 0x80001000)
    (hPmp1 : st1.pmpcfg0 = 0#64) (hPmp2 : st2.pmpcfg0 = 0#64)
    (hW1 : readU32 st1.mem st1.pc = w) (hW2 : readU32 st2.mem st2.pc = w)
    (hAlu : isStraightLineCtAlu w = true)
    (hCt : checkInstrCt m w = some m') :
    stepCtEvent st1 w = stepCtEvent st2 w ∧
    RegLowEquiv m' (stepStage3 st1) (stepStage3 st2) ∧
    (stepStage3 st1).pc = st1.pc + 4#64 ∧
    (stepStage3 st1).mem = st1.mem ∧ (stepStage3 st2).mem = st2.mem ∧
    (stepStage3 st1).pmpcfg0 = 0#64 ∧ (stepStage3 st2).pmpcfg0 = 0#64 ∧
    (stepStage3 st1).privMode = PRIV_M ∧ (stepStage3 st1).halted = false ∧ (stepStage3 st1).trapped = false := by
  have h := checkInstrCt_step_alu_sound_pmp m m' w st1 st2 hLow hPriv hH hT hLo hHi
    (ctMModePmpReady_of_pmpOff st1 hPmp1) (ctMModePmpReady_of_pmpOff st2 hPmp2) hW1 hW2 hAlu hCt
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
         h.2.2.2.2.2.1.1.trans hPmp1, h.2.2.2.2.2.2.1.1.trans hPmp2,
         h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- Contiguous code placement predicate (local to `ConstTime` so zero `PhysProofOS` imports needed). -/
def ctCodeAt (mem : BitVec 64 → BitVec 8) (base : BitVec 64) (words : List (BitVec 32)) : Prop :=
  ∀ (i : Nat) (w : BitVec 32), words[i]? = some w →
    readU32 mem (base + BitVec.ofNat 64 (4 * i)) = w

theorem checkBlockCt_cons_step {w : BitVec 32} {rest : List (BitVec 32)} {m m' : TaintMask}
    (hStep : isStraightLineCtStep w = true) (h : checkBlockCt (w :: rest) m = some m') :
    ∃ m1, checkInstrCt m w = some m1 ∧ checkBlockCt rest m1 = some m' := by
  cases rest with
  | nil => exact ⟨m', h, rfl⟩
  | cons w2 ws =>
    simp only [checkBlockCt, hStep, ↓reduceIte] at h
    cases hc : checkInstrCt m w with
    | none => rw [hc] at h; cases h
    | some m1 => rw [hc] at h; exact ⟨m1, rfl, h⟩

/-- Composition helper for `checkBlockCt` across non-control-flow chunks. -/
theorem checkBlockCt_append_step {xs ys : List (BitVec 32)} {m0 m1 m2 : TaintMask}
    (hxs : xs.all isStraightLineCtStep = true)
    (hx : checkBlockCt xs m0 = some m1) (hy : checkBlockCt ys m1 = some m2) :
    checkBlockCt (xs ++ ys) m0 = some m2 := by
  induction xs generalizing m0 with
  | nil =>
    unfold checkBlockCt at hx; cases hx; exact hy
  | cons w rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hxs
    rcases checkBlockCt_cons_step hxs.1 hx with ⟨ma, hw, hrest⟩
    cases htail : rest ++ ys with
    | nil =>
      have ⟨hr, hy0⟩ := List.append_eq_nil_iff.mp htail
      subst hr hy0
      unfold checkBlockCt at hrest hy
      cases hrest; cases hy
      exact hw
    | cons w2 ws =>
      simp only [List.cons_append, htail, checkBlockCt, hxs.1, ↓reduceIte, hw]
      rw [← htail]
      exact ih hxs.2 hrest

theorem collectCtTrace_add (a b : Nat) (st : Stage3State) :
    collectCtTrace (a + b) st = collectCtTrace a st ++ collectCtTrace b (runStage3 a st) := by
  induction a generalizing st with
  | zero => simp [collectCtTrace, runStage3]
  | succ k ih =>
    simp only [Nat.succ_add, collectCtTrace, runStage3, List.cons_append]
    rw [ih (stepStage3 st)]

theorem runStage3_add (a b : Nat) (st : Stage3State) :
    runStage3 (a + b) st = runStage3 b (runStage3 a st) := by
  induction a generalizing st with
  | zero => simp [runStage3]
  | succ k ih => simp only [Nat.succ_add, runStage3]; exact ih (stepStage3 st)

/-- **Generalized Multi-Cycle Trace Equivalence Theorem (`checkBlockCt_trace_sound_pmp`):**
    Holds under ANY `CtMModePmpReady` configuration (including unlocked PMP, Stage-1 locked PMP,
    and active 7-entry locked Stage-3 PMP `stage3PmpActive` with arbitrary `satp`). -/
theorem checkBlockCt_trace_sound_pmp (ws : List (BitVec 32)) :
    ∀ (m m' : TaintMask) (st1 st2 : Stage3State),
      RegLowEquiv m st1 st2 →
      st1.privMode = PRIV_M → st1.halted = false → st1.trapped = false →
      0x80000000 ≤ st1.pc.toNat → st1.pc.toNat + 4 * ws.length ≤ 0x80001000 →
      CtMModePmpReady st1 → CtMModePmpReady st2 →
      ctCodeAt st1.mem st1.pc ws → ctCodeAt st2.mem st2.pc ws →
      ws.all isStraightLineCtAlu = true →
      checkBlockCt ws m = some m' →
      collectCtTrace ws.length st1 = collectCtTrace ws.length st2 ∧
      RegLowEquiv m' (runStage3 ws.length st1) (runStage3 ws.length st2) := by
  induction ws with
  | nil =>
    intro m m' st1 st2 hLow _ _ _ _ _ _ _ _ _ _ hCt
    unfold checkBlockCt at hCt; cases hCt
    exact ⟨rfl, hLow⟩
  | cons w rest ih =>
    intro m m' st1 st2 hLow hPriv hH hT hLo hHi hPmp1 hPmp2 hCode1 hCode2 hAll hCt
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    have hStepW : isStraightLineCtStep w = true := by simp [isStraightLineCtStep, hAll.1]
    rcases checkBlockCt_cons_step hStepW hCt with ⟨m1, hStepCt, hRestCt⟩
    have hW1 : readU32 st1.mem st1.pc = w := by simpa using hCode1 0 w rfl
    have hW2 : readU32 st2.mem st2.pc = w := by simpa using hCode2 0 w rfl
    have hStep := checkInstrCt_step_alu_sound_pmp m m1 w st1 st2 hLow hPriv hH hT hLo
      (by simp at hHi; omega) hPmp1 hPmp2 hW1 hW2 hAll.1 hStepCt
    have hCodeRest1 : ctCodeAt (stepStage3 st1).mem (stepStage3 st1).pc rest := by
      rw [hStep.2.2.2.1, hStep.2.2.1]
      intro i wi hwi
      have haddr : st1.pc + 4#64 + BitVec.ofNat 64 (4 * i) = st1.pc + BitVec.ofNat 64 (4 * (i + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr]; exact hCode1 (i + 1) wi hwi
    have hCodeRest2 : ctCodeAt (stepStage3 st2).mem (stepStage3 st2).pc rest := by
      rw [hStep.2.2.2.2.1, ← hStep.2.1.1, hStep.2.2.1, hLow.1]
      intro i wi hwi
      have haddr : st2.pc + 4#64 + BitVec.ofNat 64 (4 * i) = st2.pc + BitVec.ofNat 64 (4 * (i + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr]; exact hCode2 (i + 1) wi hwi
    have hPc1ToNat : (stepStage3 st1).pc.toNat = st1.pc.toNat + 4 := by
      rw [hStep.2.2.1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; simp at hHi; omega
    have hRec := ih m1 m' (stepStage3 st1) (stepStage3 st2) hStep.2.1
      hStep.2.2.2.2.2.2.2.1
      hStep.2.2.2.2.2.2.2.2.1
      hStep.2.2.2.2.2.2.2.2.2
      (by omega)
      (by simp at hHi; omega)
      (ctMModePmpReady_of_pmpRegsEq hStep.2.2.2.2.2.1 hPmp1)
      (ctMModePmpReady_of_pmpRegsEq hStep.2.2.2.2.2.2.1 hPmp2)
      hCodeRest1 hCodeRest2 hAll.2 hRestCt
    constructor
    · simp only [List.length_cons, collectCtTrace, hW1, hW2, hStep.1, hRec.1]
    · simp only [List.length_cons, runStage3]
      exact hRec.2

/-- **Multi-Cycle Trace Equivalence Theorem (`checkBlockCt_trace_sound`):**
    For ANY straight-line RV64GC ALU/M-ext/W-ext block `ws` accepted by `checkBlockCt ws m = some m'`,
    ANY two M-mode ROM states `st1`, `st2` executing `ws` that are low-equivalent under `m`
    (with ARBITRARY differing secret keys/plaintexts in tainted registers!) produce BIT-IDENTICAL
    architectural leakage traces `collectCtTrace ws.length st1 = collectCtTrace ws.length st2`
    and terminate in `RegLowEquiv m'` states. -/
theorem checkBlockCt_trace_sound (ws : List (BitVec 32)) :
    ∀ (m m' : TaintMask) (st1 st2 : Stage3State),
      RegLowEquiv m st1 st2 →
      st1.privMode = PRIV_M → st1.halted = false → st1.trapped = false →
      0x80000000 ≤ st1.pc.toNat → st1.pc.toNat + 4 * ws.length ≤ 0x80001000 →
      st1.pmpcfg0 = 0#64 → st2.pmpcfg0 = 0#64 →
      ctCodeAt st1.mem st1.pc ws → ctCodeAt st2.mem st2.pc ws →
      ws.all isStraightLineCtAlu = true →
      checkBlockCt ws m = some m' →
      collectCtTrace ws.length st1 = collectCtTrace ws.length st2 ∧
      RegLowEquiv m' (runStage3 ws.length st1) (runStage3 ws.length st2) :=
  fun m m' st1 st2 hLow hPriv hH hT hLo hHi hPmp1 hPmp2 hCode1 hCode2 hAll hCt =>
    checkBlockCt_trace_sound_pmp ws m m' st1 st2 hLow hPriv hH hT hLo hHi
      (ctMModePmpReady_of_pmpOff st1 hPmp1) (ctMModePmpReady_of_pmpOff st2 hPmp2)
      hCode1 hCode2 hAll hCt

/-- **Locked Stage-3 PMP Block CT Corollary (`checkBlockCt_trace_sound_stage3Pmp`):**
    Direct specialization of `checkBlockCt_trace_sound_pmp` to active 7-entry locked Stage-3 PMP
    (`stage3PmpActive`) with arbitrary `satp` (Bare or live Sv39). -/
theorem checkBlockCt_trace_sound_stage3Pmp (ws : List (BitVec 32))
    (m m' : TaintMask) (st1 st2 : Stage3State)
    (hLow : RegLowEquiv m st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 * ws.length ≤ 0x80001000)
    (hPmp1 : stage3PmpActive st1) (hPmp2 : stage3PmpActive st2)
    (hCode1 : ctCodeAt st1.mem st1.pc ws) (hCode2 : ctCodeAt st2.mem st2.pc ws)
    (hAll : ws.all isStraightLineCtAlu = true)
    (hCt : checkBlockCt ws m = some m') :
    collectCtTrace ws.length st1 = collectCtTrace ws.length st2 ∧
    RegLowEquiv m' (runStage3 ws.length st1) (runStage3 ws.length st2) :=
  checkBlockCt_trace_sound_pmp ws m m' st1 st2 hLow hPriv hH hT hLo hHi
    (ctMModePmpReady_of_stage3PmpActive st1 hPmp1) (ctMModePmpReady_of_stage3PmpActive st2 hPmp2)
    hCode1 hCode2 hAll hCt

theorem translateStage3_read_mmode_pmpReady (st : Stage3State) (va : BitVec 64)
    (hPriv : st.privMode = PRIV_M) (hDram : inDramRange va 8 = true)
    (hPmp : CtMModePmpReady st) :
    translateStage3 st va 8 .read = .ok va := by
  simp only [inDramRange, Bool.and_eq_true] at hDram
  have h0 : pmpAllow8 st PRIV_M va PMP_R = true := hPmp.2.1 _ hDram.1.1.1.1.1.1.1
  have h1 : pmpAllow8 st PRIV_M (va + 1#64) PMP_R = true := hPmp.2.1 _ hDram.1.1.1.1.1.1.2
  have h2 : pmpAllow8 st PRIV_M (va + 2#64) PMP_R = true := hPmp.2.1 _ hDram.1.1.1.1.1.2
  have h3 : pmpAllow8 st PRIV_M (va + 3#64) PMP_R = true := hPmp.2.1 _ hDram.1.1.1.1.2
  have h4 : pmpAllow8 st PRIV_M (va + 4#64) PMP_R = true := hPmp.2.1 _ hDram.1.1.1.2
  have h5 : pmpAllow8 st PRIV_M (va + 5#64) PMP_R = true := hPmp.2.1 _ hDram.1.1.2
  have h6 : pmpAllow8 st PRIV_M (va + 6#64) PMP_R = true := hPmp.2.1 _ hDram.1.2
  have h7 : pmpAllow8 st PRIV_M (va + 7#64) PMP_R = true := hPmp.2.1 _ hDram.2
  have hpmp8 : pmpAllow8Range st PRIV_M va 8 PMP_R = true := by
    unfold pmpAllow8Range
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, pmpSplitsDword8_of_napotOnly st hPmp.2.2,
      Bool.and_self, Bool.not_false]
  cases st with
  | mk pc regs mem pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 mstatus mtvec mepc mcause mtval satp mcycle mmuWalks privMode uartTx halted trapped =>
    simp only at hPriv hpmp8
    subst hPriv
    change (if pmpAllow8Range _ PRIV_M va 8 PMP_R then TransResult.ok va else TransResult.accessFault) = _
    rw [hpmp8]; rfl

/-- Generalized single-step CT soundness for public-address `ld rd, imm(rs1)` in M-mode DRAM
    under ANY `CtMModePmpReady` configuration (including locked Stage-3 `stage3PmpActive`). -/
theorem checkInstrCt_step_load_sound_pmp (m m' : TaintMask) (w : BitVec 32)
    (rd rs1 : BitVec 5) (imm12 : BitVec 12) (st1 st2 : Stage3State)
    (hLow : RegLowEquiv m st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 ≤ 0x80001000)
    (hPmp1 : CtMModePmpReady st1) (hPmp2 : CtMModePmpReady st2)
    (hW1 : readU32 st1.mem st1.pc = w) (hW2 : readU32 st2.mem st2.pc = w)
    (hDec : decodeStage3 w = .base (.ld rd rs1 imm12))
    (hDram : inDramRange (readReg3 st1 rs1 + imm12.signExtend 64) 8 = true)
    (hMprv1 : st1.mstatus.getLsbD 17 = false) (hMprv2 : st2.mstatus.getLsbD 17 = false)
    (hCt : checkInstrCt m w = some m') :
    stepCtEvent st1 w = stepCtEvent st2 w ∧
    RegLowEquiv m' (stepStage3 st1) (stepStage3 st2) ∧
    (stepStage3 st1).pc = st1.pc + 4#64 ∧
    (stepStage3 st1).mem = st1.mem ∧ (stepStage3 st2).mem = st2.mem ∧
    PmpRegsEq (stepStage3 st1) st1 ∧ PmpRegsEq (stepStage3 st2) st2 ∧
    (stepStage3 st1).privMode = PRIV_M ∧ (stepStage3 st1).halted = false ∧ (stepStage3 st1).trapped = false := by
  have hEv := checkInstrCt_event_sound m m' w hCt st1 st2 hLow
  unfold checkInstrCt at hCt; simp only [hDec] at hCt
  by_cases hs : isSecretReg m rs1 = true
  · simp [hs] at hCt
  · have hPubRs1 : isSecretReg m rs1 = false := Bool.eq_false_iff.mpr hs
    simp only [hPubRs1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hCt
    subst hCt
    have hRs1Eq : readReg3 st1 rs1 = readReg3 st2 rs1 := hLow.2.2.2.2.2 rs1 hPubRs1
    have hPriv2 : st2.privMode = PRIV_M := hLow.2.2.1.symm.trans hPriv
    have hH2 : st2.halted = false := hLow.2.2.2.1.symm.trans hH
    have hT2 : st2.trapped = false := hLow.2.2.2.2.1.symm.trans hT
    have hLo2 : 0x80000000 ≤ st2.pc.toNat := by rw [← hLow.1]; exact hLo
    have hHi2 : st2.pc.toNat + 4 ≤ 0x80001000 := by rw [← hLow.1]; exact hHi
    have hStepLoad : ∀ (st : Stage3State),
        st.privMode = PRIV_M → st.halted = false → st.trapped = false →
        0x80000000 ≤ st.pc.toNat → st.pc.toNat + 4 ≤ 0x80001000 →
        CtMModePmpReady st → st.mstatus.getLsbD 17 = false → readU32 st.mem st.pc = w →
        inDramRange (readReg3 st rs1 + imm12.signExtend 64) 8 = true →
        stepStage3 st =
          { writeReg3 { st with mcycle := st.mcycle + 1 } rd
              (readU64 st.mem (readReg3 st rs1 + imm12.signExtend 64)) with pc := st.pc + 4#64 } := by
      intro st hp hh ht hlo hhi hpmp hm hw hd
      have ⟨hb, htr, hdr⟩ := stepStage3_fetch_mmode_pmpAllow st hp hlo hhi hpmp.1
      have hc : st.stopped = false := hh
      unfold stepStage3
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, htr, hdr, Bool.not_true, hw, hDec]
      let st1' : Stage3State := { st with mcycle := st.mcycle + 1 }
      have hRegEq : readReg3 st1' rs1 = readReg3 st rs1 := rfl
      have hBump1 : bumpWalk st1' = st1' := hb
      have hPmp1' : CtMModePmpReady st1' := ctMModePmpReady_of_pmpRegsEq (pmpRegsEq_refl st) hpmp
      have hTrRead : translateStage3 st1' (readReg3 st rs1 + imm12.signExtend 64) 8 .read =
          .ok (readReg3 st rs1 + imm12.signExtend 64) :=
        translateStage3_read_mmode_pmpReady st1' _ hp hd hPmp1'
      have hBump2 : bumpDataWalk st1' = st1' := by unfold bumpDataWalk; rw [effectivePriv_of_mprv hm, hp]; rfl
      have hView : st1'.dataView = st1' := by unfold Stage3State.dataView; rw [effectivePriv_of_mprv hm]
      change (match translateStage3 (bumpDataWalk st1').dataView (readReg3 st1' rs1 + imm12.signExtend 64) 8 .read with
              | .pageFault => _
              | .accessFault => _
              | .misaligned => _
              | .ok pa => if inDramRange pa 8 then { writeReg3 (bumpDataWalk st1') rd (readU64 (bumpDataWalk st1').mem pa) with pc := st.pc + 4#64 } else _) = _
      rw [hBump2, hView, hRegEq, hTrRead]
      simp only [hd, ↓reduceIte]; rfl
    have hDram2 : inDramRange (readReg3 st2 rs1 + imm12.signExtend 64) 8 = true := by rw [← hRs1Eq]; exact hDram
    have hs1 := hStepLoad st1 hPriv hH hT hLo hHi hPmp1 hMprv1 hW1 hDram
    have hs2 := hStepLoad st2 hPriv2 hH2 hT2 hLo2 hHi2 hPmp2 hMprv2 hW2 hDram2
    rw [hs1, hs2]
    have hpcEq : st2.pc + 4#64 = st1.pc + 4#64 := by rw [hLow.1]
    have hMeta : ∀ (st : Stage3State) (v : BitVec 64),
        ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).mem = st.mem ∧
        PmpRegsEq ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }) st ∧
        ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).privMode = st.privMode ∧
        ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).halted = st.halted ∧
        ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).trapped = st.trapped := by
      intro st v; unfold writeReg3 PmpRegsEq; by_cases h : rd == 0#5 <;> simp [h]
    refine ⟨hEv, ?_, rfl, (hMeta st1 _).1, (hMeta st2 _).1,
            (hMeta st1 _).2.1, (hMeta st2 _).2.1,
            (hMeta st1 _).2.2.1.trans hPriv, (hMeta st1 _).2.2.2.1.trans hH,
            (hMeta st1 _).2.2.2.2.trans hT⟩
    rw [hpcEq]
    exact regLowEquiv_writeReg3_pub hLow rd _ _ true (fun h => by cases h) (st1.pc + 4#64)

/-- Single-step CT soundness for public-address `ld rd, imm(rs1)` in M-mode DRAM:
    the loaded value is conservatively marked secret (`setRegTaint m rd true`), so `st1.mem`
    and `st2.mem` may differ arbitrarily at `va` (e.g. two distinct secret messages) while
    emitting identical `CtLeakEvent.mem pc va` and preserving `RegLowEquiv m'`. -/
theorem checkInstrCt_step_load_sound (m m' : TaintMask) (w : BitVec 32)
    (rd rs1 : BitVec 5) (imm12 : BitVec 12) (st1 st2 : Stage3State)
    (hLow : RegLowEquiv m st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 ≤ 0x80001000)
    (hPmp1 : st1.pmpcfg0 = 0#64) (hPmp2 : st2.pmpcfg0 = 0#64)
    (hW1 : readU32 st1.mem st1.pc = w) (hW2 : readU32 st2.mem st2.pc = w)
    (hDec : decodeStage3 w = .base (.ld rd rs1 imm12))
    (hDram : inDramRange (readReg3 st1 rs1 + imm12.signExtend 64) 8 = true)
    (hMprv1 : st1.mstatus.getLsbD 17 = false) (hMprv2 : st2.mstatus.getLsbD 17 = false)
    (hCt : checkInstrCt m w = some m') :
    stepCtEvent st1 w = stepCtEvent st2 w ∧
    RegLowEquiv m' (stepStage3 st1) (stepStage3 st2) ∧
    (stepStage3 st1).pc = st1.pc + 4#64 ∧
    (stepStage3 st1).mem = st1.mem ∧ (stepStage3 st2).mem = st2.mem ∧
    (stepStage3 st1).pmpcfg0 = 0#64 ∧ (stepStage3 st2).pmpcfg0 = 0#64 ∧
    (stepStage3 st1).privMode = PRIV_M ∧ (stepStage3 st1).halted = false ∧ (stepStage3 st1).trapped = false := by
  have h := checkInstrCt_step_load_sound_pmp m m' w rd rs1 imm12 st1 st2 hLow hPriv hH hT hLo hHi
    (ctMModePmpReady_of_pmpOff st1 hPmp1) (ctMModePmpReady_of_pmpOff st2 hPmp2) hW1 hW2 hDec hDram hMprv1 hMprv2 hCt
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
         h.2.2.2.2.2.1.1.trans hPmp1, h.2.2.2.2.2.2.1.1.trans hPmp2,
         h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- A trap from M-mode stays in M-mode and does not change the PMP registers. -/
theorem trap3_mmode_frame (st : Stage3State) (cause tval : BitVec 64) (hPriv : st.privMode = PRIV_M) :
    PmpRegsEq (trap3 st cause tval) st ∧ (trap3 st cause tval).privMode = PRIV_M := by
  unfold trap3 PmpRegsEq
  by_cases h : (st.mtvec != 0#64) = true <;> simp [h, hPriv]

/-- Generalized single-step CT soundness for public indirect jump (`jalr` / `ret`) under ANY
    `CtMModePmpReady` configuration (including locked Stage-3 `stage3PmpActive`). The
    event is the same for every target. A jump to an address that is not a multiple of 4 traps and does
    not write `rd`, so the statement about the states after the step is for aligned targets. -/
theorem checkInstrCt_step_jalr_sound_pmp (m m' : TaintMask) (w : BitVec 32)
    (rd rs1 : BitVec 5) (imm12 : BitVec 12) (st1 st2 : Stage3State)
    (hLow : RegLowEquiv m st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 ≤ 0x80001000)
    (hPmp1 : CtMModePmpReady st1) (hPmp2 : CtMModePmpReady st2)
    (hW1 : readU32 st1.mem st1.pc = w) (hW2 : readU32 st2.mem st2.pc = w)
    (hDec : decodeStage3 w = .base (.jalr rd rs1 imm12))
    (hCt : checkInstrCt m w = some m') :
    stepCtEvent st1 w = stepCtEvent st2 w ∧
    (jumpMisaligned ((readReg3 st1 rs1 + imm12.signExtend 64) &&& ~~~1#64) = false →
      RegLowEquiv m' (stepStage3 st1) (stepStage3 st2)) ∧
    PmpRegsEq (stepStage3 st1) st1 ∧ PmpRegsEq (stepStage3 st2) st2 ∧
    (stepStage3 st1).privMode = PRIV_M := by
  have hEv := checkInstrCt_event_sound m m' w hCt st1 st2 hLow
  unfold checkInstrCt at hCt; simp only [hDec] at hCt
  by_cases hs : isSecretReg m rs1 = true
  · simp [hs] at hCt
  · have hPubRs1 : isSecretReg m rs1 = false := Bool.eq_false_iff.mpr hs
    simp only [hPubRs1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hCt
    subst hCt
    have hRs1Eq : readReg3 st1 rs1 = readReg3 st2 rs1 := hLow.2.2.2.2.2 rs1 hPubRs1
    have hPriv2 : st2.privMode = PRIV_M := hLow.2.2.1.symm.trans hPriv
    have hH2 : st2.halted = false := hLow.2.2.2.1.symm.trans hH
    have hT2 : st2.trapped = false := hLow.2.2.2.2.1.symm.trans hT
    have hLo2 : 0x80000000 ≤ st2.pc.toNat := by rw [← hLow.1]; exact hLo
    have hHi2 : st2.pc.toNat + 4 ≤ 0x80001000 := by rw [← hLow.1]; exact hHi
    have hStepJ : ∀ (st : Stage3State),
        st.privMode = PRIV_M → st.halted = false → st.trapped = false →
        0x80000000 ≤ st.pc.toNat → st.pc.toNat + 4 ≤ 0x80001000 →
        CtMModePmpReady st → readU32 st.mem st.pc = w →
        stepStage3 st =
          if jumpMisaligned ((readReg3 st rs1 + imm12.signExtend 64) &&& ~~~1#64) then
            trap3 { st with mcycle := st.mcycle + 1 } CAUSE_FETCH_MISALIGNED
              ((readReg3 st rs1 + imm12.signExtend 64) &&& ~~~1#64)
          else
            { writeReg3 { st with mcycle := st.mcycle + 1 } rd (st.pc + 4#64) with
              pc := (readReg3 st rs1 + imm12.signExtend 64) &&& ~~~1#64 } := by
      intro st hp hh ht hlo hhi hpmp hw
      have ⟨hb, htr, hdr⟩ := stepStage3_fetch_mmode_pmpAllow st hp hlo hhi hpmp.1
      have hc : st.stopped = false := hh
      unfold stepStage3
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, htr, hdr, Bool.not_true, hw, hDec]
      rfl
    have hMeta : ∀ (st : Stage3State) (v npc : BitVec 64),
        PmpRegsEq ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := npc }) st ∧
        ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := npc }).privMode = st.privMode := by
      intro st v npc; unfold writeReg3 PmpRegsEq; by_cases h : rd == 0#5 <;> simp [h]
    rw [hStepJ st1 hPriv hH hT hLo hHi hPmp1 hW1, hStepJ st2 hPriv2 hH2 hT2 hLo2 hHi2 hPmp2 hW2]
    rw [← hRs1Eq]
    cases jumpMisaligned ((readReg3 st1 rs1 + imm12.signExtend 64) &&& ~~~1#64) with
    | true =>
      simp only [↓reduceIte]
      have hf1 := trap3_mmode_frame { st1 with mcycle := st1.mcycle + 1 } CAUSE_FETCH_MISALIGNED
        ((readReg3 st1 rs1 + imm12.signExtend 64) &&& ~~~1#64) hPriv
      have hf2 := trap3_mmode_frame { st2 with mcycle := st2.mcycle + 1 } CAUSE_FETCH_MISALIGNED
        ((readReg3 st1 rs1 + imm12.signExtend 64) &&& ~~~1#64) hPriv2
      exact ⟨hEv, fun h => (nomatch h), hf1.1, hf2.1, hf1.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hEv, fun _ => ?_, (hMeta st1 _ _).1, (hMeta st2 _ _).1, (hMeta st1 _ _).2.trans hPriv⟩
      exact regLowEquiv_writeReg3_pub hLow rd (st1.pc + 4#64) (st2.pc + 4#64) false
        (fun _ => by rw [hLow.1]) ((readReg3 st1 rs1 + imm12.signExtend 64) &&& ~~~1#64)

/-- Single-step CT soundness for public indirect jump (`jalr` / `ret`):
    when `rs1` (e.g. `ra`) is public, both executions emit identical `CtLeakEvent.jalrTarget`. If the
    target is a multiple of 4, both jump to it and preserve `RegLowEquiv m'`. -/
theorem checkInstrCt_step_jalr_sound (m m' : TaintMask) (w : BitVec 32)
    (rd rs1 : BitVec 5) (imm12 : BitVec 12) (st1 st2 : Stage3State)
    (hLow : RegLowEquiv m st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 ≤ 0x80001000)
    (hPmp1 : st1.pmpcfg0 = 0#64) (hPmp2 : st2.pmpcfg0 = 0#64)
    (hW1 : readU32 st1.mem st1.pc = w) (hW2 : readU32 st2.mem st2.pc = w)
    (hDec : decodeStage3 w = .base (.jalr rd rs1 imm12))
    (hCt : checkInstrCt m w = some m') :
    stepCtEvent st1 w = stepCtEvent st2 w ∧
    (jumpMisaligned ((readReg3 st1 rs1 + imm12.signExtend 64) &&& ~~~1#64) = false →
      RegLowEquiv m' (stepStage3 st1) (stepStage3 st2)) :=
  let h := checkInstrCt_step_jalr_sound_pmp m m' w rd rs1 imm12 st1 st2 hLow hPriv hH hT hLo hHi
    (ctMModePmpReady_of_pmpOff st1 hPmp1) (ctMModePmpReady_of_pmpOff st2 hPmp2) hW1 hW2 hDec hCt
  ⟨h.1, h.2.1⟩

theorem checkBlockCt_append_singleton (pre : List (BitVec 32)) (tail : BitVec 32)
    (m m' : TaintMask) (hPreAlu : pre.all isStraightLineCtAlu = true)
    (hCt : checkBlockCt (pre ++ [tail]) m = some m') :
    ∃ mMid, checkBlockCt pre m = some mMid ∧ checkInstrCt mMid tail = some m' := by
  induction pre generalizing m with
  | nil => exact ⟨m, rfl, hCt⟩
  | cons w rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hPreAlu
    have hStepW : isStraightLineCtStep w = true := by simp [isStraightLineCtStep, hPreAlu.1]
    rcases checkBlockCt_cons_step hStepW hCt with ⟨m1, hw, hrest⟩
    rcases ih m1 hPreAlu.2 hrest with ⟨mMid, hPreM, hRetM⟩
    refine ⟨mMid, ?_, hRetM⟩
    cases rest with
    | nil => cases hPreM; exact hw
    | cons w2 ws => simp only [checkBlockCt, hStepW, ↓reduceIte, hw]; exact hPreM

/-- **Generalized Leaf-Function Dynamic CT Trace Soundness (`checkLeafCt_trace_sound_pmp`):**
    Holds under ANY `CtMModePmpReady` configuration (unlocked PMP, locked Stage-1 PMP, or
    7-entry locked Stage-3 `stage3PmpActive` with arbitrary `satp`). The traces are the same for every
    return address; the states after the return are low-equivalent if that address is a multiple of 4
    (otherwise the return traps). -/
theorem checkLeafCt_trace_sound_pmp (pre : List (BitVec 32)) (retWord : BitVec 32)
    (rd rs1 : BitVec 5) (imm12 : BitVec 12) (m m' : TaintMask) (st1 st2 : Stage3State)
    (hLow : RegLowEquiv m st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 * (pre.length + 1) ≤ 0x80001000)
    (hPmp1 : CtMModePmpReady st1) (hPmp2 : CtMModePmpReady st2)
    (hCode1 : ctCodeAt st1.mem st1.pc (pre ++ [retWord]))
    (hCode2 : ctCodeAt st2.mem st2.pc (pre ++ [retWord]))
    (hPreAlu : pre.all isStraightLineCtAlu = true)
    (hRetDec : decodeStage3 retWord = .base (.jalr rd rs1 imm12))
    (hCt : checkBlockCt (pre ++ [retWord]) m = some m') :
    collectCtTrace (pre.length + 1) st1 = collectCtTrace (pre.length + 1) st2 ∧
    (jumpMisaligned ((readReg3 (runStage3 pre.length st1) rs1 + imm12.signExtend 64) &&& ~~~1#64) = false →
      RegLowEquiv m' (runStage3 (pre.length + 1) st1) (runStage3 (pre.length + 1) st2)) := by
  rcases checkBlockCt_append_singleton pre retWord m m' hPreAlu hCt with ⟨mMid, hPreCt, hRetCt⟩
  have hCodePre1 : ctCodeAt st1.mem st1.pc pre := fun i wi hwi =>
    hCode1 i wi (by rw [List.getElem?_append_left (by
      have := List.getElem?_eq_some_iff.mp hwi; rcases this with ⟨h, _⟩; exact h)]; exact hwi)
  have hCodePre2 : ctCodeAt st2.mem st2.pc pre := fun i wi hwi =>
    hCode2 i wi (by rw [List.getElem?_append_left (by
      have := List.getElem?_eq_some_iff.mp hwi; rcases this with ⟨h, _⟩; exact h)]; exact hwi)
  have hPreMeta : ∀ (ws : List (BitVec 32)) (m0 m1 : TaintMask) (s1 s2 : Stage3State),
      RegLowEquiv m0 s1 s2 → s1.privMode = PRIV_M → s1.halted = false → s1.trapped = false →
      0x80000000 ≤ s1.pc.toNat → s1.pc.toNat + 4 * ws.length ≤ 0x80001000 →
      CtMModePmpReady s1 → CtMModePmpReady s2 →
      ctCodeAt s1.mem s1.pc ws → ctCodeAt s2.mem s2.pc ws →
      ws.all isStraightLineCtAlu = true → checkBlockCt ws m0 = some m1 →
      collectCtTrace ws.length s1 = collectCtTrace ws.length s2 ∧
      RegLowEquiv m1 (runStage3 ws.length s1) (runStage3 ws.length s2) ∧
      (runStage3 ws.length s1).pc = s1.pc + BitVec.ofNat 64 (4 * ws.length) ∧
      (runStage3 ws.length s1).mem = s1.mem ∧ (runStage3 ws.length s2).mem = s2.mem ∧
      PmpRegsEq (runStage3 ws.length s1) s1 ∧ PmpRegsEq (runStage3 ws.length s2) s2 ∧
      (runStage3 ws.length s1).privMode = PRIV_M ∧
      (runStage3 ws.length s1).halted = false ∧ (runStage3 ws.length s1).trapped = false := by
    intro ws
    induction ws with
    | nil =>
      intro m0 m1 s1 s2 hL hp hh ht _ _ _ _ _ _ _ hc
      unfold checkBlockCt at hc; cases hc
      exact ⟨rfl, hL, by simp [runStage3], rfl, rfl, pmpRegsEq_refl s1, pmpRegsEq_refl s2, hp, hh, ht⟩
    | cons w rest ih =>
      intro m0 m1 s1 s2 hL hp hh ht hlo hhi hpm1 hpm2 hc1 hc2 ha hc
      simp only [List.all_cons, Bool.and_eq_true] at ha
      have hsw : isStraightLineCtStep w = true := by simp [isStraightLineCtStep, ha.1]
      rcases checkBlockCt_cons_step hsw hc with ⟨ma, hcw, hcr⟩
      have hw1 : readU32 s1.mem s1.pc = w := by simpa using hc1 0 w rfl
      have hw2 : readU32 s2.mem s2.pc = w := by simpa using hc2 0 w rfl
      have hs := checkInstrCt_step_alu_sound_pmp m0 ma w s1 s2 hL hp hh ht hlo (by simp at hhi; omega) hpm1 hpm2 hw1 hw2 ha.1 hcw
      have hcr1 : ctCodeAt (stepStage3 s1).mem (stepStage3 s1).pc rest := by
        rw [hs.2.2.2.1, hs.2.2.1]; intro i wi hwi
        have ha' : s1.pc + 4#64 + BitVec.ofNat 64 (4 * i) = s1.pc + BitVec.ofNat 64 (4 * (i + 1)) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [ha']; exact hc1 (i + 1) wi hwi
      have hcr2 : ctCodeAt (stepStage3 s2).mem (stepStage3 s2).pc rest := by
        rw [hs.2.2.2.2.1, ← hs.2.1.1, hs.2.2.1, hL.1]; intro i wi hwi
        have ha' : s2.pc + 4#64 + BitVec.ofNat 64 (4 * i) = s2.pc + BitVec.ofNat 64 (4 * (i + 1)) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [ha']; exact hc2 (i + 1) wi hwi
      have hpc1 : (stepStage3 s1).pc.toNat = s1.pc.toNat + 4 := by
        rw [hs.2.2.1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; simp at hhi; omega
      have hrec := ih ma m1 (stepStage3 s1) (stepStage3 s2) hs.2.1
        hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2
        (by omega) (by simp at hhi; omega)
        (ctMModePmpReady_of_pmpRegsEq hs.2.2.2.2.2.1 hpm1)
        (ctMModePmpReady_of_pmpRegsEq hs.2.2.2.2.2.2.1 hpm2) hcr1 hcr2 ha.2 hcr
      refine ⟨by simp only [List.length_cons, collectCtTrace, hw1, hw2, hs.1, hrec.1],
              by simp only [List.length_cons, runStage3]; exact hrec.2.1,
              ?_,
              by simp only [List.length_cons, runStage3]; rw [hrec.2.2.2.1, hs.2.2.2.1],
              by simp only [List.length_cons, runStage3]; rw [hrec.2.2.2.2.1, hs.2.2.2.2.1],
              by simp only [List.length_cons, runStage3]; exact pmpRegsEq_trans hrec.2.2.2.2.2.1 hs.2.2.2.2.2.1,
              by simp only [List.length_cons, runStage3]; exact pmpRegsEq_trans hrec.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.1,
              by simp only [List.length_cons, runStage3]; exact hrec.2.2.2.2.2.2.2.1,
              by simp only [List.length_cons, runStage3]; exact hrec.2.2.2.2.2.2.2.2.1,
              by simp only [List.length_cons, runStage3]; exact hrec.2.2.2.2.2.2.2.2.2⟩
      simp only [List.length_cons, runStage3]
      rw [hrec.2.2.1, hs.2.2.1]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hPre := hPreMeta pre m mMid st1 st2 hLow hPriv hH hT hLo (by omega) hPmp1 hPmp2 hCodePre1 hCodePre2 hPreAlu hPreCt
  let s1' := runStage3 pre.length st1
  let s2' := runStage3 pre.length st2
  have hRetW1 : readU32 s1'.mem s1'.pc = retWord := by
    rw [hPre.2.2.2.1, hPre.2.2.1]
    exact hCode1 pre.length retWord (by simp)
  have hRetW2 : readU32 s2'.mem s2'.pc = retWord := by
    rw [hPre.2.2.2.2.1, ← hPre.2.1.1, hPre.2.2.1, hLow.1]
    exact hCode2 pre.length retWord (by simp)
  have hPcEndToNat : s1'.pc.toNat = st1.pc.toNat + 4 * pre.length := by
    rw [hPre.2.2.1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hRet := checkInstrCt_step_jalr_sound_pmp mMid m' retWord rd rs1 imm12 s1' s2' hPre.2.1
    hPre.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2
    (by omega) (by omega)
    (ctMModePmpReady_of_pmpRegsEq hPre.2.2.2.2.2.1 hPmp1)
    (ctMModePmpReady_of_pmpRegsEq hPre.2.2.2.2.2.2.1 hPmp2) hRetW1 hRetW2 hRetDec hRetCt
  constructor
  · rw [collectCtTrace_add pre.length 1 st1, collectCtTrace_add pre.length 1 st2, hPre.1]
    congr 1
    change [stepCtEvent s1' (readU32 s1'.mem s1'.pc)] = [stepCtEvent s2' (readU32 s2'.mem s2'.pc)]
    rw [hRetW1, hRetW2, hRet.1]
  · rw [runStage3_add pre.length 1 st1, runStage3_add pre.length 1 st2]
    exact hRet.2.1

/-- **Branchless Leaf-Function Dynamic CT Trace Soundness (`checkLeafCt_trace_sound`):**
    For any `ret`/`jalr`-terminated leaf function `pre ++ [retWord]` where `pre` is pure ALU
    and `checkBlockCt (pre ++ [retWord]) m = some m'`, ANY two M-mode ROM states low-equivalent
    under `m` (with public `ra`) emit BIT-IDENTICAL `(pre.length + 1)`-cycle `collectCtTrace`
    including the final `jalrTarget` return event, and end in `RegLowEquiv m'` states if the return
    address is a multiple of 4. -/
theorem checkLeafCt_trace_sound (pre : List (BitVec 32)) (retWord : BitVec 32)
    (rd rs1 : BitVec 5) (imm12 : BitVec 12) (m m' : TaintMask) (st1 st2 : Stage3State)
    (hLow : RegLowEquiv m st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 * (pre.length + 1) ≤ 0x80001000)
    (hPmp1 : st1.pmpcfg0 = 0#64) (hPmp2 : st2.pmpcfg0 = 0#64)
    (hCode1 : ctCodeAt st1.mem st1.pc (pre ++ [retWord]))
    (hCode2 : ctCodeAt st2.mem st2.pc (pre ++ [retWord]))
    (hPreAlu : pre.all isStraightLineCtAlu = true)
    (hRetDec : decodeStage3 retWord = .base (.jalr rd rs1 imm12))
    (hCt : checkBlockCt (pre ++ [retWord]) m = some m') :
    collectCtTrace (pre.length + 1) st1 = collectCtTrace (pre.length + 1) st2 ∧
    (jumpMisaligned ((readReg3 (runStage3 pre.length st1) rs1 + imm12.signExtend 64) &&& ~~~1#64) = false →
      RegLowEquiv m' (runStage3 (pre.length + 1) st1) (runStage3 (pre.length + 1) st2)) :=
  checkLeafCt_trace_sound_pmp pre retWord rd rs1 imm12 m m' st1 st2 hLow hPriv hH hT hLo hHi
    (ctMModePmpReady_of_pmpOff st1 hPmp1) (ctMModePmpReady_of_pmpOff st2 hPmp2)
    hCode1 hCode2 hPreAlu hRetDec hCt

/-- **Locked Stage-3 PMP Leaf CT Corollary (`checkLeafCt_trace_sound_stage3Pmp`):**
    Direct specialization of `checkLeafCt_trace_sound_pmp` to active 7-entry locked Stage-3 PMP
    (`stage3PmpActive`) with arbitrary `satp` (Bare or live Sv39). -/
theorem checkLeafCt_trace_sound_stage3Pmp (pre : List (BitVec 32)) (retWord : BitVec 32)
    (rd rs1 : BitVec 5) (imm12 : BitVec 12) (m m' : TaintMask) (st1 st2 : Stage3State)
    (hLow : RegLowEquiv m st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 * (pre.length + 1) ≤ 0x80001000)
    (hPmp1 : stage3PmpActive st1) (hPmp2 : stage3PmpActive st2)
    (hCode1 : ctCodeAt st1.mem st1.pc (pre ++ [retWord]))
    (hCode2 : ctCodeAt st2.mem st2.pc (pre ++ [retWord]))
    (hPreAlu : pre.all isStraightLineCtAlu = true)
    (hRetDec : decodeStage3 retWord = .base (.jalr rd rs1 imm12))
    (hCt : checkBlockCt (pre ++ [retWord]) m = some m') :
    collectCtTrace (pre.length + 1) st1 = collectCtTrace (pre.length + 1) st2 ∧
    (jumpMisaligned ((readReg3 (runStage3 pre.length st1) rs1 + imm12.signExtend 64) &&& ~~~1#64) = false →
      RegLowEquiv m' (runStage3 (pre.length + 1) st1) (runStage3 (pre.length + 1) st2)) :=
  checkLeafCt_trace_sound_pmp pre retWord rd rs1 imm12 m m' st1 st2 hLow hPriv hH hT hLo hHi
    (ctMModePmpReady_of_stage3PmpActive st1 hPmp1) (ctMModePmpReady_of_stage3PmpActive st2 hPmp2)
    hCode1 hCode2 hPreAlu hRetDec hCt

/-- Generalized single-step CT soundness for a public conditional branch under ANY
    `CtMModePmpReady` configuration (including locked Stage-3 `stage3PmpActive`). A taken branch to an
    address that is not a multiple of 4 traps, so the target must be aligned (`hAl`). -/
theorem checkInstrCt_step_branch_sound_pmp (m m' : TaintMask) (w : BitVec 32)
    (expectedOff : BitVec 64) (st1 st2 : Stage3State)
    (hLow : RegLowEquiv m st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 ≤ 0x80001000)
    (hPmp1 : CtMModePmpReady st1) (hPmp2 : CtMModePmpReady st2)
    (hW1 : readU32 st1.mem st1.pc = w) (hW2 : readU32 st2.mem st2.pc = w)
    (hBr : isBackBranchWithOff w expectedOff = true)
    (hAl : jumpMisaligned (st1.pc + expectedOff) = false)
    (hCt : checkInstrCt m w = some m') :
    m' = m ∧
    stepCtEvent st1 w = stepCtEvent st2 w ∧
    RegLowEquiv m' (stepStage3 st1) (stepStage3 st2) ∧
    ((stepStage3 st1).pc = st1.pc + expectedOff ∨ (stepStage3 st1).pc = st1.pc + 4#64) ∧
    (stepStage3 st1).mem = st1.mem ∧ (stepStage3 st2).mem = st2.mem ∧
    PmpRegsEq (stepStage3 st1) st1 ∧ PmpRegsEq (stepStage3 st2) st2 ∧
    (stepStage3 st1).privMode = PRIV_M ∧ (stepStage3 st1).halted = false ∧ (stepStage3 st1).trapped = false := by
  have hEv := checkInstrCt_event_sound m m' w hCt st1 st2 hLow
  have hPriv2 : st2.privMode = PRIV_M := hLow.2.2.1.symm.trans hPriv
  have hH2 : st2.halted = false := hLow.2.2.2.1.symm.trans hH
  have hT2 : st2.trapped = false := hLow.2.2.2.2.1.symm.trans hT
  have hLo2 : 0x80000000 ≤ st2.pc.toNat := by rw [← hLow.1]; exact hLo
  have hHi2 : st2.pc.toNat + 4 ≤ 0x80001000 := by rw [← hLow.1]; exact hHi
  have ⟨hb1, ht1, hd1⟩ := stepStage3_fetch_mmode_pmpAllow st1 hPriv hLo hHi hPmp1.1
  have ⟨hb2, ht2, hd2⟩ := stepStage3_fetch_mmode_pmpAllow st2 hPriv2 hLo2 hHi2 hPmp2.1
  have hc1 : st1.stopped = false := hH
  have hc2 : st2.stopped = false := hH2
  unfold isBackBranchWithOff at hBr
  unfold checkInstrCt at hCt
  cases hdec : decodeStage3 w with
  | base b =>
    simp only [hdec] at hBr hCt
    cases b with
    | beq rs1 rs2 off | bne rs1 rs2 off | blt rs1 rs2 off | bge rs1 rs2 off | bltu rs1 rs2 off | bgeu rs1 rs2 off =>
      have hOff : off.signExtend 64 = expectedOff := beq_iff_eq.mp hBr
      by_cases hs : (isSecretReg m rs1 || isSecretReg m rs2) = true
      · simp [hs] at hCt
      · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hs
        simp only [hs.1, hs.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hCt
        subst hCt
        have hr1 : readReg3 st1 rs1 = readReg3 st2 rs1 := hLow.2.2.2.2.2 rs1 hs.1
        have hr2 : readReg3 st1 rs2 = readReg3 st2 rs2 := hLow.2.2.2.2.2 rs2 hs.2
        have hStep1 : stepStage3 st1 =
            { st1 with mcycle := st1.mcycle + 1,
                       pc := if (match decodeStage3 w with
                                 | .base (.beq _ _ _) => readReg3 st1 rs1 == readReg3 st1 rs2
                                 | .base (.bne _ _ _) => readReg3 st1 rs1 != readReg3 st1 rs2
                                 | .base (.blt _ _ _) => BitVec.slt (readReg3 st1 rs1) (readReg3 st1 rs2)
                                 | .base (.bge _ _ _) => !BitVec.slt (readReg3 st1 rs1) (readReg3 st1 rs2)
                                 | .base (.bltu _ _ _) => BitVec.ult (readReg3 st1 rs1) (readReg3 st1 rs2)
                                 | _ => !BitVec.ult (readReg3 st1 rs1) (readReg3 st1 rs2))
                             then st1.pc + expectedOff else st1.pc + 4#64 } := by
          unfold stepStage3
          simp only [hc1, Bool.false_eq_true, ↓reduceIte, hb1, ht1, hd1, Bool.not_true, hW1, hdec, hOff,
            hAl, Bool.and_false]
          rfl
        have hr1' : (if rs1 == 0#5 then 0#64 else st2.regs rs1) = (if rs1 == 0#5 then 0#64 else st1.regs rs1) := hr1.symm
        have hr2' : (if rs2 == 0#5 then 0#64 else st2.regs rs2) = (if rs2 == 0#5 then 0#64 else st1.regs rs2) := hr2.symm
        have hStep2 : stepStage3 st2 =
            { st2 with mcycle := st2.mcycle + 1,
                       pc := if (match decodeStage3 w with
                                 | .base (.beq _ _ _) => readReg3 st1 rs1 == readReg3 st1 rs2
                                 | .base (.bne _ _ _) => readReg3 st1 rs1 != readReg3 st1 rs2
                                 | .base (.blt _ _ _) => BitVec.slt (readReg3 st1 rs1) (readReg3 st1 rs2)
                                 | .base (.bge _ _ _) => !BitVec.slt (readReg3 st1 rs1) (readReg3 st1 rs2)
                                 | .base (.bltu _ _ _) => BitVec.ult (readReg3 st1 rs1) (readReg3 st1 rs2)
                                 | _ => !BitVec.ult (readReg3 st1 rs1) (readReg3 st1 rs2))
                             then st1.pc + expectedOff else st1.pc + 4#64 } := by
          unfold stepStage3
          have hAl2 : jumpMisaligned (st2.pc + expectedOff) = false := by rw [← hLow.1]; exact hAl
          simp only [hc2, Bool.false_eq_true, ↓reduceIte, hb2, ht2, hd2, Bool.not_true, hW2, hdec, hOff,
            hAl2, Bool.and_false, readReg3]
          rw [hr1', hr2', ← hLow.1]
        rw [hStep1, hStep2]
        refine ⟨rfl, hEv, ⟨rfl, congrArg (· + 1) hLow.2.1, hLow.2.2.1, hLow.2.2.2.1, hLow.2.2.2.2.1, fun r hr => hLow.2.2.2.2.2 r hr⟩,
                ?_, rfl, rfl, pmpRegsEq_refl st1, pmpRegsEq_refl st2, hPriv, hH, hT⟩
        by_cases htake : (match decodeStage3 w with
            | .base (.beq _ _ _) => readReg3 st1 rs1 == readReg3 st1 rs2
            | .base (.bne _ _ _) => readReg3 st1 rs1 != readReg3 st1 rs2
            | .base (.blt _ _ _) => BitVec.slt (readReg3 st1 rs1) (readReg3 st1 rs2)
            | .base (.bge _ _ _) => !BitVec.slt (readReg3 st1 rs1) (readReg3 st1 rs2)
            | .base (.bltu _ _ _) => BitVec.ult (readReg3 st1 rs1) (readReg3 st1 rs2)
            | _ => !BitVec.ult (readReg3 st1 rs1) (readReg3 st1 rs2)) = true
        · left; simp [htake]
        · right; simp [htake]
    | _ => simp at hBr
  | _ => simp [hdec] at hBr

/-- Single-step CT soundness for a public conditional branch: both executions evaluate the
    exact same branch predicate `take`, emit identical `CtLeakEvent.branch`, land on the
    exact same next PC, and preserve `RegLowEquiv m`, `mem`, `pmpcfg0`, and M-mode metadata. -/
theorem checkInstrCt_step_branch_sound (m m' : TaintMask) (w : BitVec 32)
    (expectedOff : BitVec 64) (st1 st2 : Stage3State)
    (hLow : RegLowEquiv m st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 ≤ 0x80001000)
    (hPmp1 : st1.pmpcfg0 = 0#64) (hPmp2 : st2.pmpcfg0 = 0#64)
    (hW1 : readU32 st1.mem st1.pc = w) (hW2 : readU32 st2.mem st2.pc = w)
    (hBr : isBackBranchWithOff w expectedOff = true)
    (hAl : jumpMisaligned (st1.pc + expectedOff) = false)
    (hCt : checkInstrCt m w = some m') :
    m' = m ∧
    stepCtEvent st1 w = stepCtEvent st2 w ∧
    RegLowEquiv m' (stepStage3 st1) (stepStage3 st2) ∧
    ((stepStage3 st1).pc = st1.pc + expectedOff ∨ (stepStage3 st1).pc = st1.pc + 4#64) ∧
    (stepStage3 st1).mem = st1.mem ∧ (stepStage3 st2).mem = st2.mem ∧
    (stepStage3 st1).pmpcfg0 = 0#64 ∧ (stepStage3 st2).pmpcfg0 = 0#64 ∧
    (stepStage3 st1).privMode = PRIV_M ∧ (stepStage3 st1).halted = false ∧ (stepStage3 st1).trapped = false := by
  have h := checkInstrCt_step_branch_sound_pmp m m' w expectedOff st1 st2 hLow hPriv hH hT hLo hHi
    (ctMModePmpReady_of_pmpOff st1 hPmp1) (ctMModePmpReady_of_pmpOff st2 hPmp2) hW1 hW2 hBr hAl hCt
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
         h.2.2.2.2.2.2.1.1.trans hPmp1, h.2.2.2.2.2.2.2.1.1.trans hPmp2,
         h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

/-- Predicate asserting that every `ld` instruction in `ws` reads a valid DRAM address
    during execution starting at `st`. Since `checkBlockCt` ensures load base addresses are
    public, this condition on `st1` automatically transfers to every `RegLowEquiv` partner `st2`. -/
def CtLoadsInDram (ws : List (BitVec 32)) (st : Stage3State) : Prop :=
  ∀ (i : Nat) (w : BitVec 32) (rd rs1 : BitVec 5) (imm12 : BitVec 12),
    ws[i]? = some w → decodeStage3 w = .base (.ld rd rs1 imm12) →
    inDramRange (readReg3 (runStage3 i st) rs1 + imm12.signExtend 64) 8 = true

/-- An instruction that the checker accepts does not write a CSR, so `MPRV` stays 0. -/
theorem checkInstrCt_step_mprv (m m' : TaintMask) (w : BitVec 32) (st : Stage3State) (hCt : checkInstrCt m w = some m')
    (hPriv : st.privMode = PRIV_M) (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : CtMModePmpReady st) (hW : readU32 st.mem st.pc = w) (hMprv : st.mstatus.getLsbD 17 = false) :
    (stepStage3 st).mstatus.getLsbD 17 = false := by
  have ⟨hb, ht, _⟩ := stepStage3_fetch_mmode_pmpAllow st hPriv hLo hHi hPmp.1
  refine stepStage3_mprv_zero st hMprv fun pcPa insn hTr hDec => ?_
  rw [hb, ht] at hTr
  cases hTr
  rw [hb] at hDec
  have hDec' : decodeStage3 w = .base insn := hW ▸ hDec
  unfold checkInstrCt at hCt
  rw [hDec'] at hCt
  cases insn <;> first | rfl | cases hCt

theorem checkBlockCt_step_trace_sound_pmp (ws : List (BitVec 32)) :
    ∀ (m m' : TaintMask) (st1 st2 : Stage3State),
      RegLowEquiv m st1 st2 →
      st1.privMode = PRIV_M → st1.halted = false → st1.trapped = false →
      0x80000000 ≤ st1.pc.toNat → st1.pc.toNat + 4 * ws.length ≤ 0x80001000 →
      CtMModePmpReady st1 → CtMModePmpReady st2 →
      ctCodeAt st1.mem st1.pc ws → ctCodeAt st2.mem st2.pc ws →
      ws.all isStraightLineCtStep = true →
      CtLoadsInDram ws st1 →
      st1.mstatus.getLsbD 17 = false → st2.mstatus.getLsbD 17 = false →
      checkBlockCt ws m = some m' →
      collectCtTrace ws.length st1 = collectCtTrace ws.length st2 ∧
      RegLowEquiv m' (runStage3 ws.length st1) (runStage3 ws.length st2) ∧
      (runStage3 ws.length st1).pc = st1.pc + BitVec.ofNat 64 (4 * ws.length) ∧
      (runStage3 ws.length st1).mem = st1.mem ∧ (runStage3 ws.length st2).mem = st2.mem ∧
      PmpRegsEq (runStage3 ws.length st1) st1 ∧ PmpRegsEq (runStage3 ws.length st2) st2 ∧
      (runStage3 ws.length st1).privMode = PRIV_M ∧
      (runStage3 ws.length st1).halted = false ∧ (runStage3 ws.length st1).trapped = false ∧
      (runStage3 ws.length st1).mstatus.getLsbD 17 = false ∧ (runStage3 ws.length st2).mstatus.getLsbD 17 = false := by
  induction ws with
  | nil =>
    intro m m' st1 st2 hLow hPriv hH hT _ _ _ _ _ _ _ _ hM1 hM2 hCt
    unfold checkBlockCt at hCt; cases hCt
    exact ⟨rfl, hLow, by simp [runStage3], rfl, rfl, pmpRegsEq_refl st1, pmpRegsEq_refl st2, hPriv, hH, hT, hM1, hM2⟩
  | cons w rest ih =>
    intro m m' st1 st2 hLow hPriv hH hT hLo hHi hPmp1 hPmp2 hCode1 hCode2 hAll hDram hM1 hM2 hCt
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases checkBlockCt_cons_step hAll.1 hCt with ⟨m1, hStepCt, hRestCt⟩
    have hW1 : readU32 st1.mem st1.pc = w := by simpa using hCode1 0 w rfl
    have hW2 : readU32 st2.mem st2.pc = w := by simpa using hCode2 0 w rfl
    have hStep :
        stepCtEvent st1 w = stepCtEvent st2 w ∧
        RegLowEquiv m1 (stepStage3 st1) (stepStage3 st2) ∧
        (stepStage3 st1).pc = st1.pc + 4#64 ∧
        (stepStage3 st1).mem = st1.mem ∧ (stepStage3 st2).mem = st2.mem ∧
        PmpRegsEq (stepStage3 st1) st1 ∧ PmpRegsEq (stepStage3 st2) st2 ∧
        (stepStage3 st1).privMode = PRIV_M ∧ (stepStage3 st1).halted = false ∧ (stepStage3 st1).trapped = false := by
      unfold isStraightLineCtStep at hAll
      cases hAlu : isStraightLineCtAlu w with
      | true =>
        exact checkInstrCt_step_alu_sound_pmp m m1 w st1 st2 hLow hPriv hH hT hLo (by simp at hHi; omega) hPmp1 hPmp2 hW1 hW2 hAlu hStepCt
      | false =>
        have hLdB : (match decodeStage3 w with | .base (.ld _ _ _) => true | _ => false) = true := by
          simpa [hAlu] using hAll.1
        cases hdec : decodeStage3 w with
        | base b =>
          rw [hdec] at hLdB
          cases b with
          | ld rd rs1 imm12 =>
            have hd0 : inDramRange (readReg3 st1 rs1 + imm12.signExtend 64) 8 = true :=
              hDram 0 w rd rs1 imm12 rfl hdec
            exact checkInstrCt_step_load_sound_pmp m m1 w rd rs1 imm12 st1 st2 hLow hPriv hH hT hLo
              (by simp at hHi; omega) hPmp1 hPmp2 hW1 hW2 hdec hd0 hM1 hM2 hStepCt
          | _ => simp at hLdB
        | _ => rw [hdec] at hLdB; cases hLdB
    have hCodeRest1 : ctCodeAt (stepStage3 st1).mem (stepStage3 st1).pc rest := by
      rw [hStep.2.2.2.1, hStep.2.2.1]
      intro i wi hwi
      have haddr : st1.pc + 4#64 + BitVec.ofNat 64 (4 * i) = st1.pc + BitVec.ofNat 64 (4 * (i + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr]; exact hCode1 (i + 1) wi hwi
    have hCodeRest2 : ctCodeAt (stepStage3 st2).mem (stepStage3 st2).pc rest := by
      rw [hStep.2.2.2.2.1, ← hStep.2.1.1, hStep.2.2.1, hLow.1]
      intro i wi hwi
      have haddr : st2.pc + 4#64 + BitVec.ofNat 64 (4 * i) = st2.pc + BitVec.ofNat 64 (4 * (i + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr]; exact hCode2 (i + 1) wi hwi
    have hDramRest : CtLoadsInDram rest (stepStage3 st1) := fun i wi rd rs1 imm hwi hdec =>
      hDram (i + 1) wi rd rs1 imm hwi hdec
    have hPc1ToNat : (stepStage3 st1).pc.toNat = st1.pc.toNat + 4 := by
      rw [hStep.2.2.1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; simp at hHi; omega
    have hRec := ih m1 m' (stepStage3 st1) (stepStage3 st2) hStep.2.1
      hStep.2.2.2.2.2.2.2.1 hStep.2.2.2.2.2.2.2.2.1 hStep.2.2.2.2.2.2.2.2.2
      (by omega) (by simp at hHi; omega)
      (ctMModePmpReady_of_pmpRegsEq hStep.2.2.2.2.2.1 hPmp1)
      (ctMModePmpReady_of_pmpRegsEq hStep.2.2.2.2.2.2.1 hPmp2)
      hCodeRest1 hCodeRest2 hAll.2 hDramRest
      (checkInstrCt_step_mprv m m1 w st1 hStepCt hPriv hLo (by simp at hHi; omega) hPmp1 hW1 hM1)
      (checkInstrCt_step_mprv m m1 w st2 hStepCt (hLow.2.2.1.symm.trans hPriv) (hLow.1 ▸ hLo)
        (by rw [← hLow.1]; simp at hHi; omega) hPmp2 hW2 hM2) hRestCt
    refine ⟨by simp only [List.length_cons, collectCtTrace, hW1, hW2, hStep.1, hRec.1],
            by simp only [List.length_cons, runStage3]; exact hRec.2.1,
            ?_,
            by simp only [List.length_cons, runStage3]; rw [hRec.2.2.2.1, hStep.2.2.2.1],
            by simp only [List.length_cons, runStage3]; rw [hRec.2.2.2.2.1, hStep.2.2.2.2.1],
            by simp only [List.length_cons, runStage3]; exact pmpRegsEq_trans hRec.2.2.2.2.2.1 hStep.2.2.2.2.2.1,
            by simp only [List.length_cons, runStage3]; exact pmpRegsEq_trans hRec.2.2.2.2.2.2.1 hStep.2.2.2.2.2.2.1,
            by simp only [List.length_cons, runStage3]; exact hRec.2.2.2.2.2.2.2.1,
            by simp only [List.length_cons, runStage3]; exact hRec.2.2.2.2.2.2.2.2.1,
            by simp only [List.length_cons, runStage3]; exact hRec.2.2.2.2.2.2.2.2.2⟩
    simp only [List.length_cons, runStage3]
    rw [hRec.2.2.1, hStep.2.2.1]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem checkBlockCt_step_trace_sound (ws : List (BitVec 32)) :
    ∀ (m m' : TaintMask) (st1 st2 : Stage3State),
      RegLowEquiv m st1 st2 →
      st1.privMode = PRIV_M → st1.halted = false → st1.trapped = false →
      0x80000000 ≤ st1.pc.toNat → st1.pc.toNat + 4 * ws.length ≤ 0x80001000 →
      st1.pmpcfg0 = 0#64 → st2.pmpcfg0 = 0#64 →
      ctCodeAt st1.mem st1.pc ws → ctCodeAt st2.mem st2.pc ws →
      ws.all isStraightLineCtStep = true →
      CtLoadsInDram ws st1 →
      st1.mstatus.getLsbD 17 = false → st2.mstatus.getLsbD 17 = false →
      checkBlockCt ws m = some m' →
      collectCtTrace ws.length st1 = collectCtTrace ws.length st2 ∧
      RegLowEquiv m' (runStage3 ws.length st1) (runStage3 ws.length st2) ∧
      (runStage3 ws.length st1).pc = st1.pc + BitVec.ofNat 64 (4 * ws.length) ∧
      (runStage3 ws.length st1).mem = st1.mem ∧ (runStage3 ws.length st2).mem = st2.mem ∧
      (runStage3 ws.length st1).pmpcfg0 = 0#64 ∧ (runStage3 ws.length st2).pmpcfg0 = 0#64 ∧
      (runStage3 ws.length st1).privMode = PRIV_M ∧
      (runStage3 ws.length st1).halted = false ∧ (runStage3 ws.length st1).trapped = false := by
  intro m m' st1 st2 hLow hPriv hH hT hLo hHi hPmp1 hPmp2 hCode1 hCode2 hAll hDram hM1 hM2 hCt
  have h := checkBlockCt_step_trace_sound_pmp ws m m' st1 st2 hLow hPriv hH hT hLo hHi
    (ctMModePmpReady_of_pmpOff st1 hPmp1) (ctMModePmpReady_of_pmpOff st2 hPmp2)
    hCode1 hCode2 hAll hDram hM1 hM2 hCt
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
         h.2.2.2.2.2.1.1.trans hPmp1, h.2.2.2.2.2.2.1.1.trans hPmp2,
         h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

/-- **Generalized Dynamic Multi-Iteration Constant-Time Loop Trace Soundness (`checkLoopCt_sound_pmp`):**
    Holds under ANY `CtMModePmpReady` configuration (unlocked PMP, Stage-1 locked PMP, or
    7-entry locked Stage-3 `stage3PmpActive` with arbitrary `satp` — Bare or active Sv39!).
    The loop starts at a multiple of 4 (`hAlign`), as every program counter of the machine does. -/
theorem checkLoopCt_sound_pmp (mInit mInv : TaintMask) (preBody : List (BitVec 32)) (backBranch : BitVec 32)
    (hLoop : checkLoopCt mInit mInv preBody backBranch = true)
    (iters : Nat) (basePc : BitVec 64) (st1 st2 : Stage3State)
    (hLowInit : RegLowEquiv mInit st1 st2)
    (hPcBase : st1.pc = basePc) (hAlign : jumpMisaligned basePc = false)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ basePc.toNat)
    (hHi : basePc.toNat + 4 * (preBody.length + 1) ≤ 0x80001000)
    (hPmp1 : CtMModePmpReady st1) (hPmp2 : CtMModePmpReady st2)
    (hCode1 : ctCodeAt st1.mem basePc (preBody ++ [backBranch]))
    (hCode2 : ctCodeAt st2.mem basePc (preBody ++ [backBranch]))
    (hMprv1 : st1.mstatus.getLsbD 17 = false) (hMprv2 : st2.mstatus.getLsbD 17 = false)
    (hLoads : ∀ j < iters, CtLoadsInDram preBody (runStage3 (j * (preBody.length + 1)) st1))
    (hBack : ∀ j, j + 1 < iters → (runStage3 ((j + 1) * (preBody.length + 1)) st1).pc = basePc) :
    collectCtTrace (iters * (preBody.length + 1)) st1 =
      collectCtTrace (iters * (preBody.length + 1)) st2 ∧
    RegLowEquiv mInv (runStage3 (iters * (preBody.length + 1)) st1)
                     (runStage3 (iters * (preBody.length + 1)) st2) := by
  unfold checkLoopCt at hLoop
  simp only [Bool.and_eq_true] at hLoop
  rcases hLoop with ⟨⟨⟨hSubInit, hAllStep⟩, hBrOff⟩, hBodyCheck⟩
  cases hPreCt : checkBlockCt preBody mInv with
  | none => rw [hPreCt] at hBodyCheck; cases hBodyCheck
  | some mEnd =>
    rw [hPreCt] at hBodyCheck
    dsimp only at hBodyCheck
    cases hBrCt : checkInstrCt mEnd backBranch with
    | none => rw [hBrCt] at hBodyCheck; cases hBodyCheck
    | some mAfter =>
      rw [hBrCt] at hBodyCheck
      dsimp only at hBodyCheck
      have hSubAfter : taintSubset mAfter mInv = true := hBodyCheck
      have hCodePre : ∀ mem, ctCodeAt mem basePc (preBody ++ [backBranch]) → ctCodeAt mem basePc preBody :=
        fun mem hc i wi hwi =>
          hc i wi (by rw [List.getElem?_append_left (by
            have := List.getElem?_eq_some_iff.mp hwi; rcases this with ⟨h, _⟩; exact h)]; exact hwi)
      suffices hInv :
          ∀ n (s1 s2 : Stage3State),
            RegLowEquiv mInv s1 s2 →
            s1.pc = basePc → s1.privMode = PRIV_M → s1.halted = false → s1.trapped = false →
            CtMModePmpReady s1 → CtMModePmpReady s2 →
            s1.mstatus.getLsbD 17 = false → s2.mstatus.getLsbD 17 = false →
            ctCodeAt s1.mem basePc (preBody ++ [backBranch]) →
            ctCodeAt s2.mem basePc (preBody ++ [backBranch]) →
            (∀ j < n, CtLoadsInDram preBody (runStage3 (j * (preBody.length + 1)) s1)) →
            (∀ j, j + 1 < n → (runStage3 ((j + 1) * (preBody.length + 1)) s1).pc = basePc) →
            collectCtTrace (n * (preBody.length + 1)) s1 =
              collectCtTrace (n * (preBody.length + 1)) s2 ∧
            RegLowEquiv mInv (runStage3 (n * (preBody.length + 1)) s1)
                             (runStage3 (n * (preBody.length + 1)) s2) by
        exact hInv iters st1 st2 (regLowEquiv_mono hSubInit hLowInit) hPcBase hPriv hH hT
          hPmp1 hPmp2 hMprv1 hMprv2 hCode1 hCode2 hLoads hBack
      intro n
      induction n with
      | zero =>
        intro s1 s2 hL _ _ _ _ _ _ _ _ _ _ _ _
        simp only [Nat.zero_mul]
        exact ⟨rfl, hL⟩
      | succ k ih =>
        intro s1 s2 hL hpc hp hh ht hpm1 hpm2 hm1 hm2 hc1 hc2 hLd hBk
        have hCode1Pre : ctCodeAt s1.mem s1.pc preBody := by rw [hpc]; exact hCodePre s1.mem hc1
        have hCode2Pre : ctCodeAt s2.mem s2.pc preBody := by rw [← hL.1, hpc]; exact hCodePre s2.mem hc2
        have hLoS : 0x80000000 ≤ s1.pc.toNat := by rw [hpc]; exact hLo
        have hHiS : s1.pc.toNat + 4 * preBody.length ≤ 0x80001000 := by rw [hpc]; omega
        have hLd0 : CtLoadsInDram preBody s1 := by
          have h0 := hLd 0 (Nat.zero_lt_succ k)
          simp only [Nat.zero_mul, runStage3] at h0
          exact h0
        have hPre := checkBlockCt_step_trace_sound_pmp preBody mInv mEnd s1 s2 hL hp hh ht hLoS hHiS
          hpm1 hpm2 hCode1Pre hCode2Pre hAllStep hLd0 hm1 hm2 hPreCt
        let b1 := runStage3 preBody.length s1
        let b2 := runStage3 preBody.length s2
        have hBrW1 : readU32 b1.mem b1.pc = backBranch := by
          rw [hPre.2.2.2.1, hPre.2.2.1, hpc]; exact hc1 preBody.length backBranch (by simp)
        have hBrW2 : readU32 b2.mem b2.pc = backBranch := by
          rw [hPre.2.2.2.2.1, ← hPre.2.1.1, hPre.2.2.1, hpc]; exact hc2 preBody.length backBranch (by simp)
        have hB1PcNat : b1.pc.toNat = basePc.toNat + 4 * preBody.length := by
          rw [hPre.2.2.1, hpc]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hPmpB1 : CtMModePmpReady b1 := ctMModePmpReady_of_pmpRegsEq hPre.2.2.2.2.2.1 hpm1
        have hPmpB2 : CtMModePmpReady b2 := ctMModePmpReady_of_pmpRegsEq hPre.2.2.2.2.2.2.1 hpm2
        have hBr := checkInstrCt_step_branch_sound_pmp mEnd mAfter backBranch
          (-(BitVec.ofNat 64 (4 * preBody.length))) b1 b2 hPre.2.1
          hPre.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.1 hPre.2.2.2.2.2.2.2.2.2.1
          (by omega) (by omega) hPmpB1 hPmpB2 hBrW1 hBrW2 hBrOff
          (by
            rw [show b1.pc + -(BitVec.ofNat 64 (4 * preBody.length)) = basePc by
              rw [show b1.pc = s1.pc + BitVec.ofNat 64 (4 * preBody.length) from hPre.2.2.1, hpc,
                BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]]
            exact hAlign)
          hBrCt
        have hOneTrace : collectCtTrace (preBody.length + 1) s1 = collectCtTrace (preBody.length + 1) s2 := by
          rw [collectCtTrace_add preBody.length 1 s1, collectCtTrace_add preBody.length 1 s2, hPre.1]
          congr 1
          change [stepCtEvent b1 (readU32 b1.mem b1.pc)] = [stepCtEvent b2 (readU32 b2.mem b2.pc)]
          rw [hBrW1, hBrW2, hBr.2.1]
        have hOneLow : RegLowEquiv mInv (runStage3 (preBody.length + 1) s1) (runStage3 (preBody.length + 1) s2) := by
          rw [runStage3_add preBody.length 1 s1, runStage3_add preBody.length 1 s2]
          exact regLowEquiv_mono hSubAfter hBr.2.2.1
        cases k with
        | zero =>
          simpa using And.intro hOneTrace hOneLow
        | succ k' =>
          have hSplitMul : (k' + 2) * (preBody.length + 1) = (preBody.length + 1) + (k' + 1) * (preBody.length + 1) := by
            rw [Nat.succ_mul, Nat.add_comm]
          let n1 := runStage3 (preBody.length + 1) s1
          let n2 := runStage3 (preBody.length + 1) s2
          have hN1Eq : n1 = stepStage3 b1 := by simp only [n1, b1, runStage3_add]; rfl
          have hN2Eq : n2 = stepStage3 b2 := by simp only [n2, b2, runStage3_add]; rfl
          have hN1Pc : n1.pc = basePc := by
            have := hBk 0 (by omega); simpa [n1] using this
          have hN1Mem : n1.mem = s1.mem := by rw [hN1Eq, hBr.2.2.2.2.1, hPre.2.2.2.1]
          have hN2Mem : n2.mem = s2.mem := by rw [hN2Eq, hBr.2.2.2.2.2.1, hPre.2.2.2.2.1]
          have hLdNext : ∀ j < k' + 1, CtLoadsInDram preBody (runStage3 (j * (preBody.length + 1)) n1) := by
            intro j hj
            have hidx : (j + 1) * (preBody.length + 1) = (preBody.length + 1) + j * (preBody.length + 1) := by
              rw [Nat.succ_mul, Nat.add_comm]
            have hst : runStage3 (j * (preBody.length + 1)) n1 = runStage3 ((j + 1) * (preBody.length + 1)) s1 := by
              simp only [n1, ← runStage3_add, ← hidx]
            rw [hst]; exact hLd (j + 1) (by omega)
          have hBkNext : ∀ j, j + 1 < k' + 1 → (runStage3 ((j + 1) * (preBody.length + 1)) n1).pc = basePc := by
            intro j hj
            have hidx : (j + 2) * (preBody.length + 1) = (preBody.length + 1) + (j + 1) * (preBody.length + 1) := by
              rw [Nat.succ_mul, Nat.add_comm]
            have hst : runStage3 ((j + 1) * (preBody.length + 1)) n1 = runStage3 ((j + 2) * (preBody.length + 1)) s1 := by
              simp only [n1, ← runStage3_add, ← hidx]
            rw [hst]; exact hBk (j + 1) (by omega)
          have hRest := ih n1 n2 hOneLow hN1Pc
            (by rw [hN1Eq]; exact hBr.2.2.2.2.2.2.2.2.1)
            (by rw [hN1Eq]; exact hBr.2.2.2.2.2.2.2.2.2.1)
            (by rw [hN1Eq]; exact hBr.2.2.2.2.2.2.2.2.2.2)
            (by rw [hN1Eq]; exact ctMModePmpReady_of_pmpRegsEq hBr.2.2.2.2.2.2.1 hPmpB1)
            (by rw [hN2Eq]; exact ctMModePmpReady_of_pmpRegsEq hBr.2.2.2.2.2.2.2.1 hPmpB2)
            (by rw [hN1Eq]; exact checkInstrCt_step_mprv mEnd mAfter backBranch b1 hBrCt hPre.2.2.2.2.2.2.2.1
                    (by omega) (by omega) hPmpB1 hBrW1 hPre.2.2.2.2.2.2.2.2.2.2.1)
            (by rw [hN2Eq]; exact checkInstrCt_step_mprv mEnd mAfter backBranch b2 hBrCt
                    (hPre.2.1.2.2.1.symm.trans hPre.2.2.2.2.2.2.2.1) (by have h : b1.pc.toNat = b2.pc.toNat := congrArg BitVec.toNat hPre.2.1.1; omega)
                    (by have h : b1.pc.toNat = b2.pc.toNat := congrArg BitVec.toNat hPre.2.1.1; omega) hPmpB2 hBrW2 hPre.2.2.2.2.2.2.2.2.2.2.2)
            (by rw [hN1Mem]; exact hc1)
            (by rw [hN2Mem]; exact hc2)
            hLdNext hBkNext
          constructor
          · rw [hSplitMul, collectCtTrace_add (preBody.length + 1) _ s1, collectCtTrace_add (preBody.length + 1) _ s2, hOneTrace, hRest.1]
          · rw [hSplitMul, runStage3_add (preBody.length + 1) _ s1, runStage3_add (preBody.length + 1) _ s2]; exact hRest.2

/-- **Dynamic Multi-Iteration Constant-Time Loop Trace Soundness (`checkLoopCt_sound`):**
    If `checkLoopCt mInit mInv preBody backBranch = true`, then across ANY public iteration
    count `iters : Nat` where `st1`'s public load addresses stay in DRAM and iterations
    `0 .. iters - 2` take the back-edge to `basePc`, ANY partner state `st2` low-equivalent
    under `mInit` (with ARBITRARY differing secret keys, accumulators, AND secret message RAM!)
    automatically takes the EXACT same branch decisions, emits a BIT-IDENTICAL
    `iters * (preBody.length + 1)`-cycle `collectCtTrace`, and ends in `RegLowEquiv mInv`. -/
theorem checkLoopCt_sound (mInit mInv : TaintMask) (preBody : List (BitVec 32)) (backBranch : BitVec 32)
    (hLoop : checkLoopCt mInit mInv preBody backBranch = true)
    (iters : Nat) (basePc : BitVec 64) (st1 st2 : Stage3State)
    (hLowInit : RegLowEquiv mInit st1 st2)
    (hPcBase : st1.pc = basePc) (hAlign : jumpMisaligned basePc = false)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ basePc.toNat)
    (hHi : basePc.toNat + 4 * (preBody.length + 1) ≤ 0x80001000)
    (hPmp1 : st1.pmpcfg0 = 0#64) (hPmp2 : st2.pmpcfg0 = 0#64)
    (hCode1 : ctCodeAt st1.mem basePc (preBody ++ [backBranch]))
    (hCode2 : ctCodeAt st2.mem basePc (preBody ++ [backBranch]))
    (hMprv1 : st1.mstatus.getLsbD 17 = false) (hMprv2 : st2.mstatus.getLsbD 17 = false)
    (hLoads : ∀ j < iters, CtLoadsInDram preBody (runStage3 (j * (preBody.length + 1)) st1))
    (hBack : ∀ j, j + 1 < iters → (runStage3 ((j + 1) * (preBody.length + 1)) st1).pc = basePc) :
    collectCtTrace (iters * (preBody.length + 1)) st1 =
      collectCtTrace (iters * (preBody.length + 1)) st2 ∧
    RegLowEquiv mInv (runStage3 (iters * (preBody.length + 1)) st1)
                     (runStage3 (iters * (preBody.length + 1)) st2) :=
  checkLoopCt_sound_pmp mInit mInv preBody backBranch hLoop iters basePc st1 st2 hLowInit
    hPcBase hAlign hPriv hH hT hLo hHi
    (ctMModePmpReady_of_pmpOff st1 hPmp1) (ctMModePmpReady_of_pmpOff st2 hPmp2)
    hCode1 hCode2 hMprv1 hMprv2 hLoads hBack

/-- **Locked Stage-3 PMP Loop CT Corollary (`checkLoopCt_sound_stage3Pmp`):**
    Direct specialization of `checkLoopCt_sound_pmp` to active 7-entry locked Stage-3 PMP
    (`stage3PmpActive`) with arbitrary `satp` (Bare or live Sv39). -/
theorem checkLoopCt_sound_stage3Pmp (mInit mInv : TaintMask) (preBody : List (BitVec 32)) (backBranch : BitVec 32)
    (hLoop : checkLoopCt mInit mInv preBody backBranch = true)
    (iters : Nat) (basePc : BitVec 64) (st1 st2 : Stage3State)
    (hLowInit : RegLowEquiv mInit st1 st2)
    (hPcBase : st1.pc = basePc) (hAlign : jumpMisaligned basePc = false)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ basePc.toNat)
    (hHi : basePc.toNat + 4 * (preBody.length + 1) ≤ 0x80001000)
    (hPmp1 : stage3PmpActive st1) (hPmp2 : stage3PmpActive st2)
    (hCode1 : ctCodeAt st1.mem basePc (preBody ++ [backBranch]))
    (hCode2 : ctCodeAt st2.mem basePc (preBody ++ [backBranch]))
    (hMprv1 : st1.mstatus.getLsbD 17 = false) (hMprv2 : st2.mstatus.getLsbD 17 = false)
    (hLoads : ∀ j < iters, CtLoadsInDram preBody (runStage3 (j * (preBody.length + 1)) st1))
    (hBack : ∀ j, j + 1 < iters → (runStage3 ((j + 1) * (preBody.length + 1)) st1).pc = basePc) :
    collectCtTrace (iters * (preBody.length + 1)) st1 =
      collectCtTrace (iters * (preBody.length + 1)) st2 ∧
    RegLowEquiv mInv (runStage3 (iters * (preBody.length + 1)) st1)
                     (runStage3 (iters * (preBody.length + 1)) st2) :=
  checkLoopCt_sound_pmp mInit mInv preBody backBranch hLoop iters basePc st1 st2 hLowInit
    hPcBase hAlign hPriv hH hT hLo hHi
    (ctMModePmpReady_of_stage3PmpActive st1 hPmp1) (ctMModePmpReady_of_stage3PmpActive st2 hPmp2)
    hCode1 hCode2 hMprv1 hMprv2 hLoads hBack

/-! ### Section 5: Kernel-Verified Rejected Constant-Time Mutants (Negative Witnesses) -/

/-- Canonical secret mask marking `a0` (`x10`) secret (e.g. secret key or plaintext byte). -/
def SECRET_A0_MASK : TaintMask := taintMaskOf [10#5]

/-- Mutant 1 (REJECTED): secret-dependent conditional branch `bne a0, zero, +8`. -/
theorem mutant_secret_branch_rejected :
    checkInstrCt SECRET_A0_MASK (encBne 10#5 0#5 8#13) = none := by
  decide

/-- Mutant 2 (REJECTED): secret-indexed memory load `ld t0, 0(a0)` (S-box cache-timing leak). -/
theorem mutant_secret_load_addr_rejected :
    checkInstrCt SECRET_A0_MASK (encLd 5#5 10#5 0#12) = none := by
  decide

/-- Mutant 3 (REJECTED): secret-indexed memory store `sd a0, t0, 0` (`rs1 = a0` address). -/
theorem mutant_secret_store_addr_rejected :
    checkInstrCt SECRET_A0_MASK (encSd 10#5 5#5 0#12) = none := by
  decide

/-- Mutant 4 (REJECTED): variable-latency unsigned division `divu a0, a0, a1` on secret `a0`. -/
theorem mutant_secret_divu_rejected :
    checkInstrCt SECRET_A0_MASK (encDivu 10#5 10#5 11#5) = none := by
  decide

/-- Mutant 5 (REJECTED): variable-latency unsigned remainder `remu a0, a0, a1` on secret `a0`. -/
theorem mutant_secret_remu_rejected :
    checkInstrCt SECRET_A0_MASK (encRemu 10#5 10#5 11#5) = none := by
  decide

/-- Mutant 6 (REJECTED): secret-dependent indirect jump `jalr zero, 0(a0)`. -/
theorem mutant_secret_jalr_rejected :
    checkInstrCt SECRET_A0_MASK (encJalr 0#5 10#5 0#12) = none := by
  decide

/-- Mutant 7 (REJECTED): transitive taint propagation (`add t0, a0, a1` followed by `beq t0, zero, +8`). -/
theorem mutant_transitive_taint_branch_rejected :
    checkBlockCtOk [encAdd 5#5 10#5 11#5, encBeq 5#5 0#5 8#13] SECRET_A0_MASK = false := by
  decide

/-- Mutant 8 (REJECTED): internal forward branch skipping an untainting `addi a0, x0, 0`
    before a secret branch `bne a0, x0, +8` (structurally blocked by single-exit basic-block rule). -/
theorem mutant_internal_branch_skip_untaint_rejected :
    checkBlockCtOk [encBeq 13#5 0#5 8#13, encAddi 10#5 0#5 0#12, encBne 10#5 0#5 8#13] SECRET_A0_MASK = false := by
  decide

/-- Positive Sanity Witness: a valid single-exit public-counter loop (`addi a3, a3, -1; bne a3, x0, -4`)
    and a valid `ret`-terminated straight-line leaf (`addi a0, a0, 1; ret`) are both accepted while
    `a0` holds secret key material. -/
theorem public_loop_branch_and_ret_accepted :
    checkLoopCt SECRET_A0_MASK SECRET_A0_MASK [encAddi 13#5 13#5 (-1#12)] (encBne 13#5 0#5 (-4#13)) = true ∧
    checkBlockCtOk [encAddi 10#5 10#5 1#12, 0x00008067#32] SECRET_A0_MASK = true := by
  decide

/-- Non-vacuity witness (`CNL-20261209-F1FD` Layer 3): concrete `Stage3State` instances witness
    standalone `CtMModePmpReady` across all three M-mode PMP regimes — unlocked reset PMP
    (`pmpcfg0 = 0`), locked Stage-1 PMP (`STAGE1_PMPCFG0`), and live 7-entry locked Stage-3 PMP
    (`stage3PmpActive`) paired with a non-zero active Sv39 `satp`. -/
theorem nonvacuous_ctMModePmpReady_witness :
    ∃ stOff st1 st3 : Stage3State,
      stOff.pmpcfg0 = 0#64 ∧ CtMModePmpReady stOff ∧
      st1.pmpcfg0 = STAGE1_PMPCFG0 ∧ st1.pmpaddr0 = STAGE1_PMPADDR0 ∧ CtMModePmpReady st1 ∧
      stage3PmpActive st3 ∧ st3.satp ≠ 0#64 ∧ CtMModePmpReady st3 := by
  let stOff : Stage3State := {}
  let st1 : Stage3State := { pmpcfg0 := STAGE1_PMPCFG0, pmpaddr0 := STAGE1_PMPADDR0 }
  let st3 : Stage3State := {
    pmpcfg0 := STAGE3_PMPCFG0,
    pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1,
    pmpaddr2 := STAGE3_PMPADDR2, pmpaddr3 := STAGE3_PMPADDR3,
    pmpaddr4 := STAGE3_PMPADDR4, pmpaddr5 := STAGE3_PMPADDR5,
    pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7,
    satp := 0x8000000000080006#64
  }
  refine ⟨stOff, st1, st3, rfl, ctMModePmpReady_of_pmpOff stOff rfl,
    rfl, rfl, ctMModePmpReady_of_stage1Pmp st1 rfl rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide,
    ctMModePmpReady_of_stage3PmpActive st3 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end PhysProofISA.ConstTime
