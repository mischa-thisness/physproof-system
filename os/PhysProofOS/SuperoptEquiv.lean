import PhysProofISA.Rv64Isa
import PhysProofISA.Sv39Mmu
import PhysProofISA.Stage3Isa
import PhysProofISA.ItsCrypto
import PhysProofISA.ConstTime
import PhysProofOS.P61Rv64Mac
import PhysProofOS.RustcValidation
import PhysProofOS.RustcCryptoValidation

/-!
# PhysProofOS.SuperoptEquiv — Universal Bare-Metal RV64GC Superoptimization & Constant-Time Certification

Deterministic, zero-LLM equivalence templates and universally quantified pure-kernel proofs
bridging live `rustc 1.100.0` machine code, branchless constant-time superoptimizations, and
`PhysProofISA.ConstTime` leakage certification over `PhysProofISA.Stage3Isa`:

1. **Universal Equivalence 1 (`rustc_wc_mac_block_equiv_p61_routine`):**
   Live `rustc 1.100.0` `rv64_wc_mac_block` (48 insns / 192 B) ≡ superoptimized branchless
   `P61Rv64Mac.wcMac61Routine` (21 insns / 84 B, **-56.25% code size**) for ALL `k1, k2, msg : Fin P61`,
   with both routines certified constant-time under `PhysProofISA.ConstTime`.
2. **Universal Equivalence 2 (`sv39_pte_leaf_branchless_superopt_equiv`):**
   Live `rustc 1.100.0` `rv64_sv39_pte_is_valid_leaf` (12 insns / 48 B, 2 `bne` conditional branches,
   3 return paths — REJECTED by `ConstTime.checkBlockCt` when `pte` is secret) ≡ 6-instruction
   branchless bit-table superoptimization `sv39_pte_is_valid_leaf_branchless_words`
   (6 insns / 24 B, **-50.0% code size**, 0 branches, 1 return path — ACCEPTED by `ConstTime`)
   universally for ALL $2^{64}$ `pte : BitVec 64`!
3. **Multi-Block Horner `wcPolyHash` Loop Verification & Dynamic CT Trace Soundness (`horner_mac61_loop_ct_cert`, `hornerMac61LoopBody_step_exact`, `hornerMac61LoopBody_eq_wcPolyHash`, `horner_mac61_loop_ct_trace_equiv`):**
   Verifies a 27-instruction (`108 B`) single-exit RV64I+M Horner loop (`a0 = acc`, `a1 = k1` preserved,
   `a2 = loaded m_i`, public pointer `a3`, public block count `a4`) BOTH functionally against
   `PhysProofISA.ItsCrypto.wcPolyHash P61` for arbitrary non-empty block arrays AND dynamically for
   bit-identical `collectCtTrace` across differing secret keys and message RAM via `ConstTime.checkLoopCt_sound`.
4. **Full Dynamic Leaf CT Trace Soundness, `SysFramePreserved` (`uartTx`/CSR) Tightening & 9 Kernel-Verified Rejected Equivalence Mutants:**
   Proves dynamic `collectCtTrace` equivalence (including `ret` `jalrTarget` and locked-PMP
   `CtMModePmpReady`) for `sv39_pte_is_valid_leaf_branchless`, `rv64_vault_otp_seal_byte`, and
   `rv64_wc_mac_block` via `ConstTime.checkLeafCt_trace_sound{_pmp}`, plus 9 explicit counterexample
   proofs rejecting reserved-RW Sv39 table corruption, skipped OTP XOR, dropped additive MAC mask
   `k2`, zeroed RV64M `mulhu` high-product fold, callee-saved `s0` clobber, data-memory clobber,
   rogue UART0 TX write, rogue `mtvec` CSR write, and rogue `pmpcfg0` CSR write.

Verified strictly in the pure Lean 4 kernel: **0 `sorryAx`**, **0 `Lean.ofReduceBool` /
`bv_decide` / `native_decide`**, **0 custom axioms** (`⊆ [propext, Classical.choice, Quot.sound]`).
-/

namespace PhysProofOS.SuperoptEquiv

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.ItsCrypto
open PhysProofISA.ConstTime
open PhysProofOS.P61Rv64Mac
open PhysProofOS.RustcValidation
open PhysProofOS.RustcCryptoValidation

/-! ### Section 1: Strengthened C-ABI Frame-Preserving Equivalence & CT-Composable Templates -/

/-- RISC-V LP64 psABI preserved register set: return address `ra` (`x1`), stack pointer `sp`
    (`x2`), global/thread pointers `gp`/`tp` (`x3`/`x4`), `s0`/`fp` (`x8`), `s1` (`x9`),
    and `s2..s11` (`x18..x27`). -/
def isCalleeSavedReg (r : BitVec 5) : Bool :=
  r == 1#5 || r == 2#5 || r == 3#5 || r == 4#5 || r == 8#5 || r == 9#5 ||
  (18#5 <= r && r <= 27#5)

/-- Empty write footprint (`fun _ => false`): asserts exact byte-for-byte memory invariance
    across the entire 64-bit address space. -/
def NoMemWrites : BitVec 64 → Bool := fun _ => false

/-- Data-memory frame invariance outside an explicitly declared byte write footprint. -/
def MemPreservedOutside (writeFootprint : BitVec 64 → Bool)
    (mem0 mem1 : BitVec 64 → BitVec 8) : Prop :=
  ∀ a : BitVec 64, writeFootprint a = false → mem1 a = mem0 a

/-- Peripheral (`uartTx`) and privileged CSR (`privMode`, `pmpcfg0`, `satp`, `mtvec`)
    frame invariance across bare-metal RV64GC execution. Catches covert MMIO UART exfiltration
    and silent privileged CSR hijacks that leave DRAM memory and GPRs untouched. -/
def SysFramePreserved (st0 st1 : Stage3State) : Prop :=
  st1.uartTx = st0.uartTx ∧
  st1.privMode = st0.privMode ∧
  st1.pmpcfg0 = st0.pmpcfg0 ∧
  st1.satp = st0.satp ∧
  st1.mtvec = st0.mtvec

theorem sysFramePreserved_refl (st : Stage3State) : SysFramePreserved st st :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sysFramePreserved_trans {a b c : Stage3State}
    (h1 : SysFramePreserved a b) (h2 : SysFramePreserved b c) :
    SysFramePreserved a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩

/-- Template 1 (`LeafFuncEquiv`): two bare-metal RV64GC leaf functions return cleanly to
    `RET_ADDR` (`trapped = false`, `halted = false`), agree on `outReg`, preserve all LP64 psABI
    preserved registers (`ra, sp, gp, tp, s0..s11`), and preserve data memory outside
    `writeFootprint` for every caller register bank satisfying `Pre`.
    Kept 10-conjunct backwards-compatible for auto-generated `SuperoptCerts.lean`; see
    `LeafFuncAbiEquiv` / `LeafFuncSysCtEquiv` for strengthened `uartTx` + privileged CSR invariance. -/
def LeafFuncEquiv (progA progB : List (BitVec 32)) (fuelA fuelB : Nat)
    (outReg : BitVec 5) (Pre : (BitVec 5 → BitVec 64) → Prop)
    (writeFootprint : BitVec 64 → Bool := NoMemWrites) : Prop :=
  ∀ regs : BitVec 5 → BitVec 64, Pre regs →
    let initA := mkRv64CallState progA regs
    let initB := mkRv64CallState progB regs
    let stA := execRv64Func fuelA initA
    let stB := execRv64Func fuelB initB
    stA.pc = RustcValidation.RET_ADDR ∧ stB.pc = RustcValidation.RET_ADDR ∧
    stA.trapped = false ∧ stB.trapped = false ∧
    stA.halted = false ∧ stB.halted = false ∧
    readReg3 stA outReg = readReg3 stB outReg ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true →
      readReg3 stA r = readReg3 initA r ∧ readReg3 stB r = readReg3 initB r) ∧
    MemPreservedOutside writeFootprint initA.mem stA.mem ∧
    MemPreservedOutside writeFootprint initB.mem stB.mem

/-- Tightened Template 1b (`LeafFuncAbiEquiv`): strengthens `LeafFuncEquiv` with full
    peripheral (`uartTx`) and privileged CSR (`privMode`, `pmpcfg0`, `satp`, `mtvec`)
    frame invariance (`SysFramePreserved`) across both `progA` and `progB`. -/
def LeafFuncAbiEquiv (progA progB : List (BitVec 32)) (fuelA fuelB : Nat)
    (outReg : BitVec 5) (Pre : (BitVec 5 → BitVec 64) → Prop)
    (writeFootprint : BitVec 64 → Bool := NoMemWrites) : Prop :=
  LeafFuncEquiv progA progB fuelA fuelB outReg Pre writeFootprint ∧
  (∀ regs : BitVec 5 → BitVec 64, Pre regs →
    let initA := mkRv64CallState progA regs
    let initB := mkRv64CallState progB regs
    let stA := execRv64Func fuelA initA
    let stB := execRv64Func fuelB initB
    SysFramePreserved initA stA ∧ SysFramePreserved initB stB)

/-- Template 2 (`StraightLineEquiv` / `StraightLineFrameEquiv`): two straight-line M-mode ROM
    routines executing via `runStage3` do not trap/halt, agree on `outReg`, preserve all C-ABI
    callee-saved registers (`ra, sp, s0..s11`), preserve data memory outside `writeFootprint`,
    AND preserve `uartTx` plus privileged CSRs (`privMode`, `pmpcfg0`, `satp`, `mtvec`). -/
def StraightLineEquiv (progA progB : List (BitVec 32)) (outReg : BitVec 5)
    (Pre : Stage3State → Prop)
    (writeFootprint : BitVec 64 → Bool := NoMemWrites) : Prop :=
  ∀ stA stB : Stage3State,
    Pre stA → Pre stB →
    MModeRomExecReady stA progA → MModeRomExecReady stB progB →
    (∀ r, readReg3 stA r = readReg3 stB r) →
    let endA := runStage3 progA.length stA
    let endB := runStage3 progB.length stB
    endA.trapped = false ∧ endB.trapped = false ∧
    endA.halted = false ∧ endB.halted = false ∧
    readReg3 endA outReg = readReg3 endB outReg ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true →
      readReg3 endA r = readReg3 stA r ∧ readReg3 endB r = readReg3 stB r) ∧
    MemPreservedOutside writeFootprint stA.mem endA.mem ∧
    MemPreservedOutside writeFootprint stB.mem endB.mem ∧
    SysFramePreserved stA endA ∧
    SysFramePreserved stB endB

/-- Alias emphasizing full C-ABI callee-saved, memory, UART, and privileged CSR frame preservation. -/
abbrev StraightLineFrameEquiv := @StraightLineEquiv

/-- Template 3 (`LoopStepCtCert`): a single-entry, single-exit public-control-flow loop
    `(preBody, backBranch)` maintains constant-time taint fixpoint `mInv` starting from `mInit`. -/
def LoopStepCtCert (mInit mInv : TaintMask) (preBody : List (BitVec 32)) (backBranch : BitVec 32) : Prop :=
  checkLoopCt mInit mInv preBody backBranch = true

/-- Template 4 (`LeafFuncAbiCtEquiv`): backwards-compatible composition of `LeafFuncEquiv`
    with static `ConstTime.checkBlockCtOk` and dynamic `collectCtTrace` noninterference for `progB`. -/
def LeafFuncAbiCtEquiv (progA progB : List (BitVec 32)) (fuelA fuelB : Nat)
    (outReg : BitVec 5) (secretMask : TaintMask)
    (Pre : (BitVec 5 → BitVec 64) → Prop)
    (writeFootprint : BitVec 64 → Bool := NoMemWrites) : Prop :=
  LeafFuncEquiv progA progB fuelA fuelB outReg Pre writeFootprint ∧
  checkBlockCtOk progB secretMask = true ∧
  (∀ st1 st2 : Stage3State,
    RegLowEquiv secretMask st1 st2 →
    st1.privMode = PRIV_M → st1.halted = false → st1.trapped = false →
    0x80000000 ≤ st1.pc.toNat → st1.pc.toNat + 4 * progB.length ≤ 0x80001000 →
    st1.pmpcfg0 = 0#64 → st2.pmpcfg0 = 0#64 →
    ctCodeAt st1.mem st1.pc progB → ctCodeAt st2.mem st2.pc progB →
    collectCtTrace progB.length st1 = collectCtTrace progB.length st2)

/-- Tightened Template 4b (`LeafFuncSysCtEquiv`): composes full `LeafFuncAbiEquiv`
    (C-ABI + memory + `uartTx` + privileged CSR `privMode`/`pmpcfg0`/`satp`/`mtvec` invariance)
    with static `ConstTime.checkBlockCtOk` and locked-PMP-aware dynamic `collectCtTrace`
    noninterference (`CtMModePmpReady`, covering `pmpcfg0 = 0`, Stage-1, and Stage-3 locked PMP). -/
def LeafFuncSysCtEquiv (progA progB : List (BitVec 32)) (fuelA fuelB : Nat)
    (outReg : BitVec 5) (secretMask : TaintMask)
    (Pre : (BitVec 5 → BitVec 64) → Prop)
    (writeFootprint : BitVec 64 → Bool := NoMemWrites) : Prop :=
  LeafFuncAbiEquiv progA progB fuelA fuelB outReg Pre writeFootprint ∧
  checkBlockCtOk progB secretMask = true ∧
  (∀ st1 st2 : Stage3State,
    RegLowEquiv secretMask st1 st2 →
    st1.privMode = PRIV_M → st1.halted = false → st1.trapped = false →
    0x80000000 ≤ st1.pc.toNat → st1.pc.toNat + 4 * progB.length ≤ 0x80001000 →
    CtMModePmpReady st1 → CtMModePmpReady st2 →
    ctCodeAt st1.mem st1.pc progB → ctCodeAt st2.mem st2.pc progB →
    collectCtTrace progB.length st1 = collectCtTrace progB.length st2)

/-- Template 5 (`StraightLineFrameCtEquiv`): composes tightened `StraightLineEquiv`
    (C-ABI + memory + `uartTx` + privileged CSR invariance) with static `ConstTime.checkBlockCtOk`
    and locked-PMP-aware dynamic `collectCtTrace` noninterference (`CtMModePmpReady`). -/
def StraightLineFrameCtEquiv (progA progB : List (BitVec 32)) (outReg : BitVec 5)
    (secretMask : TaintMask) (Pre : Stage3State → Prop)
    (writeFootprint : BitVec 64 → Bool := NoMemWrites) : Prop :=
  StraightLineEquiv progA progB outReg Pre writeFootprint ∧
  checkBlockCtOk progB secretMask = true ∧
  (∀ st1 st2 : Stage3State,
    RegLowEquiv secretMask st1 st2 →
    st1.privMode = PRIV_M → st1.halted = false → st1.trapped = false →
    0x80000000 ≤ st1.pc.toNat → st1.pc.toNat + 4 * progB.length ≤ 0x80001000 →
    CtMModePmpReady st1 → CtMModePmpReady st2 →
    ctCodeAt st1.mem st1.pc progB → ctCodeAt st2.mem st2.pc progB →
    collectCtTrace progB.length st1 = collectCtTrace progB.length st2)

theorem leafFuncAbiCtEquiv_of_sysCtEquiv
    {progA progB : List (BitVec 32)} {fuelA fuelB : Nat} {outReg : BitVec 5}
    {secretMask : TaintMask} {Pre : (BitVec 5 → BitVec 64) → Prop}
    {writeFootprint : BitVec 64 → Bool}
    (h : LeafFuncSysCtEquiv progA progB fuelA fuelB outReg secretMask Pre writeFootprint) :
    LeafFuncAbiCtEquiv progA progB fuelA fuelB outReg secretMask Pre writeFootprint :=
  ⟨h.1.1, h.2.1, fun st1 st2 hLow hP hH hT hLo hHi hP1 hP2 hC1 hC2 =>
    h.2.2 st1 st2 hLow hP hH hT hLo hHi
      (ctMModePmpReady_of_pmpOff st1 hP1) (ctMModePmpReady_of_pmpOff st2 hP2) hC1 hC2⟩

/-! ### Section 1b: Reflective Pure-ABI Frame Preservation Soundness (Zero-Bloat Frame Proofs) -/

/-- True iff `w` is `mul`, `mulhu` or a register-only RV64I/W ALU instruction that writes no
    callee-saved register (`!isCalleeSavedReg rd`). These advance `pc := pc + 4` in constant time and
    with zero memory/CSR/trap/halt side effects. The other instructions of the M extension are refused. -/
def isPureStraightLineAbiInstr (w : BitVec 32) : Bool :=
  match decodeStage3 w with
  | .mul rd _ _ | .mulhu rd _ _
  | .addiw rd _ _ | .slliw rd _ _ | .srliw rd _ _ | .sraiw rd _ _
  | .addw rd _ _ | .subw rd _ _ | .sllw rd _ _ | .srlw rd _ _ | .sraw rd _ _
  | .base (.lui rd _) | .base (.auipc rd _)
  | .base (.addi rd _ _) | .base (.slti rd _ _) | .base (.sltiu rd _ _)
  | .base (.xori rd _ _) | .base (.ori rd _ _) | .base (.andi rd _ _)
  | .base (.slli rd _ _) | .base (.srli rd _ _) | .base (.srai rd _ _)
  | .base (.add rd _ _) | .base (.sub rd _ _) | .base (.sll rd _ _)
  | .base (.slt rd _ _) | .base (.sltu rd _ _) | .base (.xor rd _ _)
  | .base (.srl rd _ _) | .base (.sra rd _ _) | .base (.or rd _ _) | .base (.and rd _ _) =>
    !isCalleeSavedReg rd
  | _ => false

/-- True iff `w` satisfies `isPureStraightLineAbiInstr` or is a conditional branch or `ret`
    (`0x00008067 = jalr x0, x1, 0`) that NEVER modifies memory, NEVER halts, NEVER changes
    privilege/PMP, and NEVER writes to any C-ABI callee-saved register (`ra, sp, s0..s11`). -/
def isPureAbiFrameInstr (w : BitVec 32) : Bool :=
  if w == 0x00008067#32 then true
  else if isPureStraightLineAbiInstr w then true
  else
    match decodeStage3 w with
    | .base (.beq _ _ _) | .base (.bne _ _ _)
    | .base (.blt _ _ _) | .base (.bge _ _ _)
    | .base (.bltu _ _ _) | .base (.bgeu _ _ _) => true
    | _ => false

private def pureAbiFrameTargetOk (wordsLen idx : Nat) (w : BitVec 32) : Bool :=
  if !isPureAbiFrameInstr w then false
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

/-- Check that every word in a non-empty `ret`-terminated leaf program `words` is pure
    register/branch/`ret` with in-bounds 4-byte-aligned branch targets and zero callee-saved
    or memory clobbers. -/
def checkLeafAbiFrame (words : List (BitVec 32)) : Bool :=
  (0 < words.length) && (4 * words.length <= 0x0F00) &&
  (List.range words.length).all fun i =>
    match words[i]? with
    | none => false
    | some w => pureAbiFrameTargetOk words.length i w

private theorem writeReg3_preserves_calleeSaved (st : Stage3State) (rd : BitVec 5) (v : BitVec 64)
    (hNotCs : isCalleeSavedReg rd = false) (r : BitVec 5) (hr : isCalleeSavedReg r = true) :
    readReg3 (writeReg3 st rd v) r = readReg3 st r := by
  unfold readReg3 writeReg3
  by_cases hrd0 : (rd == 0#5) = true
  · simp [hrd0]
  · simp only [hrd0, Bool.false_eq_true, ↓reduceIte]
    by_cases hr0 : (r == 0#5) = true
    · simp [hr0]
    · simp only [hr0, Bool.false_eq_true, ↓reduceIte]
      have hne : (r == rd) = false := by
        cases h : (r == rd)
        · rfl
        · have heq := beq_iff_eq.mp h; subst heq; rw [hNotCs] at hr; cases hr
      simp [hne]

private theorem of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · cases h

private theorem evalCtAluStep_of_pureStraightLineAbi (st : Stage3State) (w : BitVec 32)
    (hPure : isPureStraightLineAbiInstr w = true) :
    ∃ rd v, isCalleeSavedReg rd = false ∧ evalCtAluStep st (decodeStage3 w) = some (rd, v) := by
  unfold isPureStraightLineAbiInstr at hPure
  unfold evalCtAluStep
  generalize decodeStage3 w = ins at hPure ⊢
  cases ins with
  | mul rd _ _ | mulhu rd _ _
  | addiw rd _ _ | slliw rd _ _ | srliw rd _ _ | sraiw rd _ _
  | addw rd _ _ | subw rd _ _ | sllw rd _ _ | srlw rd _ _ | sraw rd _ _ =>
    exact ⟨rd, _, of_not_eq_true hPure, rfl⟩
  | mulDiv _ _ _ _ | divu _ _ _ | remu _ _ _ | sfenceVma _ _ | fence | sret => cases hPure
  | base b =>
    cases b with
    | lui rd _ | auipc rd _
    | addi rd _ _ | slti rd _ _ | sltiu rd _ _ | xori rd _ _ | ori rd _ _ | andi rd _ _
    | slli rd _ _ | srli rd _ _ | srai rd _ _
    | add rd _ _ | sub rd _ _ | sll rd _ _ | slt rd _ _ | sltu rd _ _ | xor rd _ _
    | srl rd _ _ | sra rd _ _ | or rd _ _ | and rd _ _ =>
      exact ⟨rd, _, of_not_eq_true hPure, rfl⟩
    | _ => cases hPure

private theorem stepStage3_straightLine_eq_writeReg3 (st : Stage3State) (w : BitVec 32)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmpAllow : ∀ a : BitVec 64, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true)
    (hW : readU32 st.mem st.pc = w)
    (hPure : isPureStraightLineAbiInstr w = true) :
    ∃ rd v, isCalleeSavedReg rd = false ∧
      stepStage3 st = { writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 } := by
  rcases evalCtAluStep_of_pureStraightLineAbi st w hPure with ⟨rd, v, hNotCs, hEval⟩
  exact ⟨rd, v, hNotCs, stepStage3_eq_of_evalCtAluStep_pmpAllow st w rd v hPriv hH hT hLo hHi hPmpAllow hW hEval⟩

private theorem stepStage3_straightLine_abiFrame (st : Stage3State) (w : BitVec 32)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmpAllow : ∀ a : BitVec 64, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true)
    (hW : readU32 st.mem st.pc = w)
    (hPure : isPureStraightLineAbiInstr w = true) :
    (stepStage3 st).pc = st.pc + 4#64 ∧
    (stepStage3 st).mem = st.mem ∧
    (stepStage3 st).privMode = PRIV_M ∧
    (stepStage3 st).pmpcfg0 = st.pmpcfg0 ∧
    (stepStage3 st).halted = false ∧
    (stepStage3 st).trapped = false ∧
    (∀ a, inMModeRom a = true → pmpAllow8 (stepStage3 st) PRIV_M a PMP_X = true) ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 (stepStage3 st) r = readReg3 st r) ∧
    SysFramePreserved st (stepStage3 st) := by
  rcases stepStage3_straightLine_eq_writeReg3 st w hPriv hH hT hLo hHi hPmpAllow hW hPure with ⟨rd, v, hNotCs, hEq⟩
  rw [hEq]
  have hMeta : ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).mem = st.mem ∧
      ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).privMode = st.privMode ∧
      ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).pmpcfg0 = st.pmpcfg0 ∧
      ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).halted = st.halted ∧
      ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).trapped = st.trapped ∧
      (∀ a, pmpAllow8 { writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 } PRIV_M a PMP_X =
            pmpAllow8 st PRIV_M a PMP_X) ∧
      SysFramePreserved st { writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 } := by
    unfold writeReg3 pmpAllow8 SysFramePreserved; by_cases h : rd == 0#5 <;> simp [h]
  refine ⟨rfl, hMeta.1, hMeta.2.1.trans hPriv, hMeta.2.2.1, hMeta.2.2.2.1.trans hH, hMeta.2.2.2.2.1.trans hT,
          fun a ha => (hMeta.2.2.2.2.2.1 a).trans (hPmpAllow a ha), ?_, hMeta.2.2.2.2.2.2⟩
  intro r hr
  have hr1 : readReg3 { writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 } r =
             readReg3 (writeReg3 st rd v) r := by
    unfold readReg3 writeReg3; by_cases h : rd == 0#5 <;> simp [h]
  rw [hr1]
  exact writeReg3_preserves_calleeSaved st rd v hNotCs r hr

/-- Pure-kernel C-ABI & system frame preservation for straight-line M-mode ROM routines executing
    via `runStage3`: preserves `trapped = false`, `halted = false`, all 14 callee-saved registers
    (`ra, sp, s0..s11`), exact data-memory invariance (`MemPreservedOutside NoMemWrites`),
    `uartTx`, and privileged CSRs (`privMode`, `pmpcfg0`, `satp`, `mtvec`). -/
theorem runStage3_preserves_abiFrame (words : List (BitVec 32)) :
    ∀ (st : Stage3State),
      MModeRomExecReady st words →
      words.all isPureStraightLineAbiInstr = true →
      let endSt := runStage3 words.length st
      endSt.trapped = false ∧ endSt.halted = false ∧
      (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 endSt r = readReg3 st r) ∧
      MemPreservedOutside NoMemWrites st.mem endSt.mem ∧
      SysFramePreserved st endSt := by
  induction words with
  | nil =>
    intro st hReady _
    exact ⟨hReady.2.2.1, hReady.2.1, fun _ _ => rfl, fun _ _ => rfl, sysFramePreserved_refl st⟩
  | cons w rest ih =>
    intro st hReady hAll
    rcases hReady with ⟨hP, hH, hT, hLo, hHi, hPmp, hCode⟩
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    have hW : readU32 st.mem st.pc = w := by simpa using hCode 0 w rfl
    have hStep := stepStage3_straightLine_abiFrame st w hP hH hT hLo (by simp at hHi; omega) hPmp hW hAll.1
    have hPc1 : (stepStage3 st).pc.toNat = st.pc.toNat + 4 := by
      rw [hStep.1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; simp at hHi; omega
    have hCodeRest : codeLoadedAt (stepStage3 st).mem (stepStage3 st).pc rest := by
      rw [hStep.2.1, hStep.1]
      intro i wi hwi
      have haddr : st.pc + 4#64 + BitVec.ofNat 64 (4 * i) = st.pc + BitVec.ofNat 64 (4 * (i + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr]; exact hCode (i + 1) wi hwi
    have hReadyRest : MModeRomExecReady (stepStage3 st) rest :=
      ⟨hStep.2.2.1, hStep.2.2.2.2.1, hStep.2.2.2.2.2.1, by omega, by simp at hHi; omega,
       hStep.2.2.2.2.2.2.1, hCodeRest⟩
    have hRec := ih (stepStage3 st) hReadyRest hAll.2
    refine ⟨hRec.1, hRec.2.1,
            fun r hr => (hRec.2.2.1 r hr).trans (hStep.2.2.2.2.2.2.2.1 r hr),
            fun a ha => (hRec.2.2.2.1 a ha).trans (congrFun hStep.2.1 a),
            sysFramePreserved_trans hStep.2.2.2.2.2.2.2.2 hRec.2.2.2.2⟩

private theorem dec_ret_abi : decodeStage3 0x00008067#32 = .base (.jalr 0#5 1#5 0#12) := rfl
private theorem ret_addr_aligned_abi :
    (RustcValidation.RET_ADDR + (0#12).signExtend 64) &&& ~~~1#64 = RustcValidation.RET_ADDR := by decide

private theorem stepStage3_branch_abiFrame (st : Stage3State) (w : BitVec 32) (off : BitVec 13)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hPmp : st.pmpcfg0 = 0#64)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hW : readU32 st.mem st.pc = w)
    (hBr : (∃ rs1 rs2, decodeStage3 w = .base (.beq rs1 rs2 off)) ∨
           (∃ rs1 rs2, decodeStage3 w = .base (.bne rs1 rs2 off)) ∨
           (∃ rs1 rs2, decodeStage3 w = .base (.blt rs1 rs2 off)) ∨
           (∃ rs1 rs2, decodeStage3 w = .base (.bge rs1 rs2 off)) ∨
           (∃ rs1 rs2, decodeStage3 w = .base (.bltu rs1 rs2 off)) ∨
           (∃ rs1 rs2, decodeStage3 w = .base (.bgeu rs1 rs2 off)))
    (hAl : jumpMisaligned (st.pc + off.signExtend 64) = false) :
    let st' := stepStage3 st
    st'.mem = st.mem ∧ st'.privMode = PRIV_M ∧ st'.pmpcfg0 = 0#64 ∧
    st'.halted = false ∧ st'.trapped = false ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 st r) ∧
    SysFramePreserved st st' ∧
    (st'.pc = st.pc + 4#64 ∨ st'.pc = st.pc + off.signExtend 64) := by
  have hEq : ∃ take : Bool,
      stepStage3 st = { st with mcycle := st.mcycle + 1, pc := if take then st.pc + off.signExtend 64 else st.pc + 4#64 } := by
    have ⟨hb, ht, hd⟩ := stepStage3_fetch_mmode_pmpOff st hPriv hLo hHi hPmp
    have hc : st.stopped = false := hH
    unfold stepStage3
    simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, ht, hd, Bool.not_true, hW]
    rcases hBr with ⟨rs1, rs2, hdec⟩ | ⟨rs1, rs2, hdec⟩ | ⟨rs1, rs2, hdec⟩ |
                    ⟨rs1, rs2, hdec⟩ | ⟨rs1, rs2, hdec⟩ | ⟨rs1, rs2, hdec⟩
    all_goals (rw [hdec]; simp only [hAl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩)
  rcases hEq with ⟨take, hSt⟩
  dsimp only; rw [hSt]
  refine ⟨rfl, hPriv, hPmp, hH, hT, fun _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  cases take
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem stepStage3_ret_abiFrame (st : Stage3State)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false)
    (hPmp : st.pmpcfg0 = 0#64)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hRa : readReg3 st 1#5 = RustcValidation.RET_ADDR)
    (hW : readU32 st.mem st.pc = 0x00008067#32) :
    stepStage3 st = { st with mcycle := st.mcycle + 1, pc := RustcValidation.RET_ADDR } := by
  have ⟨hb, ht, hd⟩ := stepStage3_fetch_mmode_pmpOff st hPriv hLo hHi hPmp
  have hc : st.stopped = false := hH
  unfold stepStage3
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, ht, hd, Bool.not_true, hW, dec_ret_abi]
  have hr1 : readReg3 { st with mcycle := st.mcycle + 1 } 1#5 = RustcValidation.RET_ADDR := hRa
  rw [hr1, ret_addr_aligned_abi, show jumpMisaligned RustcValidation.RET_ADDR = false by decide]
  unfold writeReg3; simp

private theorem pureAbiFrame_extract_branch (w : BitVec 32)
    (hPure : isPureAbiFrameInstr w = true)
    (hRet : w ≠ 0x00008067#32)
    (hSL : isPureStraightLineAbiInstr w ≠ true) :
    ∃ off : BitVec 13,
      ((∃ rs1 rs2, decodeStage3 w = .base (.beq rs1 rs2 off)) ∨
       (∃ rs1 rs2, decodeStage3 w = .base (.bne rs1 rs2 off)) ∨
       (∃ rs1 rs2, decodeStage3 w = .base (.blt rs1 rs2 off)) ∨
       (∃ rs1 rs2, decodeStage3 w = .base (.bge rs1 rs2 off)) ∨
       (∃ rs1 rs2, decodeStage3 w = .base (.bltu rs1 rs2 off)) ∨
       (∃ rs1 rs2, decodeStage3 w = .base (.bgeu rs1 rs2 off))) ∧
      (∀ (wordsLen idx : Nat),
        pureAbiFrameTargetOk wordsLen idx w = true →
        (MROM_BASE <= MROM_BASE + BitVec.ofNat 64 (4 * idx) + off.signExtend 64 &&
         MROM_BASE + BitVec.ofNat 64 (4 * idx) + off.signExtend 64 < MROM_BASE + BitVec.ofNat 64 (4 * wordsLen) &&
         ((MROM_BASE + BitVec.ofNat 64 (4 * idx) + off.signExtend 64 - MROM_BASE).toNat % 4 == 0)) = true) := by
  have hPure' := hPure
  unfold isPureAbiFrameInstr at hPure'
  have hRetF : (w == 0x00008067#32) = false := beq_false_of_ne hRet
  have hSLF : isPureStraightLineAbiInstr w = false := Bool.eq_false_iff.mpr hSL
  simp only [hRetF, hSLF, Bool.false_eq_true, ↓reduceIte] at hPure'
  have hOkHelper : ∀ (wordsLen idx : Nat), pureAbiFrameTargetOk wordsLen idx w = true →
      (match decodeStage3 w with
       | .base (.beq _ _ off) | .base (.bne _ _ off)
       | .base (.blt _ _ off) | .base (.bge _ _ off)
       | .base (.bltu _ _ off) | .base (.bgeu _ _ off) =>
         let cur : BitVec 64 := MROM_BASE + BitVec.ofNat 64 (4 * idx)
         let tgt : BitVec 64 := cur + off.signExtend 64
         MROM_BASE <= tgt && tgt < MROM_BASE + BitVec.ofNat 64 (4 * wordsLen) &&
         ((tgt - MROM_BASE).toNat % 4 == 0)
       | _ => true) = true := by
    intro wordsLen idx hOk
    unfold pureAbiFrameTargetOk at hOk
    simp only [hPure, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
    split at hOk
    · cases hOk
    · exact hOk
  cases hdec : decodeStage3 w with
  | base b =>
    rw [hdec] at hPure'
    cases b with
    | beq r1 r2 off =>
      refine ⟨off, Or.inl ⟨r1, r2, rfl⟩, fun wl idx h => ?_⟩
      have h' := hOkHelper wl idx h; rw [hdec] at h'; exact h'
    | bne r1 r2 off =>
      refine ⟨off, Or.inr (Or.inl ⟨r1, r2, rfl⟩), fun wl idx h => ?_⟩
      have h' := hOkHelper wl idx h; rw [hdec] at h'; exact h'
    | blt r1 r2 off =>
      refine ⟨off, Or.inr (Or.inr (Or.inl ⟨r1, r2, rfl⟩)), fun wl idx h => ?_⟩
      have h' := hOkHelper wl idx h; rw [hdec] at h'; exact h'
    | bge r1 r2 off =>
      refine ⟨off, Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, r2, rfl⟩))), fun wl idx h => ?_⟩
      have h' := hOkHelper wl idx h; rw [hdec] at h'; exact h'
    | bltu r1 r2 off =>
      refine ⟨off, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, r2, rfl⟩)))), fun wl idx h => ?_⟩
      have h' := hOkHelper wl idx h; rw [hdec] at h'; exact h'
    | bgeu r1 r2 off =>
      refine ⟨off, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r1, r2, rfl⟩)))), fun wl idx h => ?_⟩
      have h' := hOkHelper wl idx h; rw [hdec] at h'; exact h'
    | _ => simp at hPure'
  | _ => rw [hdec] at hPure'; cases hPure'

private theorem pmpAllow8_mmode_of_pmpcfg0_zero (st : Stage3State) (hPmp : st.pmpcfg0 = 0#64)
    (a : BitVec 64) : pmpAllow8 st PRIV_M a PMP_X = true := by
  unfold pmpAllow8 pmpAllow8Raw; simp [hPmp, pmpEntryMatch, PRIV_M]

private theorem mrom_branch_target_align (tgt : BitVec 64) (n : Nat) (hLen : 4 * n ≤ 3840)
    (hGe : MROM_BASE ≤ tgt)
    (hLt : tgt < MROM_BASE + BitVec.ofNat 64 (4 * n))
    (hMod4 : (tgt - MROM_BASE).toNat % 4 = 0) :
    (tgt - MROM_BASE).toNat / 4 < n ∧
    tgt = MROM_BASE + BitVec.ofNat 64 (4 * ((tgt - MROM_BASE).toNat / 4)) := by
  have hBaseN : MROM_BASE.toNat = 0x80000000 := rfl
  have hGeN : 0x80000000 ≤ tgt.toNat := hBaseN ▸ BitVec.le_def.mp hGe
  have hLtN : tgt.toNat < (MROM_BASE + BitVec.ofNat 64 (4 * n)).toNat := BitVec.lt_def.mp hLt
  have hPow : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hHiN : (MROM_BASE + BitVec.ofNat 64 (4 * n)).toNat = 0x80000000 + 4 * n := by
    rw [BitVec.toNat_add, hBaseN, BitVec.toNat_ofNat, hPow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hDiff : (tgt - MROM_BASE).toNat = tgt.toNat - 0x80000000 := by
    rw [BitVec.toNat_sub_of_le hGe, hBaseN]
  rw [hDiff] at hMod4 ⊢
  refine ⟨by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hBaseN, BitVec.toNat_ofNat, hPow]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem mrom_word_aligned (k : Nat) :
    jumpMisaligned (MROM_BASE + BitVec.ofNat 64 (4 * k)) = false := by
  rw [jumpMisaligned_eq_false_iff]
  simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem stepStage3_leaf_abiFrame_inv (words : List (BitVec 32)) (st : Stage3State)
    (hFrame : checkLeafAbiFrame words = true)
    (hMem : st.mem = initStage3Mem words [] [])
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hPmp : st.pmpcfg0 = 0#64)
    (hRa : readReg3 st 1#5 = RustcValidation.RET_ADDR)
    (i : Nat) (hi : i < words.length) (hpc : st.pc = MROM_BASE + BitVec.ofNat 64 (4 * i)) :
    let st' := stepStage3 st
    st'.mem = st.mem ∧ st'.privMode = PRIV_M ∧ st'.pmpcfg0 = 0#64 ∧
    st'.halted = false ∧ st'.trapped = false ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 st r) ∧
    SysFramePreserved st st' ∧
    (st'.pc = RustcValidation.RET_ADDR ∨ ∃ j < words.length, st'.pc = MROM_BASE + BitVec.ofNat 64 (4 * j)) := by
  unfold checkLeafAbiFrame at hFrame
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hFrame
  rcases hFrame with ⟨⟨hPos, hLen⟩, hAllIdx⟩
  have hiMem : i ∈ List.range words.length := List.mem_range.mpr hi
  have hAtI := List.all_eq_true.mp hAllIdx i hiMem
  cases hw : words[i]? with
  | none => exact absurd (List.getElem?_eq_none_iff.mp hw) (by omega)
  | some w =>
    rw [hw] at hAtI
    have hCode := codeLoadedAt_initStage3Mem words [] [] (by omega)
    have hW : readU32 st.mem st.pc = w := by rw [hMem, hpc]; exact hCode i w hw
    have hPcToNat : st.pc.toNat = 0x80000000 + 4 * i := by
      rw [hpc]; simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hLo : 0x80000000 ≤ st.pc.toNat := by omega
    have hHi : st.pc.toNat + 4 ≤ 0x80001000 := by omega
    have hAtICopy := hAtI
    unfold pureAbiFrameTargetOk at hAtICopy
    have hPure : isPureAbiFrameInstr w = true := by
      cases hp : isPureAbiFrameInstr w
      · simp [hp] at hAtICopy
      · rfl
    have hEndBad : ((i + 1 == words.length) && (w != 0x00008067#32)) = false := by
      cases he : ((i + 1 == words.length) && (w != 0x00008067#32))
      · rfl
      · simp [hPure, he] at hAtICopy
    by_cases hRet : w = 0x00008067#32
    · subst hRet
      have hStepRet := stepStage3_ret_abiFrame st hPriv hH hPmp hLo hHi hRa hW
      dsimp only; rw [hStepRet]
      exact ⟨rfl, hPriv, hPmp, hH, hT, fun _ _ => rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩
    · have hNotLast : i + 1 < words.length := by
        cases Nat.lt_or_ge (i + 1) words.length with
        | inl hlt => exact hlt
        | inr hge =>
          have heq : i + 1 = words.length := by omega
          have hne : (w != 0x00008067#32) = true := bne_iff_ne.mpr hRet
          simp [heq, hne] at hEndBad
      have hNextIn : st.pc + 4#64 = MROM_BASE + BitVec.ofNat 64 (4 * (i + 1)) := by
        rw [hpc]; apply BitVec.eq_of_toNat_eq
        simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      by_cases hSL : isPureStraightLineAbiInstr w = true
      · have hPmpA : ∀ a : BitVec 64, inMModeRom a = true → pmpAllow8 st PRIV_M a PMP_X = true :=
          fun a _ => pmpAllow8_mmode_of_pmpcfg0_zero st hPmp a
        have hS := stepStage3_straightLine_abiFrame st w hPriv hH hT hLo hHi hPmpA hW hSL
        exact ⟨hS.2.1, hS.2.2.1, hS.2.2.2.1.trans hPmp, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1,
               hS.2.2.2.2.2.2.2.2, Or.inr ⟨i + 1, hNotLast, hS.1.trans hNextIn⟩⟩
      · have ⟨off, hBr, hOkFn⟩ := pureAbiFrame_extract_branch w hPure hRet hSL
        have hOk := hOkFn words.length i hAtI
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk
        rcases hOk with ⟨⟨hGe, hLt⟩, hMod4⟩
        have ⟨hIdxLt, hEq⟩ := mrom_branch_target_align _ words.length hLen hGe hLt hMod4
        have hAl : jumpMisaligned (st.pc + off.signExtend 64) = false := by
          rw [hpc, hEq]; exact mrom_word_aligned _
        have hB := stepStage3_branch_abiFrame st w off hPriv hH hT hPmp hLo hHi hW hBr hAl
        refine ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, Or.inr ?_⟩
        rcases hB.2.2.2.2.2.2.2 with hFall | hTaken
        · exact ⟨i + 1, hNotLast, hFall.trans hNextIn⟩
        · exact ⟨_, hIdxLt, hTaken.trans (hpc ▸ hEq)⟩

/-- Generic pure-kernel C-ABI & system frame preservation theorem for `execRv64Func`:
    if EVERY instruction in `words` is a pure register ALU/M/W instruction, conditional branch
    with in-bounds 4-byte-aligned target, or `ret` (`0x00008067`, required as final word) checked
    by `checkLeafAbiFrame`, then for ANY `fuel : Nat` and ANY caller register bank with
    `regs 1#5 = RET_ADDR`, `execRv64Func fuel (mkRv64CallState words regs)` preserves ALL 14 C-ABI
    callee-saved registers (`ra, sp, s0..s11`), leaves `trapped = false` and `halted = false`,
    leaves data memory byte-for-byte identical (`MemPreservedOutside NoMemWrites`), AND leaves
    `uartTx` and privileged CSRs (`privMode`, `pmpcfg0`, `satp`, `mtvec`) unchanged! -/
theorem execRv64Func_preserves_abiFrame (words : List (BitVec 32)) (fuel : Nat)
    (regs : BitVec 5 → BitVec 64)
    (hFrame : checkLeafAbiFrame words = true)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) :
    let init := mkRv64CallState words regs
    let st' := execRv64Func fuel init
    st'.trapped = false ∧ st'.halted = false ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
    MemPreservedOutside NoMemWrites init.mem st'.mem ∧
    SysFramePreserved init st' := by
  have hPos : 0 < words.length := by
    unfold checkLeafAbiFrame at hFrame
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hFrame
    exact hFrame.1.1
  suffices hGen : ∀ (n : Nat) (st : Stage3State),
      st.mem = initStage3Mem words [] [] →
      st.privMode = PRIV_M → st.pmpcfg0 = 0#64 → st.halted = false → st.trapped = false →
      readReg3 st 1#5 = RustcValidation.RET_ADDR →
      (st.pc = RustcValidation.RET_ADDR ∨ ∃ i < words.length, st.pc = MROM_BASE + BitVec.ofNat 64 (4 * i)) →
      let st' := execRv64Func n st
      st'.trapped = false ∧ st'.halted = false ∧
      (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 st r) ∧
      MemPreservedOutside NoMemWrites st.mem st'.mem ∧
      SysFramePreserved st st' by
    exact hGen fuel (mkRv64CallState words regs) rfl rfl rfl rfl rfl hRa
      (Or.inr ⟨0, hPos, by simp [mkRv64CallState]⟩)
  intro n
  induction n with
  | zero =>
    intro st _ _ _ hH hT _ _
    exact ⟨hT, hH, fun _ _ => rfl, fun _ _ => rfl, sysFramePreserved_refl st⟩
  | succ k ih =>
    intro st hMem hP hPmp hH hT hRaSt hPc
    dsimp only
    unfold execRv64Func
    split
    · exact ⟨hT, hH, fun _ _ => rfl, fun _ _ => rfl, sysFramePreserved_refl st⟩
    · rename_i hDone
      have hNotRet : st.pc ≠ RustcValidation.RET_ADDR := fun hEq => hDone (beq_iff_eq.mpr hEq)
      rcases hPc with hEq | ⟨i, hi, hpc⟩
      · exact absurd hEq hNotRet
      · have hStep := stepStage3_leaf_abiFrame_inv words st hFrame hMem hP hH hT hPmp hRaSt i hi hpc
        have hRaNext : readReg3 (stepStage3 st) 1#5 = RustcValidation.RET_ADDR :=
          (hStep.2.2.2.2.2.1 1#5 (by decide)).trans hRaSt
        have hRec := ih (stepStage3 st) (hStep.1.trans hMem) hStep.2.1 hStep.2.2.1
          hStep.2.2.2.1 hStep.2.2.2.2.1 hRaNext hStep.2.2.2.2.2.2.2
        refine ⟨hRec.1, hRec.2.1,
                fun r hr => (hRec.2.2.1 r hr).trans (hStep.2.2.2.2.2.1 r hr),
                fun a ha => (hRec.2.2.2.1 a ha).trans (congrFun hStep.1 a),
                sysFramePreserved_trans hStep.2.2.2.2.2.2.1 hRec.2.2.2.2⟩

private theorem execCryptoFunc_eq_execRv64Func (n : Nat) (st : Stage3State) :
    execCryptoFunc n st = execRv64Func n st := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih =>
    unfold execCryptoFunc execRv64Func
    have hEqRet : RustcCryptoValidation.RET_ADDR = RustcValidation.RET_ADDR := rfl
    rw [hEqRet]
    split
    · rfl
    · exact ih (stepStage3 st)

/-- Companion pure-kernel C-ABI & system frame preservation theorem for `execCryptoFunc`. -/
theorem execCryptoFunc_preserves_abiFrame (words : List (BitVec 32)) (fuel : Nat)
    (regs : BitVec 5 → BitVec 64)
    (hFrame : checkLeafAbiFrame words = true)
    (hRa : regs 1#5 = RustcCryptoValidation.RET_ADDR) :
    let init := mkCryptoCallState words regs
    let st' := execCryptoFunc fuel init
    st'.trapped = false ∧ st'.halted = false ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true → readReg3 st' r = readReg3 init r) ∧
    MemPreservedOutside NoMemWrites init.mem st'.mem ∧
    SysFramePreserved init st' := by
  dsimp only
  have hInit : mkCryptoCallState words regs = mkRv64CallState words regs := rfl
  rw [hInit, execCryptoFunc_eq_execRv64Func]
  exact execRv64Func_preserves_abiFrame words fuel regs hFrame hRa

/-- Helper for zero-bloat `checkLeafAbiFrame` certification of straight-line `ret`-terminated
    pure-ALU kernels `pre ++ [0x00008067#32]` (avoids large single `by decide` terms on long blocks). -/
theorem checkLeafAbiFrame_of_pure_ret (pre : List (BitVec 32))
    (hLen : 4 * (pre.length + 1) ≤ 0x0F00)
    (hPre : pre.all isPureStraightLineAbiInstr = true) :
    checkLeafAbiFrame (pre ++ [0x00008067#32]) = true := by
  unfold checkLeafAbiFrame
  simp only [List.length_append, List.length_singleton, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨by omega, hLen⟩, ?_⟩
  rw [List.all_eq_true]
  intro i hi
  have hiLt : i < pre.length + 1 := List.mem_range.mp hi
  by_cases hLast : i = pre.length
  · subst hLast
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    unfold pureAbiFrameTargetOk isPureAbiFrameInstr
    simp [dec_ret_abi]
  · have hiPre : i < pre.length := by omega
    rw [List.getElem?_append_left hiPre]
    cases hw : pre[i]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hw) (by omega)
    | some w =>
      have hwMem : w ∈ pre := List.mem_of_getElem? hw
      have hPureW : isPureStraightLineAbiInstr w = true := (List.all_eq_true.mp hPre) w hwMem
      have hPureAbi : isPureAbiFrameInstr w = true := by
        unfold isPureAbiFrameInstr
        by_cases hR : (w == 0x00008067#32) = true
        · simp [hR]
        · simp [hR, hPureW]
      unfold pureAbiFrameTargetOk
      have hNeLast : (i + 1 == pre.length + 1) = false := beq_false_of_ne (by omega)
      simp only [hPureAbi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNeLast, Bool.false_and]
      unfold isPureStraightLineAbiInstr at hPureW
      cases hdec : decodeStage3 w with
      | base b =>
        rw [hdec] at hPureW
        cases b with
        | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ => cases hPureW
        | _ => rfl
      | _ => rfl

/-- One-line reflective lifting lemma: upgrades ANY `LeafFuncEquiv ... NoMemWrites` whose
    programs pass `checkLeafAbiFrame` (including all 4 unmodified `SuperoptCerts.lean` winners!)
    to full `LeafFuncAbiEquiv` asserting `uartTx` and privileged CSR (`privMode`, `pmpcfg0`,
    `satp`, `mtvec`) invariance across both `progA` and `progB`. -/
theorem leafFuncAbiEquiv_of_checkLeafAbiFrame
    {progA progB : List (BitVec 32)} {fuelA fuelB : Nat} {outReg : BitVec 5}
    {Pre : (BitVec 5 → BitVec 64) → Prop}
    (hBase : LeafFuncEquiv progA progB fuelA fuelB outReg Pre NoMemWrites)
    (hFrameA : checkLeafAbiFrame progA = true)
    (hFrameB : checkLeafAbiFrame progB = true)
    (hRaPre : ∀ regs, Pre regs → regs 1#5 = RustcValidation.RET_ADDR) :
    LeafFuncAbiEquiv progA progB fuelA fuelB outReg Pre NoMemWrites :=
  ⟨hBase, fun regs hPre =>
    ⟨(execRv64Func_preserves_abiFrame progA fuelA regs hFrameA (hRaPre regs hPre)).2.2.2.2,
     (execRv64Func_preserves_abiFrame progB fuelB regs hFrameB (hRaPre regs hPre)).2.2.2.2⟩⟩

/-- One-line constructor for `LeafFuncSysCtEquiv` from `LeafFuncAbiEquiv` + `checkLeafCt_trace_sound_pmp`
    on any `ret`-terminated (`0x00008067`) pure-ALU superopt kernel `pre ++ [0x00008067#32]`. -/
theorem leafFuncSysCtEquiv_of_retLeaf
    {progA pre : List (BitVec 32)} {fuelA fuelB : Nat} {outReg : BitVec 5}
    {secretMask mOut : TaintMask} {Pre : (BitVec 5 → BitVec 64) → Prop}
    {writeFootprint : BitVec 64 → Bool}
    (hAbi : LeafFuncAbiEquiv progA (pre ++ [0x00008067#32]) fuelA fuelB outReg Pre writeFootprint)
    (hPreAlu : pre.all isStraightLineCtAlu = true)
    (hCt : checkBlockCt (pre ++ [0x00008067#32]) secretMask = some mOut) :
    LeafFuncSysCtEquiv progA (pre ++ [0x00008067#32]) fuelA fuelB outReg secretMask Pre writeFootprint :=
  ⟨hAbi, by unfold checkBlockCtOk; rw [hCt]; rfl,
   fun st1 st2 hLow hPriv hH hT hLo hHi hPmp1 hPmp2 hC1 hC2 => by
     simp only [List.length_append, List.length_singleton] at hHi ⊢
     exact (checkLeafCt_trace_sound_pmp pre 0x00008067#32 0#5 1#5 0#12 secretMask mOut st1 st2
       hLow hPriv hH hT hLo hHi hPmp1 hPmp2 hC1 hC2 hPreAlu dec_ret_abi hCt).1⟩

/-! ### Section 2: Universal Equivalence 1 — `rustc` 48-Insn `wc_mac_block` ≡ 21-Insn `P61Rv64Mac` -/

/-- **Theorem 1 (`rustc_wc_mac_block_equiv_p61_routine`):**
    For ALL `k1, k2, msg : Fin P61`, ANY caller register bank for live `rustc 1.100.0`
    `rv64_wc_mac_block_words` (48 insns, ABI `(a0=k1, a1=k2, a2=msg)`), and ANY M-mode ROM-ready
    state for superoptimized `P61Rv64Mac.wcMac61Routine` (21 insns, ABI `(a0=k1, a1=msg, a2=k2)`),
    both bare-metal RV64GC binaries produce the BIT-IDENTICAL 64-bit $\mathbb{F}_{2^{61}-1}$
    Wegman–Carter MAC tag while reducing code size by `-56.25%` (`192 B → 84 B`). -/
private theorem calleeSaved_not_arg (r : BitVec 5) (hr : isCalleeSavedReg r = true) :
    r < 10#5 ∨ 17#5 < r := by
  revert r hr; decide

private theorem calleeSaved_not_p61_scratch (r : BitVec 5) (hr : isCalleeSavedReg r = true) :
    r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 10#5 ∧ r ≠ 28#5 := by
  revert r hr; decide

private theorem calleeSaved_not_a0_a4 (r : BitVec 5) (hr : isCalleeSavedReg r = true) :
    r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5 ∧ r ≠ 13#5 ∧ r ≠ 14#5 := by
  revert r hr; decide

private theorem rv64_wc_mac_block_body_pure :
    rv64_wc_mac_block_body.all isPureStraightLineAbiInstr = true := by
  have h1 : (rv64_wc_mac_block_body.take 12).all isPureStraightLineAbiInstr = true := by decide
  have h2 : ((rv64_wc_mac_block_body.drop 12).take 12).all isPureStraightLineAbiInstr = true := by decide
  have h3 : ((rv64_wc_mac_block_body.drop 24).take 12).all isPureStraightLineAbiInstr = true := by decide
  have h4 : (rv64_wc_mac_block_body.drop 36).all isPureStraightLineAbiInstr = true := by decide
  have hsp : rv64_wc_mac_block_body =
      rv64_wc_mac_block_body.take 12 ++ (rv64_wc_mac_block_body.drop 12).take 12 ++
      (rv64_wc_mac_block_body.drop 24).take 12 ++ rv64_wc_mac_block_body.drop 36 := rfl
  rw [hsp, List.all_append, List.all_append, List.all_append, h1, h2, h3, h4]; rfl

private theorem wcMac61Routine_pure :
    wcMac61Routine.all isPureStraightLineAbiInstr = true := by
  have h1 : (p61MulRoutine.take 8).all isPureStraightLineAbiInstr = true := by decide
  have h2 : (p61MulRoutine.drop 8).all isPureStraightLineAbiInstr = true := by decide
  have h3 : wcMac61AddTail.all isPureStraightLineAbiInstr = true := by decide
  have hsp : wcMac61Routine = p61MulRoutine.take 8 ++ p61MulRoutine.drop 8 ++ wcMac61AddTail := rfl
  rw [hsp, List.all_append, List.all_append, h1, h2, h3]; rfl

theorem rustc_wc_mac_block_equiv_p61_routine
    (regs : BitVec 5 → BitVec 64) (st : Stage3State) (k1 k2 msg : Fin P61)
    (hRa : regs 1#5 = RustcCryptoValidation.RET_ADDR)
    (hR0 : regs 10#5 = BitVec.ofNat 64 k1.val)
    (hR1 : regs 11#5 = BitVec.ofNat 64 k2.val)
    (hR2 : regs 12#5 = BitVec.ofNat 64 msg.val)
    (hReady : MModeRomExecReady st wcMac61Routine)
    (ha0 : readReg3 st 10#5 = BitVec.ofNat 64 k1.val)
    (ha1 : readReg3 st 11#5 = BitVec.ofNat 64 msg.val)
    (ha2 : readReg3 st 12#5 = BitVec.ofNat 64 k2.val) :
    let initR := mkCryptoCallState rv64_wc_mac_block_words regs
    let endR  := execCryptoFunc 48 initR
    let endS  := runStage3 wcMac61Routine.length st
    readReg3 endR 10#5 = readReg3 endS 10#5 ∧
    endR.trapped = false ∧ endR.halted = false ∧
    endS.trapped = false ∧ endS.halted = false ∧
    (∀ r : BitVec 5, isCalleeSavedReg r = true →
      readReg3 endR r = readReg3 initR r ∧ readReg3 endS r = readReg3 st r) ∧
    MemPreservedOutside NoMemWrites initR.mem endR.mem ∧
    MemPreservedOutside NoMemWrites st.mem endS.mem ∧
    SysFramePreserved initR endR ∧
    SysFramePreserved st endS ∧
    wcMac61Routine.length = 21 ∧
    rv64_wc_mac_block_words.length = 48 ∧
    wcMac61Routine.length < rv64_wc_mac_block_words.length := by
  have hP61lt : P61 < 2 ^ 64 := by decide
  have hk1_toNat : (BitVec.ofNat 64 k1.val).toNat = k1.val := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans k1.isLt hP61lt)
  have hk2_toNat : (BitVec.ofNat 64 k2.val).toNat = k2.val := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans k2.isLt hP61lt)
  have hm_toNat : (BitVec.ofNat 64 msg.val).toNat = msg.val := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans msg.isLt hP61lt)
  have hk1_lt : (BitVec.ofNat 64 k1.val).toNat < P61 := by rw [hk1_toNat]; exact k1.isLt
  have hk2_lt : (BitVec.ofNat 64 k2.val).toNat < P61 := by rw [hk2_toNat]; exact k2.isLt
  have hm_lt  : (BitVec.ofNat 64 msg.val).toNat < P61 := by rw [hm_toNat]; exact msg.isLt
  have hRustc := rustc_wc_mac_block_valid_frame regs _ _ _ hRa hR0 hR1 hR2
  have hRustcTag : readReg3 (execCryptoFunc 48 (mkCryptoCallState rv64_wc_mac_block_words regs)) 10#5 =
      BitVec.ofNat 64 (wcMac61 k1 k2 msg).val := by
    have hfk1 : (⟨(BitVec.ofNat 64 k1.val).toNat % P61, Nat.mod_lt _ (by decide)⟩ : Fin P61) = k1 :=
      Fin.ext (show (BitVec.ofNat 64 k1.val).toNat % P61 = k1.val by rw [hk1_toNat, Nat.mod_eq_of_lt k1.isLt])
    have hfk2 : (⟨(BitVec.ofNat 64 k2.val).toNat % P61, Nat.mod_lt _ (by decide)⟩ : Fin P61) = k2 :=
      Fin.ext (show (BitVec.ofNat 64 k2.val).toNat % P61 = k2.val by rw [hk2_toNat, Nat.mod_eq_of_lt k2.isLt])
    have hfm  : (⟨(BitVec.ofNat 64 msg.val).toNat % P61, Nat.mod_lt _ (by decide)⟩ : Fin P61) = msg :=
      Fin.ext (show (BitVec.ofNat 64 msg.val).toNat % P61 = msg.val by rw [hm_toNat, Nat.mod_eq_of_lt msg.isLt])
    have h := hRustc.2.2.2.1
    rwa [hfk1, hfk2, hfm] at h
  have hSw := wcMac61Routine_exec_exact st _ _ _ hk1_lt hk2_lt hm_lt hReady ha0 ha1 ha2
  have hSwTag : readReg3 (runStage3 wcMac61Routine.length st) 10#5 =
      BitVec.ofNat 64 (wcMac61 k1 k2 msg).val := by
    have hfk1 : (⟨(BitVec.ofNat 64 k1.val).toNat, hk1_lt⟩ : Fin P61) = k1 := Fin.ext hk1_toNat
    have hfk2 : (⟨(BitVec.ofNat 64 k2.val).toNat, hk2_lt⟩ : Fin P61) = k2 := Fin.ext hk2_toNat
    have hfm  : (⟨(BitVec.ofNat 64 msg.val).toNat, hm_lt⟩ : Fin P61) = msg := Fin.ext hm_toNat
    have h := hSw.2.2.2.2.2.2.1
    rwa [hfk1, hfk2, hfm] at h
  have hFrameR : checkLeafAbiFrame rv64_wc_mac_block_words = true :=
    checkLeafAbiFrame_of_pure_ret rv64_wc_mac_block_body (by decide) rv64_wc_mac_block_body_pure
  have hSysR := (execCryptoFunc_preserves_abiFrame rv64_wc_mac_block_words 48 regs hFrameR hRa).2.2.2.2
  have hSysS := (runStage3_preserves_abiFrame wcMac61Routine st hReady wcMac61Routine_pure).2.2.2.2
  exact ⟨hRustcTag.trans hSwTag.symm,
         hRustc.2.1, hRustc.2.2.1, hSw.2.2.2.2.1, hSw.2.2.2.1,
         fun r hr =>
           ⟨hRustc.2.2.2.2.2 r (calleeSaved_not_arg r hr),
            have hns := calleeSaved_not_p61_scratch r hr
            hSw.2.2.2.2.2.2.2 r hns.1 hns.2.1 hns.2.2.1 hns.2.2.2.1 hns.2.2.2.2⟩,
         fun a _ => congrFun hRustc.2.2.2.2.1 a,
         fun a _ => congrFun hSw.2.2.2.2.2.1 a,
         hSysR, hSysS, rfl, rfl, by decide⟩

/-! ### Section 3: Universal Equivalence 2 — Branchless Constant-Time Sv39 PTE Leaf (`12 → 6` insns) -/

/-- Branchless constant-time RV64I superoptimization of `sv39_pte_is_valid_leaf`:
    computes `(0x8A88 >>> (pte & 15)) & 1` in **6 instructions (24 bytes, 0 branches)** vs
    `rustc 1.100.0`'s 12-instruction 2-branch `rv64_sv39_pte_is_valid_leaf_words` (`-50.0%` size).
    Lookup bitmask `0x8A88 = 0b1000_1010_1000_1000` encodes exact valid leaf nibbles
    `(X,W,R,V) ∈ {3 (R), 7 (RW), 9 (X), 11 (RX), 15 (RWX)}` while rejecting `V=0`, non-leaf
    pointers (`0001`), and reserved `W=1, R=0` encodings (`0101`, `1101`). -/
def sv39_pte_is_valid_leaf_branchless_words : List (BitVec 32) := [
  encAndi 10#5 10#5 15#12,                      -- +00: andi a0, a0, 15
  encLui  11#5 0x9#20,                          -- +04: lui  a1, 0x9
  encAddi 11#5 11#5 (BitVec.ofInt 12 (-1400)),  -- +08: addi a1, a1, -1400  (= 0x8A88)
  encSrl  10#5 11#5 10#5,                       -- +0c: srl  a0, a1, a0
  encAndi 10#5 10#5 1#12,                       -- +10: andi a0, a0, 1
  0x00008067#32                                 -- +14: ret
]

private def sv39LeafLow4 (nib : BitVec 4) : Bool :=
  let v := nib.getLsbD 0
  let r := nib.getLsbD 1
  let w := nib.getLsbD 2
  let x := nib.getLsbD 3
  v && !(w && !r) && (r || x)

private theorem sv39_bit_eq (pte : BitVec 64) (i : Nat) (hi : i < 4) :
    ((pte &&& (1#64 <<< i)) != 0#64) = pte.getLsbD i := by
  cases h : pte.getLsbD i
  · have hzero : (pte &&& (1#64 <<< i)) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
      by_cases hki : k = i
      · subst hki; simp [h]
      · have hsh : ((1#64) <<< i).getLsbD k = false := by
          rw [BitVec.getLsbD_shiftLeft]
          by_cases hlt : k < i
          · simp [hlt]
          · have hgt : 0 < k - i := by omega
            have h1 : (1#64).getLsbD (k - i) = false := by
              rw [BitVec.getLsbD_ofNat]
              simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have hpow : 2 ≤ 2 ^ (k - i) := by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hgt; simpa using this
              have hdiv0 : 1 / 2 ^ (k - i) = 0 := Nat.div_eq_of_lt (by omega)
              simp [hdiv0]
            simp [h1]
        rw [← BitVec.getLsbD_shiftLeft, hsh]; simp
    simp [hzero]
  · have hne : (pte &&& (1#64 <<< i)) ≠ 0#64 := by
      intro heq
      have hb := congrArg (fun v => v.getLsbD i) heq
      have hi64 : i < 64 := by omega
      simp [hi64] at hb
      rw [BitVec.getLsbD_eq_getElem hi64] at h
      rw [h] at hb
      cases hb
    simp [bne, beq_false_of_ne hne]

private theorem sv39_spec_eq_low4 (pte : BitVec 64) :
    (pteValid pte && !pteReservedRW pte && pteIsLeaf pte) = sv39LeafLow4 (pte.extractLsb' 0 4) := by
  have hv : pteValid pte = pte.getLsbD 0 := by simpa [pteValid, PTE_V] using sv39_bit_eq pte 0 (by omega)
  have hr : pteR pte = pte.getLsbD 1 := by simpa [pteR, PTE_R] using sv39_bit_eq pte 1 (by omega)
  have hw : pteW pte = pte.getLsbD 2 := by simpa [pteW, PTE_W] using sv39_bit_eq pte 2 (by omega)
  have hx : pteX pte = pte.getLsbD 3 := by simpa [pteX, PTE_X] using sv39_bit_eq pte 3 (by omega)
  unfold pteIsLeaf pteReservedRW sv39LeafLow4
  rw [hv, hr, hw, hx]
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add]
  have h0 : decide (0 < 4) = true := rfl
  have h1 : decide (1 < 4) = true := rfl
  have h2 : decide (2 < 4) = true := rfl
  have h3 : decide (3 < 4) = true := rfl
  rw [h0, h1, h2, h3]
  cases pte.getLsbD 0 <;> cases pte.getLsbD 1 <;> cases pte.getLsbD 2 <;> cases pte.getLsbD 3 <;> rfl

private theorem sv39_and15_eq_low4 (pte : BitVec 64) :
    (pte &&& (15#12).signExtend 64) = (pte.extractLsb' 0 4).zeroExtend 64 := by
  have h15 : (15#12).signExtend 64 = 15#64 := by decide
  rw [h15]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h4 : i < 4
  · have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simp [BitVec.zeroExtend]
  · have hb : (15#64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 16 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 4 ≤ i); simpa using this
      have hdiv0 : 15 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv0]
    simp [BitVec.zeroExtend, hb, h4]

private theorem sv39_bittable_exact (nib : BitVec 4) :
    (((0x8A88#64 >>> ((nib.zeroExtend 64).extractLsb' 0 6).toNat) &&& (1#12).signExtend 64)) =
      boolToBv64 (sv39LeafLow4 nib) := by
  revert nib; decide

private theorem dec_sv39_0 : decodeStage3 (encAndi 10#5 10#5 15#12) = .base (.andi 10#5 10#5 15#12) := rfl
private theorem dec_sv39_1 : decodeStage3 (encLui 11#5 0x9#20) = .base (.lui 11#5 0x9#20) := rfl
private theorem dec_sv39_2 : decodeStage3 (encAddi 11#5 11#5 (BitVec.ofInt 12 (-1400))) = .base (.addi 11#5 11#5 (BitVec.ofInt 12 (-1400))) := rfl
private theorem dec_sv39_3 : decodeStage3 (encSrl 10#5 11#5 10#5) = .base (.srl 10#5 11#5 10#5) := rfl
private theorem dec_sv39_4 : decodeStage3 (encAndi 10#5 10#5 1#12) = .base (.andi 10#5 10#5 1#12) := rfl
private theorem dec_sv39_5 : decodeStage3 0x00008067#32 = .base (.jalr 0#5 1#5 0#12) := rfl

private theorem sv39_const_8a88 :
    ((0x9#20 ++ 0#12).signExtend 64 + (BitVec.ofInt 12 (-1400)).signExtend 64) = 0x8A88#64 := by
  decide

private theorem sv39_step_bare (st : Stage3State) (w : BitVec 32)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : st.pmpcfg0 = 0#64) (hW : readU32 st.mem st.pc = w) :
    bumpWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } ∧
    translateStage3 { st with mcycle := st.mcycle + 1 } st.pc 4 .exec = .ok st.pc ∧
    inDramRange st.pc 4 = true ∧
    readU32 st.mem st.pc = w := by
  have hbump : bumpWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } := by
    unfold bumpWalk; simp [hPriv]
  have hpmp : ∀ a, pmpAllow8 { st with mcycle := st.mcycle + 1 } PRIV_M a PMP_X = true := fun a => by
    unfold pmpAllow8 pmpAllow8Raw; simp [hPmp, pmpEntryMatch, PRIV_M]
  have hpmp4 : pmpAllow8Range { st with mcycle := st.mcycle + 1 } PRIV_M st.pc 4 PMP_X = true := by
    unfold pmpAllow8Range; simp [hpmp]
  have htrans : translateStage3 { st with mcycle := st.mcycle + 1 } st.pc 4 .exec = .ok st.pc := by
    cases st with
    | mk pc regs mem pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 mstatus mtvec mepc mcause mtval satp mcycle mmuWalks privMode uartTx halted trapped aux =>
      simp only at hPriv hPmp hpmp4
      subst hPriv hPmp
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
  exact ⟨hbump, htrans, hdram, hW⟩

private def sv39Mem : BitVec 64 → BitVec 8 :=
  initStage3Mem sv39_pte_is_valid_leaf_branchless_words [] []

private theorem sv39Mem_w0 : readU32 sv39Mem 0x80000000#64 = encAndi 10#5 10#5 15#12 := by decide
private theorem sv39Mem_w1 : readU32 sv39Mem 0x80000004#64 = encLui 11#5 0x9#20 := by decide
private theorem sv39Mem_w2 : readU32 sv39Mem 0x80000008#64 = encAddi 11#5 11#5 (BitVec.ofInt 12 (-1400)) := by decide
private theorem sv39Mem_w3 : readU32 sv39Mem 0x8000000C#64 = encSrl 10#5 11#5 10#5 := by decide
private theorem sv39Mem_w4 : readU32 sv39Mem 0x80000010#64 = encAndi 10#5 10#5 1#12 := by decide
private theorem sv39Mem_w5 : readU32 sv39Mem 0x80000014#64 = 0x00008067#32 := by decide

private theorem sv39_pte_is_valid_leaf_branchless_exec_exact (regs : BitVec 5 → BitVec 64) (pte : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) (hA0 : regs 10#5 = pte) :
    let r1 : BitVec 5 → BitVec 64 := fun k => if k == 10#5 then pte &&& (15#12).signExtend 64 else regs k
    let r2 : BitVec 5 → BitVec 64 := fun k => if k == 11#5 then (0x9#20 ++ 0#12).signExtend 64 else r1 k
    let r3 : BitVec 5 → BitVec 64 := fun k => if k == 11#5 then 0x8A88#64 else r2 k
    let shv : BitVec 64 := 0x8A88#64 >>> ((pte &&& (15#12).signExtend 64).extractLsb' 0 6).toNat
    let r4 : BitVec 5 → BitVec 64 := fun k => if k == 10#5 then shv else r3 k
    let res : BitVec 64 := shv &&& (1#12).signExtend 64
    let r5 : BitVec 5 → BitVec 64 := fun k => if k == 10#5 then res else r4 k
    execRv64Func 8 (mkRv64CallState sv39_pte_is_valid_leaf_branchless_words regs) =
      { mem := sv39Mem, pc := RustcValidation.RET_ADDR, regs := r5, mcycle := 6 } := by
  let r1 : BitVec 5 → BitVec 64 := fun k => if k == 10#5 then pte &&& (15#12).signExtend 64 else regs k
  let r2 : BitVec 5 → BitVec 64 := fun k => if k == 11#5 then (0x9#20 ++ 0#12).signExtend 64 else r1 k
  let r3 : BitVec 5 → BitVec 64 := fun k => if k == 11#5 then 0x8A88#64 else r2 k
  let shv : BitVec 64 := 0x8A88#64 >>> ((pte &&& (15#12).signExtend 64).extractLsb' 0 6).toNat
  let r4 : BitVec 5 → BitVec 64 := fun k => if k == 10#5 then shv else r3 k
  let res : BitVec 64 := shv &&& (1#12).signExtend 64
  let r5 : BitVec 5 → BitVec 64 := fun k => if k == 10#5 then res else r4 k
  have hStep0 : stepStage3 { mem := sv39Mem, pc := 0x80000000#64, regs := regs, mcycle := 0 } =
      { mem := sv39Mem, pc := 0x80000004#64, regs := r1, mcycle := 1 } := by
    rw [stepStage3_bare_andi _ 10#5 10#5 15#12 (by decide) sv39Mem_w0 dec_sv39_0]
    simp only [writeReg3, readReg3, show (10#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hA0]; rfl
  have hStep1 : stepStage3 { mem := sv39Mem, pc := 0x80000004#64, regs := r1, mcycle := 1 } =
      { mem := sv39Mem, pc := 0x80000008#64, regs := r2, mcycle := 2 } := by
    rw [stepStage3_bare_lui _ 11#5 0x9#20 (by decide) sv39Mem_w1 dec_sv39_1]
    simp only [writeReg3, show (11#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte]; rfl
  have hStep2 : stepStage3 { mem := sv39Mem, pc := 0x80000008#64, regs := r2, mcycle := 2 } =
      { mem := sv39Mem, pc := 0x8000000C#64, regs := r3, mcycle := 3 } := by
    rw [stepStage3_bare_addi _ 11#5 11#5 (BitVec.ofInt 12 (-1400)) (by decide) sv39Mem_w2 dec_sv39_2]
    simp only [writeReg3, readReg3, r2, show (11#5 == 0#5) = false by decide, beq_self_eq_true,
               Bool.false_eq_true, ↓reduceIte, sv39_const_8a88]; rfl
  have hStep3 : stepStage3 { mem := sv39Mem, pc := 0x8000000C#64, regs := r3, mcycle := 3 } =
      { mem := sv39Mem, pc := 0x80000010#64, regs := r4, mcycle := 4 } := by
    rw [stepStage3_bare_srl _ 10#5 11#5 10#5 (by decide) sv39Mem_w3 dec_sv39_3]
    simp only [writeReg3, readReg3, r3, r2, r1, show (10#5 == 0#5) = false by decide,
               show (11#5 == 0#5) = false by decide, show (10#5 == 11#5) = false by decide,
               beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl
  have hStep4 : stepStage3 { mem := sv39Mem, pc := 0x80000010#64, regs := r4, mcycle := 4 } =
      { mem := sv39Mem, pc := 0x80000014#64, regs := r5, mcycle := 5 } := by
    rw [stepStage3_bare_andi _ 10#5 10#5 1#12 (by decide) sv39Mem_w4 dec_sv39_4]
    simp only [writeReg3, readReg3, r4, show (10#5 == 0#5) = false by decide, beq_self_eq_true,
               Bool.false_eq_true, ↓reduceIte]; rfl
  have hStep5 : stepStage3 { mem := sv39Mem, pc := 0x80000014#64, regs := r5, mcycle := 5 } =
      { mem := sv39Mem, pc := RustcValidation.RET_ADDR, regs := r5, mcycle := 6 } := by
    have hRa5 : readReg3 { mem := sv39Mem, pc := 0x80000014#64, regs := r5, mcycle := 6 } 1#5 = RustcValidation.RET_ADDR := by
      simp only [readReg3, r5, r4, r3, r2, r1, show (1#5 == 0#5) = false by decide,
                 show (1#5 == 10#5) = false by decide, show (1#5 == 11#5) = false by decide,
                 Bool.false_eq_true, ↓reduceIte, hRa]
    rw [stepStage3_bare_ret (by decide) sv39Mem_w5 (by rw [hRa5]; decide), hRa5, show (RustcValidation.RET_ADDR + 0#64) &&& ~~~1#64 = RustcValidation.RET_ADDR by decide]
  have hn0 : (0x80000000#64 == RustcValidation.RET_ADDR) = false := by decide
  have hn1 : (0x80000004#64 == RustcValidation.RET_ADDR) = false := by decide
  have hn2 : (0x80000008#64 == RustcValidation.RET_ADDR) = false := by decide
  have hn3 : (0x8000000C#64 == RustcValidation.RET_ADDR) = false := by decide
  have hn4 : (0x80000010#64 == RustcValidation.RET_ADDR) = false := by decide
  have hn5 : (0x80000014#64 == RustcValidation.RET_ADDR) = false := by decide
  change execRv64Func 8 { mem := sv39Mem, pc := 0x80000000#64, regs := regs, mcycle := 0 } = _
  unfold execRv64Func; simp only [hn0, Bool.false_eq_true, ↓reduceIte]; rw [hStep0]
  unfold execRv64Func; simp only [hn1, Bool.false_eq_true, ↓reduceIte]; rw [hStep1]
  unfold execRv64Func; simp only [hn2, Bool.false_eq_true, ↓reduceIte]; rw [hStep2]
  unfold execRv64Func; simp only [hn3, Bool.false_eq_true, ↓reduceIte]; rw [hStep3]
  unfold execRv64Func; simp only [hn4, Bool.false_eq_true, ↓reduceIte]; rw [hStep4]
  unfold execRv64Func; simp only [hn5, Bool.false_eq_true, ↓reduceIte]; rw [hStep5]
  unfold execRv64Func; simp only [beq_self_eq_true, ↓reduceIte]; rfl

/-- **Theorem 2a (`sv39_pte_is_valid_leaf_branchless_valid`):**
    For ALL $2^{64}$ `pte : BitVec 64` and ALL caller register banks (`ra = RET_ADDR`, `a0 = pte`),
    the 6-instruction branchless bit-table routine returns cleanly in 6 cycles with
    `a0 = boolToBv64 (pteValid pte && !pteReservedRW pte && pteIsLeaf pte)`. -/
theorem sv39_pte_is_valid_leaf_branchless_valid_frame (regs : BitVec 5 → BitVec 64) (pte : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) (hA0 : regs 10#5 = pte) :
    let init := mkRv64CallState sv39_pte_is_valid_leaf_branchless_words regs
    let st' := execRv64Func 8 init
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (pteValid pte && !pteReservedRW pte && pteIsLeaf pte) ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → readReg3 st' r = readReg3 init r) := by
  have hExec := sv39_pte_is_valid_leaf_branchless_exec_exact regs pte hRa hA0
  dsimp only at hExec ⊢
  rw [hExec]
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_⟩
  · simp only [readReg3, show (10#5 == 0#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [sv39_and15_eq_low4, sv39_spec_eq_low4]
    exact sv39_bittable_exact (pte.extractLsb' 0 4)
  · intro r hr10 hr11
    have h10f : (r == 10#5) = false := beq_false_of_ne hr10
    have h11f : (r == 11#5) = false := beq_false_of_ne hr11
    simp only [readReg3, mkRv64CallState, h10f, h11f, Bool.false_eq_true, ↓reduceIte]

theorem sv39_pte_is_valid_leaf_branchless_valid (regs : BitVec 5 → BitVec 64) (pte : BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) (hA0 : regs 10#5 = pte) :
    let st' := execRv64Func 8 (mkRv64CallState sv39_pte_is_valid_leaf_branchless_words regs)
    st'.pc = RustcValidation.RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (pteValid pte && !pteReservedRW pte && pteIsLeaf pte) :=
  let h := sv39_pte_is_valid_leaf_branchless_valid_frame regs pte hRa hA0
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private theorem sv39_pte_is_valid_leaf_branchless_sysFrame (regs : BitVec 5 → BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) :
    SysFramePreserved (mkRv64CallState sv39_pte_is_valid_leaf_branchless_words regs)
      (execRv64Func 8 (mkRv64CallState sv39_pte_is_valid_leaf_branchless_words regs)) := by
  rw [sv39_pte_is_valid_leaf_branchless_exec_exact regs (regs 10#5) hRa rfl]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def rustcSv39Mem : BitVec 64 → BitVec 8 :=
  initStage3Mem rv64_sv39_pte_is_valid_leaf_words [] []

private theorem rustcSv39_w0  : readU32 rustcSv39Mem 0x80000000#64 = 0x00157593#32 := by decide
private theorem rustcSv39_w1  : readU32 rustcSv39Mem 0x80000004#64 = 0x00059663#32 := by decide
private theorem rustcSv39_w2  : readU32 rustcSv39Mem 0x80000008#64 = 0x00000513#32 := by decide
private theorem rustcSv39_w3  : readU32 rustcSv39Mem 0x8000000C#64 = 0x00008067#32 := by decide
private theorem rustcSv39_w4  : readU32 rustcSv39Mem 0x80000010#64 = 0x00457593#32 := by decide
private theorem rustcSv39_w5  : readU32 rustcSv39Mem 0x80000014#64 = 0x00059863#32 := by decide
private theorem rustcSv39_w6  : readU32 rustcSv39Mem 0x80000018#64 = 0x00A57513#32 := by decide
private theorem rustcSv39_w7  : readU32 rustcSv39Mem 0x8000001C#64 = 0x00A03533#32 := by decide
private theorem rustcSv39_w8  : readU32 rustcSv39Mem 0x80000020#64 = 0x00008067#32 := by decide
private theorem rustcSv39_w9  : readU32 rustcSv39Mem 0x80000024#64 = 0x00257513#32 := by decide
private theorem rustcSv39_w10 : readU32 rustcSv39Mem 0x80000028#64 = 0x00A03533#32 := by decide
private theorem rustcSv39_w11 : readU32 rustcSv39Mem 0x8000002C#64 = 0x00008067#32 := by decide

private theorem rustc_sv39_pte_is_valid_leaf_sysFrame (regs : BitVec 5 → BitVec 64)
    (hRa : regs 1#5 = RustcValidation.RET_ADDR) :
    SysFramePreserved (mkRv64CallState rv64_sv39_pte_is_valid_leaf_words regs)
      (execRv64Func 16 (mkRv64CallState rv64_sv39_pte_is_valid_leaf_words regs)) := by
  have hStepReg : ∀ (p : BitVec 64) (r : BitVec 5 → BitVec 64) (c : Nat) (rd : BitVec 5) (v : BitVec 64),
      rd ≠ 0#5 →
      { writeReg3 { mem := rustcSv39Mem, pc := p, regs := r, mcycle := c + 1 } rd v with pc := p + 4#64 } =
      { mem := rustcSv39Mem, pc := p + 4#64, regs := fun k => if k == rd then v else r k, mcycle := c + 1 } := by
    intro p r c rd v hne; unfold writeReg3; simp [beq_false_of_ne hne]
  have hRetStep : ∀ (p : BitVec 64) (r : BitVec 5 → BitVec 64) (c : Nat),
      inDramRange p 4 = true → readU32 rustcSv39Mem p = 0x00008067#32 → r 1#5 = RustcValidation.RET_ADDR →
      stepStage3 { mem := rustcSv39Mem, pc := p, regs := r, mcycle := c } =
        { mem := rustcSv39Mem, pc := RustcValidation.RET_ADDR, regs := r, mcycle := c + 1 } := by
    intro p r c hd hw hr1
    have h1 : readReg3 { mem := rustcSv39Mem, pc := p, regs := r, mcycle := c + 1 } 1#5 = RustcValidation.RET_ADDR := by
      simp [readReg3, hr1]
    rw [stepStage3_bare_ret hd hw (by rw [h1]; decide), h1, show (RustcValidation.RET_ADDR + 0#64) &&& ~~~1#64 = RustcValidation.RET_ADDR by decide]
  change SysFramePreserved { mem := rustcSv39Mem, pc := 0x80000000#64, regs := regs, mcycle := 0 }
    (execRv64Func 16 { mem := rustcSv39Mem, pc := 0x80000000#64, regs := regs, mcycle := 0 })
  -- +00: andi a1, a0, 1
  unfold execRv64Func; simp only [show (0x80000000#64 == RustcValidation.RET_ADDR) = false by decide, Bool.false_eq_true, ↓reduceIte]
  rw [stepStage3_bare_andi _ 11#5 10#5 1#12 (by decide) rustcSv39_w0 (by decide), hStepReg _ _ _ 11#5 _ (by decide),
      show 0x80000000#64 + 4#64 = 0x80000004#64 by decide]
  -- +04: bne a1, x0, +12
  unfold execRv64Func; simp only [show (0x80000004#64 == RustcValidation.RET_ADDR) = false by decide, Bool.false_eq_true, ↓reduceIte]
  rw [stepStage3_bare_bne _ 11#5 0#5 12#13 (by decide) rustcSv39_w1 (by decide) (by decide)]
  split
  · -- Branch 1 taken: +10 (0x80000010)
    rw [show 0x80000004#64 + (12#13).signExtend 64 = 0x80000010#64 by decide]
    -- +10: andi a1, a0, 4
    unfold execRv64Func; simp only [show (0x80000010#64 == RustcValidation.RET_ADDR) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [stepStage3_bare_andi _ 11#5 10#5 4#12 (by decide) rustcSv39_w4 (by decide), hStepReg _ _ _ 11#5 _ (by decide),
        show 0x80000010#64 + 4#64 = 0x80000014#64 by decide]
    -- +14: bne a1, x0, +16
    unfold execRv64Func; simp only [show (0x80000014#64 == RustcValidation.RET_ADDR) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [stepStage3_bare_bne _ 11#5 0#5 16#13 (by decide) rustcSv39_w5 (by decide) (by decide)]
    split
    · -- Branch 2 taken: +24 (0x80000024)
      rw [show 0x80000014#64 + (16#13).signExtend 64 = 0x80000024#64 by decide]
      unfold execRv64Func; simp only [show (0x80000024#64 == RustcValidation.RET_ADDR) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [stepStage3_bare_andi _ 10#5 10#5 2#12 (by decide) rustcSv39_w9 (by decide), hStepReg _ _ _ 10#5 _ (by decide),
          show 0x80000024#64 + 4#64 = 0x80000028#64 by decide]
      unfold execRv64Func; simp only [show (0x80000028#64 == RustcValidation.RET_ADDR) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [stepStage3_bare_sltu _ 10#5 0#5 10#5 (by decide) rustcSv39_w10 (by decide), hStepReg _ _ _ 10#5 _ (by decide),
          show 0x80000028#64 + 4#64 = 0x8000002C#64 by decide]
      unfold execRv64Func; simp only [show (0x8000002C#64 == RustcValidation.RET_ADDR) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [hRetStep _ _ _ (by decide) rustcSv39_w11 (by simp [hRa])]
      unfold execRv64Func; simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · -- Branch 2 fallthrough: +18 (0x80000018)
      rw [show 0x80000014#64 + 4#64 = 0x80000018#64 by decide]
      unfold execRv64Func; simp only [show (0x80000018#64 == RustcValidation.RET_ADDR) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [stepStage3_bare_andi _ 10#5 10#5 10#12 (by decide) rustcSv39_w6 (by decide), hStepReg _ _ _ 10#5 _ (by decide),
          show 0x80000018#64 + 4#64 = 0x8000001C#64 by decide]
      unfold execRv64Func; simp only [show (0x8000001C#64 == RustcValidation.RET_ADDR) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [stepStage3_bare_sltu _ 10#5 0#5 10#5 (by decide) rustcSv39_w7 (by decide), hStepReg _ _ _ 10#5 _ (by decide),
          show 0x8000001C#64 + 4#64 = 0x80000020#64 by decide]
      unfold execRv64Func; simp only [show (0x80000020#64 == RustcValidation.RET_ADDR) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [hRetStep _ _ _ (by decide) rustcSv39_w8 (by simp [hRa])]
      unfold execRv64Func; simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · -- Branch 1 fallthrough: +08 (0x80000008)
    rw [show 0x80000004#64 + 4#64 = 0x80000008#64 by decide]
    unfold execRv64Func; simp only [show (0x80000008#64 == RustcValidation.RET_ADDR) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [stepStage3_bare_addi _ 10#5 0#5 0#12 (by decide) rustcSv39_w2 (by decide), hStepReg _ _ _ 10#5 _ (by decide),
        show 0x80000008#64 + 4#64 = 0x8000000C#64 by decide]
    unfold execRv64Func; simp only [show (0x8000000C#64 == RustcValidation.RET_ADDR) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [hRetStep _ _ _ (by decide) rustcSv39_w3 (by simp [hRa])]
    unfold execRv64Func; simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem 2b (`sv39_pte_leaf_branchless_superopt_equiv`):**
    Complete universal superoptimization & constant-time upgrade certificate for Sv39 PTE leaf
    validation across ALL $2^{64}$ `pte : BitVec 64`:
    1. Bit-for-bit tightened `LeafFuncAbiEquiv` (including `uartTx` + privileged CSR
       `privMode`/`pmpcfg0`/`satp`/`mtvec` invariance) between live `rustc 1.100.0`
       `rv64_sv39_pte_is_valid_leaf_words` (12 insns, 2 `bne` branches) and
       `sv39_pte_is_valid_leaf_branchless_words` (6 insns, 0 branches).
    2. Strict `-50%` code-size compression (`6 < 12` instructions; `24 B < 48 B`).
    3. Branchy `rustc` binary FAILS `ConstTime.checkBlockCtOk` under secret `a0` (`pte`), while
       the 6-insn branchless superoptimization PASSES `ConstTime.checkBlockCtOk`! -/
theorem sv39_pte_leaf_branchless_superopt_equiv :
    LeafFuncAbiEquiv rv64_sv39_pte_is_valid_leaf_words sv39_pte_is_valid_leaf_branchless_words 16 8 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    sv39_pte_is_valid_leaf_branchless_words.length = 6 ∧
    rv64_sv39_pte_is_valid_leaf_words.length = 12 ∧
    checkBlockCtOk sv39_pte_is_valid_leaf_branchless_words (taintMaskOf [10#5]) = true ∧
    checkBlockCtOk rv64_sv39_pte_is_valid_leaf_words (taintMaskOf [10#5]) = false := by
  refine ⟨?_, rfl, rfl, by decide, by decide⟩
  refine ⟨?_, fun regs hRa => ?_⟩
  · intro regs hRa
    have hRustc := rustc_sv39_pte_is_valid_leaf_valid_frame regs (regs 10#5) hRa rfl
    have hOpt := sv39_pte_is_valid_leaf_branchless_valid_frame regs (regs 10#5) hRa rfl
    dsimp only at hRustc hOpt ⊢
    exact ⟨hRustc.1, hOpt.1, hRustc.2.1, hOpt.2.1, hRustc.2.2.1, hOpt.2.2.1,
           hRustc.2.2.2.1.trans hOpt.2.2.2.1.symm,
           fun r hr =>
             have hna := calleeSaved_not_a0_a4 r hr
             ⟨hRustc.2.2.2.2.2 r hna.1 hna.2.1 hna.2.2.1 hna.2.2.2.1 hna.2.2.2.2,
              hOpt.2.2.2.2.2 r hna.1 hna.2.1⟩,
           fun a _ => congrFun hRustc.2.2.2.2.1 a,
           fun a _ => congrFun hOpt.2.2.2.2.1 a⟩
  · exact ⟨rustc_sv39_pte_is_valid_leaf_sysFrame regs hRa,
           sv39_pte_is_valid_leaf_branchless_sysFrame regs hRa⟩

/-! ### Section 4: Constant-Time Certification of Crypto Binaries & Public-Loop Horner MAC -/

/-- Locked-PMP-aware dynamic 6-cycle `collectCtTrace` equivalence for
    `sv39_pte_is_valid_leaf_branchless_words` under ANY `CtMModePmpReady` configuration
    (unlocked PMP, Stage-1 locked PMP, or 7-entry locked Stage-3 `stage3PmpActive`). -/
theorem sv39_pte_leaf_branchless_ct_trace_equiv_pmp (st1 st2 : Stage3State)
    (hLow : RegLowEquiv (taintMaskOf [10#5]) st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 * sv39_pte_is_valid_leaf_branchless_words.length ≤ 0x80001000)
    (hPmp1 : CtMModePmpReady st1) (hPmp2 : CtMModePmpReady st2)
    (hCode1 : ctCodeAt st1.mem st1.pc sv39_pte_is_valid_leaf_branchless_words)
    (hCode2 : ctCodeAt st2.mem st2.pc sv39_pte_is_valid_leaf_branchless_words) :
    collectCtTrace sv39_pte_is_valid_leaf_branchless_words.length st1 =
      collectCtTrace sv39_pte_is_valid_leaf_branchless_words.length st2 := by
  let pre := sv39_pte_is_valid_leaf_branchless_words.take 5
  have hEq : sv39_pte_is_valid_leaf_branchless_words = pre ++ [0x00008067#32] := rfl
  rw [hEq] at hHi hCode1 hCode2 ⊢
  exact (checkLeafCt_trace_sound_pmp pre 0x00008067#32 0#5 1#5 0#12 (taintMaskOf [10#5])
    (taintMaskOf [10#5]) st1 st2 hLow hPriv hH hT hLo hHi hPmp1 hPmp2 hCode1 hCode2
    (by decide) (by decide) (by decide)).1

/-- `sv39_pte_is_valid_leaf_branchless_words` (6 insns including `ret`) emits BIT-IDENTICAL
    6-cycle `collectCtTrace` (including the final `ret` `jalrTarget` event) across ANY two
    M-mode ROM states with arbitrary differing secret `a0` (`pte`) and matching public `ra`. -/
theorem sv39_pte_leaf_branchless_ct_trace_equiv (st1 st2 : Stage3State)
    (hLow : RegLowEquiv (taintMaskOf [10#5]) st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 * sv39_pte_is_valid_leaf_branchless_words.length ≤ 0x80001000)
    (hPmp1 : st1.pmpcfg0 = 0#64) (hPmp2 : st2.pmpcfg0 = 0#64)
    (hCode1 : ctCodeAt st1.mem st1.pc sv39_pte_is_valid_leaf_branchless_words)
    (hCode2 : ctCodeAt st2.mem st2.pc sv39_pte_is_valid_leaf_branchless_words) :
    collectCtTrace sv39_pte_is_valid_leaf_branchless_words.length st1 =
      collectCtTrace sv39_pte_is_valid_leaf_branchless_words.length st2 :=
  sv39_pte_leaf_branchless_ct_trace_equiv_pmp st1 st2 hLow hPriv hH hT hLo hHi
    (ctMModePmpReady_of_pmpOff st1 hPmp1) (ctMModePmpReady_of_pmpOff st2 hPmp2) hCode1 hCode2

/-- **Theorem 2c (`sv39_pte_leaf_branchless_sys_ct_equiv`):**
    Full tightened `LeafFuncSysCtEquiv` certificate uniting C-ABI + memory + `uartTx` +
    privileged CSR invariance with static `checkBlockCtOk` and locked-PMP dynamic 6-cycle
    `collectCtTrace` noninterference under secret `a0` (`pte`). -/
theorem sv39_pte_leaf_branchless_sys_ct_equiv :
    LeafFuncSysCtEquiv rv64_sv39_pte_is_valid_leaf_words sv39_pte_is_valid_leaf_branchless_words
      16 8 10#5 (taintMaskOf [10#5]) (fun regs => regs 1#5 = RustcValidation.RET_ADDR) :=
  ⟨sv39_pte_leaf_branchless_superopt_equiv.1,
   sv39_pte_leaf_branchless_superopt_equiv.2.2.2.1,
   sv39_pte_leaf_branchless_ct_trace_equiv_pmp⟩

/-- Backwards-compatible `LeafFuncAbiCtEquiv` specialization of `sv39_pte_leaf_branchless_sys_ct_equiv`. -/
theorem sv39_pte_leaf_branchless_abi_ct_equiv :
    LeafFuncAbiCtEquiv rv64_sv39_pte_is_valid_leaf_words sv39_pte_is_valid_leaf_branchless_words
      16 8 10#5 (taintMaskOf [10#5]) (fun regs => regs 1#5 = RustcValidation.RET_ADDR) :=
  leafFuncAbiCtEquiv_of_sysCtEquiv sv39_pte_leaf_branchless_sys_ct_equiv

/-- `rv64_vault_otp_seal_byte_words` (2 insns) is constant-time under secret `(a0=msg, a1=key)`
    and public return address `ra`. -/
theorem rustc_vault_otp_ct_certified :
    checkBlockCtOk rv64_vault_otp_seal_byte_words (taintMaskOf [10#5, 11#5]) = true := by
  decide

/-- Dynamic 2-cycle `collectCtTrace` equivalence (including `ret` `jalrTarget`) for live
    `rustc 1.100.0` `rv64_vault_otp_seal_byte_words` under arbitrary differing secret `(a0, a1)`. -/
theorem rustc_vault_otp_ct_trace_equiv (st1 st2 : Stage3State)
    (hLow : RegLowEquiv (taintMaskOf [10#5, 11#5]) st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 * rv64_vault_otp_seal_byte_words.length ≤ 0x80001000)
    (hPmp1 : st1.pmpcfg0 = 0#64) (hPmp2 : st2.pmpcfg0 = 0#64)
    (hCode1 : ctCodeAt st1.mem st1.pc rv64_vault_otp_seal_byte_words)
    (hCode2 : ctCodeAt st2.mem st2.pc rv64_vault_otp_seal_byte_words) :
    collectCtTrace rv64_vault_otp_seal_byte_words.length st1 =
      collectCtTrace rv64_vault_otp_seal_byte_words.length st2 := by
  let pre := rv64_vault_otp_seal_byte_words.take 1
  have hEq : rv64_vault_otp_seal_byte_words = pre ++ [0x00008067#32] := rfl
  rw [hEq] at hHi hCode1 hCode2 ⊢
  exact (checkLeafCt_trace_sound pre 0x00008067#32 0#5 1#5 0#12 (taintMaskOf [10#5, 11#5])
    (taintMaskOf [10#5, 11#5]) st1 st2 hLow hPriv hH hT hLo hHi hPmp1 hPmp2 hCode1 hCode2
    (by decide) (by decide) (by decide)).1

/-- `P61Rv64Mac.wcMac61Routine` (21 insns) passes `checkBlockCtOk` AND emits BIT-IDENTICAL
    multi-cycle `collectCtTrace 21` traces across ANY two M-mode ROM states with ARBITRARY
    differing secret keys `(k1, k2)` and message `msg`. -/
theorem wcMac61Routine_ct_trace_equiv (st1 st2 : Stage3State)
    (hLow : RegLowEquiv (taintMaskOf [10#5, 11#5, 12#5]) st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 * wcMac61Routine.length ≤ 0x80001000)
    (hPmp1 : st1.pmpcfg0 = 0#64) (hPmp2 : st2.pmpcfg0 = 0#64)
    (hCode1 : ctCodeAt st1.mem st1.pc wcMac61Routine)
    (hCode2 : ctCodeAt st2.mem st2.pc wcMac61Routine) :
    collectCtTrace wcMac61Routine.length st1 = collectCtTrace wcMac61Routine.length st2 := by
  have hAll : wcMac61Routine.all isStraightLineCtAlu = true := by decide
  have hCt : ∃ m', checkBlockCt wcMac61Routine (taintMaskOf [10#5, 11#5, 12#5]) = some m' := by
    have hOk : checkBlockCtOk wcMac61Routine (taintMaskOf [10#5, 11#5, 12#5]) = true := by decide
    unfold checkBlockCtOk at hOk
    cases h : checkBlockCt wcMac61Routine (taintMaskOf [10#5, 11#5, 12#5]) with
    | none => rw [h] at hOk; cases hOk
    | some m' => exact ⟨m', rfl⟩
  rcases hCt with ⟨m', hm'⟩
  exact (checkBlockCt_trace_sound wcMac61Routine _ m' st1 st2 hLow hPriv hH hT hLo hHi hPmp1 hPmp2 hCode1 hCode2 hAll hm').1

private def wcMacCtS1 : List (BitVec 32) := rv64_wc_mac_block_words.take 12
private def wcMacCtS2 : List (BitVec 32) := (rv64_wc_mac_block_words.drop 12).take 12
private def wcMacCtS3 : List (BitVec 32) := (rv64_wc_mac_block_words.drop 24).take 12
private def wcMacCtS4 : List (BitVec 32) := rv64_wc_mac_block_words.drop 36

private theorem wcMacCt_split :
    rv64_wc_mac_block_words = wcMacCtS1 ++ wcMacCtS2 ++ wcMacCtS3 ++ wcMacCtS4 := rfl

private theorem wcMacCt_m1 : checkBlockCt wcMacCtS1 (taintMaskOf [10#5, 11#5, 12#5]) = some (taintMaskOf [10#5, 11#5, 12#5, 14#5, 15#5, 16#5, 17#5, 13#5]) := by decide
private theorem wcMacCt_m2 : checkBlockCt wcMacCtS2 (taintMaskOf [10#5, 11#5, 12#5, 14#5, 15#5, 16#5, 17#5, 13#5]) = some (taintMaskOf [10#5, 11#5, 12#5, 14#5, 15#5, 16#5, 17#5, 13#5]) := by decide
private theorem wcMacCt_m3 : checkBlockCt wcMacCtS3 (taintMaskOf [10#5, 11#5, 12#5, 14#5, 15#5, 16#5, 17#5, 13#5]) = some (taintMaskOf [10#5, 11#5, 13#5, 15#5, 16#5, 17#5]) := by decide
private theorem wcMacCt_m4 : checkBlockCt wcMacCtS4 (taintMaskOf [10#5, 11#5, 13#5, 15#5, 16#5, 17#5]) = some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 15#5, 16#5, 17#5]) := by decide

private theorem wcMacCt_full :
    checkBlockCt rv64_wc_mac_block_words (taintMaskOf [10#5, 11#5, 12#5]) =
      some (taintMaskOf [10#5, 11#5, 12#5, 13#5, 15#5, 16#5, 17#5]) := by
  have h12 := checkBlockCt_append_step (by decide) wcMacCt_m1 wcMacCt_m2
  have h123 := checkBlockCt_append_step (by decide) h12 wcMacCt_m3
  have h1234 := checkBlockCt_append_step (by decide) h123 wcMacCt_m4
  rw [← wcMacCt_split] at h1234
  exact h1234

/-- Live 48-instruction `rustc 1.100.0` `rv64_wc_mac_block_words` is certified constant-time
    under secret `(a0=k1, a1=k2, a2=msg)` and public return address `ra` (verified in 4 bounded
    12-word chunks to keep in-browser `nanoda_lib` Wasm RAM minimal). -/
theorem rustc_wc_mac_block_ct_certified :
    checkBlockCtOk rv64_wc_mac_block_words (taintMaskOf [10#5, 11#5, 12#5]) = true := by
  unfold checkBlockCtOk; rw [wcMacCt_full]; rfl

/-- Dynamic 48-cycle `collectCtTrace` equivalence (including `ret` `jalrTarget`) for live
    `rustc 1.100.0` `rv64_wc_mac_block_words` under arbitrary differing secret `(a0, a1, a2)`. -/
theorem rustc_wc_mac_block_ct_trace_equiv (st1 st2 : Stage3State)
    (hLow : RegLowEquiv (taintMaskOf [10#5, 11#5, 12#5]) st1 st2)
    (hPriv : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hLo : 0x80000000 ≤ st1.pc.toNat) (hHi : st1.pc.toNat + 4 * rv64_wc_mac_block_words.length ≤ 0x80001000)
    (hPmp1 : st1.pmpcfg0 = 0#64) (hPmp2 : st2.pmpcfg0 = 0#64)
    (hCode1 : ctCodeAt st1.mem st1.pc rv64_wc_mac_block_words)
    (hCode2 : ctCodeAt st2.mem st2.pc rv64_wc_mac_block_words) :
    collectCtTrace rv64_wc_mac_block_words.length st1 =
      collectCtTrace rv64_wc_mac_block_words.length st2 := by
  let pre := rv64_wc_mac_block_words.take 47
  have hPreAlu : pre.all isStraightLineCtAlu = true := by
    have h1 : (pre.take 16).all isStraightLineCtAlu = true := by decide
    have h2 : ((pre.drop 16).take 16).all isStraightLineCtAlu = true := by decide
    have h3 : (pre.drop 32).all isStraightLineCtAlu = true := by decide
    have hsp : pre = pre.take 16 ++ (pre.drop 16).take 16 ++ pre.drop 32 := rfl
    rw [hsp, List.all_append, List.all_append, h1, h2, h3]; rfl
  have hEq : rv64_wc_mac_block_words = pre ++ [0x00008067#32] := rfl
  have hCt := wcMacCt_full
  rw [hEq] at hHi hCode1 hCode2 hCt ⊢
  exact (checkLeafCt_trace_sound pre 0x00008067#32 0#5 1#5 0#12
    (taintMaskOf [10#5, 11#5, 12#5]) _ st1 st2 hLow hPriv hH hT hLo hHi hPmp1 hPmp2
    hCode1 hCode2 hPreAlu (by decide) hCt).1

/-- Straight-line 26-instruction Horner `wcPolyHash` loop pre-body (`104` bytes):
    - `a0` (`x10`) = running Horner accumulator `acc < P61` (secret)
    - `a1` (`x11`) = field key `k1 < P61` (secret, **preserved across every iteration**)
    - `a2` (`x12`) = loaded message block `m_i < P61` from `0(a3)` (secret)
    - `a3` (`x13`) = public DRAM message pointer (`+= 8` per iteration)
    - `a4` (`x14`) = public remaining block counter (`-= 1` per iteration)
    Computes `a0 := (((acc + m_i) % P61) * k1) % P61`, matching `ItsCrypto.wcPolyHash` exactly. -/
def hornerMac61PreBody : List (BitVec 32) :=
  [ encLd    12#5 13#5 0#12      -- 0:     a2 := mem64[a3]  (public addr; loaded block tainted)
  , encAddi  28#5 0#5 (-1#12)    -- 1:     t3 := -1
  , encSrli  28#5 28#5 3#6       -- 2:     t3 := P61_BV = 2^61 - 1
  ] ++ wcMac61AddTail             -- 3..7:  a0 := (a0 + a2) mod P61  (5 insns, preserves a1, a3, a4)
    ++ p61MulRoutine              -- 8..23: a0 := (a0 * a1) mod P61  (16 insns, preserves a1, a3, a4)
    ++ [ encAddi 13#5 13#5 8#12   -- 24:    a3 += 8  (public ptr stays public)
       , encAddi 14#5 14#5 (-1#12) -- 25:   a4 -= 1  (public counter stays public)
       ]

/-- Single-exit loop back-branch terminator (`bne a4, x0, -104`, targeting `-26 * 4 = -104` bytes). -/
def hornerMac61BackBranch : BitVec 32 :=
  encBne 14#5 0#5 (-104#13)

/-- Complete 27-instruction (`108`-byte) single-exit constant-time Horner `wcPolyHash` loop. -/
def hornerMac61LoopBody : List (BitVec 32) :=
  hornerMac61PreBody ++ [hornerMac61BackBranch]

private def hornerInvMask : TaintMask := taintMaskOf [5#5, 6#5, 7#5, 10#5, 11#5, 12#5]
private def hornerS1 : List (BitVec 32) := [encLd 12#5 13#5 0#12, encAddi 28#5 0#5 (-1#12), encSrli 28#5 28#5 3#6] ++ wcMac61AddTail
private def hornerS2 : List (BitVec 32) := p61MulRoutine.take 8
private def hornerS3 : List (BitVec 32) := p61MulRoutine.drop 8
private def hornerS4 : List (BitVec 32) := [encAddi 13#5 13#5 8#12, encAddi 14#5 14#5 (-1#12)]

private theorem horner_pre_split :
    hornerMac61PreBody = hornerS1 ++ hornerS2 ++ hornerS3 ++ hornerS4 := rfl

private theorem horner_ct_1 : checkBlockCt hornerS1 hornerInvMask = some hornerInvMask := by decide
private theorem horner_ct_2 : checkBlockCt hornerS2 hornerInvMask = some hornerInvMask := by decide
private theorem horner_ct_3 : checkBlockCt hornerS3 hornerInvMask = some hornerInvMask := by decide
private theorem horner_ct_4 : checkBlockCt hornerS4 hornerInvMask = some hornerInvMask := by decide

private theorem horner_pre_all_step : hornerMac61PreBody.all isStraightLineCtStep = true := by
  have h1 : hornerS1.all isStraightLineCtStep = true := by decide
  have h2 : hornerS2.all isStraightLineCtStep = true := by decide
  have h3 : hornerS3.all isStraightLineCtStep = true := by decide
  have h4 : hornerS4.all isStraightLineCtStep = true := by decide
  rw [horner_pre_split, List.all_append, List.all_append, List.all_append, h1, h2, h3, h4]; rfl

private theorem horner_pre_ct : checkBlockCt hornerMac61PreBody hornerInvMask = some hornerInvMask := by
  have h12 := checkBlockCt_append_step (by decide) horner_ct_1 horner_ct_2
  have h123 := checkBlockCt_append_step (by decide) h12 horner_ct_3
  have h1234 := checkBlockCt_append_step (by decide) h123 horner_ct_4
  rw [← horner_pre_split] at h1234
  exact h1234

private theorem checkLoopCt_of_parts (mInit mInv mEnd mAfter : TaintMask)
    (pre : List (BitVec 32)) (br : BitVec 32)
    (h1 : taintSubset mInit mInv = true)
    (h2 : pre.all isStraightLineCtStep = true)
    (h3 : isBackBranchWithOff br (-(BitVec.ofNat 64 (4 * pre.length))) = true)
    (h4 : checkBlockCt pre mInv = some mEnd)
    (h5 : checkInstrCt mEnd br = some mAfter)
    (h6 : taintSubset mAfter mInv = true) :
    checkLoopCt mInit mInv pre br = true := by
  unfold checkLoopCt
  simp [h1, h2, h3, h4, h5, h6]

/-- **Theorem 3a (`horner_mac61_loop_ct_cert`):**
    Certifies the 27-instruction single-exit Horner `wcPolyHash` loop under hardened
    `ConstTime.checkLoopCt` (strictly non-control-flow 26-insn pre-body, exact `-104`-byte
    public back-branch `bne a4, x0, -104`, public pointer `a3` & counter `a4` untainted). -/
theorem horner_mac61_loop_ct_cert :
    LoopStepCtCert
      (taintMaskOf [10#5, 11#5])
      (taintMaskOf [5#5, 6#5, 7#5, 10#5, 11#5, 12#5])
      hornerMac61PreBody hornerMac61BackBranch :=
  checkLoopCt_of_parts _ hornerInvMask hornerInvMask hornerInvMask
    hornerMac61PreBody hornerMac61BackBranch
    (by decide) horner_pre_all_step (by decide) horner_pre_ct (by decide) (by decide)

/-! ### Section 5: Kernel-Verified Rejected Equivalence Mutants (Negative Witnesses) -/

/-- Mutant 1: corrupted Sv39 bit-table (`0x8AA8` instead of `0x8A88`, admitting reserved `W=1, R=0` PTE `5`). -/
def mutant_sv39_reserved_rw_words : List (BitVec 32) := [
  encAndi 10#5 10#5 15#12,
  encLui  11#5 0x9#20,
  encAddi 11#5 11#5 (BitVec.ofInt 12 (-1368)), -- 0x8AA8 (bit 5 corrupted!)
  encSrl  10#5 11#5 10#5,
  encAndi 10#5 10#5 1#12,
  0x00008067#32
]

private def mutantSv39Mem : BitVec 64 → BitVec 8 :=
  initStage3Mem mutant_sv39_reserved_rw_words [] []

private theorem mutSv39_w0 : readU32 mutantSv39Mem 0x80000000#64 = encAndi 10#5 10#5 15#12 := by decide
private theorem mutSv39_w1 : readU32 mutantSv39Mem 0x80000004#64 = encLui 11#5 0x9#20 := by decide
private theorem mutSv39_w2 : readU32 mutantSv39Mem 0x80000008#64 = encAddi 11#5 11#5 (BitVec.ofInt 12 (-1368)) := by decide
private theorem mutSv39_w3 : readU32 mutantSv39Mem 0x8000000C#64 = encSrl 10#5 11#5 10#5 := by decide
private theorem mutSv39_w4 : readU32 mutantSv39Mem 0x80000010#64 = encAndi 10#5 10#5 1#12 := by decide
private theorem mutSv39_w5 : readU32 mutantSv39Mem 0x80000014#64 = 0x00008067#32 := by decide
private theorem dec_mutSv39_2 : decodeStage3 (encAddi 11#5 11#5 (BitVec.ofInt 12 (-1368))) = .base (.addi 11#5 11#5 (BitVec.ofInt 12 (-1368))) := rfl

/-- Mutant 1 REJECTED in pure kernel: `mutant_sv39_reserved_rw_words` disagrees with real `rustc`
    `rv64_sv39_pte_is_valid_leaf_words` on reserved `V|W` (`0x5`) PTE! -/
theorem mutant_sv39_reserved_rw_rejected :
    ¬ LeafFuncEquiv rv64_sv39_pte_is_valid_leaf_words mutant_sv39_reserved_rw_words 16 8 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR else if r == 10#5 then 5#64 else 0#64
  have h := (hEq regs rfl).2.2.2.2.2.2.1
  have hRustc : readReg3 (execRv64Func 16 (mkRv64CallState rv64_sv39_pte_is_valid_leaf_words regs)) 10#5 = 0#64 := by
    have hV := (rustc_sv39_pte_is_valid_leaf_valid regs 5#64 rfl rfl).2.2.2
    rw [hV]; decide
  have hMut : readReg3 (execRv64Func 8 (mkRv64CallState mutant_sv39_reserved_rw_words regs)) 10#5 = 1#64 := by
    decide
  rw [hRustc, hMut] at h
  cases h

/-- Mutant 2: skipped OTP XOR (`nop; ret` instead of `xor a0, a1, a0; ret`). -/
def mutant_otp_skip_xor_words : List (BitVec 32) := [
  encAddi 0#5 0#5 0#12,
  0x00008067#32
]

/-- Mutant 2 REJECTED in pure kernel: skipping OTP XOR leaves plaintext `0x42` unencrypted under key `0x5A`. -/
theorem mutant_otp_skip_xor_rejected :
    ¬ LeafFuncEquiv rv64_vault_otp_seal_byte_words mutant_otp_skip_xor_words 4 4 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR else if r == 10#5 then 0x42#64 else if r == 11#5 then 0x5A#64 else 0#64
  have h := (hEq regs rfl).2.2.2.2.2.2.1
  have hne : readReg3 (execRv64Func 4 (mkRv64CallState rv64_vault_otp_seal_byte_words regs)) 10#5 ≠
             readReg3 (execRv64Func 4 (mkRv64CallState mutant_otp_skip_xor_words regs)) 10#5 := by
    decide
  exact hne h

private def fastRegGet (regs : BitVec 5 → BitVec 64) (r : BitVec 5) : BitVec 64 :=
  if r == 0#5 then 0#64 else regs r

private def fastRegSet (regs : BitVec 5 → BitVec 64) (rd : BitVec 5) (v : BitVec 64) : BitVec 5 → BitVec 64 :=
  if rd == 0#5 then regs else fun k => if k == rd then v else regs k

private def fastStepAlu (w : BitVec 32) (regs : BitVec 5 → BitVec 64) : Option (BitVec 5 → BitVec 64) :=
  match decodeStage3 w with
  | .mul rd rs1 rs2 => some (fastRegSet regs rd (fastRegGet regs rs1 * fastRegGet regs rs2))
  | .mulhu rd rs1 rs2 => some (fastRegSet regs rd (BitVec.ofNat 64 (((fastRegGet regs rs1).toNat * (fastRegGet regs rs2).toNat) >>> 64)))
  | .base (.addi rd rs1 imm12) => some (fastRegSet regs rd (fastRegGet regs rs1 + imm12.signExtend 64))
  | .base (.slli rd rs1 shamt) => some (fastRegSet regs rd (fastRegGet regs rs1 <<< shamt.toNat))
  | .base (.srli rd rs1 shamt) => some (fastRegSet regs rd (fastRegGet regs rs1 >>> shamt.toNat))
  | .base (.add rd rs1 rs2) => some (fastRegSet regs rd (fastRegGet regs rs1 + fastRegGet regs rs2))
  | .base (.sub rd rs1 rs2) => some (fastRegSet regs rd (fastRegGet regs rs1 - fastRegGet regs rs2))
  | .base (.sltu rd rs1 rs2) => some (fastRegSet regs rd (if BitVec.ult (fastRegGet regs rs1) (fastRegGet regs rs2) then 1#64 else 0#64))
  | .base (.and rd rs1 rs2) => some (fastRegSet regs rd (fastRegGet regs rs1 &&& fastRegGet regs rs2))
  | .base (.or rd rs1 rs2) => some (fastRegSet regs rd (fastRegGet regs rs1 ||| fastRegGet regs rs2))
  | _ => none

private def fastRunAlu : List (BitVec 32) → (BitVec 5 → BitVec 64) → Option (BitVec 5 → BitVec 64)
  | [], regs => some regs
  | w :: ws, regs => match fastStepAlu w regs with | none => none | some r' => fastRunAlu ws r'

private theorem readReg3_eq_fastRegGet (st : Stage3State) (r : BitVec 5) :
    readReg3 st r = fastRegGet st.regs r := rfl

private theorem runStage3_eq_fastRunAlu_state (words : List (BitVec 32)) :
    ∀ (st : Stage3State) (rOut : BitVec 5 → BitVec 64),
      st.privMode = PRIV_M → st.halted = false → st.trapped = false → st.pmpcfg0 = 0#64 →
      0x80000000 ≤ st.pc.toNat → st.pc.toNat + 4 * words.length ≤ 0x80001000 →
      codeLoadedAt st.mem st.pc words →
      fastRunAlu words st.regs = some rOut →
      runStage3 words.length st =
        { st with mcycle := st.mcycle + words.length,
                  pc := st.pc + BitVec.ofNat 64 (4 * words.length),
                  regs := rOut } := by
  induction words with
  | nil =>
    intro st rOut _ _ _ _ _ _ _ hA
    unfold fastRunAlu at hA; cases hA; simp [runStage3]
  | cons w ws ih =>
    intro st rOut hP hH hT hPmp hLo hHi hCode hA
    unfold fastRunAlu at hA
    cases hs : fastStepAlu w st.regs with
    | none => rw [hs] at hA; cases hA
    | some r1 =>
      rw [hs] at hA
      have hw0 : readU32 st.mem st.pc = w := by simpa using hCode 0 w rfl
      have hStep : stepStage3 st = { st with mcycle := st.mcycle + 1, pc := st.pc + 4#64, regs := r1 } := by
        have hAluW : stepAluWord w st.regs = some r1 := by
          unfold fastStepAlu at hs
          unfold stepAluWord
          clear hw0 hP hH hT hPmp hLo hHi hCode hA ih rOut ws
          generalize decodeStage3 w = ins at hs ⊢
          cases ins with
          | mul _ _ _ | mulhu _ _ _ => exact hs
          | base b =>
            cases b with
            | addi _ _ _ | slli _ _ _ | srli _ _ _ | add _ _ _ | sub _ _ _ | sltu _ _ _ | and _ _ _ | or _ _ _ =>
              exact hs
            | _ => cases hs
          | _ => cases hs
        exact stepStage3_eq_of_stepAluWord st w r1 hP hH hLo (by simp at hHi; omega)
          (fun a _ => pmpAllow8_mmode_of_pmpcfg0_zero st hPmp a) hw0 hAluW
      have hCodeRest : codeLoadedAt st.mem (st.pc + 4#64) ws := by
        intro i wi hwi
        have haddr : st.pc + 4#64 + BitVec.ofNat 64 (4 * i) = st.pc + BitVec.ofNat 64 (4 * (i + 1)) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [haddr]; exact hCode (i + 1) wi hwi
      have hPc1 : (st.pc + 4#64).toNat = st.pc.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; simp at hHi; omega
      simp only [List.length_cons, runStage3, hStep]
      rw [ih { st with mcycle := st.mcycle + 1, pc := st.pc + 4#64, regs := r1 } rOut
        hP hH hT hPmp (by dsimp only; omega) (by dsimp only; simp at hHi; omega) hCodeRest hA]
      have hPcEq : st.pc + 4#64 + BitVec.ofNat 64 (4 * ws.length) = st.pc + BitVec.ofNat 64 (4 * (ws.length + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hMcEq : st.mcycle + 1 + ws.length = st.mcycle + (ws.length + 1) := by omega
      simp only [hPcEq, hMcEq]

private theorem runStage3_eq_fastRunAlu (words : List (BitVec 32))
    (st : Stage3State) (rOut : BitVec 5 → BitVec 64)
    (hP : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false) (hPmp : st.pmpcfg0 = 0#64)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 * words.length ≤ 0x80001000)
    (hCode : codeLoadedAt st.mem st.pc words) (hA : fastRunAlu words st.regs = some rOut) :
    (runStage3 words.length st).regs = rOut := by
  rw [runStage3_eq_fastRunAlu_state words st rOut hP hH hT hPmp hLo hHi hCode hA]

private theorem fastRegGet_set_eq (regs : BitVec 5 → BitVec 64) (rd : BitVec 5) (v : BitVec 64)
    (hne : rd ≠ 0#5) : fastRegGet (fastRegSet regs rd v) rd = v := by
  unfold fastRegGet fastRegSet; simp [hne]

private theorem fastRegGet_set_ne (regs : BitVec 5 → BitVec 64) (rd r : BitVec 5) (v : BitVec 64)
    (hne : r ≠ rd) : fastRegGet (fastRegSet regs rd v) r = fastRegGet regs r := by
  unfold fastRegGet fastRegSet
  by_cases hr0 : r = 0#5
  · subst hr0; simp
  · by_cases hrd0 : rd = 0#5
    · subst hrd0; simp [hr0]
    · simp [hr0, hrd0, hne]

private theorem fastRunAlu_append {xs ys : List (BitVec 32)} {r0 r1 r2 : BitVec 5 → BitVec 64}
    (hx : fastRunAlu xs r0 = some r1) (hy : fastRunAlu ys r1 = some r2) :
    fastRunAlu (xs ++ ys) r0 = some r2 := by
  induction xs generalizing r0 with
  | nil => unfold fastRunAlu at hx; cases hx; exact hy
  | cons w ws ih =>
    unfold fastRunAlu at hx
    cases hs : fastStepAlu w r0 with
    | none => rw [hs] at hx; cases hx
    | some rm => rw [hs] at hx; simp only [List.cons_append, fastRunAlu, hs]; exact ih hx

private theorem runStage3_add_se (a b : Nat) (st : Stage3State) :
    runStage3 (a + b) st = runStage3 b (runStage3 a st) := by
  induction a generalizing st with
  | zero => simp [runStage3]
  | succ k ih => simp only [Nat.succ_add, runStage3]; exact ih (stepStage3 st)

private theorem runStage3_one_se (st : Stage3State) : runStage3 1 st = stepStage3 st := rfl

private theorem stepStage3_ld_a2_exact (st : Stage3State)
    (hP : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hPmp : st.pmpcfg0 = 0#64) (hMprv : st.mstatus.getLsbD 17 = false) (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hW : readU32 st.mem st.pc = encLd 12#5 13#5 0#12)
    (hDram : inDramRange (readReg3 st 13#5) 8 = true) :
    stepStage3 st =
      { st with mcycle := st.mcycle + 1, pc := st.pc + 4#64,
                regs := fastRegSet st.regs 12#5 (readU64 st.mem (readReg3 st 13#5)) } := by
  have ⟨hb, ht, hd, hw⟩ := sv39_step_bare st (encLd 12#5 13#5 0#12) hP hH hT hLo hHi hPmp hW
  have hc : st.stopped = false := hH
  have hDec : decodeStage3 (encLd 12#5 13#5 0#12) = .base (.ld 12#5 13#5 0#12) := rfl
  unfold stepStage3
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, ht, hd, Bool.not_true, hw, hDec]
  have hBump : bumpDataWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } := by
    unfold bumpDataWalk; rw [effectivePriv_of_mprv hMprv]; simp [hP]
  have hView : ({ st with mcycle := st.mcycle + 1 } : Stage3State).dataView = { st with mcycle := st.mcycle + 1 } := by
    unfold Stage3State.dataView; rw [effectivePriv_of_mprv hMprv]
  unfold doLoad3
  rw [hBump]; dsimp only; rw [hView]
  clear hBump hView hMprv
  cases st with
  | mk pc regs mem pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 mstatus mtvec mepc mcause mtval satp mcycle mmuWalks privMode uartTx halted trapped aux =>
    simp only at hP hPmp hDram
    subst hP hPmp
    let st1 : Stage3State :=
      { pc := pc, regs := regs, mem := mem, pmpcfg0 := 0#64, pmpaddr0 := a0, pmpaddr1 := a1,
        pmpaddr2 := a2, pmpaddr3 := a3, pmpaddr4 := a4, pmpaddr5 := a5, pmpaddr6 := a6,
        pmpaddr7 := a7, mstatus := mstatus, mtvec := mtvec, mepc := mepc, mcause := mcause,
        mtval := mtval, satp := satp, mcycle := mcycle + 1, mmuWalks := mmuWalks,
        privMode := PRIV_M, uartTx := uartTx, halted := halted, trapped := trapped, aux := aux }
    let va : BitVec 64 := readReg3 st1 13#5 + (0#12).signExtend 64
    have hva : va = readReg3 st1 13#5 := by
      simp only [va, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
    have hpmpA : ∀ a, pmpAllow8 st1 PRIV_M a PMP_R = true := fun a => by
      unfold pmpAllow8 pmpAllow8Raw; simp [st1, pmpEntryMatch, PRIV_M]
    have hpmp8 : pmpAllow8Range st1 PRIV_M va 8 PMP_R = true := by
      have hSplit := pmpSplitsDword8_of_napotOnly st1
        (show PmpNapotOnly 0#64 by unfold PmpNapotOnly; decide) va
      unfold pmpAllow8Range; simp [hpmpA, hSplit]
    change (match (if pmpAllow8Range st1 PRIV_M va 8 PMP_R then TransResult.ok va else TransResult.accessFault) with
            | .pageFault => _ | .accessFault => _ | .misaligned => _
            | .ok pa => if inDramRange pa 8 then { writeReg3 st1 12#5 (readU64 st1.mem pa) with pc := pc + 4#64 } else _) = _
    rw [hpmp8]; simp only [↓reduceIte]
    have hd' : inDramRange va 8 = true := by rw [hva]; exact hDram
    rw [hd']; simp only [↓reduceIte, hva]
    unfold writeReg3 fastRegSet; rfl

private theorem stepStage3_bne_a4_exact (st : Stage3State)
    (hP : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hPmp : st.pmpcfg0 = 0#64) (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hW : readU32 st.mem st.pc = hornerMac61BackBranch)
    (hAl : jumpMisaligned (st.pc + (-104#13).signExtend 64) = false) :
    stepStage3 st =
      { st with mcycle := st.mcycle + 1,
                pc := if readReg3 st 14#5 != 0#64 then st.pc + (-104#13).signExtend 64 else st.pc + 4#64 } := by
  have ⟨hb, ht, hd, hw⟩ := sv39_step_bare st hornerMac61BackBranch hP hH hT hLo hHi hPmp hW
  have hc : st.stopped = false := hH
  have hDec : decodeStage3 hornerMac61BackBranch = .base (.bne 14#5 0#5 (-104#13)) := rfl
  unfold stepStage3
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hb, ht, hd, Bool.not_true, hw, hDec, hAl, Bool.and_false]
  rfl

private theorem fastRunAlu_cons_of_step {w : BitVec 32} {ws : List (BitVec 32)} {r0 r1 r2 : BitVec 5 → BitVec 64}
    (h1 : fastStepAlu w r0 = some r1) (h2 : fastRunAlu ws r1 = some r2) :
    fastRunAlu (w :: ws) r0 = some r2 := by
  unfold fastRunAlu; rw [h1]; exact h2

private theorem fastRunAlu_hornerAdd (regs : BitVec 5 → BitVec 64) :
    ∃ rOut,
      fastRunAlu ([encAddi 28#5 0#5 (-1#12), encSrli 28#5 28#5 3#6] ++ wcMac61AddTail) regs = some rOut ∧
      fastRegGet rOut 10#5 = p61CondSub (fastRegGet regs 10#5 + fastRegGet regs 12#5) ∧
      ∀ r, r ≠ 5#5 → r ≠ 10#5 → r ≠ 28#5 → fastRegGet rOut r = fastRegGet regs r := by
  have d0 : decodeStage3 (encAddi 28#5 0#5 (-1#12)) = .base (.addi 28#5 0#5 (-1#12)) := rfl
  have d1 : decodeStage3 (encSrli 28#5 28#5 3#6) = .base (.srli 28#5 28#5 3#6) := rfl
  have d2 : decodeStage3 (encAdd REG_A0 REG_A0 REG_A2) = .base (.add 10#5 10#5 12#5) := rfl
  have d3 : decodeStage3 (encSltu REG_T0 REG_A0 REG_T3) = .base (.sltu 5#5 10#5 28#5) := rfl
  have d4 : decodeStage3 (encAddi REG_T0 REG_T0 (-1#12)) = .base (.addi 5#5 5#5 (-1#12)) := rfl
  have d5 : decodeStage3 (encAnd REG_T0 REG_T0 REG_T3) = .base (.and 5#5 5#5 28#5) := rfl
  have d6 : decodeStage3 (encSub REG_A0 REG_A0 REG_T0) = .base (.sub 10#5 10#5 5#5) := rfl
  have hP61 : (0#64 + (-1#12 : BitVec 12).signExtend 64) >>> 3 = P61_BV := by decide
  let r1 := fastRegSet regs 28#5 (0#64 + (-1#12).signExtend 64)
  let r2 := fastRegSet r1 28#5 P61_BV
  let sum := fastRegGet regs 10#5 + fastRegGet regs 12#5
  let r3 := fastRegSet r2 10#5 sum
  let lt : BitVec 64 := if BitVec.ult sum P61_BV then 1#64 else 0#64
  let r4 := fastRegSet r3 5#5 lt
  let r5 := fastRegSet r4 5#5 (lt + (-1#12).signExtend 64)
  let r6 := fastRegSet r5 5#5 ((lt + (-1#12).signExtend 64) &&& P61_BV)
  let r7 := fastRegSet r6 10#5 (sum - ((lt + (-1#12).signExtend 64) &&& P61_BV))
  have h36 : (3#6 : BitVec 6).toNat = 3 := rfl
  have ht3_1 : fastRegGet r1 28#5 = 0#64 + (-1#12).signExtend 64 := fastRegGet_set_eq _ _ _ (by decide)
  have ht3_2 : fastRegGet r2 28#5 = P61_BV := fastRegGet_set_eq _ _ _ (by decide)
  have ha0_2 : fastRegGet r2 10#5 = fastRegGet regs 10#5 := by
    rw [fastRegGet_set_ne _ _ _ _ (by decide), fastRegGet_set_ne _ _ _ _ (by decide)]
  have ha2_2 : fastRegGet r2 12#5 = fastRegGet regs 12#5 := by
    rw [fastRegGet_set_ne _ _ _ _ (by decide), fastRegGet_set_ne _ _ _ _ (by decide)]
  have ha0_3 : fastRegGet r3 10#5 = sum := fastRegGet_set_eq _ _ _ (by decide)
  have ht3_3 : fastRegGet r3 28#5 = P61_BV := by rw [fastRegGet_set_ne _ _ _ _ (by decide), ht3_2]
  have ht0_4 : fastRegGet r4 5#5 = lt := fastRegGet_set_eq _ _ _ (by decide)
  have ht0_5 : fastRegGet r5 5#5 = lt + (-1#12).signExtend 64 := fastRegGet_set_eq _ _ _ (by decide)
  have ht3_5 : fastRegGet r5 28#5 = P61_BV := by
    rw [fastRegGet_set_ne _ _ _ _ (by decide), fastRegGet_set_ne _ _ _ _ (by decide), ht3_3]
  have ht0_6 : fastRegGet r6 5#5 = (lt + (-1#12).signExtend 64) &&& P61_BV := fastRegGet_set_eq _ _ _ (by decide)
  have ha0_6 : fastRegGet r6 10#5 = sum := by
    rw [fastRegGet_set_ne _ _ _ _ (by decide), fastRegGet_set_ne _ _ _ _ (by decide),
        fastRegGet_set_ne _ _ _ _ (by decide), ha0_3]
  have hs0 : fastStepAlu (encAddi 28#5 0#5 (-1#12)) regs = some r1 := by simp only [fastStepAlu, d0]; rfl
  have hs1 : fastStepAlu (encSrli 28#5 28#5 3#6) r1 = some r2 := by simp only [fastStepAlu, d1, ht3_1, h36, hP61]; rfl
  have hs2 : fastStepAlu (encAdd REG_A0 REG_A0 REG_A2) r2 = some r3 := by simp only [fastStepAlu, d2, ha0_2, ha2_2]; rfl
  have hs3 : fastStepAlu (encSltu REG_T0 REG_A0 REG_T3) r3 = some r4 := by simp only [fastStepAlu, d3, ha0_3, ht3_3]; rfl
  have hs4 : fastStepAlu (encAddi REG_T0 REG_T0 (-1#12)) r4 = some r5 := by simp only [fastStepAlu, d4, ht0_4]; rfl
  have hs5 : fastStepAlu (encAnd REG_T0 REG_T0 REG_T3) r5 = some r6 := by simp only [fastStepAlu, d5, ht0_5, ht3_5]; rfl
  have hs6 : fastStepAlu (encSub REG_A0 REG_A0 REG_T0) r6 = some r7 := by simp only [fastStepAlu, d6, ha0_6, ht0_6]; rfl
  refine ⟨r7, ?_, ?_, ?_⟩
  · exact fastRunAlu_cons_of_step hs0 <| fastRunAlu_cons_of_step hs1 <|
      fastRunAlu_cons_of_step hs2 <| fastRunAlu_cons_of_step hs3 <|
      fastRunAlu_cons_of_step hs4 <| fastRunAlu_cons_of_step hs5 <|
      fastRunAlu_cons_of_step hs6 rfl
  · rw [fastRegGet_set_eq _ _ _ (by decide)]; rfl
  · intro r h5 h10 h28
    rw [fastRegGet_set_ne _ _ _ _ h10, fastRegGet_set_ne _ _ _ _ h5, fastRegGet_set_ne _ _ _ _ h5,
        fastRegGet_set_ne _ _ _ _ h5, fastRegGet_set_ne _ _ _ _ h10, fastRegGet_set_ne _ _ _ _ h28,
        fastRegGet_set_ne _ _ _ _ h28]

private theorem runStage3_alu_preserves_pmpcfg0 (ws : List (BitVec 32)) :
    ∀ (st : Stage3State) (m m' : TaintMask),
      st.privMode = PRIV_M → st.halted = false → st.trapped = false → st.pmpcfg0 = 0#64 →
      0x80000000 ≤ st.pc.toNat → st.pc.toNat + 4 * ws.length ≤ 0x80001000 →
      ctCodeAt st.mem st.pc ws → ws.all isStraightLineCtAlu = true → checkBlockCt ws m = some m' →
      (runStage3 ws.length st).pmpcfg0 = 0#64 := by
  induction ws with
  | nil =>
    intro st _ _ _ _ _ hPmp _ _ _ _ _
    simpa [runStage3] using hPmp
  | cons w rest ih =>
    intro st m m' hP hH hT hPmp hLo hHi hCode hAll hCt
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    have hStepW : isStraightLineCtStep w = true := by simp [isStraightLineCtStep, hAll.1]
    have ⟨m1, hStepCt, hRestCt⟩ : ∃ m1, checkInstrCt m w = some m1 ∧ checkBlockCt rest m1 = some m' := by
      cases rest with
      | nil => exact ⟨m', hCt, rfl⟩
      | cons w2 ws' =>
        simp only [checkBlockCt, hStepW, ↓reduceIte] at hCt
        cases hc : checkInstrCt m w with
        | none => rw [hc] at hCt; cases hCt
        | some m1 => rw [hc] at hCt; exact ⟨m1, rfl, hCt⟩
    have hLowRefl : RegLowEquiv m st st := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    have hW : readU32 st.mem st.pc = w := by simpa using hCode 0 w rfl
    have hStep := checkInstrCt_step_alu_sound m m1 w st st hLowRefl hP hH hT hLo
      (by simp at hHi; omega) hPmp hPmp hW hW hAll.1 hStepCt
    have hCodeRest : ctCodeAt (stepStage3 st).mem (stepStage3 st).pc rest := by
      rw [hStep.2.2.2.1, hStep.2.2.1]
      intro i wi hwi
      have haddr : st.pc + 4#64 + BitVec.ofNat 64 (4 * i) = st.pc + BitVec.ofNat 64 (4 * (i + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr]; exact hCode (i + 1) wi hwi
    have hPc1 : (stepStage3 st).pc.toNat = st.pc.toNat + 4 := by
      rw [hStep.2.2.1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; simp at hHi; omega
    simp only [List.length_cons, runStage3]
    exact ih (stepStage3 st) m1 m'
      hStep.2.2.2.2.2.2.2.1 hStep.2.2.2.2.2.2.2.2.1 hStep.2.2.2.2.2.2.2.2.2
      hStep.2.2.2.2.2.1 (by omega) (by simp at hHi; omega) hCodeRest hAll.2 hRestCt

private theorem fastRunAlu_hornerPtrCnt (regs : BitVec 5 → BitVec 64) :
    ∃ rOut,
      fastRunAlu [encAddi 13#5 13#5 8#12, encAddi 14#5 14#5 (-1#12)] regs = some rOut ∧
      fastRegGet rOut 13#5 = fastRegGet regs 13#5 + 8#64 ∧
      fastRegGet rOut 14#5 = fastRegGet regs 14#5 + (-1#12).signExtend 64 ∧
      ∀ r, r ≠ 13#5 → r ≠ 14#5 → fastRegGet rOut r = fastRegGet regs r := by
  have d0 : decodeStage3 (encAddi 13#5 13#5 8#12) = .base (.addi 13#5 13#5 8#12) := rfl
  have d1 : decodeStage3 (encAddi 14#5 14#5 (-1#12)) = .base (.addi 14#5 14#5 (-1#12)) := rfl
  have h8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := by decide
  let r1 := fastRegSet regs 13#5 (fastRegGet regs 13#5 + 8#64)
  let r2 := fastRegSet r1 14#5 (fastRegGet regs 14#5 + (-1#12).signExtend 64)
  have ha4_1 : fastRegGet r1 14#5 = fastRegGet regs 14#5 := fastRegGet_set_ne _ _ _ _ (by decide)
  have hs0 : fastStepAlu (encAddi 13#5 13#5 8#12) regs = some r1 := by simp only [fastStepAlu, d0, h8]; rfl
  have hs1 : fastStepAlu (encAddi 14#5 14#5 (-1#12)) r1 = some r2 := by simp only [fastStepAlu, d1, ha4_1]; rfl
  refine ⟨r2, fastRunAlu_cons_of_step hs0 <| fastRunAlu_cons_of_step hs1 rfl,
    by rw [fastRegGet_set_ne _ _ _ _ (by decide), fastRegGet_set_eq _ _ _ (by decide)],
    by rw [fastRegGet_set_eq _ _ _ (by decide)],
    fun r h13 h14 => by rw [fastRegGet_set_ne _ _ _ _ h14, fastRegGet_set_ne _ _ _ _ h13]⟩

private def hornerAddWords : List (BitVec 32) :=
  [encAddi 28#5 0#5 (-1#12), encSrli 28#5 28#5 3#6] ++ wcMac61AddTail

private def hornerPtrCntWords : List (BitVec 32) :=
  [encAddi 13#5 13#5 8#12, encAddi 14#5 14#5 (-1#12)]

private def hornerAluMid : List (BitVec 32) :=
  hornerAddWords ++ p61MulRoutine ++ hornerPtrCntWords

private theorem hornerPre_eq_cons :
    hornerMac61PreBody = encLd 12#5 13#5 0#12 :: hornerAluMid := rfl

private theorem p61Mul_ct_all_alu : p61MulRoutine.all isStraightLineCtAlu = true := by
  have h1 : (p61MulRoutine.take 8).all isStraightLineCtAlu = true := by decide
  have h2 : (p61MulRoutine.drop 8).all isStraightLineCtAlu = true := by decide
  have hsp : p61MulRoutine = p61MulRoutine.take 8 ++ p61MulRoutine.drop 8 := rfl
  rw [hsp, List.all_append, h1, h2]; rfl

private theorem p61Mul_ct_block : checkBlockCt p61MulRoutine hornerInvMask = some hornerInvMask := by
  have hsp : p61MulRoutine = hornerS2 ++ hornerS3 := rfl
  rw [hsp]; exact checkBlockCt_append_step (by decide) horner_ct_2 horner_ct_3

private theorem bv64_add_neg1 (rem : Nat) :
    BitVec.ofNat 64 (rem + 1) + (-1#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 rem := by
  have h1 : (-1#12 : BitVec 12).signExtend 64 = -(1#64) := by decide
  have h0 : (1#64 : BitVec 64) + -(1#64) = 0#64 := by decide
  rw [h1, BitVec.ofNat_add, BitVec.add_assoc, h0, BitVec.add_zero]

private theorem bv64_add_4_add_28 (b : BitVec 64) :
    b + 4#64 + BitVec.ofNat 64 (4 * 7) = b + 32#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_add_32_add_64 (b : BitVec 64) :
    b + 32#64 + BitVec.ofNat 64 (4 * 16) = b + 96#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_add_96_add_8 (b : BitVec 64) :
    b + 96#64 + BitVec.ofNat 64 (4 * 2) = b + 104#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_add_104_sub_104 (b : BitVec 64) :
    b + 104#64 + (-104#13 : BitVec 13).signExtend 64 = b := by
  rw [BitVec.add_assoc]
  have h0 : (104#64 : BitVec 64) + (-104#13 : BitVec 13).signExtend 64 = 0#64 := by decide
  rw [h0, BitVec.add_zero]

private theorem bv64_add_104_add_4 (b : BitVec 64) :
    b + 104#64 + 4#64 = b + 108#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_add_small_toNat (b : BitVec 64) (k : Nat) (h : b.toNat + k < 2 ^ 64) :
    (b + BitVec.ofNat 64 k).toNat = b.toNat + k := by
  have hk : k < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]

private theorem bv64_ne_zero_of_lt (rem : Nat) (h : rem < 2 ^ 64) :
    (BitVec.ofNat 64 rem != 0#64) = decide (rem ≠ 0) := by
  by_cases hr : rem = 0
  · subst hr; decide
  · have hne : BitVec.ofNat 64 rem ≠ 0#64 := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at ht
      rw [Nat.mod_eq_of_lt h] at ht; exact hr ht
    simp [hr, hne]

private theorem p61_add_toNat_exact (a b : Fin P61) :
    (BitVec.ofNat 64 a.val + BitVec.ofNat 64 b.val).toNat = a.val + b.val ∧ a.val + b.val < 2 * P61 := by
  have hP61lt : P61 < 2 ^ 64 := by decide
  have h2P61lt : 2 * P61 < 2 ^ 64 := by decide
  have h1 : a.val < 2 ^ 64 := Nat.lt_trans a.isLt hP61lt
  have h2 : b.val < 2 ^ 64 := Nat.lt_trans b.isLt hP61lt
  have hsum : a.val + b.val < 2 * P61 := by have := a.isLt; have := b.isLt; omega
  refine ⟨?_, hsum⟩
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (Nat.lt_trans hsum h2P61lt)]

private theorem horner_slice_code {mem : BitVec 64 → BitVec 8} {basePc : BitVec 64}
    (hCode : ctCodeAt mem basePc hornerMac61LoopBody)
    (k : Nat) (sub : List (BitVec 32))
    (hSlice : ∀ i w, sub[i]? = some w → hornerMac61LoopBody[k + i]? = some w) :
    codeLoadedAt mem (basePc + BitVec.ofNat 64 (4 * k)) sub := by
  intro i wi hwi
  have haddr : basePc + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 (4 * i) =
      basePc + BitVec.ofNat 64 (4 * (k + i)) := by
    rw [BitVec.add_assoc]; congr 1
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [haddr]
  exact hCode (k + i) wi (hSlice i wi hwi)

/-- **Theorem 3b (`hornerMac61LoopBody_step_exact`):**
    Single-iteration functional exactness of the 27-instruction `hornerMac61LoopBody`:
    starting from `(a0 = acc < P61, a1 = k1 < P61, a3 = ptr, mem64[ptr] = m < P61, a4 = rem + 1)`,
    and from a loop address that is a multiple of 4 (a branch back to another address traps),
    executing 27 Stage-3 cycles computes `a0' = (((acc + m) % P61) * k1) % P61`, preserves `a1' = k1`,
    advances `a3' = ptr + 8`, decrements `a4' = rem`, and branches back to `basePc` iff `rem ≠ 0`
    (or exits cleanly to `basePc + 108` when `rem = 0`). `mstatus.MPRV` must be 0: the load of the
    block then uses the rights of M-mode. -/
theorem hornerMac61LoopBody_step_exact (st : Stage3State) (basePc ptr : BitVec 64)
    (acc k1 m : Fin P61) (rem : Nat) (hRem : rem + 1 < 2 ^ 64)
    (hPc : st.pc = basePc) (hAlign : jumpMisaligned basePc = false) (hP : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hPmp : st.pmpcfg0 = 0#64) (hMprv : st.mstatus.getLsbD 17 = false) (hLo : 0x80000000 ≤ basePc.toNat) (hHi : basePc.toNat + 4 * 27 ≤ 0x80001000)
    (hCode : ctCodeAt st.mem basePc hornerMac61LoopBody)
    (ha0 : readReg3 st 10#5 = BitVec.ofNat 64 acc.val)
    (ha1 : readReg3 st 11#5 = BitVec.ofNat 64 k1.val)
    (ha3 : readReg3 st 13#5 = ptr)
    (ha4 : readReg3 st 14#5 = BitVec.ofNat 64 (rem + 1))
    (hDram : inDramRange ptr 8 = true)
    (hMemM : readU64 st.mem ptr = BitVec.ofNat 64 m.val) :
    let st' := runStage3 27 st
    st'.pc = (if rem ≠ 0 then basePc else basePc + 108#64) ∧
    st'.privMode = PRIV_M ∧ st'.halted = false ∧ st'.trapped = false ∧
    st'.pmpcfg0 = 0#64 ∧ st'.mem = st.mem ∧
    readReg3 st' 10#5 = BitVec.ofNat 64 ((((acc.val + m.val) % P61) * k1.val) % P61) ∧
    readReg3 st' 11#5 = BitVec.ofNat 64 k1.val ∧
    readReg3 st' 13#5 = ptr + 8#64 ∧
    readReg3 st' 14#5 = BitVec.ofNat 64 rem := by
  have hP61lt : P61 < 2 ^ 64 := by decide
  have h2P61lt : 2 * P61 < 2 ^ 64 := by decide
  -- Step 0: ld a2, 0(a3)
  have hW0 : readU32 st.mem st.pc = encLd 12#5 13#5 0#12 := by rw [hPc]; simpa using hCode 0 _ rfl
  have hStep0 := stepStage3_ld_a2_exact st hP hH hT hPmp hMprv (by rw [hPc]; exact hLo)
    (by rw [hPc]; omega) hW0 (by rw [ha3]; exact hDram)
  let s1 := stepStage3 st
  have hS1Pc : s1.pc = basePc + 4#64 := by simp only [s1, hStep0, hPc]
  have hS1Mem : s1.mem = st.mem := by simp only [s1, hStep0]
  have hS1Regs : s1.regs = fastRegSet st.regs 12#5 (BitVec.ofNat 64 m.val) := by
    simp only [s1, hStep0, ha3, hMemM]
  -- Steps 1..7: hornerAddWords (7 insns) via fastRunAlu_hornerAdd
  rcases fastRunAlu_hornerAdd s1.regs with ⟨rAdd, hRunAdd, hAddA0, hAddFr⟩
  have hCodeAdd : codeLoadedAt s1.mem s1.pc hornerAddWords := by
    rw [hS1Mem, hS1Pc]
    exact horner_slice_code hCode 1 hornerAddWords
      (fun i w hi => by
        have hlt : i < 7 := (List.getElem?_eq_some_iff.mp hi).1
        have hdrop : hornerMac61LoopBody.drop 1 = hornerAddWords ++ (p61MulRoutine ++ hornerPtrCntWords ++ [hornerMac61BackBranch]) := rfl
        rw [← List.getElem?_drop, hdrop, List.getElem?_append_left hlt]; exact hi)
  have hBase4Lt : basePc.toNat + 4 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 4 * 27) basePc.toNat) hHi) (by decide)
  have hS1PcNat : s1.pc.toNat = basePc.toNat + 4 := by
    rw [hS1Pc]; exact bv64_add_small_toNat basePc 4 hBase4Lt
  have hS1Lo : 0x80000000 ≤ s1.pc.toNat := by rw [hS1PcNat]; exact Nat.le_trans hLo (Nat.le_add_right _ 4)
  have hS1Hi : s1.pc.toNat + 4 * hornerAddWords.length ≤ 0x80001000 := by
    rw [hS1PcNat]; change basePc.toNat + 4 + 4 * 7 ≤ 0x80001000
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 4 + 4 * 7 ≤ 4 * 27) basePc.toNat) hHi
  have hS8State := runStage3_eq_fastRunAlu_state hornerAddWords s1 rAdd
    (by simp only [s1, hStep0]; exact hP) (by simp only [s1, hStep0]; exact hH)
    (by simp only [s1, hStep0]; exact hT) (by simp only [s1, hStep0]; exact hPmp)
    hS1Lo hS1Hi hCodeAdd hRunAdd
  let s8 := runStage3 7 s1
  have hLen7 : hornerAddWords.length = 7 := rfl
  have hS8Eq : s8 = { s1 with mcycle := s1.mcycle + 7, pc := basePc + 32#64, regs := rAdd } := by
    have hpc8 : s1.pc + BitVec.ofNat 64 (4 * 7) = basePc + 32#64 := by rw [hS1Pc]; exact bv64_add_4_add_28 basePc
    rw [hLen7, hpc8] at hS8State
    exact hS8State
  have hG10 : fastRegGet s1.regs 10#5 = BitVec.ofNat 64 acc.val := by
    rw [hS1Regs, fastRegGet_set_ne _ _ _ _ (by decide)]; exact ha0
  have hG11 : fastRegGet s1.regs 11#5 = BitVec.ofNat 64 k1.val := by
    rw [hS1Regs, fastRegGet_set_ne _ _ _ _ (by decide)]; exact ha1
  have hG12 : fastRegGet s1.regs 12#5 = BitVec.ofNat 64 m.val := by
    rw [hS1Regs, fastRegGet_set_eq _ _ _ (by decide)]
  have hG13 : fastRegGet s1.regs 13#5 = ptr := by
    rw [hS1Regs, fastRegGet_set_ne _ _ _ _ (by decide)]; exact ha3
  have hG14 : fastRegGet s1.regs 14#5 = BitVec.ofNat 64 (rem + 1) := by
    rw [hS1Regs, fastRegGet_set_ne _ _ _ _ (by decide)]; exact ha4
  have ⟨hSumToNat, hSumLtN⟩ := p61_add_toNat_exact acc m
  have hSumLt : (BitVec.ofNat 64 acc.val + BitVec.ofNat 64 m.val).toNat < 2 * P61 := by
    rw [hSumToNat]; exact hSumLtN
  have hS8A0 : readReg3 s8 10#5 = BitVec.ofNat 64 ((acc.val + m.val) % P61) := by
    rw [hS8Eq]; change fastRegGet rAdd 10#5 = _
    rw [hAddA0, hG10, hG12, p61CondSub_exact _ hSumLt, hSumToNat]
  have hS8A1 : readReg3 s8 11#5 = BitVec.ofNat 64 k1.val := by
    rw [hS8Eq]; change fastRegGet rAdd 11#5 = _
    rw [hAddFr 11#5 (by decide) (by decide) (by decide), hG11]
  have hS8A3 : readReg3 s8 13#5 = ptr := by
    rw [hS8Eq]; change fastRegGet rAdd 13#5 = _
    rw [hAddFr 13#5 (by decide) (by decide) (by decide), hG13]
  have hS8A4 : readReg3 s8 14#5 = BitVec.ofNat 64 (rem + 1) := by
    rw [hS8Eq]; change fastRegGet rAdd 14#5 = _
    rw [hAddFr 14#5 (by decide) (by decide) (by decide), hG14]
  -- Steps 8..23: p61MulRoutine (16 insns) directly via P61Rv64Mac.p61MulRoutine_exec_exact!
  have hBase32Lt : basePc.toNat + 32 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (by decide : 32 ≤ 4 * 27) basePc.toNat) hHi) (by decide)
  have hS8PcNat : s8.pc.toNat = basePc.toNat + 32 := by
    rw [hS8Eq]; exact bv64_add_small_toNat basePc 32 hBase32Lt
  have hCodeMul : codeLoadedAt s8.mem s8.pc p61MulRoutine := by
    rw [hS8Eq]; dsimp only; rw [hS1Mem]
    exact horner_slice_code hCode 8 p61MulRoutine
      (fun i w hi => by
        have hlt : i < 16 := (List.getElem?_eq_some_iff.mp hi).1
        have hdrop : hornerMac61LoopBody.drop 8 = p61MulRoutine ++ (hornerPtrCntWords ++ [hornerMac61BackBranch]) := rfl
        rw [← List.getElem?_drop, hdrop, List.getElem?_append_left hlt]; exact hi)
  have hS8Pmp : s8.pmpcfg0 = 0#64 := by rw [hS8Eq]; simp only [s1, hStep0]; exact hPmp
  have hS8PmpAllow : ∀ a, pmpAllow8 s8 PRIV_M a PMP_X = true := fun a => by
    unfold pmpAllow8 pmpAllow8Raw; simp [hS8Pmp, pmpEntryMatch, PRIV_M]
  have hS8Lo : 0x80000000 ≤ s8.pc.toNat := by rw [hS8PcNat]; exact Nat.le_trans hLo (Nat.le_add_right _ 32)
  have hS8Hi : s8.pc.toNat + 4 * p61MulRoutine.length ≤ 0x80001000 := by
    rw [hS8PcNat, p61MulRoutine_length]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 32 + 4 * 16 ≤ 4 * 27) basePc.toNat |> fun h => by rwa [← Nat.add_assoc] at h) hHi
  have hMulReady : MModeRomExecReady s8 p61MulRoutine :=
    ⟨by rw [hS8Eq]; simp only [s1, hStep0]; exact hP,
     by rw [hS8Eq]; simp only [s1, hStep0]; exact hH,
     by rw [hS8Eq]; simp only [s1, hStep0]; exact hT,
     hS8Lo, hS8Hi, fun a _ => hS8PmpAllow a, hCodeMul⟩
  have hA_lt : (BitVec.ofNat 64 ((acc.val + m.val) % P61)).toNat < P61 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) hP61lt)]
    exact Nat.mod_lt _ (by decide)
  have hK_lt : (BitVec.ofNat 64 k1.val).toNat < P61 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans k1.isLt hP61lt)]; exact k1.isLt
  have hMulEx := p61MulRoutine_exec_exact s8 _ _ hA_lt hK_lt hMulReady hS8A0 hS8A1
  let s24 := runStage3 16 s8
  have hS24EqLen : s24 = runStage3 p61MulRoutine.length s8 :=
    congrArg (fun n => runStage3 n s8) p61MulRoutine_length.symm
  have hS24Pmp : s24.pmpcfg0 = 0#64 := by
    rw [hS24EqLen]
    exact runStage3_alu_preserves_pmpcfg0 p61MulRoutine s8 hornerInvMask hornerInvMask
      (by rw [hS8Eq]; simp only [s1, hStep0]; exact hP)
      (by rw [hS8Eq]; simp only [s1, hStep0]; exact hH)
      (by rw [hS8Eq]; simp only [s1, hStep0]; exact hT)
      hS8Pmp hS8Lo hS8Hi hCodeMul p61Mul_ct_all_alu p61Mul_ct_block
  have hS24Pc : s24.pc = basePc + 96#64 := by
    have hpc := hMulEx.1
    rw [hS24EqLen, hpc, hS8Eq, p61MulRoutine_length]; exact bv64_add_32_add_64 basePc
  have hS24Mem : s24.mem = st.mem := by
    have hm := hMulEx.2.2.2.2.2.1
    rw [hS24EqLen, hm, hS8Eq]; exact hS1Mem
  have hS24A0 : readReg3 s24 10#5 = BitVec.ofNat 64 ((((acc.val + m.val) % P61) * k1.val) % P61) := by
    have ha := hMulEx.2.2.2.2.2.2.1
    rw [hS24EqLen, ha]
    have hA_n : (BitVec.ofNat 64 ((acc.val + m.val) % P61)).toNat = (acc.val + m.val) % P61 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) hP61lt)]
    have hK_n : (BitVec.ofNat 64 k1.val).toNat = k1.val := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans k1.isLt hP61lt)]
    simp only [fpMul, hA_n, hK_n]
  have hS24A1 : readReg3 s24 11#5 = BitVec.ofNat 64 k1.val := by
    rw [hS24EqLen]
    exact (hMulEx.2.2.2.2.2.2.2.2 11#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hS8A1
  have hS24A3 : readReg3 s24 13#5 = ptr := by
    rw [hS24EqLen]
    exact (hMulEx.2.2.2.2.2.2.2.2 13#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hS8A3
  have hS24A4 : readReg3 s24 14#5 = BitVec.ofNat 64 (rem + 1) := by
    rw [hS24EqLen]
    exact (hMulEx.2.2.2.2.2.2.2.2 14#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hS8A4
  -- Steps 24..25: hornerPtrCntWords (2 insns) via fastRunAlu_hornerPtrCnt
  rcases fastRunAlu_hornerPtrCnt s24.regs with ⟨rFin, hRunPC, hFinA3, hFinA4, hFinFr⟩
  have hBase96Lt : basePc.toNat + 96 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (by decide : 96 ≤ 4 * 27) basePc.toNat) hHi) (by decide)
  have hS24PcNat : s24.pc.toNat = basePc.toNat + 96 := by
    rw [hS24Pc]; exact bv64_add_small_toNat basePc 96 hBase96Lt
  have hS24Lo : 0x80000000 ≤ s24.pc.toNat := by rw [hS24PcNat]; exact Nat.le_trans hLo (Nat.le_add_right _ 96)
  have hS24Hi : s24.pc.toNat + 4 * hornerPtrCntWords.length ≤ 0x80001000 := by
    rw [hS24PcNat]; change basePc.toNat + 96 + 4 * 2 ≤ 0x80001000
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 96 + 4 * 2 ≤ 4 * 27) basePc.toNat) hHi
  have hCodePC : codeLoadedAt s24.mem s24.pc hornerPtrCntWords := by
    rw [hS24Mem, hS24Pc]
    exact horner_slice_code hCode 24 hornerPtrCntWords
      (fun i w hi => by
        have hlt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
        have hdrop : hornerMac61LoopBody.drop 24 = hornerPtrCntWords ++ [hornerMac61BackBranch] := rfl
        rw [← List.getElem?_drop, hdrop, List.getElem?_append_left hlt]; exact hi)
  have hS24P : s24.privMode = PRIV_M := by rw [hS24EqLen]; exact hMulEx.2.2.1
  have hS24H : s24.halted = false := by rw [hS24EqLen]; exact hMulEx.2.2.2.1
  have hS24T : s24.trapped = false := by rw [hS24EqLen]; exact hMulEx.2.2.2.2.1
  have hS26State := runStage3_eq_fastRunAlu_state hornerPtrCntWords s24 rFin
    hS24P hS24H hS24T hS24Pmp hS24Lo hS24Hi hCodePC hRunPC
  let s26 := runStage3 2 s24
  have hLen2 : hornerPtrCntWords.length = 2 := rfl
  have hS26Eq : s26 = { s24 with mcycle := s24.mcycle + 2, pc := basePc + 104#64, regs := rFin } := by
    have hpc26 : s24.pc + BitVec.ofNat 64 (4 * 2) = basePc + 104#64 := by rw [hS24Pc]; exact bv64_add_96_add_8 basePc
    rw [hLen2, hpc26] at hS26State
    exact hS26State
  have hFinA0 : fastRegGet rFin 10#5 = BitVec.ofNat 64 ((((acc.val + m.val) % P61) * k1.val) % P61) := by
    rw [hFinFr 10#5 (by decide) (by decide)]; exact (readReg3_eq_fastRegGet s24 10#5).symm.trans hS24A0
  have hFinA1 : fastRegGet rFin 11#5 = BitVec.ofNat 64 k1.val := by
    rw [hFinFr 11#5 (by decide) (by decide)]; exact (readReg3_eq_fastRegGet s24 11#5).symm.trans hS24A1
  have hFinPtr : fastRegGet rFin 13#5 = ptr + 8#64 := by
    rw [hFinA3]; exact congrArg (· + 8#64) ((readReg3_eq_fastRegGet s24 13#5).symm.trans hS24A3)
  have hFinRem : fastRegGet rFin 14#5 = BitVec.ofNat 64 rem := by
    rw [hFinA4, (readReg3_eq_fastRegGet s24 14#5).symm.trans hS24A4]
    exact bv64_add_neg1 rem
  -- Step 26: bne a4, x0, -104
  have hBase104Lt : basePc.toNat + 104 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (by decide : 104 ≤ 4 * 27) basePc.toNat) hHi) (by decide)
  have hS26PcNat : s26.pc.toNat = basePc.toNat + 104 := by
    rw [hS26Eq]; exact bv64_add_small_toNat basePc 104 hBase104Lt
  have hS26Lo : 0x80000000 ≤ s26.pc.toNat := by rw [hS26PcNat]; exact Nat.le_trans hLo (Nat.le_add_right _ 104)
  have hS26Hi : s26.pc.toNat + 4 ≤ 0x80001000 := by
    rw [hS26PcNat, Nat.add_assoc]; exact hHi
  have hW26 : readU32 s26.mem s26.pc = hornerMac61BackBranch := by
    rw [hS26Eq]; dsimp only; rw [hS24Mem]
    exact hCode 26 hornerMac61BackBranch rfl
  have hBackPc : s26.pc + (-104#13).signExtend 64 = basePc := by
    rw [hS26Eq]; exact bv64_add_104_sub_104 basePc
  have hStep26 := stepStage3_bne_a4_exact s26
    (by rw [hS26Eq]; exact hS24P)
    (by rw [hS26Eq]; exact hS24H)
    (by rw [hS26Eq]; exact hS24T)
    (by rw [hS26Eq]; exact hS24Pmp)
    hS26Lo hS26Hi hW26 (by rw [hBackPc]; exact hAlign)
  have hRun27 : runStage3 27 st = stepStage3 s26 := by
    rw [show (27 : Nat) = 26 + 1 from rfl, runStage3_add_se 26 1 st, runStage3_one_se,
        show (26 : Nat) = 24 + 2 from rfl, runStage3_add_se 24 2 st,
        show (24 : Nat) = 8 + 16 from rfl, runStage3_add_se 8 16 st,
        show (8 : Nat) = 1 + 7 from rfl, runStage3_add_se 1 7 st, runStage3_one_se]
  dsimp only
  rw [hRun27, hStep26]
  have hA4_s26 : readReg3 s26 14#5 = BitVec.ofNat 64 rem := by rw [hS26Eq]; exact hFinRem
  have hNeIff : (BitVec.ofNat 64 rem != 0#64) = decide (rem ≠ 0) :=
    bv64_ne_zero_of_lt rem (Nat.lt_of_succ_lt hRem)
  have hExitPc : s26.pc + 4#64 = basePc + 108#64 := by
    rw [hS26Eq]; exact bv64_add_104_add_4 basePc
  refine ⟨?_, by rw [hS26Eq]; exact hS24P,
    by rw [hS26Eq]; exact hS24H,
    by rw [hS26Eq]; exact hS24T,
    by rw [hS26Eq]; exact hS24Pmp,
    by rw [hS26Eq]; exact hS24Mem,
    by rw [hS26Eq]; exact hFinA0,
    by rw [hS26Eq]; exact hFinA1,
    by rw [hS26Eq]; exact hFinPtr,
    by rw [hS26Eq]; exact hFinRem⟩
  dsimp only
  rw [hA4_s26, hNeIff, hBackPc, hExitPc]
  by_cases hr : rem = 0 <;> simp [hr]

/-- **Theorem 3c (`hornerMac61LoopBody_eq_wcPolyHash`):**
    Multi-block functional equivalence: for ANY non-empty message block list `blocks : List (Fin P61)`
    (`0 < blocks.length < 2^64`) stored contiguously in DRAM at `ptr`, executing `blocks.length * 27`
    Stage-3 cycles of `hornerMac61LoopBody` from `(a0 = 0, a1 = k1, a3 = ptr, a4 = blocks.length)`
    computes the EXACT `PhysProofISA.ItsCrypto.wcPolyHash P61 k1 blocks` in `a0`, preserves `k1` in `a1`,
    and exits cleanly at `basePc + 108#64`. The loop address must be a multiple of 4.
    `mstatus.MPRV` must be 0: the loads of the blocks then use the rights of M-mode. -/
theorem hornerMac61LoopBody_eq_wcPolyHash (st : Stage3State) (basePc ptr : BitVec 64)
    (k1 : Fin P61) (blocks : List (Fin P61))
    (hNonEmpty : 0 < blocks.length) (hLenLt : blocks.length < 2 ^ 64)
    (hPc : st.pc = basePc) (hAlign : jumpMisaligned basePc = false) (hP : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hPmp : st.pmpcfg0 = 0#64) (hMprv : st.mstatus.getLsbD 17 = false) (hLo : 0x80000000 ≤ basePc.toNat) (hHi : basePc.toNat + 4 * 27 ≤ 0x80001000)
    (hCode : ctCodeAt st.mem basePc hornerMac61LoopBody)
    (ha0 : readReg3 st 10#5 = 0#64)
    (ha1 : readReg3 st 11#5 = BitVec.ofNat 64 k1.val)
    (ha3 : readReg3 st 13#5 = ptr)
    (ha4 : readReg3 st 14#5 = BitVec.ofNat 64 blocks.length)
    (hBuf : ∀ (j : Nat) (hj : j < blocks.length),
      inDramRange (ptr + BitVec.ofNat 64 (8 * j)) 8 = true ∧
      readU64 st.mem (ptr + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (blocks[j]'hj).val) :
    let stEnd := runStage3 (blocks.length * 27) st
    stEnd.pc = basePc + 108#64 ∧
    readReg3 stEnd 10#5 = BitVec.ofNat 64 (wcPolyHash P61 k1 blocks) ∧
    readReg3 stEnd 11#5 = BitVec.ofNat 64 k1.val ∧
    (∀ j < blocks.length, CtLoadsInDram hornerMac61PreBody (runStage3 (j * 27) st)) ∧
    (∀ j, j + 1 < blocks.length → (runStage3 ((j + 1) * 27) st).pc = basePc) := by
  suffices hGen :
      ∀ (bs : List (Fin P61)) (s : Stage3State) (p : BitVec 64) (acc : Fin P61),
        0 < bs.length → bs.length < 2 ^ 64 →
        s.pc = basePc → s.privMode = PRIV_M → s.halted = false → s.trapped = false →
        s.pmpcfg0 = 0#64 → s.mstatus.getLsbD 17 = false → ctCodeAt s.mem basePc hornerMac61LoopBody →
        readReg3 s 10#5 = BitVec.ofNat 64 acc.val →
        readReg3 s 11#5 = BitVec.ofNat 64 k1.val →
        readReg3 s 13#5 = p →
        readReg3 s 14#5 = BitVec.ofNat 64 bs.length →
        (∀ (j : Nat) (hj : j < bs.length),
          inDramRange (p + BitVec.ofNat 64 (8 * j)) 8 = true ∧
          readU64 s.mem (p + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (bs[j]'hj).val) →
        let sEnd := runStage3 (bs.length * 27) s
        sEnd.pc = basePc + 108#64 ∧
        readReg3 sEnd 10#5 =
          BitVec.ofNat 64 (bs.foldl (fun a b => (((a + b.val) % P61) * k1.val) % P61) acc.val) ∧
        readReg3 sEnd 11#5 = BitVec.ofNat 64 k1.val ∧
        (∀ j < bs.length, CtLoadsInDram hornerMac61PreBody (runStage3 (j * 27) s)) ∧
        (∀ j, j + 1 < bs.length → (runStage3 ((j + 1) * 27) s).pc = basePc) by
    exact hGen blocks st ptr ⟨0, by decide⟩ hNonEmpty hLenLt hPc hP hH hT hPmp hMprv hCode ha0 ha1 ha3 ha4 hBuf
  intro bs
  induction bs with
  | nil => intro _ _ _ h; simp at h
  | cons m rest ih =>
    intro s p acc _ hLen spc sp sh st' spmp smprv scode sa0 sa1 sa3 sa4 sbuf
    have hb0 := sbuf 0 (by simp)
    simp only [Nat.mul_zero, BitVec.add_zero] at hb0
    have hStep := hornerMac61LoopBody_step_exact s basePc p acc k1 m rest.length (by simpa using hLen)
      spc hAlign sp sh st' spmp smprv hLo hHi scode sa0 sa1 sa3 (by simpa using sa4) hb0.1 hb0.2
    have hLoads0 : CtLoadsInDram hornerMac61PreBody s := by
      intro i wi rd rs1 imm hwi hdec
      cases i with
      | zero =>
        simp only [hornerMac61PreBody, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hwi
        subst hwi
        have hd0 : decodeStage3 (encLd 12#5 13#5 0#12) = .base (.ld 12#5 13#5 0#12) := rfl
        rw [hd0] at hdec; cases hdec
        simp only [runStage3, sa3, show (0#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
        exact hb0.1
      | succ i' =>
        have hAluMid : hornerAluMid.all isStraightLineCtAlu = true := by
          have h1 : ([encAddi 28#5 0#5 (-1#12), encSrli 28#5 28#5 3#6] ++ wcMac61AddTail).all isStraightLineCtAlu = true := by decide
          have h2 : (p61MulRoutine.take 8).all isStraightLineCtAlu = true := by decide
          have h3 : (p61MulRoutine.drop 8).all isStraightLineCtAlu = true := by decide
          have h4 : ([encAddi 13#5 13#5 8#12, encAddi 14#5 14#5 (-1#12)]).all isStraightLineCtAlu = true := by decide
          have hsp : hornerAluMid = ([encAddi 28#5 0#5 (-1#12), encSrli 28#5 28#5 3#6] ++ wcMac61AddTail) ++
              p61MulRoutine.take 8 ++ p61MulRoutine.drop 8 ++ [encAddi 13#5 13#5 8#12, encAddi 14#5 14#5 (-1#12)] := rfl
          rw [hsp, List.all_append, List.all_append, List.all_append, h1, h2, h3, h4]; rfl
        rw [hornerPre_eq_cons, List.getElem?_cons_succ] at hwi
        have hMem : wi ∈ hornerAluMid := List.mem_of_getElem? hwi
        have hAluW : isStraightLineCtAlu wi = true := (List.all_eq_true.mp hAluMid) wi hMem
        unfold isStraightLineCtAlu at hAluW; rw [hdec] at hAluW; cases hAluW
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.one_mul, List.foldl_cons, List.foldl_nil] at hStep ⊢
      refine ⟨by simpa using hStep.1, hStep.2.2.2.2.2.2.1, hStep.2.2.2.2.2.2.2.1, ?_, fun j hj => by omega⟩
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0; simp only [runStage3]; exact hLoads0
    | cons m2 rest2 =>
      let sNext := runStage3 27 s
      let accNext : Fin P61 := ⟨(((acc.val + m.val) % P61) * k1.val) % P61, Nat.mod_lt _ (by decide)⟩
      have hNextPc : sNext.pc = basePc := by simpa [sNext] using hStep.1
      have hMNext : sNext.mstatus.getLsbD 17 = false := by
        have hCert : checkLoopCt (taintMaskOf [10#5, 11#5]) (taintMaskOf [5#5, 6#5, 7#5, 10#5, 11#5, 12#5])
            hornerMac61PreBody hornerMac61BackBranch = true := horner_mac61_loop_ct_cert
        unfold checkLoopCt at hCert
        simp only [Bool.and_eq_true] at hCert
        obtain ⟨⟨⟨_, hAllStep⟩, _⟩, hBody⟩ := hCert
        cases hPre : checkBlockCt hornerMac61PreBody (taintMaskOf [5#5, 6#5, 7#5, 10#5, 11#5, 12#5]) with
        | none => rw [hPre] at hBody; cases hBody
        | some mEnd =>
          rw [hPre] at hBody; dsimp only at hBody
          cases hBr : checkInstrCt mEnd hornerMac61BackBranch with
          | none => rw [hBr] at hBody; cases hBody
          | some mAfter =>
            have hPmpR := ctMModePmpReady_of_pmpOff s spmp
            have hLen26 : hornerMac61PreBody.length = 26 := rfl
            have hCodePre : ctCodeAt s.mem s.pc hornerMac61PreBody := fun i wi hwi => by
              rw [spc]; exact scode i wi (by
                rw [show hornerMac61LoopBody = hornerMac61PreBody ++ [hornerMac61BackBranch] from rfl,
                  List.getElem?_append_left (List.getElem?_eq_some_iff.mp hwi).1]; exact hwi)
            have hB := checkBlockCt_step_trace_sound_pmp hornerMac61PreBody _ mEnd s s
              ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ sp sh st' (by rw [spc]; exact hLo)
              (by rw [spc, hLen26]; omega) hPmpR hPmpR hCodePre hCodePre hAllStep hLoads0 smprv smprv hPre
            rw [hLen26] at hB
            have hPcN : (runStage3 26 s).pc.toNat = basePc.toNat + 104 := by
              rw [hB.2.2.1, spc]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            show (runStage3 27 s).mstatus.getLsbD 17 = false
            rw [show (27 : Nat) = 26 + 1 from rfl, runStage3_add_se 26 1 s, runStage3_one_se]
            exact checkInstrCt_step_mprv mEnd mAfter hornerMac61BackBranch _ hBr hB.2.2.2.2.2.2.2.1
              (by omega) (by omega) (ctMModePmpReady_of_pmpRegsEq hB.2.2.2.2.2.1 hPmpR)
              (by rw [hB.2.2.2.1, hB.2.2.1, spc]; exact scode 26 _ rfl) hB.2.2.2.2.2.2.2.2.2.2.1
      have hBufNext : ∀ (j : Nat) (hj : j < (m2 :: rest2).length),
          inDramRange ((p + 8#64) + BitVec.ofNat 64 (8 * j)) 8 = true ∧
          readU64 sNext.mem ((p + 8#64) + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 ((m2 :: rest2)[j]'hj).val := by
        intro j hj
        have haddr : p + 8#64 + BitVec.ofNat 64 (8 * j) = p + BitVec.ofNat 64 (8 * (j + 1)) := by
          rw [BitVec.add_assoc]; congr 1
          change BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (8 * (j + 1))
          rw [← BitVec.ofNat_add]; congr 1; omega
        rw [haddr, hStep.2.2.2.2.2.1]
        exact sbuf (j + 1) (by simpa using Nat.succ_lt_succ hj)
      have hRec := ih sNext (p + 8#64) accNext (by simp) (Nat.lt_of_succ_lt hLen)
        hNextPc hStep.2.1 hStep.2.2.1 hStep.2.2.2.1 hStep.2.2.2.2.1 hMNext
        (by rw [hStep.2.2.2.2.2.1]; exact scode)
        hStep.2.2.2.2.2.2.1 hStep.2.2.2.2.2.2.2.1 hStep.2.2.2.2.2.2.2.2.1 hStep.2.2.2.2.2.2.2.2.2 hBufNext
      have hMulSplit : (m :: m2 :: rest2).length * 27 = 27 + (m2 :: rest2).length * 27 := by
        simp only [List.length_cons, Nat.succ_mul]; omega
      have hRunEnd : runStage3 ((m :: m2 :: rest2).length * 27) s = runStage3 ((m2 :: rest2).length * 27) sNext := by
        rw [hMulSplit, runStage3_add_se 27 _ s]
      refine ⟨by rw [hRunEnd]; exact hRec.1,
              by rw [hRunEnd]; simpa [accNext] using hRec.2.1,
              by rw [hRunEnd]; exact hRec.2.2.1, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => simp only [runStage3]; exact hLoads0
        | succ j' =>
          have hjs : (j' + 1) * 27 = 27 + j' * 27 := by rw [Nat.succ_mul, Nat.add_comm]
          rw [hjs, runStage3_add_se 27 _ s]
          exact hRec.2.2.2.1 j' (by simpa using hj)
      · intro j hj
        cases j with
        | zero => simpa [sNext] using hNextPc
        | succ j' =>
          have hjs : (j' + 2) * 27 = 27 + (j' + 1) * 27 := by rw [Nat.succ_mul, Nat.add_comm]
          rw [hjs, runStage3_add_se 27 _ s]
          exact hRec.2.2.2.2 j' (by simpa using hj)

/-- **Theorem 3d (`horner_mac61_loop_ct_trace_equiv`):**
    End-to-end dynamic multi-iteration constant-time trace equivalence for the verified 27-insn
    Horner `wcPolyHash` loop: for ANY two secret keys `k1_1, k1_2 : Fin P61` and ANY two same-length
    non-empty secret message block arrays `blocks1, blocks2 : List (Fin P61)` in DRAM at shared public
    pointer `ptr`, executing `blocks1.length * 27` cycles emits BIT-IDENTICAL `collectCtTrace`! The
    loop address must be a multiple of 4. `mstatus.MPRV` must be 0 in both states: the loads of the
    blocks then use the rights of M-mode. -/
theorem horner_mac61_loop_ct_trace_equiv (st1 st2 : Stage3State) (basePc ptr : BitVec 64)
    (k1_1 : Fin P61) (blocks1 : List (Fin P61))
    (hNonEmpty : 0 < blocks1.length) (hLenLt : blocks1.length < 2 ^ 64)
    (hLowInit : RegLowEquiv (taintMaskOf [10#5, 11#5]) st1 st2)
    (hPc : st1.pc = basePc) (hAlign : jumpMisaligned basePc = false) (hP : st1.privMode = PRIV_M) (hH : st1.halted = false) (hT : st1.trapped = false)
    (hPmp1 : st1.pmpcfg0 = 0#64) (hPmp2 : st2.pmpcfg0 = 0#64)
    (hMprv1 : st1.mstatus.getLsbD 17 = false) (hMprv2 : st2.mstatus.getLsbD 17 = false)
    (hLo : 0x80000000 ≤ basePc.toNat) (hHi : basePc.toNat + 4 * 27 ≤ 0x80001000)
    (hCode1 : ctCodeAt st1.mem basePc hornerMac61LoopBody)
    (hCode2 : ctCodeAt st2.mem basePc hornerMac61LoopBody)
    (ha0 : readReg3 st1 10#5 = 0#64)
    (ha1 : readReg3 st1 11#5 = BitVec.ofNat 64 k1_1.val)
    (ha3 : readReg3 st1 13#5 = ptr)
    (ha4 : readReg3 st1 14#5 = BitVec.ofNat 64 blocks1.length)
    (hBuf1 : ∀ (j : Nat) (hj : j < blocks1.length),
      inDramRange (ptr + BitVec.ofNat 64 (8 * j)) 8 = true ∧
      readU64 st1.mem (ptr + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (blocks1[j]'hj).val) :
    collectCtTrace (blocks1.length * 27) st1 = collectCtTrace (blocks1.length * 27) st2 := by
  have hFunc := hornerMac61LoopBody_eq_wcPolyHash st1 basePc ptr k1_1 blocks1
    hNonEmpty hLenLt hPc hAlign hP hH hT hPmp1 hMprv1 hLo hHi hCode1 ha0 ha1 ha3 ha4 hBuf1
  have hLen27 : hornerMac61PreBody.length + 1 = 27 := rfl
  have hCt := checkLoopCt_sound (taintMaskOf [10#5, 11#5])
    (taintMaskOf [5#5, 6#5, 7#5, 10#5, 11#5, 12#5])
    hornerMac61PreBody hornerMac61BackBranch horner_mac61_loop_ct_cert
    blocks1.length basePc st1 st2 hLowInit hPc hAlign hP hH hT hLo hHi hPmp1 hPmp2
    hCode1 hCode2 hMprv1 hMprv2 hFunc.2.2.2.1 hFunc.2.2.2.2
  exact hCt.1

/-- The Horner loop at the reset address with one block, 5, at `0x8000_2000` and the key 7. -/
private def hornerExample : Stage3State :=
  { mem  := initStage3Mem hornerMac61LoopBody [5#32, 0#32] []
    pc   := MROM_BASE
    regs := fun r =>
      if r == 11#5 then 7#64 else if r == 13#5 then 0x80002000#64 else if r == 14#5 then 1#64 else 0#64 }

/-- The hypotheses of the three Horner theorems are satisfiable: from the state here the loop computes
    `5 * 7 = 35`. The hypothesis `MPRV = 0` is necessary: with `MPRV = 1` and `MPP = U` the first load
    of the same run ends in a load access fault. -/
theorem horner_mac61_loop_nonvacuous_witness :
    ∃ st : Stage3State, readReg3 st 11#5 = 7#64 ∧ readU64 st.mem (readReg3 st 13#5) = 5#64 ∧
      readReg3 (runStage3 27 st) 10#5 = 35#64 ∧
      (stepStage3 { st with mstatus := 0x20000#64 }).mcause = CAUSE_LOAD_FAULT := by
  have hCode := codeLoadedAt_initStage3Mem hornerMac61LoopBody [5#32, 0#32] [] (by decide)
  have h := hornerMac61LoopBody_eq_wcPolyHash hornerExample MROM_BASE 0x80002000#64 ⟨7, by decide⟩
    [⟨5, by decide⟩] (by decide) (by decide) rfl (by decide) rfl rfl rfl rfl (by decide) (by decide)
    (by decide) hCode rfl rfl rfl rfl
    (fun j hj => match j, hj with
      | 0, _ => ⟨by decide,
        (by decide : readU64 hornerExample.mem (0x80002000#64 + BitVec.ofNat 64 (8 * 0)) = 5#64)⟩)
  exact ⟨hornerExample, rfl, by decide, h.2.1.trans (by decide), by decide⟩

private structure MacRegs where
  t0 : BitVec 64
  t1 : BitVec 64
  t2 : BitVec 64
  a0 : BitVec 64
  a1 : BitVec 64
  a2 : BitVec 64
  t3 : BitVec 64
  deriving DecidableEq

private def MacRegs.get (m : MacRegs) (r : BitVec 5) : BitVec 64 :=
  if r == 5#5 then m.t0
  else if r == 6#5 then m.t1
  else if r == 7#5 then m.t2
  else if r == 10#5 then m.a0
  else if r == 11#5 then m.a1
  else if r == 12#5 then m.a2
  else if r == 28#5 then m.t3
  else 0#64

private def MacRegs.set (m : MacRegs) (r : BitVec 5) (v : BitVec 64) : MacRegs :=
  if r == 5#5 then { m with t0 := v }
  else if r == 6#5 then { m with t1 := v }
  else if r == 7#5 then { m with t2 := v }
  else if r == 10#5 then { m with a0 := v }
  else if r == 11#5 then { m with a1 := v }
  else if r == 12#5 then { m with a2 := v }
  else if r == 28#5 then { m with t3 := v }
  else m

private def isMacReg (r : BitVec 5) : Bool :=
  r == 5#5 || r == 6#5 || r == 7#5 || r == 10#5 || r == 11#5 || r == 12#5 || r == 28#5

private def isMacOrZero (r : BitVec 5) : Bool := r == 0#5 || isMacReg r

private def macStep (w : BitVec 32) (m : MacRegs) : Option MacRegs :=
  match decodeStage3 w with
  | .mul rd rs1 rs2 =>
    if isMacOrZero rd && isMacOrZero rs1 && isMacOrZero rs2 then some (m.set rd (m.get rs1 * m.get rs2)) else none
  | .mulhu rd rs1 rs2 =>
    if isMacOrZero rd && isMacOrZero rs1 && isMacOrZero rs2 then
      some (m.set rd (BitVec.ofNat 64 (((m.get rs1).toNat * (m.get rs2).toNat) >>> 64))) else none
  | .base (.addi rd rs1 imm12) =>
    if isMacOrZero rd && isMacOrZero rs1 then some (m.set rd (m.get rs1 + imm12.signExtend 64)) else none
  | .base (.slli rd rs1 shamt) =>
    if isMacOrZero rd && isMacOrZero rs1 then some (m.set rd (m.get rs1 <<< shamt.toNat)) else none
  | .base (.srli rd rs1 shamt) =>
    if isMacOrZero rd && isMacOrZero rs1 then some (m.set rd (m.get rs1 >>> shamt.toNat)) else none
  | .base (.add rd rs1 rs2) =>
    if isMacOrZero rd && isMacOrZero rs1 && isMacOrZero rs2 then some (m.set rd (m.get rs1 + m.get rs2)) else none
  | .base (.sub rd rs1 rs2) =>
    if isMacOrZero rd && isMacOrZero rs1 && isMacOrZero rs2 then some (m.set rd (m.get rs1 - m.get rs2)) else none
  | .base (.sltu rd rs1 rs2) =>
    if isMacOrZero rd && isMacOrZero rs1 && isMacOrZero rs2 then
      some (m.set rd (if BitVec.ult (m.get rs1) (m.get rs2) then 1#64 else 0#64)) else none
  | .base (.and rd rs1 rs2) =>
    if isMacOrZero rd && isMacOrZero rs1 && isMacOrZero rs2 then some (m.set rd (m.get rs1 &&& m.get rs2)) else none
  | .base (.or rd rs1 rs2) =>
    if isMacOrZero rd && isMacOrZero rs1 && isMacOrZero rs2 then some (m.set rd (m.get rs1 ||| m.get rs2)) else none
  | _ => none

private def macRun : List (BitVec 32) → MacRegs → Option MacRegs
  | [], m => some m
  | w :: ws, m => match macStep w m with | none => none | some m' => macRun ws m'

private def MacAgrees (m : MacRegs) (regs : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, isMacOrZero k = true → m.get k = fastRegGet regs k

private theorem macSet_agrees {m : MacRegs} {regs : BitVec 5 → BitVec 64} (h : MacAgrees m regs)
    (rd : BitVec 5) (hrd : isMacOrZero rd = true) (v : BitVec 64) :
    MacAgrees (m.set rd v) (fastRegSet regs rd v) := by
  intro k hk
  have hspec : (m.set rd v).get k = if k == 0#5 then 0#64 else if k == rd then v else m.get k := by
    unfold isMacOrZero isMacReg at hrd hk
    simp only [Bool.or_eq_true, beq_iff_eq] at hrd hk
    rcases hrd with rfl | ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
    rcases hk with rfl | ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
    rfl
  rw [hspec]
  unfold fastRegGet fastRegSet
  by_cases hk0 : (k == 0#5) = true
  · simp [hk0]
  · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
    by_cases hrd0 : (rd == 0#5) = true
    · have hkr : (k == rd) = false := by
        rw [beq_iff_eq.mp hrd0]; exact Bool.eq_false_iff.mpr hk0
      simp only [hrd0, hkr, ↓reduceIte, Bool.false_eq_true]
      have hprev := h k hk
      unfold fastRegGet at hprev
      simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hprev
      exact hprev
    · simp only [hrd0, Bool.false_eq_true, ↓reduceIte]
      by_cases hkr : (k == rd) = true
      · simp [hkr]
      · simp only [hkr, Bool.false_eq_true, ↓reduceIte]
        have hprev := h k hk
        unfold fastRegGet at hprev
        simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hprev
        exact hprev

private theorem macRun_refines (ws : List (BitVec 32)) :
    ∀ m m' regs, MacAgrees m regs → macRun ws m = some m' →
      ∃ regs', fastRunAlu ws regs = some regs' ∧ MacAgrees m' regs' := by
  induction ws with
  | nil =>
    intro m m' regs hAg hRun
    unfold macRun at hRun; cases hRun; exact ⟨regs, rfl, hAg⟩
  | cons w rest ih =>
    intro m m' regs hAg hRun
    unfold macRun at hRun
    cases hs : macStep w m with
    | none => rw [hs] at hRun; cases hRun
    | some m1 =>
      rw [hs] at hRun
      have h1 : ∃ regs1, fastStepAlu w regs = some regs1 ∧ MacAgrees m1 regs1 := by
        unfold macStep at hs; unfold fastStepAlu
        cases hdec : decodeStage3 w with
        | mul rd rs1 rs2 =>
          simp only [hdec] at hs ⊢
          by_cases hc : (isMacOrZero rd && isMacOrZero rs1 && isMacOrZero rs2) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at hs; subst hs; simp only [Bool.and_eq_true] at hc
            rw [hAg rs1 hc.1.2, hAg rs2 hc.2]; exact ⟨_, rfl, macSet_agrees hAg rd hc.1.1 _⟩
          · simp [hc] at hs
        | mulhu rd rs1 rs2 =>
          simp only [hdec] at hs ⊢
          by_cases hc : (isMacOrZero rd && isMacOrZero rs1 && isMacOrZero rs2) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at hs; subst hs; simp only [Bool.and_eq_true] at hc
            rw [hAg rs1 hc.1.2, hAg rs2 hc.2]; exact ⟨_, rfl, macSet_agrees hAg rd hc.1.1 _⟩
          · simp [hc] at hs
        | base b =>
          simp only [hdec] at hs ⊢
          cases b with
          | addi rd rs1 _ | slli rd rs1 _ | srli rd rs1 _ =>
            dsimp only at hs ⊢
            by_cases hc : (isMacOrZero rd && isMacOrZero rs1) = true
            · simp only [hc, ↓reduceIte, Option.some.injEq] at hs; subst hs; simp only [Bool.and_eq_true] at hc
              rw [hAg rs1 hc.2]; exact ⟨_, rfl, macSet_agrees hAg rd hc.1 _⟩
            · simp [hc] at hs
          | add rd rs1 rs2 | sub rd rs1 rs2 | sltu rd rs1 rs2 | and rd rs1 rs2 | or rd rs1 rs2 =>
            dsimp only at hs ⊢
            by_cases hc : (isMacOrZero rd && isMacOrZero rs1 && isMacOrZero rs2) = true
            · simp only [hc, ↓reduceIte, Option.some.injEq] at hs; subst hs; simp only [Bool.and_eq_true] at hc
              rw [hAg rs1 hc.1.2, hAg rs2 hc.2]; exact ⟨_, rfl, macSet_agrees hAg rd hc.1.1 _⟩
            · simp [hc] at hs
          | _ => simp at hs
        | _ => simp only [hdec] at hs; cases hs
      rcases h1 with ⟨regs1, hf1, hAg1⟩
      rcases ih m1 m' regs1 hAg1 hRun with ⟨regs2, hf2, hAg2⟩
      exact ⟨regs2, by unfold fastRunAlu; rw [hf1]; exact hf2, hAg2⟩

private theorem macRun_append {xs ys : List (BitVec 32)} {m0 m1 m2 : MacRegs}
    (hx : macRun xs m0 = some m1) (hy : macRun ys m1 = some m2) :
    macRun (xs ++ ys) m0 = some m2 := by
  induction xs generalizing m0 with
  | nil => simp only [macRun, Option.some.injEq] at hx; subst hx; exact hy
  | cons w ws ih =>
    simp only [macRun] at hx
    cases hs : macStep w m0 with
    | none => rw [hs] at hx; cases hx
    | some mm => rw [hs] at hx; simp only [List.cons_append, macRun, hs]; exact ih hx

/-- Mutant 3: drops additive one-time pad `k2` in `wcMac61Routine` (`add a0, a0, a2` → `nop`). -/
def mutant_mac61_drop_k2_words : List (BitVec 32) :=
  p61MulRoutine ++ ([encAddi 0#5 0#5 0#12] ++ wcMac61AddTail.drop 1)

private theorem mutant_drop_k2_run_part1 :
    macRun p61MulRoutine ⟨0#64, 0#64, 0#64, 0#64, 0#64, 1#64, 0#64⟩ =
      some ⟨0#64, 0#64, 0#64, 0#64, 0#64, 1#64, P61_BV⟩ := by decide

private theorem mutant_drop_k2_run_part2 :
    macRun ([encAddi 0#5 0#5 0#12] ++ wcMac61AddTail.drop 1) ⟨0#64, 0#64, 0#64, 0#64, 0#64, 1#64, P61_BV⟩ =
      some ⟨0#64, 0#64, 0#64, 0#64, 0#64, 1#64, P61_BV⟩ := by decide

private theorem mmodeRomExecReady_withRegs (st : Stage3State) (words : List (BitVec 32))
    (regs : BitVec 5 → BitVec 64) (h : MModeRomExecReady st words) :
    MModeRomExecReady { st with regs := regs } words := h

private theorem readReg3_withRegs_eq (s1 s2 : Stage3State) (regs : BitVec 5 → BitVec 64) (r : BitVec 5) :
    readReg3 { s1 with regs := regs } r = readReg3 { s2 with regs := regs } r := rfl

private theorem straightLine_reject_witness {wA wB : List (BitVec 32)} {outReg : BitVec 5}
    {P : Stage3State → Prop} {vA vB : BitVec 64}
    (hEq : StraightLineEquiv wA wB outReg P)
    (stA stB : Stage3State)
    (hPA : P stA) (hPB : P stB)
    (hRA : MModeRomExecReady stA wA) (hRB : MModeRomExecReady stB wB)
    (hRegs : ∀ r, readReg3 stA r = readReg3 stB r)
    (hA : readReg3 (runStage3 wA.length stA) outReg = vA)
    (hB : readReg3 (runStage3 wB.length stB) outReg = vB)
    (hne : vA ≠ vB) : False := by
  have h := (hEq stA stB hPA hPB hRA hRB hRegs).2.2.2.2.1
  rw [hA, hB] at h
  exact hne h

private theorem wcMac61_k2_run_part2 :
    macRun wcMac61AddTail ⟨0#64, 0#64, 0#64, 0#64, 0#64, 1#64, P61_BV⟩ =
      some ⟨0#64, 0#64, 0#64, 1#64, 0#64, 1#64, P61_BV⟩ := by decide

/-- Mutant 3 REJECTED in pure kernel: disagrees with `wcMac61Routine` on `(k1=0, msg=0, k2=1)`
    (`wcMac61Routine` yields `1`, mutant yields `0`). -/
theorem mutant_mac61_drop_k2_rejected :
    ¬ StraightLineEquiv wcMac61Routine mutant_mac61_drop_k2_words 10#5
        (fun st => (readReg3 st 10#5).toNat < P61 ∧ (readReg3 st 11#5).toNat < P61 ∧ (readReg3 st 12#5).toNat < P61) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r => if r == 12#5 then 1#64 else 0#64
  let stA : Stage3State := { mkStage3State wcMac61Routine [] [] with regs := regs }
  let stB : Stage3State := { mkStage3State mutant_mac61_drop_k2_words [] [] with regs := regs }
  have hA0 : readReg3 stA 10#5 = 0#64 := rfl
  have hA1 : readReg3 stA 11#5 = 0#64 := rfl
  have hA2 : readReg3 stA 12#5 = 1#64 := rfl
  have hB0 : readReg3 stB 10#5 = 0#64 := rfl
  have hB1 : readReg3 stB 11#5 = 0#64 := rfl
  have hB2 : readReg3 stB 12#5 = 1#64 := rfl
  have h0lt : (0#64).toNat < P61 := by decide
  have h1lt : (1#64).toNat < P61 := by decide
  have hRA : MModeRomExecReady stA wcMac61Routine :=
    mmodeRomExecReady_withRegs _ _ regs (mmodeRomExecReady_mkStage3State wcMac61Routine [] [] (by decide))
  have hRB : MModeRomExecReady stB mutant_mac61_drop_k2_words :=
    mmodeRomExecReady_withRegs _ _ regs (mmodeRomExecReady_mkStage3State mutant_mac61_drop_k2_words [] [] (by decide))
  have hAg0 : MacAgrees ⟨0#64, 0#64, 0#64, 0#64, 0#64, 1#64, 0#64⟩ regs := by
    intro k hk; unfold isMacOrZero isMacReg at hk; simp only [Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with rfl | ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> rfl
  have hMacRunA : macRun wcMac61Routine ⟨0#64, 0#64, 0#64, 0#64, 0#64, 1#64, 0#64⟩ =
      some ⟨0#64, 0#64, 0#64, 1#64, 0#64, 1#64, P61_BV⟩ :=
    macRun_append mutant_drop_k2_run_part1 wcMac61_k2_run_part2
  rcases macRun_refines wcMac61Routine _ _ stA.regs hAg0 hMacRunA with ⟨rOutA, hRunA, hAgOutA⟩
  have hARegs := runStage3_eq_fastRunAlu wcMac61Routine stA rOutA rfl rfl rfl rfl
    (by show 0x80000000 ≤ RESET_PC.toNat; decide)
    (by show RESET_PC.toNat + 4 * wcMac61Routine.length ≤ 0x80001000; decide)
    (codeLoadedAt_initStage3Mem wcMac61Routine [] [] (by decide)) hRunA
  have hAVal : readReg3 (runStage3 wcMac61Routine.length stA) 10#5 = 1#64 := by
    rw [readReg3_eq_fastRegGet, hARegs, ← hAgOutA 10#5 (by decide)]; rfl
  have hMacRun : macRun mutant_mac61_drop_k2_words ⟨0#64, 0#64, 0#64, 0#64, 0#64, 1#64, 0#64⟩ =
      some ⟨0#64, 0#64, 0#64, 0#64, 0#64, 1#64, P61_BV⟩ :=
    macRun_append mutant_drop_k2_run_part1 mutant_drop_k2_run_part2
  rcases macRun_refines mutant_mac61_drop_k2_words _ _ stB.regs hAg0 hMacRun with ⟨rOut, hRunB, hAgOut⟩
  have hBRegs := runStage3_eq_fastRunAlu mutant_mac61_drop_k2_words stB rOut rfl rfl rfl rfl
    (by show 0x80000000 ≤ RESET_PC.toNat; decide)
    (by show RESET_PC.toNat + 4 * mutant_mac61_drop_k2_words.length ≤ 0x80001000; decide)
    (codeLoadedAt_initStage3Mem mutant_mac61_drop_k2_words [] [] (by decide)) hRunB
  have hBVal : readReg3 (runStage3 mutant_mac61_drop_k2_words.length stB) 10#5 = 0#64 := by
    rw [readReg3_eq_fastRegGet, hBRegs, ← hAgOut 10#5 (by decide)]; rfl
  exact straightLine_reject_witness hEq stA stB
    ⟨by rw [hA0]; exact h0lt, by rw [hA1]; exact h0lt, by rw [hA2]; exact h1lt⟩
    ⟨by rw [hB0]; exact h0lt, by rw [hB1]; exact h0lt, by rw [hB2]; exact h1lt⟩
    hRA hRB (readReg3_withRegs_eq _ _ regs) hAVal hBVal (by decide)

/-- Mutant 4: zeroes `mulhu` high-product fold in `p61MulRoutine` (`mulhu t1, a0, a1` → `addi t1, x0, 0`). -/
def mutant_mac61_drop_mulhu_words : List (BitVec 32) :=
  (p61MulRoutine.take 3 ++ [encAddi 6#5 0#5 0#12] ++ p61MulRoutine.drop 4) ++ wcMac61AddTail

private theorem wcMac61_mulhu_run_part1 :
    macRun p61MulRoutine
      ⟨0#64, 0#64, 0#64, 0x100000000#64, 0x100000000#64, 0#64, 0#64⟩ =
      some ⟨0#64, 8#64, 0#64, 8#64, 0x100000000#64, 0#64, P61_BV⟩ := by decide

private theorem wcMac61_mulhu_run_part2 :
    macRun wcMac61AddTail ⟨0#64, 8#64, 0#64, 8#64, 0x100000000#64, 0#64, P61_BV⟩ =
      some ⟨0#64, 8#64, 0#64, 8#64, 0x100000000#64, 0#64, P61_BV⟩ := by decide

private theorem mutant_drop_mulhu_run_part1 :
    macRun (p61MulRoutine.take 3 ++ [encAddi 6#5 0#5 0#12] ++ p61MulRoutine.drop 4)
      ⟨0#64, 0#64, 0#64, 0x100000000#64, 0x100000000#64, 0#64, 0#64⟩ =
      some ⟨0#64, 0#64, 0#64, 0#64, 0x100000000#64, 0#64, P61_BV⟩ := by decide

private theorem mutant_drop_mulhu_run_part2 :
    macRun wcMac61AddTail ⟨0#64, 0#64, 0#64, 0#64, 0x100000000#64, 0#64, P61_BV⟩ =
      some ⟨0#64, 0#64, 0#64, 0#64, 0x100000000#64, 0#64, P61_BV⟩ := by decide

/-- Mutant 4 REJECTED in pure kernel: disagrees with `wcMac61Routine` on `(k1=2^32, msg=2^32, k2=0)`
    where `2^64 mod (2^61-1) = 8` requires the RV64M `mulhu` fold while the mutant yields `0`. -/
theorem mutant_mac61_drop_mulhu_rejected :
    ¬ StraightLineEquiv wcMac61Routine mutant_mac61_drop_mulhu_words 10#5
        (fun st => (readReg3 st 10#5).toNat < P61 ∧ (readReg3 st 11#5).toNat < P61 ∧ (readReg3 st 12#5).toNat < P61) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 10#5 then 0x100000000#64 else if r == 11#5 then 0x100000000#64 else 0#64
  let stA : Stage3State := { mkStage3State wcMac61Routine [] [] with regs := regs }
  let stB : Stage3State := { mkStage3State mutant_mac61_drop_mulhu_words [] [] with regs := regs }
  have hA0 : readReg3 stA 10#5 = 0x100000000#64 := rfl
  have hA1 : readReg3 stA 11#5 = 0x100000000#64 := rfl
  have hA2 : readReg3 stA 12#5 = 0#64 := rfl
  have hB0 : readReg3 stB 10#5 = 0x100000000#64 := rfl
  have hB1 : readReg3 stB 11#5 = 0x100000000#64 := rfl
  have hB2 : readReg3 stB 12#5 = 0#64 := rfl
  have h0lt : (0#64).toNat < P61 := by decide
  have h232lt : (0x100000000#64).toNat < P61 := by decide
  have hRA : MModeRomExecReady stA wcMac61Routine :=
    mmodeRomExecReady_withRegs _ _ regs (mmodeRomExecReady_mkStage3State wcMac61Routine [] [] (by decide))
  have hRB : MModeRomExecReady stB mutant_mac61_drop_mulhu_words :=
    mmodeRomExecReady_withRegs _ _ regs (mmodeRomExecReady_mkStage3State mutant_mac61_drop_mulhu_words [] [] (by decide))
  have hAg0 : MacAgrees ⟨0#64, 0#64, 0#64, 0x100000000#64, 0x100000000#64, 0#64, 0#64⟩ regs := by
    intro k hk; unfold isMacOrZero isMacReg at hk; simp only [Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with rfl | ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> rfl
  have hMacRunA : macRun wcMac61Routine ⟨0#64, 0#64, 0#64, 0x100000000#64, 0x100000000#64, 0#64, 0#64⟩ =
      some ⟨0#64, 8#64, 0#64, 8#64, 0x100000000#64, 0#64, P61_BV⟩ :=
    macRun_append wcMac61_mulhu_run_part1 wcMac61_mulhu_run_part2
  rcases macRun_refines wcMac61Routine _ _ stA.regs hAg0 hMacRunA with ⟨rOutA, hRunA, hAgOutA⟩
  have hARegs := runStage3_eq_fastRunAlu wcMac61Routine stA rOutA rfl rfl rfl rfl
    (by show 0x80000000 ≤ RESET_PC.toNat; decide)
    (by show RESET_PC.toNat + 4 * wcMac61Routine.length ≤ 0x80001000; decide)
    (codeLoadedAt_initStage3Mem wcMac61Routine [] [] (by decide)) hRunA
  have hAVal : readReg3 (runStage3 wcMac61Routine.length stA) 10#5 = 8#64 := by
    rw [readReg3_eq_fastRegGet, hARegs, ← hAgOutA 10#5 (by decide)]; rfl
  have hMacRun : macRun mutant_mac61_drop_mulhu_words ⟨0#64, 0#64, 0#64, 0x100000000#64, 0x100000000#64, 0#64, 0#64⟩ =
      some ⟨0#64, 0#64, 0#64, 0#64, 0x100000000#64, 0#64, P61_BV⟩ :=
    macRun_append mutant_drop_mulhu_run_part1 mutant_drop_mulhu_run_part2
  rcases macRun_refines mutant_mac61_drop_mulhu_words _ _ stB.regs hAg0 hMacRun with ⟨rOut, hRunB, hAgOut⟩
  have hBRegs := runStage3_eq_fastRunAlu mutant_mac61_drop_mulhu_words stB rOut rfl rfl rfl rfl
    (by show 0x80000000 ≤ RESET_PC.toNat; decide)
    (by show RESET_PC.toNat + 4 * mutant_mac61_drop_mulhu_words.length ≤ 0x80001000; decide)
    (codeLoadedAt_initStage3Mem mutant_mac61_drop_mulhu_words [] [] (by decide)) hRunB
  have hBVal : readReg3 (runStage3 mutant_mac61_drop_mulhu_words.length stB) 10#5 = 0#64 := by
    rw [readReg3_eq_fastRegGet, hBRegs, ← hAgOut 10#5 (by decide)]; rfl
  exact straightLine_reject_witness hEq stA stB
    ⟨by rw [hA0]; exact h232lt, by rw [hA1]; exact h232lt, by rw [hA2]; exact h0lt⟩
    ⟨by rw [hB0]; exact h232lt, by rw [hB1]; exact h232lt, by rw [hB2]; exact h0lt⟩
    hRA hRB (readReg3_withRegs_eq _ _ regs) hAVal hBVal (by decide)

/-- Mutant 5 (C-ABI Callee-Saved Violation): computes the EXACT right `a0` for all `2^64` PTEs,
    is branchless & constant-time, never traps/halts, and never touches memory — EXCEPT it
    clobbers callee-saved register `s0` (`x8`) via `addi s0, s0, 1` before returning! -/
def mutant_sv39_clobber_s0_words : List (BitVec 32) := [
  encAndi 10#5 10#5 15#12,
  encLui  11#5 0x9#20,
  encAddi 11#5 11#5 (BitVec.ofInt 12 (-1400)),
  encSrl  10#5 11#5 10#5,
  encAndi 10#5 10#5 1#12,
  encAddi 8#5  8#5  1#12,   -- BUG: clobbers callee-saved s0 (x8)!
  0x00008067#32
]

/-- Mutant 5 REJECTED in pure kernel: strengthened C-ABI `LeafFuncEquiv` catches the callee-saved
    `s0` (`x8`) clobber even though `a0`, `pc = RET_ADDR`, `trapped`, `halted`, and `mem` all match! -/
theorem mutant_sv39_clobber_s0_rejected :
    ¬ LeafFuncEquiv rv64_sv39_pte_is_valid_leaf_words mutant_sv39_clobber_s0_words 16 10 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR else 0#64
  have hS0 := ((hEq regs rfl).2.2.2.2.2.2.2.1 8#5 (by decide)).2
  have hne : readReg3 (execRv64Func 10 (mkRv64CallState mutant_sv39_clobber_s0_words regs)) 8#5 ≠
             readReg3 (mkRv64CallState mutant_sv39_clobber_s0_words regs) 8#5 := by
    decide
  exact hne hS0

/-- Mutant 6 (Unannounced Data-Memory Clobber): computes the EXACT right `a0` and preserves all
    callee-saved registers — EXCEPT it writes `0xFF` to DRAM address `0x8000_0F80` outside
    `NoMemWrites`! -/
def mutant_sv39_mem_clobber_words : List (BitVec 32) := [
  encAndi 10#5 10#5 15#12,
  encLui  11#5 0x9#20,
  encAddi 11#5 11#5 (BitVec.ofInt 12 (-1400)),
  encSrl  10#5 11#5 10#5,
  encAndi 10#5 10#5 1#12,
  encAddi 11#5 0#5  255#12,  -- a1 := 0xFF
  encSb   1#5  11#5 128#12,  -- BUG: writes 0xFF to mem[ra + 0x80 = 0x8000_0F80]!
  0x00008067#32
]

/-- Mutant 6 REJECTED in pure kernel: strengthened `LeafFuncEquiv` (`MemPreservedOutside NoMemWrites`)
    catches the unannounced byte store at `0x8000_0F80` even though `a0` and all callee-saved
    registers match! -/
theorem mutant_sv39_mem_clobber_rejected :
    ¬ LeafFuncEquiv rv64_sv39_pte_is_valid_leaf_words mutant_sv39_mem_clobber_words 16 10 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR else 0#64
  have hMem := (hEq regs rfl).2.2.2.2.2.2.2.2.2 0x80000F80#64 rfl
  have hne : (execRv64Func 10 (mkRv64CallState mutant_sv39_mem_clobber_words regs)).mem 0x80000F80#64 ≠
             (mkRv64CallState mutant_sv39_mem_clobber_words regs).mem 0x80000F80#64 := by
    decide
  exact hne hMem

/-- Mutant 7 (Rogue UART0 Covert Side Effect): computes the EXACT right `a0` for all `2^64` PTEs,
    preserves ALL callee-saved registers AND ALL DRAM memory (`UART0_BASE` is MMIO, leaving `mem`
    untouched!), never traps/halts, and returns cleanly to `RET_ADDR` — EXCEPT it transmits covert
    byte `0x21` (`'!'`) to `UART0_BASE` (`0x1000_0000`), mutating `uartTx`! -/
def mutant_sv39_rogue_uart_tx_words : List (BitVec 32) := [
  encAndi 10#5 10#5 15#12,
  encLui  11#5 0x9#20,
  encAddi 11#5 11#5 (BitVec.ofInt 12 (-1400)),
  encSrl  10#5 11#5 10#5,
  encAndi 10#5 10#5 1#12,
  encLui  11#5 0x10000#20,   -- a1 := UART0_BASE (0x1000_0000)
  encAddi 12#5 0#5  0x21#12, -- a2 := '!' (0x21)
  encSb   11#5 12#5 0#12,    -- BUG: covert UART0 transmit side effect!
  0x00008067#32
]

/-- Mutant 7 REJECTED in pure kernel: tightened `LeafFuncAbiEquiv` (`SysFramePreserved`) kills
    the covert `UART0` transmit even though `a0`, callee-saved registers, AND all DRAM bytes match! -/
theorem mutant_sv39_rogue_uart_tx_rejected :
    ¬ LeafFuncAbiEquiv rv64_sv39_pte_is_valid_leaf_words mutant_sv39_rogue_uart_tx_words 16 12 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR else 0#64
  have hUart := (hEq.2 regs rfl).2.1
  have hne : (execRv64Func 12 (mkRv64CallState mutant_sv39_rogue_uart_tx_words regs)).uartTx ≠
             (mkRv64CallState mutant_sv39_rogue_uart_tx_words regs).uartTx := by
    decide
  exact hne hUart

/-- Mutant 8 (Rogue Privileged CSR `mtvec` Hijack): computes the EXACT right `a0`, preserves all
    callee-saved registers, all DRAM memory, AND `uartTx` — EXCEPT it silently overwrites the
    M-mode trap handler vector `mtvec` via `csrrw x0, mtvec, a1`! -/
def mutant_sv39_rogue_mtvec_csr_words : List (BitVec 32) := [
  encAndi  10#5 10#5 15#12,
  encLui   11#5 0x9#20,
  encAddi  11#5 11#5 (BitVec.ofInt 12 (-1400)),
  encSrl   10#5 11#5 10#5,
  encAndi  10#5 10#5 1#12,
  encCsrrw 0#5  11#5 CSR_MTVEC,  -- BUG: silently hijacks privileged CSR `mtvec := 0x8A88`!
  0x00008067#32
]

/-- Mutant 8 REJECTED in pure kernel: tightened `LeafFuncAbiEquiv` (`SysFramePreserved`) catches
    the silent `mtvec` CSR hijack! -/
theorem mutant_sv39_rogue_mtvec_csr_rejected :
    ¬ LeafFuncAbiEquiv rv64_sv39_pte_is_valid_leaf_words mutant_sv39_rogue_mtvec_csr_words 16 10 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR else 0#64
  have hMtvec := (hEq.2 regs rfl).2.2.2.2.2
  have hne : (execRv64Func 10 (mkRv64CallState mutant_sv39_rogue_mtvec_csr_words regs)).mtvec ≠
             (mkRv64CallState mutant_sv39_rogue_mtvec_csr_words regs).mtvec := by
    decide
  exact hne hMtvec

/-- Mutant 9 (Rogue Privileged CSR `pmpcfg0` Tamper): computes the EXACT right `a0`, preserves all
    callee-saved registers, all DRAM memory, AND `uartTx` — EXCEPT it silently mutates `pmpcfg0`
    via `csrrwi x0, pmpcfg0, 0x1F`! -/
def mutant_sv39_rogue_pmpcfg_csr_words : List (BitVec 32) := [
  encAndi   10#5 10#5 15#12,
  encLui    11#5 0x9#20,
  encAddi   11#5 11#5 (BitVec.ofInt 12 (-1400)),
  encSrl    10#5 11#5 10#5,
  encAndi   10#5 10#5 1#12,
  encCsrrwi 0#5  0x1F#5 CSR_PMPCFG0,  -- BUG: silently tampers with `pmpcfg0`!
  0x00008067#32
]

/-- Mutant 9 REJECTED in pure kernel: tightened `LeafFuncAbiEquiv` (`SysFramePreserved`) catches
    the silent `pmpcfg0` CSR mutation! -/
theorem mutant_sv39_rogue_pmpcfg_csr_rejected :
    ¬ LeafFuncAbiEquiv rv64_sv39_pte_is_valid_leaf_words mutant_sv39_rogue_pmpcfg_csr_words 16 10 10#5
        (fun regs => regs 1#5 = RustcValidation.RET_ADDR) := by
  intro hEq
  let regs : BitVec 5 → BitVec 64 := fun r =>
    if r == 1#5 then RustcValidation.RET_ADDR else 0#64
  have hPmp := (hEq.2 regs rfl).2.2.2.1
  have hne : (execRv64Func 10 (mkRv64CallState mutant_sv39_rogue_pmpcfg_csr_words regs)).pmpcfg0 ≠
             (mkRv64CallState mutant_sv39_rogue_pmpcfg_csr_words regs).pmpcfg0 := by
    decide
  exact hne hPmp

/-- **Headline Constant-Time & Superopt Summary Bundle (`superopt_ct_headline_bundle`):**
    Single browser-verifiable `nanoda_lib` closure uniting:
    - Universal 12→6 branchless Sv39 PTE leaf tightened `LeafFuncAbiEquiv` (`uartTx` + privileged
      CSR `privMode`/`pmpcfg0`/`satp`/`mtvec` + C-ABI + memory invariance) & CT upgrade,
    - Constant-time certification of live `rustc` OTP + 48-insn `wc_mac_block` + multi-block Horner loop,
    - 9/9 kernel-verified rejected equivalence, C-ABI callee-saved, memory-clobber, rogue `uartTx`,
      and rogue privileged CSR (`mtvec`/`pmpcfg0`) mutants. -/
theorem superopt_ct_headline_bundle :
    (LeafFuncAbiEquiv rv64_sv39_pte_is_valid_leaf_words sv39_pte_is_valid_leaf_branchless_words 16 8 10#5
      (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
     sv39_pte_is_valid_leaf_branchless_words.length = 6 ∧
     rv64_sv39_pte_is_valid_leaf_words.length = 12 ∧
     checkBlockCtOk sv39_pte_is_valid_leaf_branchless_words (taintMaskOf [10#5]) = true ∧
     checkBlockCtOk rv64_sv39_pte_is_valid_leaf_words (taintMaskOf [10#5]) = false) ∧
    checkBlockCtOk rv64_vault_otp_seal_byte_words (taintMaskOf [10#5, 11#5]) = true ∧
    checkBlockCtOk rv64_wc_mac_block_words (taintMaskOf [10#5, 11#5, 12#5]) = true ∧
    LoopStepCtCert (taintMaskOf [10#5, 11#5]) (taintMaskOf [5#5, 6#5, 7#5, 10#5, 11#5, 12#5])
      hornerMac61PreBody hornerMac61BackBranch ∧
    ¬ LeafFuncEquiv rv64_sv39_pte_is_valid_leaf_words mutant_sv39_reserved_rw_words 16 8 10#5 (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    ¬ LeafFuncEquiv rv64_vault_otp_seal_byte_words mutant_otp_skip_xor_words 4 4 10#5 (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    ¬ StraightLineEquiv wcMac61Routine mutant_mac61_drop_k2_words 10#5 (fun st => (readReg3 st 10#5).toNat < P61 ∧ (readReg3 st 11#5).toNat < P61 ∧ (readReg3 st 12#5).toNat < P61) ∧
    ¬ StraightLineEquiv wcMac61Routine mutant_mac61_drop_mulhu_words 10#5 (fun st => (readReg3 st 10#5).toNat < P61 ∧ (readReg3 st 11#5).toNat < P61 ∧ (readReg3 st 12#5).toNat < P61) ∧
    ¬ LeafFuncEquiv rv64_sv39_pte_is_valid_leaf_words mutant_sv39_clobber_s0_words 16 10 10#5 (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    ¬ LeafFuncEquiv rv64_sv39_pte_is_valid_leaf_words mutant_sv39_mem_clobber_words 16 10 10#5 (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    ¬ LeafFuncAbiEquiv rv64_sv39_pte_is_valid_leaf_words mutant_sv39_rogue_uart_tx_words 16 12 10#5 (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    ¬ LeafFuncAbiEquiv rv64_sv39_pte_is_valid_leaf_words mutant_sv39_rogue_mtvec_csr_words 16 10 10#5 (fun regs => regs 1#5 = RustcValidation.RET_ADDR) ∧
    ¬ LeafFuncAbiEquiv rv64_sv39_pte_is_valid_leaf_words mutant_sv39_rogue_pmpcfg_csr_words 16 10 10#5 (fun regs => regs 1#5 = RustcValidation.RET_ADDR) :=
  ⟨sv39_pte_leaf_branchless_superopt_equiv,
   rustc_vault_otp_ct_certified,
   rustc_wc_mac_block_ct_certified,
   horner_mac61_loop_ct_cert,
   mutant_sv39_reserved_rw_rejected,
   mutant_otp_skip_xor_rejected,
   mutant_mac61_drop_k2_rejected,
   mutant_mac61_drop_mulhu_rejected,
   mutant_sv39_clobber_s0_rejected,
   mutant_sv39_mem_clobber_rejected,
   mutant_sv39_rogue_uart_tx_rejected,
   mutant_sv39_rogue_mtvec_csr_rejected,
   mutant_sv39_rogue_pmpcfg_csr_rejected⟩

end PhysProofOS.SuperoptEquiv
