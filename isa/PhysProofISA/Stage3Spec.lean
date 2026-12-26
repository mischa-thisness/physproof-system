import PhysProofISA.Stage3Isa
import PhysProofISA.ExecView

/-!
# PhysProofISA.Stage3Spec — What the Privileged and the Unprivileged ISA say, as theorems about `stepStage3`

Each section states rules of the RISC-V specification and proves that `Stage3Isa` follows them. The theorems hold for
all states that satisfy their premises. `Fetches st w` is the premise that the machine runs and that the fetch in state
`st` gives the word `w`; the theorems about whole steps have it. The entries of `isa/DEVIATIONS.md` are in brackets.

- trap entry, also without a trap vector (DEV-ISA-016)
- `MPRV`, then `SUM` and `MXR`, then `TVM`, `TW` and `TSR` (DEV-ISA-007)
- loads and stores that succeed: which bytes a register or memory gets, and that nothing else changes
- the CSRs that keep a value and those that are constant 0 (DEV-ISA-008)
- the M extension (DEV-ISA-013)
- `sret` and `sstatus` (DEV-ISA-014)
- `mcycle` and `minstret` after a write and after a trap (DEV-ISA-018)
- `mtval` of an access that PMP refuses in part (DEV-ISA-024)

No other module of this package depends on this one. `PhysProofSoC.MulDiv` uses `eval_eq_spec`.
-/

namespace PhysProofISA.Stage3Spec

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa

/-! ### Steps -/

/-- The machine is not stopped, and the fetch at `pc` succeeds and gives the word `w`. -/
def Fetches (st : Stage3State) (w : BitVec 32) : Prop :=
  st.stopped = false ∧
  ∃ pa, translateStage3 st st.pc 4 .exec = .ok pa ∧ inDramRange pa 4 = true ∧ readU32 st.mem pa = w

/-- The state in which the instruction executes: `st` with the step and the page-table walk of the fetch counted. -/
def advance (st : Stage3State) : Stage3State := bumpWalk { st with mcycle := st.mcycle + 1 }

/-- `advance` changes the two counters only. -/
theorem advance_eq (st : Stage3State) :
    advance st = { st with mcycle := st.mcycle + 1, mmuWalks := (advance st).mmuWalks } := by
  unfold advance bumpWalk; split <;> rfl

private theorem translate_counters (st : Stage3State) (n m : Nat) (va : BitVec 64) (w : Nat) (acc : MemAccess) :
    translateStage3 { st with mcycle := n, mmuWalks := m } va w acc = translateStage3 st va w acc := rfl

/-- A step whose fetch succeeds is the execute stage of the fetched word. -/
theorem step_exec {st : Stage3State} {w : BitVec 32} (h : Fetches st w) :
    stepStage3 st = s3ExecBody st (advance st) w (decodeStage3 w) := by
  obtain ⟨hRun, pa, hTr, hDr, hW⟩ := h
  refine stepStage3_eq_execBody st (advance st) pa w hRun rfl ?_ hDr ?_
  · rw [advance_eq, translate_counters]; exact hTr
  · rw [advance_eq]; exact hW

private theorem step_shape (st : Stage3State) : stepStage3 st =
    if st.stopped then st
    else
      match translateStage3 (advance st) st.pc 4 .exec with
      | .pageFault   => trap3 (advance st) CAUSE_FETCH_PAGE_FAULT st.pc
      | .accessFault => trap3 (advance st) CAUSE_FETCH_FAULT st.pc
      | .misaligned  => trap3 (advance st) CAUSE_FETCH_MISALIGNED st.pc
      | .ok pa =>
        if !inDramRange pa 4 then trap3 (advance st) CAUSE_FETCH_FAULT st.pc
        else s3ExecBody st (advance st) (readU32 (advance st).mem pa) (decodeStage3 (readU32 (advance st).mem pa)) :=
  rfl

private theorem advance_priv (st : Stage3State) : (advance st).privMode = st.privMode := by rw [advance_eq]
private theorem advance_mstatus (st : Stage3State) : (advance st).mstatus = st.mstatus := by rw [advance_eq]
private theorem advance_aux (st : Stage3State) : (advance st).aux = st.aux := by rw [advance_eq]
private theorem advance_pc (st : Stage3State) : (advance st).pc = st.pc := by rw [advance_eq]
private theorem advance_mcycle (st : Stage3State) : (advance st).mcycle = st.mcycle + 1 := by rw [advance_eq]
private theorem advance_satp (st : Stage3State) : (advance st).satp = st.satp := by rw [advance_eq]
private theorem advance_reg (st : Stage3State) (r : BitVec 5) : readReg3 (advance st) r = readReg3 st r := by
  rw [advance_eq]; rfl

/-! ### Trap entry (DEV-ISA-016) -/

/-- A trap goes to the handler in M-mode for every value of `mtvec`, 0 included. It saves the cause, the value and the
    address of the instruction, changes `mstatus` as `trap_mstatus` says, and takes the instruction out of `minstret`
    (`counters_trapped`). Everything else stays: registers, memory, `satp`, PMP and the other CSRs. `trapped` records
    that a trap has met `mtvec = 0`. -/
theorem trap_entry (st : Stage3State) (cause tval : BitVec 64) :
    trap3 st cause tval =
      { st with
          privMode := PRIV_M, pc := st.mtvec &&& ~~~3#64,
          mepc := st.pc, mcause := cause, mtval := tval, mstatus := mstatusTrap st.mstatus st.privMode,
          aux := { st.aux with instretOff := st.aux.instretOff - 1#64 },
          trapped := st.trapped || st.mtvec == 0#64 } := by
  unfold trap3
  by_cases h : st.mtvec = 0#64
  · simp [h]
  · simp [h]

/-- `mstatus` after a trap: `MPP` holds the old mode, `MPIE` the old `MIE`, `MIE` is 0, and the other bits are as
    before. -/
theorem trap_mstatus (m : BitVec 64) (p : BitVec 2) :
    (mstatusTrap m p).extractLsb' 11 2 = p ∧ (mstatusTrap m p).getLsbD 7 = m.getLsbD 3 ∧
    (mstatusTrap m p).getLsbD 3 = false ∧ mstatusTrap m p &&& ~~~0x1888#64 = m &&& ~~~0x1888#64 := by
  refine ⟨?_, by simp [mstatusTrap], by simp [mstatusTrap], ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_extractLsb']
    match k, hk with
    | 0, _ => simp [mstatusTrap]
    | 1, _ => simp [mstatusTrap]
  · have hp : ∀ p : BitVec 2, (p.zeroExtend 64 <<< 11) &&& ~~~0x1888#64 = 0#64 := by decide
    unfold mstatusTrap
    rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, BitVec.and_assoc, hp,
      BitVec.shiftLeft_and_distrib, BitVec.and_assoc (m <<< 4), BitVec.and_self,
      show 8#64 <<< 4 &&& ~~~0x1888#64 = 0#64 by decide, BitVec.and_zero, BitVec.or_zero, BitVec.or_zero]

/-- The state with `trapped := f`. -/
def setFlag (f : Bool) (st : Stage3State) : Stage3State := { st with trapped := f }

private theorem setFlag_ite {f : Bool} {c : Prop} [Decidable c] {a b a' b' : Stage3State}
    (ha : setFlag f a = setFlag f a') (hb : setFlag f b = setFlag f b') :
    setFlag f (if c then a else b) = setFlag f (if c then a' else b') := by
  split
  · exact ha
  · exact hb

private theorem trap3_flag (f g : Bool) (s : Stage3State) (c v : BitVec 64) :
    setFlag g (trap3 (setFlag f s) c v) = setFlag g (trap3 s c v) := setFlag_ite rfl rfl

private theorem ite_flag {f : Bool} {c : Prop} [Decidable c] {a b a' b' : Stage3State}
    (ha : a = setFlag f a') (hb : b = setFlag f b') :
    (if c then a else b) = setFlag f (if c then a' else b') := by
  split
  · exact ha
  · exact hb

private theorem translate_flag (f : Bool) (s : Stage3State) (va : BitVec 64) (n : Nat) (acc : MemAccess) :
    translateStage3 (setFlag f s) va n acc = translateStage3 s va n acc := rfl

private theorem writeReg3_flag (f : Bool) (s : Stage3State) (r : BitVec 5) (v : BitVec 64) :
    writeReg3 (setFlag f s) r v = setFlag f (writeReg3 s r v) := ite_flag rfl rfl

private theorem writeCsr3_flag (f : Bool) (s : Stage3State) (c : BitVec 12) (v : BitVec 64) :
    writeCsr3 (setFlag f s) c v = setFlag f (writeCsr3 s c v) := by
  unfold writeCsr3
  repeat' (first | exact rfl | refine ite_flag ?_ ?_)

private theorem bumpDataWalk_flag (f : Bool) (s : Stage3State) :
    bumpDataWalk (setFlag f s) = setFlag f (bumpDataWalk s) := ite_flag rfl rfl

private theorem doLoad3_flag (f g : Bool) (s : Stage3State) (pc va : BitVec 64) (rd : BitVec 5) (n : Nat) (sg : Bool) :
    setFlag g (doLoad3 (setFlag f s) pc rd va n sg) = setFlag g (doLoad3 s pc rd va n sg) := by
  have hw : ∀ (x : Stage3State) v, setFlag g { writeReg3 (setFlag f x) rd v with pc := pc } =
      setFlag g { writeReg3 x rd v with pc := pc } := fun x v => by rw [writeReg3_flag]; rfl
  unfold doLoad3
  rw [bumpDataWalk_flag]
  generalize bumpDataWalk s = x
  dsimp only
  rw [show translateStage3 (setFlag f x).dataView va n .read = translateStage3 x.dataView va n .read from rfl]
  cases translateStage3 x.dataView va n .read with
  | ok pa =>
    dsimp only
    split
    · rw [show loadBytePhys3 (setFlag f x) pa = loadBytePhys3 x pa from rfl]
      cases loadBytePhys3 x pa with
      | some b => exact hw _ _
      | none => exact trap3_flag _ _ _ _ _
    · exact setFlag_ite (hw _ _) (trap3_flag _ _ _ _ _)
    · exact setFlag_ite (hw _ _) (trap3_flag _ _ _ _ _)
    · exact setFlag_ite (hw _ _) (trap3_flag _ _ _ _ _)
    · exact trap3_flag _ _ _ _ _
  | _ => exact trap3_flag _ _ _ _ _

private theorem doStore3_flag (f g : Bool) (s : Stage3State) (pc va v : BitVec 64) (n : Nat) :
    setFlag g (doStore3 (setFlag f s) pc va v n) = setFlag g (doStore3 s pc va v n) := by
  unfold doStore3
  rw [bumpDataWalk_flag]
  generalize bumpDataWalk s = x
  dsimp only
  rw [show translateStage3 (setFlag f x).dataView va n .write = translateStage3 x.dataView va n .write from rfl]
  cases translateStage3 x.dataView va n .write with
  | ok pa =>
    dsimp only
    split
    · have h : storeBytePhys3 (setFlag f x) pa (v.extractLsb' 0 8) =
          (storeBytePhys3 x pa (v.extractLsb' 0 8)).map (setFlag f) := by
        unfold storeBytePhys3; repeat' split
        all_goals rfl
      rw [h]
      cases storeBytePhys3 x pa (v.extractLsb' 0 8) with
      | some b => rfl
      | none => exact trap3_flag _ _ _ _ _
    · exact setFlag_ite rfl (trap3_flag _ _ _ _ _)
    · exact setFlag_ite rfl (trap3_flag _ _ _ _ _)
    · exact setFlag_ite rfl (trap3_flag _ _ _ _ _)
    · exact trap3_flag _ _ _ _ _
  | _ => exact trap3_flag _ _ _ _ _

private theorem exec_flag (f g : Bool) (st x : Stage3State) (w : BitVec 32) (ins : Stage3Instr) :
    setFlag g (s3ExecBody (setFlag f st) (setFlag f x) w ins) = setFlag g (s3ExecBody st x w ins) := by
  have hw : ∀ rd v pc, setFlag g { writeReg3 (setFlag f x) rd v with pc := pc } =
      setFlag g { writeReg3 x rd v with pc := pc } := fun rd v pc => by rw [writeReg3_flag]; rfl
  have hc : ∀ rd v c u pc, setFlag g { writeCsr3 (writeReg3 (setFlag f x) rd v) c u with pc := pc } =
      setFlag g { writeCsr3 (writeReg3 x rd v) c u with pc := pc } := fun rd v c u pc => by
    rw [writeReg3_flag, writeCsr3_flag]; rfl
  have hci : ∀ rd v c u pc (b : Bool),
      setFlag g { (if b then writeCsr3 (writeReg3 (setFlag f x) rd v) c u else writeReg3 (setFlag f x) rd v) with pc := pc } =
      setFlag g { (if b then writeCsr3 (writeReg3 x rd v) c u else writeReg3 x rd v) with pc := pc } :=
    fun rd v c u pc b => by
      cases b
      · exact hw _ _ _
      · exact hc _ _ _ _ _
  cases ins with
  | base i =>
    cases i with
    | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
      dsimp only [s3ExecBody]; exact doLoad3_flag _ _ _ _ _ _ _ _
    | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
      dsimp only [s3ExecBody]; exact doStore3_flag _ _ _ _ _ _ _
    | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ | wfi | mret =>
      exact setFlag_ite (trap3_flag _ _ _ _ _) rfl
    | jal _ _ | jalr _ _ _ => exact setFlag_ite (trap3_flag _ _ _ _ _) (hw _ _ _)
    | csrrw _ _ _ | csrrwi _ _ _ => exact setFlag_ite (trap3_flag _ _ _ _ _) (hc _ _ _ _ _)
    | csrrs _ _ _ | csrrc _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
      exact setFlag_ite (trap3_flag _ _ _ _ _) (hci _ _ _ _ _ _)
    | ecall | ebreak | illegal _ => exact trap3_flag _ _ _ _ _
    | _ => exact hw _ _ _
  | fence => exact rfl
  | sfenceVma _ _ | sret => exact setFlag_ite (trap3_flag _ _ _ _ _) rfl
  | _ => exact hw _ _ _

/-- `trapped` is a record and nothing more: a step from the state with the flag set is the same step as from the state
    with the flag clear, in everything but the flag itself. -/
theorem step_ignores_trapped (st : Stage3State) (f g : Bool) :
    setFlag g (stepStage3 (setFlag f st)) = setFlag g (stepStage3 st) := by
  have hAdv : advance (setFlag f st) = setFlag f (advance st) := ite_flag rfl rfl
  rw [step_shape, step_shape, hAdv]
  refine setFlag_ite rfl ?_
  rw [show (setFlag f st).pc = st.pc from rfl, translate_flag]
  cases translateStage3 (advance st) st.pc 4 .exec with
  | ok pa => exact setFlag_ite (trap3_flag _ _ _ _ _) (exec_flag _ _ _ _ _ _)
  | _ => exact trap3_flag _ _ _ _ _

/-- The same for any number of steps. -/
theorem run_ignores_trapped (n : Nat) (st : Stage3State) (f g : Bool) :
    setFlag g (runStage3 n (setFlag f st)) = setFlag g (runStage3 n st) := by
  induction n generalizing st f with
  | zero => rfl
  | succ k ih =>
    have h1 := ih (stepStage3 (setFlag f st)) (stepStage3 (setFlag f st)).trapped
    have h2 := ih (stepStage3 st) (stepStage3 (setFlag f st)).trapped
    have hs := step_ignores_trapped st f (stepStage3 (setFlag f st)).trapped
    rw [hs] at h1
    exact h1.symm.trans h2

/-- Only `wfi` stops the machine: a trap does not, whatever `mtvec` is. -/
theorem trap_goes_on (st : Stage3State) (cause tval : BitVec 64) :
    (trap3 st cause tval).stopped = st.stopped := by rw [trap_entry]; rfl

/-! ### `MPRV`: loads and stores with the mode in `MPP` (DEV-ISA-007) -/

/-- In M-mode with `MPRV = 1` a load or store is translated and checked as in the mode in `MPP`. -/
theorem dataView_mprv (st : Stage3State) (hM : st.privMode = PRIV_M) (h : st.mstatus.getLsbD 17 = true) :
    st.dataView = { st with privMode := st.mstatus.extractLsb' 11 2 } := by
  unfold Stage3State.dataView effectivePriv
  rw [hM, h]; rfl

/-- Otherwise it is translated and checked as in the mode of the machine. -/
theorem dataView_self (st : Stage3State) (h : st.privMode ≠ PRIV_M ∨ st.mstatus.getLsbD 17 = false) :
    st.dataView = st := by
  unfold Stage3State.dataView
  rcases h with h | h
  · rw [effectivePriv_of_ne_m h]
  · rw [effectivePriv_of_mprv h]

/-- `rd`, `rs1`, the offset, the number of bytes and the sign extension of a load. -/
def loadOf : Instr → Option (BitVec 5 × BitVec 5 × BitVec 12 × Nat × Bool)
  | .lb rd rs1 imm => some (rd, rs1, imm, 1, true)
  | .lh rd rs1 imm => some (rd, rs1, imm, 2, true)
  | .lw rd rs1 imm => some (rd, rs1, imm, 4, true)
  | .ld rd rs1 imm => some (rd, rs1, imm, 8, false)
  | .lbu rd rs1 imm => some (rd, rs1, imm, 1, false)
  | .lhu rd rs1 imm => some (rd, rs1, imm, 2, false)
  | .lwu rd rs1 imm => some (rd, rs1, imm, 4, false)
  | _ => none

/-- `rs1`, `rs2`, the offset and the number of bytes of a store. -/
def storeOf : Instr → Option (BitVec 5 × BitVec 5 × BitVec 12 × Nat)
  | .sb rs1 rs2 imm => some (rs1, rs2, imm, 1)
  | .sh rs1 rs2 imm => some (rs1, rs2, imm, 2)
  | .sw rs1 rs2 imm => some (rs1, rs2, imm, 4)
  | .sd rs1 rs2 imm => some (rs1, rs2, imm, 8)
  | _ => none

private theorem step_load {st : Stage3State} {w : BitVec 32} {i : Instr} {rd rs1 : BitVec 5} {imm : BitVec 12}
    {n : Nat} {sg : Bool} (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hL : loadOf i = some (rd, rs1, imm, n, sg)) :
    stepStage3 st = doLoad3 (advance st) (st.pc + 4#64) rd (readReg3 st rs1 + imm.signExtend 64) n sg := by
  rw [step_exec hF, hD, ← advance_reg]
  cases i <;> first | (cases hL; done) | (cases hL; dsimp only [s3ExecBody])

private theorem step_store {st : Stage3State} {w : BitVec 32} {i : Instr} {rs1 rs2 : BitVec 5} {imm : BitVec 12}
    {n : Nat} (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hS : storeOf i = some (rs1, rs2, imm, n)) :
    stepStage3 st = doStore3 (advance st) (st.pc + 4#64) (readReg3 st rs1 + imm.signExtend 64) (readReg3 st rs2) n := by
  rw [step_exec hF, hD, ← advance_reg st rs1, ← advance_reg st rs2]
  cases i <;> first | (cases hS; done) | (cases hS; dsimp only [s3ExecBody])

/-- `t` is `st` after a trap at its instruction: the machine is in M-mode at the handler, the cause, the value and the
    address of the instruction are saved, and registers and memory are as before. The step counts in `mcycle`. The
    offset of `minstret` goes down by 1, so that the instruction does not count there (`counters_trapped`); the other
    registers in `aux` are as before. -/
def TrappedWith (st t : Stage3State) (cause tval : BitVec 64) : Prop :=
  t.privMode = PRIV_M ∧ t.pc = st.mtvec &&& ~~~3#64 ∧ t.mepc = st.pc ∧ t.mcause = cause ∧ t.mtval = tval ∧
  t.mstatus = mstatusTrap st.mstatus st.privMode ∧ t.regs = st.regs ∧ t.mem = st.mem ∧
  t.mcycle = st.mcycle + 1 ∧ t.aux = { st.aux with instretOff := st.aux.instretOff - 1#64 }

private theorem trapped_advance (st : Stage3State) (c v : BitVec 64) :
    TrappedWith st (trap3 (advance st) c v) c v := by
  rw [trap_entry, advance_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bumpDataWalk_eq (st : Stage3State) :
    bumpDataWalk st = { st with mmuWalks := (bumpDataWalk st).mmuWalks } := by
  unfold bumpDataWalk; split <;> rfl

private theorem data_eq (st : Stage3State) :
    bumpDataWalk (advance st) =
      { st with mcycle := st.mcycle + 1, mmuWalks := (bumpDataWalk (advance st)).mmuWalks } := by
  rw [bumpDataWalk_eq, advance_eq]

private theorem trapped_data (st : Stage3State) (c v : BitVec 64) :
    TrappedWith st (trap3 (bumpDataWalk (advance st)) c v) c v := by
  rw [trap_entry, data_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem translate_data (st : Stage3State) (va : BitVec 64) (n : Nat) (acc : MemAccess) :
    translateStage3 (bumpDataWalk (advance st)).dataView va n acc = translateStage3 st.dataView va n acc := by
  rw [data_eq]; rfl

private theorem faultAddr_data (st : Stage3State) (va : BitVec 64) (n : Nat) (acc : MemAccess) :
    accessFaultAddr3 (bumpDataWalk (advance st)).dataView va n acc = accessFaultAddr3 st.dataView va n acc := by
  rw [data_eq]; rfl

/-- Every load is translated and checked in the effective mode, and each kind of failure is a trap with its own
    cause: 13 for a page fault, 5 for an access fault and 4 for a misaligned access that the machine refuses. -/
theorem load_faults {st : Stage3State} {w : BitVec 32} {i : Instr} {rd rs1 : BitVec 5} {imm : BitVec 12} {n : Nat}
    {sg : Bool} (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hL : loadOf i = some (rd, rs1, imm, n, sg)) :
    let va := readReg3 st rs1 + imm.signExtend 64
    (translateStage3 st.dataView va n .read = .pageFault →
      TrappedWith st (stepStage3 st) CAUSE_LOAD_PAGE_FAULT va) ∧
    (translateStage3 st.dataView va n .read = .accessFault →
      TrappedWith st (stepStage3 st) CAUSE_LOAD_FAULT (accessFaultAddr3 st.dataView va n .read)) ∧
    (translateStage3 st.dataView va n .read = .misaligned →
      TrappedWith st (stepStage3 st) CAUSE_LOAD_MISALIGNED va) := by
  intro va
  rw [step_load hF hD hL]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (unfold doLoad3; dsimp only; rw [translate_data, h]; dsimp only)
  · exact trapped_data _ _ _
  · rw [faultAddr_data]; exact trapped_data _ _ _
  · exact trapped_data _ _ _

/-- The same for stores, with the causes 15, 7 and 6. -/
theorem store_faults {st : Stage3State} {w : BitVec 32} {i : Instr} {rs1 rs2 : BitVec 5} {imm : BitVec 12} {n : Nat}
    (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hS : storeOf i = some (rs1, rs2, imm, n)) :
    let va := readReg3 st rs1 + imm.signExtend 64
    (translateStage3 st.dataView va n .write = .pageFault →
      TrappedWith st (stepStage3 st) CAUSE_STORE_PAGE_FAULT va) ∧
    (translateStage3 st.dataView va n .write = .accessFault →
      TrappedWith st (stepStage3 st) CAUSE_STORE_FAULT (accessFaultAddr3 st.dataView va n .write)) ∧
    (translateStage3 st.dataView va n .write = .misaligned →
      TrappedWith st (stepStage3 st) CAUSE_STORE_MISALIGNED va) := by
  intro va
  rw [step_store hF hD hS]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (unfold doStore3; dsimp only; rw [translate_data, h]; dsimp only)
  · exact trapped_data _ _ _
  · rw [faultAddr_data]; exact trapped_data _ _ _
  · exact trapped_data _ _ _

/-! ### Loads and stores that succeed

Every load ends in one of four ways: a fault of the translation (`load_faults`), a value from RAM (`load_ok`), a value
from the UART (`load_uart`), or an access fault because nothing is at the address (`load_outside`). For stores the
theorems are `store_faults`, `store_ok`, `store_uart` and `store_outside`. -/

/-- The bytes that PMP checks are those at the translated address, with the rights of the effective mode. -/
theorem data_checked {st : Stage3State} {va pa : BitVec 64} {n : Nat} {acc : MemAccess}
    (h : translateStage3 st.dataView va n acc = .ok pa) :
    pmpAllow8Range st st.dataView.privMode pa n (accessToPmpMask acc) = true :=
  translateStage3_ok_implies_pmp st.dataView va pa n acc h

/-- The value that a load of `n` bytes at `pa` gives: the bytes in memory from `pa` on, the first one in the lowest
    bits, extended to 64 bits with the sign if `sg` is set and with zeros otherwise. `loadValue_bit` says it bit by
    bit. -/
def loadValue (mem : BitVec 64 → BitVec 8) (pa : BitVec 64) (n : Nat) (sg : Bool) : BitVec 64 :=
  match n with
  | 1 => if sg then (mem pa).signExtend 64 else (mem pa).zeroExtend 64
  | 2 => if sg then (readU16 mem pa).signExtend 64 else (readU16 mem pa).zeroExtend 64
  | 4 => if sg then (readU32 mem pa).signExtend 64 else (readU32 mem pa).zeroExtend 64
  | _ => readU64 mem pa

private theorem cat_bytes {mem : BitVec 64 → BitVec 8} {pa : BitVec 64} {w k : Nat} {x : BitVec w}
    (h : ∀ i < w, x.getLsbD i = (mem (pa + BitVec.ofNat 64 ((8 * (k + 1) + i) / 8))).getLsbD ((8 * (k + 1) + i) % 8))
    (i : Nat) (hi : i < w + 8) :
    (x ++ mem (pa + BitVec.ofNat 64 k)).getLsbD i =
      (mem (pa + BitVec.ofNat 64 ((8 * k + i) / 8))).getLsbD ((8 * k + i) % 8) := by
  rw [BitVec.getLsbD_append]
  by_cases hl : i < 8
  · rw [ite_eq_left hl, show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega]
  · rw [ite_eq_right hl, h (i - 8) (by omega), show 8 * (k + 1) + (i - 8) = 8 * k + i by omega]

private theorem one_byte {mem : BitVec 64 → BitVec 8} {pa : BitVec 64} {k : Nat} (i : Nat) (hi : i < 8) :
    (mem (pa + BitVec.ofNat 64 k)).getLsbD i =
      (mem (pa + BitVec.ofNat 64 ((8 * k + i) / 8))).getLsbD ((8 * k + i) % 8) := by
  rw [show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega]

private theorem extend_bit {w : Nat} (x : BitVec w) (sg : Bool) (i : Nat) (hi : i < 64) :
    (if sg then x.signExtend 64 else x.zeroExtend 64).getLsbD i =
      if i < w then x.getLsbD i else sg && x.getLsbD (w - 1) := by
  cases sg
  · rw [ite_false_view, Bool.false_and, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
    by_cases h : i < w
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, BitVec.getLsbD_of_ge x i (Nat.le_of_not_lt h)]
  · rw [ite_eq_left rfl, BitVec.getLsbD_signExtend, decide_eq_true hi, Bool.true_and, Bool.true_and,
      BitVec.msb_eq_getLsbD_last]

private theorem extend_bytes {mem : BitVec 64 → BitVec 8} {pa : BitVec 64} {n : Nat} {x : BitVec (8 * n)} (hn : 0 < n)
    (h : ∀ i < 8 * n, x.getLsbD i = (mem (pa + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)) (sg : Bool) (i : Nat)
    (hi : i < 64) :
    (if sg then x.signExtend 64 else x.zeroExtend 64).getLsbD i =
      if i < 8 * n then (mem (pa + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)
      else sg && (mem (pa + BitVec.ofNat 64 (n - 1))).getLsbD 7 := by
  rw [extend_bit x sg i hi, h (8 * n - 1) (by omega), show (8 * n - 1) / 8 = n - 1 by omega,
    show (8 * n - 1) % 8 = 7 by omega]
  by_cases hl : i < 8 * n
  · rw [ite_eq_left hl, ite_eq_left hl, h i hl]
  · rw [ite_eq_right hl, ite_eq_right hl]

private theorem from_zero {mem : BitVec 64 → BitVec 8} {pa : BitVec 64} {w : Nat} {f : BitVec 8 → BitVec w}
    (h : ∀ i < w, (f (mem (pa + BitVec.ofNat 64 0))).getLsbD i =
      (mem (pa + BitVec.ofNat 64 ((8 * 0 + i) / 8))).getLsbD ((8 * 0 + i) % 8)) :
    ∀ i < w, (f (mem pa)).getLsbD i = (mem (pa + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8) := fun i hi => by
  have := h i hi
  rwa [show pa + BitVec.ofNat 64 0 = pa from BitVec.add_zero pa, Nat.mul_zero, Nat.zero_add] at this

/-- Bit `i` of the value is bit `i % 8` of the byte at `pa + i / 8`. Above the `n` bytes it is the highest bit of the
    last byte if the load extends the sign, and 0 otherwise. -/
theorem loadValue_bit (mem : BitVec 64 → BitVec 8) (pa : BitVec 64) (n : Nat) (sg : Bool)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (i : Nat) (hi : i < 64) :
    (loadValue mem pa n sg).getLsbD i =
      if i < 8 * n then (mem (pa + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)
      else sg && (mem (pa + BitVec.ofNat 64 (n - 1))).getLsbD 7 := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact extend_bytes (n := 1) (by decide) (from_zero (f := fun b => b) one_byte) sg i hi
  · exact extend_bytes (n := 2) (by decide)
      (from_zero (f := fun b => mem (pa + 1#64) ++ b) (cat_bytes one_byte)) sg i hi
  · exact extend_bytes (n := 4) (by decide)
      (from_zero (f := fun b => mem (pa + 3#64) ++ mem (pa + 2#64) ++ mem (pa + 1#64) ++ b)
        (cat_bytes (cat_bytes (cat_bytes one_byte)))) sg i hi
  · rw [ite_eq_left (show i < 8 * 8 from hi)]
    exact from_zero (f := fun b => mem (pa + 7#64) ++ mem (pa + 6#64) ++ mem (pa + 5#64) ++ mem (pa + 4#64) ++
        mem (pa + 3#64) ++ mem (pa + 2#64) ++ mem (pa + 1#64) ++ b)
      (cat_bytes (cat_bytes (cat_bytes (cat_bytes (cat_bytes (cat_bytes (cat_bytes one_byte))))))) i hi

/-- Memory after a store of the lowest `n` bytes of `v` at `pa`: the byte at `pa + k` is byte `k` of `v` for `k < n`,
    and all other bytes are as before. -/
def storeBytes (mem : BitVec 64 → BitVec 8) (pa : BitVec 64) (n : Nat) (v : BitVec 64) : BitVec 64 → BitVec 8 :=
  fun a => if (a - pa).toNat < n then v.extractLsb' (8 * (a - pa).toNat) 8 else mem a

private theorem writeByte_storeBytes (mem : BitVec 64 → BitVec 8) (pa : BitVec 64) (n : Nat) (v : BitVec 64)
    (hn : n < 8) : writeByte (storeBytes mem pa n v) (pa + BitVec.ofNat 64 n) (v.extractLsb' (8 * n) 8) =
      storeBytes mem pa (n + 1) v := by
  funext a
  unfold writeByte storeBytes
  by_cases h : a = pa + BitVec.ofNat 64 n
  · have hd : (a - pa).toNat = n := by rw [h]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [beq_iff_eq.mpr h, ite_eq_left rfl, hd, ite_eq_left (Nat.lt_succ_self n)]
  · have hd : (a - pa).toNat ≠ n := fun hc => h (by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hc ⊢
      omega)
    rw [beq_false_of_ne h, ite_false_view]
    by_cases hl : (a - pa).toNat < n
    · rw [ite_eq_left hl, ite_eq_left (Nat.lt_succ_of_lt hl)]
    · rw [ite_eq_right hl, ite_eq_right (fun hc => hl (by omega))]

private theorem extract_low (v : BitVec 64) (k n : Nat) (h : k + 8 ≤ n) :
    (v.extractLsb' 0 n).extractLsb' k 8 = v.extractLsb' k 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [decide_eq_true (by omega : k + i < n), Bool.true_and]

private theorem storeBytes_zero (mem : BitVec 64 → BitVec 8) (pa v : BitVec 64) : storeBytes mem pa 0 v = mem := by
  funext a; exact ite_eq_right (Nat.not_lt_zero _)

private theorem writeByte_eq (mem : BitVec 64 → BitVec 8) (pa v : BitVec 64) :
    writeByte mem pa (v.extractLsb' 0 8) = storeBytes mem pa 1 v := by
  have h := writeByte_storeBytes mem pa 0 v (by decide)
  rw [storeBytes_zero, show pa + BitVec.ofNat 64 0 = pa from BitVec.add_zero pa] at h
  exact h

private theorem writeU16_eq (mem : BitVec 64 → BitVec 8) (pa v : BitVec 64) :
    writeU16 mem pa (v.extractLsb' 0 16) = storeBytes mem pa 2 v := by
  unfold writeU16
  rw [extract_low v 0 16 (by decide), extract_low v 8 16 (by decide), writeByte_eq]
  exact writeByte_storeBytes mem pa 1 v (by decide)

private theorem writeU32_eq (mem : BitVec 64 → BitVec 8) (pa v : BitVec 64) :
    writeU32 mem pa (v.extractLsb' 0 32) = storeBytes mem pa 4 v := by
  unfold writeU32
  dsimp only
  rw [extract_low v 0 32 (by decide), extract_low v 8 32 (by decide), extract_low v 16 32 (by decide),
    extract_low v 24 32 (by decide), writeByte_eq]
  rw [← writeByte_storeBytes mem pa 3 v (by decide), ← writeByte_storeBytes mem pa 2 v (by decide),
    ← writeByte_storeBytes mem pa 1 v (by decide)]

private theorem writeU64_eq (mem : BitVec 64 → BitVec 8) (pa v : BitVec 64) :
    writeU64 mem pa v = storeBytes mem pa 8 v := by
  unfold writeU64
  dsimp only
  rw [writeByte_eq]
  rw [← writeByte_storeBytes mem pa 7 v (by decide), ← writeByte_storeBytes mem pa 6 v (by decide),
    ← writeByte_storeBytes mem pa 5 v (by decide), ← writeByte_storeBytes mem pa 4 v (by decide),
    ← writeByte_storeBytes mem pa 3 v (by decide), ← writeByte_storeBytes mem pa 2 v (by decide),
    ← writeByte_storeBytes mem pa 1 v (by decide)]

private theorem load_width {i : Instr} {rd rs1 : BitVec 5} {imm : BitVec 12} {n : Nat} {sg : Bool}
    (hL : loadOf i = some (rd, rs1, imm, n, sg)) : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  cases i <;> first | (cases hL; decide) | cases hL

private theorem store_width {i : Instr} {rs1 rs2 : BitVec 5} {imm : BitVec 12} {n : Nat}
    (hS : storeOf i = some (rs1, rs2, imm, n)) : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  cases i <;> first | (cases hS; decide) | cases hS

private theorem dram_not_uart {pa : BitVec 64} (h : inDram pa = true) : ¬ pa < UART0_BASE + 8#64 := by
  simp only [inDram, DRAM_BASE, DRAM_SIZE, RESET_PC, UART0_BASE, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def,
    BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_add] at h ⊢
  omega

private theorem loadByte_ram {s : Stage3State} {pa : BitVec 64} (h : inDram pa = true) :
    loadBytePhys3 s pa = some (s.mem pa) := by
  unfold loadBytePhys3
  rw [decide_eq_false (dram_not_uart h), Bool.and_false, ite_false_view, h]; rfl

private theorem loadByte_uart {s : Stage3State} {pa : BitVec 64} (h : UART0_BASE ≤ pa ∧ pa < UART0_BASE + 8#64) :
    loadBytePhys3 s pa = some (if pa = UART0_BASE + 5#64 then 0x60#8 else 0#8) := by
  unfold loadBytePhys3
  rw [decide_eq_true h.1, decide_eq_true h.2, Bool.and_self, ite_eq_left rfl]
  by_cases h5 : pa = UART0_BASE + 5#64
  · rw [beq_iff_eq.mpr h5, ite_eq_left h5]; rfl
  · rw [beq_false_of_ne h5, ite_eq_right h5]; rfl

private theorem loadByte_outside {s : Stage3State} {pa : BitVec 64} (h : inDram pa = false)
    (hU : ¬(UART0_BASE ≤ pa ∧ pa < UART0_BASE + 8#64)) : loadBytePhys3 s pa = none := by
  unfold loadBytePhys3
  rw [ite_eq_right (fun hc => hU (by simpa using hc)), h]; rfl

private theorem storeByte_ram {s : Stage3State} {pa : BitVec 64} (v : BitVec 8) (h : inDram pa = true) :
    storeBytePhys3 s pa v = some { s with mem := writeByte s.mem pa v } := by
  have h0 : (pa == UART0_BASE) = false := beq_false_of_ne fun hc => by rw [hc] at h; exact absurd h (by decide)
  unfold storeBytePhys3
  rw [h0, ite_false_view, decide_eq_false (dram_not_uart h), Bool.and_false, ite_false_view, h]; rfl

private theorem storeByte_uart {s : Stage3State} {pa : BitVec 64} (v : BitVec 8)
    (h : UART0_BASE ≤ pa ∧ pa < UART0_BASE + 8#64) :
    storeBytePhys3 s pa v = some { s with uartTx := if pa = UART0_BASE then s.uartTx ++ [v] else s.uartTx } := by
  unfold storeBytePhys3
  by_cases h0 : pa = UART0_BASE
  · rw [beq_iff_eq.mpr h0, ite_eq_left rfl, ite_eq_left h0]
  · have hL : UART0_BASE < pa := by
      have h1 := h.1
      have h2 : pa.toNat ≠ UART0_BASE.toNat := fun hc => h0 (BitVec.eq_of_toNat_eq hc)
      rw [BitVec.le_def] at h1; rw [BitVec.lt_def]; omega
    rw [beq_false_of_ne h0, ite_false_view, decide_eq_true hL, decide_eq_true h.2, Bool.and_self, ite_eq_left rfl,
      ite_eq_right h0]

private theorem storeByte_outside {s : Stage3State} {pa : BitVec 64} (v : BitVec 8) (h : inDram pa = false)
    (hU : ¬(UART0_BASE ≤ pa ∧ pa < UART0_BASE + 8#64)) : storeBytePhys3 s pa v = none := by
  have h0 : (pa == UART0_BASE) = false := beq_false_of_ne fun hc => hU (by rw [hc]; decide)
  have h1 : (UART0_BASE < pa && pa < UART0_BASE + 8#64 : Bool) = false := by
    rw [Bool.eq_false_iff]
    intro hc
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
    refine hU ⟨?_, hc.2⟩
    have := hc.1
    rw [BitVec.lt_def] at this; rw [BitVec.le_def]; omega
  unfold storeBytePhys3
  rw [h0, ite_false_view, h1, ite_false_view, h]; rfl

private theorem doLoad3_ram {s : Stage3State} {m : BitVec 64 → BitVec 8} {pc va pa : BitVec 64} {rd : BitVec 5}
    {n : Nat} {sg : Bool} (hm : (bumpDataWalk s).mem = m) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hT : translateStage3 (bumpDataWalk s).dataView va n .read = .ok pa) (hRam : inDramRange pa n = true) :
    doLoad3 s pc rd va n sg = { writeReg3 (bumpDataWalk s) rd (loadValue m pa n sg) with pc := pc } := by
  subst hm
  unfold doLoad3
  dsimp only
  rw [hT]
  clear hT
  generalize bumpDataWalk s = y
  rcases hn with rfl | rfl | rfl | rfl
  · dsimp only; rw [loadByte_ram hRam]; rfl
  all_goals dsimp only; rw [hRam]; rfl

private theorem doStore3_ram {s : Stage3State} {m : BitVec 64 → BitVec 8} {pc va pa v : BitVec 64} {n : Nat}
    (hm : (bumpDataWalk s).mem = m) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hT : translateStage3 (bumpDataWalk s).dataView va n .write = .ok pa) (hRam : inDramRange pa n = true) :
    doStore3 s pc va v n = { bumpDataWalk s with mem := storeBytes m pa n v, pc := pc } := by
  subst hm
  unfold doStore3
  dsimp only
  rw [hT]
  clear hT
  generalize bumpDataWalk s = y
  rcases hn with rfl | rfl | rfl | rfl
  · dsimp only; rw [storeByte_ram _ hRam, writeByte_eq]; rfl
  · dsimp only; rw [hRam, writeU16_eq]; rfl
  · dsimp only; rw [hRam, writeU32_eq]; rfl
  · dsimp only; rw [hRam, writeU64_eq]; rfl

private theorem loaded_data (st : Stage3State) (rd : BitVec 5) (v pc : BitVec 64) :
    { writeReg3 (bumpDataWalk (advance st)) rd v with pc := pc } =
      { writeReg3 st rd v with
          pc := pc, mcycle := st.mcycle + 1, mmuWalks := (bumpDataWalk (advance st)).mmuWalks } := by
  have h := data_eq st
  revert h
  generalize bumpDataWalk (advance st) = y
  intro h
  rw [h]
  unfold writeReg3
  split <;> rfl

private theorem data_update (st : Stage3State) (mem : BitVec 64 → BitVec 8) (pc : BitVec 64) :
    { bumpDataWalk (advance st) with mem := mem, pc := pc } =
      { st with
          mem := mem, pc := pc, mcycle := st.mcycle + 1, mmuWalks := (bumpDataWalk (advance st)).mmuWalks } := by
  have h := data_eq st
  revert h
  generalize bumpDataWalk (advance st) = y
  intro h
  rw [h]

private theorem data_mem (st : Stage3State) : (bumpDataWalk (advance st)).mem = st.mem := by rw [data_eq]


/-- A load from RAM. The address is translated and checked by PMP in the effective mode: the mode in `MPP` in M-mode
    with `MPRV = 1` (`dataView_mprv`), else the mode of the machine (`dataView_self`). Then `rd` gets exactly the `n`
    bytes at the translated address `pa` (`loadValue_bit`), `pc` goes on by 4, and nothing else changes, apart from the
    count of steps and that of page-table walks. A load to `x0` writes no register. -/
theorem load_ok {st : Stage3State} {w : BitVec 32} {i : Instr} {rd rs1 : BitVec 5} {imm : BitVec 12} {n : Nat}
    {sg : Bool} (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hL : loadOf i = some (rd, rs1, imm, n, sg))
    {pa : BitVec 64} (hT : translateStage3 st.dataView (readReg3 st rs1 + imm.signExtend 64) n .read = .ok pa)
    (hRam : inDramRange pa n = true) :
    pmpAllow8Range st st.dataView.privMode pa n PMP_R = true ∧
    stepStage3 st =
      { writeReg3 st rd (loadValue st.mem pa n sg) with
          pc := st.pc + 4#64, mcycle := st.mcycle + 1, mmuWalks := (bumpDataWalk (advance st)).mmuWalks } := by
  refine ⟨data_checked (acc := .read) hT, ?_⟩
  rw [step_load hF hD hL, doLoad3_ram (data_mem st) (load_width hL) ((translate_data _ _ _ _).trans hT) hRam]
  exact loaded_data st rd (loadValue st.mem pa n sg) (st.pc + 4#64)

/-- A load of one byte from the UART: the line status register at offset 5 reads `0x60` (ready to send), and the other
    seven registers read 0. -/
theorem load_uart {st : Stage3State} {w : BitVec 32} {i : Instr} {rd rs1 : BitVec 5} {imm : BitVec 12} {sg : Bool}
    (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hL : loadOf i = some (rd, rs1, imm, 1, sg)) {pa : BitVec 64}
    (hT : translateStage3 st.dataView (readReg3 st rs1 + imm.signExtend 64) 1 .read = .ok pa)
    (hU : UART0_BASE ≤ pa ∧ pa < UART0_BASE + 8#64) :
    pmpAllow8Range st st.dataView.privMode pa 1 PMP_R = true ∧
    stepStage3 st =
      { writeReg3 st rd (if pa = UART0_BASE + 5#64 then 0x60#64 else 0#64) with
          pc := st.pc + 4#64, mcycle := st.mcycle + 1, mmuWalks := (bumpDataWalk (advance st)).mmuWalks } := by
  refine ⟨data_checked (acc := .read) hT, ?_⟩
  rw [← loaded_data, step_load hF hD hL]
  unfold doLoad3
  dsimp only
  rw [translate_data, hT]
  dsimp only
  rw [loadByte_uart hU]
  dsimp only
  by_cases h : pa = UART0_BASE + 5#64
  · rw [ite_eq_left h, ite_eq_left h]; cases sg <;> rfl
  · rw [ite_eq_right h, ite_eq_right h]; cases sg <;> rfl

/-- A load whose translation succeeds is an access fault if the address is neither in RAM nor, for one byte, in the
    UART. -/
theorem load_outside {st : Stage3State} {w : BitVec 32} {i : Instr} {rd rs1 : BitVec 5} {imm : BitVec 12} {n : Nat}
    {sg : Bool} (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hL : loadOf i = some (rd, rs1, imm, n, sg))
    {pa : BitVec 64} (hT : translateStage3 st.dataView (readReg3 st rs1 + imm.signExtend 64) n .read = .ok pa)
    (hRam : inDramRange pa n = false) (hU : ¬(n = 1 ∧ UART0_BASE ≤ pa ∧ pa < UART0_BASE + 8#64)) :
    TrappedWith st (stepStage3 st) CAUSE_LOAD_FAULT (readReg3 st rs1 + imm.signExtend 64) := by
  rw [step_load hF hD hL]
  have hw := load_width hL
  unfold doLoad3
  dsimp only
  rw [translate_data, hT]
  have ht := trapped_data st CAUSE_LOAD_FAULT (readReg3 st rs1 + imm.signExtend 64)
  clear hT hL
  revert ht
  generalize bumpDataWalk (advance st) = y
  intro ht
  rcases hw with rfl | rfl | rfl | rfl
  · dsimp only; rw [loadByte_outside hRam fun h => hU ⟨rfl, h⟩]; exact ht
  all_goals dsimp only; rw [hRam]; exact ht

/-- A store to RAM. The address is translated and checked by PMP in the effective mode, as for a load. Then the `n`
    bytes at the translated address `pa` are the lowest `n` bytes of `rs2` (`storeBytes`), `pc` goes on by 4, and
    nothing else changes, apart from the count of steps and that of page-table walks. -/
theorem store_ok {st : Stage3State} {w : BitVec 32} {i : Instr} {rs1 rs2 : BitVec 5} {imm : BitVec 12} {n : Nat}
    (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hS : storeOf i = some (rs1, rs2, imm, n)) {pa : BitVec 64}
    (hT : translateStage3 st.dataView (readReg3 st rs1 + imm.signExtend 64) n .write = .ok pa)
    (hRam : inDramRange pa n = true) :
    pmpAllow8Range st st.dataView.privMode pa n PMP_W = true ∧
    stepStage3 st =
      { st with
          mem := storeBytes st.mem pa n (readReg3 st rs2),
          pc := st.pc + 4#64, mcycle := st.mcycle + 1, mmuWalks := (bumpDataWalk (advance st)).mmuWalks } := by
  refine ⟨data_checked (acc := .write) hT, ?_⟩
  rw [step_store hF hD hS, doStore3_ram (data_mem st) (store_width hS) ((translate_data _ _ _ _).trans hT) hRam]
  exact data_update st (storeBytes st.mem pa n (readReg3 st rs2)) (st.pc + 4#64)

/-- A store of one byte to the UART: at offset 0 the byte is sent, and at the other seven offsets nothing happens. -/
theorem store_uart {st : Stage3State} {w : BitVec 32} {i : Instr} {rs1 rs2 : BitVec 5} {imm : BitVec 12}
    (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hS : storeOf i = some (rs1, rs2, imm, 1)) {pa : BitVec 64}
    (hT : translateStage3 st.dataView (readReg3 st rs1 + imm.signExtend 64) 1 .write = .ok pa)
    (hU : UART0_BASE ≤ pa ∧ pa < UART0_BASE + 8#64) :
    pmpAllow8Range st st.dataView.privMode pa 1 PMP_W = true ∧
    stepStage3 st =
      { st with
          uartTx := if pa = UART0_BASE then st.uartTx ++ [(readReg3 st rs2).extractLsb' 0 8] else st.uartTx,
          pc := st.pc + 4#64, mcycle := st.mcycle + 1, mmuWalks := (bumpDataWalk (advance st)).mmuWalks } := by
  refine ⟨data_checked (acc := .write) hT, ?_⟩
  rw [step_store hF hD hS]
  unfold doStore3
  dsimp only
  rw [translate_data, hT]
  dsimp only
  rw [storeByte_uart _ hU]
  have h := data_eq st
  clear hT
  revert h
  generalize bumpDataWalk (advance st) = y
  intro h
  rw [h]; rfl

/-- A store whose translation succeeds is an access fault if the address is neither in RAM nor, for one byte, in the
    UART. -/
theorem store_outside {st : Stage3State} {w : BitVec 32} {i : Instr} {rs1 rs2 : BitVec 5} {imm : BitVec 12} {n : Nat}
    (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hS : storeOf i = some (rs1, rs2, imm, n)) {pa : BitVec 64}
    (hT : translateStage3 st.dataView (readReg3 st rs1 + imm.signExtend 64) n .write = .ok pa)
    (hRam : inDramRange pa n = false) (hU : ¬(n = 1 ∧ UART0_BASE ≤ pa ∧ pa < UART0_BASE + 8#64)) :
    TrappedWith st (stepStage3 st) CAUSE_STORE_FAULT (readReg3 st rs1 + imm.signExtend 64) := by
  rw [step_store hF hD hS]
  have hw := store_width hS
  unfold doStore3
  dsimp only
  rw [translate_data, hT]
  have ht := trapped_data st CAUSE_STORE_FAULT (readReg3 st rs1 + imm.signExtend 64)
  clear hT hS
  revert ht
  generalize bumpDataWalk (advance st) = y
  intro ht
  rcases hw with rfl | rfl | rfl | rfl
  · dsimp only; rw [storeByte_outside _ hRam fun h => hU ⟨rfl, h⟩]; exact ht
  all_goals dsimp only; rw [hRam]; exact ht

/-- Without translation an access is allowed exactly if PMP allows it. -/
theorem translate_bare (st : Stage3State) (va : BitVec 64) (n : Nat) (acc : MemAccess)
    (hBare : satpMode st.satp = SATP_MODE_BARE) :
    translateStage3 st va n acc =
      if pmpAllow8Range st st.privMode va n (accessToPmpMask acc) then .ok va else .accessFault := by
  unfold translateStage3
  change (match (if st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE
          then TransResult.ok va else _) with
          | TransResult.ok p =>
              if crossesPageSv39 st va n then
                if pmpAllow8 st st.privMode p (accessToPmpMask acc) then TransResult.misaligned else TransResult.accessFault
              else if pmpAllow8Range st st.privMode p n (accessToPmpMask acc) then TransResult.ok p else TransResult.accessFault
          | TransResult.pageFault => TransResult.pageFault
          | TransResult.accessFault => TransResult.accessFault
          | TransResult.misaligned => TransResult.misaligned) = _
  have hNotSv39 : (SATP_MODE_BARE == SATP_MODE_SV39) = false := by decide
  simp [hBare, crossesPageSv39, hNotSv39]

/-- If PMP refuses the first byte, the access is an access fault and `mtval` is its address. -/
private theorem bare_refused {st : Stage3State} {a : BitVec 64} {n : Nat} {acc : MemAccess}
    (hBare : satpMode st.satp = SATP_MODE_BARE) (h : pmpAllow8 st st.privMode a (accessToPmpMask acc) = false)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) :
    translateStage3 st a n acc = .accessFault ∧ accessFaultAddr3 st a n acc = a := by
  have hr : ∀ n, n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 → pmpAllow8Range st st.privMode a n (accessToPmpMask acc) = false := by
    rintro n (rfl | rfl | rfl | rfl) <;> simp [pmpAllow8Range, h]
  refine ⟨by rw [translate_bare _ _ _ _ hBare, hr n hn]; rfl, accessFaultAddr3_first _ _ _ _ fun pa hpa => ?_⟩
  rw [translate_bare _ _ _ _ hBare, hr 1 (.inl rfl)] at hpa
  cases hpa

/-- M-mode with `MPRV = 1` and `MPP = U`, no translation: a load of any width from an address that PMP refuses to
    U-mode is a load access fault (cause 5) with the address in `mtval`, although M-mode itself may read there. -/
theorem load_mprv_user {st : Stage3State} {w : BitVec 32} {i : Instr} {rd rs1 : BitVec 5} {imm : BitVec 12} {n : Nat}
    {sg : Bool} (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hL : loadOf i = some (rd, rs1, imm, n, sg))
    (hM : st.privMode = PRIV_M) (hMprv : st.mstatus.getLsbD 17 = true) (hMpp : st.mstatus.extractLsb' 11 2 = PRIV_U)
    (hBare : satpMode st.satp = SATP_MODE_BARE)
    (hPmp : pmpAllow8 st PRIV_U (readReg3 st rs1 + imm.signExtend 64) PMP_R = false) :
    TrappedWith st (stepStage3 st) CAUSE_LOAD_FAULT (readReg3 st rs1 + imm.signExtend 64) := by
  have hV : st.dataView = { st with privMode := PRIV_U } := by rw [dataView_mprv st hM hMprv, hMpp]
  have hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
    cases i <;> first | (cases hL; decide) | cases hL
  have h := (load_faults hF hD hL).2.1
  have hR := bare_refused (st := { st with privMode := PRIV_U }) (acc := .read) hBare hPmp hn
  rw [hV, hR.2] at h
  exact h hR.1

/-- The same for a store: a store access fault (cause 7), and memory is unchanged. -/
theorem store_mprv_user {st : Stage3State} {w : BitVec 32} {i : Instr} {rs1 rs2 : BitVec 5} {imm : BitVec 12} {n : Nat}
    (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hS : storeOf i = some (rs1, rs2, imm, n))
    (hM : st.privMode = PRIV_M) (hMprv : st.mstatus.getLsbD 17 = true) (hMpp : st.mstatus.extractLsb' 11 2 = PRIV_U)
    (hBare : satpMode st.satp = SATP_MODE_BARE)
    (hPmp : pmpAllow8 st PRIV_U (readReg3 st rs1 + imm.signExtend 64) PMP_W = false) :
    TrappedWith st (stepStage3 st) CAUSE_STORE_FAULT (readReg3 st rs1 + imm.signExtend 64) := by
  have hV : st.dataView = { st with privMode := PRIV_U } := by rw [dataView_mprv st hM hMprv, hMpp]
  have hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
    cases i <;> first | (cases hS; decide) | cases hS
  have h := (store_faults hF hD hS).2.1
  have hR := bare_refused (st := { st with privMode := PRIV_U }) (acc := .write) hBare hPmp hn
  rw [hV, hR.2] at h
  exact h hR.1

/-! `stepSecure` has no translation and the same rule. -/

private theorem secure_range_first {st : SecureState} {a : BitVec 64} {n : Nat} {m : BitVec 8}
    (h : pmpAllow st a m = false) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) : pmpAllowRange st a n m = false := by
  rcases hn with rfl | rfl | rfl | rfl <;> simp [pmpAllowRange, h]

/-- `load_mprv_user` for `stepSecure`: the step is a trap with cause 5 and the address in `mtval`. -/
theorem secure_load_mprv_user {st : SecureState} {i : Instr} {rd rs1 : BitVec 5} {imm : BitVec 12} {n : Nat}
    {sg : Bool} (hRun : st.stopped = false) (hFetch : (pmpAllowRange st st.pc 4 PMP_X && inDramRange st.pc 4) = true)
    (hD : decode (readU32 st.mem st.pc) = i) (hL : loadOf i = some (rd, rs1, imm, n, sg))
    (hM : st.privMode = PRIV_M) (hMprv : st.mstatus.getLsbD 17 = true) (hMpp : st.mstatus.extractLsb' 11 2 = PRIV_U)
    (hPmp : pmpAllow { st with privMode := PRIV_U } (readRegSecure st rs1 + imm.signExtend 64) PMP_R = false) :
    stepSecure st = trapSecure (noRetire { st with mcycle := st.mcycle + 1 }) CAUSE_LOAD_FAULT
      (readRegSecure st rs1 + imm.signExtend 64) := by
  have hV : ({ st with mcycle := st.mcycle + 1 } : SecureState).dataView =
      { st with mcycle := st.mcycle + 1, privMode := PRIV_U } := by
    unfold SecureState.dataView effectivePriv; dsimp only; rw [hM, hMprv, hMpp]; rfl
  have hR : ∀ n, n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 →
      pmpAllowRange ({ st with mcycle := st.mcycle + 1 } : SecureState).dataView
        (readRegSecure st rs1 + imm.signExtend 64) n PMP_R = false := fun n hn => by
    rw [hV]; exact secure_range_first (st := { st with mcycle := st.mcycle + 1, privMode := PRIV_U }) hPmp hn
  have hA : ∀ n, accessFaultAddr (pmpAllow ({ st with mcycle := st.mcycle + 1 } : SecureState).dataView · PMP_R)
      (readRegSecure st rs1 + imm.signExtend 64) (readRegSecure st rs1 + imm.signExtend 64) n =
      readRegSecure st rs1 + imm.signExtend 64 := fun n => accessFaultAddr_first _ _ _ _ (by rw [hV]; exact hPmp)
  have hB : loadByteSecure { st with mcycle := st.mcycle + 1 } (readRegSecure st rs1 + imm.signExtend 64) = none := by
    unfold loadByteSecure; rw [hR 1 (.inl rfl)]; rfl
  have hReg : readRegSecure { st with mcycle := st.mcycle + 1 } rs1 = readRegSecure st rs1 := rfl
  unfold stepSecure
  simp only [hRun, Bool.false_eq_true, ↓reduceIte, hFetch, Bool.not_true, hD]
  cases i with
  | lb _ _ _ | lbu _ _ _ => cases hL; simp only [hReg, hB]
  | lh _ _ _ | lhu _ _ _ => cases hL; simp only [hReg, hR 2 (by decide), hA, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | lw _ _ _ | lwu _ _ _ => cases hL; simp only [hReg, hR 4 (by decide), hA, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | ld _ _ _ => cases hL; simp only [hReg, hR 8 (by decide), hA, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | _ => cases hL

/-- `store_mprv_user` for `stepSecure`. -/
theorem secure_store_mprv_user {st : SecureState} {i : Instr} {rs1 rs2 : BitVec 5} {imm : BitVec 12} {n : Nat}
    (hRun : st.stopped = false) (hFetch : (pmpAllowRange st st.pc 4 PMP_X && inDramRange st.pc 4) = true)
    (hD : decode (readU32 st.mem st.pc) = i) (hS : storeOf i = some (rs1, rs2, imm, n))
    (hM : st.privMode = PRIV_M) (hMprv : st.mstatus.getLsbD 17 = true) (hMpp : st.mstatus.extractLsb' 11 2 = PRIV_U)
    (hPmp : pmpAllow { st with privMode := PRIV_U } (readRegSecure st rs1 + imm.signExtend 64) PMP_W = false) :
    stepSecure st = trapSecure (noRetire { st with mcycle := st.mcycle + 1 }) CAUSE_STORE_FAULT
      (readRegSecure st rs1 + imm.signExtend 64) := by
  have hV : ({ st with mcycle := st.mcycle + 1 } : SecureState).dataView =
      { st with mcycle := st.mcycle + 1, privMode := PRIV_U } := by
    unfold SecureState.dataView effectivePriv; dsimp only; rw [hM, hMprv, hMpp]; rfl
  have hR : ∀ n, n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 →
      pmpAllowRange ({ st with mcycle := st.mcycle + 1 } : SecureState).dataView
        (readRegSecure st rs1 + imm.signExtend 64) n PMP_W = false := fun n hn => by
    rw [hV]; exact secure_range_first (st := { st with mcycle := st.mcycle + 1, privMode := PRIV_U }) hPmp hn
  have hA : ∀ n, accessFaultAddr (pmpAllow ({ st with mcycle := st.mcycle + 1 } : SecureState).dataView · PMP_W)
      (readRegSecure st rs1 + imm.signExtend 64) (readRegSecure st rs1 + imm.signExtend 64) n =
      readRegSecure st rs1 + imm.signExtend 64 := fun n => accessFaultAddr_first _ _ _ _ (by rw [hV]; exact hPmp)
  have hB : ∀ b, storeByteSecure { st with mcycle := st.mcycle + 1 } (readRegSecure st rs1 + imm.signExtend 64) b = none := by
    intro b; unfold storeByteSecure; rw [hR 1 (.inl rfl)]; rfl
  have hReg : ∀ r, readRegSecure { st with mcycle := st.mcycle + 1 } r = readRegSecure st r := fun _ => rfl
  unfold stepSecure
  simp only [hRun, Bool.false_eq_true, ↓reduceIte, hFetch, Bool.not_true, hD]
  cases i with
  | sb _ _ _ => cases hS; simp only [hReg, hB]
  | sh _ _ _ => cases hS; simp only [hReg, hR 2 (by decide), hA, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | sw _ _ _ => cases hS; simp only [hReg, hR 4 (by decide), hA, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | sd _ _ _ => cases hS; simp only [hReg, hR 8 (by decide), hA, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | _ => cases hS

/-! ### `SUM` and `MXR`: the permissions of a page (DEV-ISA-007) -/

/-- U-mode reaches the pages with `U = 1`. S-mode reaches the pages with `U = 0`, and for loads and stores with
    `SUM = 1` the others too. M-mode does not use page tables. -/
def PageReachable (priv : BitVec 2) (sum : Bool) (pte : BitVec 64) : Prop :=
  (priv = PRIV_U ∧ pteU pte = true) ∨ (priv = PRIV_S ∧ (sum = true ∨ pteU pte = false))

private theorem reach_iff (priv : BitVec 2) (sum : Bool) (pte : BitVec 64) :
    (if priv == PRIV_U then pteU pte else if priv == PRIV_S then sum || !pteU pte else false) = true ↔
      PageReachable priv sum pte := by
  unfold PageReachable
  by_cases hU : priv = PRIV_U
  · subst hU; simp [PRIV_U, PRIV_S]
  · by_cases hS : priv = PRIV_S
    · subst hS; simp [PRIV_U, PRIV_S]
    · simp [hU, hS]

/-- A load may use a page exactly if the entry is valid and not reserved, the page is readable, or executable while
    `MXR = 1`, its `A` bit is set, and the mode reaches it. -/
theorem page_read_iff (priv : BitVec 2) (ms pte : BitVec 64) :
    pteAllowsHw priv ms pte .read = true ↔
      pteValid pte = true ∧ pteReservedRW pte = false ∧
      (pteR pte = true ∨ (ms.getLsbD 19 = true ∧ pteX pte = true)) ∧ pteA pte = true ∧
      PageReachable priv (ms.getLsbD 18) pte := by
  have hR : pteR (pte ||| PTE_R) = true := by
    unfold pteR
    rw [BitVec.and_or_distrib_right, BitVec.and_self]
    simp only [bne_iff_ne]
    intro h
    have := congrArg (·.getLsbD 1) h
    simp [PTE_R] at this
  have hK : ∀ m : BitVec 64, PTE_R &&& m = 0#64 → (pte ||| PTE_R) &&& m = pte &&& m := fun m hm => by
    rw [BitVec.and_or_distrib_right, hm, BitVec.or_zero]
  have hV : pteValid (pte ||| PTE_R) = pteValid pte := by unfold pteValid; rw [hK _ (by decide)]
  have hU : pteU (pte ||| PTE_R) = pteU pte := by unfold pteU; rw [hK _ (by decide)]
  rw [← reach_iff]
  unfold pteAllowsHw pteMxrRead pteAllowsAccess
  dsimp only
  rw [hV, hU, show pteReservedRW (pte ||| PTE_R) = false by unfold pteReservedRW; rw [hR]; rfl, hR]
  generalize (if priv == PRIV_U then pteU pte else if priv == PRIV_S then ms.getLsbD 18 || !pteU pte else false) = q
  generalize pteValid pte = v
  generalize pteReservedRW pte = r
  generalize pteR pte = a
  generalize pteX pte = x
  generalize pteA pte = b
  generalize ms.getLsbD 19 = m
  revert q v r a x b m; decide

/-- A store needs a writable page with its `A` and `D` bits set, whatever `MXR` is. -/
theorem page_write_iff (priv : BitVec 2) (ms pte : BitVec 64) :
    pteAllowsHw priv ms pte .write = true ↔
      pteValid pte = true ∧ pteR pte = true ∧ pteW pte = true ∧ pteA pte = true ∧ pteD pte = true ∧
      PageReachable priv (ms.getLsbD 18) pte := by
  rw [← reach_iff]
  unfold pteAllowsHw pteMxrRead pteAllowsAccess pteReservedRW
  dsimp only
  generalize (if priv == PRIV_U then pteU pte else if priv == PRIV_S then ms.getLsbD 18 || !pteU pte else false) = q
  generalize pteValid pte = v
  generalize pteR pte = a
  generalize pteW pte = w
  generalize pteA pte = b
  generalize pteD pte = d
  revert q v a w b d; decide

/-- A fetch needs an executable page with its `A` bit set, whatever `MXR` and `SUM` are: S-mode never executes from a
    page with `U = 1`. -/
theorem page_exec_iff (priv : BitVec 2) (ms pte : BitVec 64) :
    pteAllowsHw priv ms pte .exec = true ↔
      pteValid pte = true ∧ pteReservedRW pte = false ∧ pteX pte = true ∧ pteA pte = true ∧
      PageReachable priv false pte := by
  rw [← reach_iff]
  unfold pteAllowsHw pteMxrRead pteAllowsAccess
  dsimp only
  rw [Bool.false_or]
  generalize (if priv == PRIV_U then pteU pte else if priv == PRIV_S then !pteU pte else false) = q
  generalize pteValid pte = v
  generalize pteReservedRW pte = r
  generalize pteX pte = x
  generalize pteA pte = b
  revert q v r x b; decide

/-! ### `TVM`, `TW` and `TSR`: what S-mode may be denied (DEV-ISA-007) -/

/-- U-mode, or S-mode with the given bit of `mstatus` set. -/
def Denied (st : Stage3State) (bit : Nat) : Prop :=
  st.privMode = PRIV_U ∨ (st.privMode = PRIV_S ∧ st.mstatus.getLsbD bit = true)

/-- M-mode, or S-mode with the given bit of `mstatus` clear. -/
def Granted (st : Stage3State) (bit : Nat) : Prop :=
  st.privMode = PRIV_M ∨ (st.privMode = PRIV_S ∧ st.mstatus.getLsbD bit = false)

private theorem denied_flag {st : Stage3State} {bit : Nat} (h : Denied st bit) :
    (st.privMode == PRIV_U || (st.privMode == PRIV_S && st.mstatus.getLsbD bit)) = true := by
  rcases h with h | ⟨h, hb⟩
  · rw [h]; rfl
  · rw [h, hb]; rfl

private theorem granted_flag {st : Stage3State} {bit : Nat} (h : Granted st bit) :
    (st.privMode == PRIV_U || (st.privMode == PRIV_S && st.mstatus.getLsbD bit)) = false := by
  rcases h with h | ⟨h, hb⟩
  · rw [h]; rfl
  · rw [h, hb]; rfl

private theorem advance_wfi (st : Stage3State) : wfiIllegal (advance st).privMode (advance st).mstatus =
    (st.privMode == PRIV_U || (st.privMode == PRIV_S && st.mstatus.getLsbD 21)) := by rw [advance_eq]; rfl
private theorem advance_sfence (st : Stage3State) : sfenceIllegal (advance st).privMode (advance st).mstatus =
    (st.privMode == PRIV_U || (st.privMode == PRIV_S && st.mstatus.getLsbD 20)) := by rw [advance_eq]; rfl
private theorem advance_sret (st : Stage3State) : sretIllegal (advance st).privMode (advance st).mstatus =
    (st.privMode == PRIV_U || (st.privMode == PRIV_S && st.mstatus.getLsbD 22)) := by rw [advance_eq]; rfl

/-- `wfi` in U-mode, and in S-mode with `TW = 1` (bit 21), is an illegal instruction with its word in `mtval`. -/
theorem wfi_denied {st : Stage3State} (hF : Fetches st encWfi) (h : Denied st 21) :
    TrappedWith st (stepStage3 st) CAUSE_ILLEGAL_INSN (encWfi.zeroExtend 64) := by
  have hE : stepStage3 st = trap3 (advance st) CAUSE_ILLEGAL_INSN (encWfi.zeroExtend 64) :=
    (step_exec hF).trans (ite_eq_left ((advance_wfi st).trans (denied_flag h)))
  rw [hE]; exact trapped_advance _ _ _

/-- With `TW = 0` S-mode may execute it, as M-mode always may: the machine stops after it. -/
theorem wfi_granted {st : Stage3State} (hF : Fetches st encWfi) (h : Granted st 21) :
    stepStage3 st = { advance st with halted := true, pc := st.pc + 4#64 } :=
  (step_exec hF).trans (ite_eq_right (Bool.eq_false_iff.mp ((advance_wfi st).trans (granted_flag h))))

private theorem fields7 (f7 : BitVec 7) (rs2 rs1 : BitVec 5) (f3 : BitVec 3) (rd : BitVec 5) (opc : BitVec 7) :
    let w : BitVec 32 := f7 ++ rs2 ++ rs1 ++ f3 ++ rd ++ opc
    w.extractLsb' 0 7 = opc ∧ w.extractLsb' 7 5 = rd ∧ w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = rs1 ∧ w.extractLsb' 20 5 = rs2 ∧ w.extractLsb' 25 7 = f7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    repeat' split
    all_goals first
      | omega
      | (congr 1; done)
      | (congr 1; omega)

/-- `sfence.vma rs1, rs2` decodes to itself for all operands. -/
theorem decode_sfence (rs1 rs2 : BitVec 5) : decodeStage3 (encSfenceVma rs1 rs2) = .sfenceVma rs1 rs2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fields7 0b0001001#7 rs2 rs1 0b000#3 0#5 0b1110011#7
  unfold decodeStage3 encSfenceVma
  dsimp only
  rw [h1, h2, h3, h4, h5, h6]
  rfl

/-- `sfence.vma` in U-mode, and in S-mode with `TVM = 1` (bit 20), is an illegal instruction with its word in
    `mtval`, for all operands. -/
theorem sfence_denied {st : Stage3State} {rs1 rs2 : BitVec 5} (hF : Fetches st (encSfenceVma rs1 rs2))
    (h : Denied st 20) :
    TrappedWith st (stepStage3 st) CAUSE_ILLEGAL_INSN ((encSfenceVma rs1 rs2).zeroExtend 64) := by
  have hE : stepStage3 st = trap3 (advance st) CAUSE_ILLEGAL_INSN ((encSfenceVma rs1 rs2).zeroExtend 64) := by
    rw [step_exec hF, decode_sfence]
    exact ite_eq_left ((advance_sfence st).trans (denied_flag h))
  rw [hE]; exact trapped_advance _ _ _

/-- With `TVM = 0` S-mode may execute it, as M-mode always may. It has no effect besides, because the model walks the
    page tables in memory for every access. -/
theorem sfence_granted {st : Stage3State} {rs1 rs2 : BitVec 5} (hF : Fetches st (encSfenceVma rs1 rs2))
    (h : Granted st 20) : stepStage3 st = { advance st with pc := st.pc + 4#64 } := by
  rw [step_exec hF, decode_sfence]
  exact ite_eq_right (Bool.eq_false_iff.mp ((advance_sfence st).trans (granted_flag h)))

/-- `sret` in U-mode, and in S-mode with `TSR = 1` (bit 22), is an illegal instruction with its word in `mtval`. -/
theorem sret_denied {st : Stage3State} (hF : Fetches st encSret) (h : Denied st 22) :
    TrappedWith st (stepStage3 st) CAUSE_ILLEGAL_INSN (encSret.zeroExtend 64) := by
  have hE : stepStage3 st = trap3 (advance st) CAUSE_ILLEGAL_INSN (encSret.zeroExtend 64) :=
    (step_exec hF).trans (ite_eq_left ((advance_sret st).trans (denied_flag h)))
  rw [hE]; exact trapped_advance _ _ _

/-- A CSR instruction whose mode is below `csrPriv` is an illegal instruction. -/
private theorem csr_refused {st : Stage3State} {w : BitVec 32} {i : Instr} {csr : BitVec 12} (hF : Fetches st w)
    (hD : decodeStage3 w = .base i) (hI : csrAccessed i = some csr) (hP : st.privMode < csrPriv st.mstatus csr) :
    TrappedWith st (stepStage3 st) CAUSE_ILLEGAL_INSN (w.zeroExtend 64) := by
  have hP' : (advance st).privMode < csrPriv (advance st).mstatus csr := by rw [advance_eq]; exact hP
  have hE : stepStage3 st = trap3 (advance st) CAUSE_ILLEGAL_INSN (w.zeroExtend 64) := by
    rw [step_exec hF, hD]
    cases i with
    | csrrw _ _ _ | csrrs _ _ _ | csrrc _ _ _ | csrrwi _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
      cases hI
      simp only [s3ExecBody, hP', decide_true, Bool.true_or, ↓reduceIte]
    | _ => cases hI
  rw [hE]; exact trapped_advance _ _ _

/-- Each of the six CSR instructions on `satp` in U-mode, and in S-mode with `TVM = 1` (bit 20), is an illegal
    instruction with its word in `mtval`. This holds for reads too. -/
theorem satp_denied {st : Stage3State} {w : BitVec 32} {i : Instr} (hF : Fetches st w)
    (hD : decodeStage3 w = .base i) (hI : csrAccessed i = some CSR_SATP) (h : Denied st 20) :
    TrappedWith st (stepStage3 st) CAUSE_ILLEGAL_INSN (w.zeroExtend 64) := by
  refine csr_refused hF hD hI ?_
  rcases h with h | ⟨h, hb⟩
  · rw [h]; unfold csrPriv; split <;> decide
  · rw [h]; unfold csrPriv; rw [hb]; decide

/-- What a CSR instruction reads and writes when it is not refused. `new` is the value that it writes, `none` if it
    only reads (`csrrs`, `csrrc`, `csrrsi` and `csrrci` with the operand field 0). -/
def csrEffect (st : Stage3State) : Instr → Option (BitVec 5 × BitVec 12 × Option (BitVec 64))
  | .csrrw rd rs1 csr => some (rd, csr, some (readReg3 st rs1))
  | .csrrs rd rs1 csr => some (rd, csr, if rs1 != 0#5 then some (readCsr3 st csr ||| readReg3 st rs1) else none)
  | .csrrc rd rs1 csr => some (rd, csr, if rs1 != 0#5 then some (readCsr3 st csr &&& ~~~readReg3 st rs1) else none)
  | .csrrwi rd z csr => some (rd, csr, some (z.zeroExtend 64))
  | .csrrsi rd z csr => some (rd, csr, if z != 0#5 then some (readCsr3 st csr ||| z.zeroExtend 64) else none)
  | .csrrci rd z csr => some (rd, csr, if z != 0#5 then some (readCsr3 st csr &&& ~~~z.zeroExtend 64) else none)
  | _ => none

/-- The state after a CSR instruction that is not refused: `rd` has the old value, the CSR the new one. -/
def csrDone (st : Stage3State) (rd : BitVec 5) (csr : BitVec 12) (new : Option (BitVec 64)) : Stage3State :=
  let t := writeReg3 (advance st) rd (readCsr3 (advance st) csr)
  { (match new with | some v => writeCsr3 t csr v | none => t) with pc := st.pc + 4#64 }

/-- A CSR instruction works if the CSR exists, the mode may access it, and the instruction does not write a read-only
    CSR. -/
theorem csr_step {st : Stage3State} {w : BitVec 32} {i : Instr} {rd : BitVec 5} {csr : BitVec 12}
    {new : Option (BitVec 64)} (hF : Fetches st w) (hD : decodeStage3 w = .base i)
    (hI : csrEffect (advance st) i = some (rd, csr, new)) (hE : csrExists csr = true)
    (hP : ¬st.privMode < csrPriv st.mstatus csr) (hW : csrReadOnly csr = false ∨ new = none) :
    stepStage3 st = csrDone st rd csr new := by
  have hP' : ¬(advance st).privMode < csrPriv (advance st).mstatus csr := by rw [advance_eq]; exact hP
  rw [step_exec hF, hD]
  cases i with
  | csrrw _ rs1 _ =>
    cases hI
    have hR := hW.resolve_right (by simp)
    simp only [s3ExecBody, hP', decide_false, hR, hE, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rfl
  | csrrwi _ z _ =>
    cases hI
    have hR := hW.resolve_right (by simp)
    simp only [s3ExecBody, hP', decide_false, hR, hE, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rfl
  | csrrs _ z _ | csrrc _ z _ | csrrsi _ z _ | csrrci _ z _ =>
    cases hI
    cases hz : z != 0#5
    · simp only [s3ExecBody, hP', decide_false, hz, hE, Bool.false_and, Bool.not_true, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte]
      rfl
    · have hR := hW.resolve_right (by simp [hz])
      simp only [s3ExecBody, hP', decide_false, hz, hE, hR, Bool.and_false, Bool.not_true, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
      rfl
  | _ => cases hI

/-- With `TVM = 0` S-mode may read and write `satp`, as M-mode always may. -/
theorem satp_granted {st : Stage3State} {w : BitVec 32} {i : Instr} {rd : BitVec 5} {new : Option (BitVec 64)}
    (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hI : csrEffect (advance st) i = some (rd, CSR_SATP, new))
    (h : Granted st 20) : stepStage3 st = csrDone st rd CSR_SATP new := by
  refine csr_step hF hD hI (by decide) ?_ (.inl (by decide))
  rcases h with h | ⟨h, hb⟩
  · rw [h]; unfold csrPriv; split <;> decide
  · rw [h]; unfold csrPriv; rw [hb]; decide

/-! ### CSRs that keep a value and CSRs that are constant 0 (DEV-ISA-008) -/

/-- `mscratch` keeps every value that is written to it. -/
theorem mscratch_read_back (st : Stage3State) (v : BitVec 64) :
    readCsr3 (writeCsr3 st CSR_MSCRATCH v) CSR_MSCRATCH = v := rfl

/-- `menvcfg` and `senvcfg` keep exactly bit 0 (`FIOM`); the other bits read 0. -/
theorem envcfg_read_back (st : Stage3State) (v : BitVec 64) :
    readCsr3 (writeCsr3 st CSR_MENVCFG v) CSR_MENVCFG = v &&& 1#64 ∧
    readCsr3 (writeCsr3 st CSR_SENVCFG v) CSR_SENVCFG = v &&& 1#64 := ⟨rfl, rfl⟩

private theorem mmode_allowed (ms : BitVec 64) (csr : BitVec 12) : ¬PRIV_M < csrPriv ms csr := by
  generalize csrPriv ms csr = p
  revert p; decide

private theorem read_rd (x : Stage3State) (rd : BitVec 5) (v p : BitVec 64) (h : rd ≠ 0#5) :
    readReg3 { writeReg3 x rd v with pc := p } rd = v := by
  have h0 : (rd == 0#5) = false := beq_false_of_ne h
  unfold readReg3 writeReg3
  simp only [h0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]

private theorem ite_keeps {α : Type _} {f : Stage3State → α} {c : Prop} [Decidable c] {a b : Stage3State} {r : α}
    (ha : f a = r) (hb : f b = r) : f (if c then a else b) = r := by
  split
  · exact ha
  · exact hb

private theorem writeCsr3_keeps {α : Type _} (f : Stage3State → α) (st : Stage3State) (csr : BitVec 12) (v : BitVec 64)
    (h : ∀ c0 a0 a1 a2 a3 a4 a5 a6 a7 ms tv ep ca tl sa x, f { st with
      pmpcfg0 := c0, pmpaddr0 := a0, pmpaddr1 := a1, pmpaddr2 := a2, pmpaddr3 := a3, pmpaddr4 := a4, pmpaddr5 := a5,
      pmpaddr6 := a6, pmpaddr7 := a7, mstatus := ms, mtvec := tv, mepc := ep, mcause := ca, mtval := tl, satp := sa,
      aux := x } = f st) : f (writeCsr3 st csr v) = f st := by
  unfold writeCsr3
  repeat' (first | exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | refine ite_keeps ?_ ?_)

private theorem writeCsr3_regs (st : Stage3State) (csr : BitVec 12) (v : BitVec 64) :
    (writeCsr3 st csr v).regs = st.regs :=
  writeCsr3_keeps (·.regs) st csr v fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

/-- `csrrw rd, mscratch, rs1` in M-mode gives the old value to `rd` and stores `rs1`. -/
theorem mscratch_swap {st : Stage3State} {w : BitVec 32} {rd rs1 : BitVec 5} (hF : Fetches st w)
    (hD : decodeStage3 w = .base (.csrrw rd rs1 CSR_MSCRATCH)) (hM : st.privMode = PRIV_M) :
    readCsr3 (stepStage3 st) CSR_MSCRATCH = readReg3 st rs1 ∧
    (rd ≠ 0#5 → readReg3 (stepStage3 st) rd = readCsr3 st CSR_MSCRATCH) := by
  have hO : readCsr3 (advance st) CSR_MSCRATCH = readCsr3 st CSR_MSCRATCH := by rw [advance_eq]; rfl
  have h := csr_step hF hD rfl (by decide) (by rw [hM]; exact mmode_allowed _ _) (.inl (by decide))
  unfold csrDone at h
  rw [hO, advance_reg] at h
  rw [h]
  generalize advance st = x
  generalize readReg3 st rs1 = v
  generalize readCsr3 st CSR_MSCRATCH = o
  refine ⟨rfl, fun hr => (congrFun (congrArg (fun r => readReg3 { x with regs := r }) ?_) rd).trans (read_rd x rd o x.pc hr)⟩
  exact writeCsr3_regs _ _ _

/-- The CSRs that hold a value: `mstatus`, `misa`, `menvcfg`, `mtvec`, `mscratch`, `mepc`, `mcause`, `mtval`,
    `pmpcfg0`, `pmpaddr0` to `pmpaddr7`, `satp`, `mcycle`, `minstret`, `sstatus`, `stvec`, `senvcfg`, `sscratch`,
    `sepc`, `scause` and `stval`. -/
def csrsWithValue : List (BitVec 12) :=
  [CSR_MSTATUS, CSR_MISA, CSR_MENVCFG, CSR_MTVEC, CSR_MSCRATCH, CSR_MEPC, CSR_MCAUSE, CSR_MTVAL,
   CSR_PMPCFG0, CSR_PMPADDR0, CSR_PMPADDR1, CSR_PMPADDR2, CSR_PMPADDR3, CSR_PMPADDR4, CSR_PMPADDR5, CSR_PMPADDR6,
   CSR_PMPADDR7, CSR_SATP, CSR_MCYCLE, CSR_MINSTRET, CSR_SSTATUS, CSR_STVEC, CSR_SENVCFG, CSR_SSCRATCH, CSR_SEPC,
   CSR_SCAUSE, CSR_STVAL]

/-- The CSRs that are constant 0: `medeleg`, `mideleg`, `mie`, `mcounteren`, `mip`, `pmpcfg2`, `sie`, `scounteren`,
    `sip`, `mcountinhibit`, `mvendorid`, `marchid`, `mimpid`, `mhartid`, `mconfigptr`, `pmpaddr8` to `pmpaddr15`,
    `mhpmcounter3` to `mhpmcounter31` and `mhpmevent3` to `mhpmevent31`. -/
def csrsZero : List (BitVec 12) :=
  [0x302#12, 0x303#12, 0x304#12, 0x306#12, 0x344#12, 0x3A2#12, 0x104#12, 0x106#12, 0x144#12, 0x320#12,
   0xF11#12, 0xF12#12, 0xF13#12, 0xF14#12, 0xF15#12] ++
  (List.range 8).map (fun i => 0x3B8#12 + BitVec.ofNat 12 i) ++
  (List.range 29).map (fun i => 0xB03#12 + BitVec.ofNat 12 i) ++
  (List.range 29).map (fun i => 0x323#12 + BitVec.ofNat 12 i)

/-- The CSRs that exist are those of the two lists. -/
theorem csrExists_iff (csr : BitVec 12) : csrExists csr = true ↔ csr ∈ csrsWithValue ∨ csr ∈ csrsZero := by
  have h1 : ∀ c : BitVec 12, csrExists c = true → (csrsWithValue.contains c || csrsZero.contains c) = true := by
    decide +kernel
  have h2 : csrsWithValue.all csrExists = true := by decide +kernel
  have h3 : csrsZero.all csrExists = true := by decide +kernel
  constructor
  · intro h
    have h' := h1 csr h
    rw [Bool.or_eq_true] at h'
    exact h'.imp List.contains_iff_mem.mp List.contains_iff_mem.mp
  · rintro (h | h)
    · exact List.all_eq_true.mp h2 csr h
    · exact List.all_eq_true.mp h3 csr h

/-- The two lists have no CSR in common. Their lengths are 27 and 81. -/
theorem csrs_disjoint : csrsZero.all (fun csr => !csrsWithValue.contains csr) = true ∧
    csrsWithValue.length = 27 ∧ csrsZero.length = 81 := by decide +kernel

/-- A CSR of the second list reads 0 in every state, and a write to it changes nothing. An access to it is legal if
    the mode allows it (`csr_step`). -/
theorem zero_csr (st : Stage3State) (csr : BitVec 12) (h : csr ∈ csrsZero) (v : BitVec 64) :
    readCsr3 st csr = 0#64 ∧ writeCsr3 st csr v = st := by
  have hn := List.all_eq_true.mp csrs_disjoint.1 csr h
  simp only [Bool.not_eq_true', csrsWithValue, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff] at hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24,
    h25, h26, h27⟩ := hn
  constructor
  · unfold readCsr3 readAux
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
      h24, h25, h26, h27, Bool.false_eq_true, ↓reduceIte]
  · unfold writeCsr3 writeAux
    simp only [h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23,
      h24, h25, h26, h27, Bool.false_eq_true, ↓reduceIte]

/-! ### The M extension (DEV-ISA-013) -/

private def mFunct3 : MulDivOp → BitVec 3
  | .mulh => 0b001#3 | .mulhsu => 0b010#3 | .div => 0b100#3 | .rem => 0b110#3
  | .mulw => 0b000#3 | .divw => 0b100#3 | .divuw => 0b101#3 | .remw => 0b110#3 | .remuw => 0b111#3

private def mOpcode : MulDivOp → BitVec 7
  | .mulh | .mulhsu | .div | .rem => 0b0110011#7
  | .mulw | .divw | .divuw | .remw | .remuw => 0b0111011#7

/-- The word of each of the nine instructions decodes to it, for all registers. `mul`, `mulhu`, `divu` and `remu`
    have constructors of their own. -/
theorem decode_mulDiv (op : MulDivOp) (rd rs1 rs2 : BitVec 5) :
    decodeStage3 (encMulDiv op rd rs1 rs2) = .mulDiv op rd rs1 rs2 := by
  have hE : encMulDiv op rd rs1 rs2 = 0b0000001#7 ++ rs2 ++ rs1 ++ mFunct3 op ++ rd ++ mOpcode op := by
    cases op <;> rfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fields7 0b0000001#7 rs2 rs1 (mFunct3 op) rd (mOpcode op)
  have hS : ((0b0000001#7 ++ rs2 ++ rs1 ++ mFunct3 op ++ rd ++ mOpcode op : BitVec 32) == encSret) = false := by
    refine beq_false_of_ne fun h => ?_
    rw [h] at h1
    cases op <;> exact absurd h1 (by decide)
  rw [hE]
  unfold decodeStage3
  dsimp only
  rw [h1, h2, h3, h4, h5, h6, hS]
  cases op <;> rfl

/-- The step writes `eval` of the two operands to `rd` and goes to the next instruction. -/
theorem mulDiv_step {st : Stage3State} {op : MulDivOp} {rd rs1 rs2 : BitVec 5}
    (hF : Fetches st (encMulDiv op rd rs1 rs2)) :
    stepStage3 st =
      { writeReg3 (advance st) rd (op.eval (readReg3 st rs1) (readReg3 st rs2)) with pc := st.pc + 4#64 } := by
  rw [step_exec hF, decode_mulDiv, ← advance_reg st rs1, ← advance_reg st rs2]; rfl

/-- What the Unprivileged ISA says, in terms of integers: `toInt` is the value as a signed number, `toNat` as an
    unsigned one, `/` on `Int` with a positive divisor rounds down, `tdiv` rounds towards zero and `tmod` is the
    remainder that belongs to it (its sign is that of the dividend). `ofInt` keeps the low bits, so the overflow of
    `div` needs no case of its own. -/
def mulDivSpec (op : MulDivOp) (a b : BitVec 64) : BitVec 64 :=
  let a32 : BitVec 32 := a.setWidth 32
  let b32 : BitVec 32 := b.setWidth 32
  match op with
  | .mulh   => .ofInt 64 (a.toInt * b.toInt / 2 ^ 64)
  | .mulhsu => .ofInt 64 (a.toInt * (b.toNat : Int) / 2 ^ 64)
  | .div    => if b.toNat = 0 then .ofInt 64 (-1) else .ofInt 64 (a.toInt.tdiv b.toInt)
  | .rem    => if b.toNat = 0 then a else .ofInt 64 (a.toInt.tmod b.toInt)
  | .mulw   => .ofInt 64 (BitVec.ofInt 32 (a32.toInt * b32.toInt)).toInt
  | .divw   => .ofInt 64 (if b32.toNat = 0 then BitVec.ofInt 32 (-1) else .ofInt 32 (a32.toInt.tdiv b32.toInt)).toInt
  | .divuw  => .ofInt 64 (if b32.toNat = 0 then BitVec.ofInt 32 (-1) else .ofNat 32 (a32.toNat / b32.toNat)).toInt
  | .remw   => .ofInt 64 (if b32.toNat = 0 then a32 else .ofInt 32 (a32.toInt.tmod b32.toInt)).toInt
  | .remuw  => .ofInt 64 (if b32.toNat = 0 then a32 else .ofNat 32 (a32.toNat % b32.toNat)).toInt

private theorem hi_eq (x : BitVec 128) : x.extractLsb' 64 64 = BitVec.ofInt 64 (x.toInt / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  split <;> omega

private theorem sext_eq (x : BitVec 32) : x.signExtend 64 = BitVec.ofInt 64 x.toInt := rfl

private theorem toInt_range (a : BitVec 64) : -2 ^ 63 ≤ a.toInt ∧ a.toInt < 2 ^ 63 := by
  have h := a.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

private theorem mul_range {x y : Int} (hx : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) (hy : -2 ^ 64 < y ∧ y < 2 ^ 64) :
    -2 ^ 127 ≤ x * y ∧ x * y < 2 ^ 127 := by
  have h1 : (x * y).natAbs ≤ 2 ^ 63 * (2 ^ 64 - 1) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

private theorem sdiv_spec {n : Nat} (a b : BitVec n) : BitVec.sdiv a b = BitVec.ofInt n (a.toInt.tdiv b.toInt) :=
  BitVec.eq_of_toInt_eq (by rw [BitVec.toInt_sdiv, BitVec.toInt_ofInt])

private theorem srem_spec {n : Nat} (a b : BitVec n) : BitVec.srem a b = BitVec.ofInt n (a.toInt.tmod b.toInt) :=
  (BitVec.ofInt_toInt (x := BitVec.srem a b)).symm.trans (by rw [BitVec.toInt_srem])

private theorem low_eq (x : BitVec 64) : x.extractLsb' 0 32 = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]; rfl

private theorem zero_iff {n : Nat} (b : BitVec n) : (b == 0#n) = decide (b.toNat = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

/-- `eval` is what the specification says, for all operands. -/
theorem eval_eq_spec (op : MulDivOp) (a b : BitVec 64) : op.eval a b = mulDivSpec op a b := by
  cases op <;> dsimp only [MulDivOp.eval, mulDivSpec]
  case mulh =>
    have hm := mul_range (toInt_range a) (y := b.toInt) (by have := toInt_range b; omega)
    rw [hi_eq, BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega),
      Int.bmod_eq_of_le (by omega) (by omega)]
  case mulhsu =>
    have hb : (b.zeroExtend 128).toInt = (b.toNat : Int) := by
      have := b.isLt
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
    have hm := mul_range (toInt_range a) (y := (b.toNat : Int)) (by have := b.isLt; omega)
    rw [hi_eq, BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega), hb, Int.bmod_eq_of_le (by omega) (by omega)]
  case div =>
    rw [zero_iff b]
    by_cases hb : b.toNat = 0
    · simp only [hb, decide_true, ↓reduceIte]; rfl
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      split
      · next h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, h.2]; decide
      · exact sdiv_spec a b
  case rem =>
    rw [zero_iff b]
    by_cases hb : b.toNat = 0
    · simp only [hb, decide_true, ↓reduceIte]
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      split
      · next h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, h.2]; decide
      · exact srem_spec a b
  case mulw =>
    rw [low_eq, low_eq, sext_eq, ← BitVec.ofInt_toInt (x := a.setWidth 32 * b.setWidth 32), BitVec.toInt_mul]
    congr 2
    exact BitVec.eq_of_toInt_eq (by rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt, Int.bmod_bmod])
  case divw =>
    rw [low_eq, low_eq, sext_eq, zero_iff (b.setWidth 32)]
    congr 2
    by_cases hb : (b.setWidth 32).toNat = 0
    · simp only [hb, decide_true, ↓reduceIte]; rfl
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      split
      · next h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, h.2]; decide
      · exact sdiv_spec _ _
  case divuw =>
    rw [low_eq, low_eq, sext_eq, zero_iff (b.setWidth 32)]
    congr 2
    by_cases hb : (b.setWidth 32).toNat = 0
    · simp only [hb, decide_true, ↓reduceIte]; rfl
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
  case remw =>
    rw [low_eq, low_eq, sext_eq, zero_iff (b.setWidth 32)]
    congr 2
    by_cases hb : (b.setWidth 32).toNat = 0
    · simp only [hb, decide_true, ↓reduceIte]
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      split
      · next h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, h.2]; decide
      · exact srem_spec _ _
  case remuw =>
    rw [low_eq, low_eq, sext_eq, zero_iff (b.setWidth 32)]
    congr 2
    by_cases hb : (b.setWidth 32).toNat = 0
    · simp only [hb, decide_true, ↓reduceIte]
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]


/-- Division by zero and overflow, as in the table of the specification: the quotient by 0 has all bits set and the
    remainder is the dividend; the smallest number divided by `-1` is itself, with remainder 0. The word forms do the
    same with the low halves and sign-extend. -/
theorem div_corner_cases (a b : BitVec 64) :
    MulDivOp.div.eval a 0#64 = -1#64 ∧ MulDivOp.rem.eval a 0#64 = a ∧
    MulDivOp.div.eval (.intMin 64) (-1#64) = .intMin 64 ∧ MulDivOp.rem.eval (.intMin 64) (-1#64) = 0#64 ∧
    (b.extractLsb' 0 32 = 0#32 →
      MulDivOp.divw.eval a b = -1#64 ∧ MulDivOp.divuw.eval a b = -1#64 ∧
      MulDivOp.remw.eval a b = (a.extractLsb' 0 32).signExtend 64 ∧
      MulDivOp.remuw.eval a b = (a.extractLsb' 0 32).signExtend 64) ∧
    (a.extractLsb' 0 32 = .intMin 32 → b.extractLsb' 0 32 = -1#32 →
      MulDivOp.divw.eval a b = (BitVec.intMin 32).signExtend 64 ∧ MulDivOp.remw.eval a b = 0#64) := by
  refine ⟨rfl, rfl, by decide, by decide, fun h => ?_, fun ha hb => ?_⟩
  · dsimp only [MulDivOp.eval]; rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩
  · dsimp only [MulDivOp.eval]; rw [ha, hb]; exact ⟨by decide, by decide⟩

-- Rounding is towards zero and the remainder has the sign of the dividend; the words are those of the GNU assembler.
example : MulDivOp.div.eval (-7#64) 2#64 = -3#64 ∧ MulDivOp.rem.eval (-7#64) 2#64 = -1#64 := by decide
example : MulDivOp.mulhsu.eval (-1#64) (-1#64) = -1#64 ∧ MulDivOp.mulh.eval (-1#64) (-1#64) = 0#64 := by decide
example : encMulDiv .mulh 10#5 11#5 12#5 = 0x02c59533#32 ∧ encMulDiv .remuw 10#5 11#5 12#5 = 0x02c5f53b#32 := by decide

/-! ### `sret` and `sstatus` (DEV-ISA-014) -/

private theorem sret_bits (m : BitVec 64) (i : Nat) : (mstatusSret m).getLsbD i =
    if i = 1 then m.getLsbD 5 else if i = 5 then true else if i = 8 ∨ i = 17 then false else m.getLsbD i := by
  by_cases hi : i < 64
  · have hm : ∀ i < 64, (~~~0x20122#64).getLsbD i = !(i == 1 || i == 5 || i == 8 || i == 17) ∧
        (0x20#64).getLsbD i = (i == 5) ∧ (0x20#64).getLsbD (4 + i) = (i == 1) := by decide
    obtain ⟨m1, m2, m3⟩ := hm i hi
    unfold mstatusSret
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, m1, m2, m3]
    by_cases h1 : i = 1
    · subst h1; simp
    · by_cases h5 : i = 5
      · subst h5; simp
      · by_cases h8 : i = 8
        · subst h8; simp
        · by_cases h17 : i = 17
          · subst h17; simp
          · rw [ite_eq_right h1, ite_eq_right h5, ite_eq_right (not_or.mpr ⟨h8, h17⟩), beq_false_of_ne h1,
              beq_false_of_ne h5, beq_false_of_ne h8, beq_false_of_ne h17]
            simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), BitVec.getLsbD_of_ge _ _ (by omega),
      BitVec.getLsbD_of_ge _ _ (by omega)]

/-- `sret` in M-mode, and in S-mode with `TSR = 0`: the mode becomes the one in `SPP`, the machine goes on at `sepc`,
    `SIE = SPIE`, `SPIE = 1`, `SPP = 0` and `MPRV = 0`. The other bits of `mstatus`, the registers and the memory are
    as before. A write to `sepc` clears its two low bits (`supervisor_read_back`), so the mask changes nothing. -/
theorem sret_granted {st : Stage3State} (hF : Fetches st encSret) (h : Granted st 22) :
    let t := stepStage3 st
    t.privMode = (if st.mstatus.getLsbD 8 then PRIV_S else PRIV_U) ∧
    t.pc = st.aux.sepc &&& ~~~3#64 ∧
    t.mstatus.getLsbD 1 = st.mstatus.getLsbD 5 ∧ t.mstatus.getLsbD 5 = true ∧
    t.mstatus.getLsbD 8 = false ∧ t.mstatus.getLsbD 17 = false ∧
    (∀ i, i ∉ [1, 5, 8, 17] → t.mstatus.getLsbD i = st.mstatus.getLsbD i) ∧
    t.regs = st.regs ∧ t.mem = st.mem := by
  have hE : stepStage3 st = { advance st with
      privMode := if (advance st).mstatus.getLsbD 8 then PRIV_S else PRIV_U,
      mstatus := mstatusSret (advance st).mstatus, pc := legalEpc (advance st).aux.sepc } :=
    (step_exec hF).trans (ite_eq_right (Bool.eq_false_iff.mp ((advance_sret st).trans (granted_flag h))))
  intro t
  have ht : t = _ := hE
  rw [advance_eq] at ht
  rw [ht]
  dsimp only
  have hb := sret_bits st.mstatus
  refine ⟨rfl, rfl, hb 1, hb 5, hb 8, hb 17, fun i hi => ?_, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
  rw [hb i, ite_eq_right hi.1, ite_eq_right hi.2.1, ite_eq_right (not_or.mpr hi.2.2)]

/-- `sstatus` shows ten bits of `mstatus` and nothing else: SIE, SPIE, SPP, FS, XS, SUM, MXR and UXL. -/
theorem sstatus_read (st : Stage3State) (i : Nat) :
    (readCsr3 st CSR_SSTATUS).getLsbD i =
      (st.mstatus.getLsbD i && [1, 5, 8, 13, 14, 15, 16, 18, 19, 33].contains i) := by
  rw [show readCsr3 st CSR_SSTATUS = st.mstatus &&& SSTATUS_MASK from rfl, BitVec.getLsbD_and]
  by_cases hi : i < 64
  · have hm : ∀ i < 64, SSTATUS_MASK.getLsbD i = [1, 5, 8, 13, 14, 15, 16, 18, 19, 33].contains i := by decide
    rw [hm i hi]
  · rw [BitVec.getLsbD_of_ge _ i (by omega)]; rfl

/-- A write to `sstatus` changes SIE, SPIE, SPP, SUM and MXR of `mstatus` and nothing else in the machine. The
    premise says that `MPP` holds a mode, which is so in every state that the machine reaches (`runStage3_csrLegal`). -/
theorem sstatus_write (st : Stage3State) (v : BitVec 64) (hMpp : st.mstatus.extractLsb' 11 2 ≠ 2#2) :
    writeCsr3 st CSR_SSTATUS v = { st with mstatus := (writeCsr3 st CSR_SSTATUS v).mstatus } ∧
    ∀ i, (writeCsr3 st CSR_SSTATUS v).mstatus.getLsbD i =
      if i ∈ [1, 5, 8, 18, 19] then v.getLsbD i else st.mstatus.getLsbD i := by
  refine ⟨rfl, fun i => ?_⟩
  rw [show (writeCsr3 st CSR_SSTATUS v).mstatus =
    legalMstatus st.mstatus ((st.mstatus &&& ~~~SSTATUS_MASK) ||| (v &&& SSTATUS_MASK)) from rfl]
  generalize st.mstatus = m at hMpp ⊢
  have hb : ∀ j < 64, ((m &&& ~~~MSTATUS_FIELDS) |||
      (((m &&& ~~~SSTATUS_MASK) ||| (v &&& SSTATUS_MASK)) &&& MSTATUS_FIELDS)).getLsbD j =
      if j ∈ [1, 5, 8, 18, 19] then v.getLsbD j else m.getLsbD j := by
    intro j hj
    have hm : ∀ j < 64, (MSTATUS_FIELDS.getLsbD j && SSTATUS_MASK.getLsbD j) = decide (j ∈ [1, 5, 8, 18, 19]) := by
      decide
    have hm := hm j hj
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hj, decide_true, Bool.true_and]
    by_cases hin : j ∈ [1, 5, 8, 18, 19]
    · rw [ite_eq_left hin]
      rw [decide_eq_true hin, Bool.and_eq_true] at hm
      rw [hm.1, hm.2]; simp
    · rw [ite_eq_right hin]
      rw [decide_eq_false hin] at hm
      generalize MSTATUS_FIELDS.getLsbD j = a at hm ⊢
      generalize SSTATUS_MASK.getLsbD j = b at hm ⊢
      generalize m.getLsbD j = c
      generalize v.getLsbD j = d
      revert a b c d; decide
  have hP : ((m &&& ~~~MSTATUS_FIELDS) |||
      (((m &&& ~~~SSTATUS_MASK) ||| (v &&& SSTATUS_MASK)) &&& MSTATUS_FIELDS)).extractLsb' 11 2 =
      m.extractLsb' 11 2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', hb _ (by omega), ite_eq_right]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  unfold legalMstatus
  dsimp only
  rw [hP, beq_false_of_ne hMpp]
  by_cases hi : i < 64
  · exact hb i hi
  · rw [BitVec.getLsbD_of_ge _ i (by omega), BitVec.getLsbD_of_ge _ i (by omega), BitVec.getLsbD_of_ge _ i (by omega)]
    split <;> rfl

/-- `sscratch`, `scause` and `stval` keep every value, `sepc` keeps multiples of 4, and `stvec` keeps an address and
    the mode 0 or 1. -/
theorem supervisor_read_back (st : Stage3State) (v : BitVec 64) :
    readCsr3 (writeCsr3 st CSR_SSCRATCH v) CSR_SSCRATCH = v ∧
    readCsr3 (writeCsr3 st CSR_SCAUSE v) CSR_SCAUSE = v ∧
    readCsr3 (writeCsr3 st CSR_STVAL v) CSR_STVAL = v ∧
    readCsr3 (writeCsr3 st CSR_SEPC v) CSR_SEPC = v &&& ~~~3#64 ∧
    (v.getLsbD 1 = false → readCsr3 (writeCsr3 st CSR_STVEC v) CSR_STVEC = v) := by
  refine ⟨rfl, rfl, rfl, rfl, fun h => ?_⟩
  rw [show readCsr3 (writeCsr3 st CSR_STVEC v) CSR_STVEC = legalTvec st.aux.stvec v from rfl, legalTvec, h]; rfl

/-! ### `mcycle` and `minstret` (DEV-ISA-018) -/

/-- What an instruction that executes in state `st` reads from `csr`. -/
def seen (st : Stage3State) (csr : BitVec 12) : BitVec 64 := readCsr3 (advance st) csr

private theorem seen_mcycle (st : Stage3State) :
    seen st CSR_MCYCLE = BitVec.ofNat 64 (st.mcycle + 1) + st.aux.cycleOff := by
  unfold seen; rw [advance_eq]; rfl

private theorem seen_minstret (st : Stage3State) :
    seen st CSR_MINSTRET = BitVec.ofNat 64 (st.mcycle + 1) + st.aux.instretOff := by
  unfold seen; rw [advance_eq]; rfl

private theorem ofNat_succ (n : Nat) : BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 := by
  rw [BitVec.ofNat_add]

private theorem trap3_mcycle (st : Stage3State) (c v : BitVec 64) : (trap3 st c v).mcycle = st.mcycle :=
  ite_keeps (f := (·.mcycle)) rfl rfl

private theorem writeReg3_mcycle (st : Stage3State) (r : BitVec 5) (v : BitVec 64) :
    (writeReg3 st r v).mcycle = st.mcycle := ite_keeps (f := (·.mcycle)) rfl rfl

private theorem writeCsr3_mcycle (st : Stage3State) (csr : BitVec 12) (v : BitVec 64) :
    (writeCsr3 st csr v).mcycle = st.mcycle :=
  writeCsr3_keeps (·.mcycle) st csr v fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

private theorem doLoad3_mcycle (st : Stage3State) (pc va : BitVec 64) (rd : BitVec 5) (n : Nat) (sg : Bool) :
    (doLoad3 st pc rd va n sg).mcycle = st.mcycle := by
  have h : (bumpDataWalk st).mcycle = st.mcycle := ite_keeps (f := (·.mcycle)) rfl rfl
  unfold doLoad3
  dsimp only
  repeat' split
  all_goals first
    | exact (trap3_mcycle _ _ _).trans h
    | exact (writeReg3_mcycle _ _ _).trans h

private theorem doStore3_mcycle (st : Stage3State) (pc va v : BitVec 64) (n : Nat) :
    (doStore3 st pc va v n).mcycle = st.mcycle := by
  have h : (bumpDataWalk st).mcycle = st.mcycle := ite_keeps (f := (·.mcycle)) rfl rfl
  unfold doStore3
  dsimp only
  repeat' split
  all_goals first
    | exact (trap3_mcycle _ _ _).trans h
    | exact h
    | (rename_i b hb
       refine Eq.trans ?_ h
       unfold storeBytePhys3 at hb
       repeat' split at hb
       all_goals first | (cases hb; rfl) | cases hb)

private theorem exec_mcycle (st x : Stage3State) (w : BitVec 32) (ins : Stage3Instr) :
    (s3ExecBody st x w ins).mcycle = x.mcycle := by
  have hw : ∀ rd v, (writeReg3 x rd v).mcycle = x.mcycle := writeReg3_mcycle x
  have hc : ∀ rd v c u, (writeCsr3 (writeReg3 x rd v) c u).mcycle = x.mcycle := fun rd v c u =>
    (writeCsr3_mcycle _ _ _).trans (hw rd v)
  have hci : ∀ rd v c u (b : Bool),
      (if b then writeCsr3 (writeReg3 x rd v) c u else writeReg3 x rd v).mcycle = x.mcycle := fun rd v c u b =>
    ite_keeps (f := (·.mcycle)) (hc rd v c u) (hw rd v)
  have hi : ∀ {c : Prop} [Decidable c] {ca tv : BitVec 64} {b : Stage3State}, b.mcycle = x.mcycle →
      (if c then trap3 x ca tv else b).mcycle = x.mcycle := fun h =>
    ite_keeps (f := (·.mcycle)) (trap3_mcycle _ _ _) h
  cases ins with
  | base i =>
    cases i with
    | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
      dsimp only [s3ExecBody]; exact doLoad3_mcycle _ _ _ _ _ _
    | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
      dsimp only [s3ExecBody]; exact doStore3_mcycle _ _ _ _ _
    | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ | wfi | mret => exact hi rfl
    | jal _ _ | jalr _ _ _ => exact hi (hw _ _)
    | csrrw _ _ _ | csrrwi _ _ _ => exact hi (hc _ _ _ _)
    | csrrs _ _ _ | csrrc _ _ _ | csrrsi _ _ _ | csrrci _ _ _ => exact hi (hci _ _ _ _ _)
    | ecall | ebreak | illegal _ => exact trap3_mcycle _ _ _
    | _ => exact hw _ _
  | fence => exact rfl
  | sfenceVma _ _ | sret => exact hi rfl
  | _ => exact hw _ _

private theorem step_mcycle (st : Stage3State) (h : st.stopped = false) :
    (stepStage3 st).mcycle = st.mcycle + 1 := by
  have hA : (advance st).mcycle = st.mcycle + 1 := advance_mcycle st
  rw [step_shape, h, ite_false_view, ← hA]
  split
  · exact trap3_mcycle _ _ _
  · exact trap3_mcycle _ _ _
  · exact trap3_mcycle _ _ _
  · split
    · exact trap3_mcycle _ _ _
    · exact exec_mcycle _ _ _ _

/-- A step of a running machine that leaves `Stage3Aux` alone, that is one without a trap and without a write to a CSR
    kept there, adds 1 to both counters. -/
theorem counters_next (st : Stage3State) (hRun : st.stopped = false) (hAux : (stepStage3 st).aux = st.aux) :
    seen (stepStage3 st) CSR_MCYCLE = seen st CSR_MCYCLE + 1#64 ∧
    seen (stepStage3 st) CSR_MINSTRET = seen st CSR_MINSTRET + 1#64 := by
  rw [seen_mcycle, seen_minstret, seen_mcycle, seen_minstret, step_mcycle st hRun, hAux, ofNat_succ (st.mcycle + 1)]
  generalize BitVec.ofNat 64 (st.mcycle + 1) = m
  constructor <;> bv_omega

private theorem mcycle_written {st : Stage3State} {rd : BitVec 5} {v : BitVec 64}
    (h : stepStage3 st = csrDone st rd CSR_MCYCLE (some v)) :
    seen (stepStage3 st) CSR_MCYCLE = v + 1#64 ∧ seen (stepStage3 st) CSR_MINSTRET = seen st CSR_MINSTRET + 1#64 := by
  have hc : (stepStage3 st).mcycle = st.mcycle + 1 ∧
      (stepStage3 st).aux = { st.aux with cycleOff := v - BitVec.ofNat 64 (st.mcycle + 1) } := by
    rw [h]; unfold csrDone writeReg3; rw [advance_eq]
    split <;> exact ⟨rfl, rfl⟩
  rw [seen_mcycle, seen_minstret, seen_minstret, hc.1, hc.2, ofNat_succ (st.mcycle + 1), ofNat_succ st.mcycle]
  generalize BitVec.ofNat 64 st.mcycle = m
  constructor <;> bv_omega

/-- A write of `v` to `mcycle`, with any of the six CSR instructions, takes effect after the instruction: the next one
    reads `v + 1`. `minstret` goes on as usual. -/
theorem mcycle_write {st : Stage3State} {w : BitVec 32} {i : Instr} {rd : BitVec 5} {v : BitVec 64}
    (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hM : st.privMode = PRIV_M)
    (hI : csrEffect (advance st) i = some (rd, CSR_MCYCLE, some v)) :
    seen (stepStage3 st) CSR_MCYCLE = v + 1#64 ∧ seen (stepStage3 st) CSR_MINSTRET = seen st CSR_MINSTRET + 1#64 :=
  mcycle_written (csr_step hF hD hI (by decide) (by rw [hM]; exact mmode_allowed _ _) (.inl (by decide)))

private theorem minstret_written {st : Stage3State} {rd : BitVec 5} {v : BitVec 64}
    (h : stepStage3 st = csrDone st rd CSR_MINSTRET (some v)) :
    seen (stepStage3 st) CSR_MINSTRET = v ∧ seen (stepStage3 st) CSR_MCYCLE = seen st CSR_MCYCLE + 1#64 := by
  have hc : (stepStage3 st).mcycle = st.mcycle + 1 ∧
      (stepStage3 st).aux = { st.aux with instretOff := v - BitVec.ofNat 64 (st.mcycle + 1) - 1#64 } := by
    rw [h]; unfold csrDone writeReg3; rw [advance_eq]
    split <;> exact ⟨rfl, rfl⟩
  rw [seen_mcycle, seen_minstret, seen_mcycle, hc.1, hc.2, ofNat_succ (st.mcycle + 1), ofNat_succ st.mcycle]
  generalize BitVec.ofNat 64 st.mcycle = m
  constructor <;> bv_omega

/-- A write of `v` to `minstret` replaces the count of the writing instruction: the next one reads `v`. `mcycle` goes
    on as usual. -/
theorem minstret_write {st : Stage3State} {w : BitVec 32} {i : Instr} {rd : BitVec 5} {v : BitVec 64}
    (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hM : st.privMode = PRIV_M)
    (hI : csrEffect (advance st) i = some (rd, CSR_MINSTRET, some v)) :
    seen (stepStage3 st) CSR_MINSTRET = v ∧ seen (stepStage3 st) CSR_MCYCLE = seen st CSR_MCYCLE + 1#64 :=
  minstret_written (csr_step hF hD hI (by decide) (by rw [hM]; exact mmode_allowed _ _) (.inl (by decide)))

private def Outcome (st : Stage3State) (ins : Stage3Instr) (t : Stage3State) : Prop :=
  (∃ cause tval, TrappedWith st t cause tval) ∨ t.aux = st.aux ∨
  ∃ i rd csr v, ins = .base i ∧ csrEffect (advance st) i = some (rd, csr, some v) ∧ t = csrDone st rd csr (some v)

private theorem outcome_trap {st : Stage3State} {ins : Stage3Instr} (c v : BitVec 64) :
    Outcome st ins (trap3 (advance st) c v) := .inl ⟨c, v, trapped_advance st c v⟩

private theorem outcome_ite {st : Stage3State} {ins : Stage3Instr} {c : Prop} [Decidable c] {a b : Stage3State}
    (ha : Outcome st ins a) (hb : Outcome st ins b) : Outcome st ins (if c then a else b) := by
  split
  · exact ha
  · exact hb

private theorem writeReg3_aux_eq (st : Stage3State) (r : BitVec 5) (v : BitVec 64) :
    (writeReg3 st r v).aux = st.aux := ite_keeps (f := (·.aux)) rfl rfl

private theorem data_aux (st : Stage3State) : (bumpDataWalk (advance st)).aux = st.aux := by rw [data_eq]

private theorem load_outcome (st : Stage3State) (ins : Stage3Instr) (pc va : BitVec 64) (rd : BitVec 5) (n : Nat)
    (sg : Bool) : Outcome st ins (doLoad3 (advance st) pc rd va n sg) := by
  have ht : ∀ c v, Outcome st ins (trap3 (bumpDataWalk (advance st)) c v) := fun c v =>
    .inl ⟨c, v, trapped_data st c v⟩
  have hw : ∀ v, Outcome st ins { writeReg3 (bumpDataWalk (advance st)) rd v with pc := pc } := fun v =>
    .inr (.inl ((writeReg3_aux_eq _ _ _).trans (data_aux st)))
  unfold doLoad3
  revert ht hw
  generalize bumpDataWalk (advance st) = y
  intro ht hw
  dsimp only
  repeat' split
  all_goals first | exact ht _ _ | exact hw _

private theorem store_outcome (st : Stage3State) (ins : Stage3Instr) (pc va v : BitVec 64) (n : Nat) :
    Outcome st ins (doStore3 (advance st) pc va v n) := by
  have ht : ∀ c v, Outcome st ins (trap3 (bumpDataWalk (advance st)) c v) := fun c v =>
    .inl ⟨c, v, trapped_data st c v⟩
  have hs : ∀ t : Stage3State, t.aux = (bumpDataWalk (advance st)).aux → Outcome st ins t := fun t h =>
    .inr (.inl (h.trans (data_aux st)))
  unfold doStore3
  revert ht hs
  generalize bumpDataWalk (advance st) = y
  intro ht hs
  dsimp only
  repeat' split
  all_goals first
    | exact ht _ _
    | exact hs _ rfl
    | (rename_i b hb
       refine hs _ ?_
       unfold storeBytePhys3 at hb
       repeat' split at hb
       all_goals first | (cases hb; rfl) | cases hb)

private theorem exec_outcome (st : Stage3State) (w : BitVec 32) (ins : Stage3Instr) :
    Outcome st ins (s3ExecBody st (advance st) w ins) := by
  have hk : ∀ t : Stage3State, t.aux = (advance st).aux → Outcome st ins t := fun t h =>
    .inr (.inl (h.trans (advance_aux st)))
  have hw : ∀ rd v pc, Outcome st ins { writeReg3 (advance st) rd v with pc := pc } := fun rd v pc =>
    hk _ (writeReg3_aux_eq _ _ _)
  cases ins with
  | base i =>
    have hc : ∀ {rd csr v}, csrEffect (advance st) i = some (rd, csr, some v) →
        Outcome st (.base i) (csrDone st rd csr (some v)) := fun h => .inr (.inr ⟨i, _, _, _, rfl, h, rfl⟩)
    cases i with
    | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
      dsimp only [s3ExecBody]; exact load_outcome _ _ _ _ _ _ _
    | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
      dsimp only [s3ExecBody]; exact store_outcome _ _ _ _ _ _
    | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ | wfi | mret =>
      exact outcome_ite (outcome_trap _ _) (hk _ rfl)
    | jal _ _ | jalr _ _ _ => exact outcome_ite (outcome_trap _ _) (hw _ _ _)
    | csrrw _ _ _ | csrrwi _ _ _ => exact outcome_ite (outcome_trap _ _) (hc rfl)
    | csrrs _ z _ | csrrc _ z _ | csrrsi _ z _ | csrrci _ z _ =>
      refine outcome_ite (outcome_trap _ _) ?_
      dsimp only
      cases hz : z != 0#5
      · exact hw _ _ _
      · exact hc (by unfold csrEffect; dsimp only; rw [ite_eq_left hz])
    | ecall | ebreak | illegal _ => exact outcome_trap _ _
    | _ => exact hw _ _ _
  | fence => exact hk _ rfl
  | sfenceVma _ _ | sret => exact outcome_ite (outcome_trap _ _) (hk _ rfl)
  | _ => exact hw _ _ _

/-- Every step of a running machine is one of three: a trap, which does what `TrappedWith` says, whether the fetch, the
    instruction or its access to memory fails; a step that leaves `aux` alone; or a CSR instruction that writes.
    `counters_step` says what the counters do in each case. -/
theorem step_outcome (st : Stage3State) (hRun : st.stopped = false) :
    (∃ cause tval, TrappedWith st (stepStage3 st) cause tval) ∨ (stepStage3 st).aux = st.aux ∨
    ∃ w i rd csr v, Fetches st w ∧ decodeStage3 w = .base i ∧ csrEffect (advance st) i = some (rd, csr, some v) ∧
      stepStage3 st = csrDone st rd csr (some v) := by
  cases hT : translateStage3 (advance st) st.pc 4 .exec with
  | ok pa =>
    cases hR : inDramRange pa 4 with
    | false =>
      refine .inl ⟨CAUSE_FETCH_FAULT, st.pc, ?_⟩
      rw [step_shape, hRun, ite_false_view, hT]; dsimp only; rw [hR]
      exact trapped_advance _ _ _
    | true =>
      have hF : Fetches st (readU32 st.mem pa) := ⟨hRun, pa, by rw [advance_eq] at hT; exact hT, hR, rfl⟩
      rw [step_exec hF]
      rcases exec_outcome st (readU32 st.mem pa) (decodeStage3 (readU32 st.mem pa)) with h | h | ⟨i, rd, csr, v, h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨_, i, rd, csr, v, hF, h⟩)
  | pageFault =>
    refine .inl ⟨CAUSE_FETCH_PAGE_FAULT, st.pc, ?_⟩
    rw [step_shape, hRun, ite_false_view, hT]; exact trapped_advance _ _ _
  | accessFault =>
    refine .inl ⟨CAUSE_FETCH_FAULT, st.pc, ?_⟩
    rw [step_shape, hRun, ite_false_view, hT]; exact trapped_advance _ _ _
  | misaligned =>
    refine .inl ⟨CAUSE_FETCH_MISALIGNED, st.pc, ?_⟩
    rw [step_shape, hRun, ite_false_view, hT]; exact trapped_advance _ _ _

private structure SameOffsets (a : Stage3Aux) (t : Stage3State) : Prop where
  cycle : t.aux.cycleOff = a.cycleOff
  instret : t.aux.instretOff = a.instretOff

private theorem writeAux_offsets (a : Stage3Aux) (count : BitVec 64) {csr : BitVec 12} (v : BitVec 64)
    (hC : csr ≠ CSR_MCYCLE) (hI : csr ≠ CSR_MINSTRET) :
    (writeAux a count csr v).cycleOff = a.cycleOff ∧ (writeAux a count csr v).instretOff = a.instretOff := by
  unfold writeAux
  repeat' split
  all_goals first | exact ⟨rfl, rfl⟩ | (rename_i h; exact absurd (beq_iff_eq.mp h) (by assumption))

private theorem writeCsr3_offsets (st : Stage3State) {csr : BitVec 12} (v : BitVec 64)
    (hC : csr ≠ CSR_MCYCLE) (hI : csr ≠ CSR_MINSTRET) : SameOffsets st.aux (writeCsr3 st csr v) := by
  have ite : ∀ {c : Prop} [Decidable c] {a b : Stage3State}, SameOffsets st.aux a → SameOffsets st.aux b →
      SameOffsets st.aux (if c then a else b) := by
    intro c _ a b ha hb; split <;> assumption
  unfold writeCsr3
  extract_lets
  repeat' (first
    | exact ⟨rfl, rfl⟩
    | exact ⟨(writeAux_offsets _ _ _ hC hI).1, (writeAux_offsets _ _ _ hC hI).2⟩
    | apply ite)

/-- A write to any other CSR leaves both counters alone: they go on by one. The premise `hT` is what `step_outcome` says
    about a CSR instruction that writes. -/
theorem counters_other_csr {st : Stage3State} {rd : BitVec 5} {csr : BitVec 12} {v : BitVec 64}
    (hC : csr ≠ CSR_MCYCLE) (hI : csr ≠ CSR_MINSTRET) (hT : stepStage3 st = csrDone st rd csr (some v)) :
    seen (stepStage3 st) CSR_MCYCLE = seen st CSR_MCYCLE + 1#64 ∧
    seen (stepStage3 st) CSR_MINSTRET = seen st CSR_MINSTRET + 1#64 := by
  have hA : ∀ x : Stage3State, SameOffsets x.aux (writeCsr3 x csr v) := fun x => writeCsr3_offsets x v hC hI
  have h : (stepStage3 st).mcycle = st.mcycle + 1 ∧ (stepStage3 st).aux.cycleOff = st.aux.cycleOff ∧
      (stepStage3 st).aux.instretOff = st.aux.instretOff := by
    rw [hT]
    refine ⟨(writeCsr3_mcycle _ _ _).trans ((writeReg3_mcycle _ _ _).trans (advance_mcycle st)), ?_, ?_⟩
    · exact (hA _).cycle.trans (by rw [writeReg3_aux_eq, advance_aux])
    · exact (hA _).instret.trans (by rw [writeReg3_aux_eq, advance_aux])
  rw [seen_mcycle, seen_minstret, seen_mcycle, seen_minstret, h.1, h.2.1, h.2.2, ofNat_succ (st.mcycle + 1)]
  generalize BitVec.ofNat 64 (st.mcycle + 1) = m
  constructor <;> bv_omega

/-- An instruction that ends in a trap does not count in `minstret`: the first instruction of the handler reads the
    value that the trapped instruction would have read. In `mcycle` the step counts. This holds for every trap, since
    `TrappedWith` is what every trapped step does (`step_outcome`). -/
theorem counters_trapped {st t : Stage3State} {cause tval : BitVec 64} (h : TrappedWith st t cause tval) :
    seen t CSR_MINSTRET = seen st CSR_MINSTRET ∧ seen t CSR_MCYCLE = seen st CSR_MCYCLE + 1#64 := by
  obtain ⟨_, _, _, _, _, _, _, _, hc, ha⟩ := h
  rw [seen_mcycle, seen_minstret, seen_mcycle, seen_minstret, hc, ha, ofNat_succ (st.mcycle + 1), ofNat_succ st.mcycle]
  generalize BitVec.ofNat 64 st.mcycle = m
  constructor <;> bv_omega

/-- What the counters do in any step of a running machine. In a trap only `mcycle` counts. Else both count, unless the
    step is a CSR instruction that writes one of them: then the next instruction reads `v + 1` from `mcycle` or `v` from
    `minstret`, and the other one counts. -/
theorem counters_step (st : Stage3State) (hRun : st.stopped = false) :
    ((∃ cause tval, TrappedWith st (stepStage3 st) cause tval) ∧
      seen (stepStage3 st) CSR_MINSTRET = seen st CSR_MINSTRET ∧
      seen (stepStage3 st) CSR_MCYCLE = seen st CSR_MCYCLE + 1#64) ∨
    (seen (stepStage3 st) CSR_MCYCLE = seen st CSR_MCYCLE + 1#64 ∧
      seen (stepStage3 st) CSR_MINSTRET = seen st CSR_MINSTRET + 1#64) ∨
    ∃ w i rd csr v, Fetches st w ∧ decodeStage3 w = .base i ∧ csrEffect (advance st) i = some (rd, csr, some v) ∧
      ((csr = CSR_MCYCLE ∧ seen (stepStage3 st) CSR_MCYCLE = v + 1#64 ∧
          seen (stepStage3 st) CSR_MINSTRET = seen st CSR_MINSTRET + 1#64) ∨
        (csr = CSR_MINSTRET ∧ seen (stepStage3 st) CSR_MINSTRET = v ∧
          seen (stepStage3 st) CSR_MCYCLE = seen st CSR_MCYCLE + 1#64)) := by
  rcases step_outcome st hRun with ⟨c, t, h⟩ | h | ⟨w, i, rd, csr, v, hF, hD, hE, hT⟩
  · exact .inl ⟨⟨c, t, h⟩, counters_trapped h⟩
  · exact .inr (.inl (counters_next st hRun h))
  · by_cases hC : csr = CSR_MCYCLE
    · subst hC; exact .inr (.inr ⟨w, i, rd, _, v, hF, hD, hE, .inl ⟨rfl, mcycle_written hT⟩⟩)
    · by_cases hI : csr = CSR_MINSTRET
      · subst hI; exact .inr (.inr ⟨w, i, rd, _, v, hF, hD, hE, .inr ⟨rfl, minstret_written hT⟩⟩)
      · exact .inr (.inl (counters_other_csr hC hI hT))

/-- `counters_trapped` for the function `trap3`, for a trap that is not one of a load or store. -/
theorem counters_after_trap (st : Stage3State) (cause tval : BitVec 64) :
    seen (trap3 (advance st) cause tval) CSR_MINSTRET = seen st CSR_MINSTRET ∧
    seen (trap3 (advance st) cause tval) CSR_MCYCLE = seen st CSR_MCYCLE + 1#64 :=
  counters_trapped (trapped_advance st cause tval)

/-! ### `mtval` of an access fault (DEV-ISA-024) -/

/-- A misaligned access inside DRAM of which PMP refuses some byte: `mtval` is the address of the first refused byte.
    `allow` is the decision of PMP for one physical address, `pa` the physical address of the first byte. -/
theorem faultAddr_first (allow : BitVec 64 → Bool) (va pa : BitVec 64) (width : Nat)
    (hMis : va &&& BitVec.ofNat 64 (width - 1) ≠ 0#64) (hDram : inDramRange pa width = true)
    (hRef : ∃ i < width, allow (pa + BitVec.ofNat 64 i) = false) :
    ∃ i < width, accessFaultAddr allow va pa width = va + BitVec.ofNat 64 i ∧
      allow (pa + BitVec.ofNat 64 i) = false ∧ ∀ j < i, allow (pa + BitVec.ofNat 64 j) = true := by
  unfold accessFaultAddr
  rw [beq_false_of_ne hMis, hDram, Bool.not_true, Bool.or_false, ite_false_view]
  cases hf : (List.range width).find? fun i => !allow (pa + BitVec.ofNat 64 i) with
  | none =>
    obtain ⟨i, hi, ha⟩ := hRef
    have := List.find?_eq_none.mp hf i (List.mem_range.mpr hi)
    rw [ha] at this
    exact absurd rfl this
  | some k =>
    have h := List.find?_range_eq_some.mp hf
    refine ⟨k, List.mem_range.mp h.2.1, rfl, by simpa using h.1, fun j hj => ?_⟩
    simpa using h.2.2 j hj

/-- In the other cases it is the address of the access: if the access is aligned, if it is not inside DRAM, and if PMP
    refuses no byte. -/
theorem faultAddr_other (allow : BitVec 64 → Bool) (va pa : BitVec 64) (width : Nat)
    (h : va &&& BitVec.ofNat 64 (width - 1) = 0#64 ∨ inDramRange pa width = false ∨
      ∀ i < width, allow (pa + BitVec.ofNat 64 i) = true) : accessFaultAddr allow va pa width = va := by
  rcases h with h | h | h
  · exact accessFaultAddr_aligned _ _ _ _ h
  · unfold accessFaultAddr
    rw [h, Bool.not_false, Bool.or_true]; rfl
  · have hn : ((List.range width).find? fun i => !allow (pa + BitVec.ofNat 64 i)) = none := by
      rw [List.find?_eq_none]
      intro i hi
      rw [h i (List.mem_range.mp hi)]; decide
    unfold accessFaultAddr
    rw [hn]
    split
    · rfl
    · exact BitVec.add_zero va

/-- The addresses in a trap of `stepStage3`, with or without translation: `pa` is the physical address of the first
    byte, and the mode that counts is the one of `dataView`. -/
theorem faultAddr3_first {st : Stage3State} {va pa : BitVec 64} {n : Nat} {acc : MemAccess}
    (hMis : va &&& BitVec.ofNat 64 (n - 1) ≠ 0#64) (hTr : translateStage3 st va 1 acc = .ok pa)
    (hDram : inDramRange pa n = true)
    (hRef : ∃ i < n, pmpAllow8 st st.privMode (pa + BitVec.ofNat 64 i) (accessToPmpMask acc) = false) :
    ∃ i < n, accessFaultAddr3 st va n acc = va + BitVec.ofNat 64 i ∧
      pmpAllow8 st st.privMode (pa + BitVec.ofNat 64 i) (accessToPmpMask acc) = false ∧
      ∀ j < i, pmpAllow8 st st.privMode (pa + BitVec.ofNat 64 j) (accessToPmpMask acc) = true := by
  unfold accessFaultAddr3
  rw [beq_false_of_ne hMis, ite_false_view, hTr]
  exact faultAddr_first (pmpAllow8 st st.privMode · (accessToPmpMask acc)) va pa n hMis hDram hRef

private theorem range_refused {st : Stage3State} {p : BitVec 2} {a : BitVec 64} {n : Nat} {m : BitVec 8}
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (h : ∃ i < n, pmpAllow8 st p (a + BitVec.ofNat 64 i) m = false) :
    pmpAllow8Range st p a n m = false := by
  obtain ⟨i, hi, h⟩ := h
  have h0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  rcases hn with rfl | rfl | rfl | rfl
  · obtain rfl : i = 0 := by omega
    rw [h0] at h; exact h
  · match i, hi with
    | 0, _ => rw [h0] at h; simp [pmpAllow8Range, h]
    | 1, _ => simp [pmpAllow8Range, h]
  · match i, hi with
    | 0, _ => rw [h0] at h; simp [pmpAllow8Range, h]
    | 1, _ | 2, _ | 3, _ => simp [pmpAllow8Range, h]
  · match i, hi with
    | 0, _ => rw [h0] at h; simp [pmpAllow8Range, h]
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [pmpAllow8Range, h]

private theorem bare_refused_part {st : Stage3State} {va : BitVec 64} {n : Nat} {acc : MemAccess}
    (hBare : satpMode st.satp = SATP_MODE_BARE) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hMis : va &&& BitVec.ofNat 64 (n - 1) ≠ 0#64) (hDram : inDramRange va n = true)
    (hRef : ∃ i < n, pmpAllow8 st st.privMode (va + BitVec.ofNat 64 i) (accessToPmpMask acc) = false) :
    translateStage3 st va n acc = .accessFault ∧
    ∃ i < n, accessFaultAddr3 st va n acc = va + BitVec.ofNat 64 i ∧
      pmpAllow8 st st.privMode (va + BitVec.ofNat 64 i) (accessToPmpMask acc) = false ∧
      ∀ j < i, pmpAllow8 st st.privMode (va + BitVec.ofNat 64 j) (accessToPmpMask acc) = true := by
  refine ⟨by rw [translate_bare _ _ _ _ hBare, range_refused hn hRef]; rfl, ?_⟩
  cases h1 : pmpAllow8 st st.privMode va (accessToPmpMask acc) with
  | true =>
    refine faultAddr3_first hMis ?_ hDram hRef
    rw [translate_bare _ _ _ _ hBare]
    exact ite_eq_left h1
  | false =>
    refine ⟨0, by omega, ?_, ?_, fun j hj => absurd hj (by omega)⟩
    · rw [(bare_refused hBare h1 hn).2]; exact (BitVec.add_zero va).symm
    · rw [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va]; exact h1

/-- A misaligned load inside DRAM of which PMP refuses some byte, without translation, in the effective mode: the step
    is a load access fault, and `mtval` is the address of the first refused byte. -/
theorem load_fault_addr {st : Stage3State} {w : BitVec 32} {i : Instr} {rd rs1 : BitVec 5} {imm : BitVec 12} {n : Nat}
    {sg : Bool} (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hL : loadOf i = some (rd, rs1, imm, n, sg))
    (hBare : satpMode st.satp = SATP_MODE_BARE) (va : BitVec 64) (hVa : va = readReg3 st rs1 + imm.signExtend 64)
    (hMis : va &&& BitVec.ofNat 64 (n - 1) ≠ 0#64) (hDram : inDramRange va n = true)
    (hRef : ∃ k < n, pmpAllow8 st st.dataView.privMode (va + BitVec.ofNat 64 k) PMP_R = false) :
    ∃ k < n, TrappedWith st (stepStage3 st) CAUSE_LOAD_FAULT (va + BitVec.ofNat 64 k) ∧
      pmpAllow8 st st.dataView.privMode (va + BitVec.ofNat 64 k) PMP_R = false ∧
      ∀ j < k, pmpAllow8 st st.dataView.privMode (va + BitVec.ofNat 64 j) PMP_R = true := by
  have hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
    cases i <;> first | (cases hL; decide) | cases hL
  obtain ⟨hT, k, hk, hA, hP⟩ := bare_refused_part (st := st.dataView) (acc := .read) hBare hn hMis hDram hRef
  have h := (load_faults hF hD hL).2.1
  rw [← hVa] at h
  exact ⟨k, hk, hA ▸ h hT, hP⟩

/-- The same for stores. -/
theorem store_fault_addr {st : Stage3State} {w : BitVec 32} {i : Instr} {rs1 rs2 : BitVec 5} {imm : BitVec 12} {n : Nat}
    (hF : Fetches st w) (hD : decodeStage3 w = .base i) (hS : storeOf i = some (rs1, rs2, imm, n))
    (hBare : satpMode st.satp = SATP_MODE_BARE) (va : BitVec 64) (hVa : va = readReg3 st rs1 + imm.signExtend 64)
    (hMis : va &&& BitVec.ofNat 64 (n - 1) ≠ 0#64) (hDram : inDramRange va n = true)
    (hRef : ∃ k < n, pmpAllow8 st st.dataView.privMode (va + BitVec.ofNat 64 k) PMP_W = false) :
    ∃ k < n, TrappedWith st (stepStage3 st) CAUSE_STORE_FAULT (va + BitVec.ofNat 64 k) ∧
      pmpAllow8 st st.dataView.privMode (va + BitVec.ofNat 64 k) PMP_W = false ∧
      ∀ j < k, pmpAllow8 st st.dataView.privMode (va + BitVec.ofNat 64 j) PMP_W = true := by
  have hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
    cases i <;> first | (cases hS; decide) | cases hS
  obtain ⟨hT, k, hk, hA, hP⟩ := bare_refused_part (st := st.dataView) (acc := .write) hBare hn hMis hDram hRef
  have h := (store_faults hF hD hS).2.1
  rw [← hVa] at h
  exact ⟨k, hk, hA ▸ h hT, hP⟩

/-! ### Examples

The premises of the theorems can be met, and the values are those that the rules give. PMP allows everything below
`0x8000_A004` and nothing above it; M-mode is not bound by it, because no entry is locked. -/

private def demo (priv : BitVec 2) (mstatus : BitVec 64) (w : BitVec 32) (r : BitVec 64) : Stage3State :=
  { privMode := priv, mstatus := mstatus, regs := fun _ => r,
    pmpcfg0 := 0x180F#64, pmpaddr0 := 0x8000A004#64 >>> 2, pmpaddr1 := 0x3FFFFFFFFFFFFF#64,
    mem := fun a => if a - RESET_PC < 4#64 then w.extractLsb' (8 * (a - RESET_PC).toNat) 8 else 0#8 }

example : Fetches (demo PRIV_U 0#64 encWfi 0#64) encWfi :=
  ⟨rfl, RESET_PC, by decide +kernel, by decide +kernel, by decide +kernel⟩

-- `ld x5, 0(x6)` in M-mode with `MPRV = 1` and `MPP = U`: a load access fault. With `MPRV = 0` the load works.
example : let t := stepStage3 (demo PRIV_M 0x20000#64 0x00033283#32 0x8000B000#64)
    (t.mcause, t.mtval, t.privMode) = (5#64, 0x8000B000#64, PRIV_M) := by decide +kernel
example : let t := stepStage3 (demo PRIV_M 0#64 0x00033283#32 0x8000B000#64)
    (t.mcause, t.pc) = (0#64, RESET_PC + 4#64) := by decide +kernel
-- `lh x5, -2048(x6)` in U-mode reads the two bytes at `0x8000_0002` and extends the sign. `sh x7, 1(x6)` writes the two
-- lowest bytes of `x7`, here to a misaligned address. `sb x7, 0(x6)` sends a byte if `x6` is the address of the UART.
example : let t := stepStage3 (demo PRIV_U 0#64 0x80031283#32 0x80000802#64)
    (t.regs 5#5, t.pc, t.mcycle) = (0xFFFFFFFFFFFF8003#64, RESET_PC + 4#64, 1) := by decide +kernel
example : let t := stepStage3 (demo PRIV_U 0#64 0x007310A3#32 0x80009ABC#64)
    [t.mem 0x80009ABC#64, t.mem 0x80009ABD#64, t.mem 0x80009ABE#64, t.mem 0x80009ABF#64] =
      [0#8, 0xBC#8, 0x9A#8, 0#8] := by decide +kernel
example : (stepStage3 (demo PRIV_M 0#64 0x00730023#32 UART0_BASE)).uartTx = [0#8] := by decide +kernel
-- The same load in S-mode at `0x8000_9FFF`: PMP refuses the last three bytes, the first of them at `0x8000_A004`.
example : let t := stepStage3 (demo PRIV_S 0#64 0x00033283#32 0x80009FFF#64)
    (t.mcause, t.mtval) = (5#64, 0x8000A004#64) := by decide +kernel
-- `wfi`, `sret` and `csrr x5, satp` in S-mode with `TW`, `TSR` and `TVM` set, and `wfi` with `TW` clear.
example : let t := stepStage3 (demo PRIV_S 0x200000#64 encWfi 0#64)
    (t.mcause, t.mtval, t.halted) = (2#64, 0x10500073#64, false) := by decide +kernel
example : (stepStage3 (demo PRIV_S 0#64 encWfi 0#64)).halted = true := by decide +kernel
example : let t := stepStage3 (demo PRIV_S 0x400000#64 encSret 0#64)
    (t.mcause, t.mtval) = (2#64, 0x10200073#64) := by decide +kernel
example : let t := stepStage3 (demo PRIV_S 0x100000#64 0x180022F3#32 0#64)
    (t.mcause, t.mtval) = (2#64, 0x180022F3#64) := by decide +kernel

end PhysProofISA.Stage3Spec
