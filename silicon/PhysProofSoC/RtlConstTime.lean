import PhysProofISA.Rv64Isa
import PhysProofISA.ItsCrypto
import PhysProofISA.Sv39Mmu
import PhysProofISA.Stage3Isa
import PhysProofISA.ConstTime
import PhysProofSoC.Mac61Tile
import PhysProofSoC.SocCore
import PhysProofSoC.RefinementProof

/-!
# PhysProofSoC.RtlConstTime — Cycle-Accurate RTL Constant-Time Bridge (`PhysProofISA.ConstTime` → `SocCore`)

Bridges the hoisted architectural constant-time taint verifier (`PhysProofISA.ConstTime`, Layer 3)
through `PhysProofSoC.RefinementProof` onto the cycle-accurate 4-phase synchronous RTL FSM
(`PhysProofSoC.SocCore.rtlStep` / `rtlRun`, Layer 2) with **strictly zero `PhysProofOS` imports**
and **strictly zero Mathlib imports**.

## Cycle-Accurate Threat Model & Honest Physical TCB Boundary
- **Covered (Cycle-Accurate Digital RTL Timing, Control & Bus Noninterference):**
  On EVERY synchronous clock cycle (`posedge clk`, `fetch` → `decode` → `exec` → `wb`), `RtlCtObs`
  observes all digital architectural and microarchitectural control/address wires:
  - FSM `phase` (catching any variable-latency or early-exit timing leak),
  - instruction fetch `pc` (and retired next-`pc` on `.wb`, exposing branch & `jalr` targets),
  - privilege mode `privMode`, hardware `pmpLockBits`, `fetchStatus`, `ir`, latched `decOp`
    (ALU / `custom-0` / load / branch control mux),
  - effective physical memory bus address `memAddr` during `.exec`,
  - hardware control strobes `vaultCe`, `vaultWe`, `vaultZeroize`, `mac61Active`,
    `custom0Active`, `sv39Active`, `uartTxValid`, and `uartTxByte`.
- **Explicit Physical TCB Boundary (`SOC-008` in `SiliconScopeLedger` & `TRUST.md`):**
  Hamming register-switching telemetry (`erasureDelta` / `toggleDelta`), internal M-mode SRAM
  data-bus values (`vaultRdataBus` during M-mode reads), and analog power / EM DPA side channels
  depend on secret data values by definition and remain in the explicit Physical TCB.

Verified strictly in the pure Lean 4 kernel: **0 `sorryAx`**, **0 `Lean.ofReduceBool` /
`bv_decide` / `native_decide`**, **0 custom axioms** (`⊆ [propext, Classical.choice, Quot.sound]`).
-/

namespace PhysProofSoC.RtlConstTime

open PhysProofISA.Rv64
open PhysProofISA.ItsCrypto
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.ConstTime
open PhysProofSoC.Mac61Tile
open PhysProofSoC.SocCore
open PhysProofSoC.RefinementProof

/-! ### Section 1: Cycle-Accurate RTL Timing, Control & Memory-Bus Observation Model -/

/-- Effective memory address driven on the SoC data/MMIO bus during the `.exec` cycle (`none`
    on non-memory cycles or halted/trapped/faulting cycles). -/
def rtlBusMemAddr (s : SocState) : Option (BitVec 64) :=
  if s.phase == .exec && s.fetchStatus == .ok && !s.arch.stopped then
    match s.decOp with
    | .stage3 (.base (.lb _ rs1 imm))  | .stage3 (.base (.lbu _ rs1 imm))
    | .stage3 (.base (.lh _ rs1 imm))  | .stage3 (.base (.lhu _ rs1 imm))
    | .stage3 (.base (.lw _ rs1 imm))  | .stage3 (.base (.lwu _ rs1 imm))
    | .stage3 (.base (.ld _ rs1 imm))
    | .stage3 (.base (.sb rs1 _ imm))  | .stage3 (.base (.sh rs1 _ imm))
    | .stage3 (.base (.sw rs1 _ imm))  | .stage3 (.base (.sd rs1 _ imm)) =>
      some (readReg3 s.arch rs1 + imm.signExtend 64)
    | _ => none
  else none

/-- Cycle-by-cycle digital RTL timing, control-flow, memory-address, and `custom-0`/ALU control
    observation emitted by one synchronous clock edge (`s → rtlStep s`). -/
structure RtlCtObs where
  phase         : FsmPhase
  pc            : BitVec 64
  privMode      : BitVec 2
  pmpLockBits   : BitVec 8
  fetchStatus   : FetchStatus
  ir            : BitVec 32
  decOp         : Option SocInstr
  memAddr       : Option (BitVec 64)
  vaultCe       : Bool
  vaultWe       : Bool
  vaultZeroize  : Bool
  mac61Active   : Bool
  custom0Active : Bool
  sv39Active    : Bool
  uartTxValid   : Bool
  uartTxByte    : BitVec 8
  deriving DecidableEq, Repr

/-- Extract the digital RTL CT observation for the synchronous clock cycle `s → rtlStep s`.
    `decOp` is latched at the end of `.decode` and exposed across `.decode`/`.exec`/`.wb`
    (`none` during `.fetch` before the current instruction enters decode). -/
def rtlStepCtObs (s : SocState) : RtlCtObs :=
  let s' := rtlStep s
  let sig := s'.lastSignals
  { phase         := sig.phase
  , pc            := sig.pc
  , privMode      := sig.privMode
  , pmpLockBits   := sig.pmpLockBits
  , fetchStatus   := s'.fetchStatus
  , ir            := s'.ir
  , decOp         := if sig.phase == .fetch then none else some s'.decOp
  , memAddr       := rtlBusMemAddr s
  , vaultCe       := sig.vaultCe
  , vaultWe       := sig.vaultWe
  , vaultZeroize  := sig.vaultZeroize
  , mac61Active   := sig.mac61Active
  , custom0Active := sig.custom0Active
  , sv39Active    := sig.sv39Active
  , uartTxValid   := sig.uartTxValid
  , uartTxByte    := sig.uartTxByte }

/-- Collect the exact cycle-by-cycle RTL CT observation trace across `k` synchronous clock cycles. -/
def collectRtlCtTrace : Nat → SocState → List RtlCtObs
  | 0, _ => []
  | k + 1, s => rtlStepCtObs s :: collectRtlCtTrace k (rtlStep s)

theorem rtlRun_add (a b : Nat) (s : SocState) :
    rtlRun (a + b) s = rtlRun b (rtlRun a s) := by
  induction a generalizing s with
  | zero => simp [rtlRun]
  | succ k ih => simp only [Nat.succ_add, rtlRun]; exact ih (rtlStep s)

theorem collectRtlCtTrace_add (a b : Nat) (s : SocState) :
    collectRtlCtTrace (a + b) s =
      collectRtlCtTrace a s ++ collectRtlCtTrace b (rtlRun a s) := by
  induction a generalizing s with
  | zero => simp [collectRtlCtTrace, rtlRun]
  | succ k ih =>
    simp only [Nat.succ_add, collectRtlCtTrace, rtlRun, List.cons_append]
    rw [ih (rtlStep s)]

/-- Cycle-accurate RTL low-equivalence at instruction fetch boundary under taint mask `m`:
    both SoC states are in `.fetch` with M-mode PMP unlocked (`pmpcfg0 = 0`) and architecturally
    low-equivalent under `PhysProofISA.ConstTime.RegLowEquiv m`. Secret registers, secret DRAM
    buffers, stale latches, and Landauer switching counters may differ arbitrarily. -/
def SocCtLowEquiv (m : TaintMask) (s1 s2 : SocState) : Prop :=
  s1.phase = .fetch ∧
  s2.phase = .fetch ∧
  RegLowEquiv m s1.arch s2.arch ∧
  s1.arch.pmpcfg0 = 0#64 ∧
  s2.arch.pmpcfg0 = 0#64

theorem socCtLowEquiv_mono {m1 m2 : TaintMask} {s1 s2 : SocState}
    (hSub : taintSubset m1 m2 = true) (h : SocCtLowEquiv m1 s1 s2) :
    SocCtLowEquiv m2 s1 s2 :=
  ⟨h.1, h.2.1, regLowEquiv_mono hSub h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Generalized cycle-accurate RTL low-equivalence at instruction fetch boundary under taint
    mask `m` and ANY active M-mode PMP configuration (`CtMModePmpReady`: unlocked PMP, locked
    Stage-1 PMP, or 7-entry locked Stage-3 `stage3PmpActive` with Bare or live Sv39 `satp`).
    Requires `s1.arch.pmpcfg0 = s2.arch.pmpcfg0` so hardware `pmpLockBits` wires match identically
    on every clock cycle. Secret registers, secret DRAM buffers, `satp` (in M-mode), stale latches,
    and Landauer switching counters may differ arbitrarily. -/
def SocCtLowEquivPmp (m : TaintMask) (s1 s2 : SocState) : Prop :=
  s1.phase = .fetch ∧
  s2.phase = .fetch ∧
  RegLowEquiv m s1.arch s2.arch ∧
  s1.arch.pmpcfg0 = s2.arch.pmpcfg0 ∧
  CtMModePmpReady s1.arch ∧
  CtMModePmpReady s2.arch

theorem socCtLowEquivPmp_mono {m1 m2 : TaintMask} {s1 s2 : SocState}
    (hSub : taintSubset m1 m2 = true) (h : SocCtLowEquivPmp m1 s1 s2) :
    SocCtLowEquivPmp m2 s1 s2 :=
  ⟨h.1, h.2.1, regLowEquiv_mono hSub h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem socCtLowEquivPmp_of_socCtLowEquiv {m : TaintMask} {s1 s2 : SocState}
    (h : SocCtLowEquiv m s1 s2) :
    SocCtLowEquivPmp m s1 s2 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans h.2.2.2.2.symm,
   ctMModePmpReady_of_pmpOff s1.arch h.2.2.2.1,
   ctMModePmpReady_of_pmpOff s2.arch h.2.2.2.2⟩

theorem socCtLowEquivPmp_of_stage3PmpActive {m : TaintMask} {s1 s2 : SocState}
    (hPh1 : s1.phase = .fetch) (hPh2 : s2.phase = .fetch)
    (hReg : RegLowEquiv m s1.arch s2.arch)
    (hP1 : stage3PmpActive s1.arch) (hP2 : stage3PmpActive s2.arch) :
    SocCtLowEquivPmp m s1 s2 :=
  ⟨hPh1, hPh2, hReg, hP1.1.trans hP2.1.symm,
   ctMModePmpReady_of_stage3PmpActive s1.arch hP1,
   ctMModePmpReady_of_stage3PmpActive s2.arch hP2⟩

/-! ### Section 2: `decodeSoc` & `RefinementProof.isStandardStage3Step` Compatibility -/

/-- Any 32-bit word that decodes to a valid (non-illegal) `Stage3Instr` decodes identically under
    the extended `SocCore.decodeSoc` decoder (since `custom-0`, `sret`, and extended RV64M all
    occupy opcodes that `Stage3Isa.decodeStage3` decodes as `.base (.illegal w)`). -/
theorem decodeSoc_eq_stage3_of_not_illegal (w : BitVec 32)
    (hNotIll : decodeStage3 w ≠ .base (.illegal w)) :
    decodeSoc w = .stage3 (decodeStage3 w) := by
  unfold decodeSoc
  dsimp only
  by_cases hC0 : (w.extractLsb' 0 7 == OPCODE_CUSTOM0) = true
  · exfalso; apply hNotIll
    have hOp : w.extractLsb' 0 7 = 0b0001011#7 := beq_iff_eq.mp hC0
    have hNeWfi : (w == encWfi) = false := beq_false_of_ne fun h => by
      subst h; revert hOp; decide
    have hNeMret : (w == encMret) = false := beq_false_of_ne fun h => by
      subst h; revert hOp; decide
    have hNeEcall : (w == encEcall) = false := beq_false_of_ne fun h => by
      subst h; revert hOp; decide
    have hNeSret : (w == encSret) = false := beq_false_of_ne fun h => by
      subst h; revert hOp; decide
    unfold decodeStage3 decode
    simp [hOp, hNeWfi, hNeMret, hNeEcall, hNeSret]
  · simp only [hC0, Bool.false_eq_true, ↓reduceIte]

private theorem checkInstrCt_not_illegal {m m' : TaintMask} {w : BitVec 32}
    (hCt : checkInstrCt m w = some m') :
    decodeStage3 w ≠ .base (.illegal w) := by
  intro hIll
  unfold checkInstrCt at hCt
  simp [hIll] at hCt

theorem inDramRange_implies_not_socMmio (pa : BitVec 64) (hDram : inDramRange pa 8 = true) :
    inSocMmio pa = false := by
  simp only [inDramRange, Bool.and_eq_true] at hDram
  have h0 : inDram pa = true := hDram.1.1.1.1.1.1.1
  unfold inDram DRAM_BASE RESET_PC DRAM_SIZE at h0
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at h0
  unfold inSocMmio MAC61_BASE
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.lt_def,
             BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem translateStage3_fetch_mmode_pmpReady_direct (st : Stage3State)
    (hPriv : st.privMode = PRIV_M) (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : CtMModePmpReady st) :
    translateStage3 st st.pc 4 .exec = .ok st.pc ∧ inDramRange st.pc 4 = true := by
  have ⟨_, ht, hd⟩ := stepStage3_fetch_mmode_pmpAllow st hPriv hLo hHi hPmp.1
  have hEq : translateStage3 st st.pc 4 .exec = translateStage3 { st with mcycle := st.mcycle + 1 } st.pc 4 .exec := by
    cases st with
    | mk pc regs mem pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 mstatus mtvec mepc mcause mtval satp mcycle mmuWalks privMode uartTx halted trapped =>
      rfl
  exact ⟨hEq.trans ht, hd⟩

private theorem checkInstrCt_isStandardStage3Step (s : SocState) (m m' : TaintMask) (w : BitVec 32)
    (hPriv : s.arch.privMode = PRIV_M)
    (hLo : 0x80000000 ≤ s.arch.pc.toNat) (hHi : s.arch.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : CtMModePmpReady s.arch)
    (hW : readU32 s.arch.mem s.arch.pc = w)
    (hCt : checkInstrCt m w = some m')
    (hNoMmioLd : ∀ rd rs1 imm, decodeStage3 w = .base (.ld rd rs1 imm) →
      inSocMmio (readReg3 s.arch rs1 + imm.signExtend 64) = false)
    (hNoMmioSd : ∀ rs1 rs2 imm, decodeStage3 w = .base (.sd rs1 rs2 imm) →
      inSocMmio (readReg3 s.arch rs1 + imm.signExtend 64) = false) :
    isStandardStage3Step s := by
  refine ⟨Or.inl hPriv, ?_⟩
  intro pcPa hTr _
  have ⟨hTrPc, _⟩ := translateStage3_fetch_mmode_pmpReady_direct s.arch hPriv hLo hHi hPmp
  rw [hTrPc] at hTr; cases hTr
  rw [hW]
  refine ⟨decodeSoc_eq_stage3_of_not_illegal w (checkInstrCt_not_illegal hCt), ?_, ?_⟩
  · intro _
    cases hdec : decodeStage3 w with
    | base b =>
      cases b with
      | ld rd rs1 imm => exact hNoMmioLd rd rs1 imm hdec
      | sd rs1 rs2 imm => exact hNoMmioSd rs1 rs2 imm hdec
      | _ => trivial
    | _ => trivial
  · cases hdec : decodeStage3 w with
    | base b =>
      unfold checkInstrCt at hCt
      rw [hdec] at hCt
      cases b with
      | csrrw _ _ _ | csrrs _ _ _ | csrrc _ _ _
      | csrrwi _ _ _ | csrrsi _ _ _ | csrrci _ _ _ => simp at hCt
      | _ => trivial
    | _ => trivial

/-! ### Section 3: Generic 4-Cycle RTL Trace Equational Lemma & Exec-Control Lemmas -/

private def RtlExecCtrlEq (o1 o2 : ExecOutcome) : Prop :=
  o1.vaultCe = o2.vaultCe ∧
  o1.vaultWe = o2.vaultWe ∧
  o1.vaultZeroize = o2.vaultZeroize ∧
  o1.mac61Active = o2.mac61Active ∧
  o1.custom0Active = o2.custom0Active ∧
  o1.uartTxValid = o2.uartTxValid ∧
  o1.uartTxByte = o2.uartTxByte

private def mkExecStateMmodeRom (s : SocState) (w : BitVec 32) : SocState :=
  { s with
      phase := .exec
      clkCount := s.clkCount + 1 + 1
      ir := w
      fetchStatus := .ok
      decOp := decodeSoc w
      lastSignals :=
        { phase := .decode, pc := s.arch.pc, privMode := PRIV_M
        , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0, sv39Active := false } }

private theorem rtl_4cycles_mmode_rom_unfold (s : SocState) (w : BitVec 32)
    (hPhase : s.phase = .fetch) (hPriv : s.arch.privMode = PRIV_M)
    (hH : s.arch.halted = false) (hT : s.arch.trapped = false)
    (hLo : 0x80000000 ≤ s.arch.pc.toNat) (hHi : s.arch.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : CtMModePmpReady s.arch) (hW : readU32 s.arch.mem s.arch.pc = w) :
    let se := mkExecStateMmodeRom s w
    let o := execDatapath se
    let sv39Next := o.nextArch.privMode != PRIV_M && satpMode o.nextArch.satp == SATP_MODE_SV39
    collectRtlCtTrace 4 s =
      [ { phase := .fetch, pc := s.arch.pc, privMode := PRIV_M
        , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0, fetchStatus := .ok, ir := w
        , decOp := none, memAddr := none
        , vaultCe := hwVaultCe PRIV_M s.arch.pc true, vaultWe := false, vaultZeroize := false
        , mac61Active := false, custom0Active := false, sv39Active := false
        , uartTxValid := false, uartTxByte := 0#8 }
      , { phase := .decode, pc := s.arch.pc, privMode := PRIV_M
        , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0, fetchStatus := .ok, ir := w
        , decOp := some (decodeSoc w), memAddr := none
        , vaultCe := false, vaultWe := false, vaultZeroize := false
        , mac61Active := false, custom0Active := false, sv39Active := false
        , uartTxValid := false, uartTxByte := 0#8 }
      , { phase := .exec, pc := s.arch.pc, privMode := PRIV_M
        , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0, fetchStatus := .ok, ir := w
        , decOp := some (decodeSoc w), memAddr := rtlBusMemAddr se
        , vaultCe := o.vaultCe, vaultWe := o.vaultWe, vaultZeroize := o.vaultZeroize
        , mac61Active := o.mac61Active, custom0Active := o.custom0Active, sv39Active := false
        , uartTxValid := o.uartTxValid, uartTxByte := o.uartTxByte }
      , { phase := .wb, pc := o.nextArch.pc, privMode := o.nextArch.privMode
        , pmpLockBits := pmpLockWireVec o.nextArch.pmpcfg0, fetchStatus := .ok, ir := w
        , decOp := some (decodeSoc w), memAddr := none
        , vaultCe := false, vaultWe := false, vaultZeroize := false
        , mac61Active := false, custom0Active := false, sv39Active := sv39Next
        , uartTxValid := o.uartTxValid, uartTxByte := o.uartTxByte } ] ∧
    (rtlRun 4 s).arch = o.nextArch ∧
    (rtlRun 4 s).phase = .fetch := by
  have ⟨hTr, hDr⟩ := translateStage3_fetch_mmode_pmpReady_direct s.arch hPriv hLo hHi hPmp
  have hHT : s.arch.stopped = false := hH
  have hSv39 : (PRIV_M != PRIV_M && satpMode s.arch.satp == SATP_MODE_SV39) = false := by
    simp [PRIV_M]
  let s1 : SocState :=
    { s with
        phase := .decode, clkCount := s.clkCount + 1, ir := w, fetchStatus := .ok
        lastSignals :=
          { phase := .fetch, pc := s.arch.pc, privMode := PRIV_M
          , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0
          , vaultCe := hwVaultCe PRIV_M s.arch.pc true, vaultWe := false
          , vaultRdataBus := hwVaultRdataBus (hwVaultCe PRIV_M s.arch.pc true) (w.zeroExtend 64)
          , sv39Active := false } }
  have hs1 : rtlStep s = s1 := by
    unfold rtlStep
    simp only [hHT, Bool.false_eq_true, ↓reduceIte, hPhase, hPriv, hSv39, hTr, hDr, Bool.not_true, hW, s1]
  have hs2 : rtlStep s1 = mkExecStateMmodeRom s w := by
    unfold rtlStep mkExecStateMmodeRom
    simp only [s1, hHT, Bool.false_eq_true, ↓reduceIte, hPriv, hSv39]
  let se := mkExecStateMmodeRom s w
  let o := execDatapath se
  let s3 : SocState :=
    { se with
        phase := .wb, clkCount := se.clkCount + 1
        pendingArch := o.nextArch
        pendingMacK1 := o.nextMacK1, pendingMacK2 := o.nextMacK2
        pendingMacMsg := o.nextMacMsg, pendingMacExp := o.nextMacExp
        pendingErasures := o.erasureDelta, pendingToggles := o.toggleDelta
        pendingUartV := o.uartTxValid, pendingUartB := o.uartTxByte
        lastSignals :=
          { phase := .exec, pc := s.arch.pc, privMode := PRIV_M
          , pmpLockBits := pmpLockWireVec s.arch.pmpcfg0
          , vaultCe := o.vaultCe, vaultWe := o.vaultWe, vaultRdataBus := o.vaultRdata
          , vaultZeroize := o.vaultZeroize, mac61Active := o.mac61Active
          , custom0Active := o.custom0Active, sv39Active := false
          , uartTxValid := o.uartTxValid, uartTxByte := o.uartTxByte
          , erasureDelta := o.erasureDelta, toggleDelta := o.toggleDelta } }
  have hs3 : rtlStep se = s3 := by
    unfold rtlStep
    simp only [se, mkExecStateMmodeRom, hHT, Bool.false_eq_true, ↓reduceIte, hPriv, hSv39, s3, o]
  let sv39Next := o.nextArch.privMode != PRIV_M && satpMode o.nextArch.satp == SATP_MODE_SV39
  let s4 : SocState :=
    { s3 with
        arch := o.nextArch, phase := .fetch, clkCount := s3.clkCount + 1
        macK1 := o.nextMacK1, macK2 := o.nextMacK2, macMsg := o.nextMacMsg, macExp := o.nextMacExp
        merasure := s3.merasure + o.erasureDelta, mtoggle := s3.mtoggle + o.toggleDelta
        lastSignals :=
          { phase := .wb, pc := o.nextArch.pc, privMode := o.nextArch.privMode
          , pmpLockBits := pmpLockWireVec o.nextArch.pmpcfg0, sv39Active := sv39Next
          , uartTxValid := o.uartTxValid, uartTxByte := o.uartTxByte
          , erasureDelta := o.erasureDelta, toggleDelta := o.toggleDelta } }
  have hs4 : rtlStep s3 = s4 := by
    unfold rtlStep
    simp only [s3, se, mkExecStateMmodeRom, hHT, Bool.false_eq_true, ↓reduceIte, s4, sv39Next]
  have hBusS : rtlBusMemAddr s = none := by unfold rtlBusMemAddr; simp [hPhase]
  have hBusS1 : rtlBusMemAddr s1 = none := by unfold rtlBusMemAddr; simp [s1]
  have hBusS3 : rtlBusMemAddr s3 = none := by unfold rtlBusMemAddr; simp [s3]
  refine ⟨?_, ?_, ?_⟩
  · change [rtlStepCtObs s, rtlStepCtObs (rtlStep s), rtlStepCtObs (rtlStep (rtlStep s)),
            rtlStepCtObs (rtlStep (rtlStep (rtlStep s)))] = _
    rw [hs1, hs2, hs3]
    unfold rtlStepCtObs
    rw [hs1, hs2, hs3, hs4]
    simp only [hBusS, hBusS1, s1, se, s3, s4, mkExecStateMmodeRom,
               beq_self_eq_true, ↓reduceIte,
               show (FsmPhase.decode == .fetch) = false by decide,
               show (FsmPhase.exec == .fetch) = false by decide,
               show (FsmPhase.wb == .fetch) = false by decide, Bool.false_eq_true]
    rfl
  · change (rtlStep (rtlStep (rtlStep (rtlStep s)))).arch = o.nextArch
    rw [hs1, hs2, hs3, hs4]
  · change (rtlStep (rtlStep (rtlStep (rtlStep s)))).phase = .fetch
    rw [hs1, hs2, hs3, hs4]

private theorem rtl_4cycles_trace_eq_of_exec (s1 s2 : SocState) (w : BitVec 32)
    (hPhase1 : s1.phase = .fetch) (hPhase2 : s2.phase = .fetch)
    (hPcEq : s1.arch.pc = s2.arch.pc)
    (hPriv1 : s1.arch.privMode = PRIV_M) (hPriv2 : s2.arch.privMode = PRIV_M)
    (hH1 : s1.arch.halted = false) (hH2 : s2.arch.halted = false)
    (hT1 : s1.arch.trapped = false) (hT2 : s2.arch.trapped = false)
    (hLo : 0x80000000 ≤ s1.arch.pc.toNat) (hHi : s1.arch.pc.toNat + 4 ≤ 0x80001000)
    (hPmpEq : s1.arch.pmpcfg0 = s2.arch.pmpcfg0)
    (hPmp1 : CtMModePmpReady s1.arch) (hPmp2 : CtMModePmpReady s2.arch)
    (hW1 : readU32 s1.arch.mem s1.arch.pc = w) (hW2 : readU32 s2.arch.mem s2.arch.pc = w)
    (hBus : rtlBusMemAddr (mkExecStateMmodeRom s1 w) = rtlBusMemAddr (mkExecStateMmodeRom s2 w))
    (hCtrl : RtlExecCtrlEq (execDatapath (mkExecStateMmodeRom s1 w))
                           (execDatapath (mkExecStateMmodeRom s2 w)))
    (hNextPc : (execDatapath (mkExecStateMmodeRom s1 w)).nextArch.pc =
               (execDatapath (mkExecStateMmodeRom s2 w)).nextArch.pc)
    (hNextPriv1 : (execDatapath (mkExecStateMmodeRom s1 w)).nextArch.privMode = PRIV_M)
    (hNextPriv2 : (execDatapath (mkExecStateMmodeRom s2 w)).nextArch.privMode = PRIV_M)
    (hNextPmpEq : (execDatapath (mkExecStateMmodeRom s1 w)).nextArch.pmpcfg0 =
                  (execDatapath (mkExecStateMmodeRom s2 w)).nextArch.pmpcfg0) :
    collectRtlCtTrace 4 s1 = collectRtlCtTrace 4 s2 := by
  have h1 := rtl_4cycles_mmode_rom_unfold s1 w hPhase1 hPriv1 hH1 hT1 hLo hHi hPmp1 hW1
  have h2 := rtl_4cycles_mmode_rom_unfold s2 w hPhase2 hPriv2 hH2 hT2
    (by rw [← hPcEq]; exact hLo) (by rw [← hPcEq]; exact hHi) hPmp2 hW2
  dsimp only at h1 h2
  rw [h1.1, h2.1]
  rcases hCtrl with ⟨hvce, hvwe, hvz, hmac, hc0, huv, hub⟩
  have hsv1 : ((execDatapath (mkExecStateMmodeRom s1 w)).nextArch.privMode != PRIV_M &&
               satpMode (execDatapath (mkExecStateMmodeRom s1 w)).nextArch.satp == SATP_MODE_SV39) = false := by
    rw [hNextPriv1]; simp [PRIV_M]
  have hsv2 : ((execDatapath (mkExecStateMmodeRom s2 w)).nextArch.privMode != PRIV_M &&
               satpMode (execDatapath (mkExecStateMmodeRom s2 w)).nextArch.satp == SATP_MODE_SV39) = false := by
    rw [hNextPriv2]; simp [PRIV_M]
  rw [hPcEq, hPmpEq, hBus, hvce, hvwe, hvz, hmac, hc0, huv, hub, hNextPc, hsv1, hsv2,
      hNextPriv1, hNextPriv2, hNextPmpEq]

private def ExecCtrlDefault (o : ExecOutcome) : Prop :=
  o.vaultCe = false ∧ o.vaultWe = false ∧ o.vaultZeroize = false ∧
  o.mac61Active = false ∧ o.custom0Active = false ∧
  o.uartTxValid = false ∧ o.uartTxByte = 0#8

private theorem execCtrlDefault_ite (c : Bool) {a b : ExecOutcome}
    (ha : ExecCtrlDefault a) (hb : ExecCtrlDefault b) : ExecCtrlDefault (if c then a else b) := by
  cases c
  · exact hb
  · exact ha

private theorem execCtrlEq_of_default {o1 o2 : ExecOutcome}
    (h1 : ExecCtrlDefault o1) (h2 : ExecCtrlDefault o2) : RtlExecCtrlEq o1 o2 :=
  ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, h1.2.2.1.trans h2.2.2.1.symm,
   h1.2.2.2.1.trans h2.2.2.2.1.symm, h1.2.2.2.2.1.trans h2.2.2.2.2.1.symm,
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1.symm, h1.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.symm⟩

private def isBaseCtAlu : Instr → Bool
  | .lui _ _ | .auipc _ _
  | .addi _ _ _ | .slti _ _ _ | .sltiu _ _ _ | .xori _ _ _ | .ori _ _ _ | .andi _ _ _
  | .slli _ _ _ | .srli _ _ _ | .srai _ _ _
  | .add _ _ _ | .sub _ _ _ | .sll _ _ _ | .slt _ _ _ | .sltu _ _ _ | .xor _ _ _
  | .srl _ _ _ | .sra _ _ _ | .or _ _ _ | .and _ _ _ => true
  | _ => false

private def isStage3CtAlu : Stage3Instr → Bool
  | .mul _ _ _ | .mulhu _ _ _
  | .addiw _ _ _ | .slliw _ _ _ | .srliw _ _ _ | .sraiw _ _ _
  | .addw _ _ _ | .subw _ _ _ | .sllw _ _ _ | .srlw _ _ _ | .sraw _ _ _ => true
  | .mulDiv op _ _ _ => op.isMul
  | .base b => isBaseCtAlu b
  | _ => false

private theorem isStage3CtAlu_of_isStraightLineCtAlu (w : BitVec 32)
    (h : isStraightLineCtAlu w = true) : isStage3CtAlu (decodeStage3 w) = true := by
  unfold isStraightLineCtAlu at h
  unfold isStage3CtAlu isBaseCtAlu
  generalize decodeStage3 w = i3 at h ⊢
  cases i3 with
  | base b => cases b <;> exact h
  | _ => exact h

private theorem execBaseInsn_ctAlu_ctrl (s : SocState) (stf : Stage3State)
    (nextPc : BitVec 64) (word : BitVec 32) (b : Instr) (h : isBaseCtAlu b = true) :
    ExecCtrlDefault (execBaseInsn s stf nextPc word b) := by
  cases b with
  | lui _ _ | auipc _ _
  | addi _ _ _ | slti _ _ _ | sltiu _ _ _ | xori _ _ _ | ori _ _ _ | andi _ _ _
  | slli _ _ _ | srli _ _ _ | srai _ _ _
  | add _ _ _ | sub _ _ _ | sll _ _ _ | slt _ _ _ | sltu _ _ _ | xor _ _ _
  | srl _ _ _ | sra _ _ _ | or _ _ _ | and _ _ _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ => cases h

private theorem execStage3Insn_ctAlu_ctrl (s : SocState) (stf : Stage3State)
    (nextPc : BitVec 64) (word : BitVec 32) (i3 : Stage3Instr) (h : isStage3CtAlu i3 = true) :
    ExecCtrlDefault (execStage3Insn s stf nextPc word i3) := by
  cases i3 with
  | mul _ _ _ | mulhu _ _ _ | mulDiv _ _ _ _
  | addiw _ _ _ | slliw _ _ _ | srliw _ _ _ | sraiw _ _ _
  | addw _ _ _ | subw _ _ _ | sllw _ _ _ | srlw _ _ _ | sraw _ _ _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | base b => exact execBaseInsn_ctAlu_ctrl s stf nextPc word b h
  | _ => cases h

private theorem rtlBusMemAddr_ctAlu_none (se : SocState) (i3 : Stage3Instr)
    (hDec : se.decOp = .stage3 i3) (h : isStage3CtAlu i3 = true) :
    rtlBusMemAddr se = none := by
  unfold rtlBusMemAddr
  rw [hDec]
  split
  · cases i3 with
    | base b =>
      cases b with
      | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _
      | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ => cases h
      | _ => rfl
    | _ => rfl
  · rfl

private theorem execDatapath_ctAlu_ctrl_and_bus (s : SocState) (w : BitVec 32)
    (hAlu : isStraightLineCtAlu w = true) :
    let se := mkExecStateMmodeRom s w
    rtlBusMemAddr se = none ∧ ExecCtrlDefault (execDatapath se) := by
  have hNotIll : decodeStage3 w ≠ .base (.illegal w) := by
    intro h; unfold isStraightLineCtAlu at hAlu; simp [h] at hAlu
  have hDecSoc := decodeSoc_eq_stage3_of_not_illegal w hNotIll
  have hS3 := isStage3CtAlu_of_isStraightLineCtAlu w hAlu
  refine ⟨rtlBusMemAddr_ctAlu_none (mkExecStateMmodeRom s w) (decodeStage3 w) hDecSoc hS3, ?_⟩
  unfold execDatapath mkExecStateMmodeRom
  rw [hDecSoc]
  exact execStage3Insn_ctAlu_ctrl _ _ _ _ (decodeStage3 w) hS3

private theorem execDatapath_jalr_ctrl_and_bus (s : SocState) (w : BitVec 32)
    (rd rs1 : BitVec 5) (imm12 : BitVec 12)
    (hDec : decodeStage3 w = .base (.jalr rd rs1 imm12)) :
    let se := mkExecStateMmodeRom s w
    rtlBusMemAddr se = none ∧ ExecCtrlDefault (execDatapath se) := by
  have hNotIll : decodeStage3 w ≠ .base (.illegal w) := by rw [hDec]; intro h; cases h
  have hDecSoc := decodeSoc_eq_stage3_of_not_illegal w hNotIll
  dsimp only
  unfold rtlBusMemAddr execDatapath mkExecStateMmodeRom
  rw [hDecSoc, hDec]
  exact ⟨by split <;> rfl, execCtrlDefault_ite _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem execDatapath_branch_ctrl_and_bus (s : SocState) (w : BitVec 32) (off : BitVec 64)
    (hBr : isBackBranchWithOff w off = true) :
    let se := mkExecStateMmodeRom s w
    rtlBusMemAddr se = none ∧ ExecCtrlDefault (execDatapath se) := by
  have hNotIll : decodeStage3 w ≠ .base (.illegal w) := by
    intro h; unfold isBackBranchWithOff at hBr; simp [h] at hBr
  have hDecSoc := decodeSoc_eq_stage3_of_not_illegal w hNotIll
  dsimp only
  unfold rtlBusMemAddr execDatapath mkExecStateMmodeRom
  rw [hDecSoc]
  dsimp only
  unfold isBackBranchWithOff at hBr
  cases hdec : decodeStage3 w with
  | base b =>
    rw [hdec] at hBr
    cases b with
    | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
      exact ⟨by split <;> rfl, execCtrlDefault_ite _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    | _ => simp at hBr
  | _ => simp [hdec] at hBr

private theorem execDatapath_ld_dram_ctrl_and_bus (s : SocState) (w : BitVec 32)
    (rd rs1 : BitVec 5) (imm12 : BitVec 12)
    (hPriv : s.arch.privMode = PRIV_M) (hH : s.arch.halted = false) (hT : s.arch.trapped = false)
    (hPmp : CtMModePmpReady s.arch) (hMprv : s.arch.mstatus.getLsbD 17 = false)
    (hDec : decodeStage3 w = .base (.ld rd rs1 imm12))
    (hDram : inDramRange (readReg3 s.arch rs1 + imm12.signExtend 64) 8 = true) :
    let se := mkExecStateMmodeRom s w
    let va := readReg3 s.arch rs1 + imm12.signExtend 64
    let o := execDatapath se
    rtlBusMemAddr se = some va ∧
    o.vaultCe = hwVaultCe PRIV_M va true ∧
    o.vaultWe = false ∧ o.vaultZeroize = false ∧
    o.mac61Active = false ∧ o.custom0Active = false ∧
    o.uartTxValid = false ∧ o.uartTxByte = 0#8 := by
  have hNotIll : decodeStage3 w ≠ .base (.illegal w) := by rw [hDec]; intro h; cases h
  have hDecSoc := decodeSoc_eq_stage3_of_not_illegal w hNotIll
  have hHT : s.arch.stopped = false := hH
  have hNoMmio : inSocMmio (readReg3 s.arch rs1 + imm12.signExtend 64) = false :=
    inDramRange_implies_not_socMmio _ hDram
  dsimp only
  constructor
  · unfold rtlBusMemAddr mkExecStateMmodeRom
    rw [hDecSoc, hDec]
    simp [hHT]
  · unfold execDatapath mkExecStateMmodeRom
    rw [hDecSoc, hDec]
    dsimp only [execStage3Insn, execBaseInsn, hwDoLoad]
    have hBump1 : bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 } = { s.arch with mcycle := s.arch.mcycle + 1 } := by
      unfold bumpWalk; simp [hPriv]
    have hBump2 : bumpDataWalk { s.arch with mcycle := s.arch.mcycle + 1 } = { s.arch with mcycle := s.arch.mcycle + 1 } := by
      unfold bumpDataWalk; rw [effectivePriv_of_mprv hMprv]; simp [hPriv]
    have hView : ({ s.arch with mcycle := s.arch.mcycle + 1 } : Stage3State).dataView = { s.arch with mcycle := s.arch.mcycle + 1 } := by
      unfold Stage3State.dataView; rw [effectivePriv_of_mprv hMprv]
    rw [hBump1, hBump2, hView]
    have hReg : readReg3 { s.arch with mcycle := s.arch.mcycle + 1 } rs1 = readReg3 s.arch rs1 := by
      unfold readReg3; split <;> rfl
    rw [hReg]
    have hPmp1' : CtMModePmpReady { s.arch with mcycle := s.arch.mcycle + 1 } :=
      ctMModePmpReady_of_pmpRegsEq (pmpRegsEq_refl s.arch) hPmp
    have hTrRead : translateStage3 { s.arch with mcycle := s.arch.mcycle + 1 }
        (readReg3 s.arch rs1 + imm12.signExtend 64) 8 .read =
        .ok (readReg3 s.arch rs1 + imm12.signExtend 64) :=
      translateStage3_read_mmode_pmpReady _ _ hPriv hDram hPmp1'
    rw [hTrRead]
    dsimp only [hwLoad64Phys]
    simp only [hPriv, beq_self_eq_true, hNoMmio, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hDram]
    by_cases hV : inVault (readReg3 s.arch rs1 + imm12.signExtend 64) = true
    · simp [hV, mkOutcome]
    · have hVf : inVault (readReg3 s.arch rs1 + imm12.signExtend 64) = false := Bool.eq_false_iff.mpr hV
      have hVceF : hwVaultCe PRIV_M (readReg3 s.arch rs1 + imm12.signExtend 64) true = false := by
        unfold hwVaultCe; simp [hVf]
      simp [hVf, hVceF, mkOutcome]

/-! ### Section 4: Cycle-Accurate RTL Soundness Theorems (Blocks, Leaves, Loops, `custom-0`) -/

private theorem rtl_step_ctStep_sound (m m' : TaintMask) (w : BitVec 32) (s1 s2 : SocState)
    (hLow : SocCtLowEquivPmp m s1 s2)
    (hPriv : s1.arch.privMode = PRIV_M) (hH : s1.arch.halted = false) (hT : s1.arch.trapped = false)
    (hLo : 0x80000000 ≤ s1.arch.pc.toNat) (hHi : s1.arch.pc.toNat + 4 ≤ 0x80001000)
    (hW1 : readU32 s1.arch.mem s1.arch.pc = w) (hW2 : readU32 s2.arch.mem s2.arch.pc = w)
    (hStepW : isStraightLineCtStep w = true)
    (hLdDram : ∀ rd rs1 imm, decodeStage3 w = .base (.ld rd rs1 imm) →
      inDramRange (readReg3 s1.arch rs1 + imm.signExtend 64) 8 = true)
    (hMprv : isStraightLineCtAlu w = true ∨ (s1.arch.mstatus.getLsbD 17 = false ∧ s2.arch.mstatus.getLsbD 17 = false))
    (hCt : checkInstrCt m w = some m') :
    collectRtlCtTrace 4 s1 = collectRtlCtTrace 4 s2 ∧
    SocCtLowEquivPmp m' (rtlRun 4 s1) (rtlRun 4 s2) ∧
    (rtlRun 4 s1).arch = stepStage3 s1.arch ∧
    (rtlRun 4 s2).arch = stepStage3 s2.arch ∧
    (rtlRun 4 s1).arch.pc = s1.arch.pc + 4#64 ∧
    (rtlRun 4 s1).arch.mem = s1.arch.mem ∧ (rtlRun 4 s2).arch.mem = s2.arch.mem ∧
    PmpRegsEq (rtlRun 4 s1).arch s1.arch ∧ PmpRegsEq (rtlRun 4 s2).arch s2.arch ∧
    (rtlRun 4 s1).arch.privMode = PRIV_M ∧
    (rtlRun 4 s1).arch.halted = false ∧ (rtlRun 4 s1).arch.trapped = false := by
  rcases hLow with ⟨hPh1, hPh2, hReg, hPmpEq, hPmp1, hPmp2⟩
  have hPriv2 : s2.arch.privMode = PRIV_M := hReg.2.2.1.symm.trans hPriv
  have hH2 : s2.arch.halted = false := hReg.2.2.2.1.symm.trans hH
  have hT2 : s2.arch.trapped = false := hReg.2.2.2.2.1.symm.trans hT
  have hLo2 : 0x80000000 ≤ s2.arch.pc.toNat := by rw [← hReg.1]; exact hLo
  have hHi2 : s2.arch.pc.toNat + 4 ≤ 0x80001000 := by rw [← hReg.1]; exact hHi
  have hU1 := rtl_4cycles_mmode_rom_unfold s1 w hPh1 hPriv hH hT hLo hHi hPmp1 hW1
  have hU2 := rtl_4cycles_mmode_rom_unfold s2 w hPh2 hPriv2 hH2 hT2 hLo2 hHi2 hPmp2 hW2
  dsimp only at hU1 hU2
  have hNoSd : ∀ rs1 rs2 imm, decodeStage3 w = .base (.sd rs1 rs2 imm) →
      inSocMmio (readReg3 s1.arch rs1 + imm.signExtend 64) = false := fun rs1 rs2 imm hdec => by
    exfalso; unfold isStraightLineCtStep isStraightLineCtAlu at hStepW; simp [hdec] at hStepW
  have hNoSd2 : ∀ rs1 rs2 imm, decodeStage3 w = .base (.sd rs1 rs2 imm) →
      inSocMmio (readReg3 s2.arch rs1 + imm.signExtend 64) = false := fun rs1 rs2 imm hdec => by
    exfalso; unfold isStraightLineCtStep isStraightLineCtAlu at hStepW; simp [hdec] at hStepW
  have hNoLd1 : ∀ rd rs1 imm, decodeStage3 w = .base (.ld rd rs1 imm) →
      inSocMmio (readReg3 s1.arch rs1 + imm.signExtend 64) = false := fun rd rs1 imm hdec =>
    inDramRange_implies_not_socMmio _ (hLdDram rd rs1 imm hdec)
  have hLdRs1Eq : ∀ rd rs1 imm, decodeStage3 w = .base (.ld rd rs1 imm) →
      readReg3 s1.arch rs1 = readReg3 s2.arch rs1 := fun rd rs1 imm hdec => by
    unfold checkInstrCt at hCt; simp only [hdec] at hCt
    by_cases hs : isSecretReg m rs1 = true
    · simp [hs] at hCt
    · exact hReg.2.2.2.2.2 rs1 (Bool.eq_false_iff.mpr hs)
  have hNoLd2 : ∀ rd rs1 imm, decodeStage3 w = .base (.ld rd rs1 imm) →
      inSocMmio (readReg3 s2.arch rs1 + imm.signExtend 64) = false := fun rd rs1 imm hdec => by
    rw [← hLdRs1Eq rd rs1 imm hdec]; exact hNoLd1 rd rs1 imm hdec
  -- Bridge architectural next-state through `RefinementProof.rtl_inst_refines_stepStage3`!
  have hStd1 := checkInstrCt_isStandardStage3Step s1 m m' w hPriv hLo hHi hPmp1 hW1 hCt hNoLd1 hNoSd
  have hStd2 := checkInstrCt_isStandardStage3Step s2 m m' w hPriv2 hLo2 hHi2 hPmp2 hW2 hCt hNoLd2 hNoSd2
  have hRef1 := rtl_inst_refines_stepStage3 s1 hPh1 hStd1
  have hRef2 := rtl_inst_refines_stepStage3 s2 hPh2 hStd2
  have hArchStep :
      RegLowEquiv m' (stepStage3 s1.arch) (stepStage3 s2.arch) ∧
      (stepStage3 s1.arch).pc = s1.arch.pc + 4#64 ∧
      (stepStage3 s1.arch).mem = s1.arch.mem ∧ (stepStage3 s2.arch).mem = s2.arch.mem ∧
      PmpRegsEq (stepStage3 s1.arch) s1.arch ∧ PmpRegsEq (stepStage3 s2.arch) s2.arch ∧
      (stepStage3 s1.arch).privMode = PRIV_M ∧
      (stepStage3 s1.arch).halted = false ∧ (stepStage3 s1.arch).trapped = false := by
    cases hAlu : isStraightLineCtAlu w with
    | true =>
      have hs := checkInstrCt_step_alu_sound_pmp m m' w s1.arch s2.arch hReg hPriv hH hT hLo hHi hPmp1 hPmp2 hW1 hW2 hAlu hCt
      exact hs.2
    | false =>
      cases hdec : decodeStage3 w with
      | base b =>
        cases b with
        | ld rd rs1 imm =>
          have hs := checkInstrCt_step_load_sound_pmp m m' w rd rs1 imm s1.arch s2.arch hReg hPriv hH hT hLo hHi
            hPmp1 hPmp2 hW1 hW2 hdec (hLdDram rd rs1 imm hdec) (hMprv.resolve_left (by simp [hAlu])).1
            (hMprv.resolve_left (by simp [hAlu])).2 hCt
          exact hs.2
        | _ => exfalso; unfold isStraightLineCtStep at hStepW; simp [hAlu, hdec] at hStepW
      | _ => exfalso; unfold isStraightLineCtStep at hStepW; simp [hAlu, hdec] at hStepW
  have hBusCtrl :
      rtlBusMemAddr (mkExecStateMmodeRom s1 w) = rtlBusMemAddr (mkExecStateMmodeRom s2 w) ∧
      RtlExecCtrlEq (execDatapath (mkExecStateMmodeRom s1 w))
                    (execDatapath (mkExecStateMmodeRom s2 w)) := by
    cases hAlu : isStraightLineCtAlu w with
    | true =>
      have c1 := execDatapath_ctAlu_ctrl_and_bus s1 w hAlu
      have c2 := execDatapath_ctAlu_ctrl_and_bus s2 w hAlu
      exact ⟨c1.1.trans c2.1.symm, execCtrlEq_of_default c1.2 c2.2⟩
    | false =>
      cases hdec : decodeStage3 w with
      | base b =>
        cases b with
        | ld rd rs1 imm =>
          have hRs1 := hLdRs1Eq rd rs1 imm hdec
          have hd1 := hLdDram rd rs1 imm hdec
          have hd2 : inDramRange (readReg3 s2.arch rs1 + imm.signExtend 64) 8 = true := by
            rw [← hRs1]; exact hd1
          have c1 := execDatapath_ld_dram_ctrl_and_bus s1 w rd rs1 imm hPriv hH hT hPmp1 (hMprv.resolve_left (by simp [hAlu])).1 hdec hd1
          have c2 := execDatapath_ld_dram_ctrl_and_bus s2 w rd rs1 imm hPriv2 hH2 hT2 hPmp2 (hMprv.resolve_left (by simp [hAlu])).2 hdec hd2
          dsimp only at c1 c2
          rw [← hRs1] at c2
          exact ⟨c1.1.trans c2.1.symm,
                 ⟨c1.2.1.trans c2.2.1.symm, c1.2.2.1.trans c2.2.2.1.symm,
                  c1.2.2.2.1.trans c2.2.2.2.1.symm, c1.2.2.2.2.1.trans c2.2.2.2.2.1.symm,
                  c1.2.2.2.2.2.1.trans c2.2.2.2.2.2.1.symm, c1.2.2.2.2.2.2.1.trans c2.2.2.2.2.2.2.1.symm,
                  c1.2.2.2.2.2.2.2.trans c2.2.2.2.2.2.2.2.symm⟩⟩
        | _ => exfalso; unfold isStraightLineCtStep at hStepW; simp [hAlu, hdec] at hStepW
      | _ => exfalso; unfold isStraightLineCtStep at hStepW; simp [hAlu, hdec] at hStepW
  have hO1Eq : (execDatapath (mkExecStateMmodeRom s1 w)).nextArch = stepStage3 s1.arch :=
    hU1.2.1.symm.trans hRef1.1
  have hO2Eq : (execDatapath (mkExecStateMmodeRom s2 w)).nextArch = stepStage3 s2.arch :=
    hU2.2.1.symm.trans hRef2.1
  have hNextPmpEq : (execDatapath (mkExecStateMmodeRom s1 w)).nextArch.pmpcfg0 =
                    (execDatapath (mkExecStateMmodeRom s2 w)).nextArch.pmpcfg0 := by
    rw [hO1Eq, hO2Eq, hArchStep.2.2.2.2.1.1, hArchStep.2.2.2.2.2.1.1, hPmpEq]
  have hTrace := rtl_4cycles_trace_eq_of_exec s1 s2 w hPh1 hPh2 hReg.1 hPriv hPriv2 hH hH2 hT hT2
    hLo hHi hPmpEq hPmp1 hPmp2 hW1 hW2 hBusCtrl.1 hBusCtrl.2
    (by rw [hO1Eq, hO2Eq]; exact hArchStep.1.1)
    (by rw [hO1Eq]; exact hArchStep.2.2.2.2.2.2.1)
    (by rw [hO2Eq]; exact hArchStep.1.2.2.1.symm.trans hArchStep.2.2.2.2.2.2.1)
    hNextPmpEq
  have hPmpEq1 : PmpRegsEq (rtlRun 4 s1).arch s1.arch := by rw [hRef1.1]; exact hArchStep.2.2.2.2.1
  have hPmpEq2 : PmpRegsEq (rtlRun 4 s2).arch s2.arch := by rw [hRef2.1]; exact hArchStep.2.2.2.2.2.1
  refine ⟨hTrace, ⟨hRef1.2, hRef2.2, ?_, ?_, ctMModePmpReady_of_pmpRegsEq hPmpEq1 hPmp1,
          ctMModePmpReady_of_pmpRegsEq hPmpEq2 hPmp2⟩, hRef1.1, hRef2.1, ?_, ?_, ?_, hPmpEq1, hPmpEq2, ?_, ?_, ?_⟩
  · rw [hRef1.1, hRef2.1]; exact hArchStep.1
  · rw [hPmpEq1.1, hPmpEq2.1, hPmpEq]
  · rw [hRef1.1]; exact hArchStep.2.1
  · rw [hRef1.1]; exact hArchStep.2.2.1
  · rw [hRef2.1]; exact hArchStep.2.2.2.1
  · rw [hRef1.1]; exact hArchStep.2.2.2.2.2.2.1
  · rw [hRef1.1]; exact hArchStep.2.2.2.2.2.2.2.1
  · rw [hRef1.1]; exact hArchStep.2.2.2.2.2.2.2.2

/-- **Generalized Headline Theorem 1 (`rtl_checkBlockCt_trace_sound_pmp`):**
    Any straight-line constant-time block (`ALU + ld`, zero internal branches) certified by
    `PhysProofISA.ConstTime.checkBlockCt` executes over `4 * ws.length` synchronous clock cycles
    on `SocCore` RTL under ANY active M-mode PMP configuration (`SocCtLowEquivPmp`: unlocked PMP,
    locked Stage-1 PMP, or 7-entry locked Stage-3 `stage3PmpActive` with Bare or live Sv39 `satp`)
    with BIT-IDENTICAL cycle-by-cycle `collectRtlCtTrace`, preserved PMP CSRs (`PmpRegsEq`),
    architectural refinement to `runStage3`, and preserved `SocCtLowEquivPmp m'`. -/
theorem rtl_checkBlockCt_trace_sound_pmp (ws : List (BitVec 32)) :
    ∀ (m m' : TaintMask) (s1 s2 : SocState),
      SocCtLowEquivPmp m s1 s2 →
      s1.arch.privMode = PRIV_M → s1.arch.halted = false → s1.arch.trapped = false →
      0x80000000 ≤ s1.arch.pc.toNat → s1.arch.pc.toNat + 4 * ws.length ≤ 0x80001000 →
      ctCodeAt s1.arch.mem s1.arch.pc ws → ctCodeAt s2.arch.mem s2.arch.pc ws →
      ws.all isStraightLineCtStep = true →
      CtLoadsInDram ws s1.arch →
      (ws.all isStraightLineCtAlu = true ∨ (s1.arch.mstatus.getLsbD 17 = false ∧ s2.arch.mstatus.getLsbD 17 = false)) →
      checkBlockCt ws m = some m' →
      collectRtlCtTrace (4 * ws.length) s1 = collectRtlCtTrace (4 * ws.length) s2 ∧
      SocCtLowEquivPmp m' (rtlRun (4 * ws.length) s1) (rtlRun (4 * ws.length) s2) ∧
      (rtlRun (4 * ws.length) s1).arch = runStage3 ws.length s1.arch ∧
      (rtlRun (4 * ws.length) s2).arch = runStage3 ws.length s2.arch ∧
      (rtlRun (4 * ws.length) s1).arch.pc = s1.arch.pc + BitVec.ofNat 64 (4 * ws.length) ∧
      (rtlRun (4 * ws.length) s1).arch.mem = s1.arch.mem ∧
      (rtlRun (4 * ws.length) s2).arch.mem = s2.arch.mem ∧
      PmpRegsEq (rtlRun (4 * ws.length) s1).arch s1.arch ∧
      PmpRegsEq (rtlRun (4 * ws.length) s2).arch s2.arch ∧
      (rtlRun (4 * ws.length) s1).arch.privMode = PRIV_M ∧
      (rtlRun (4 * ws.length) s1).arch.halted = false ∧
      (rtlRun (4 * ws.length) s1).arch.trapped = false := by
  induction ws with
  | nil =>
    intro m m' s1 s2 hLow hPriv hH hT _ _ _ _ _ _ _ hCt
    unfold checkBlockCt at hCt; cases hCt
    exact ⟨rfl, hLow, rfl, rfl, by simp [rtlRun], rfl, rfl,
           pmpRegsEq_refl s1.arch, pmpRegsEq_refl s2.arch, hPriv, hH, hT⟩
  | cons w rest ih =>
    intro m m' s1 s2 hLow hPriv hH hT hLo hHi hCode1 hCode2 hAll hDram hMprv hCt
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases checkBlockCt_cons_step hAll.1 hCt with ⟨m1, hStepCt, hRestCt⟩
    have hW1 : readU32 s1.arch.mem s1.arch.pc = w := by simpa using hCode1 0 w rfl
    have hW2 : readU32 s2.arch.mem s2.arch.pc = w := by simpa using hCode2 0 w rfl
    have hLd0 : ∀ rd rs1 imm, decodeStage3 w = .base (.ld rd rs1 imm) →
        inDramRange (readReg3 s1.arch rs1 + imm.signExtend 64) 8 = true :=
      fun rd rs1 imm hdec => hDram 0 w rd rs1 imm rfl hdec
    have hSt := rtl_step_ctStep_sound m m1 w s1 s2 hLow hPriv hH hT hLo (by simp at hHi; omega)
      hW1 hW2 hAll.1 hLd0 (hMprv.imp (fun h => by simp only [List.all_cons, Bool.and_eq_true] at h; exact h.1) id) hStepCt
    have hCodeRest1 : ctCodeAt (rtlRun 4 s1).arch.mem (rtlRun 4 s1).arch.pc rest := by
      rw [hSt.2.2.2.2.2.1, hSt.2.2.2.2.1]
      intro i wi hwi
      have ha : s1.arch.pc + 4#64 + BitVec.ofNat 64 (4 * i) = s1.arch.pc + BitVec.ofNat 64 (4 * (i + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [ha]; exact hCode1 (i + 1) wi hwi
    have hCodeRest2 : ctCodeAt (rtlRun 4 s2).arch.mem (rtlRun 4 s2).arch.pc rest := by
      rw [hSt.2.2.2.2.2.2.1, ← hSt.2.1.2.2.1.1, hSt.2.2.2.2.1, hLow.2.2.1.1]
      intro i wi hwi
      have ha : s2.arch.pc + 4#64 + BitVec.ofNat 64 (4 * i) = s2.arch.pc + BitVec.ofNat 64 (4 * (i + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [ha]; exact hCode2 (i + 1) wi hwi
    have hDramRest : CtLoadsInDram rest (rtlRun 4 s1).arch := by
      rw [hSt.2.2.1]
      exact fun i wi rd rs1 imm hwi hdec => hDram (i + 1) wi rd rs1 imm hwi hdec
    have hPcNextNat : (rtlRun 4 s1).arch.pc.toNat = s1.arch.pc.toNat + 4 := by
      rw [hSt.2.2.2.2.1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; simp at hHi; omega
    have hRec := ih m1 m' (rtlRun 4 s1) (rtlRun 4 s2) hSt.2.1
      hSt.2.2.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2.2.2.2
      (by omega) (by simp at hHi; omega) hCodeRest1 hCodeRest2 hAll.2 hDramRest
      (hMprv.imp (fun h => by simp only [List.all_cons, Bool.and_eq_true] at h; exact h.2) fun hM => by
        rw [hSt.2.2.1, hSt.2.2.2.1]
        exact ⟨checkInstrCt_step_mprv m m1 w s1.arch hStepCt hPriv hLo (by simp at hHi; omega) hLow.2.2.2.2.1 hW1 hM.1,
          checkInstrCt_step_mprv m m1 w s2.arch hStepCt (hLow.2.2.1.2.2.1.symm.trans hPriv) (hLow.2.2.1.1 ▸ hLo)
            (by rw [← hLow.2.2.1.1]; simp at hHi; omega) hLow.2.2.2.2.2 hW2 hM.2⟩) hRestCt
    have hMul : 4 * (w :: rest).length = 4 + 4 * rest.length := by simp [Nat.mul_add, Nat.add_comm]
    rw [hMul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [collectRtlCtTrace_add 4 (4 * rest.length) s1, collectRtlCtTrace_add 4 (4 * rest.length) s2,
          hSt.1, hRec.1]
    · rw [rtlRun_add 4 (4 * rest.length) s1, rtlRun_add 4 (4 * rest.length) s2]; exact hRec.2.1
    · rw [rtlRun_add 4 (4 * rest.length) s1, hRec.2.2.1, hSt.2.2.1]; rfl
    · rw [rtlRun_add 4 (4 * rest.length) s2, hRec.2.2.2.1, hSt.2.2.2.1]; rfl
    · rw [rtlRun_add 4 (4 * rest.length) s1, hRec.2.2.2.2.1, hSt.2.2.2.2.1]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [rtlRun_add 4 (4 * rest.length) s1, hRec.2.2.2.2.2.1, hSt.2.2.2.2.2.1]
    · rw [rtlRun_add 4 (4 * rest.length) s2, hRec.2.2.2.2.2.2.1, hSt.2.2.2.2.2.2.1]
    · rw [rtlRun_add 4 (4 * rest.length) s1]
      exact pmpRegsEq_trans hRec.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.1
    · rw [rtlRun_add 4 (4 * rest.length) s2]
      exact pmpRegsEq_trans hRec.2.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2.1
    · rw [rtlRun_add 4 (4 * rest.length) s1]; exact hRec.2.2.2.2.2.2.2.2.2.1
    · rw [rtlRun_add 4 (4 * rest.length) s1]; exact hRec.2.2.2.2.2.2.2.2.2.2.1
    · rw [rtlRun_add 4 (4 * rest.length) s1]; exact hRec.2.2.2.2.2.2.2.2.2.2.2

/-- **Headline Theorem 1 (`rtl_checkBlockCt_trace_sound`):**
    Any straight-line constant-time block (`ALU + ld`, zero internal branches) certified by
    `PhysProofISA.ConstTime.checkBlockCt` executes over `4 * ws.length` synchronous clock cycles
    on `SocCore` RTL with BIT-IDENTICAL cycle-by-cycle `collectRtlCtTrace`, architectural
    refinement `(rtlRun (4 * ws.length) s).arch = runStage3 ws.length s.arch`, and preserved
    `SocCtLowEquiv m'`. -/
theorem rtl_checkBlockCt_trace_sound (ws : List (BitVec 32)) :
    ∀ (m m' : TaintMask) (s1 s2 : SocState),
      SocCtLowEquiv m s1 s2 →
      s1.arch.privMode = PRIV_M → s1.arch.halted = false → s1.arch.trapped = false →
      0x80000000 ≤ s1.arch.pc.toNat → s1.arch.pc.toNat + 4 * ws.length ≤ 0x80001000 →
      ctCodeAt s1.arch.mem s1.arch.pc ws → ctCodeAt s2.arch.mem s2.arch.pc ws →
      ws.all isStraightLineCtStep = true →
      CtLoadsInDram ws s1.arch →
      (ws.all isStraightLineCtAlu = true ∨ (s1.arch.mstatus.getLsbD 17 = false ∧ s2.arch.mstatus.getLsbD 17 = false)) →
      checkBlockCt ws m = some m' →
      collectRtlCtTrace (4 * ws.length) s1 = collectRtlCtTrace (4 * ws.length) s2 ∧
      SocCtLowEquiv m' (rtlRun (4 * ws.length) s1) (rtlRun (4 * ws.length) s2) ∧
      (rtlRun (4 * ws.length) s1).arch = runStage3 ws.length s1.arch ∧
      (rtlRun (4 * ws.length) s2).arch = runStage3 ws.length s2.arch ∧
      (rtlRun (4 * ws.length) s1).arch.pc = s1.arch.pc + BitVec.ofNat 64 (4 * ws.length) ∧
      (rtlRun (4 * ws.length) s1).arch.mem = s1.arch.mem ∧
      (rtlRun (4 * ws.length) s2).arch.mem = s2.arch.mem ∧
      (rtlRun (4 * ws.length) s1).arch.privMode = PRIV_M ∧
      (rtlRun (4 * ws.length) s1).arch.halted = false ∧
      (rtlRun (4 * ws.length) s1).arch.trapped = false := by
  intro m m' s1 s2 hLow hPriv hH hT hLo hHi hCode1 hCode2 hAll hDram hMprv hCt
  have h := rtl_checkBlockCt_trace_sound_pmp ws m m' s1 s2 (socCtLowEquivPmp_of_socCtLowEquiv hLow)
    hPriv hH hT hLo hHi hCode1 hCode2 hAll hDram hMprv hCt
  exact ⟨h.1, ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.1,
               h.2.2.2.2.2.2.2.1.1.trans hLow.2.2.2.1,
               h.2.2.2.2.2.2.2.2.1.1.trans hLow.2.2.2.2⟩,
         h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
         h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Generalized Headline Theorem 2 (`rtl_checkLeafCt_trace_sound_pmp`):**
    Any `ret`/`jalr`-terminated branchless leaf function `pre ++ [retWord]` certified by
    `PhysProofISA.ConstTime.checkBlockCt` executes over `4 * (pre.length + 1)` synchronous clock
    cycles on `SocCore` RTL under ANY active M-mode PMP configuration (`SocCtLowEquivPmp`:
    unlocked PMP, Stage-1 locked PMP, or 7-entry locked Stage-3 `stage3PmpActive` with Bare or
    live Sv39 `satp`) with BIT-IDENTICAL cycle-by-cycle `collectRtlCtTrace`, preserved PMP CSRs
    (`PmpRegsEq`), and exact architectural refinement to `runStage3`. The return address is a multiple
    of 4 (`hRetAl`), as the ABI requires; the core traps on any other, and the trace then shows the
    trap vector. -/
theorem rtl_checkLeafCt_trace_sound_pmp (pre : List (BitVec 32)) (retWord : BitVec 32)
    (rd rs1 : BitVec 5) (imm12 : BitVec 12) (m m' : TaintMask) (s1 s2 : SocState)
    (hLow : SocCtLowEquivPmp m s1 s2)
    (hPriv : s1.arch.privMode = PRIV_M) (hH : s1.arch.halted = false) (hT : s1.arch.trapped = false)
    (hLo : 0x80000000 ≤ s1.arch.pc.toNat) (hHi : s1.arch.pc.toNat + 4 * (pre.length + 1) ≤ 0x80001000)
    (hCode1 : ctCodeAt s1.arch.mem s1.arch.pc (pre ++ [retWord]))
    (hCode2 : ctCodeAt s2.arch.mem s2.arch.pc (pre ++ [retWord]))
    (hPreAlu : pre.all isStraightLineCtAlu = true)
    (hRetDec : decodeStage3 retWord = .base (.jalr rd rs1 imm12))
    (hRetAl : jumpMisaligned ((readReg3 (runStage3 pre.length s1.arch) rs1 + imm12.signExtend 64) &&& ~~~1#64) = false)
    (hCt : checkBlockCt (pre ++ [retWord]) m = some m') :
    collectRtlCtTrace (4 * (pre.length + 1)) s1 = collectRtlCtTrace (4 * (pre.length + 1)) s2 ∧
    SocCtLowEquivPmp m' (rtlRun (4 * (pre.length + 1)) s1) (rtlRun (4 * (pre.length + 1)) s2) ∧
    (rtlRun (4 * (pre.length + 1)) s1).arch = runStage3 (pre.length + 1) s1.arch ∧
    (rtlRun (4 * (pre.length + 1)) s2).arch = runStage3 (pre.length + 1) s2.arch ∧
    PmpRegsEq (rtlRun (4 * (pre.length + 1)) s1).arch s1.arch ∧
    PmpRegsEq (rtlRun (4 * (pre.length + 1)) s2).arch s2.arch := by
  rcases checkBlockCt_append_singleton pre retWord m m' hPreAlu hCt with ⟨mMid, hPreCt, hRetCt⟩
  have hPreStep : pre.all isStraightLineCtStep = true := by
    rw [List.all_eq_true] at hPreAlu ⊢
    intro x hx; simp [isStraightLineCtStep, hPreAlu x hx]
  have hNoLoads : CtLoadsInDram pre s1.arch := fun i wi rdi rs1i immi hwi hdec => by
    exfalso
    have hMem : wi ∈ pre := List.mem_of_getElem? hwi
    rw [List.all_eq_true] at hPreAlu
    have hA := hPreAlu wi hMem
    unfold isStraightLineCtAlu at hA; simp [hdec] at hA
  have hCodePre1 : ctCodeAt s1.arch.mem s1.arch.pc pre := fun i wi hwi =>
    hCode1 i wi (by rw [List.getElem?_append_left (by
      have := List.getElem?_eq_some_iff.mp hwi; rcases this with ⟨h, _⟩; exact h)]; exact hwi)
  have hCodePre2 : ctCodeAt s2.arch.mem s2.arch.pc pre := fun i wi hwi =>
    hCode2 i wi (by rw [List.getElem?_append_left (by
      have := List.getElem?_eq_some_iff.mp hwi; rcases this with ⟨h, _⟩; exact h)]; exact hwi)
  have hPre := rtl_checkBlockCt_trace_sound_pmp pre m mMid s1 s2 hLow hPriv hH hT hLo (by omega)
    hCodePre1 hCodePre2 hPreStep hNoLoads (.inl hPreAlu) hPreCt
  let e1 := rtlRun (4 * pre.length) s1
  let e2 := rtlRun (4 * pre.length) s2
  have hRetW1 : readU32 e1.arch.mem e1.arch.pc = retWord := by
    rw [hPre.2.2.2.2.2.1, hPre.2.2.2.2.1]; exact hCode1 pre.length retWord (by simp)
  have hRetW2 : readU32 e2.arch.mem e2.arch.pc = retWord := by
    rw [hPre.2.2.2.2.2.2.1, ← hPre.2.1.2.2.1.1, hPre.2.2.2.2.1, hLow.2.2.1.1]
    exact hCode2 pre.length retWord (by simp)
  have hE1PcNat : e1.arch.pc.toNat = s1.arch.pc.toNat + 4 * pre.length := by
    rw [hPre.2.2.2.2.1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases hPre.2.1 with ⟨hPh1, hPh2, hRegMid, hPmpEqE, hPmp1, hPmp2⟩
  have hPriv1 := hPre.2.2.2.2.2.2.2.2.2.1
  have hH1 := hPre.2.2.2.2.2.2.2.2.2.2.1
  have hT1 := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hPriv2 : e2.arch.privMode = PRIV_M := hRegMid.2.2.1.symm.trans hPriv1
  have hH2 : e2.arch.halted = false := hRegMid.2.2.2.1.symm.trans hH1
  have hT2 : e2.arch.trapped = false := hRegMid.2.2.2.2.1.symm.trans hT1
  have hLoE : 0x80000000 ≤ e1.arch.pc.toNat := by omega
  have hHiE : e1.arch.pc.toNat + 4 ≤ 0x80001000 := by omega
  have hStd1 := checkInstrCt_isStandardStage3Step e1 mMid m' retWord hPriv1 hLoE hHiE hPmp1 hRetW1 hRetCt
    (fun _ _ _ h => by rw [hRetDec] at h; cases h) (fun _ _ _ h => by rw [hRetDec] at h; cases h)
  have hStd2 := checkInstrCt_isStandardStage3Step e2 mMid m' retWord hPriv2
    (by rw [← hRegMid.1]; exact hLoE) (by rw [← hRegMid.1]; exact hHiE) hPmp2 hRetW2 hRetCt
    (fun _ _ _ h => by rw [hRetDec] at h; cases h) (fun _ _ _ h => by rw [hRetDec] at h; cases h)
  have hRef1 := rtl_inst_refines_stepStage3 e1 hPh1 hStd1
  have hRef2 := rtl_inst_refines_stepStage3 e2 hPh2 hStd2
  have hJalr := checkInstrCt_step_jalr_sound_pmp mMid m' retWord rd rs1 imm12 e1.arch e2.arch
    hRegMid hPriv1 hH1 hT1 hLoE hHiE hPmp1 hPmp2 hRetW1 hRetW2 hRetDec hRetCt
  have hJalrLow := hJalr.2.1 (by rw [hPre.2.2.1]; exact hRetAl)
  have hU1 := rtl_4cycles_mmode_rom_unfold e1 retWord hPh1 hPriv1 hH1 hT1 hLoE hHiE hPmp1 hRetW1
  have hU2 := rtl_4cycles_mmode_rom_unfold e2 retWord hPh2 hPriv2 hH2 hT2
    (by rw [← hRegMid.1]; exact hLoE) (by rw [← hRegMid.1]; exact hHiE) hPmp2 hRetW2
  dsimp only at hU1 hU2
  have hO1Eq : (execDatapath (mkExecStateMmodeRom e1 retWord)).nextArch = stepStage3 e1.arch :=
    hU1.2.1.symm.trans hRef1.1
  have hO2Eq : (execDatapath (mkExecStateMmodeRom e2 retWord)).nextArch = stepStage3 e2.arch :=
    hU2.2.1.symm.trans hRef2.1
  have hC1 := execDatapath_jalr_ctrl_and_bus e1 retWord rd rs1 imm12 hRetDec
  have hC2 := execDatapath_jalr_ctrl_and_bus e2 retWord rd rs1 imm12 hRetDec
  have hNextPmpEq : (execDatapath (mkExecStateMmodeRom e1 retWord)).nextArch.pmpcfg0 =
                    (execDatapath (mkExecStateMmodeRom e2 retWord)).nextArch.pmpcfg0 := by
    rw [hO1Eq, hO2Eq, hJalr.2.2.1.1, hJalr.2.2.2.1.1, hPmpEqE]
  have hRetTrace := rtl_4cycles_trace_eq_of_exec e1 e2 retWord hPh1 hPh2 hRegMid.1 hPriv1 hPriv2
    hH1 hH2 hT1 hT2 hLoE hHiE hPmpEqE hPmp1 hPmp2 hRetW1 hRetW2
    (hC1.1.trans hC2.1.symm) (execCtrlEq_of_default hC1.2 hC2.2)
    (by rw [hO1Eq, hO2Eq]; exact hJalrLow.1)
    (by rw [hO1Eq]; exact hJalr.2.2.2.2)
    (by rw [hO2Eq]; exact hJalrLow.2.2.1.symm.trans hJalr.2.2.2.2)
    hNextPmpEq
  have hSplit : 4 * (pre.length + 1) = 4 * pre.length + 4 := by omega
  have hPmpEnd1 : PmpRegsEq (rtlRun 4 e1).arch s1.arch :=
    pmpRegsEq_trans (by rw [hRef1.1]; exact hJalr.2.2.1) hPre.2.2.2.2.2.2.2.1
  have hPmpEnd2 : PmpRegsEq (rtlRun 4 e2).arch s2.arch :=
    pmpRegsEq_trans (by rw [hRef2.1]; exact hJalr.2.2.2.1) hPre.2.2.2.2.2.2.2.2.1
  rw [hSplit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [collectRtlCtTrace_add (4 * pre.length) 4 s1, collectRtlCtTrace_add (4 * pre.length) 4 s2,
        hPre.1, hRetTrace]
  · rw [rtlRun_add (4 * pre.length) 4 s1, rtlRun_add (4 * pre.length) 4 s2]
    exact ⟨hRef1.2, hRef2.2, by rw [hRef1.1, hRef2.1]; exact hJalrLow,
           by rw [hPmpEnd1.1, hPmpEnd2.1, hLow.2.2.2.1],
           ctMModePmpReady_of_pmpRegsEq hPmpEnd1 hLow.2.2.2.2.1,
           ctMModePmpReady_of_pmpRegsEq hPmpEnd2 hLow.2.2.2.2.2⟩
  · rw [rtlRun_add (4 * pre.length) 4 s1, runStage3_add pre.length 1 s1.arch, hRef1.1, hPre.2.2.1]; rfl
  · rw [rtlRun_add (4 * pre.length) 4 s2, runStage3_add pre.length 1 s2.arch, hRef2.1, hPre.2.2.2.1]; rfl
  · rw [rtlRun_add (4 * pre.length) 4 s1]; exact hPmpEnd1
  · rw [rtlRun_add (4 * pre.length) 4 s2]; exact hPmpEnd2

/-- **Headline Theorem 2 (`rtl_checkLeafCt_trace_sound`):**
    Any `ret`/`jalr`-terminated branchless leaf function `pre ++ [retWord]` certified by
    `PhysProofISA.ConstTime.checkBlockCt` (including `rustc` OTP, `rustc` `wc_mac_block`,
    `wcMac61Routine`, and all superoptimized RV64 kernels) executes over `4 * (pre.length + 1)`
    synchronous clock cycles on `SocCore` RTL with BIT-IDENTICAL cycle-by-cycle `collectRtlCtTrace`
    (including the final `.wb` return-target PC) and exact architectural refinement to `runStage3`. -/
theorem rtl_checkLeafCt_trace_sound (pre : List (BitVec 32)) (retWord : BitVec 32)
    (rd rs1 : BitVec 5) (imm12 : BitVec 12) (m m' : TaintMask) (s1 s2 : SocState)
    (hLow : SocCtLowEquiv m s1 s2)
    (hPriv : s1.arch.privMode = PRIV_M) (hH : s1.arch.halted = false) (hT : s1.arch.trapped = false)
    (hLo : 0x80000000 ≤ s1.arch.pc.toNat) (hHi : s1.arch.pc.toNat + 4 * (pre.length + 1) ≤ 0x80001000)
    (hCode1 : ctCodeAt s1.arch.mem s1.arch.pc (pre ++ [retWord]))
    (hCode2 : ctCodeAt s2.arch.mem s2.arch.pc (pre ++ [retWord]))
    (hPreAlu : pre.all isStraightLineCtAlu = true)
    (hRetDec : decodeStage3 retWord = .base (.jalr rd rs1 imm12))
    (hRetAl : jumpMisaligned ((readReg3 (runStage3 pre.length s1.arch) rs1 + imm12.signExtend 64) &&& ~~~1#64) = false)
    (hCt : checkBlockCt (pre ++ [retWord]) m = some m') :
    collectRtlCtTrace (4 * (pre.length + 1)) s1 = collectRtlCtTrace (4 * (pre.length + 1)) s2 ∧
    SocCtLowEquiv m' (rtlRun (4 * (pre.length + 1)) s1) (rtlRun (4 * (pre.length + 1)) s2) ∧
    (rtlRun (4 * (pre.length + 1)) s1).arch = runStage3 (pre.length + 1) s1.arch ∧
    (rtlRun (4 * (pre.length + 1)) s2).arch = runStage3 (pre.length + 1) s2.arch := by
  have h := rtl_checkLeafCt_trace_sound_pmp pre retWord rd rs1 imm12 m m' s1 s2
    (socCtLowEquivPmp_of_socCtLowEquiv hLow) hPriv hH hT hLo hHi hCode1 hCode2 hPreAlu hRetDec hRetAl hCt
  exact ⟨h.1, ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.1,
               h.2.2.2.2.1.1.trans hLow.2.2.2.1, h.2.2.2.2.2.1.trans hLow.2.2.2.2⟩,
         h.2.2.1, h.2.2.2.1⟩

/-- **Locked Stage-3 PMP Leaf RTL CT Corollary (`rtl_checkLeafCt_trace_sound_stage3Pmp`):**
    Direct specialization of `rtl_checkLeafCt_trace_sound_pmp` to active 7-entry locked Stage-3
    PMP (`stage3PmpActive`, `pmpLockBits = 0x7C`) with arbitrary `satp` (Bare or live Sv39). -/
theorem rtl_checkLeafCt_trace_sound_stage3Pmp (pre : List (BitVec 32)) (retWord : BitVec 32)
    (rd rs1 : BitVec 5) (imm12 : BitVec 12) (m m' : TaintMask) (s1 s2 : SocState)
    (hPh1 : s1.phase = .fetch) (hPh2 : s2.phase = .fetch)
    (hReg : RegLowEquiv m s1.arch s2.arch)
    (hPmp1 : stage3PmpActive s1.arch) (hPmp2 : stage3PmpActive s2.arch)
    (hPriv : s1.arch.privMode = PRIV_M) (hH : s1.arch.halted = false) (hT : s1.arch.trapped = false)
    (hLo : 0x80000000 ≤ s1.arch.pc.toNat) (hHi : s1.arch.pc.toNat + 4 * (pre.length + 1) ≤ 0x80001000)
    (hCode1 : ctCodeAt s1.arch.mem s1.arch.pc (pre ++ [retWord]))
    (hCode2 : ctCodeAt s2.arch.mem s2.arch.pc (pre ++ [retWord]))
    (hPreAlu : pre.all isStraightLineCtAlu = true)
    (hRetDec : decodeStage3 retWord = .base (.jalr rd rs1 imm12))
    (hRetAl : jumpMisaligned ((readReg3 (runStage3 pre.length s1.arch) rs1 + imm12.signExtend 64) &&& ~~~1#64) = false)
    (hCt : checkBlockCt (pre ++ [retWord]) m = some m') :
    collectRtlCtTrace (4 * (pre.length + 1)) s1 = collectRtlCtTrace (4 * (pre.length + 1)) s2 ∧
    SocCtLowEquivPmp m' (rtlRun (4 * (pre.length + 1)) s1) (rtlRun (4 * (pre.length + 1)) s2) ∧
    stage3PmpActive (rtlRun (4 * (pre.length + 1)) s1).arch ∧
    stage3PmpActive (rtlRun (4 * (pre.length + 1)) s2).arch ∧
    (rtlRun (4 * (pre.length + 1)) s1).arch = runStage3 (pre.length + 1) s1.arch ∧
    (rtlRun (4 * (pre.length + 1)) s2).arch = runStage3 (pre.length + 1) s2.arch := by
  have h := rtl_checkLeafCt_trace_sound_pmp pre retWord rd rs1 imm12 m m' s1 s2
    (socCtLowEquivPmp_of_stage3PmpActive hPh1 hPh2 hReg hPmp1 hPmp2)
    hPriv hH hT hLo hHi hCode1 hCode2 hPreAlu hRetDec hRetAl hCt
  exact ⟨h.1, h.2.1,
         stage3PmpActive_of_pmpRegsEq h.2.2.2.2.1 hPmp1,
         stage3PmpActive_of_pmpRegsEq h.2.2.2.2.2 hPmp2,
         h.2.2.1, h.2.2.2.1⟩

/-- **Generalized Headline Theorem 3 (`rtl_checkLoopCt_trace_sound_pmp`):**
    Any multi-iteration loop `preBody ++ [backBranch]` certified by `PhysProofISA.ConstTime.checkLoopCt`
    executes over `4 * (iters * (preBody.length + 1))` synchronous clock cycles on `SocCore` RTL
    under ANY active M-mode PMP configuration (`SocCtLowEquivPmp`: unlocked PMP, Stage-1 locked PMP,
    or 7-entry locked Stage-3 `stage3PmpActive` with Bare or live Sv39 `satp`) with BIT-IDENTICAL
    cycle-by-cycle `collectRtlCtTrace`, preserved `SocCtLowEquivPmp mInv`, preserved PMP CSRs
    (`PmpRegsEq`), and exact architectural refinement to `runStage3`. The loop starts at a multiple of 4
    (`hAlign`), as every instruction the core reaches does (`stepStage3_pc_aligned`). -/
theorem rtl_checkLoopCt_trace_sound_pmp (mInit mInv : TaintMask) (preBody : List (BitVec 32))
    (backBranch : BitVec 32)
    (hLoop : checkLoopCt mInit mInv preBody backBranch = true)
    (iters : Nat) (basePc : BitVec 64) (s1 s2 : SocState)
    (hLowInit : SocCtLowEquivPmp mInit s1 s2)
    (hPcBase : s1.arch.pc = basePc) (hAlign : jumpMisaligned basePc = false)
    (hPriv : s1.arch.privMode = PRIV_M) (hH : s1.arch.halted = false) (hT : s1.arch.trapped = false)
    (hLo : 0x80000000 ≤ basePc.toNat)
    (hHi : basePc.toNat + 4 * (preBody.length + 1) ≤ 0x80001000)
    (hCode1 : ctCodeAt s1.arch.mem basePc (preBody ++ [backBranch]))
    (hCode2 : ctCodeAt s2.arch.mem basePc (preBody ++ [backBranch]))
    (hMprv1 : s1.arch.mstatus.getLsbD 17 = false) (hMprv2 : s2.arch.mstatus.getLsbD 17 = false)
    (hLoads : ∀ j < iters, CtLoadsInDram preBody (runStage3 (j * (preBody.length + 1)) s1.arch))
    (hBack : ∀ j, j + 1 < iters → (runStage3 ((j + 1) * (preBody.length + 1)) s1.arch).pc = basePc) :
    collectRtlCtTrace (4 * (iters * (preBody.length + 1))) s1 =
      collectRtlCtTrace (4 * (iters * (preBody.length + 1))) s2 ∧
    SocCtLowEquivPmp mInv (rtlRun (4 * (iters * (preBody.length + 1))) s1)
                          (rtlRun (4 * (iters * (preBody.length + 1))) s2) ∧
    (rtlRun (4 * (iters * (preBody.length + 1))) s1).arch =
      runStage3 (iters * (preBody.length + 1)) s1.arch ∧
    (rtlRun (4 * (iters * (preBody.length + 1))) s2).arch =
      runStage3 (iters * (preBody.length + 1)) s2.arch ∧
    PmpRegsEq (rtlRun (4 * (iters * (preBody.length + 1))) s1).arch s1.arch ∧
    PmpRegsEq (rtlRun (4 * (iters * (preBody.length + 1))) s2).arch s2.arch := by
  unfold checkLoopCt at hLoop
  simp only [Bool.and_eq_true] at hLoop
  rcases hLoop with ⟨⟨⟨hSubInit, hAllStep⟩, hBrOff⟩, hBodyCheck⟩
  cases hPreCt : checkBlockCt preBody mInv with
  | none => rw [hPreCt] at hBodyCheck; cases hBodyCheck
  | some mEnd =>
    rw [hPreCt] at hBodyCheck; dsimp only at hBodyCheck
    cases hBrCt : checkInstrCt mEnd backBranch with
    | none => rw [hBrCt] at hBodyCheck; cases hBodyCheck
    | some mAfter =>
      rw [hBrCt] at hBodyCheck; dsimp only at hBodyCheck
      have hSubAfter : taintSubset mAfter mInv = true := hBodyCheck
      have hCodePre : ∀ mem, ctCodeAt mem basePc (preBody ++ [backBranch]) → ctCodeAt mem basePc preBody :=
        fun mem hc i wi hwi =>
          hc i wi (by rw [List.getElem?_append_left (by
            have := List.getElem?_eq_some_iff.mp hwi; rcases this with ⟨h, _⟩; exact h)]; exact hwi)
      suffices hInv :
          ∀ n (a1 a2 : SocState),
            SocCtLowEquivPmp mInv a1 a2 →
            a1.arch.pc = basePc → a1.arch.privMode = PRIV_M →
            a1.arch.halted = false → a1.arch.trapped = false →
            ctCodeAt a1.arch.mem basePc (preBody ++ [backBranch]) →
            ctCodeAt a2.arch.mem basePc (preBody ++ [backBranch]) →
            a1.arch.mstatus.getLsbD 17 = false → a2.arch.mstatus.getLsbD 17 = false →
            (∀ j < n, CtLoadsInDram preBody (runStage3 (j * (preBody.length + 1)) a1.arch)) →
            (∀ j, j + 1 < n → (runStage3 ((j + 1) * (preBody.length + 1)) a1.arch).pc = basePc) →
            collectRtlCtTrace (4 * (n * (preBody.length + 1))) a1 =
              collectRtlCtTrace (4 * (n * (preBody.length + 1))) a2 ∧
            SocCtLowEquivPmp mInv (rtlRun (4 * (n * (preBody.length + 1))) a1)
                                  (rtlRun (4 * (n * (preBody.length + 1))) a2) ∧
            (rtlRun (4 * (n * (preBody.length + 1))) a1).arch =
              runStage3 (n * (preBody.length + 1)) a1.arch ∧
            (rtlRun (4 * (n * (preBody.length + 1))) a2).arch =
              runStage3 (n * (preBody.length + 1)) a2.arch ∧
            PmpRegsEq (rtlRun (4 * (n * (preBody.length + 1))) a1).arch a1.arch ∧
            PmpRegsEq (rtlRun (4 * (n * (preBody.length + 1))) a2).arch a2.arch by
        exact hInv iters s1 s2 (socCtLowEquivPmp_mono hSubInit hLowInit) hPcBase hPriv hH hT
          hCode1 hCode2 hMprv1 hMprv2 hLoads hBack
      intro n
      induction n with
      | zero =>
        intro a1 a2 hL _ _ _ _ _ _ _ _ _ _
        simp only [Nat.zero_mul, Nat.mul_zero]
        exact ⟨rfl, hL, rfl, rfl, pmpRegsEq_refl a1.arch, pmpRegsEq_refl a2.arch⟩
      | succ k ih =>
        intro a1 a2 hL hpc hp hh ht hc1 hc2 hM1 hM2 hLd hBk
        have hCode1Pre : ctCodeAt a1.arch.mem a1.arch.pc preBody := by rw [hpc]; exact hCodePre a1.arch.mem hc1
        have hCode2Pre : ctCodeAt a2.arch.mem a2.arch.pc preBody := by
          rw [← hL.2.2.1.1, hpc]; exact hCodePre a2.arch.mem hc2
        have hLd0 : CtLoadsInDram preBody a1.arch := by
          have h0 := hLd 0 (Nat.zero_lt_succ k)
          simp only [Nat.zero_mul, runStage3] at h0; exact h0
        have hPre := rtl_checkBlockCt_trace_sound_pmp preBody mInv mEnd a1 a2 hL hp hh ht
          (by rw [hpc]; exact hLo) (by rw [hpc]; omega) hCode1Pre hCode2Pre hAllStep hLd0 (.inr ⟨hM1, hM2⟩) hPreCt
        have hIsa := checkBlockCt_step_trace_sound_pmp preBody mInv mEnd a1.arch a2.arch hL.2.2.1 hp hh ht
          (by rw [hpc]; exact hLo) (by rw [hpc]; omega) hL.2.2.2.2.1 hL.2.2.2.2.2 hCode1Pre hCode2Pre hAllStep hLd0 hM1 hM2 hPreCt
        let b1 := rtlRun (4 * preBody.length) a1
        let b2 := rtlRun (4 * preBody.length) a2
        have hBm1 : b1.arch.mstatus.getLsbD 17 = false := by
          rw [show b1.arch = _ from hPre.2.2.1]; exact hIsa.2.2.2.2.2.2.2.2.2.2.1
        have hBm2 : b2.arch.mstatus.getLsbD 17 = false := by
          rw [show b2.arch = _ from hPre.2.2.2.1]; exact hIsa.2.2.2.2.2.2.2.2.2.2.2
        have hBrW1 : readU32 b1.arch.mem b1.arch.pc = backBranch := by
          rw [hPre.2.2.2.2.2.1, hPre.2.2.2.2.1, hpc]; exact hc1 preBody.length backBranch (by simp)
        have hBrW2 : readU32 b2.arch.mem b2.arch.pc = backBranch := by
          rw [hPre.2.2.2.2.2.2.1, ← hPre.2.1.2.2.1.1, hPre.2.2.2.2.1, hpc]
          exact hc2 preBody.length backBranch (by simp)
        have hB1PcNat : b1.arch.pc.toNat = basePc.toNat + 4 * preBody.length := by
          rw [hPre.2.2.2.2.1, hpc]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rcases hPre.2.1 with ⟨hPh1, hPh2, hRegB, hPmpEqB, hPmp1, hPmp2⟩
        have hBp1 := hPre.2.2.2.2.2.2.2.2.2.1
        have hBh1 := hPre.2.2.2.2.2.2.2.2.2.2.1
        have hBt1 := hPre.2.2.2.2.2.2.2.2.2.2.2
        have hBp2 : b2.arch.privMode = PRIV_M := hRegB.2.2.1.symm.trans hBp1
        have hBh2 : b2.arch.halted = false := hRegB.2.2.2.1.symm.trans hBh1
        have hBt2 : b2.arch.trapped = false := hRegB.2.2.2.2.1.symm.trans hBt1
        have hLoB : 0x80000000 ≤ b1.arch.pc.toNat := by omega
        have hHiB : b1.arch.pc.toNat + 4 ≤ 0x80001000 := by omega
        have hBrNotLd : ∀ rd rs1 imm, decodeStage3 backBranch = .base (.ld rd rs1 imm) → False :=
          fun _ _ _ h => by unfold isBackBranchWithOff at hBrOff; simp [h] at hBrOff
        have hBrNotSd : ∀ rs1 rs2 imm, decodeStage3 backBranch = .base (.sd rs1 rs2 imm) → False :=
          fun _ _ _ h => by unfold isBackBranchWithOff at hBrOff; simp [h] at hBrOff
        have hStd1 := checkInstrCt_isStandardStage3Step b1 mEnd mAfter backBranch hBp1 hLoB hHiB hPmp1 hBrW1 hBrCt
          (fun rd rs1 imm h => False.elim (hBrNotLd rd rs1 imm h))
          (fun rs1 rs2 imm h => False.elim (hBrNotSd rs1 rs2 imm h))
        have hStd2 := checkInstrCt_isStandardStage3Step b2 mEnd mAfter backBranch hBp2
          (by rw [← hRegB.1]; exact hLoB) (by rw [← hRegB.1]; exact hHiB) hPmp2 hBrW2 hBrCt
          (fun rd rs1 imm h => False.elim (hBrNotLd rd rs1 imm h))
          (fun rs1 rs2 imm h => False.elim (hBrNotSd rs1 rs2 imm h))
        have hRef1 := rtl_inst_refines_stepStage3 b1 hPh1 hStd1
        have hRef2 := rtl_inst_refines_stepStage3 b2 hPh2 hStd2
        have hBr := checkInstrCt_step_branch_sound_pmp mEnd mAfter backBranch
          (-(BitVec.ofNat 64 (4 * preBody.length))) b1.arch b2.arch hRegB hBp1 hBh1 hBt1 hLoB hHiB
          hPmp1 hPmp2 hBrW1 hBrW2 hBrOff
          (by
            rw [show b1.arch.pc + -(BitVec.ofNat 64 (4 * preBody.length)) = basePc by
              rw [show b1.arch.pc = a1.arch.pc + BitVec.ofNat 64 (4 * preBody.length) from hPre.2.2.2.2.1, hpc,
                BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]]
            exact hAlign)
          hBrCt
        have hU1 := rtl_4cycles_mmode_rom_unfold b1 backBranch hPh1 hBp1 hBh1 hBt1 hLoB hHiB hPmp1 hBrW1
        have hU2 := rtl_4cycles_mmode_rom_unfold b2 backBranch hPh2 hBp2 hBh2 hBt2
          (by rw [← hRegB.1]; exact hLoB) (by rw [← hRegB.1]; exact hHiB) hPmp2 hBrW2
        dsimp only at hU1 hU2
        have hO1Eq : (execDatapath (mkExecStateMmodeRom b1 backBranch)).nextArch = stepStage3 b1.arch :=
          hU1.2.1.symm.trans hRef1.1
        have hO2Eq : (execDatapath (mkExecStateMmodeRom b2 backBranch)).nextArch = stepStage3 b2.arch :=
          hU2.2.1.symm.trans hRef2.1
        have hC1 := execDatapath_branch_ctrl_and_bus b1 backBranch _ hBrOff
        have hC2 := execDatapath_branch_ctrl_and_bus b2 backBranch _ hBrOff
        have hNextPmpEq : (execDatapath (mkExecStateMmodeRom b1 backBranch)).nextArch.pmpcfg0 =
                          (execDatapath (mkExecStateMmodeRom b2 backBranch)).nextArch.pmpcfg0 := by
          rw [hO1Eq, hO2Eq, hBr.2.2.2.2.2.2.1.1, hBr.2.2.2.2.2.2.2.1.1, hPmpEqB]
        have hBrTrace := rtl_4cycles_trace_eq_of_exec b1 b2 backBranch hPh1 hPh2 hRegB.1 hBp1 hBp2
          hBh1 hBh2 hBt1 hBt2 hLoB hHiB hPmpEqB hPmp1 hPmp2 hBrW1 hBrW2
          (hC1.1.trans hC2.1.symm) (execCtrlEq_of_default hC1.2 hC2.2)
          (by rw [hO1Eq, hO2Eq]; exact hBr.2.2.1.1)
          (by rw [hO1Eq]; exact hBr.2.2.2.2.2.2.2.2.1)
          (by rw [hO2Eq]; exact hBr.2.2.1.2.2.1.symm.trans hBr.2.2.2.2.2.2.2.2.1)
          hNextPmpEq
        have hStepSplit : 4 * (preBody.length + 1) = 4 * preBody.length + 4 := by omega
        have hOneTrace : collectRtlCtTrace (4 * (preBody.length + 1)) a1 =
                         collectRtlCtTrace (4 * (preBody.length + 1)) a2 := by
          rw [hStepSplit, collectRtlCtTrace_add (4 * preBody.length) 4 a1,
              collectRtlCtTrace_add (4 * preBody.length) 4 a2, hPre.1, hBrTrace]
        have hOnePmp1 : PmpRegsEq (rtlRun (4 * (preBody.length + 1)) a1).arch a1.arch := by
          rw [hStepSplit, rtlRun_add (4 * preBody.length) 4 a1]
          exact pmpRegsEq_trans (by rw [hRef1.1]; exact hBr.2.2.2.2.2.2.1) hPre.2.2.2.2.2.2.2.1
        have hOnePmp2 : PmpRegsEq (rtlRun (4 * (preBody.length + 1)) a2).arch a2.arch := by
          rw [hStepSplit, rtlRun_add (4 * preBody.length) 4 a2]
          exact pmpRegsEq_trans (by rw [hRef2.1]; exact hBr.2.2.2.2.2.2.2.1) hPre.2.2.2.2.2.2.2.2.1
        have hOneLow : SocCtLowEquivPmp mInv (rtlRun (4 * (preBody.length + 1)) a1)
                                             (rtlRun (4 * (preBody.length + 1)) a2) := by
          rw [hStepSplit, rtlRun_add (4 * preBody.length) 4 a1, rtlRun_add (4 * preBody.length) 4 a2]
          have hPmpStep1 : PmpRegsEq (rtlRun 4 b1).arch b1.arch := by rw [hRef1.1]; exact hBr.2.2.2.2.2.2.1
          have hPmpStep2 : PmpRegsEq (rtlRun 4 b2).arch b2.arch := by rw [hRef2.1]; exact hBr.2.2.2.2.2.2.2.1
          exact socCtLowEquivPmp_mono hSubAfter
            ⟨hRef1.2, hRef2.2, by rw [hRef1.1, hRef2.1]; exact hBr.2.2.1,
             by rw [hPmpStep1.1, hPmpStep2.1, hPmpEqB],
             ctMModePmpReady_of_pmpRegsEq hPmpStep1 hPmp1,
             ctMModePmpReady_of_pmpRegsEq hPmpStep2 hPmp2⟩
        have hOneArch1 : (rtlRun (4 * (preBody.length + 1)) a1).arch = runStage3 (preBody.length + 1) a1.arch := by
          rw [hStepSplit, rtlRun_add (4 * preBody.length) 4 a1, runStage3_add preBody.length 1 a1.arch,
              hRef1.1, hPre.2.2.1]; rfl
        have hOneArch2 : (rtlRun (4 * (preBody.length + 1)) a2).arch = runStage3 (preBody.length + 1) a2.arch := by
          rw [hStepSplit, rtlRun_add (4 * preBody.length) 4 a2, runStage3_add preBody.length 1 a2.arch,
              hRef2.1, hPre.2.2.2.1]; rfl
        cases k with
        | zero =>
          simpa using And.intro hOneTrace (And.intro hOneLow
            (And.intro hOneArch1 (And.intro hOneArch2 (And.intro hOnePmp1 hOnePmp2))))
        | succ k' =>
          let n1 := rtlRun (4 * (preBody.length + 1)) a1
          let n2 := rtlRun (4 * (preBody.length + 1)) a2
          have hN1Eq : n1.arch = stepStage3 b1.arch := by
            simp only [n1, hStepSplit, rtlRun_add]; exact hRef1.1
          have hN2Eq : n2.arch = stepStage3 b2.arch := by
            simp only [n2, hStepSplit, rtlRun_add]; exact hRef2.1
          have hN1Pc : n1.arch.pc = basePc := by
            rw [hOneArch1]; have := hBk 0 (by omega); simpa using this
          have hN1Mem : n1.arch.mem = a1.arch.mem := by rw [hN1Eq, hBr.2.2.2.2.1, hPre.2.2.2.2.2.1]
          have hN2Mem : n2.arch.mem = a2.arch.mem := by rw [hN2Eq, hBr.2.2.2.2.2.1, hPre.2.2.2.2.2.2.1]
          have hLdNext : ∀ j < k' + 1, CtLoadsInDram preBody (runStage3 (j * (preBody.length + 1)) n1.arch) := by
            intro j hj
            have hidx : (j + 1) * (preBody.length + 1) = (preBody.length + 1) + j * (preBody.length + 1) := by
              rw [Nat.succ_mul, Nat.add_comm]
            have hst : runStage3 (j * (preBody.length + 1)) n1.arch =
                       runStage3 ((j + 1) * (preBody.length + 1)) a1.arch := by
              rw [hOneArch1, ← runStage3_add, ← hidx]
            rw [hst]; exact hLd (j + 1) (by omega)
          have hBkNext : ∀ j, j + 1 < k' + 1 → (runStage3 ((j + 1) * (preBody.length + 1)) n1.arch).pc = basePc := by
            intro j hj
            have hidx : (j + 2) * (preBody.length + 1) = (preBody.length + 1) + (j + 1) * (preBody.length + 1) := by
              rw [Nat.succ_mul, Nat.add_comm]
            have hst : runStage3 ((j + 1) * (preBody.length + 1)) n1.arch =
                       runStage3 ((j + 2) * (preBody.length + 1)) a1.arch := by
              rw [hOneArch1, ← runStage3_add, ← hidx]
            rw [hst]; exact hBk (j + 1) (by omega)
          have hRest := ih n1 n2 hOneLow hN1Pc
            (by rw [hN1Eq]; exact hBr.2.2.2.2.2.2.2.2.1)
            (by rw [hN1Eq]; exact hBr.2.2.2.2.2.2.2.2.2.1)
            (by rw [hN1Eq]; exact hBr.2.2.2.2.2.2.2.2.2.2)
            (by rw [hN1Mem]; exact hc1)
            (by rw [hN2Mem]; exact hc2)
            (by rw [hN1Eq]; exact checkInstrCt_step_mprv mEnd mAfter backBranch b1.arch hBrCt hBp1 hLoB hHiB hPmp1 hBrW1 hBm1)
            (by rw [hN2Eq]; exact checkInstrCt_step_mprv mEnd mAfter backBranch b2.arch hBrCt hBp2
                  (by rw [← hRegB.1]; exact hLoB) (by rw [← hRegB.1]; exact hHiB) hPmp2 hBrW2 hBm2)
            hLdNext hBkNext
          have hMulSplit : 4 * ((k' + 2) * (preBody.length + 1)) =
                           4 * (preBody.length + 1) + 4 * ((k' + 1) * (preBody.length + 1)) := by
            rw [Nat.succ_mul (k' + 1), Nat.add_comm, Nat.mul_add]
          have hIterSplit : (k' + 2) * (preBody.length + 1) =
                            (preBody.length + 1) + (k' + 1) * (preBody.length + 1) := by
            rw [Nat.succ_mul (k' + 1), Nat.add_comm]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hMulSplit, collectRtlCtTrace_add, collectRtlCtTrace_add, hOneTrace, hRest.1]
          · rw [hMulSplit, rtlRun_add, rtlRun_add]; exact hRest.2.1
          · rw [hMulSplit, rtlRun_add, hRest.2.2.1, hOneArch1, ← runStage3_add, ← hIterSplit]
          · rw [hMulSplit, rtlRun_add, hRest.2.2.2.1, hOneArch2, ← runStage3_add, ← hIterSplit]
          · rw [hMulSplit, rtlRun_add]; exact pmpRegsEq_trans hRest.2.2.2.2.1 hOnePmp1
          · rw [hMulSplit, rtlRun_add]; exact pmpRegsEq_trans hRest.2.2.2.2.2 hOnePmp2

/-- **Headline Theorem 3 (`rtl_checkLoopCt_trace_sound`):**
    Any multi-iteration loop `preBody ++ [backBranch]` certified by `PhysProofISA.ConstTime.checkLoopCt`
    (such as `hornerMac61LoopBody` streaming arbitrary secret message words from DRAM under public
    pointer/counter control) executes over `4 * (iters * (preBody.length + 1))` synchronous clock
    cycles on `SocCore` RTL with BIT-IDENTICAL cycle-by-cycle `collectRtlCtTrace`, preserved
    `SocCtLowEquiv mInv`, and exact architectural refinement to `runStage3`. -/
theorem rtl_checkLoopCt_trace_sound (mInit mInv : TaintMask) (preBody : List (BitVec 32))
    (backBranch : BitVec 32)
    (hLoop : checkLoopCt mInit mInv preBody backBranch = true)
    (iters : Nat) (basePc : BitVec 64) (s1 s2 : SocState)
    (hLowInit : SocCtLowEquiv mInit s1 s2)
    (hPcBase : s1.arch.pc = basePc) (hAlign : jumpMisaligned basePc = false)
    (hPriv : s1.arch.privMode = PRIV_M) (hH : s1.arch.halted = false) (hT : s1.arch.trapped = false)
    (hLo : 0x80000000 ≤ basePc.toNat)
    (hHi : basePc.toNat + 4 * (preBody.length + 1) ≤ 0x80001000)
    (hCode1 : ctCodeAt s1.arch.mem basePc (preBody ++ [backBranch]))
    (hCode2 : ctCodeAt s2.arch.mem basePc (preBody ++ [backBranch]))
    (hMprv1 : s1.arch.mstatus.getLsbD 17 = false) (hMprv2 : s2.arch.mstatus.getLsbD 17 = false)
    (hLoads : ∀ j < iters, CtLoadsInDram preBody (runStage3 (j * (preBody.length + 1)) s1.arch))
    (hBack : ∀ j, j + 1 < iters → (runStage3 ((j + 1) * (preBody.length + 1)) s1.arch).pc = basePc) :
    collectRtlCtTrace (4 * (iters * (preBody.length + 1))) s1 =
      collectRtlCtTrace (4 * (iters * (preBody.length + 1))) s2 ∧
    SocCtLowEquiv mInv (rtlRun (4 * (iters * (preBody.length + 1))) s1)
                       (rtlRun (4 * (iters * (preBody.length + 1))) s2) ∧
    (rtlRun (4 * (iters * (preBody.length + 1))) s1).arch =
      runStage3 (iters * (preBody.length + 1)) s1.arch ∧
    (rtlRun (4 * (iters * (preBody.length + 1))) s2).arch =
      runStage3 (iters * (preBody.length + 1)) s2.arch := by
  have h := rtl_checkLoopCt_trace_sound_pmp mInit mInv preBody backBranch hLoop iters basePc s1 s2
    (socCtLowEquivPmp_of_socCtLowEquiv hLowInit) hPcBase hAlign hPriv hH hT hLo hHi hCode1 hCode2 hMprv1 hMprv2 hLoads hBack
  exact ⟨h.1, ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.1,
               h.2.2.2.2.1.1.trans hLowInit.2.2.2.1, h.2.2.2.2.2.1.trans hLowInit.2.2.2.2⟩,
         h.2.2.1, h.2.2.2.1⟩

/-- **Locked Stage-3 PMP Loop RTL CT Corollary (`rtl_checkLoopCt_trace_sound_stage3Pmp`):**
    Direct specialization of `rtl_checkLoopCt_trace_sound_pmp` to active 7-entry locked Stage-3
    PMP (`stage3PmpActive`, `pmpLockBits = 0x7C`) with arbitrary `satp` (Bare or live Sv39). -/
theorem rtl_checkLoopCt_trace_sound_stage3Pmp (mInit mInv : TaintMask) (preBody : List (BitVec 32))
    (backBranch : BitVec 32)
    (hLoop : checkLoopCt mInit mInv preBody backBranch = true)
    (iters : Nat) (basePc : BitVec 64) (s1 s2 : SocState)
    (hPh1 : s1.phase = .fetch) (hPh2 : s2.phase = .fetch)
    (hReg : RegLowEquiv mInit s1.arch s2.arch)
    (hPmp1 : stage3PmpActive s1.arch) (hPmp2 : stage3PmpActive s2.arch)
    (hPcBase : s1.arch.pc = basePc) (hAlign : jumpMisaligned basePc = false)
    (hPriv : s1.arch.privMode = PRIV_M) (hH : s1.arch.halted = false) (hT : s1.arch.trapped = false)
    (hLo : 0x80000000 ≤ basePc.toNat)
    (hHi : basePc.toNat + 4 * (preBody.length + 1) ≤ 0x80001000)
    (hCode1 : ctCodeAt s1.arch.mem basePc (preBody ++ [backBranch]))
    (hCode2 : ctCodeAt s2.arch.mem basePc (preBody ++ [backBranch]))
    (hMprv1 : s1.arch.mstatus.getLsbD 17 = false) (hMprv2 : s2.arch.mstatus.getLsbD 17 = false)
    (hLoads : ∀ j < iters, CtLoadsInDram preBody (runStage3 (j * (preBody.length + 1)) s1.arch))
    (hBack : ∀ j, j + 1 < iters → (runStage3 ((j + 1) * (preBody.length + 1)) s1.arch).pc = basePc) :
    collectRtlCtTrace (4 * (iters * (preBody.length + 1))) s1 =
      collectRtlCtTrace (4 * (iters * (preBody.length + 1))) s2 ∧
    SocCtLowEquivPmp mInv (rtlRun (4 * (iters * (preBody.length + 1))) s1)
                          (rtlRun (4 * (iters * (preBody.length + 1))) s2) ∧
    stage3PmpActive (rtlRun (4 * (iters * (preBody.length + 1))) s1).arch ∧
    stage3PmpActive (rtlRun (4 * (iters * (preBody.length + 1))) s2).arch ∧
    (rtlRun (4 * (iters * (preBody.length + 1))) s1).arch =
      runStage3 (iters * (preBody.length + 1)) s1.arch ∧
    (rtlRun (4 * (iters * (preBody.length + 1))) s2).arch =
      runStage3 (iters * (preBody.length + 1)) s2.arch := by
  have h := rtl_checkLoopCt_trace_sound_pmp mInit mInv preBody backBranch hLoop iters basePc s1 s2
    (socCtLowEquivPmp_of_stage3PmpActive hPh1 hPh2 hReg hPmp1 hPmp2)
    hPcBase hAlign hPriv hH hT hLo hHi hCode1 hCode2 hMprv1 hMprv2 hLoads hBack
  exact ⟨h.1, h.2.1,
         stage3PmpActive_of_pmpRegsEq h.2.2.2.2.1 hPmp1,
         stage3PmpActive_of_pmpRegsEq h.2.2.2.2.2 hPmp2,
         h.2.2.1, h.2.2.2.1⟩

/-- **Generalized Headline Theorem 4 (`rtl_custom0_mac61_ct_trace_sound_pmp`):**
    Executing the verified `custom-0` (`0x0B`) hardware MAC instruction `pp.mac61 rd, rs1, rs2, rs3`
    over 4 synchronous clock cycles on `SocCore` RTL under ANY active M-mode PMP configuration
    (`SocCtLowEquivPmp`, including locked Stage-3 `stage3PmpActive` with Bare or live Sv39 `satp`)
    emits a BIT-IDENTICAL cycle-by-cycle `collectRtlCtTrace 4`, preserves PMP CSRs (`PmpRegsEq`),
    and retires exact `PhysProofISA.ItsCrypto.wcMac61`. -/
theorem rtl_custom0_mac61_ct_trace_sound_pmp (m : TaintMask) (rd rs1 rs2 rs3 : BitVec 5)
    (k1a k2a msga k1b k2b msgb : Fin P61) (s1 s2 : SocState)
    (hLow : SocCtLowEquivPmp m s1 s2)
    (hPriv : s1.arch.privMode = PRIV_M) (hH : s1.arch.halted = false) (hT : s1.arch.trapped = false)
    (hLo : 0x80000000 ≤ s1.arch.pc.toNat) (hHi : s1.arch.pc.toNat + 4 ≤ 0x80001000)
    (hW1 : readU32 s1.arch.mem s1.arch.pc = encPpMac61 rd rs1 rs2 rs3)
    (hW2 : readU32 s2.arch.mem s2.arch.pc = encPpMac61 rd rs1 rs2 rs3)
    (hRd : rd ≠ 0#5)
    (hA1 : readReg3 s1.arch rs1 = BitVec.ofNat 64 k1a.val)
    (hA2 : readReg3 s1.arch rs2 = BitVec.ofNat 64 k2a.val)
    (hA3 : readReg3 s1.arch rs3 = BitVec.ofNat 64 msga.val)
    (hB1 : readReg3 s2.arch rs1 = BitVec.ofNat 64 k1b.val)
    (hB2 : readReg3 s2.arch rs2 = BitVec.ofNat 64 k2b.val)
    (hB3 : readReg3 s2.arch rs3 = BitVec.ofNat 64 msgb.val) :
    collectRtlCtTrace 4 s1 = collectRtlCtTrace 4 s2 ∧
    (readReg3 (rtlRun 4 s1).arch rd).toNat = (wcMac61 k1a k2a msga).val ∧
    (readReg3 (rtlRun 4 s2).arch rd).toNat = (wcMac61 k1b k2b msgb).val ∧
    SocCtLowEquivPmp (setRegTaint m rd (isSecretReg m rs1 || isSecretReg m rs2 || isSecretReg m rs3))
      (rtlRun 4 s1) (rtlRun 4 s2) ∧
    PmpRegsEq (rtlRun 4 s1).arch s1.arch ∧
    PmpRegsEq (rtlRun 4 s2).arch s2.arch := by
  rcases hLow with ⟨hPh1, hPh2, hReg, hPmpEq, hPmp1, hPmp2⟩
  have hPriv2 : s2.arch.privMode = PRIV_M := hReg.2.2.1.symm.trans hPriv
  have hH2 : s2.arch.halted = false := hReg.2.2.2.1.symm.trans hH
  have hT2 : s2.arch.trapped = false := hReg.2.2.2.2.1.symm.trans hT
  have hLo2 : 0x80000000 ≤ s2.arch.pc.toNat := by rw [← hReg.1]; exact hLo
  have hHi2 : s2.arch.pc.toNat + 4 ≤ 0x80001000 := by rw [← hReg.1]; exact hHi
  have ⟨hTr1, hDr1⟩ := translateStage3_fetch_mmode_pmpReady_direct s1.arch hPriv hLo hHi hPmp1
  have ⟨hTr2, hDr2⟩ := translateStage3_fetch_mmode_pmpReady_direct s2.arch hPriv2 hLo2 hHi2 hPmp2
  have hHT1 : s1.arch.stopped = false := hH
  have hHT2 : s2.arch.stopped = false := hH2
  have hMac1 := rtl_custom0_mac61_eq_wcMac61 s1 s1.arch.pc rd rs1 rs2 rs3 k1a k2a msga
    hPh1 (by rw [hH, hT]; rfl) hTr1 hDr1 hW1 hRd hA1 hA2 hA3
  have hMac2 := rtl_custom0_mac61_eq_wcMac61 s2 s2.arch.pc rd rs1 rs2 rs3 k1b k2b msgb
    hPh2 (by rw [hH2, hT2]; rfl) hTr2 hDr2 hW2 hRd hB1 hB2 hB3
  have hU1 := rtl_4cycles_mmode_rom_unfold s1 (encPpMac61 rd rs1 rs2 rs3) hPh1 hPriv hH hT hLo hHi hPmp1 hW1
  have hU2 := rtl_4cycles_mmode_rom_unfold s2 (encPpMac61 rd rs1 rs2 rs3) hPh2 hPriv2 hH2 hT2 hLo2 hHi2 hPmp2 hW2
  dsimp only at hU1 hU2
  have hExecMac : ∀ (s : SocState), s.arch.privMode = PRIV_M →
      let se := mkExecStateMmodeRom s (encPpMac61 rd rs1 rs2 rs3)
      let o := execDatapath se
      rtlBusMemAddr se = none ∧
      o.vaultCe = false ∧ o.vaultWe = false ∧ o.vaultZeroize = false ∧
      o.mac61Active = true ∧ o.custom0Active = true ∧
      o.uartTxValid = false ∧ o.uartTxByte = 0#8 ∧
      o.nextArch = { writeReg3 { s.arch with mcycle := s.arch.mcycle + 1 } rd
                       (hwMac61 (readReg3 s.arch rs1) (readReg3 s.arch rs2) (readReg3 s.arch rs3))
                     with pc := s.arch.pc + 4#64 } := by
    intro s hp
    dsimp only
    have hBump : bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 } = { s.arch with mcycle := s.arch.mcycle + 1 } := by
      unfold bumpWalk; simp [hp]
    have hRegEq : ∀ r, readReg3 { s.arch with mcycle := s.arch.mcycle + 1 } r = readReg3 s.arch r :=
      fun r => by unfold readReg3; split <;> rfl
    refine ⟨by unfold rtlBusMemAddr mkExecStateMmodeRom; rw [decodeSoc_encPpMac61]; split <;> rfl,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (unfold execDatapath mkExecStateMmodeRom; rw [decodeSoc_encPpMac61]; dsimp only [mkOutcome])
    rw [hBump, hRegEq rs1, hRegEq rs2, hRegEq rs3]
  have hE1 := hExecMac s1 hPriv
  have hE2 := hExecMac s2 hPriv2
  dsimp only at hE1 hE2
  have hRdF : (rd == 0#5) = false := beq_false_of_ne hRd
  have hMeta : ∀ (st : Stage3State) (v : BitVec 64),
      ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).pc = st.pc + 4#64 ∧
      ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).privMode = st.privMode ∧
      PmpRegsEq ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }) st ∧
      ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).mcycle = st.mcycle + 1 ∧
      ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).halted = st.halted ∧
      ({ writeReg3 { st with mcycle := st.mcycle + 1 } rd v with pc := st.pc + 4#64 }).trapped = st.trapped := by
    intro st v; unfold writeReg3 PmpRegsEq; simp [hRdF]
  have hM1 := hMeta s1.arch (hwMac61 (readReg3 s1.arch rs1) (readReg3 s1.arch rs2) (readReg3 s1.arch rs3))
  have hM2 := hMeta s2.arch (hwMac61 (readReg3 s2.arch rs1) (readReg3 s2.arch rs2) (readReg3 s2.arch rs3))
  have hPmpEnd1 : PmpRegsEq (rtlRun 4 s1).arch s1.arch := by
    rw [hU1.2.1, hE1.2.2.2.2.2.2.2.2]; exact hM1.2.2.1
  have hPmpEnd2 : PmpRegsEq (rtlRun 4 s2).arch s2.arch := by
    rw [hU2.2.1, hE2.2.2.2.2.2.2.2.2]; exact hM2.2.2.1
  have hTrace := rtl_4cycles_trace_eq_of_exec s1 s2 (encPpMac61 rd rs1 rs2 rs3)
    hPh1 hPh2 hReg.1 hPriv hPriv2 hH hH2 hT hT2 hLo hHi hPmpEq hPmp1 hPmp2 hW1 hW2
    (hE1.1.trans hE2.1.symm)
    ⟨hE1.2.1.trans hE2.2.1.symm, hE1.2.2.1.trans hE2.2.2.1.symm,
     hE1.2.2.2.1.trans hE2.2.2.2.1.symm, hE1.2.2.2.2.1.trans hE2.2.2.2.2.1.symm,
     hE1.2.2.2.2.2.1.trans hE2.2.2.2.2.2.1.symm, hE1.2.2.2.2.2.2.1.trans hE2.2.2.2.2.2.2.1.symm,
     hE1.2.2.2.2.2.2.2.1.trans hE2.2.2.2.2.2.2.2.1.symm⟩
    (by rw [hE1.2.2.2.2.2.2.2.2, hE2.2.2.2.2.2.2.2.2, hM1.1, hM2.1, hReg.1])
    (by rw [hE1.2.2.2.2.2.2.2.2, hM1.2.1, hPriv])
    (by rw [hE2.2.2.2.2.2.2.2.2, hM2.2.1, hPriv2])
    (by rw [hE1.2.2.2.2.2.2.2.2, hE2.2.2.2.2.2.2.2.2, hM1.2.2.1.1, hM2.2.2.1.1, hPmpEq])
  refine ⟨hTrace, hMac1.1, hMac2.1,
          ⟨hU1.2.2, hU2.2.2, ?_, by rw [hPmpEnd1.1, hPmpEnd2.1, hPmpEq],
           ctMModePmpReady_of_pmpRegsEq hPmpEnd1 hPmp1,
           ctMModePmpReady_of_pmpRegsEq hPmpEnd2 hPmp2⟩,
          hPmpEnd1, hPmpEnd2⟩
  rw [hU1.2.1, hU2.2.1, hE1.2.2.2.2.2.2.2.2, hE2.2.2.2.2.2.2.2.2]
  refine ⟨by rw [hM1.1, hM2.1, hReg.1], by rw [hM1.2.2.2.1, hM2.2.2.2.1, hReg.2.1],
          by rw [hM1.2.1, hM2.2.1, hReg.2.2.1], by rw [hM1.2.2.2.2.1, hM2.2.2.2.2.1, hReg.2.2.2.1],
          by rw [hM1.2.2.2.2.2, hM2.2.2.2.2.2, hReg.2.2.2.2.1], ?_⟩
  intro r hr
  have hSecEq : ∀ (t : Bool) (q : BitVec 5),
      isSecretReg (setRegTaint m rd t) q =
        if q == 0#5 then false else if q == rd then t else isSecretReg m q := by
    intro t q
    unfold isSecretReg setRegTaint
    by_cases hq0 : q = 0#5
    · subst hq0; simp
    · have hq0b : (q == 0#5) = false := beq_false_of_ne hq0
      simp only [hq0b, hRdF, Bool.false_eq_true, ↓reduceIte]
      have hltQ : q.toNat < 32 := q.isLt
      have hsh : (1#32 <<< rd.toNat).getLsbD q.toNat = (q == rd) := by
        rw [BitVec.getLsbD_shiftLeft]
        by_cases heq : q = rd
        · subst heq; simp [hltQ]
        · have hneNat : q.toNat ≠ rd.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
          rw [beq_false_of_ne heq]
          by_cases hltD : q.toNat < rd.toNat
          · simp [hltD]
          · have hpos : 0 < q.toNat - rd.toNat := by omega
            have hpow : 2 ≤ 2 ^ (q.toNat - rd.toNat) := by
              simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpos
            have hdiv : 1 / 2 ^ (q.toNat - rd.toNat) = 0 := Nat.div_eq_of_lt (by omega)
            simp [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      cases t
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_not,
                   hltQ, decide_true, Bool.true_and, hsh]
        cases (q == rd) <;> simp
      · simp only [↓reduceIte, BitVec.getLsbD_or, hsh]
        cases (q == rd) <;> simp
  rw [hSecEq] at hr
  unfold readReg3 writeReg3
  simp only [hRdF, Bool.false_eq_true, ↓reduceIte]
  by_cases hr0 : (r == 0#5) = true
  · simp [hr0]
  · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    by_cases hrrd : (r == rd) = true
    · simp only [hrrd, ↓reduceIte] at hr ⊢
      simp only [Bool.or_eq_false_iff] at hr
      change hwMac61 (readReg3 s1.arch rs1) (readReg3 s1.arch rs2) (readReg3 s1.arch rs3) =
             hwMac61 (readReg3 s2.arch rs1) (readReg3 s2.arch rs2) (readReg3 s2.arch rs3)
      rw [hReg.2.2.2.2.2 rs1 hr.1.1, hReg.2.2.2.2.2 rs2 hr.1.2, hReg.2.2.2.2.2 rs3 hr.2]
    · simp only [hrrd, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      have := hReg.2.2.2.2.2 r hr
      unfold readReg3 at this; simp only [hr0, Bool.false_eq_true, ↓reduceIte] at this
      exact this

/-- **Headline Theorem 4 (`rtl_custom0_mac61_ct_trace_sound`):**
    Executing the verified `custom-0` (`0x0B`) hardware MAC instruction `pp.mac61 rd, rs1, rs2, rs3`
    over 4 synchronous clock cycles on `SocCore` RTL emits a BIT-IDENTICAL cycle-by-cycle
    `collectRtlCtTrace 4` (with `custom0Active = true` and `mac61Active = true` on cycle 3,
    `memAddr = none`, `vaultCe = false`, and `pc + 4` on cycle 4) completely independent of
    arbitrary differing secret keys `(k1, k2)` and message blocks `msg : Fin P61`, while
    retiring exact `PhysProofISA.ItsCrypto.wcMac61` via `RefinementProof.rtl_custom0_mac61_eq_wcMac61`. -/
theorem rtl_custom0_mac61_ct_trace_sound (m : TaintMask) (rd rs1 rs2 rs3 : BitVec 5)
    (k1a k2a msga k1b k2b msgb : Fin P61) (s1 s2 : SocState)
    (hLow : SocCtLowEquiv m s1 s2)
    (hPriv : s1.arch.privMode = PRIV_M) (hH : s1.arch.halted = false) (hT : s1.arch.trapped = false)
    (hLo : 0x80000000 ≤ s1.arch.pc.toNat) (hHi : s1.arch.pc.toNat + 4 ≤ 0x80001000)
    (hW1 : readU32 s1.arch.mem s1.arch.pc = encPpMac61 rd rs1 rs2 rs3)
    (hW2 : readU32 s2.arch.mem s2.arch.pc = encPpMac61 rd rs1 rs2 rs3)
    (hRd : rd ≠ 0#5)
    (hA1 : readReg3 s1.arch rs1 = BitVec.ofNat 64 k1a.val)
    (hA2 : readReg3 s1.arch rs2 = BitVec.ofNat 64 k2a.val)
    (hA3 : readReg3 s1.arch rs3 = BitVec.ofNat 64 msga.val)
    (hB1 : readReg3 s2.arch rs1 = BitVec.ofNat 64 k1b.val)
    (hB2 : readReg3 s2.arch rs2 = BitVec.ofNat 64 k2b.val)
    (hB3 : readReg3 s2.arch rs3 = BitVec.ofNat 64 msgb.val) :
    collectRtlCtTrace 4 s1 = collectRtlCtTrace 4 s2 ∧
    (readReg3 (rtlRun 4 s1).arch rd).toNat = (wcMac61 k1a k2a msga).val ∧
    (readReg3 (rtlRun 4 s2).arch rd).toNat = (wcMac61 k1b k2b msgb).val ∧
    SocCtLowEquiv (setRegTaint m rd (isSecretReg m rs1 || isSecretReg m rs2 || isSecretReg m rs3))
      (rtlRun 4 s1) (rtlRun 4 s2) := by
  have h := rtl_custom0_mac61_ct_trace_sound_pmp m rd rs1 rs2 rs3 k1a k2a msga k1b k2b msgb s1 s2
    (socCtLowEquivPmp_of_socCtLowEquiv hLow) hPriv hH hT hLo hHi hW1 hW2 hRd hA1 hA2 hA3 hB1 hB2 hB3
  exact ⟨h.1, h.2.1, h.2.2.1,
         ⟨h.2.2.2.1.1, h.2.2.2.1.2.1, h.2.2.2.1.2.2.1,
          h.2.2.2.2.1.1.trans hLow.2.2.2.1, h.2.2.2.2.2.1.trans hLow.2.2.2.2⟩⟩

/-- **Locked Stage-3 PMP `custom-0` `pp.mac61` RTL CT Corollary (`rtl_custom0_mac61_ct_trace_sound_stage3Pmp`):**
    Direct specialization of `rtl_custom0_mac61_ct_trace_sound_pmp` to active 7-entry locked Stage-3
    PMP (`stage3PmpActive`, `pmpLockBits = 0x7C`) with arbitrary `satp` (Bare or live Sv39). -/
theorem rtl_custom0_mac61_ct_trace_sound_stage3Pmp (m : TaintMask) (rd rs1 rs2 rs3 : BitVec 5)
    (k1a k2a msga k1b k2b msgb : Fin P61) (s1 s2 : SocState)
    (hPh1 : s1.phase = .fetch) (hPh2 : s2.phase = .fetch)
    (hReg : RegLowEquiv m s1.arch s2.arch)
    (hPmp1 : stage3PmpActive s1.arch) (hPmp2 : stage3PmpActive s2.arch)
    (hPriv : s1.arch.privMode = PRIV_M) (hH : s1.arch.halted = false) (hT : s1.arch.trapped = false)
    (hLo : 0x80000000 ≤ s1.arch.pc.toNat) (hHi : s1.arch.pc.toNat + 4 ≤ 0x80001000)
    (hW1 : readU32 s1.arch.mem s1.arch.pc = encPpMac61 rd rs1 rs2 rs3)
    (hW2 : readU32 s2.arch.mem s2.arch.pc = encPpMac61 rd rs1 rs2 rs3)
    (hRd : rd ≠ 0#5)
    (hA1 : readReg3 s1.arch rs1 = BitVec.ofNat 64 k1a.val)
    (hA2 : readReg3 s1.arch rs2 = BitVec.ofNat 64 k2a.val)
    (hA3 : readReg3 s1.arch rs3 = BitVec.ofNat 64 msga.val)
    (hB1 : readReg3 s2.arch rs1 = BitVec.ofNat 64 k1b.val)
    (hB2 : readReg3 s2.arch rs2 = BitVec.ofNat 64 k2b.val)
    (hB3 : readReg3 s2.arch rs3 = BitVec.ofNat 64 msgb.val) :
    collectRtlCtTrace 4 s1 = collectRtlCtTrace 4 s2 ∧
    (readReg3 (rtlRun 4 s1).arch rd).toNat = (wcMac61 k1a k2a msga).val ∧
    (readReg3 (rtlRun 4 s2).arch rd).toNat = (wcMac61 k1b k2b msgb).val ∧
    SocCtLowEquivPmp (setRegTaint m rd (isSecretReg m rs1 || isSecretReg m rs2 || isSecretReg m rs3))
      (rtlRun 4 s1) (rtlRun 4 s2) ∧
    stage3PmpActive (rtlRun 4 s1).arch ∧
    stage3PmpActive (rtlRun 4 s2).arch := by
  have h := rtl_custom0_mac61_ct_trace_sound_pmp m rd rs1 rs2 rs3 k1a k2a msga k1b k2b msgb s1 s2
    (socCtLowEquivPmp_of_stage3PmpActive hPh1 hPh2 hReg hPmp1 hPmp2)
    hPriv hH hT hLo hHi hW1 hW2 hRd hA1 hA2 hA3 hB1 hB2 hB3
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
         stage3PmpActive_of_pmpRegsEq h.2.2.2.2.1 hPmp1,
         stage3PmpActive_of_pmpRegsEq h.2.2.2.2.2 hPmp2⟩

/-! ### Section 5: Adversarial Early-Exit Multiplier RTL CT Mutant (Witness + Counterexample) -/

/-- Adversarial hardware bug (`Mutant10`): a data-dependent early-exit RV64M multiplier that
    retires `mul rd, rs1, rs2` in 3 cycles (skipping `.wb` straight back to `.fetch`) whenever
    `readReg3 s.arch rs1 == 0#64`, breaking fixed-latency `Zkt` timing noninterference. -/
def rtlStepEarlyExitMul (s : SocState) : SocState :=
  if !s.arch.stopped && s.phase == .exec && s.fetchStatus == .ok then
    match s.decOp with
    | .stage3 (.mul rd rs1 _) =>
      if readReg3 s.arch rs1 == 0#64 then
        let stf := bumpWalk { s.arch with mcycle := s.arch.mcycle + 1 }
        let next := { writeReg3 stf rd 0#64 with pc := s.arch.pc + 4#64 }
        let sv39Next := next.privMode != PRIV_M && satpMode next.satp == SATP_MODE_SV39
        { s with
            arch := next
            phase := .fetch -- BUG: 3-cycle early-exit bypasses `.wb` when `rs1 == 0`!
            clkCount := s.clkCount + 1
            lastSignals :=
              { phase := .wb, pc := next.pc, privMode := next.privMode
              , pmpLockBits := pmpLockWireVec next.pmpcfg0, sv39Active := sv39Next } }
      else rtlStep s
    | _ => rtlStep s
  else rtlStep s

def rtlStepEarlyExitMulObs (s : SocState) : RtlCtObs :=
  let s' := rtlStepEarlyExitMul s
  let sig := s'.lastSignals
  { phase         := sig.phase
  , pc            := sig.pc
  , privMode      := sig.privMode
  , pmpLockBits   := sig.pmpLockBits
  , fetchStatus   := s'.fetchStatus
  , ir            := s'.ir
  , decOp         := if sig.phase == .fetch then none else some s'.decOp
  , memAddr       := rtlBusMemAddr s
  , vaultCe       := sig.vaultCe
  , vaultWe       := sig.vaultWe
  , vaultZeroize  := sig.vaultZeroize
  , mac61Active   := sig.mac61Active
  , custom0Active := sig.custom0Active
  , sv39Active    := sig.sv39Active
  , uartTxValid   := sig.uartTxValid
  , uartTxByte    := sig.uartTxByte }

def collectRtlCtTraceEarlyExit : Nat → SocState → List RtlCtObs
  | 0, _ => []
  | k + 1, s => rtlStepEarlyExitMulObs s :: collectRtlCtTraceEarlyExit k (rtlStepEarlyExitMul s)

/-- Concrete M-mode ROM test harness executing `mul a0, a0, a1` (`a0` = secret, `a1 = 7`)
    followed by `addi x0, x0, 0` (`nop`), parameterized by secret register value `secretA0`. -/
def mkEarlyExitMulState (secretA0 : BitVec 64) : SocState :=
  let rom : List (BitVec 32) := [encMul 10#5 10#5 11#5, encAddi 0#5 0#5 0#12]
  let base := mkStage3State rom [] []
  let arch := writeReg3 (writeReg3 base 10#5 secretA0) 11#5 7#64
  { arch := arch, pendingArch := arch }

def earlyExitMulStateZero : SocState := mkEarlyExitMulState 0#64
def earlyExitMulStateOne  : SocState := mkEarlyExitMulState 1#64

/-- **Headline Theorem 5 (`rtl_early_exit_mul_mutant_breaks_ct`):**
    Two `SocCtLowEquiv SECRET_A0_MASK` states differing ONLY in secret `a0` (`0` vs `1`) produce
    BIT-IDENTICAL 4-cycle `collectRtlCtTrace` on the verified fixed-latency `SocCore` RTL,
    whereas the data-dependent early-exit multiplier mutant (`rtlStepEarlyExitMul`) emits
    DISTINCT cycle-accurate RTL traces (retiring at cycle 3 vs cycle 4). -/
theorem rtl_early_exit_mul_mutant_breaks_ct :
    SocCtLowEquiv SECRET_A0_MASK earlyExitMulStateZero earlyExitMulStateOne ∧
    collectRtlCtTrace 4 earlyExitMulStateZero = collectRtlCtTrace 4 earlyExitMulStateOne ∧
    collectRtlCtTraceEarlyExit 4 earlyExitMulStateZero ≠
      collectRtlCtTraceEarlyExit 4 earlyExitMulStateOne := by
  refine ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩, rfl, rfl⟩, by decide, by decide⟩
  intro r hr
  have hne : r ≠ 10#5 := by
    intro h; subst h; revert hr; decide
  unfold earlyExitMulStateZero earlyExitMulStateOne mkEarlyExitMulState readReg3 writeReg3
  by_cases h0 : (r == 0#5) = true
  · simp [h0]
  · simp [h0, hne]

/-- **Headline Bundle (`rtl_const_time_headline_bundle`):**
    Unified cycle-accurate RTL constant-time certificate bundling:
    1. `rtl_checkLeafCt_trace_sound` (all `ConstTime`-certified RV64 leaf kernels),
    2. `rtl_checkLoopCt_trace_sound` (all `ConstTime`-certified multi-iteration loops w/ DRAM loads),
    3. `rtl_custom0_mac61_ct_trace_sound` (`custom-0` `pp.mac61` 4-cycle CT + `wcMac61` exactness),
    4. `rtl_early_exit_mul_mutant_breaks_ct` (verified fixed-latency RTL vs broken early-exit mutant). -/
theorem rtl_const_time_headline_bundle :
    (∀ pre retWord rd rs1 imm12 m m' s1 s2,
      SocCtLowEquiv m s1 s2 →
      s1.arch.privMode = PRIV_M → s1.arch.halted = false → s1.arch.trapped = false →
      0x80000000 ≤ s1.arch.pc.toNat → s1.arch.pc.toNat + 4 * (pre.length + 1) ≤ 0x80001000 →
      ctCodeAt s1.arch.mem s1.arch.pc (pre ++ [retWord]) →
      ctCodeAt s2.arch.mem s2.arch.pc (pre ++ [retWord]) →
      pre.all isStraightLineCtAlu = true →
      decodeStage3 retWord = .base (.jalr rd rs1 imm12) →
      jumpMisaligned ((readReg3 (runStage3 pre.length s1.arch) rs1 + imm12.signExtend 64) &&& ~~~1#64) = false →
      checkBlockCt (pre ++ [retWord]) m = some m' →
      collectRtlCtTrace (4 * (pre.length + 1)) s1 = collectRtlCtTrace (4 * (pre.length + 1)) s2 ∧
      SocCtLowEquiv m' (rtlRun (4 * (pre.length + 1)) s1) (rtlRun (4 * (pre.length + 1)) s2) ∧
      (rtlRun (4 * (pre.length + 1)) s1).arch = runStage3 (pre.length + 1) s1.arch ∧
      (rtlRun (4 * (pre.length + 1)) s2).arch = runStage3 (pre.length + 1) s2.arch) ∧
    (∀ mInit mInv preBody backBranch,
      checkLoopCt mInit mInv preBody backBranch = true →
      ∀ iters basePc s1 s2,
      SocCtLowEquiv mInit s1 s2 →
      s1.arch.pc = basePc → jumpMisaligned basePc = false →
      s1.arch.privMode = PRIV_M → s1.arch.halted = false → s1.arch.trapped = false →
      0x80000000 ≤ basePc.toNat → basePc.toNat + 4 * (preBody.length + 1) ≤ 0x80001000 →
      ctCodeAt s1.arch.mem basePc (preBody ++ [backBranch]) →
      ctCodeAt s2.arch.mem basePc (preBody ++ [backBranch]) →
      s1.arch.mstatus.getLsbD 17 = false → s2.arch.mstatus.getLsbD 17 = false →
      (∀ j < iters, CtLoadsInDram preBody (runStage3 (j * (preBody.length + 1)) s1.arch)) →
      (∀ j, j + 1 < iters → (runStage3 ((j + 1) * (preBody.length + 1)) s1.arch).pc = basePc) →
      collectRtlCtTrace (4 * (iters * (preBody.length + 1))) s1 =
        collectRtlCtTrace (4 * (iters * (preBody.length + 1))) s2 ∧
      SocCtLowEquiv mInv (rtlRun (4 * (iters * (preBody.length + 1))) s1)
                         (rtlRun (4 * (iters * (preBody.length + 1))) s2) ∧
      (rtlRun (4 * (iters * (preBody.length + 1))) s1).arch =
        runStage3 (iters * (preBody.length + 1)) s1.arch ∧
      (rtlRun (4 * (iters * (preBody.length + 1))) s2).arch =
        runStage3 (iters * (preBody.length + 1)) s2.arch) ∧
    (∀ m rd rs1 rs2 rs3 k1a k2a msga k1b k2b msgb s1 s2,
      SocCtLowEquiv m s1 s2 →
      s1.arch.privMode = PRIV_M → s1.arch.halted = false → s1.arch.trapped = false →
      0x80000000 ≤ s1.arch.pc.toNat → s1.arch.pc.toNat + 4 ≤ 0x80001000 →
      readU32 s1.arch.mem s1.arch.pc = encPpMac61 rd rs1 rs2 rs3 →
      readU32 s2.arch.mem s2.arch.pc = encPpMac61 rd rs1 rs2 rs3 →
      rd ≠ 0#5 →
      readReg3 s1.arch rs1 = BitVec.ofNat 64 k1a.val →
      readReg3 s1.arch rs2 = BitVec.ofNat 64 k2a.val →
      readReg3 s1.arch rs3 = BitVec.ofNat 64 msga.val →
      readReg3 s2.arch rs1 = BitVec.ofNat 64 k1b.val →
      readReg3 s2.arch rs2 = BitVec.ofNat 64 k2b.val →
      readReg3 s2.arch rs3 = BitVec.ofNat 64 msgb.val →
      collectRtlCtTrace 4 s1 = collectRtlCtTrace 4 s2 ∧
      (readReg3 (rtlRun 4 s1).arch rd).toNat = (wcMac61 k1a k2a msga).val ∧
      (readReg3 (rtlRun 4 s2).arch rd).toNat = (wcMac61 k1b k2b msgb).val ∧
      SocCtLowEquiv (setRegTaint m rd (isSecretReg m rs1 || isSecretReg m rs2 || isSecretReg m rs3))
        (rtlRun 4 s1) (rtlRun 4 s2)) ∧
    (SocCtLowEquiv SECRET_A0_MASK earlyExitMulStateZero earlyExitMulStateOne ∧
     collectRtlCtTrace 4 earlyExitMulStateZero = collectRtlCtTrace 4 earlyExitMulStateOne ∧
     collectRtlCtTraceEarlyExit 4 earlyExitMulStateZero ≠
       collectRtlCtTraceEarlyExit 4 earlyExitMulStateOne) :=
  ⟨rtl_checkLeafCt_trace_sound,
   rtl_checkLoopCt_trace_sound,
   rtl_custom0_mac61_ct_trace_sound,
   rtl_early_exit_mul_mutant_breaks_ct⟩

/-- **Browser Wasm-Budget Bundle (`rtl_ct_wasm_bundle`):**
    Self-contained `<= 22 MiB` browser `nanoda_lib` Wasm32 closure combining cycle-accurate
    `custom-0` `pp.mac61` RTL CT noninterference (`RefinementProof.rtl_custom0_mac61_eq_wcMac61`
    + `PhysProofISA.ConstTime` taint lattice) with the fixed-latency `SocCore` vs broken
    early-exit multiplier counterexample (`Mutant10`). Full leaf/loop RTL lifts
    (`rtl_checkBlockCt_trace_sound`, `rtl_checkLeafCt_trace_sound`, `rtl_checkLoopCt_trace_sound`,
    `rtl_const_time_headline_bundle`) are independently verified and axiom-gated in CI. -/
theorem rtl_ct_wasm_bundle :
    (∀ m rd rs1 rs2 rs3 k1a k2a msga k1b k2b msgb s1 s2,
      SocCtLowEquiv m s1 s2 →
      s1.arch.privMode = PRIV_M → s1.arch.halted = false → s1.arch.trapped = false →
      0x80000000 ≤ s1.arch.pc.toNat → s1.arch.pc.toNat + 4 ≤ 0x80001000 →
      readU32 s1.arch.mem s1.arch.pc = encPpMac61 rd rs1 rs2 rs3 →
      readU32 s2.arch.mem s2.arch.pc = encPpMac61 rd rs1 rs2 rs3 →
      rd ≠ 0#5 →
      readReg3 s1.arch rs1 = BitVec.ofNat 64 k1a.val →
      readReg3 s1.arch rs2 = BitVec.ofNat 64 k2a.val →
      readReg3 s1.arch rs3 = BitVec.ofNat 64 msga.val →
      readReg3 s2.arch rs1 = BitVec.ofNat 64 k1b.val →
      readReg3 s2.arch rs2 = BitVec.ofNat 64 k2b.val →
      readReg3 s2.arch rs3 = BitVec.ofNat 64 msgb.val →
      collectRtlCtTrace 4 s1 = collectRtlCtTrace 4 s2 ∧
      (readReg3 (rtlRun 4 s1).arch rd).toNat = (wcMac61 k1a k2a msga).val ∧
      (readReg3 (rtlRun 4 s2).arch rd).toNat = (wcMac61 k1b k2b msgb).val ∧
      SocCtLowEquiv (setRegTaint m rd (isSecretReg m rs1 || isSecretReg m rs2 || isSecretReg m rs3))
        (rtlRun 4 s1) (rtlRun 4 s2)) ∧
    (SocCtLowEquiv SECRET_A0_MASK earlyExitMulStateZero earlyExitMulStateOne ∧
     collectRtlCtTrace 4 earlyExitMulStateZero = collectRtlCtTrace 4 earlyExitMulStateOne ∧
     collectRtlCtTraceEarlyExit 4 earlyExitMulStateZero ≠
       collectRtlCtTraceEarlyExit 4 earlyExitMulStateOne) :=
  ⟨rtl_custom0_mac61_ct_trace_sound, rtl_early_exit_mul_mutant_breaks_ct⟩

/-! ### Section 6: Live Locked Stage-3 PMP + Sv39 `satp` Concrete Witness & Phase 3 Bundles -/

/-- Live Stage-3 Sv39 `satp` value (`MODE = 8` Sv39, root page-table PPN = `STAGE3_PT_BASE >>> 12`). -/
def STAGE3_LIVE_SV39_SATP : BitVec 64 :=
  (8#64 <<< 60) ||| (STAGE3_PT_BASE >>> 12)

/-- Concrete M-mode ROM test harness under ACTIVE 7-entry hardware-locked Stage-3 PMP
    (`STAGE3_PMPCFG0 = 0x00999B9D9B9D1818`, `pmpLockBits = 0x7C`) AND live Sv39 `satp`
    (`STAGE3_LIVE_SV39_SATP`), executing `mul a0, a0, a1` (`a0` = secret, `a1 = 7`) followed
    by `nop`. -/
def mkEarlyExitMulStateStage3Pmp (secretA0 : BitVec 64) (satpVal : BitVec 64 := STAGE3_LIVE_SV39_SATP) :
    SocState :=
  let rom : List (BitVec 32) := [encMul 10#5 10#5 11#5, encAddi 0#5 0#5 0#12]
  let base := mkStage3State rom [] []
  let locked : Stage3State :=
    { base with
        pmpcfg0 := STAGE3_PMPCFG0
        pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1
        pmpaddr2 := STAGE3_PMPADDR2, pmpaddr3 := STAGE3_PMPADDR3
        pmpaddr4 := STAGE3_PMPADDR4, pmpaddr5 := STAGE3_PMPADDR5
        pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7
        satp := satpVal }
  let arch := writeReg3 (writeReg3 locked 10#5 secretA0) 11#5 7#64
  { arch := arch, pendingArch := arch }

def earlyExitMulStage3Zero : SocState := mkEarlyExitMulStateStage3Pmp 0#64 STAGE3_LIVE_SV39_SATP
def earlyExitMulStage3One  : SocState := mkEarlyExitMulStateStage3Pmp 1#64 STAGE3_LIVE_SV39_SATP

/-- **Headline Theorem 6 (`rtl_early_exit_mul_mutant_breaks_ct_stage3Pmp`):**
    Under ACTIVE 7-entry locked Stage-3 PMP (`stage3PmpActive`, hardware lock bus `0x7C`) AND
    live Sv39 `satp` (`satpMode = SATP_MODE_SV39`), two `SocCtLowEquivPmp SECRET_A0_MASK` states
    differing ONLY in secret `a0` (`0` vs `1`) produce BIT-IDENTICAL 4-cycle `collectRtlCtTrace`
    on verified fixed-latency `SocCore` RTL, whereas `rtlStepEarlyExitMul` emits DISTINCT traces. -/
theorem rtl_early_exit_mul_mutant_breaks_ct_stage3Pmp :
    stage3PmpActive earlyExitMulStage3Zero.arch ∧
    stage3PmpActive earlyExitMulStage3One.arch ∧
    pmpLockWireVec earlyExitMulStage3Zero.arch.pmpcfg0 = 0x7C#8 ∧
    satpMode earlyExitMulStage3Zero.arch.satp = SATP_MODE_SV39 ∧
    SocCtLowEquivPmp SECRET_A0_MASK earlyExitMulStage3Zero earlyExitMulStage3One ∧
    collectRtlCtTrace 4 earlyExitMulStage3Zero = collectRtlCtTrace 4 earlyExitMulStage3One ∧
    collectRtlCtTraceEarlyExit 4 earlyExitMulStage3Zero ≠
      collectRtlCtTraceEarlyExit 4 earlyExitMulStage3One := by
  have hP0 : stage3PmpActive earlyExitMulStage3Zero.arch :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hP1 : stage3PmpActive earlyExitMulStage3One.arch :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hReg : RegLowEquiv SECRET_A0_MASK earlyExitMulStage3Zero.arch earlyExitMulStage3One.arch := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro r hr
    have hne : r ≠ 10#5 := by intro h; subst h; revert hr; decide
    unfold earlyExitMulStage3Zero earlyExitMulStage3One mkEarlyExitMulStateStage3Pmp readReg3 writeReg3
    by_cases h0 : (r == 0#5) = true
    · simp [h0]
    · simp [h0, hne]
  exact ⟨hP0, hP1, by decide, by decide,
         socCtLowEquivPmp_of_stage3PmpActive rfl rfl hReg hP0 hP1,
         by decide, by decide⟩

/-- **Phase 3 Locked Stage-3 PMP Headline Bundle (`rtl_const_time_stage3Pmp_headline_bundle`):**
    Unified cycle-accurate RTL constant-time certificate under ACTIVE 7-entry locked Stage-3 PMP
    (`STAGE3_PMPCFG0 = 0x00999B9D9B9D1818`, `pmpLockBits = 0x7C`, Bare or live Sv39 `satp`):
    1. `rtl_checkLeafCt_trace_sound_stage3Pmp` (all `ConstTime`-certified RV64 leaf kernels),
    2. `rtl_checkLoopCt_trace_sound_stage3Pmp` (all `ConstTime`-certified loops w/ DRAM loads),
    3. `rtl_custom0_mac61_ct_trace_sound_stage3Pmp` (`custom-0` `pp.mac61` 4-cycle CT + `wcMac61`),
    4. `rtl_early_exit_mul_mutant_breaks_ct_stage3Pmp` (locked Stage-3 + Sv39 fixed-latency vs mutant). -/
theorem rtl_const_time_stage3Pmp_headline_bundle :
    (∀ pre retWord rd rs1 imm12 m m' s1 s2,
      s1.phase = .fetch → s2.phase = .fetch →
      RegLowEquiv m s1.arch s2.arch →
      stage3PmpActive s1.arch → stage3PmpActive s2.arch →
      s1.arch.privMode = PRIV_M → s1.arch.halted = false → s1.arch.trapped = false →
      0x80000000 ≤ s1.arch.pc.toNat → s1.arch.pc.toNat + 4 * (pre.length + 1) ≤ 0x80001000 →
      ctCodeAt s1.arch.mem s1.arch.pc (pre ++ [retWord]) →
      ctCodeAt s2.arch.mem s2.arch.pc (pre ++ [retWord]) →
      pre.all isStraightLineCtAlu = true →
      decodeStage3 retWord = .base (.jalr rd rs1 imm12) →
      jumpMisaligned ((readReg3 (runStage3 pre.length s1.arch) rs1 + imm12.signExtend 64) &&& ~~~1#64) = false →
      checkBlockCt (pre ++ [retWord]) m = some m' →
      collectRtlCtTrace (4 * (pre.length + 1)) s1 = collectRtlCtTrace (4 * (pre.length + 1)) s2 ∧
      SocCtLowEquivPmp m' (rtlRun (4 * (pre.length + 1)) s1) (rtlRun (4 * (pre.length + 1)) s2) ∧
      stage3PmpActive (rtlRun (4 * (pre.length + 1)) s1).arch ∧
      stage3PmpActive (rtlRun (4 * (pre.length + 1)) s2).arch ∧
      (rtlRun (4 * (pre.length + 1)) s1).arch = runStage3 (pre.length + 1) s1.arch ∧
      (rtlRun (4 * (pre.length + 1)) s2).arch = runStage3 (pre.length + 1) s2.arch) ∧
    (∀ mInit mInv preBody backBranch,
      checkLoopCt mInit mInv preBody backBranch = true →
      ∀ iters basePc s1 s2,
      s1.phase = .fetch → s2.phase = .fetch →
      RegLowEquiv mInit s1.arch s2.arch →
      stage3PmpActive s1.arch → stage3PmpActive s2.arch →
      s1.arch.pc = basePc → jumpMisaligned basePc = false →
      s1.arch.privMode = PRIV_M → s1.arch.halted = false → s1.arch.trapped = false →
      0x80000000 ≤ basePc.toNat → basePc.toNat + 4 * (preBody.length + 1) ≤ 0x80001000 →
      ctCodeAt s1.arch.mem basePc (preBody ++ [backBranch]) →
      ctCodeAt s2.arch.mem basePc (preBody ++ [backBranch]) →
      s1.arch.mstatus.getLsbD 17 = false → s2.arch.mstatus.getLsbD 17 = false →
      (∀ j < iters, CtLoadsInDram preBody (runStage3 (j * (preBody.length + 1)) s1.arch)) →
      (∀ j, j + 1 < iters → (runStage3 ((j + 1) * (preBody.length + 1)) s1.arch).pc = basePc) →
      collectRtlCtTrace (4 * (iters * (preBody.length + 1))) s1 =
        collectRtlCtTrace (4 * (iters * (preBody.length + 1))) s2 ∧
      SocCtLowEquivPmp mInv (rtlRun (4 * (iters * (preBody.length + 1))) s1)
                            (rtlRun (4 * (iters * (preBody.length + 1))) s2) ∧
      stage3PmpActive (rtlRun (4 * (iters * (preBody.length + 1))) s1).arch ∧
      stage3PmpActive (rtlRun (4 * (iters * (preBody.length + 1))) s2).arch ∧
      (rtlRun (4 * (iters * (preBody.length + 1))) s1).arch =
        runStage3 (iters * (preBody.length + 1)) s1.arch ∧
      (rtlRun (4 * (iters * (preBody.length + 1))) s2).arch =
        runStage3 (iters * (preBody.length + 1)) s2.arch) ∧
    (∀ m rd rs1 rs2 rs3 k1a k2a msga k1b k2b msgb s1 s2,
      s1.phase = .fetch → s2.phase = .fetch →
      RegLowEquiv m s1.arch s2.arch →
      stage3PmpActive s1.arch → stage3PmpActive s2.arch →
      s1.arch.privMode = PRIV_M → s1.arch.halted = false → s1.arch.trapped = false →
      0x80000000 ≤ s1.arch.pc.toNat → s1.arch.pc.toNat + 4 ≤ 0x80001000 →
      readU32 s1.arch.mem s1.arch.pc = encPpMac61 rd rs1 rs2 rs3 →
      readU32 s2.arch.mem s2.arch.pc = encPpMac61 rd rs1 rs2 rs3 →
      rd ≠ 0#5 →
      readReg3 s1.arch rs1 = BitVec.ofNat 64 k1a.val →
      readReg3 s1.arch rs2 = BitVec.ofNat 64 k2a.val →
      readReg3 s1.arch rs3 = BitVec.ofNat 64 msga.val →
      readReg3 s2.arch rs1 = BitVec.ofNat 64 k1b.val →
      readReg3 s2.arch rs2 = BitVec.ofNat 64 k2b.val →
      readReg3 s2.arch rs3 = BitVec.ofNat 64 msgb.val →
      collectRtlCtTrace 4 s1 = collectRtlCtTrace 4 s2 ∧
      (readReg3 (rtlRun 4 s1).arch rd).toNat = (wcMac61 k1a k2a msga).val ∧
      (readReg3 (rtlRun 4 s2).arch rd).toNat = (wcMac61 k1b k2b msgb).val ∧
      SocCtLowEquivPmp (setRegTaint m rd (isSecretReg m rs1 || isSecretReg m rs2 || isSecretReg m rs3))
        (rtlRun 4 s1) (rtlRun 4 s2) ∧
      stage3PmpActive (rtlRun 4 s1).arch ∧
      stage3PmpActive (rtlRun 4 s2).arch) ∧
    (stage3PmpActive earlyExitMulStage3Zero.arch ∧
     stage3PmpActive earlyExitMulStage3One.arch ∧
     pmpLockWireVec earlyExitMulStage3Zero.arch.pmpcfg0 = 0x7C#8 ∧
     satpMode earlyExitMulStage3Zero.arch.satp = SATP_MODE_SV39 ∧
     SocCtLowEquivPmp SECRET_A0_MASK earlyExitMulStage3Zero earlyExitMulStage3One ∧
     collectRtlCtTrace 4 earlyExitMulStage3Zero = collectRtlCtTrace 4 earlyExitMulStage3One ∧
     collectRtlCtTraceEarlyExit 4 earlyExitMulStage3Zero ≠
       collectRtlCtTraceEarlyExit 4 earlyExitMulStage3One) :=
  ⟨rtl_checkLeafCt_trace_sound_stage3Pmp,
   rtl_checkLoopCt_trace_sound_stage3Pmp,
   rtl_custom0_mac61_ct_trace_sound_stage3Pmp,
   rtl_early_exit_mul_mutant_breaks_ct_stage3Pmp⟩

/-- **Phase 3 Browser Wasm-Budget Bundle (`rtl_ct_stage3Pmp_wasm_bundle`):**
    Self-contained `<= 22 MiB` browser `nanoda_lib` Wasm32 closure proving cycle-accurate
    `custom-0` `pp.mac61` RTL CT noninterference AND fixed-latency vs broken early-exit
    multiplier separation under ACTIVE 7-entry locked Stage-3 PMP (`STAGE3_PMPCFG0`,
    `pmpLockBits = 0x7C`) + live Sv39 `satp`. -/
theorem rtl_ct_stage3Pmp_wasm_bundle :
    (∀ m rd rs1 rs2 rs3 k1a k2a msga k1b k2b msgb s1 s2,
      s1.phase = .fetch → s2.phase = .fetch →
      RegLowEquiv m s1.arch s2.arch →
      stage3PmpActive s1.arch → stage3PmpActive s2.arch →
      s1.arch.privMode = PRIV_M → s1.arch.halted = false → s1.arch.trapped = false →
      0x80000000 ≤ s1.arch.pc.toNat → s1.arch.pc.toNat + 4 ≤ 0x80001000 →
      readU32 s1.arch.mem s1.arch.pc = encPpMac61 rd rs1 rs2 rs3 →
      readU32 s2.arch.mem s2.arch.pc = encPpMac61 rd rs1 rs2 rs3 →
      rd ≠ 0#5 →
      readReg3 s1.arch rs1 = BitVec.ofNat 64 k1a.val →
      readReg3 s1.arch rs2 = BitVec.ofNat 64 k2a.val →
      readReg3 s1.arch rs3 = BitVec.ofNat 64 msga.val →
      readReg3 s2.arch rs1 = BitVec.ofNat 64 k1b.val →
      readReg3 s2.arch rs2 = BitVec.ofNat 64 k2b.val →
      readReg3 s2.arch rs3 = BitVec.ofNat 64 msgb.val →
      collectRtlCtTrace 4 s1 = collectRtlCtTrace 4 s2 ∧
      (readReg3 (rtlRun 4 s1).arch rd).toNat = (wcMac61 k1a k2a msga).val ∧
      (readReg3 (rtlRun 4 s2).arch rd).toNat = (wcMac61 k1b k2b msgb).val ∧
      SocCtLowEquivPmp (setRegTaint m rd (isSecretReg m rs1 || isSecretReg m rs2 || isSecretReg m rs3))
        (rtlRun 4 s1) (rtlRun 4 s2) ∧
      stage3PmpActive (rtlRun 4 s1).arch ∧
      stage3PmpActive (rtlRun 4 s2).arch) ∧
    (stage3PmpActive earlyExitMulStage3Zero.arch ∧
     stage3PmpActive earlyExitMulStage3One.arch ∧
     pmpLockWireVec earlyExitMulStage3Zero.arch.pmpcfg0 = 0x7C#8 ∧
     satpMode earlyExitMulStage3Zero.arch.satp = SATP_MODE_SV39 ∧
     SocCtLowEquivPmp SECRET_A0_MASK earlyExitMulStage3Zero earlyExitMulStage3One ∧
     collectRtlCtTrace 4 earlyExitMulStage3Zero = collectRtlCtTrace 4 earlyExitMulStage3One ∧
     collectRtlCtTraceEarlyExit 4 earlyExitMulStage3Zero ≠
       collectRtlCtTraceEarlyExit 4 earlyExitMulStage3One) :=
  ⟨rtl_custom0_mac61_ct_trace_sound_stage3Pmp, rtl_early_exit_mul_mutant_breaks_ct_stage3Pmp⟩

end PhysProofSoC.RtlConstTime
