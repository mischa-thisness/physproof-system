import PhysProofISA.ConstTime

/-!
# PhysProofOS.ConstTime — Backwards-Compatible Re-Export of `PhysProofISA.ConstTime`

Hoisted to `isa/PhysProofISA/ConstTime.lean` in Phase 2 so both Layer 4 (`PhysProofOS`) and
Layer 2 (`PhysProofSoC`, zero `os/` dependency) share a single canonical architectural
constant-time leakage model and reflective taint verifier over `PhysProofISA.{Rv64Isa, Stage3Isa}`.

Imports strictly `PhysProofISA.ConstTime` (zero `PhysProofOS.*` dependencies).
-/

namespace PhysProofOS.ConstTime

export PhysProofISA.ConstTime (
  CtLeakEvent
  stepCtEvent
  collectCtTrace
  TaintMask
  isSecretReg
  setRegTaint
  taintMaskOf
  taintSubset
  RegLowEquiv
  regLowEquiv_mono
  checkInstrCt
  isStraightLineCtAlu
  isStraightLineCtStep
  isBackBranchWithOff
  checkBlockCt
  checkBlockCtOk
  checkLoopCt
  stepStage3_fetch_mmode_pmpOff
  checkInstrCt_event_sound
  checkInstrCt_step_alu_sound
  ctCodeAt
  checkBlockCt_cons_step
  checkBlockCt_append_step
  collectCtTrace_add
  runStage3_add
  checkBlockCt_trace_sound
  checkInstrCt_step_load_sound
  checkInstrCt_step_jalr_sound
  checkBlockCt_append_singleton
  checkLeafCt_trace_sound
  checkInstrCt_step_branch_sound
  CtLoadsInDram
  checkBlockCt_step_trace_sound
  checkLoopCt_sound
  CtMModePmpReady
  PmpRegsEq
  ctMModePmpReady_of_pmpOff
  ctMModePmpReady_of_stage1Pmp
  ctMModePmpReady_of_stage3PmpActive
  checkBlockCt_trace_sound_pmp
  checkBlockCt_trace_sound_stage3Pmp
  checkLeafCt_trace_sound_pmp
  checkLeafCt_trace_sound_stage3Pmp
  checkLoopCt_sound_pmp
  checkLoopCt_sound_stage3Pmp
  SECRET_A0_MASK
  mutant_secret_branch_rejected
  mutant_secret_load_addr_rejected
  mutant_secret_store_addr_rejected
  mutant_secret_divu_rejected
  mutant_secret_remu_rejected
  mutant_secret_jalr_rejected
  mutant_transitive_taint_branch_rejected
  mutant_internal_branch_skip_untaint_rejected
  public_loop_branch_and_ret_accepted
)

end PhysProofOS.ConstTime
