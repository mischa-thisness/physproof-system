import PhysProofOS.StrictMac

/-!
# PhysProofOS.StrictMacBoot — runs of the second kernel from reset

* `strict_boots_ok`: `bootStage3StrictRom` meets the same contract as the two published kernels, `passesStage3Contract`: with the two
  demonstration programs it sends `IPC_MAC_REJ_MMU_OK` and stops as expected, and it passes the isolation probe. It has 218
  instructions, the published one 214, and this run takes 339 cycles of the model instead of 330.
* `strict_refuses_example`: the run of `tampered_message_accepted` with the second kernel. `A` sends 1, and `B` asks about `2^61`. The
  answer is -1 instead of 1.
* `strict_confirms_example`: if `B` asks about the message itself, the answer is 1.

These are single runs. `PhysProofOS.StrictMac` has the statements for all messages.
-/

namespace PhysProofOS.Isolation

open PhysProofISA.Rv64
open PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
/-- The second kernel meets the contract of the published ones. -/
theorem strict_boots_ok : bootStage3StrictRom.length = 218 ∧ passesStage3Contract bootStage3StrictRom 339 = true := by
  refine ⟨by decide, ?_⟩
  decide +kernel

/-- `B` asks about the message as it is, and stops with the answer in `a0`. -/
def asksTrue : List (BitVec 32) := [encAddi 17#5 0#5 4#12, encEcall, encEbreak]

/-- The machine with the second kernel and two programs, after `n` instructions. -/
def strictAfter (n : Nat) (a b : List (BitVec 32)) : Stage3State := runStage3 n (start (initStage3Mem bootStage3StrictRom a b))

private def endsWith (st : Stage3State) (v : BitVec 64) : Bool := st.halted && st.satp == SATP_DOMB && st.regs 10#5 == v

private theorem of_ends {st : Stage3State} {v : BitVec 64} (h : endsWith st v = true) :
    st.halted = true ∧ st.satp = SATP_DOMB ∧ st.regs 10#5 = v := by
  simp only [endsWith, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
/-- `A` sends 1 and `B` asks about `2^61`. The published kernel confirms that (`tampered_message_accepted`), the second one refuses it. -/
theorem strict_refuses_example : (strictAfter 260 sends1 flips).halted = true ∧ (strictAfter 260 sends1 flips).satp = SATP_DOMB ∧
    (strictAfter 260 sends1 flips).regs 10#5 = -1#64 := of_ends (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
/-- `A` sends 1 and `B` asks about 1. The second kernel confirms it. -/
theorem strict_confirms_example : (strictAfter 260 sends1 asksTrue).halted = true ∧ (strictAfter 260 sends1 asksTrue).satp = SATP_DOMB ∧
    (strictAfter 260 sends1 asksTrue).regs 10#5 = 1#64 := of_ends (by decide +kernel)

end PhysProofOS.Isolation
