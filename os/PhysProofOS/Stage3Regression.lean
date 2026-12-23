import PhysProofOS.Stage3Sv39Ipc

/-!
# PhysProofOS.Stage3Regression — The Isolation Contract Rejects the ROM It Was Written For

An earlier `bootStage3SuperoptRom` had two faults. On `SYS_IPC_SEND_MAC` it cleared only `a0`, `a1`,
`a7` and the kernel's scratch registers, so Domain B received Domain A's `sp`, `gp`, `tp`, `a2-a6` and
`s0-s11`. It also served both IPC syscalls to either domain, so Domain B could replace the message in
the mailbox by its own, with a valid tag. The boot run (`passesStage3Boot`) does not notice, because
its payloads neither use those registers nor make each other's syscalls.

This file keeps the words of that ROM and proves that the boot run accepts them and the isolation
probe rejects them, and that both current ROMs refuse the forged message. All of these are statements
about single runs from reset.
-/

namespace PhysProofOS.Stage3Sv39Ipc

open PhysProofISA.Rv64
open PhysProofISA.Stage3Isa
open PhysProofISA.ItsCrypto

/-- The superoptimised Stage-3 ROM before the fix (193 instructions). Not used by anything but the
    theorems below. -/
def leakyStage3Rom : List (BitVec 32) :=
  [ 0x00008297#32, 0x000013B7#32, 0x00139313#32, 0x34131073#32, 0x20002337#32, 0x40130313#32
  , 0x0062B023#32, 0x007282B3#32, 0x40030313#32, 0x0062B023#32, 0x007282B3#32, 0x20001E37#32
  , 0x8DBE0E13#32, 0x01C2B823#32, 0x3FCE0E13#32, 0x01C2BC23#32, 0x007282B3#32, 0x00730333#32
  , 0x80030313#32, 0x0062B023#32, 0x007282B3#32, 0x40030313#32, 0x0062B023#32, 0x007282B3#32
  , 0x404E0E13#32, 0x03C2B023#32, 0x3FCE0E13#32, 0x03C2B423#32, 0x407E0E33#32, 0x01C2B423#32
  , 0x0002BC23#32, 0x00001297#32, 0x0A500313#32, 0xF8628223#32, 0x13370337#32, 0x02031313#32
  , 0x5A536313#32, 0xFA62B223#32, 0x0CAFE337#32, 0x02031313#32, 0x3C336313#32, 0xFA62B623#32
  , 0x00000297#32, 0x0A028293#32, 0x30529073#32, 0x200002B7#32, 0x1FF28293#32, 0x3B029073#32
  , 0x40028293#32, 0x3B129073#32, 0x40028293#32, 0x3B229073#32, 0x40028293#32, 0x3B329073#32
  , 0x40028293#32, 0x3B429073#32, 0x40028293#32, 0x3B529073#32, 0x200032B7#32, 0xFFF28293#32
  , 0x3B629073#32, 0x4DCE92B7#32, 0xC0C28293#32, 0x00129293#32, 0x3002B073#32, 0x0099A337#32
  , 0xB9D30313#32, 0x02031313#32, 0x0062E2B3#32, 0x3A029073#32, 0x800012B7#32, 0x02029293#32
  , 0x00080337#32, 0x0062E2B3#32, 0x0082E293#32, 0x18029073#32, 0x12000073#32, 0x00000293#32
  , 0x00000313#32, 0x00000393#32, 0x00000E13#32, 0x30200073#32, 0x342022F3#32, 0xFF828293#32
  , 0x10029863#32, 0x00001297#32, 0xECC2BE03#32, 0xED42BE83#32, 0xFFD88313#32, 0x06031663#32
  , 0x00050F13#32, 0x158000EF#32, 0xEEA2B623#32, 0xEE62BA23#32, 0x100002B7#32, 0x04900313#32
  , 0x00628023#32, 0x05000313#32, 0x00628023#32, 0x04300313#32, 0x00628023#32, 0x05F00313#32
  , 0x00628023#32, 0x800022B7#32, 0x02029293#32, 0x00080337#32, 0x0062E2B3#32, 0x00B2E293#32
  , 0x18029073#32, 0x12000073#32, 0x000042B7#32, 0x34129073#32, 0x00000513#32, 0x00000593#32
  , 0x00000893#32, 0x0680006F#32, 0x341023F3#32, 0x00438393#32, 0x34139073#32, 0xFFF30313#32
  , 0x06031C63#32, 0xEEC2BF03#32, 0x00AF4F33#32, 0xEF42B283#32, 0x0D4000EF#32, 0x00531A63#32
  , 0x00100513#32, 0x5F4343B7#32, 0x14D38393#32, 0x0100006F#32, 0x00000513#32, 0x5F4A43B7#32
  , 0x55238393#32, 0x10000337#32, 0x00730023#32, 0x0083D393#32, 0x00730023#32, 0x0083D393#32
  , 0x00730023#32, 0x0083D393#32, 0x00730023#32, 0x00000E13#32, 0x00000E93#32, 0x00000F13#32
  , 0x00000F93#32, 0x00000093#32, 0x00000293#32, 0x00000313#32, 0x00000393#32, 0x30200073#32
  , 0xFFF00513#32, 0xFD9FF06F#32, 0xFFB28293#32, 0x02029A63#32, 0x341022F3#32, 0x00428293#32
  , 0x34129073#32, 0x100002B7#32, 0x04D00313#32, 0x00628023#32, 0x00628023#32, 0x05500313#32
  , 0x00628023#32, 0x05F00313#32, 0x00628023#32, 0xFB1FF06F#32, 0x00828293#32, 0x02029063#32
  , 0x10000337#32, 0x04F00393#32, 0x00730023#32, 0x04B00393#32, 0x00730023#32, 0x00A00393#32
  , 0x00730023#32, 0x10500073#32, 0xFFDFF06F#32, 0xFFF00F93#32, 0x003FDF93#32, 0x03EE0333#32
  , 0x03EE33B3#32, 0x00339393#32, 0x03D35F13#32, 0x01E3E3B3#32, 0x01F37333#32, 0x00730333#32
  , 0x01D30333#32, 0x03D35393#32, 0x01F37333#32, 0x00730333#32, 0x01F36463#32, 0x41F30333#32
  , 0x00008067#32 ]

/-- The returns to U-mode, and the final state, when `mRom` runs the isolation probe. -/
def stage3ProbeRun (mRom : List (BitVec 32)) : List Stage3Return × Stage3State :=
  traceStage3Returns STAGE3_PROBE_FUEL (stage3ProbeState mRom) []

/-- The boot run alone accepts the old ROM. -/
theorem leakyStage3Rom_passes_boot : passesStage3Boot leakyStage3Rom 302 = true := by
  decide +kernel

/-- The isolation probe rejects it. The third return to U-mode is the first entry into Domain B. There
    `sp`, `s0` and `a2` still hold the values that Domain A gave them. At the end the mailbox holds
    Domain B's own message `1` under a valid tag. -/
theorem leakyStage3Rom_fails_isolation :
    passesStage3Isolation leakyStage3Rom = false ∧
    ((stage3ProbeRun leakyStage3Rom).1[2]?.map fun r =>
        (r.pc, r.satp, [(2, 0x102#64), (8, 0x108#64), (12, 0x10C#64)].all r.nonzero.contains)) =
      some (0x4000#64, SATP_DOMB, true) ∧
    readU64 (stage3ProbeRun leakyStage3Rom).2.mem STAGE3_IPC_MSG_ADDR = 1#64 ∧
    (readU64 (stage3ProbeRun leakyStage3Rom).2.mem STAGE3_IPC_TAG_ADDR).toNat =
      (wcMac61 STAGE3_WC_K1_FIN STAGE3_WC_K2_FIN 1).val := by
  decide +kernel

/-- So the whole contract rejects it, for every cycle count. -/
theorem leakyStage3Rom_rejected (cycles : Nat) :
    passesStage3Contract leakyStage3Rom cycles = false := by
  unfold passesStage3Contract
  rw [leakyStage3Rom_fails_isolation.1, Bool.and_false]

private theorem stage3ProbeRun_of_contract {mRom : List (BitVec 32)} {cycles : Nat}
    (h : passesStage3Contract mRom cycles = true) :
    (stage3ProbeRun mRom).1 = expectedProbeReturns ∧
    (stage3ProbeRun mRom).2.halted = true ∧
    readU64 (stage3ProbeRun mRom).2.mem STAGE3_IPC_MSG_ADDR = STAGE3_PROBE_MSG ∧
    (readU64 (stage3ProbeRun mRom).2.mem STAGE3_IPC_TAG_ADDR).toNat =
      (wcMac61 STAGE3_WC_K1_FIN STAGE3_WC_K2_FIN STAGE3_PROBE_MSG_FIN).val := by
  unfold passesStage3Contract at h
  have hI := ((Bool.and_eq_true _ _).mp h).2
  unfold passesStage3Isolation stage3ProbeOk at hI
  simp only [Bool.and_eq_true, beq_iff_eq] at hI
  obtain ⟨⟨⟨⟨⟨⟨⟨hRet, hHalt⟩, _⟩, _⟩, _⟩, hMsg⟩, hTag⟩, _⟩ := hI
  exact ⟨hRet, hHalt, hMsg, hTag⟩

/-- Both current ROMs keep the two domains apart on the isolation probe. Domain B starts with every
    register zero although Domain A had set all of them. Domain B's attempt to send a message is
    refused (`a0 = -1`), and the mailbox still holds Domain A's message and its tag at the end. -/
theorem stage3_roms_isolate_probe (mRom : List (BitVec 32))
    (hRom : mRom = bootStage3BaselineRom ∨ mRom = bootStage3SuperoptRom) :
    (stage3ProbeRun mRom).1 = expectedProbeReturns ∧
    (stage3ProbeRun mRom).2.halted = true ∧
    readU64 (stage3ProbeRun mRom).2.mem STAGE3_IPC_MSG_ADDR = STAGE3_PROBE_MSG ∧
    (readU64 (stage3ProbeRun mRom).2.mem STAGE3_IPC_TAG_ADDR).toNat =
      (wcMac61 STAGE3_WC_K1_FIN STAGE3_WC_K2_FIN STAGE3_PROBE_MSG_FIN).val := by
  rcases hRom with rfl | rfl
  · exact stage3ProbeRun_of_contract stage3_baseline_boots_ok.1
  · exact stage3ProbeRun_of_contract stage3_superopt_boots_ok.1

end PhysProofOS.Stage3Sv39Ipc
