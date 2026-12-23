import PhysProofSoC.SocCore

/-!
# Mutant 04 — Skip Hardware Vault Zeroizer Clear (MUST FAIL LEAN KERNEL)

Adversarial hardware bug: zeroizer reports erasure telemetry without actually writing `0#64`
to the Secret Vault SRAM slot.
The Lean 4 kernel MUST reject `mutant04_zeroize_clears_slot`!
-/

namespace PhysProofSoC.Mutants.Mutant04

open PhysProofISA.Rv64
open PhysProofSoC.LandauerTile
open PhysProofSoC.SocCore

def hwZeroizeMutant (mem : BitVec 64 → BitVec 8) (off : BitVec 64) :
    (BitVec 64 → BitVec 8) × Nat × Nat :=
  let slotAddr : BitVec 64 := VAULT_BASE + (off &&& 0xFF8#64)
  let oldWord  : BitVec 64 := readU64 mem slotAddr
  (mem, bitErasures oldWord 0#64, bitToggles oldWord 0#64) -- BUG: forgot writeU64 0#64!

/-- After the zeroize strobe the addressed Vault slot reads as 0. -/
abbrev Spec (zeroize : (BitVec 64 → BitVec 8) → BitVec 64 → (BitVec 64 → BitVec 8) × Nat × Nat) :
    Prop :=
  ∀ (mem : BitVec 64 → BitVec 8) (off : BitVec 64),
    let slot := VAULT_BASE + (off &&& 0xFF8#64)
    readU64 (zeroize mem off).1 slot = 0#64

-- CONTROL: hwZeroizeMutant => hwZeroizeVaultSlot
/-- MUST FAIL: Secret Vault slot retains previous plaintext secret after zeroize strobe. -/
theorem mutant04_zeroize_clears_slot : Spec hwZeroizeMutant := by
  intro mem off
  dsimp only [hwZeroizeMutant]
  generalize VAULT_BASE + (off &&& 0xFF8#64) = slot
  have hne : ∀ i j : BitVec 64, (slot + i == slot + j) = (i == j) := by
    intro i j
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact BitVec.add_right_inj slot
  have hl : ∀ j : BitVec 64, (slot == slot + j) = (0#64 == j) := by
    intro j
    simpa using hne 0#64 j
  simp [readU64, writeU64, writeByte, hne, hl]

/-- Counterexample: every Vault byte is `0xA5` before the strobe on slot 0. -/
theorem mutant04_counterexample : ¬ Spec hwZeroizeMutant := by
  intro h
  have h1 := h (fun _ => 0xA5#8) 0#64
  revert h1
  decide

end PhysProofSoC.Mutants.Mutant04
