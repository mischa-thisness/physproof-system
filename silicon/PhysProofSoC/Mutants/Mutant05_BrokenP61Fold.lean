import PhysProofSoC.Mac61Tile

/-!
# Mutant 05 — Wrong 60-Bit Mask in Hardware Mersenne-61 Fold (MUST FAIL LEAN KERNEL)

Adversarial hardware bug: truncates `hwMac61` with a 60-bit mask (`2^60 - 1`) instead of the
Pocklington-certified Mersenne prime `P61 = 2^61 - 1`, breaking field arithmetic and Wegman-Carter
unconditional forgery security.
The Lean 4 kernel MUST reject `mutant05_mac61_exact`!
-/

namespace PhysProofSoC.Mutants.Mutant05

open PhysProofISA.ItsCrypto
open PhysProofSoC.Mac61Tile

def hwMac61Mutant (k1 k2 msg : BitVec 64) : BitVec 64 :=
  hwMac61 k1 k2 msg &&& 0x0FFFFFFFFFFFFFFF#64 -- BUG: drops bit 60!

/-- The hardware tag of `k1 = 1`, `k2 = 0`, `msg = 2^60` is the Wegman-Carter tag (bit 60 set). -/
abbrev Spec (mac : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) : Prop :=
  (mac 1#64 0#64 (1#64 <<< 60)).toNat =
    (wcMac61 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2 ^ 60, by decide⟩).val

-- CONTROL: hwMac61Mutant => hwMac61
/-- MUST FAIL: fails on concrete `k1=1, k2=0, msg=2^60` where tag bit 60 is 1. -/
theorem mutant05_mac61_exact : Spec hwMac61Mutant := by
  decide

/-- Counterexample: the concrete tag above differs. -/
theorem mutant05_counterexample : ¬ Spec hwMac61Mutant := by
  decide

end PhysProofSoC.Mutants.Mutant05
