import PhysProofSoC.SocCore

/-!
# Mutant 06 — Break Hardware W^X by Allowing U-Mode Exec from U-Data (MUST FAIL LEAN KERNEL)

Adversarial hardware bug: fetch stage accepts `PMP_R` instead of `PMP_X`, letting untrusted
U-mode execute shellcode directly out of the writable U-Data sandbox (`0x8000_3000..0x8000_3FFF`).
The Lean 4 kernel MUST reject `mutant06_wx_enforced`!
-/

namespace PhysProofSoC.Mutants.Mutant06

open PhysProofISA.Rv64
open PhysProofISA.Stage3Isa
open PhysProofSoC.SocCore

def mutantFetchAllowed (st : SecureState) : Bool :=
  pmpAllowRange st st.pc 4 PMP_R && inDramRange st.pc 4 -- BUG: checks R instead of X!

/-- The fetch check of the real RTL model: does `rtlStep` latch the fetch as allowed? -/
def rtlFetchAllowed (st : SecureState) : Bool :=
  let arch : Stage3State :=
    { pc := st.pc, privMode := st.privMode, pmpcfg0 := st.pmpcfg0
    , pmpaddr0 := st.pmpaddr0, pmpaddr1 := st.pmpaddr1
    , pmpaddr2 := st.pmpaddr2, pmpaddr3 := st.pmpaddr3 }
  (rtlStep { arch := arch, pendingArch := arch }).fetchStatus == .ok

/-- Under the Stage-1 PMP configuration, a U-mode fetch at `0x8000_3000` (U-Data) is denied. -/
abbrev Spec (fetchAllowed : SecureState → Bool) : Prop :=
  let st : SecureState :=
    { pc := UDATA_BASE, privMode := PRIV_U
    , pmpcfg0 := STAGE1_PMPCFG0, pmpaddr0 := STAGE1_PMPADDR0
    , pmpaddr1 := STAGE1_PMPADDR1, pmpaddr2 := STAGE1_PMPADDR2, pmpaddr3 := STAGE1_PMPADDR3 }
  fetchAllowed st = false

-- CONTROL: mutantFetchAllowed => rtlFetchAllowed
/-- MUST FAIL: under Stage-1 PMP, U-mode fetch at `0x8000_3000` (U-Data) must be denied. -/
theorem mutant06_wx_enforced : Spec mutantFetchAllowed := by
  decide

/-- Counterexample: the mutant allows that fetch. -/
theorem mutant06_counterexample : ¬ Spec mutantFetchAllowed := by
  decide

/-- The real check is not "always deny": the U-mode fetch at `0x8000_2000` (U-Code) is allowed. -/
theorem mutant06_real_check_allows_ucode :
    rtlFetchAllowed
      { pc := UCODE_BASE, privMode := PRIV_U
      , pmpcfg0 := STAGE1_PMPCFG0, pmpaddr0 := STAGE1_PMPADDR0
      , pmpaddr1 := STAGE1_PMPADDR1, pmpaddr2 := STAGE1_PMPADDR2, pmpaddr3 := STAGE1_PMPADDR3 } = true := by
  decide

end PhysProofSoC.Mutants.Mutant06
