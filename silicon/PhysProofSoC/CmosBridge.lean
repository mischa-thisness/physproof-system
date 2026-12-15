import PhysProofSoC.Cmos0
import PhysProofSoC.RtlIr
import PhysProofSoC.LandauerTile

/-!
# PhysProofSoC.CmosBridge — Tier-1 Observational Equivalence (`Cmos0` -> `RtlIr` & `LandauerTile`)

One-way Tier-1 `kernel_pure` bridge (`⊆ {propext, Classical.choice, Quot.sound}`,
`0 sorryAx`, `0 ofReduceBool`, `0` custom axioms) connecting the pure-`CIC_0` `Fin n`-indexed
transistor-level CMOS models in `PhysProofSoC.Cmos0` to the existing Tier-1 `BitVec` RTL IR
and Landauer models in `PhysProofSoC.RtlIr` and `PhysProofSoC.LandauerTile`:
1. **`SOC-001`** (`cmos_vault_gate_refines_rtlIr`): exact bit-for-bit equivalence across
   `vault_ce`, `vault_we`, `vault_zeroize_en`, and all 64 wires of `vault_rdata_bus`.
2. **`SOC-002`** (`cmos_pmp_lock_byte_refines_rtlIr`): exact bit-for-bit equivalence across
   `locked` and all 8 latched master-slave DFF bits of `next_cfg`.
3. **`SOC-009`** (`cmos_custom0_dec_refines_rtlIr`): exact bit-for-bit equivalence across
   all 6 outputs of `pp_custom0_dec` (`is_custom0`, `is_pp_mac61`, `is_pp_zeroize`,
   `mac61_en`, `zeroize_en`, `illegal_custom0`).
4. **`SOC-004`** (`cmos_landauer_slice_refines_landauerTile`): exact equality of 64-bit CMOS
   erasure/toggle counters with `LandauerTile.bitErasures`/`bitToggles`, lifting the SKY130
   `300 K` `> 500,000x` Landauer switching-energy bound directly onto `LandauerTile`.
-/

namespace PhysProofSoC.CmosBridge

open PhysProofSoC.Cmos0
open PhysProofSoC.RtlIr
open PhysProofSoC.LandauerTile

/-! ### `BitVec` <-> `SwitchVal4` Projection Helpers -/

/-- Project the lowest `n` bits of a `BitVec 128` wire into `Fin n → SwitchVal4`. -/
def bvBits (n : Nat) (x : BitVec 128) : Fin n → SwitchVal4 :=
  fun i => ofBool (x.getLsbD i.val)

/-- Lift a 1-bit `SwitchVal4` rail into `BitVec 128` (`high1 ↦ 1#128`, else `0#128`). -/
def bit1OfSwitch (v : SwitchVal4) : BitVec 128 :=
  match v with
  | .high1 => 1#128
  | _ => 0#128

/-- Lift a `Bool` into a 1-bit `BitVec 128`. -/
def bit1OfBool (b : Bool) : BitVec 128 :=
  if b then 1#128 else 0#128

private theorem bit1OfSwitch_ofBool (b : Bool) : bit1OfSwitch (ofBool b) = bit1OfBool b := by
  cases b <;> rfl

private theorem testBit_eq_false_of_lt {n i : Nat} (h : n < 2 ^ i) : Nat.testBit n i = false := by
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

private theorem bv1_eq_bit1OfBool (x : BitVec 128) (h1 : x &&& widthMask 1 = x) :
    x = bit1OfBool (x.getLsbD 0) := by
  have hm : widthMask 1 = 1#128 := by decide
  rw [hm] at h1
  unfold bit1OfBool
  cases hx : x.getLsbD 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [← h1, BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases i with
    | zero => rw [hx]; rfl
    | succ k =>
      have h1k : (1#128 : BitVec 128).getLsbD (k + 1) = false := by
        simp only [BitVec.getLsbD]
        have h1val : (1#128 : BitVec 128).toNat = 1 := rfl
        rw [h1val]
        apply testBit_eq_false_of_lt
        have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [h1k, Bool.and_false]
  · simp only [↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [← h1, BitVec.getLsbD_and]
    cases i with
    | zero => rw [hx]; rfl
    | succ k =>
      have h1k : (1#128 : BitVec 128).getLsbD (k + 1) = false := by
        simp only [BitVec.getLsbD]
        have h1val : (1#128 : BitVec 128).toNat = 1 := rfl
        rw [h1val]
        apply testBit_eq_false_of_lt
        have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [h1k, Bool.and_false]

private theorem bv2_eq_3_iff (x : BitVec 128) (h2 : x &&& widthMask 2 = x) :
    (x == 3#128) = (x.getLsbD 0 && x.getLsbD 1) := by
  have hm : widthMask 2 = 3#128 := by decide
  rw [hm] at h2
  have hEq : x = 3#128 ↔ (x.getLsbD 0 = true ∧ x.getLsbD 1 = true) := by
    constructor
    · intro hx; subst hx; decide
    · rintro ⟨h0, h1⟩
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [← h2, BitVec.getLsbD_and]
      match i with
      | 0 => rw [h0]; decide
      | 1 => rw [h1]; decide
      | k + 2 =>
        have h3k : (3#128 : BitVec 128).getLsbD (k + 2) = false := by
          simp only [BitVec.getLsbD]
          have h3val : (3#128 : BitVec 128).toNat = 3 := rfl
          rw [h3val]
          apply testBit_eq_false_of_lt
          have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [h3k, Bool.and_false]
  cases hb : (x == 3#128)
  · cases h0 : x.getLsbD 0 <;> cases h1 : x.getLsbD 1
    · rfl
    · rfl
    · rfl
    · have hx : x = 3#128 := hEq.mpr ⟨h0, h1⟩
      rw [hx] at hb; cases hb
  · have hx : x = 3#128 := beq_iff_eq.mp hb
    rcases hEq.mp hx with ⟨h0, h1⟩
    simp [h0, h1]

private theorem bv_and_bit1OfBool (a b : Bool) :
    (bit1OfBool a &&& bit1OfBool b) &&& widthMask 1 = bit1OfBool (a && b) := by
  cases a <;> cases b <;> decide

private theorem bv_not_bit1OfBool (a : Bool) :
    (~~~(bit1OfBool a)) &&& widthMask 1 = bit1OfBool (!a) := by
  cases a <;> decide

/-! ### `SOC-001` Bridge: 64-Bit `cmosVaultGateFull` <-> `RtlIr.pmpVaultGateModule` -/

private def addrPrefixMatchBool (addr : BitVec 128) : Nat → Bool
  | 0 => true
  | j + 1 =>
    match Nat.ble 12 j with
    | false => addrPrefixMatchBool addr j
    | true => addrPrefixMatchBool addr j && (addr.getLsbD j == vaultAddrExpectBit j)

private theorem cmosInVaultAddrPrefix_eq_ofBool (addr : BitVec 128) (k : Nat) (hk : k ≤ 64) :
    cmosInVaultAddrPrefix (bvBits 64 addr) k hk = ofBool (addrPrefixMatchBool addr k) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    unfold cmosInVaultAddrPrefix addrPrefixMatchBool
    dsimp only
    cases hble : Nat.ble 12 j
    · exact ih (nat_le_of_succ_le hk)
    · rw [ih (nat_le_of_succ_le hk)]
      unfold cmosBitMatch bvBits
      cases addrPrefixMatchBool addr j <;> cases addr.getLsbD j <;> cases vaultAddrExpectBit j <;> rfl

private theorem addrPrefixMatchBool_true_iff (addr : BitVec 128) (k : Nat) :
    addrPrefixMatchBool addr k = true ↔
      ∀ j : Nat, 12 ≤ j → j < k → addr.getLsbD j = vaultAddrExpectBit j := by
  induction k with
  | zero =>
    constructor
    · intro _ j _ hj; omega
    · intro _; rfl
  | succ j ih =>
    unfold addrPrefixMatchBool
    cases hble : Nat.ble 12 j
    · have hlt : j < 12 := nat_lt_of_ble_false 12 j hble
      constructor
      · intro h i hi12 hilt
        have hi : i < j := by omega
        exact (ih.mp h) i hi12 hi
      · intro h
        exact ih.mpr (fun i hi12 hij => h i hi12 (Nat.lt_succ_of_lt hij))
    · have hge : 12 ≤ j := nat_le_of_ble_true 12 j hble
      constructor
      · intro h i hi12 hilt
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        by_cases hij : i < j
        · exact (ih.mp h.1) i hi12 hij
        · have heq : i = j := by omega
          subst heq; exact h.2
      · intro h
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨ih.mpr (fun i hi12 hij => h i hi12 (Nat.lt_succ_of_lt hij)),
               h j hge (Nat.lt_succ_self j)⟩

private theorem getLsbD_ge64_of_mask64 (addr : BitVec 128)
    (h64 : addr &&& widthMask 64 = addr) {i : Nat} (hi : 64 ≤ i) :
    addr.getLsbD i = false := by
  have hm : (widthMask 64).getLsbD i = false := by
    have hw : widthMask 64 = (1#128 <<< 64) - 1#128 := rfl
    rw [hw]
    have hval : ((1#128 <<< 64) - 1#128 : BitVec 128).toNat = 2 ^ 64 - 1 := by decide
    simp only [BitVec.getLsbD, hval]
    apply testBit_eq_false_of_lt
    have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
    omega
  rw [← h64, BitVec.getLsbD_and, hm, Bool.and_false]

private theorem expectBit_eq_80001_bit (m : Nat) (hm : m < 52) :
    vaultAddrExpectBit (m + 12) = (0x80001#128 : BitVec 128).getLsbD m := by
  unfold vaultAddrExpectBit
  by_cases h0 : m = 0
  · subst h0; decide
  · by_cases h19 : m = 19
    · subst h19; decide
    · have hne12 : Nat.beq (m + 12) 12 = false := by
        cases h : Nat.beq (m + 12) 12
        · rfl
        · have := Nat.eq_of_beq_eq_true h; omega
      have hne31 : Nat.beq (m + 12) 31 = false := by
        cases h : Nat.beq (m + 12) 31
        · rfl
        · have := Nat.eq_of_beq_eq_true h; omega
      rw [hne12, hne31]
      symm
      simp only [BitVec.getLsbD]
      have htoNat : (0x80001#128 : BitVec 128).toNat = 524289 := by decide
      rw [htoNat]
      have hbit : ∀ k : Fin 52, k.val ≠ 0 → k.val ≠ 19 → Nat.testBit 524289 k.val = false := by
        decide
      exact hbit ⟨m, hm⟩ h0 h19

private theorem cmosInVaultAddr_eq_rtlBool (addr : BitVec 128)
    (h64 : addr &&& widthMask 64 = addr) :
    cmosInVaultAddr (bvBits 64 addr) =
      ofBool (decide (0x80001000#128 ≤ addr) && decide (addr ≤ 0x80001FFF#128)) := by
  unfold cmosInVaultAddr
  rw [cmosInVaultAddrPrefix_eq_ofBool addr 64 Nat.le.refl]
  congr 1
  have hIff :
      addrPrefixMatchBool addr 64 = true ↔
        (0x80001000#128 ≤ addr ∧ addr ≤ 0x80001FFF#128) := by
    rw [addrPrefixMatchBool_true_iff]
    have hShiftIff :
        (∀ j : Nat, 12 ≤ j → j < 64 → addr.getLsbD j = vaultAddrExpectBit j) ↔
          (addr >>> 12 = 0x80001#128) := by
      constructor
      · intro h
        apply BitVec.eq_of_getLsbD_eq
        intro m hm
        by_cases h52 : m < 52
        · rw [BitVec.getLsbD_ushiftRight, Nat.add_comm]
          have h12 : m + 12 < 64 := by omega
          rw [h (m + 12) (by omega) h12, expectBit_eq_80001_bit m h52]
        · rw [BitVec.getLsbD_ushiftRight, Nat.add_comm]
          have hge : 64 ≤ m + 12 := by omega
          rw [getLsbD_ge64_of_mask64 addr h64 hge]
          symm
          simp only [BitVec.getLsbD]
          have htoNat : (0x80001#128 : BitVec 128).toNat = 524289 := by decide
          rw [htoNat]
          apply testBit_eq_false_of_lt
          have hpow : 2 ^ 52 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      · intro hSh j hj12 hj64
        have hm : j - 12 < 52 := by omega
        have hEq := congrArg (fun bv => bv.getLsbD (j - 12)) hSh
        rw [BitVec.getLsbD_ushiftRight] at hEq
        have hsub : 12 + (j - 12) = j := by omega
        have hsub2 : j - 12 + 12 = j := by omega
        rw [hsub] at hEq
        rw [hEq, ← expectBit_eq_80001_bit (j - 12) hm, hsub2]
    rw [hShiftIff]
    constructor
    · intro hSh
      have hNat : (addr >>> 12).toNat = (0x80001#128 : BitVec 128).toNat := congrArg BitVec.toNat hSh
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hNat
      have hVal : (0x80001#128 : BitVec 128).toNat = 524289 := by decide
      rw [hVal] at hNat
      have hLo : (0x80001000#128 : BitVec 128).toNat = 2147487744 := by decide
      have hHi : (0x80001FFF#128 : BitVec 128).toNat = 2147491839 := by decide
      constructor
      · show (0x80001000#128 : BitVec 128).toNat ≤ addr.toNat; omega
      · show addr.toNat ≤ (0x80001FFF#128 : BitVec 128).toNat; omega
    · rintro ⟨hLo, hHi⟩
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hLoN : (0x80001000#128 : BitVec 128).toNat ≤ addr.toNat := hLo
      have hHiN : addr.toNat ≤ (0x80001FFF#128 : BitVec 128).toNat := hHi
      have hLoV : (0x80001000#128 : BitVec 128).toNat = 2147487744 := by decide
      have hHiV : (0x80001FFF#128 : BitVec 128).toNat = 2147491839 := by decide
      have hVal : (0x80001#128 : BitVec 128).toNat = 524289 := by decide
      omega
  cases hA : addrPrefixMatchBool addr 64
  · cases hB : (decide (0x80001000#128 ≤ addr) && decide (addr ≤ 0x80001FFF#128))
    · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
      have := hIff.mpr hB
      rw [hA] at this; cases this
  · have hB := hIff.mp hA
    simp [hB.1, hB.2]

/-- **Tier-1 `SOC-001` Bridge (`cmos_vault_gate_refines_rtlIr`)**:
    Bit-exact observational equivalence between the pure-`CIC_0` 64-bit transistor-level
    `cmosVaultGateFull` and `PhysProofSoC.RtlIr.pmpVaultGateModule` across all control
    strobes (`vault_ce`, `vault_we`, `vault_zeroize_en`) and all 64 wires of `vault_rdata_bus`. -/
theorem cmos_vault_gate_refines_rtlIr (env : String → BitVec 128)
    (hPriv : env "priv_mode" &&& widthMask 2 = env "priv_mode")
    (hAddr : env "addr" &&& widthMask 64 = env "addr")
    (hWr   : env "is_write" &&& widthMask 1 = env "is_write")
    (hPmp  : env "pmp_allow" &&& widthMask 1 = env "pmp_allow")
    (hRd   : env "vault_raw_rdata" &&& widthMask 64 = env "vault_raw_rdata")
    (hZr   : env "zeroize_req" &&& widthMask 1 = env "zeroize_req") :
    let outRtl := evalWires env pmpVaultGateModule.wires
    let outCmos := cmosVaultGateFull
      (ofBool ((env "priv_mode").getLsbD 0))
      (ofBool ((env "priv_mode").getLsbD 1))
      (bvBits 64 (env "addr"))
      (ofBool ((env "pmp_allow").getLsbD 0))
      (ofBool ((env "is_write").getLsbD 0))
      (ofBool ((env "zeroize_req").getLsbD 0))
      (bvBits 64 (env "vault_raw_rdata"))
    bit1OfSwitch outCmos.vaultCE = outRtl "vault_ce" ∧
    bit1OfSwitch outCmos.vaultWE = outRtl "vault_we" ∧
    bit1OfSwitch outCmos.zeroizeStrobe = outRtl "vault_zeroize_en" ∧
    (∀ i : Fin 64, outCmos.rdataBus i = ofBool ((outRtl "vault_rdata_bus").getLsbD i.val)) := by
  have hMask3 : (BitVec.ofNat 128 3 &&& widthMask 2) = 3#128 := rfl
  have hMaskLo : (BitVec.ofNat 128 0x80001000 &&& widthMask 64) = 0x80001000#128 := rfl
  have hMaskHi : (BitVec.ofNat 128 0x80001FFF &&& widthMask 64) = 0x80001FFF#128 := rfl
  have hMask0 : (BitVec.ofNat 128 0 &&& widthMask 64) = 0#128 := rfl
  have hWire :
      let im := (if env "priv_mode" == (BitVec.ofNat 128 3 &&& widthMask 2) then 1#128 else 0#128) &&& widthMask 1
      let iv := ((if (BitVec.ofNat 128 0x80001000 &&& widthMask 64) <= env "addr" then 1#128 else 0#128) &&&
                 (if env "addr" <= (BitVec.ofNat 128 0x80001FFF &&& widthMask 64) then 1#128 else 0#128)) &&& widthMask 1
      let ce := ((im &&& iv) &&& env "pmp_allow") &&& widthMask 1
      let we := (ce &&& env "is_write") &&& widthMask 1
      let rd := (if ce != 0#128 then env "vault_raw_rdata" else BitVec.ofNat 128 0 &&& widthMask 64) &&& widthMask 64
      let ze := (im &&& env "zeroize_req") &&& widthMask 1
      let out := evalWires env pmpVaultGateModule.wires
      out "vault_ce" = ce ∧ out "vault_we" = we ∧ out "vault_rdata_bus" = rd ∧ out "vault_zeroize_en" = ze :=
    ⟨rfl, rfl, rfl, rfl⟩
  rcases hWire with ⟨hceR, hweR, hrdR, hzeR⟩
  let bM : Bool := (env "priv_mode").getLsbD 0 && (env "priv_mode").getLsbD 1
  let bInv : Bool := decide (0x80001000#128 ≤ env "addr") && decide (env "addr" ≤ 0x80001FFF#128)
  let bPmp : Bool := (env "pmp_allow").getLsbD 0
  let bWr : Bool := (env "is_write").getLsbD 0
  let bZr : Bool := (env "zeroize_req").getLsbD 0
  have hIm : ((if env "priv_mode" == 3#128 then 1#128 else 0#128) &&& widthMask 1) = bit1OfBool bM := by
    rw [bv2_eq_3_iff (env "priv_mode") hPriv]
    change ((if bM = true then 1#128 else 0#128) &&& widthMask 1) = bit1OfBool bM
    generalize bM = bm
    cases bm <;> decide
  have hIv :
      (((if 0x80001000#128 ≤ env "addr" then 1#128 else 0#128) &&&
        (if env "addr" ≤ 0x80001FFF#128 then 1#128 else 0#128)) &&& widthMask 1) = bit1OfBool bInv := by
    by_cases h1 : 0x80001000#128 ≤ env "addr" <;> by_cases h2 : env "addr" ≤ 0x80001FFF#128 <;>
      simp [bInv, h1, h2, bit1OfBool, widthMask]
  have hPmpEq : env "pmp_allow" = bit1OfBool bPmp := bv1_eq_bit1OfBool _ hPmp
  have hWrEq  : env "is_write" = bit1OfBool bWr := bv1_eq_bit1OfBool _ hWr
  have hZrEq  : env "zeroize_req" = bit1OfBool bZr := bv1_eq_bit1OfBool _ hZr
  have hCeRtl : evalWires env pmpVaultGateModule.wires "vault_ce" = bit1OfBool ((bM && bInv) && bPmp) := by
    rw [hceR, hMask3, hMaskLo, hMaskHi, hIm, hIv, hPmpEq]
    generalize bM = x1; generalize bInv = x2; generalize bPmp = x3
    cases x1 <;> cases x2 <;> cases x3 <;> decide
  have hWeRtl : evalWires env pmpVaultGateModule.wires "vault_we" = bit1OfBool (((bM && bInv) && bPmp) && bWr) := by
    rw [hweR, ← hceR, hCeRtl, hWrEq]
    generalize ((bM && bInv) && bPmp) = x1; generalize bWr = x2
    cases x1 <;> cases x2 <;> decide
  have hZeRtl : evalWires env pmpVaultGateModule.wires "vault_zeroize_en" = bit1OfBool (bM && bZr) := by
    rw [hzeR, hMask3, hIm, hZrEq]
    generalize bM = x1; generalize bZr = x2
    cases x1 <;> cases x2 <;> decide
  have hRdRtl :
      evalWires env pmpVaultGateModule.wires "vault_rdata_bus" =
        if ((bM && bInv) && bPmp) = true then env "vault_raw_rdata" else 0#128 := by
    rw [hrdR, ← hceR, hCeRtl, hMask0]
    cases ((bM && bInv) && bPmp)
    · simp [bit1OfBool]
    · simp [bit1OfBool, hRd]
  -- Evaluate CMOS side
  dsimp only [cmosVaultGateFull, cmosVaultGate]
  rw [cmosInVaultAddr_eq_rtlBool (env "addr") hAddr]
  have hMcmos : cmosAnd2 (ofBool ((env "priv_mode").getLsbD 0)) (ofBool ((env "priv_mode").getLsbD 1)) = ofBool bM :=
    (cmosAnd2_restores _ _).1
  have hCEcmos :
      cmosAnd2 (cmosAnd2 (ofBool bM) (ofBool bInv)) (ofBool bPmp) = ofBool ((bM && bInv) && bPmp) := by
    rw [(cmosAnd2_restores bM bInv).1, (cmosAnd2_restores (bM && bInv) bPmp).1]
  rw [hMcmos, hCEcmos, (cmosAnd2_restores ((bM && bInv) && bPmp) bWr).1,
      (cmosAnd2_restores bM bZr).1,
      bit1OfSwitch_ofBool, bit1OfSwitch_ofBool, bit1OfSwitch_ofBool,
      hCeRtl, hWeRtl, hZeRtl, hRdRtl]
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro i
  unfold bvBits
  change cmosMux2 (ofBool ((bM && bInv) && bPmp)) (ofBool ((env "vault_raw_rdata").getLsbD i.val)) (ofBool false) = _
  rw [(cmosMux2_restores _ _ _).1]
  cases ((bM && bInv) && bPmp)
  · simp [BitVec.getLsbD_zero]
  · simp

/-! ### `SOC-002` Bridge: 8-Bit `cmosPmpLockByteStep` <-> `RtlIr.pmpLockByteModule` -/

/-- **Tier-1 `SOC-002` Bridge (`cmos_pmp_lock_byte_refines_rtlIr`)**:
    Bit-exact observational equivalence between the pure-`CIC_0` 8-bit dual-phase DFF
    `cmosPmpLockByteStep` (under clean non-overlapping timing and `reset = .low0`) and
    `PhysProofSoC.RtlIr.pmpLockByteModule` across `locked` and all 8 bits of `next_cfg`. -/
theorem cmos_pmp_lock_byte_refines_rtlIr (env : String → BitVec 128)
    (hOld : env "old_cfg" &&& widthMask 8 = env "old_cfg")
    (hNew : env "new_cfg" &&& widthMask 8 = env "new_cfg")
    (timing : DffTiming)
    (hNoOverlap : timing.clkOverlap = 0)
    (hSetup : timing.tSetup ≤ timing.dataToClkMargin)
    (hHold : timing.tHold ≤ timing.clkToDataMargin) :
    let outRtl := evalWires env pmpLockByteModule.wires
    let regNext := cmosPmpLockByteStep timing
      (mkLatchedByte (fun i => (env "old_cfg").getLsbD i.val)) .low0 (bvBits 8 (env "new_cfg"))
    bit1OfSwitch (ofBool ((env "old_cfg").getLsbD 7)) = outRtl "locked" ∧
    (∀ i : Fin 8, (regNext i).slave = ofBool ((outRtl "next_cfg").getLsbD i.val)) := by
  have hC80 : (BitVec.ofNat 128 0x80 &&& widthMask 8) = 0x80#128 := rfl
  have hC0  : (BitVec.ofNat 128 0 &&& widthMask 8) = 0#128 := rfl
  have hWire :
      let lk := (if (env "old_cfg" &&& (BitVec.ofNat 128 0x80 &&& widthMask 8)) != (BitVec.ofNat 128 0 &&& widthMask 8)
                 then 1#128 else 0#128) &&& widthMask 1
      let nc := (if lk != 0#128 then env "old_cfg" else env "new_cfg") &&& widthMask 8
      let out := evalWires env pmpLockByteModule.wires
      out "locked" = lk ∧ out "next_cfg" = nc :=
    ⟨rfl, rfl⟩
  rcases hWire with ⟨hlkR, hncR⟩
  have hBit7Iff : (env "old_cfg" &&& 0x80#128 != 0#128) = (env "old_cfg").getLsbD 7 := by
    have hEq0 : (env "old_cfg" &&& 0x80#128 = 0#128) ↔ (env "old_cfg").getLsbD 7 = false := by
      constructor
      · intro h
        have h7 := congrArg (fun bv => bv.getLsbD 7) h
        have h80 : (0x80#128 : BitVec 128).getLsbD 7 = true := by decide
        rw [BitVec.getLsbD_and, h80, Bool.and_true, BitVec.getLsbD_zero] at h7
        exact h7
      · intro h7
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        by_cases hi7 : i = 7
        · subst hi7
          rw [BitVec.getLsbD_and, h7, Bool.false_and, BitVec.getLsbD_zero]
        · have h80i : (0x80#128 : BitVec 128).getLsbD i = false := by
            simp only [BitVec.getLsbD]
            have hto : (0x80#128 : BitVec 128).toNat = 128 := by decide
            rw [hto]
            have hbits : ∀ k : Fin 128, k.val ≠ 7 → Nat.testBit 128 k.val = false := by decide
            exact hbits ⟨i, hi⟩ hi7
          rw [BitVec.getLsbD_and, h80i, Bool.and_false, BitVec.getLsbD_zero]
    cases hb : (env "old_cfg").getLsbD 7
    · have h0 := hEq0.mpr hb
      rw [h0]; rfl
    · have hne : env "old_cfg" &&& 0x80#128 ≠ 0#128 := by
        intro h0
        have := hEq0.mp h0
        rw [hb] at this; cases this
      exact bne_iff_ne.mpr hne
  have hLkRtl : evalWires env pmpLockByteModule.wires "locked" = bit1OfBool ((env "old_cfg").getLsbD 7) := by
    rw [hlkR, hC80, hC0, hBit7Iff]
    cases (env "old_cfg").getLsbD 7 <;> decide
  have hNcRtl :
      evalWires env pmpLockByteModule.wires "next_cfg" =
        if (env "old_cfg").getLsbD 7 = true then env "old_cfg" else env "new_cfg" := by
    rw [hncR, ← hlkR, hLkRtl]
    cases (env "old_cfg").getLsbD 7
    · simp [bit1OfBool, hNew]
    · simp [bit1OfBool, hOld]
  refine ⟨?_, ?_⟩
  · rw [bit1OfSwitch_ofBool, hLkRtl]
  · intro i
    dsimp only [cmosPmpLockByteStep, cmosPmpLockByteComb, mkLatchedByte, bvBits, pmpLockBitIdx]
    have hm1 :
        cmosMux2 (ofBool ((env "old_cfg").getLsbD 7))
                 (ofBool ((env "old_cfg").getLsbD i.val))
                 (ofBool ((env "new_cfg").getLsbD i.val)) =
        ofBool (match (env "old_cfg").getLsbD 7 with
                | true => (env "old_cfg").getLsbD i.val
                | false => (env "new_cfg").getLsbD i.val) :=
      (cmosMux2_restores _ _ _).1
    have hm2 : ∀ b : Bool, cmosMux2 .low0 .low0 (ofBool b) = ofBool b := fun b => by
      cases b <;> rfl
    rw [hm1, hm2, stepMasterSlaveDff_valid timing _ _ hNoOverlap hSetup hHold, hNcRtl]
    cases (env "old_cfg").getLsbD 7 <;> rfl

/-! ### `SOC-009` Bridge: 32-Bit `cmosCustom0Dec` <-> `RtlIr.custom0DecoderModule` -/

private theorem bvSlice_eq_const_bits (w : Nat) (x : BitVec 128) (lo : Nat) (c : Nat)
    (hw : w ≤ 7) (hc : c < 2 ^ w) :
    ((((x >>> lo) &&& widthMask w) &&& widthMask w) == (BitVec.ofNat 128 c &&& widthMask w)) = true ↔
      ∀ k : Nat, k < w → x.getLsbD (lo + k) = Nat.testBit c k := by
  have hMaskToNat : (widthMask w).toNat = 2 ^ w - 1 := by
    have h7 : ∀ n : Fin 8, (widthMask n.val).toNat = 2 ^ n.val - 1 := by decide
    exact h7 ⟨w, Nat.lt_succ_of_le hw⟩
  have hMaskBit : ∀ i : Nat, i < 128 → (widthMask w).getLsbD i = decide (i < w) := by
    intro i hi
    have h7 : ∀ (n : Fin 8) (j : Fin 128), (widthMask n.val).getLsbD j.val = decide (j.val < n.val) := by
      decide
    exact h7 ⟨w, Nat.lt_succ_of_le hw⟩ ⟨i, hi⟩
  rw [beq_iff_eq]
  constructor
  · intro heq k hk
    have hk128 : k < 128 := by omega
    have hb := congrArg (fun bv => bv.getLsbD k) heq
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        hMaskBit k hk128, decide_eq_true hk, Bool.and_true, Bool.and_true, Bool.and_true] at hb
    rw [hb]
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
    have hc128 : c < 2 ^ 128 := by
      have : 2 ^ w ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [Nat.mod_eq_of_lt hc128]
  · intro hbits
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        hMaskBit k hk]
    by_cases hkw : k < w
    · rw [decide_eq_true hkw, Bool.and_true, Bool.and_true, Bool.and_true, hbits k hkw]
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      have hc128 : c < 2 ^ 128 := by
        have : 2 ^ w ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [Nat.mod_eq_of_lt hc128]
    · rw [decide_eq_false hkw, Bool.and_false, Bool.and_false]

private theorem cmosCustom0Opcode_eq_rtl (insn : BitVec 128) :
    cmosCustom0Opcode (bvBits 32 insn) =
      ofBool ((((insn >>> 0) &&& widthMask 7) &&& widthMask 7) == (BitVec.ofNat 128 0x0B &&& widthMask 7)) := by
  unfold cmosCustom0Opcode bvBits fin32
  simp only [(cmosInv_restores _).1, (cmosAnd2_restores _ _).1]
  congr 1
  have hIff := bvSlice_eq_const_bits 7 insn 0 0x0B (by omega) (by omega)
  cases hR : ((((insn >>> 0) &&& widthMask 7) &&& widthMask 7) == (BitVec.ofNat 128 0x0B &&& widthMask 7))
  · cases hL : (((insn.getLsbD 0 && insn.getLsbD 1) && (!insn.getLsbD 2 && insn.getLsbD 3)) &&
                ((!insn.getLsbD 4 && !insn.getLsbD 5) && !insn.getLsbD 6))
    · rfl
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hL
      have hall : ∀ k, k < 7 → insn.getLsbD (0 + k) = Nat.testBit 0x0B k := by
        intro k hk
        match k with
        | 0 => exact hL.1.1.1
        | 1 => exact hL.1.1.2
        | 2 => exact hL.1.2.1
        | 3 => exact hL.1.2.2
        | 4 => exact hL.2.1.1
        | 5 => exact hL.2.1.2
        | 6 => exact hL.2.2
      have := hIff.mpr hall
      rw [hR] at this; cases this
  · have hall := hIff.mp hR
    have b0 := hall 0 (by omega); have b1 := hall 1 (by omega); have b2 := hall 2 (by omega)
    have b3 := hall 3 (by omega); have b4 := hall 4 (by omega); have b5 := hall 5 (by omega)
    have b6 := hall 6 (by omega)
    simp only [Nat.zero_add] at b0 b1 b2 b3 b4 b5 b6
    rw [b0, b1, b2, b3, b4, b5, b6]; decide

private theorem cmosCustom0Funct3Zero_eq_rtl (insn : BitVec 128) :
    cmosCustom0Funct3Zero (bvBits 32 insn) =
      ofBool ((((insn >>> 12) &&& widthMask 3) &&& widthMask 3) == (BitVec.ofNat 128 0 &&& widthMask 3)) := by
  unfold cmosCustom0Funct3Zero bvBits fin32
  simp only [(cmosInv_restores _).1, (cmosAnd2_restores _ _).1]
  congr 1
  have hIff := bvSlice_eq_const_bits 3 insn 12 0 (by omega) (by omega)
  cases hR : ((((insn >>> 12) &&& widthMask 3) &&& widthMask 3) == (BitVec.ofNat 128 0 &&& widthMask 3))
  · cases hL : ((!insn.getLsbD 12 && !insn.getLsbD 13) && !insn.getLsbD 14)
    · rfl
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hL
      have hall : ∀ k, k < 3 → insn.getLsbD (12 + k) = Nat.testBit 0 k := by
        intro k hk
        match k with
        | 0 => exact hL.1.1
        | 1 => exact hL.1.2
        | 2 => exact hL.2
      have := hIff.mpr hall; rw [hR] at this; cases this
  · have hall := hIff.mp hR
    have b0 := hall 0 (by omega); have b1 := hall 1 (by omega); have b2 := hall 2 (by omega)
    rw [b0, b1, b2]; decide

private theorem cmosCustom0Funct3One_eq_rtl (insn : BitVec 128) :
    cmosCustom0Funct3One (bvBits 32 insn) =
      ofBool ((((insn >>> 12) &&& widthMask 3) &&& widthMask 3) == (BitVec.ofNat 128 1 &&& widthMask 3)) := by
  unfold cmosCustom0Funct3One bvBits fin32
  simp only [(cmosInv_restores _).1, (cmosAnd2_restores _ _).1]
  congr 1
  have hIff := bvSlice_eq_const_bits 3 insn 12 1 (by omega) (by omega)
  cases hR : ((((insn >>> 12) &&& widthMask 3) &&& widthMask 3) == (BitVec.ofNat 128 1 &&& widthMask 3))
  · cases hL : ((insn.getLsbD 12 && !insn.getLsbD 13) && !insn.getLsbD 14)
    · rfl
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hL
      have hall : ∀ k, k < 3 → insn.getLsbD (12 + k) = Nat.testBit 1 k := by
        intro k hk
        match k with
        | 0 => exact hL.1.1
        | 1 => exact hL.1.2
        | 2 => exact hL.2
      have := hIff.mpr hall; rw [hR] at this; cases this
  · have hall := hIff.mp hR
    have b0 := hall 0 (by omega); have b1 := hall 1 (by omega); have b2 := hall 2 (by omega)
    rw [b0, b1, b2]; decide

private theorem cmosCustom0FmtZero_eq_rtl (insn : BitVec 128) :
    cmosCustom0FmtZero (bvBits 32 insn) =
      ofBool ((((insn >>> 25) &&& widthMask 2) &&& widthMask 2) == (BitVec.ofNat 128 0 &&& widthMask 2)) := by
  unfold cmosCustom0FmtZero bvBits fin32
  simp only [(cmosInv_restores _).1, (cmosAnd2_restores _ _).1]
  congr 1
  have hIff := bvSlice_eq_const_bits 2 insn 25 0 (by omega) (by omega)
  cases hR : ((((insn >>> 25) &&& widthMask 2) &&& widthMask 2) == (BitVec.ofNat 128 0 &&& widthMask 2))
  · cases hL : (!insn.getLsbD 25 && !insn.getLsbD 26)
    · rfl
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hL
      have hall : ∀ k, k < 2 → insn.getLsbD (25 + k) = Nat.testBit 0 k := by
        intro k hk
        match k with
        | 0 => exact hL.1
        | 1 => exact hL.2
      have := hIff.mpr hall; rw [hR] at this; cases this
  · have hall := hIff.mp hR
    have b0 := hall 0 (by omega); have b1 := hall 1 (by omega)
    rw [b0, b1]; decide

private theorem cmosCustom0Funct7Zero_eq_rtl (insn : BitVec 128) :
    cmosCustom0Funct7Zero (bvBits 32 insn) =
      ofBool ((((insn >>> 25) &&& widthMask 7) &&& widthMask 7) == (BitVec.ofNat 128 0 &&& widthMask 7)) := by
  unfold cmosCustom0Funct7Zero cmosCustom0FmtZero bvBits fin32
  simp only [(cmosInv_restores _).1, (cmosAnd2_restores _ _).1]
  congr 1
  have hIff := bvSlice_eq_const_bits 7 insn 25 0 (by omega) (by omega)
  cases hR : ((((insn >>> 25) &&& widthMask 7) &&& widthMask 7) == (BitVec.ofNat 128 0 &&& widthMask 7))
  · cases hL : ((!insn.getLsbD 25 && !insn.getLsbD 26) &&
                ((!insn.getLsbD 27 && !insn.getLsbD 28) &&
                 (!insn.getLsbD 29 && (!insn.getLsbD 30 && !insn.getLsbD 31))))
    · rfl
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hL
      have hall : ∀ k, k < 7 → insn.getLsbD (25 + k) = Nat.testBit 0 k := by
        intro k hk
        match k with
        | 0 => exact hL.1.1
        | 1 => exact hL.1.2
        | 2 => exact hL.2.1.1
        | 3 => exact hL.2.1.2
        | 4 => exact hL.2.2.1
        | 5 => exact hL.2.2.2.1
        | 6 => exact hL.2.2.2.2
      have := hIff.mpr hall; rw [hR] at this; cases this
  · have hall := hIff.mp hR
    have b0 := hall 0 (by omega); have b1 := hall 1 (by omega); have b2 := hall 2 (by omega)
    have b3 := hall 3 (by omega); have b4 := hall 4 (by omega); have b5 := hall 5 (by omega)
    have b6 := hall 6 (by omega)
    rw [b0, b1, b2, b3, b4, b5, b6]; decide

private theorem cmosCustom0Rs2Zero_eq_rtl (insn : BitVec 128) :
    cmosCustom0Rs2Zero (bvBits 32 insn) =
      ofBool ((((insn >>> 20) &&& widthMask 5) &&& widthMask 5) == (BitVec.ofNat 128 0 &&& widthMask 5)) := by
  unfold cmosCustom0Rs2Zero bvBits fin32
  simp only [(cmosInv_restores _).1, (cmosAnd2_restores _ _).1]
  congr 1
  have hIff := bvSlice_eq_const_bits 5 insn 20 0 (by omega) (by omega)
  cases hR : ((((insn >>> 20) &&& widthMask 5) &&& widthMask 5) == (BitVec.ofNat 128 0 &&& widthMask 5))
  · cases hL : ((!insn.getLsbD 20 && !insn.getLsbD 21) &&
                (!insn.getLsbD 22 && (!insn.getLsbD 23 && !insn.getLsbD 24)))
    · rfl
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hL
      have hall : ∀ k, k < 5 → insn.getLsbD (20 + k) = Nat.testBit 0 k := by
        intro k hk
        match k with
        | 0 => exact hL.1.1
        | 1 => exact hL.1.2
        | 2 => exact hL.2.1
        | 3 => exact hL.2.2.1
        | 4 => exact hL.2.2.2
      have := hIff.mpr hall; rw [hR] at this; cases this
  · have hall := hIff.mp hR
    have b0 := hall 0 (by omega); have b1 := hall 1 (by omega); have b2 := hall 2 (by omega)
    have b3 := hall 3 (by omega); have b4 := hall 4 (by omega)
    rw [b0, b1, b2, b3, b4]; decide

/-- **Tier-1 `SOC-009` Bridge (`cmos_custom0_dec_refines_rtlIr`)**:
    Bit-exact observational equivalence between the pure-`CIC_0` transistor-level
    `cmosCustom0Dec` and `PhysProofSoC.RtlIr.custom0DecoderModule` across all 6 decoder
    outputs (`is_custom0`, `is_pp_mac61`, `is_pp_zeroize`, `mac61_en`, `zeroize_en`,
    `illegal_custom0`) for ANY 32-bit instruction and ANY 2-bit privilege mode. -/
theorem cmos_custom0_dec_refines_rtlIr (env : String → BitVec 128)
    (hPriv : env "priv_mode" &&& widthMask 2 = env "priv_mode") :
    let outRtl := evalWires env custom0DecoderModule.wires
    let outCmos := cmosCustom0Dec (bvBits 32 (env "insn"))
      (ofBool ((env "priv_mode").getLsbD 0)) (ofBool ((env "priv_mode").getLsbD 1))
    bit1OfSwitch outCmos.isCustom0      = outRtl "is_custom0" ∧
    bit1OfSwitch outCmos.isPpMac61      = outRtl "is_pp_mac61" ∧
    bit1OfSwitch outCmos.isPpZeroize    = outRtl "is_pp_zeroize" ∧
    bit1OfSwitch outCmos.mac61En        = outRtl "mac61_en" ∧
    bit1OfSwitch outCmos.zeroizeEn      = outRtl "zeroize_en" ∧
    bit1OfSwitch outCmos.illegalCustom0 = outRtl "illegal_custom0" := by
  have hMask3 : (BitVec.ofNat 128 3 &&& widthMask 2) = 3#128 := rfl
  let bOp  : Bool := (((env "insn" >>> 0) &&& widthMask 7) &&& widthMask 7) == (BitVec.ofNat 128 0x0B &&& widthMask 7)
  let bF30 : Bool := (((env "insn" >>> 12) &&& widthMask 3) &&& widthMask 3) == (BitVec.ofNat 128 0 &&& widthMask 3)
  let bF31 : Bool := (((env "insn" >>> 12) &&& widthMask 3) &&& widthMask 3) == (BitVec.ofNat 128 1 &&& widthMask 3)
  let bFmt : Bool := (((env "insn" >>> 25) &&& widthMask 2) &&& widthMask 2) == (BitVec.ofNat 128 0 &&& widthMask 2)
  let bF70 : Bool := (((env "insn" >>> 25) &&& widthMask 7) &&& widthMask 7) == (BitVec.ofNat 128 0 &&& widthMask 7)
  let bRs2 : Bool := (((env "insn" >>> 20) &&& widthMask 5) &&& widthMask 5) == (BitVec.ofNat 128 0 &&& widthMask 5)
  let bM   : Bool := (env "priv_mode").getLsbD 0 && (env "priv_mode").getLsbD 1
  have hWire :
      let c0 := (if bOp then 1#128 else 0#128) &&& widthMask 1
      let mac := ((c0 &&& (if bF30 then 1#128 else 0#128)) &&& (if bFmt then 1#128 else 0#128)) &&& widthMask 1
      let isz := (((c0 &&& (if bF31 then 1#128 else 0#128)) &&& (if bF70 then 1#128 else 0#128)) &&&
                  (if bRs2 then 1#128 else 0#128)) &&& widthMask 1
      let im := (if env "priv_mode" == (BitVec.ofNat 128 3 &&& widthMask 2) then 1#128 else 0#128) &&& widthMask 1
      let me := mac &&& widthMask 1
      let ze := (isz &&& im) &&& widthMask 1
      let ill := ((c0 &&& ((~~~me) &&& widthMask 1)) &&& ((~~~ze) &&& widthMask 1)) &&& widthMask 1
      let out := evalWires env custom0DecoderModule.wires
      out "is_custom0" = c0 ∧ out "is_pp_mac61" = mac ∧ out "is_pp_zeroize" = isz ∧
      out "mac61_en" = me ∧ out "zeroize_en" = ze ∧ out "illegal_custom0" = ill :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hWire with ⟨hc0, hmac, hisz, hme, hze, hill⟩
  have hIm : (env "priv_mode" == (BitVec.ofNat 128 3 &&& widthMask 2)) = bM := by
    rw [hMask3, bv2_eq_3_iff (env "priv_mode") hPriv]
  dsimp only [cmosCustom0Dec]
  rw [cmosCustom0Opcode_eq_rtl, cmosCustom0Funct3Zero_eq_rtl, cmosCustom0Funct3One_eq_rtl,
      cmosCustom0FmtZero_eq_rtl, cmosCustom0Funct7Zero_eq_rtl, cmosCustom0Rs2Zero_eq_rtl]
  simp only [(cmosAnd2_restores _ _).1, (cmosInv_restores _).1, bit1OfSwitch_ofBool]
  rw [hc0, hmac, hisz, hme, hze, hill, hIm]
  change bit1OfBool bOp = _ ∧ bit1OfBool ((bOp && bF30) && bFmt) = _ ∧
         bit1OfBool (((bOp && bF31) && bF70) && bRs2) = _ ∧
         bit1OfBool ((bOp && bF30) && bFmt) = _ ∧
         bit1OfBool ((((bOp && bF31) && bF70) && bRs2) && bM) = _ ∧
         bit1OfBool ((bOp && !((bOp && bF30) && bFmt)) && !((((bOp && bF31) && bF70) && bRs2) && bM)) = _
  generalize bOp = gOp; generalize bF30 = gF30; generalize bF31 = gF31
  generalize bFmt = gFmt; generalize bF70 = gF70; generalize bRs2 = gRs2; generalize bM = gM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases gOp <;> decide
  · cases gOp <;> cases gF30 <;> cases gFmt <;> decide
  · cases gOp <;> cases gF31 <;> cases gF70 <;> cases gRs2 <;> decide
  · cases gOp <;> cases gF30 <;> cases gFmt <;> decide
  · cases gOp <;> cases gF31 <;> cases gF70 <;> cases gRs2 <;> cases gM <;> decide
  · cases gOp <;> cases gF30 <;> cases gFmt <;> cases gF31 <;> cases gF70 <;> cases gRs2 <;> cases gM <;> decide

/-! ### `SOC-004` Bridge: 64-Bit `cmosLandauer*64` <-> `LandauerTile.bitErasures`/`bitToggles` -/

private theorem sumFin_eq_popcountPrefix (k : Nat) (hk : k ≤ 64) (x : BitVec 64)
    (f : Fin 64 → Nat) (hf : ∀ i : Fin 64, i.val < k → f i = if x.getLsbD i.val then 1 else 0) :
    sumFin k (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) = popcountPrefix k x := by
  induction k with
  | zero => rfl
  | succ j ih =>
    unfold sumFin popcountPrefix
    dsimp only
    have h1 := ih (Nat.le_of_succ_le hk) (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf ⟨j, hk⟩ (Nat.lt_succ_self j)
    rw [h1, h2]

/-- **Tier-1 `SOC-004` Bridge (`cmos_landauer_slice_refines_landauerTile`)**:
    Exact equality between the 64-bit transistor-level CMOS erasure/toggle counters in `Cmos0`
    and `PhysProofSoC.LandauerTile.bitErasures`/`bitToggles`, lifting the SKY130 `300 K`
    `> 500,000x` Landauer dynamic switching energy bound directly onto `LandauerTile`. -/
theorem cmos_landauer_slice_refines_landauerTile (old new : BitVec 64) :
    cmosLandauerErasures64 (fun i => ofBool (old.getLsbD i.val)) (fun i => ofBool (new.getLsbD i.val)) =
      bitErasures old new ∧
    cmosLandauerToggles64 (fun i => ofBool (old.getLsbD i.val)) (fun i => ofBool (new.getLsbD i.val)) =
      bitToggles old new ∧
    2 * bitErasures old new * (500000 * landauerFloorUnit) ≤
      cmosToggleEnergy sky130Corner (bitToggles old new) := by
  have hErase :
      cmosLandauerErasures64 (fun i => ofBool (old.getLsbD i.val)) (fun i => ofBool (new.getLsbD i.val)) =
        bitErasures old new := by
    unfold cmosLandauerErasures64 bitErasures popcount64
    let f : Fin 64 → Nat := fun i => switchBitNat (cmosBitEraseGate (ofBool (old.getLsbD i.val)) (ofBool (new.getLsbD i.val)))
    have hcongr : sumFin 64 f = sumFin 64 (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt Nat.le.refl⟩) :=
      sumFin_congr 64 _ _ (fun _ => rfl)
    rw [hcongr]
    exact sumFin_eq_popcountPrefix 64 Nat.le.refl (old &&& ~~~new) f (fun i _ => by
      have hi64 : i.val < 64 := i.isLt
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi64, decide_true, Bool.true_and]
      unfold f cmosBitEraseGate
      cases old.getLsbD i.val <;> cases new.getLsbD i.val <;> rfl)
  have hToggle :
      cmosLandauerToggles64 (fun i => ofBool (old.getLsbD i.val)) (fun i => ofBool (new.getLsbD i.val)) =
        bitToggles old new := by
    unfold cmosLandauerToggles64 bitToggles popcount64
    let g : Fin 64 → Nat := fun i => switchBitNat (cmosBitToggleGate (ofBool (old.getLsbD i.val)) (ofBool (new.getLsbD i.val)))
    have hcongr : sumFin 64 g = sumFin 64 (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt Nat.le.refl⟩) :=
      sumFin_congr 64 _ _ (fun _ => rfl)
    rw [hcongr]
    exact sumFin_eq_popcountPrefix 64 Nat.le.refl (old ^^^ new) g (fun i _ => by
      simp only [BitVec.getLsbD_xor]
      unfold g cmosBitToggleGate
      cases old.getLsbD i.val <;> cases new.getLsbD i.val <;> rfl)
  have hEnergy :
      2 * cmosLandauerErasures64 (fun i => ofBool (old.getLsbD i.val)) (fun i => ofBool (new.getLsbD i.val)) *
          (500000 * landauerFloorUnit) ≤
        cmosToggleEnergy sky130Corner
          (cmosLandauerToggles64 (fun i => ofBool (old.getLsbD i.val)) (fun i => ofBool (new.getLsbD i.val))) :=
    cmos0_landauer_slice_sky130_300k (fun i => old.getLsbD i.val) (fun i => new.getLsbD i.val)
  rw [hErase, hToggle] at hEnergy
  exact ⟨hErase, hToggle, hEnergy⟩

end PhysProofSoC.CmosBridge
