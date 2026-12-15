import PhysProofSoC.Cmos0

/-!
# PhysProofSoC.CmosMutants0 — Mandatory 6/6 CMOS Hardware Mutant Kill Suite & `SOC-014` Bundle (`CIC_0`)

Pure-`CIC_0` (`0` axioms, `0` `Quot`, `0` `opaque`, `0` `sorry`) constructive refutation of
all six mandatory hardware mutants mandated by Executive Council Ruling `CNL-20261214-7FEF`,
plus the comprehensive `SOC-014` pure-`CIC_0` headline bundle (`soc014_cmos0_headline_bundle`):
1. **`C1` Swapped-Rail Threshold Drop** (`mutantC1_swapped_rail_drop_killed` +
   `nmos_pullup_conducts_fails_outputHigh` + `pmos_pulldown_conducts_fails_outputLow` +
   `nmos_cascade_rail_death`): derived directly from `L0` terminal-relative `nmosConducts` /
   `pmosConducts` predicates AND generalized multi-stage NMOS cascades collapsing into
   `forbiddenBand` (`k = 2`) and `lowBand` (`k = 3`) on SKY130.
2. **`C2` Missing Pull-Up High-Z Floating Node** (`mutantC2_missing_pullup_highz_killed`):
   disconnected pull-up network evaluates to `metaX`, never `high1`.
3. **`C3` Crowbar Shoot-Through Short** (`mutantC3_crowbar_short_killed`):
   simultaneous pull-up and pull-down conduction yields `shortConflict`, never `low0`/`high1`.
4. **`C4` Collapsed Noise Margin** (`mutantC4_collapsed_noise_margin_killed`):
   over unconstrained `RawVoltSpec` perturbed corners (`collapsedHighCorner` with `vOH = 1100 < 1200 = vIH`
   and `collapsedLowCorner` with `vIL = 100 < 150 = vOL`), proves constructively that valid
   stage-1 output voltages (`v = 1100 mV` and `v = 150 mV`) land in `forbiddenBand` (`metaX`),
   refuting stage-to-stage logic restoration (plus general arbitrary collapsed-corner theorems).
5. **`C5` Metastable Input Forgery** (`mutantC5_metastable_input_forgery_killed`):
   forbidden-band voltages `(vIL, vIH)` map to `metaX` and cannot be forged into deterministic
   `low0`/`high1` by any finite acyclic monotone CMOS `GateNet` (Buridan corollary).
6. **`C6` Dual-Phase DFF Setup/Hold/Overlap Race** (`mutantC6_dff_setup_hold_overlap_race_killed`):
   contrasts clean deterministic latching on `sky130DffTiming` against `L0.5` `evalCmosPull`
   clock-phase overlap contention (`shortConflict`) and setup/hold violations (`metaX`).
-/

namespace PhysProofSoC.CmosMutants0

open PhysProofSoC.Cmos0

/-! ### Mutant `C1`: Swapped-Rail Threshold Drop (`L0` Conduction + Multi-Stage NMOS Rail Death) -/

/-- **L0 Conduction Swapped-Rail Refutation (NMOS Pull-Up)**:
    Whenever an NMOS pull-up with gate tied to `V_DD` is conducting (`nmosConducts c c.vdd vOut`,
    i.e. `vOut + V_tn ≤ V_DD`), its source voltage `vOut` CANNOT satisfy `isOutputHigh`. -/
theorem nmos_pullup_conducts_fails_outputHigh (c : ProcessCornerSpec) (vOut : Nat)
    (hCond : nmosConducts c c.vdd vOut) : ¬ isOutputHigh c vOut := by
  intro hHigh
  have hLeDrop : vOut ≤ c.vdd - c.vtn := nat_le_sub_of_add_le hCond
  have hLt : vOut < c.vOH := nat_lt_of_le_of_lt hLeDrop c.hWeakRailDrop
  exact nat_not_le_of_lt hLt hHigh.1

/-- **L0 Conduction Swapped-Rail Refutation (PMOS Pull-Down)**:
    Whenever a PMOS pull-down with gate tied to `0` (`GND`) is conducting (`pmosConducts c 0 vOut`,
    i.e. `0 + |V_tp| ≤ vOut`), its source voltage `vOut` CANNOT satisfy `isOutputLow`. -/
theorem pmos_pulldown_conducts_fails_outputLow (c : ProcessCornerSpec) (vOut : Nat)
    (hCond : pmosConducts c 0 vOut) : ¬ isOutputLow c vOut := by
  intro hLow
  unfold pmosConducts at hCond
  rw [nat_zero_add] at hCond
  have hLt : c.vOL < vOut := nat_lt_of_lt_of_le c.hWeakPmosDrop hCond
  exact nat_not_le_of_lt hLt hLow

/-- Terminal voltage after `k` cascaded NMOS pull-up / pass-transistor threshold drops from `V_DD`. -/
def nmosCascadeVolt (c : ProcessCornerSpec) (k : Nat) : Nat :=
  c.vdd - k * c.vtn

/-- **Generalized Multi-Stage NMOS Rail-Death Theorem (`nmos_cascade_rail_death`)**:
    For ANY valid `ProcessCornerSpec` and ANY cascade depth `k ≥ 1`, an NMOS pull-up chain
    loses `k * V_tn` and NEVER restores a valid logic-1 output (`¬ isOutputHigh`). -/
theorem nmos_cascade_rail_death (c : ProcessCornerSpec) (k : Nat) (hk : 1 ≤ k) :
    ¬ isOutputHigh c (nmosCascadeVolt c k) := by
  intro hHigh
  have hkMul : c.vtn ≤ k * c.vtn := by
    have h1 : 1 * c.vtn ≤ k * c.vtn := nat_mul_le_mul_right hk c.vtn
    rw [nat_one_mul] at h1
    exact h1
  have hDrop : nmosCascadeVolt c k ≤ c.vdd - c.vtn :=
    nat_sub_le_sub_left c.vdd hkMul
  have hLt : nmosCascadeVolt c k < c.vOH :=
    nat_lt_of_le_of_lt hDrop c.hWeakRailDrop
  exact nat_not_le_of_lt hLt hHigh.1

/-- **Mutant C1 Killer (`mutantC1_swapped_rail_drop_killed`)**:
    Derives swapped-rail failure directly from `L0` MOSFET conduction (`nmosConducts` /
    `pmosConducts`), refutes every `k ≥ 1` NMOS cascade, and certifies SKY130 cascade
    degradation into `forbiddenBand` (`metaX`, `k = 2`) and logic-inverting `lowBand` (`low0`, `k = 3`). -/
theorem mutantC1_swapped_rail_drop_killed (c : ProcessCornerSpec) :
    (∀ vOut : Nat, nmosConducts c c.vdd vOut → ¬ isOutputHigh c vOut) ∧
    (∀ vOut : Nat, pmosConducts c 0 vOut → ¬ isOutputLow c vOut) ∧
    ¬ isOutputHigh c (c.vdd - c.vtn) ∧
    ¬ isOutputLow c c.vtp ∧
    (∀ k : Nat, 1 ≤ k → ¬ isOutputHigh c (nmosCascadeVolt c k)) ∧
    voltBandToSwitch4 (classifyVolt sky130Corner (nmosCascadeVolt sky130Corner 2)) = .metaX ∧
    voltBandToSwitch4 (classifyVolt sky130Corner (nmosCascadeVolt sky130Corner 3)) = .low0 := by
  refine ⟨nmos_pullup_conducts_fails_outputHigh c, pmos_pulldown_conducts_fails_outputLow c,
          ?_, ?_, nmos_cascade_rail_death c, rfl, rfl⟩
  · intro hHigh
    exact nat_not_le_of_lt c.hWeakRailDrop hHigh.1
  · intro hLow
    exact nat_not_le_of_lt c.hWeakPmosDrop hLow

/-! ### Mutant `C2`: Missing Pull-Up Network (High-Z Floating Output Node) -/

/-- Defective inverter missing its PMOS pull-up transistor (pull-up stuck `condOff`). -/
def mutantMissingPullUpInv (a : SwitchVal4) : SwitchVal4 :=
  evalCmosPull .condOff (evalNmos a)

/-- **Mutant C2 Killer (`mutantC2_missing_pullup_highz_killed`)**:
    When driven by `.low0`, the floating output node evaluates to `.metaX`, NEVER `.high1`,
    refuting boolean inverter restoration. -/
theorem mutantC2_missing_pullup_highz_killed :
    mutantMissingPullUpInv .low0 = .metaX ∧
    mutantMissingPullUpInv .low0 ≠ .high1 ∧
    ¬ (∀ b : Bool, mutantMissingPullUpInv (ofBool b) = ofBool (!b)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    exact SwitchVal4.noConfusion h
  · intro hAll
    have h0 := hAll false
    exact SwitchVal4.noConfusion h0

/-! ### Mutant `C3`: Crowbar Shoot-Through Short (`pullUp = condOn`, `pullDown = condOn`) -/

/-- Defective inverter whose PMOS pull-up is shorted permanently ON (`condOn`). -/
def mutantCrowbarInv (a : SwitchVal4) : SwitchVal4 :=
  evalCmosPull .condOn (evalNmos a)

/-- **Mutant C3 Killer (`mutantC3_crowbar_short_killed`)**:
    Simultaneous pull-up and pull-down conduction yields `.shortConflict`, NEVER `.low0`
    and NEVER `.high1`, refuting valid restoring logic. -/
theorem mutantC3_crowbar_short_killed :
    evalCmosPull .condOn .condOn = .shortConflict ∧
    mutantCrowbarInv .high1 = .shortConflict ∧
    mutantCrowbarInv .high1 ≠ .low0 ∧
    mutantCrowbarInv .high1 ≠ .high1 ∧
    ¬ (∀ b : Bool, mutantCrowbarInv (ofBool b) = ofBool (!b)) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro h
    exact SwitchVal4.noConfusion h
  · intro h
    exact SwitchVal4.noConfusion h
  · intro hAll
    have h1 := hAll true
    exact SwitchVal4.noConfusion h1

/-! ### Mutant `C4`: Collapsed Static Noise Margin (Unconstrained `RawVoltSpec` Perturbed Corners) -/

/-- Lightweight unconstrained voltage-band specification (zero proof fields), used to
    construct genuine out-of-spec / collapsed-noise-margin silicon corners without vacuity. -/
structure RawVoltSpec where
  vdd : Nat
  vOL : Nat
  vIL : Nat
  vIH : Nat
  vOH : Nat

/-- Project any valid `ProcessCornerSpec` into its underlying `RawVoltSpec`. -/
def toRawVoltSpec (c : ProcessCornerSpec) : RawVoltSpec :=
  { vdd := c.vdd, vOL := c.vOL, vIL := c.vIL, vIH := c.vIH, vOH := c.vOH }

/-- Exact same `Nat.ble` millivolt-band classification rule as `classifyVolt`, applied over
    an unconstrained `RawVoltSpec`. -/
def classifyRawVolt (r : RawVoltSpec) (v : Nat) : VoltBand :=
  match Nat.ble v r.vIL with
  | true => .lowBand
  | false =>
    match Nat.ble r.vIH v with
    | true =>
      match Nat.ble v r.vdd with
      | true => .highBand
      | false => .conflictBand
    | false => .forbiddenBand

theorem classifyRawVolt_agrees_with_classifyVolt (c : ProcessCornerSpec) (v : Nat) :
    classifyRawVolt (toRawVoltSpec c) v = classifyVolt c v :=
  rfl

/-- Stage-1 high-output validity predicate over `RawVoltSpec` (`vOH <= v <= vdd`). -/
def isRawOutputHigh (r : RawVoltSpec) (v : Nat) : Prop :=
  r.vOH ≤ v ∧ v ≤ r.vdd

/-- Stage-1 low-output validity predicate over `RawVoltSpec` (`v <= vOL`). -/
def isRawOutputLow (r : RawVoltSpec) (v : Nat) : Prop :=
  v ≤ r.vOL

/-- Perturbed SKY130 corner with collapsed high noise margin (`vOH = 1100 < 1200 = vIH`). -/
def collapsedHighCorner : RawVoltSpec :=
  { vdd := 1800, vOL := 150, vIL := 600, vIH := 1200, vOH := 1100 }

/-- Perturbed SKY130 corner with collapsed low noise margin (`vIL = 100 < 150 = vOL`). -/
def collapsedLowCorner : RawVoltSpec :=
  { vdd := 1800, vOL := 150, vIL := 100, vIH := 1200, vOH := 1650 }

/-- General collapsed high-margin theorem: for ANY unconstrained `RawVoltSpec` where
    `vIL < vOH < vIH` and `vOH ≤ vdd`, stage-1 output `v = vOH` lands in `forbiddenBand`
    (`metaX`), constructively refuting stage-to-stage high restoration. -/
theorem raw_collapsed_high_margin_fails_restoration (r : RawVoltSpec)
    (hIL_lt_OH : r.vIL < r.vOH) (hOH_lt_IH : r.vOH < r.vIH) (hOH_le_vdd : r.vOH ≤ r.vdd) :
    isRawOutputHigh r r.vOH ∧
    classifyRawVolt r r.vOH = .forbiddenBand ∧
    voltBandToSwitch4 (classifyRawVolt r r.vOH) = .metaX ∧
    ¬ (∀ v : Nat, isRawOutputHigh r v → voltBandToSwitch4 (classifyRawVolt r v) = .high1) := by
  have hBand : classifyRawVolt r r.vOH = .forbiddenBand := by
    unfold classifyRawVolt
    rw [nat_ble_false_of_lt r.vOH r.vIL hIL_lt_OH, nat_ble_false_of_lt r.vIH r.vOH hOH_lt_IH]
  have hSw : voltBandToSwitch4 (classifyRawVolt r r.vOH) = .metaX := congrArg voltBandToSwitch4 hBand
  refine ⟨⟨Nat.le.refl, hOH_le_vdd⟩, hBand, hSw, ?_⟩
  intro hAll
  have hBad := hAll r.vOH ⟨Nat.le.refl, hOH_le_vdd⟩
  exact SwitchVal4.noConfusion (Eq.trans hSw.symm hBad)

/-- General collapsed low-margin theorem: for ANY unconstrained `RawVoltSpec` where
    `vIL < vOL < vIH`, stage-1 output `v = vOL` lands in `forbiddenBand` (`metaX`),
    constructively refuting stage-to-stage low restoration. -/
theorem raw_collapsed_low_margin_fails_restoration (r : RawVoltSpec)
    (hIL_lt_OL : r.vIL < r.vOL) (hOL_lt_IH : r.vOL < r.vIH) :
    isRawOutputLow r r.vOL ∧
    classifyRawVolt r r.vOL = .forbiddenBand ∧
    voltBandToSwitch4 (classifyRawVolt r r.vOL) = .metaX ∧
    ¬ (∀ v : Nat, isRawOutputLow r v → voltBandToSwitch4 (classifyRawVolt r v) = .low0) := by
  have hBand : classifyRawVolt r r.vOL = .forbiddenBand := by
    unfold classifyRawVolt
    rw [nat_ble_false_of_lt r.vOL r.vIL hIL_lt_OL, nat_ble_false_of_lt r.vIH r.vOL hOL_lt_IH]
  have hSw : voltBandToSwitch4 (classifyRawVolt r r.vOL) = .metaX := congrArg voltBandToSwitch4 hBand
  refine ⟨Nat.le.refl, hBand, hSw, ?_⟩
  intro hAll
  have hBad := hAll r.vOL Nat.le.refl
  exact SwitchVal4.noConfusion (Eq.trans hSw.symm hBad)

/-- **Mutant C4 Killer (`mutantC4_collapsed_noise_margin_killed`)**:
    Over concrete perturbed `RawVoltSpec` corners (`collapsedHighCorner` with `vOH = 1100 < 1200 = vIH`
    and `collapsedLowCorner` with `vIL = 100 < 150 = vOL`), constructively proves that valid
    stage-1 output voltages `1100 mV` and `150 mV` fall into `forbiddenBand` (`metaX`),
    refuting stage-to-stage logic restoration (while valid `ProcessCornerSpec` guarantees `nmH > 0 ∧ nmL > 0`). -/
theorem mutantC4_collapsed_noise_margin_killed :
    -- Concrete perturbed high-margin collapse: v = 1100 mV is valid output-high yet classifies metaX
    (isRawOutputHigh collapsedHighCorner 1100 ∧
     voltBandToSwitch4 (classifyRawVolt collapsedHighCorner 1100) = .metaX ∧
     voltBandToSwitch4 (classifyRawVolt collapsedHighCorner 1100) ≠ .high1 ∧
     ¬ (∀ v : Nat, isRawOutputHigh collapsedHighCorner v →
          voltBandToSwitch4 (classifyRawVolt collapsedHighCorner v) = .high1)) ∧
    -- Concrete perturbed low-margin collapse: v = 150 mV is valid output-low yet classifies metaX
    (isRawOutputLow collapsedLowCorner 150 ∧
     voltBandToSwitch4 (classifyRawVolt collapsedLowCorner 150) = .metaX ∧
     voltBandToSwitch4 (classifyRawVolt collapsedLowCorner 150) ≠ .low0 ∧
     ¬ (∀ v : Nat, isRawOutputLow collapsedLowCorner v →
          voltBandToSwitch4 (classifyRawVolt collapsedLowCorner v) = .low0)) ∧
    -- Positive discipline baseline: every valid ProcessCornerSpec has strictly positive noise margins
    (∀ c : ProcessCornerSpec, 0 < c.nmH ∧ 0 < c.nmL) := by
  have hHi := raw_collapsed_high_margin_fails_restoration collapsedHighCorner
    (nat_lt_of_ble_succ_true rfl) (nat_lt_of_ble_succ_true rfl) (nat_le_of_ble_true _ _ rfl)
  have hLo := raw_collapsed_low_margin_fails_restoration collapsedLowCorner
    (nat_lt_of_ble_succ_true rfl) (nat_lt_of_ble_succ_true rfl)
  refine ⟨⟨hHi.1, hHi.2.2.1, ?_, hHi.2.2.2⟩, ⟨hLo.1, hLo.2.2.1, ?_, hLo.2.2.2⟩, fun c => ⟨nmH_pos c, nmL_pos c⟩⟩
  · intro hEq; exact SwitchVal4.noConfusion (Eq.trans hHi.2.2.1.symm hEq)
  · intro hEq; exact SwitchVal4.noConfusion (Eq.trans hLo.2.2.1.symm hEq)

/-! ### Mutant `C5`: Metastable Forbidden-Band Input Forgery (Buridan Corollary) -/

/-- Concrete SKY130 forbidden-band voltage witness (`900 mV ∈ (600, 1200)`). -/
theorem sky130_midpoint_forbidden : inVoltBand sky130Corner 900 .forbiddenBand :=
  ⟨nat_lt_of_ble_succ_true rfl, nat_lt_of_ble_succ_true rfl⟩

/-- **Mutant C5 Killer (`mutantC5_metastable_input_forgery_killed`)**:
    For ANY `ProcessCornerSpec`, ANY voltage `v` in the forbidden band `(V_IL, V_IH)`, and
    ANY finite acyclic monotone CMOS `GateNet` of arbitrary depth, evaluating on that
    metastable voltage ALWAYS produces `.metaX` and NEVER deterministic `.low0` or `.high1`. -/
theorem mutantC5_metastable_input_forgery_killed
    (c : ProcessCornerSpec) (v : Nat) (hForb : inVoltBand c v .forbiddenBand) (net : GateNet) :
    let sw := voltBandToSwitch4 (classifyVolt c v)
    evalNet net (fun _ => sw) = .metaX ∧
    evalNet net (fun _ => sw) ≠ .low0 ∧
    evalNet net (fun _ => sw) ≠ .high1 := by
  have hSw : voltBandToSwitch4 (classifyVolt c v) = .metaX := (l0_to_l05_sound c v).2.2.1 hForb
  dsimp only
  rw [hSw]
  exact buridan_metastable_no_go net

/-- Concrete SKY130 `900 mV` specialization with zero hypotheses on `net`. -/
theorem mutantC5_sky130_900mV_killed (net : GateNet) :
    let sw := voltBandToSwitch4 (classifyVolt sky130Corner 900)
    evalNet net (fun _ => sw) = .metaX ∧
    evalNet net (fun _ => sw) ≠ .low0 ∧
    evalNet net (fun _ => sw) ≠ .high1 :=
  mutantC5_metastable_input_forgery_killed sky130Corner 900 sky130_midpoint_forbidden net

/-! ### Mutant `C6`: Dual-Phase Master-Slave `DFF` Setup, Hold & Phase-Overlap Race -/

/-- Concrete mutant DFF timings violating phase non-overlap, setup, and hold respectively
    (contrasted against healthy `sky130DffTiming`). -/
def mutantOverlapTiming : DffTiming :=
  { tSetup := 80, tHold := 40, dataToClkMargin := 200, clkToDataMargin := 200, clkOverlap := 25 }

def mutantSetupViolTiming : DffTiming :=
  { tSetup := 80, tHold := 40, dataToClkMargin := 50, clkToDataMargin := 200, clkOverlap := 0 }

def mutantHoldViolTiming : DffTiming :=
  { tSetup := 80, tHold := 40, dataToClkMargin := 200, clkToDataMargin := 15, clkOverlap := 0 }

/-- **Mutant C6 Killer (`mutantC6_dff_setup_hold_overlap_race_killed`)**:
    1. Healthy `sky130DffTiming` deterministically latches any boolean input `ofBool b`.
    2. Any clock-phase overlap (`0 < clkOverlap`) invokes `L0.5` `evalCmosPull .condOn .condOn`,
       contaminating the DFF slave with `.shortConflict`.
    3. Any setup violation (`dataToClkMargin < tSetup`) contaminates the DFF slave with `.metaX`.
    4. Any hold violation (`clkToDataMargin < tHold`) contaminates the DFF slave with `.metaX`. -/
theorem mutantC6_dff_setup_hold_overlap_race_killed
    (timing : DffTiming) (st : DffState) (dIn : SwitchVal4) :
    (∀ b : Bool, stepMasterSlaveDff sky130DffTiming st (ofBool b) =
      { master := ofBool b, slave := ofBool b }) ∧
    (0 < timing.clkOverlap →
      (stepMasterSlaveDff timing st dIn).slave = evalCmosPull .condOn .condOn ∧
      (stepMasterSlaveDff timing st dIn).slave = .shortConflict ∧
      (stepMasterSlaveDff timing st dIn).slave ≠ .low0 ∧
      (stepMasterSlaveDff timing st dIn).slave ≠ .high1) ∧
    (timing.clkOverlap = 0 → timing.dataToClkMargin < timing.tSetup →
      (stepMasterSlaveDff timing st dIn).slave = .metaX ∧
      (stepMasterSlaveDff timing st dIn).slave ≠ .low0 ∧
      (stepMasterSlaveDff timing st dIn).slave ≠ .high1) ∧
    (timing.clkOverlap = 0 → timing.tSetup ≤ timing.dataToClkMargin →
      timing.clkToDataMargin < timing.tHold →
      (stepMasterSlaveDff timing st dIn).slave = .metaX ∧
      (stepMasterSlaveDff timing st dIn).slave ≠ .low0 ∧
      (stepMasterSlaveDff timing st dIn).slave ≠ .high1) := by
  refine ⟨sky130DffTiming_latches_clean st, ?_, ?_, ?_⟩
  · intro hOv
    have hs := (stepMasterSlaveDff_overlap_conflict timing st dIn hOv).2
    refine ⟨hs, hs, ?_, ?_⟩
    · intro h0; exact SwitchVal4.noConfusion (Eq.trans hs.symm h0)
    · intro h1; exact SwitchVal4.noConfusion (Eq.trans hs.symm h1)
  · intro hNoOv hBadS
    have hs := (stepMasterSlaveDff_setup_violation timing st dIn hNoOv hBadS).2
    refine ⟨hs, ?_, ?_⟩
    · intro h0; exact SwitchVal4.noConfusion (Eq.trans hs.symm h0)
    · intro h1; exact SwitchVal4.noConfusion (Eq.trans hs.symm h1)
  · intro hNoOv hGoodS hBadH
    have hs := (stepMasterSlaveDff_hold_violation timing st dIn hNoOv hGoodS hBadH).2
    refine ⟨hs, ?_, ?_⟩
    · intro h0; exact SwitchVal4.noConfusion (Eq.trans hs.symm h0)
    · intro h1; exact SwitchVal4.noConfusion (Eq.trans hs.symm h1)

/-! ### Combined 6/6 Mandatory Mutant Kill Headline Theorem (`all_six_cmos_mutants_killed`) -/

/-- **Complete 6/6 CMOS Mutant Refutation Bundle (`all_six_cmos_mutants_killed`)**:
    Single exportable pure-`CIC_0` certificate verifying that all six mandatory hardware
    mutants (`C1`..`C6`) from `CNL-20261214-7FEF` are constructively refuted. -/
theorem all_six_cmos_mutants_killed
    (c : ProcessCornerSpec) (net : GateNet) (st : DffState) (dIn : SwitchVal4) :
    -- C1: L0 conduction swapped-rail refutation & SKY130 cascade death
    ((∀ vOut : Nat, nmosConducts c c.vdd vOut → ¬ isOutputHigh c vOut) ∧
     (∀ vOut : Nat, pmosConducts c 0 vOut → ¬ isOutputLow c vOut) ∧
     voltBandToSwitch4 (classifyVolt sky130Corner (nmosCascadeVolt sky130Corner 2)) = .metaX ∧
     voltBandToSwitch4 (classifyVolt sky130Corner (nmosCascadeVolt sky130Corner 3)) = .low0) ∧
    -- C2: Missing pull-up floating High-Z node
    (mutantMissingPullUpInv .low0 = .metaX ∧ mutantMissingPullUpInv .low0 ≠ .high1) ∧
    -- C3: Crowbar shoot-through short
    (mutantCrowbarInv .high1 = .shortConflict ∧
     mutantCrowbarInv .high1 ≠ .low0 ∧ mutantCrowbarInv .high1 ≠ .high1) ∧
    -- C4: Concrete collapsed-margin RawVoltSpec corners fail stage-to-stage restoration
    ((isRawOutputHigh collapsedHighCorner 1100 ∧
      voltBandToSwitch4 (classifyRawVolt collapsedHighCorner 1100) = .metaX ∧
      ¬ (∀ v : Nat, isRawOutputHigh collapsedHighCorner v →
           voltBandToSwitch4 (classifyRawVolt collapsedHighCorner v) = .high1)) ∧
     (isRawOutputLow collapsedLowCorner 150 ∧
      voltBandToSwitch4 (classifyRawVolt collapsedLowCorner 150) = .metaX ∧
      ¬ (∀ v : Nat, isRawOutputLow collapsedLowCorner v →
           voltBandToSwitch4 (classifyRawVolt collapsedLowCorner v) = .low0))) ∧
    -- C5: Metastable forbidden-band input forgery (Buridan No-Go on SKY130 900 mV)
    (evalNet net (fun _ => voltBandToSwitch4 (classifyVolt sky130Corner 900)) = .metaX ∧
     evalNet net (fun _ => voltBandToSwitch4 (classifyVolt sky130Corner 900)) ≠ .low0 ∧
     evalNet net (fun _ => voltBandToSwitch4 (classifyVolt sky130Corner 900)) ≠ .high1) ∧
    -- C6: Healthy SKY130 latching vs L0.5 overlap contention, setup & hold contamination
    ((∀ b : Bool, stepMasterSlaveDff sky130DffTiming st (ofBool b) =
        { master := ofBool b, slave := ofBool b }) ∧
     (stepMasterSlaveDff mutantOverlapTiming st dIn).slave = evalCmosPull .condOn .condOn ∧
     (stepMasterSlaveDff mutantOverlapTiming st dIn).slave = .shortConflict ∧
     (stepMasterSlaveDff mutantSetupViolTiming st dIn).slave = .metaX ∧
     (stepMasterSlaveDff mutantHoldViolTiming st dIn).slave = .metaX) := by
  have h1 := mutantC1_swapped_rail_drop_killed c
  have h2 := mutantC2_missing_pullup_highz_killed
  have h3 := mutantC3_crowbar_short_killed
  have h4 := mutantC4_collapsed_noise_margin_killed
  have h5 := mutantC5_sky130_900mV_killed net
  have h6ov := (stepMasterSlaveDff_overlap_conflict mutantOverlapTiming st dIn (nat_lt_of_ble_succ_true rfl)).2
  have h6su := (stepMasterSlaveDff_setup_violation mutantSetupViolTiming st dIn rfl (nat_lt_of_ble_succ_true rfl)).2
  have h6ho := (stepMasterSlaveDff_hold_violation mutantHoldViolTiming st dIn rfl
                  (nat_le_of_ble_true _ _ rfl) (nat_lt_of_ble_succ_true rfl)).2
  exact ⟨⟨h1.1, h1.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2⟩,
         ⟨h2.1, h2.2.1⟩,
         ⟨h3.2.1, h3.2.2.1, h3.2.2.2.1⟩,
         ⟨⟨h4.1.1, h4.1.2.1, h4.1.2.2.2⟩, ⟨h4.2.1.1, h4.2.1.2.1, h4.2.1.2.2.2⟩⟩,
         h5,
         ⟨sky130DffTiming_latches_clean st, h6ov, h6ov, h6su, h6ho⟩⟩

/-! ### Comprehensive `SOC-014` Pure-`CIC_0` Headline Bundle (`soc014_cmos0_headline_bundle`) -/

/-- **Canonical `SOC-014` Pure-`CIC_0` CMOS Spine Headline Bundle (`soc014_cmos0_headline_bundle`)**:
    Unifies all stratified `L0 -> L0.5 -> L1 -> L2` CMOS guarantees and `6/6` killed hardware
    mutants into a single zero-axiom, zero-`Quot`, zero-`opaque` `CIC_0` theorem:
    1. `L0 -> L0.5` millivolt & terminal-relative MOSFET soundness (`l0_to_l05_sound`)
    2. Constructive Buridan's Metastability No-Go (`buridan_metastable_no_go`)
    3. 64-bit `SOC-001` `pp_vault_gate` non-M isolation (`cmos0_vault_gate_blocks_non_mmode`)
    4. 8-bit `SOC-002` `pp_pmp_lock_byte` DFF immutability (`cmos0_pmp_lock_byte_immutable`)
    5. 64-bit `SOC-004` SKY130 `300 K` `> 500,000x` Landauer switching floor (`cmos0_landauer_slice_sky130_300k`)
    6. All `6/6` mandatory hardware mutants killed (`all_six_cmos_mutants_killed`). -/
theorem soc014_cmos0_headline_bundle
    (c : ProcessCornerSpec) (v : Nat) (net : GateNet)
    (inVault pmpAllow isWrite zeroizeReq : Bool) (vaultRawRdata : Fin 64 → Bool)
    (oldCfg newCfg : Fin 8 → Bool) (hLock : oldCfg pmpLockBitIdx = true)
    (oldWord newWord : Fin 64 → Bool)
    (st : DffState) (dIn : SwitchVal4) :
    -- (1) L0 -> L0.5 static discipline & zero-DC-shoot-through soundness
    ((isOutputLow c v →
        voltBandToSwitch4 (classifyVolt c v) = .low0 ∧
        pmosConducts c v c.vdd ∧ ¬ nmosConducts c v 0) ∧
     (isOutputHigh c v →
        voltBandToSwitch4 (classifyVolt c v) = .high1 ∧
        nmosConducts c v 0 ∧ ¬ pmosConducts c v c.vdd) ∧
     (inVoltBand c v .forbiddenBand →
        voltBandToSwitch4 (classifyVolt c v) = .metaX) ∧
     (inVoltBand c v .conflictBand →
        voltBandToSwitch4 (classifyVolt c v) = .shortConflict)) ∧
    -- (2) Buridan's Metastability No-Go across arbitrary-depth GateNets
    (evalNet net (fun _ => .metaX) = .metaX ∧
     evalNet net (fun _ => .metaX) ≠ .low0 ∧
     evalNet net (fun _ => .metaX) ≠ .high1) ∧
    -- (3) 64-bit SOC-001 pp_vault_gate non-M isolation
    (let out := cmosVaultGate .low0 (ofBool inVault) (ofBool pmpAllow) (ofBool isWrite)
                  (ofBool zeroizeReq) (fun i => ofBool (vaultRawRdata i))
     out.vaultCE = .low0 ∧ out.vaultWE = .low0 ∧ out.zeroizeStrobe = .low0 ∧
     (∀ i : Fin 64, out.rdataBus i = .low0)) ∧
    -- (4) 8-bit SOC-002 pp_pmp_lock_byte dual-phase DFF immutability under sky130DffTiming
    (∀ i : Fin 8,
      (cmosPmpLockByteStep sky130DffTiming (mkLatchedByte oldCfg) .low0
         (fun j => ofBool (newCfg j)) i).slave = ofBool (oldCfg i) ∧
      (cmosPmpLockByteStep sky130DffTiming (mkLatchedByte oldCfg) .low0
         (fun j => ofBool (newCfg j)) i).master = ofBool (oldCfg i)) ∧
    -- (5) 64-bit SOC-004 SKY130 300 K > 500,000x Landauer switching energy floor
    (let erasures := cmosLandauerErasures64 (fun i => ofBool (oldWord i)) (fun i => ofBool (newWord i))
     let toggles  := cmosLandauerToggles64  (fun i => ofBool (oldWord i)) (fun i => ofBool (newWord i))
     2 * erasures * (500000 * landauerFloorUnit) ≤ cmosToggleEnergy sky130Corner toggles) ∧
    -- (6) All 6/6 mandatory CMOS hardware mutants killed
    (((∀ vOut : Nat, nmosConducts c c.vdd vOut → ¬ isOutputHigh c vOut) ∧
      (∀ vOut : Nat, pmosConducts c 0 vOut → ¬ isOutputLow c vOut) ∧
      voltBandToSwitch4 (classifyVolt sky130Corner (nmosCascadeVolt sky130Corner 2)) = .metaX ∧
      voltBandToSwitch4 (classifyVolt sky130Corner (nmosCascadeVolt sky130Corner 3)) = .low0) ∧
     (mutantMissingPullUpInv .low0 = .metaX ∧ mutantMissingPullUpInv .low0 ≠ .high1) ∧
     (mutantCrowbarInv .high1 = .shortConflict ∧
      mutantCrowbarInv .high1 ≠ .low0 ∧ mutantCrowbarInv .high1 ≠ .high1) ∧
     ((isRawOutputHigh collapsedHighCorner 1100 ∧
       voltBandToSwitch4 (classifyRawVolt collapsedHighCorner 1100) = .metaX ∧
       ¬ (∀ u : Nat, isRawOutputHigh collapsedHighCorner u →
            voltBandToSwitch4 (classifyRawVolt collapsedHighCorner u) = .high1)) ∧
      (isRawOutputLow collapsedLowCorner 150 ∧
       voltBandToSwitch4 (classifyRawVolt collapsedLowCorner 150) = .metaX ∧
       ¬ (∀ u : Nat, isRawOutputLow collapsedLowCorner u →
            voltBandToSwitch4 (classifyRawVolt collapsedLowCorner u) = .low0))) ∧
     (evalNet net (fun _ => voltBandToSwitch4 (classifyVolt sky130Corner 900)) = .metaX ∧
      evalNet net (fun _ => voltBandToSwitch4 (classifyVolt sky130Corner 900)) ≠ .low0 ∧
      evalNet net (fun _ => voltBandToSwitch4 (classifyVolt sky130Corner 900)) ≠ .high1) ∧
     ((∀ b : Bool, stepMasterSlaveDff sky130DffTiming st (ofBool b) =
         { master := ofBool b, slave := ofBool b }) ∧
      (stepMasterSlaveDff mutantOverlapTiming st dIn).slave = evalCmosPull .condOn .condOn ∧
      (stepMasterSlaveDff mutantOverlapTiming st dIn).slave = .shortConflict ∧
      (stepMasterSlaveDff mutantSetupViolTiming st dIn).slave = .metaX ∧
      (stepMasterSlaveDff mutantHoldViolTiming st dIn).slave = .metaX)) :=
  ⟨l0_to_l05_sound c v,
   buridan_metastable_no_go net,
   cmos0_vault_gate_blocks_non_mmode inVault pmpAllow isWrite zeroizeReq vaultRawRdata,
   cmos0_pmp_lock_byte_immutable sky130DffTiming oldCfg newCfg (mkLatchedByte oldCfg)
     (fun _ => rfl) hLock rfl (nat_le_of_ble_true _ _ rfl) (nat_le_of_ble_true _ _ rfl),
   cmos0_landauer_slice_sky130_300k oldWord newWord,
   all_six_cmos_mutants_killed c net st dIn⟩

end PhysProofSoC.CmosMutants0
