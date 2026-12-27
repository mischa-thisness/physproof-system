import Init

/-!
# PhysProofSoC.Cmos0 — Stratified Pure-CIC (`CIC_0`) CMOS Silicon Spine (`L0 -> L0.5 -> L1 -> L2`)

Strictly pure Calculus of Inductive Constructions (`CIC_0`):
- `import Init` ONLY
- ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound`, ZERO `Quot.lift`, ZERO `opaque`, ZERO `sorry`
- ZERO `BitVec`, ZERO `String`, ZERO `==` on `Int`/`Fin`, ZERO overlapping multi-column `match` wildcards

Implements all four stratified physical-to-RTL CMOS abstraction layers ratified by
Executive Council Ruling `CNL-20261214-7FEF`:
1. **`L0` Terminal-Relative `Nat`-mV Static Discipline**: `ProcessCornerSpec`, concrete
   `sky130Corner` witness (`1.8 V`, `Vtn = Vtp = 550 mV`, weak-rail drop `1250 < 1650`),
   positive noise margins, zero DC shoot-through, and finite-fanout resistive-divider bounds.
2. **`L0.5` 4-Valued Contention/Metastability Switch Lattice (`SwitchVal4`)**: monotone
   switch join `join4`, complementary PMOS/NMOS conduction networks (`evalPmos`, `evalNmos`,
   `evalCmosPull`), L0-to-L0.5 classification of voltages (`l0_to_l05_sound`), and constructive **Buridan's
   Metastability No-Go** (`buridan_metastable_no_go`) over arbitrary-depth monotone `GateNet`s.
3. **`L1` Restoring Standard Cells, Dual-Phase Master-Slave `DFF` & Nodal Switching Energy**:
   complementary `cmosInv`, `cmosNand2`, `cmosNor2`, `cmosMux2`, non-overlapping two-phase
   master-slave DFF timing semantics (`stepMasterSlaveDff`), and the **Thermodynamic
   CMOS-over-Landauer Switching-Floor Theorem** with a SKY130 `300 K` `> 500,000x k_B T ln 2`
   witness.
4. **`L2` `Fin n`-Indexed `RtlCore0` Transistor-Level Lowering**: structural CMOS circuits
   and pure-`CIC_0` theorems for `SOC-001` (`pp_vault_gate`), `SOC-002` (`pp_pmp_lock_byte`),
   `SOC-009` (`pp_custom0_dec`), and `SOC-004` (`LandauerTile` 64-bit slice).
-/

namespace PhysProofSoC.Cmos0

/-! ### Pure `CIC_0` `Nat` Arithmetic Helpers (Zero Axioms, Zero Quots, Zero `Init` Bloat) -/

theorem nat_zero_le : ∀ (n : Nat), 0 ≤ n
  | 0 => Nat.le.refl
  | n + 1 => Nat.le.step (nat_zero_le n)

theorem nat_succ_le_succ {a b : Nat} (h : a ≤ b) : Nat.succ a ≤ Nat.succ b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

theorem nat_pred_le : ∀ (n : Nat), Nat.pred n ≤ n
  | 0 => Nat.le.refl
  | _ + 1 => Nat.le.step Nat.le.refl

theorem nat_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih

theorem nat_not_succ_le_zero {a : Nat} (h : Nat.succ a ≤ 0) : False :=
  have go : ∀ {y : Nat}, Nat.succ a ≤ y → (match y with | 0 => False | Nat.succ _ => True) := by
    intro y hy
    induction hy with
    | refl => trivial
    | step _ _ => trivial
  go h

theorem nat_le_of_succ_le_succ {a b : Nat} (h : Nat.succ a ≤ Nat.succ b) : a ≤ b :=
  have go : ∀ {y : Nat}, Nat.succ a ≤ y → a ≤ Nat.pred y := by
    intro y hy
    induction hy with
    | refl => exact Nat.le.refl
    | @step m _ ih => exact nat_le_trans ih (nat_pred_le m)
  go h

theorem nat_le_of_succ_le {a b : Nat} (h : Nat.succ a ≤ b) : a ≤ b := by
  induction h with
  | refl => exact Nat.le.step Nat.le.refl
  | step _ ih => exact Nat.le.step ih

theorem nat_lt_of_lt_of_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  nat_le_trans h1 h2

theorem nat_lt_of_le_of_lt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  nat_le_trans (nat_succ_le_succ h1) h2

theorem nat_lt_trans {a b c : Nat} (h1 : a < b) (h2 : b < c) : a < c :=
  nat_lt_of_lt_of_le h1 (nat_le_of_succ_le h2)

theorem nat_not_succ_le_self : ∀ (n : Nat), ¬ (Nat.succ n ≤ n)
  | 0, h => nat_not_succ_le_zero h
  | n + 1, h => nat_not_succ_le_self n (nat_le_of_succ_le_succ h)

theorem nat_not_lt_of_le {a b : Nat} (h : a ≤ b) (hlt : b < a) : False :=
  nat_not_succ_le_self b (nat_le_trans hlt h)

theorem nat_not_le_of_lt {a b : Nat} (hlt : a < b) (h : b ≤ a) : False :=
  nat_not_succ_le_self a (nat_le_trans hlt h)

theorem nat_le_of_ble_true : ∀ (a b : Nat), Nat.ble a b = true → a ≤ b
  | 0, b, _ => nat_zero_le b
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => nat_succ_le_succ (nat_le_of_ble_true a b h)

theorem nat_lt_of_ble_false : ∀ (a b : Nat), Nat.ble a b = false → b < a
  | 0, 0, h => Bool.noConfusion h
  | 0, _ + 1, h => Bool.noConfusion h
  | a + 1, 0, _ => nat_succ_le_succ (nat_zero_le a)
  | a + 1, b + 1, h => nat_succ_le_succ (nat_lt_of_ble_false a b h)

theorem nat_ble_true_of_le : ∀ (a b : Nat), a ≤ b → Nat.ble a b = true
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => False.elim (nat_not_succ_le_zero h)
  | a + 1, b + 1, h => nat_ble_true_of_le a b (nat_le_of_succ_le_succ h)

theorem nat_ble_false_of_lt : ∀ (a b : Nat), b < a → Nat.ble a b = false
  | 0, _, h => False.elim (nat_not_succ_le_zero h)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => nat_ble_false_of_lt a b (nat_le_of_succ_le_succ h)

theorem nat_lt_of_ble_succ_true {a b : Nat} (h : Nat.ble (Nat.succ a) b = true) : a < b :=
  nat_le_of_ble_true (Nat.succ a) b h

theorem nat_zero_add : ∀ (n : Nat), 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (nat_zero_add n)

theorem nat_succ_add (a : Nat) : ∀ (b : Nat), Nat.succ a + b = Nat.succ (a + b)
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (nat_succ_add a b)

theorem nat_add_assoc (a b : Nat) : ∀ (c : Nat), (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (nat_add_assoc a b c)

theorem nat_add_comm (a : Nat) : ∀ (b : Nat), a + b = b + a
  | 0 => (nat_zero_add a).symm
  | b + 1 =>
    Eq.trans (congrArg Nat.succ (nat_add_comm a b)) (nat_succ_add b a).symm

theorem nat_le_add_right (a : Nat) : ∀ (b : Nat), a ≤ a + b
  | 0 => Nat.le.refl
  | b + 1 => Nat.le.step (nat_le_add_right a b)

theorem nat_add_le_add_left (k : Nat) {a b : Nat} (h : a ≤ b) : k + a ≤ k + b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

theorem nat_add_le_add_right {a b : Nat} (h : a ≤ b) : ∀ (k : Nat), a + k ≤ b + k
  | 0 => h
  | k + 1 => nat_succ_le_succ (nat_add_le_add_right h k)

theorem nat_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  nat_le_trans (nat_add_le_add_right h1 c) (nat_add_le_add_left b h2)

theorem nat_zero_sub : ∀ (n : Nat), 0 - n = 0
  | 0 => rfl
  | n + 1 => congrArg Nat.pred (nat_zero_sub n)

theorem nat_succ_sub_succ (a : Nat) : ∀ (b : Nat), Nat.succ a - Nat.succ b = a - b
  | 0 => rfl
  | b + 1 => congrArg Nat.pred (nat_succ_sub_succ a b)

theorem nat_sub_pos_of_lt : ∀ {a b : Nat}, a < b → 0 < b - a
  | 0, 0, h => False.elim (nat_not_succ_le_zero h)
  | 0, b + 1, _ => nat_succ_le_succ (nat_zero_le b)
  | _ + 1, 0, h => False.elim (nat_not_succ_le_zero h)
  | a + 1, b + 1, h => by
    rw [nat_succ_sub_succ]
    exact nat_sub_pos_of_lt (nat_le_of_succ_le_succ h)

theorem nat_sub_le_self (m : Nat) : ∀ (n : Nat), m - n ≤ m
  | 0 => Nat.le.refl
  | n + 1 => nat_le_trans (nat_pred_le (m - n)) (nat_sub_le_self m n)

theorem nat_sub_le_sub_left (k : Nat) : ∀ {a b : Nat}, a ≤ b → k - b ≤ k - a := by
  intro a b hab
  induction k generalizing a b with
  | zero =>
    rw [nat_zero_sub, nat_zero_sub]
    exact Nat.le.refl
  | succ k ih =>
    cases a with
    | zero => exact nat_sub_le_self (Nat.succ k) b
    | succ a =>
      cases b with
      | zero => exact False.elim (nat_not_succ_le_zero hab)
      | succ b =>
        rw [nat_succ_sub_succ, nat_succ_sub_succ]
        exact ih (nat_le_of_succ_le_succ hab)

theorem nat_sub_lt_of_lt_add : ∀ {a b c : Nat}, 0 < c → a < b + c → a - b < c
  | a, 0, c, _, h => by
    rw [nat_zero_add] at h
    exact h
  | 0, b + 1, c, hc, _ => by
    rw [nat_zero_sub]
    exact hc
  | a + 1, b + 1, c, hc, h => by
    rw [nat_succ_sub_succ]
    rw [nat_succ_add] at h
    exact nat_sub_lt_of_lt_add hc (nat_le_of_succ_le_succ h)

theorem nat_le_sub_of_add_le : ∀ {a b c : Nat}, a + b ≤ c → a ≤ c - b
  | a, 0, c, h => h
  | a, b + 1, 0, h => False.elim (nat_not_succ_le_zero h)
  | a, b + 1, c + 1, h => by
    rw [nat_succ_sub_succ]
    exact nat_le_sub_of_add_le (nat_le_of_succ_le_succ h)

theorem nat_mul_zero (a : Nat) : a * 0 = 0 := rfl

theorem nat_zero_mul : ∀ (b : Nat), 0 * b = 0
  | 0 => rfl
  | b + 1 => nat_zero_mul b

theorem nat_mul_succ (a b : Nat) : a * Nat.succ b = a * b + a := rfl

theorem nat_succ_mul (a : Nat) : ∀ (b : Nat), Nat.succ a * b = a * b + b
  | 0 => rfl
  | b + 1 =>
    have ih := nat_succ_mul a b
    have h1 : Nat.succ a * Nat.succ b = (a * b + b) + Nat.succ a := congrArg (fun t => t + Nat.succ a) ih
    have h2 : (a * b + b) + Nat.succ a = Nat.succ ((a * b + b) + a) := rfl
    have h3 : (a * b + b) + a = a * b + (b + a) := nat_add_assoc (a * b) b a
    have h4 : b + a = a + b := nat_add_comm b a
    have h5 : a * b + (a + b) = (a * b + a) + b := (nat_add_assoc (a * b) a b).symm
    Eq.trans h1 (Eq.trans h2 (congrArg Nat.succ (Eq.trans h3 (Eq.trans (congrArg (fun t => a * b + t) h4) h5))))

theorem nat_mul_comm (a : Nat) : ∀ (b : Nat), a * b = b * a
  | 0 => (nat_zero_mul a).symm
  | b + 1 => Eq.trans (congrArg (fun t => t + a) (nat_mul_comm a b)) (nat_succ_mul b a).symm

theorem nat_mul_add (a b : Nat) : ∀ (c : Nat), a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 =>
    Eq.trans (congrArg (fun t => t + a) (nat_mul_add a b c)) (nat_add_assoc (a * b) (a * c) a)

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c :=
  Eq.trans (nat_mul_comm (a + b) c)
    (Eq.trans (nat_mul_add c a b)
      (Eq.trans (congrArg (fun t => t + c * b) (nat_mul_comm c a))
        (congrArg (fun t => a * c + t) (nat_mul_comm c b))))

theorem nat_mul_assoc (a b : Nat) : ∀ (c : Nat), (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    Eq.trans (congrArg (fun t => t + a * b) (nat_mul_assoc a b c)) (nat_mul_add a (b * c) b).symm

theorem nat_mul_le_mul_right {a b : Nat} (h : a ≤ b) : ∀ (k : Nat), a * k ≤ b * k
  | 0 => Nat.le.refl
  | k + 1 => nat_add_le_add (nat_mul_le_mul_right h k) h

theorem nat_mul_le_mul_left (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact nat_le_trans ih (nat_le_add_right _ k)

theorem nat_mul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  nat_le_trans (nat_mul_le_mul_right h1 c) (nat_mul_le_mul_left b h2)

theorem nat_one_mul (n : Nat) : 1 * n = n :=
  Eq.trans (nat_succ_mul 0 n) (Eq.trans (congrArg (fun t => t + n) (nat_zero_mul n)) (nat_zero_add n))

def natMax (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

/-! ### Layer `L0`: Terminal-Relative `Nat`-mV Static Discipline -/

/-- Static-discipline CMOS process corner specification in integer millivolts (`mV`),
    ohms (`Ohm`), and unit nodal capacitance in femtofarads (`fF`).
    All threshold, noise-margin, weak-rail-drop, zero-DC-shoot-through, and
    resistive-divider invariants are carried as explicit pure-`CIC_0` proofs. -/
structure ProcessCornerSpec where
  vdd               : Nat
  vOL               : Nat
  vIL               : Nat
  vIH               : Nat
  vOH               : Nat
  vtn               : Nat
  vtp               : Nat
  rOnPullUp         : Nat
  rOnPullDown       : Nat
  rLeakLoad         : Nat
  cUnitFf           : Nat
  hVOL_lt_vIL       : vOL < vIL
  hVIL_lt_vIH       : vIL < vIH
  hVIH_lt_vOH       : vIH < vOH
  hVOH_le_vdd       : vOH ≤ vdd
  hVtn_pos          : 0 < vtn
  hVtp_pos          : 0 < vtp
  hWeakRailDrop     : vdd - vtn < vOH
  hWeakPmosDrop     : vOL < vtp
  hConductSum       : vtn + vtp < vdd
  hVOL_lt_vtn       : vOL < vtn
  hVOL_add_vtp_lt   : vOL + vtp < vdd
  hVtn_lt_vOH       : vtn < vOH
  hVdd_lt_vOH_vtp   : vdd < vOH + vtp
  hRpu_pos          : 0 < rOnPullUp
  hRpd_pos          : 0 < rOnPullDown
  hRleak_pos        : 0 < rLeakLoad
  hCunit_pos        : 0 < cUnitFf
  hDividerHigh1     : vOH * (rOnPullUp + rLeakLoad) ≤ vdd * rLeakLoad
  hDividerLow1      : vdd * rOnPullDown ≤ vOL * (rOnPullDown + rLeakLoad)

/-- Low-state static noise margin `NM_L = V_IL - V_OL` (mV). -/
def ProcessCornerSpec.nmL (c : ProcessCornerSpec) : Nat := c.vIL - c.vOL

/-- High-state static noise margin `NM_H = V_OH - V_IH` (mV). -/
def ProcessCornerSpec.nmH (c : ProcessCornerSpec) : Nat := c.vOH - c.vIH

theorem nmL_pos (c : ProcessCornerSpec) : 0 < c.nmL :=
  nat_sub_pos_of_lt c.hVOL_lt_vIL

theorem nmH_pos (c : ProcessCornerSpec) : 0 < c.nmH :=
  nat_sub_pos_of_lt c.hVIH_lt_vOH

theorem vdd_sub_vOH_lt_vtp (c : ProcessCornerSpec) : c.vdd - c.vOH < c.vtp :=
  nat_sub_lt_of_lt_add c.hVtp_pos c.hVdd_lt_vOH_vtp

/-- Concrete SKY130A `1.8 V` standard-cell corner witness (`sky130_fd_sc_hd`):
    `Vdd = 1800 mV`, `VOL = 150 mV`, `VIL = 600 mV`, `VIH = 1200 mV`, `VOH = 1650 mV`,
    `Vtn = Vtp = 550 mV` (`1800 - 550 = 1250 < 1650 = VOH`), `cUnit = 1 fF` conservative floor. -/
def sky130Corner : ProcessCornerSpec :=
  { vdd             := 1800
  , vOL             := 150
  , vIL             := 600
  , vIH             := 1200
  , vOH             := 1650
  , vtn             := 550
  , vtp             := 550
  , rOnPullUp       := 2000
  , rOnPullDown     := 1000
  , rLeakLoad       := 1000000
  , cUnitFf         := 1
  , hVOL_lt_vIL     := nat_lt_of_ble_succ_true rfl
  , hVIL_lt_vIH     := nat_lt_of_ble_succ_true rfl
  , hVIH_lt_vOH     := nat_lt_of_ble_succ_true rfl
  , hVOH_le_vdd     := nat_le_of_ble_true 1650 1800 rfl
  , hVtn_pos        := nat_lt_of_ble_succ_true rfl
  , hVtp_pos        := nat_lt_of_ble_succ_true rfl
  , hWeakRailDrop   := nat_lt_of_ble_succ_true rfl
  , hWeakPmosDrop   := nat_lt_of_ble_succ_true rfl
  , hConductSum     := nat_lt_of_ble_succ_true rfl
  , hVOL_lt_vtn     := nat_lt_of_ble_succ_true rfl
  , hVOL_add_vtp_lt := nat_lt_of_ble_succ_true rfl
  , hVtn_lt_vOH     := nat_lt_of_ble_succ_true rfl
  , hVdd_lt_vOH_vtp := nat_lt_of_ble_succ_true rfl
  , hRpu_pos        := nat_lt_of_ble_succ_true rfl
  , hRpd_pos        := nat_lt_of_ble_succ_true rfl
  , hRleak_pos      := nat_lt_of_ble_succ_true rfl
  , hCunit_pos      := nat_lt_of_ble_succ_true rfl
  , hDividerHigh1   := nat_le_of_ble_true _ _ rfl
  , hDividerLow1    := nat_le_of_ble_true _ _ rfl }

/-- Finite-fanout high-output resistive divider bound (`V_DD * R_leak / (F * R_pu + R_leak) >= V_OH`),
    expressed division-free in `Nat`. -/
def fanoutHighSafe (c : ProcessCornerSpec) (fanout : Nat) : Prop :=
  c.vOH * (fanout * c.rOnPullUp + c.rLeakLoad) ≤ c.vdd * c.rLeakLoad

/-- Finite-fanout low-output resistive divider bound (`V_DD * F * R_pd / (F * R_pd + R_leak) <= V_OL`),
    expressed division-free in `Nat`. -/
def fanoutLowSafe (c : ProcessCornerSpec) (fanout : Nat) : Prop :=
  c.vdd * (fanout * c.rOnPullDown) ≤ c.vOL * (fanout * c.rOnPullDown + c.rLeakLoad)

theorem fanoutHighSafe_mono (c : ProcessCornerSpec) {f1 f2 : Nat} (hle : f1 ≤ f2)
    (hsafe : fanoutHighSafe c f2) : fanoutHighSafe c f1 :=
  nat_le_trans
    (nat_mul_le_mul_left c.vOH (nat_add_le_add_right (nat_mul_le_mul_right hle c.rOnPullUp) c.rLeakLoad))
    hsafe

theorem fanoutLowSafe_mono (c : ProcessCornerSpec) {f1 f2 : Nat} (hle : f1 ≤ f2)
    (hsafe : fanoutLowSafe c f2) : fanoutLowSafe c f1 := by
  have hdiff : c.vdd * (f1 * c.rOnPullDown) + c.vOL * (f2 * c.rOnPullDown) ≤
               c.vdd * (f2 * c.rOnPullDown) + c.vOL * (f1 * c.rOnPullDown) := by
    have hvol_le_vdd : c.vOL ≤ c.vdd :=
      nat_le_trans (nat_le_of_succ_le c.hVOL_lt_vIL)
        (nat_le_trans (nat_le_of_succ_le c.hVIL_lt_vIH)
          (nat_le_trans (nat_le_of_succ_le c.hVIH_lt_vOH) c.hVOH_le_vdd))
    -- Direct algebraic check using f2 = f1 + d via induction on hle
    clear hsafe
    induction hle with
    | refl => exact Nat.le.refl
    | @step k _ ih =>
      have hs1 : Nat.succ k * c.rOnPullDown = k * c.rOnPullDown + c.rOnPullDown :=
        nat_succ_mul k c.rOnPullDown
      have h_rhs :
          c.vdd * (Nat.succ k * c.rOnPullDown) + c.vOL * (f1 * c.rOnPullDown) =
          (c.vdd * (k * c.rOnPullDown) + c.vOL * (f1 * c.rOnPullDown)) + c.vdd * c.rOnPullDown := by
        rw [hs1, nat_mul_add, nat_add_assoc, nat_add_comm (c.vdd * c.rOnPullDown), ← nat_add_assoc]
      have h_lhs :
          c.vdd * (f1 * c.rOnPullDown) + c.vOL * (Nat.succ k * c.rOnPullDown) =
          (c.vdd * (f1 * c.rOnPullDown) + c.vOL * (k * c.rOnPullDown)) + c.vOL * c.rOnPullDown := by
        rw [hs1, nat_mul_add, nat_add_assoc]
      rw [h_lhs, h_rhs]
      exact nat_add_le_add ih (nat_mul_le_mul_right hvol_le_vdd c.rOnPullDown)
  have h1 :
      c.vdd * (f1 * c.rOnPullDown) + c.vOL * (f2 * c.rOnPullDown) ≤
      c.vOL * (f2 * c.rOnPullDown + c.rLeakLoad) + c.vOL * (f1 * c.rOnPullDown) :=
    nat_le_trans hdiff (nat_add_le_add_right hsafe _)
  have h2 :
      c.vOL * (f2 * c.rOnPullDown + c.rLeakLoad) + c.vOL * (f1 * c.rOnPullDown) =
      c.vOL * (f1 * c.rOnPullDown + c.rLeakLoad) + c.vOL * (f2 * c.rOnPullDown) := by
    rw [nat_mul_add, nat_mul_add, nat_add_assoc, nat_add_comm (c.vOL * c.rLeakLoad),
        ← nat_add_assoc, nat_add_comm (c.vOL * (f2 * c.rOnPullDown)), nat_add_assoc,
        nat_add_comm (c.vOL * (f2 * c.rOnPullDown)), ← nat_add_assoc]
  have h3 :
      c.vdd * (f1 * c.rOnPullDown) + c.vOL * (f2 * c.rOnPullDown) ≤
      c.vOL * (f1 * c.rOnPullDown + c.rLeakLoad) + c.vOL * (f2 * c.rOnPullDown) :=
    Eq.subst h2 h1
  have cancel_right : ∀ (a b k : Nat), a + k ≤ b + k → a ≤ b := by
    intro a b k
    induction k with
    | zero => exact fun h => h
    | succ k ihk => exact fun h => ihk (nat_le_of_succ_le_succ h)
  exact cancel_right _ _ _ h3

theorem sky130_fanout16_safe :
    fanoutHighSafe sky130Corner 16 ∧ fanoutLowSafe sky130Corner 16 :=
  ⟨nat_le_of_ble_true _ _ rfl, nat_le_of_ble_true _ _ rfl⟩

/-- Four static-discipline millivolt bands partitioning `Nat` node voltages. -/
inductive VoltBand where
  | lowBand
  | forbiddenBand
  | highBand
  | conflictBand

/-- Exact `Nat`-mV static-discipline membership predicate for a `VoltBand`. -/
def inVoltBand (c : ProcessCornerSpec) (v : Nat) (b : VoltBand) : Prop :=
  match b with
  | .lowBand       => v ≤ c.vIL
  | .forbiddenBand => c.vIL < v ∧ v < c.vIH
  | .highBand      => c.vIH ≤ v ∧ v ≤ c.vdd
  | .conflictBand  => c.vdd < v

/-- Restoring logic-0 output discipline (`v <= V_OL`). -/
def isOutputLow (c : ProcessCornerSpec) (v : Nat) : Prop :=
  v ≤ c.vOL

/-- Restoring logic-1 output discipline (`V_OH <= v <= V_DD`). -/
def isOutputHigh (c : ProcessCornerSpec) (v : Nat) : Prop :=
  c.vOH ≤ v ∧ v ≤ c.vdd

/-- Terminal-relative NMOS conduction (`V_G - V_S >= V_tn`, division/subtraction-free in `Nat`). -/
def nmosConducts (c : ProcessCornerSpec) (vGate vSource : Nat) : Prop :=
  vSource + c.vtn ≤ vGate

/-- Terminal-relative PMOS conduction (`V_S - V_G >= |V_tp|`, division/subtraction-free in `Nat`). -/
def pmosConducts (c : ProcessCornerSpec) (vGate vSource : Nat) : Prop :=
  vGate + c.vtp ≤ vSource

theorem outputLow_in_lowBand (c : ProcessCornerSpec) (v : Nat)
    (h : isOutputLow c v) : inVoltBand c v .lowBand :=
  nat_le_trans h (nat_le_of_succ_le c.hVOL_lt_vIL)

theorem outputHigh_in_highBand (c : ProcessCornerSpec) (v : Nat)
    (h : isOutputHigh c v) : inVoltBand c v .highBand :=
  ⟨nat_le_trans (nat_le_of_succ_le c.hVIH_lt_vOH) h.1, h.2⟩

/-- **Zero DC Shoot-Through Theorem (`zero_dc_shoot_through`)**:
    On any valid restoring output voltage (`isOutputLow` or `isOutputHigh`), the complementary
    inverter pair (NMOS source at `0`, PMOS source at `V_DD`) has strictly ONE transistor ON
    and strictly ONE transistor OFF — zero static VDD-to-GND crowbar current. -/
theorem zero_dc_shoot_through (c : ProcessCornerSpec) (vIn : Nat) :
    (isOutputLow c vIn → ¬ nmosConducts c vIn 0 ∧ pmosConducts c vIn c.vdd) ∧
    (isOutputHigh c vIn → nmosConducts c vIn 0 ∧ ¬ pmosConducts c vIn c.vdd) := by
  refine ⟨?_, ?_⟩
  · intro hLow
    refine ⟨?_, ?_⟩
    · intro hN
      unfold nmosConducts at hN
      rw [nat_zero_add] at hN
      exact nat_not_lt_of_le (nat_le_trans hN hLow) c.hVOL_lt_vtn
    · exact nat_le_trans (nat_add_le_add_right hLow c.vtp) (nat_le_of_succ_le c.hVOL_add_vtp_lt)
  · intro hHigh
    refine ⟨?_, ?_⟩
    · unfold nmosConducts
      rw [nat_zero_add]
      exact nat_le_trans (nat_le_of_succ_le c.hVtn_lt_vOH) hHigh.1
    · intro hP
      have h1 : c.vOH + c.vtp ≤ c.vdd := nat_le_trans (nat_add_le_add_right hHigh.1 c.vtp) hP
      exact nat_not_lt_of_le h1 c.hVdd_lt_vOH_vtp

/-- Deterministic `Nat`-mV band classifier using pure structural `Nat.ble`. -/
def classifyVolt (c : ProcessCornerSpec) (v : Nat) : VoltBand :=
  match Nat.ble v c.vIL with
  | true => .lowBand
  | false =>
    match Nat.ble c.vIH v with
    | true =>
      match Nat.ble v c.vdd with
      | true => .highBand
      | false => .conflictBand
    | false => .forbiddenBand

theorem classifyVolt_sound (c : ProcessCornerSpec) (v : Nat) :
    inVoltBand c v (classifyVolt c v) := by
  unfold classifyVolt
  cases h1 : Nat.ble v c.vIL
  · cases h2 : Nat.ble c.vIH v
    · exact ⟨nat_lt_of_ble_false v c.vIL h1, nat_lt_of_ble_false c.vIH v h2⟩
    · cases h3 : Nat.ble v c.vdd
      · exact nat_lt_of_ble_false v c.vdd h3
      · exact ⟨nat_le_of_ble_true c.vIH v h2, nat_le_of_ble_true v c.vdd h3⟩
  · exact nat_le_of_ble_true v c.vIL h1

theorem classifyVolt_eq_of_inVoltBand (c : ProcessCornerSpec) (v : Nat) (b : VoltBand)
    (h : inVoltBand c v b) : classifyVolt c v = b := by
  unfold classifyVolt
  cases b with
  | lowBand =>
    rw [nat_ble_true_of_le v c.vIL h]
  | forbiddenBand =>
    rw [nat_ble_false_of_lt v c.vIL h.1, nat_ble_false_of_lt c.vIH v h.2]
  | highBand =>
    have hgt : c.vIL < v := nat_lt_of_lt_of_le c.hVIL_lt_vIH h.1
    rw [nat_ble_false_of_lt v c.vIL hgt, nat_ble_true_of_le c.vIH v h.1,
        nat_ble_true_of_le v c.vdd h.2]
  | conflictBand =>
    have hIH_le_vdd : c.vIH ≤ c.vdd := nat_le_trans (nat_le_of_succ_le c.hVIH_lt_vOH) c.hVOH_le_vdd
    have hIL_lt_vdd : c.vIL < c.vdd := nat_lt_of_lt_of_le c.hVIL_lt_vIH hIH_le_vdd
    have hIL_lt_v : c.vIL < v := nat_lt_trans hIL_lt_vdd h
    have hIH_le_v : c.vIH ≤ v := nat_le_trans hIH_le_vdd (nat_le_of_succ_le h)
    rw [nat_ble_false_of_lt v c.vIL hIL_lt_v, nat_ble_true_of_le c.vIH v hIH_le_v,
        nat_ble_false_of_lt v c.vdd h]

/-! ### Layer `L0.5`: 4-Valued Contention/Metastability Switch Lattice (`SwitchVal4`) -/

/-- Four-valued CMOS switch lattice separating valid logic rails (`low0`, `high1`),
    metastable / Hi-Z indeterminate states (`metaX`), and VDD-to-GND crowbar shorts (`shortConflict`). -/
inductive SwitchVal4 where
  | low0
  | high1
  | metaX
  | shortConflict

/-- Scott/Belnap information order on `SwitchVal4`:
    `metaX` (bottom: indeterminate/Hi-Z) `≤` `{low0, high1}` (definite rails) `≤` `shortConflict` (top: crowbar). -/
def le4 (a b : SwitchVal4) : Prop :=
  match a with
  | .metaX => True
  | .low0 =>
    match b with
    | .low0 => True
    | .shortConflict => True
    | .high1 => False
    | .metaX => False
  | .high1 =>
    match b with
    | .high1 => True
    | .shortConflict => True
    | .low0 => False
    | .metaX => False
  | .shortConflict =>
    match b with
    | .shortConflict => True
    | .low0 => False
    | .high1 => False
    | .metaX => False

theorem le4_refl (a : SwitchVal4) : le4 a a := by
  cases a <;> trivial

theorem le4_antisymm (a b : SwitchVal4) (h1 : le4 a b) (h2 : le4 b a) : a = b := by
  cases a <;> cases b <;> first | rfl | exact False.elim h1 | exact False.elim h2

theorem le4_trans (a b c : SwitchVal4) (h1 : le4 a b) (h2 : le4 b c) : le4 a c := by
  cases a <;> cases b <;> cases c <;> first | trivial | exact False.elim h1 | exact False.elim h2

/-- Monotone 4-valued switch-node resolution (`join4`):
    - `low0` + `high1` = `shortConflict` (bus contention)
    - any `shortConflict` propagates `shortConflict`
    - `metaX` + valid (`low0`/`high1`) = `metaX` (uncertainty preserved unless shorted)
    Pure nested single-scrutinee constructor `match`es with zero wildcards. -/
def join4 (a b : SwitchVal4) : SwitchVal4 :=
  match a with
  | .low0 =>
    match b with
    | .low0 => .low0
    | .high1 => .shortConflict
    | .metaX => .metaX
    | .shortConflict => .shortConflict
  | .high1 =>
    match b with
    | .low0 => .shortConflict
    | .high1 => .high1
    | .metaX => .metaX
    | .shortConflict => .shortConflict
  | .metaX =>
    match b with
    | .low0 => .metaX
    | .high1 => .metaX
    | .metaX => .metaX
    | .shortConflict => .shortConflict
  | .shortConflict =>
    match b with
    | .low0 => .shortConflict
    | .high1 => .shortConflict
    | .metaX => .shortConflict
    | .shortConflict => .shortConflict

theorem join4_comm (a b : SwitchVal4) : join4 a b = join4 b a := by
  cases a <;> cases b <;> rfl

theorem join4_idem (a : SwitchVal4) : join4 a a = a := by
  cases a <;> rfl

theorem join4_mono {a1 a2 b1 b2 : SwitchVal4} (ha : le4 a1 a2) (hb : le4 b1 b2) :
    le4 (join4 a1 b1) (join4 a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    first | trivial | exact False.elim ha | exact False.elim hb

/-- Four-valued MOSFET channel conductance (`condUnk ≤ condOff, condOn ≤ condConflict`). -/
inductive Cond4 where
  | condOff
  | condOn
  | condUnk
  | condConflict

def leCond (a b : Cond4) : Prop :=
  match a with
  | .condUnk => True
  | .condOff =>
    match b with
    | .condOff => True
    | .condConflict => True
    | .condOn => False
    | .condUnk => False
  | .condOn =>
    match b with
    | .condOn => True
    | .condConflict => True
    | .condOff => False
    | .condUnk => False
  | .condConflict =>
    match b with
    | .condConflict => True
    | .condOff => False
    | .condOn => False
    | .condUnk => False

/-- PMOS gate conductance evaluator (active-low: `low0 -> condOn`, `high1 -> condOff`). -/
def evalPmos (gate : SwitchVal4) : Cond4 :=
  match gate with
  | .low0 => .condOn
  | .high1 => .condOff
  | .metaX => .condUnk
  | .shortConflict => .condConflict

/-- NMOS gate conductance evaluator (active-high: `high1 -> condOn`, `low0 -> condOff`). -/
def evalNmos (gate : SwitchVal4) : Cond4 :=
  match gate with
  | .low0 => .condOff
  | .high1 => .condOn
  | .metaX => .condUnk
  | .shortConflict => .condConflict

/-- Series transistor network conductance (`a` in series with `b`). -/
def seriesCond (a b : Cond4) : Cond4 :=
  match a with
  | .condOff =>
    match b with
    | .condOff => .condOff
    | .condOn => .condOff
    | .condUnk => .condOff
    | .condConflict => .condConflict
  | .condOn =>
    match b with
    | .condOff => .condOff
    | .condOn => .condOn
    | .condUnk => .condUnk
    | .condConflict => .condConflict
  | .condUnk =>
    match b with
    | .condOff => .condOff
    | .condOn => .condUnk
    | .condUnk => .condUnk
    | .condConflict => .condConflict
  | .condConflict =>
    match b with
    | .condOff => .condConflict
    | .condOn => .condConflict
    | .condUnk => .condConflict
    | .condConflict => .condConflict

/-- Parallel transistor network conductance (`a` in parallel with `b`). -/
def parallelCond (a b : Cond4) : Cond4 :=
  match a with
  | .condOff =>
    match b with
    | .condOff => .condOff
    | .condOn => .condOn
    | .condUnk => .condUnk
    | .condConflict => .condConflict
  | .condOn =>
    match b with
    | .condOff => .condOn
    | .condOn => .condOn
    | .condUnk => .condOn
    | .condConflict => .condConflict
  | .condUnk =>
    match b with
    | .condOff => .condUnk
    | .condOn => .condOn
    | .condUnk => .condUnk
    | .condConflict => .condConflict
  | .condConflict =>
    match b with
    | .condOff => .condConflict
    | .condOn => .condConflict
    | .condUnk => .condConflict
    | .condConflict => .condConflict

/-- Complementary CMOS output-node evaluator driven by PMOS pull-up network `pullUp`
    and NMOS pull-down network `pullDown`:
    - `(condOn, condOff) => high1`, `(condOff, condOn) => low0`
    - `(condOn, condOn) => shortConflict` (crowbar shoot-through)
    - `(condOff, condOff) => metaX` (floating High-Z node) -/
def evalCmosPull (pullUp pullDown : Cond4) : SwitchVal4 :=
  match pullUp with
  | .condOn =>
    match pullDown with
    | .condOff => .high1
    | .condOn => .shortConflict
    | .condUnk => .metaX
    | .condConflict => .shortConflict
  | .condOff =>
    match pullDown with
    | .condOff => .metaX
    | .condOn => .low0
    | .condUnk => .metaX
    | .condConflict => .shortConflict
  | .condUnk =>
    match pullDown with
    | .condOff => .metaX
    | .condOn => .metaX
    | .condUnk => .metaX
    | .condConflict => .shortConflict
  | .condConflict =>
    match pullDown with
    | .condOff => .shortConflict
    | .condOn => .shortConflict
    | .condUnk => .shortConflict
    | .condConflict => .shortConflict

theorem evalPmos_mono {a b : SwitchVal4} (h : le4 a b) : leCond (evalPmos a) (evalPmos b) := by
  cases a <;> cases b <;> first | trivial | exact False.elim h

theorem evalNmos_mono {a b : SwitchVal4} (h : le4 a b) : leCond (evalNmos a) (evalNmos b) := by
  cases a <;> cases b <;> first | trivial | exact False.elim h

theorem seriesCond_mono {a1 a2 b1 b2 : Cond4} (ha : leCond a1 a2) (hb : leCond b1 b2) :
    leCond (seriesCond a1 b1) (seriesCond a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    first | trivial | exact False.elim ha | exact False.elim hb

theorem parallelCond_mono {a1 a2 b1 b2 : Cond4} (ha : leCond a1 a2) (hb : leCond b1 b2) :
    leCond (parallelCond a1 b1) (parallelCond a2 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    first | trivial | exact False.elim ha | exact False.elim hb

theorem evalCmosPull_mono {u1 u2 d1 d2 : Cond4} (hu : leCond u1 u2) (hd : leCond d1 d2) :
    le4 (evalCmosPull u1 d1) (evalCmosPull u2 d2) := by
  cases u1 <;> cases u2 <;> cases d1 <;> cases d2 <;>
    first | trivial | exact False.elim hu | exact False.elim hd

/-- Map `L0` millivolt band into `L0.5` `SwitchVal4`. -/
def voltBandToSwitch4 (b : VoltBand) : SwitchVal4 :=
  match b with
  | .lowBand => .low0
  | .forbiddenBand => .metaX
  | .highBand => .high1
  | .conflictBand => .shortConflict

/-- **L0 -> L0.5 Soundness Theorem (`l0_to_l05_sound`)**:
    Links physical `Nat`-mV static-discipline voltages to `SwitchVal4`, and restoring output levels
    also to terminal-relative MOSFET conduction (`pmosConducts`/`nmosConducts`):
    1. Restoring output-low (`v <= V_OL`) classifies to `.low0` with PMOS ON and NMOS strictly OFF.
    2. Restoring output-high (`V_OH <= v <= V_DD`) classifies to `.high1` with NMOS ON and PMOS strictly OFF.
    3. Any voltage in the forbidden band (`V_IL < v < V_IH`) classifies to `.metaX`.
    4. Any over-rail conflict voltage (`V_DD < v`) classifies to `.shortConflict`.
    The theorem does not mention `evalPmos`/`evalNmos`. Inside the input bands these can differ from the
    voltage model: at 580 mV in `sky130Corner` (low band) `evalNmos` says off, `nmosConducts` says on. -/
theorem l0_to_l05_sound (c : ProcessCornerSpec) (v : Nat) :
    (isOutputLow c v →
      voltBandToSwitch4 (classifyVolt c v) = .low0 ∧
      pmosConducts c v c.vdd ∧ ¬ nmosConducts c v 0) ∧
    (isOutputHigh c v →
      voltBandToSwitch4 (classifyVolt c v) = .high1 ∧
      nmosConducts c v 0 ∧ ¬ pmosConducts c v c.vdd) ∧
    (inVoltBand c v .forbiddenBand →
      voltBandToSwitch4 (classifyVolt c v) = .metaX) ∧
    (inVoltBand c v .conflictBand →
      voltBandToSwitch4 (classifyVolt c v) = .shortConflict) := by
  have hz := zero_dc_shoot_through c v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hLow
    have hb : classifyVolt c v = .lowBand :=
      classifyVolt_eq_of_inVoltBand c v .lowBand (outputLow_in_lowBand c v hLow)
    have hdc := hz.1 hLow
    exact ⟨congrArg voltBandToSwitch4 hb, hdc.2, hdc.1⟩
  · intro hHigh
    have hb : classifyVolt c v = .highBand :=
      classifyVolt_eq_of_inVoltBand c v .highBand (outputHigh_in_highBand c v hHigh)
    have hdc := hz.2 hHigh
    exact ⟨congrArg voltBandToSwitch4 hb, hdc.1, hdc.2⟩
  · intro hForb
    exact congrArg voltBandToSwitch4 (classifyVolt_eq_of_inVoltBand c v .forbiddenBand hForb)
  · intro hConf
    exact congrArg voltBandToSwitch4 (classifyVolt_eq_of_inVoltBand c v .conflictBand hConf)

/-! ### Layer `L1`: Restoring Standard Cells, Buridan's No-Go, Dual-Phase `DFF` & Switching Energy -/

/-- Embed deterministic `Bool` into valid `SwitchVal4` rails. -/
def ofBool (b : Bool) : SwitchVal4 :=
  match b with
  | false => .low0
  | true => .high1

/-- Complementary 2-transistor CMOS inverter (`INV`). -/
def cmosInv (a : SwitchVal4) : SwitchVal4 :=
  evalCmosPull (evalPmos a) (evalNmos a)

/-- Complementary 4-transistor CMOS 2-input NAND (`NAND2`: parallel PMOS pull-up, series NMOS pull-down). -/
def cmosNand2 (a b : SwitchVal4) : SwitchVal4 :=
  evalCmosPull (parallelCond (evalPmos a) (evalPmos b)) (seriesCond (evalNmos a) (evalNmos b))

/-- Complementary 4-transistor CMOS 2-input NOR (`NOR2`: series PMOS pull-up, parallel NMOS pull-down). -/
def cmosNor2 (a b : SwitchVal4) : SwitchVal4 :=
  evalCmosPull (seriesCond (evalPmos a) (evalPmos b)) (parallelCond (evalNmos a) (evalNmos b))

/-- Complementary 6-transistor restoring CMOS AND (`INV(NAND2(a, b))`). -/
def cmosAnd2 (a b : SwitchVal4) : SwitchVal4 :=
  cmosInv (cmosNand2 a b)

/-- Complementary 6-transistor restoring CMOS OR (`INV(NOR2(a, b))`). -/
def cmosOr2 (a b : SwitchVal4) : SwitchVal4 :=
  cmosInv (cmosNor2 a b)

/-- Complementary restoring CMOS XOR (`NAND2(NAND2(a, INV b), NAND2(INV a, b))`). -/
def cmosXor2 (a b : SwitchVal4) : SwitchVal4 :=
  cmosNand2 (cmosNand2 a (cmosInv b)) (cmosNand2 (cmosInv a) b)

/-- Complementary 14-transistor restoring CMOS 2-to-1 MUX (`NAND2(NAND2(sel, t), NAND2(INV sel, f))`). -/
def cmosMux2 (sel tVal fVal : SwitchVal4) : SwitchVal4 :=
  cmosNand2 (cmosNand2 sel tVal) (cmosNand2 (cmosInv sel) fVal)

theorem cmosInv_mono {a1 a2 : SwitchVal4} (ha : le4 a1 a2) : le4 (cmosInv a1) (cmosInv a2) :=
  evalCmosPull_mono (evalPmos_mono ha) (evalNmos_mono ha)

theorem cmosNand2_mono {a1 a2 b1 b2 : SwitchVal4} (ha : le4 a1 a2) (hb : le4 b1 b2) :
    le4 (cmosNand2 a1 b1) (cmosNand2 a2 b2) :=
  evalCmosPull_mono
    (parallelCond_mono (evalPmos_mono ha) (evalPmos_mono hb))
    (seriesCond_mono (evalNmos_mono ha) (evalNmos_mono hb))

theorem cmosNor2_mono {a1 a2 b1 b2 : SwitchVal4} (ha : le4 a1 a2) (hb : le4 b1 b2) :
    le4 (cmosNor2 a1 b1) (cmosNor2 a2 b2) :=
  evalCmosPull_mono
    (seriesCond_mono (evalPmos_mono ha) (evalPmos_mono hb))
    (parallelCond_mono (evalNmos_mono ha) (evalNmos_mono hb))

theorem cmosMux2_mono {s1 s2 t1 t2 f1 f2 : SwitchVal4}
    (hs : le4 s1 s2) (ht : le4 t1 t2) (hf : le4 f1 f2) :
    le4 (cmosMux2 s1 t1 f1) (cmosMux2 s2 t2 f2) :=
  cmosNand2_mono (cmosNand2_mono hs ht) (cmosNand2_mono (cmosInv_mono hs) hf)

theorem cmosInv_restores (a : Bool) :
    cmosInv (ofBool a) = ofBool (!a) ∧ cmosInv (ofBool a) ≠ .shortConflict := by
  cases a <;> exact ⟨rfl, fun h => SwitchVal4.noConfusion h⟩

theorem cmosNand2_restores (a b : Bool) :
    cmosNand2 (ofBool a) (ofBool b) = ofBool (!(a && b)) ∧
    cmosNand2 (ofBool a) (ofBool b) ≠ .shortConflict := by
  cases a <;> cases b <;> exact ⟨rfl, fun h => SwitchVal4.noConfusion h⟩

theorem cmosNor2_restores (a b : Bool) :
    cmosNor2 (ofBool a) (ofBool b) = ofBool (!(a || b)) ∧
    cmosNor2 (ofBool a) (ofBool b) ≠ .shortConflict := by
  cases a <;> cases b <;> exact ⟨rfl, fun h => SwitchVal4.noConfusion h⟩

theorem cmosAnd2_restores (a b : Bool) :
    cmosAnd2 (ofBool a) (ofBool b) = ofBool (a && b) ∧
    cmosAnd2 (ofBool a) (ofBool b) ≠ .shortConflict := by
  cases a <;> cases b <;> exact ⟨rfl, fun h => SwitchVal4.noConfusion h⟩

theorem cmosOr2_restores (a b : Bool) :
    cmosOr2 (ofBool a) (ofBool b) = ofBool (a || b) ∧
    cmosOr2 (ofBool a) (ofBool b) ≠ .shortConflict := by
  cases a <;> cases b <;> exact ⟨rfl, fun h => SwitchVal4.noConfusion h⟩

theorem cmosXor2_restores (a b : Bool) :
    cmosXor2 (ofBool a) (ofBool b) = ofBool (xor a b) ∧
    cmosXor2 (ofBool a) (ofBool b) ≠ .shortConflict := by
  cases a <;> cases b <;> exact ⟨rfl, fun h => SwitchVal4.noConfusion h⟩

theorem cmosMux2_restores (s t f : Bool) :
    cmosMux2 (ofBool s) (ofBool t) (ofBool f) =
      ofBool (match s with | true => t | false => f) ∧
    cmosMux2 (ofBool s) (ofBool t) (ofBool f) ≠ .shortConflict := by
  cases s <;> cases t <;> cases f <;> exact ⟨rfl, fun h => SwitchVal4.noConfusion h⟩

/-- Finite acyclic combinational CMOS gate network over restoring primitives `INV`, `NAND2`,
    `NOR2`, `MUX2` of arbitrary depth `d`. -/
inductive GateNet where
  | wire  (idx : Nat)
  | inv   (a : GateNet)
  | nand2 (a b : GateNet)
  | nor2  (a b : GateNet)
  | mux2  (sel tVal fVal : GateNet)

/-- Combinational logic depth of a `GateNet`. -/
def GateNet.depth : GateNet → Nat
  | .wire _     => 0
  | .inv a      => a.depth + 1
  | .nand2 a b  => natMax a.depth b.depth + 1
  | .nor2 a b   => natMax a.depth b.depth + 1
  | .mux2 s t f => natMax s.depth (natMax t.depth f.depth) + 1

/-- Switch-level CMOS evaluation of an arbitrary acyclic `GateNet`. -/
def evalNet (net : GateNet) (env : Nat → SwitchVal4) : SwitchVal4 :=
  match net with
  | .wire idx   => env idx
  | .inv a      => cmosInv (evalNet a env)
  | .nand2 a b  => cmosNand2 (evalNet a env) (evalNet b env)
  | .nor2 a b   => cmosNor2 (evalNet a env) (evalNet b env)
  | .mux2 s t f => cmosMux2 (evalNet s env) (evalNet t env) (evalNet f env)

theorem evalNet_mono (net : GateNet) (env1 env2 : Nat → SwitchVal4)
    (h : ∀ i, le4 (env1 i) (env2 i)) :
    le4 (evalNet net env1) (evalNet net env2) := by
  induction net with
  | wire idx => exact h idx
  | inv a iha => exact cmosInv_mono iha
  | nand2 a b iha ihb => exact cmosNand2_mono iha ihb
  | nor2 a b iha ihb => exact cmosNor2_mono iha ihb
  | mux2 s t f ihs iht ihf => exact cmosMux2_mono ihs iht ihf

theorem evalNet_all_metaX (net : GateNet) :
    evalNet net (fun _ => .metaX) = .metaX := by
  induction net with
  | wire _ => rfl
  | inv a iha =>
    change cmosInv (evalNet a (fun _ => .metaX)) = .metaX
    rw [iha]; rfl
  | nand2 a b iha ihb =>
    change cmosNand2 (evalNet a (fun _ => .metaX)) (evalNet b (fun _ => .metaX)) = .metaX
    rw [iha, ihb]; rfl
  | nor2 a b iha ihb =>
    change cmosNor2 (evalNet a (fun _ => .metaX)) (evalNet b (fun _ => .metaX)) = .metaX
    rw [iha, ihb]; rfl
  | mux2 s t f ihs iht ihf =>
    change cmosMux2 (evalNet s (fun _ => .metaX)) (evalNet t (fun _ => .metaX))
             (evalNet f (fun _ => .metaX)) = .metaX
    rw [ihs, iht, ihf]; rfl

/-- **Buridan's Metastability No-Go Theorem (`buridan_metastable_no_go`)**:
    Constructive `CIC_0` proof that NO finite acyclic complementary CMOS gate circuit
    (`GateNet`) of arbitrary depth can deterministically resolve all-metastable inputs into
    a valid logic rail (`low0` or `high1`). -/
theorem buridan_metastable_no_go (net : GateNet) :
    evalNet net (fun _ => .metaX) = .metaX ∧
    evalNet net (fun _ => .metaX) ≠ .low0 ∧
    evalNet net (fun _ => .metaX) ≠ .high1 := by
  have hm := evalNet_all_metaX net
  refine ⟨hm, ?_, ?_⟩
  · intro h0
    exact SwitchVal4.noConfusion (Eq.trans hm.symm h0)
  · intro h1
    exact SwitchVal4.noConfusion (Eq.trans hm.symm h1)

/-! #### Dual-Phase Non-Overlapping Master-Slave `DFF` -/

/-- Dual-phase master-slave D flip-flop internal latch state. -/
structure DffState where
  master : SwitchVal4
  slave  : SwitchVal4

/-- Static timing & two-phase clock non-overlap contract for a master-slave DFF (picoseconds). -/
structure DffTiming where
  tSetup          : Nat
  tHold           : Nat
  dataToClkMargin : Nat
  clkToDataMargin : Nat
  clkOverlap      : Nat

/-- Concrete healthy SKY130 non-overlapping two-phase DFF timing witness (`clkOverlap = 0`,
    `tSetup = 80 <= 200`, `tHold = 40 <= 200`). -/
def sky130DffTiming : DffTiming :=
  { tSetup := 80, tHold := 40, dataToClkMargin := 200, clkToDataMargin := 200, clkOverlap := 0 }

/-- Two-phase clock switch-network contention node grounded in `L0.5`:
    when `clkOverlap > 0`, both the `phi1` master pass driver and the `phi2` slave feedback
    keeper conduct simultaneously (`condOn` vs `condOn`), driving the shared latch node via
    `evalCmosPull .condOn .condOn = .shortConflict`. -/
def dffOverlapContentionNode (clkOverlap : Nat) : SwitchVal4 :=
  match clkOverlap with
  | 0 => .low0
  | Nat.succ _ =>
    let phi1MasterDriver : Cond4 := .condOn
    let phi2FeedbackKeeper : Cond4 := .condOn
    evalCmosPull phi1MasterDriver phi2FeedbackKeeper

theorem dffOverlapContentionNode_of_pos (k : Nat) (hk : 0 < k) :
    dffOverlapContentionNode k = evalCmosPull .condOn .condOn ∧
    dffOverlapContentionNode k = .shortConflict := by
  cases k with
  | zero => exact False.elim (nat_not_succ_le_zero hk)
  | succ _ => exact ⟨rfl, rfl⟩

/-- Dual-phase master-slave DFF clock-edge transition:
    - Any two-phase clock overlap (`clkOverlap > 0`) activates simultaneous `phi1` master
      driver and `phi2` feedback keeper contention through `L0.5` `evalCmosPull .condOn .condOn`
      (`shortConflict`).
    - Any setup violation (`dataToClkMargin < tSetup`) or hold violation
      (`clkToDataMargin < tHold`) drives both latches into `metaX`.
    - Under clean non-overlapping timing (`clkOverlap = 0`, setup & hold satisfied), the
      master-slave restoring inverter loops cleanly capture `dIn`. -/
def stepMasterSlaveDff (timing : DffTiming) (_st : DffState) (dIn : SwitchVal4) : DffState :=
  match timing.clkOverlap with
  | Nat.succ k =>
    let contention := dffOverlapContentionNode (Nat.succ k)
    { master := contention, slave := contention }
  | 0 =>
    match Nat.ble timing.tSetup timing.dataToClkMargin with
    | false => { master := .metaX, slave := .metaX }
    | true =>
      match Nat.ble timing.tHold timing.clkToDataMargin with
      | false => { master := .metaX, slave := .metaX }
      | true =>
        let m := cmosInv (cmosInv dIn)
        let s := cmosInv (cmosInv m)
        { master := m, slave := s }

theorem cmosInv_inv_eq (v : SwitchVal4) : cmosInv (cmosInv v) = v := by
  cases v <;> rfl

theorem stepMasterSlaveDff_valid (timing : DffTiming) (st : DffState) (dIn : SwitchVal4)
    (hNoOverlap : timing.clkOverlap = 0)
    (hSetup : timing.tSetup ≤ timing.dataToClkMargin)
    (hHold : timing.tHold ≤ timing.clkToDataMargin) :
    stepMasterSlaveDff timing st dIn = { master := dIn, slave := dIn } := by
  unfold stepMasterSlaveDff
  rw [hNoOverlap, nat_ble_true_of_le timing.tSetup timing.dataToClkMargin hSetup,
      nat_ble_true_of_le timing.tHold timing.clkToDataMargin hHold]
  dsimp only
  rw [cmosInv_inv_eq, cmosInv_inv_eq]

/-- Healthy SKY130 non-overlapping DFF timing cleanly latches any deterministic boolean rail. -/
theorem sky130DffTiming_latches_clean (st : DffState) (b : Bool) :
    stepMasterSlaveDff sky130DffTiming st (ofBool b) = { master := ofBool b, slave := ofBool b } :=
  stepMasterSlaveDff_valid sky130DffTiming st (ofBool b) rfl
    (nat_le_of_ble_true _ _ rfl) (nat_le_of_ble_true _ _ rfl)

theorem stepMasterSlaveDff_overlap_conflict (timing : DffTiming) (st : DffState) (dIn : SwitchVal4)
    (hOverlap : 0 < timing.clkOverlap) :
    (stepMasterSlaveDff timing st dIn).master = .shortConflict ∧
    (stepMasterSlaveDff timing st dIn).slave = .shortConflict := by
  unfold stepMasterSlaveDff
  cases h : timing.clkOverlap with
  | zero =>
    have h0 : 0 < 0 := Eq.subst h hOverlap
    exact False.elim (nat_not_succ_le_zero h0)
  | succ k => exact ⟨rfl, rfl⟩

theorem stepMasterSlaveDff_setup_violation (timing : DffTiming) (st : DffState) (dIn : SwitchVal4)
    (hNoOverlap : timing.clkOverlap = 0)
    (hBadSetup : timing.dataToClkMargin < timing.tSetup) :
    (stepMasterSlaveDff timing st dIn).master = .metaX ∧
    (stepMasterSlaveDff timing st dIn).slave = .metaX := by
  unfold stepMasterSlaveDff
  rw [hNoOverlap, nat_ble_false_of_lt timing.tSetup timing.dataToClkMargin hBadSetup]
  exact ⟨rfl, rfl⟩

theorem stepMasterSlaveDff_hold_violation (timing : DffTiming) (st : DffState) (dIn : SwitchVal4)
    (hNoOverlap : timing.clkOverlap = 0)
    (hSetup : timing.tSetup ≤ timing.dataToClkMargin)
    (hBadHold : timing.clkToDataMargin < timing.tHold) :
    (stepMasterSlaveDff timing st dIn).master = .metaX ∧
    (stepMasterSlaveDff timing st dIn).slave = .metaX := by
  unfold stepMasterSlaveDff
  rw [hNoOverlap, nat_ble_true_of_le timing.tSetup timing.dataToClkMargin hSetup,
      nat_ble_false_of_lt timing.tHold timing.clkToDataMargin hBadHold]
  exact ⟨rfl, rfl⟩

/-! #### Nodal Capacitance Switching Counter & Thermodynamic CMOS-over-Landauer Floor -/

/-- Single-bit CMOS dynamic switching indicator (`0 -> 1` or `1 -> 0` yields `1`; idle yields `0`). -/
def bitToggle4 (old new : SwitchVal4) : Nat :=
  match old with
  | .low0 =>
    match new with
    | .high1 => 1
    | .low0 => 0
    | .metaX => 0
    | .shortConflict => 0
  | .high1 =>
    match new with
    | .low0 => 1
    | .high1 => 0
    | .metaX => 0
    | .shortConflict => 0
  | .metaX => 0
  | .shortConflict => 0

/-- Single-bit irreversible `1 -> 0` erasure indicator (`high1 -> low0` yields `1`). -/
def bitErasure4 (old new : SwitchVal4) : Nat :=
  match old with
  | .high1 =>
    match new with
    | .low0 => 1
    | .high1 => 0
    | .metaX => 0
    | .shortConflict => 0
  | .low0 => 0
  | .metaX => 0
  | .shortConflict => 0

theorem bitErasure4_le_bitToggle4 (old new : SwitchVal4) :
    bitErasure4 old new ≤ bitToggle4 old new := by
  cases old <;> cases new <;> exact nat_le_of_ble_true _ _ rfl

/-- Twice the CMOS dynamic switching energy (`2 * E_CMOS = toggles * C_unit * V_DD^2`) in
    zeptoJoules (`1 fF * (1 mV)^2 = 10^-21 J = 1 zJ`). -/
def cmosToggleEnergy (c : ProcessCornerSpec) (toggles : Nat) : Nat :=
  toggles * (c.cUnitFf * c.vdd * c.vdd)

/-- Conservative integer upper bound on `k_B * T * ln 2` at `T = 300 K` in zeptoJoules:
    `k_B * 300 K * ln 2 ≈ 2.871 zJ < 3 zJ`. -/
def landauerFloorUnit : Nat := 3

/-- **Thermodynamic CMOS-over-Landauer Switching-Floor Theorem (`cmos_over_landauer_switching_floor`)**:
    For any `n`-bit register erasure trace where `bitErasures ≤ bitToggles` and per-flip CMOS
    switching energy dominates Landauer's floor (`2 * eLandauer ≤ cUnit * vdd * vdd`),
    total irreversible Landauer dissipation is bounded above by total CMOS nodal switching energy:
    `2 * bitErasures * eLandauer ≤ bitToggles * (cUnit * vdd * vdd)`. -/
theorem cmos_over_landauer_switching_floor
    (bitErasures bitToggles cUnit vdd eLandauer : Nat)
    (hErase : bitErasures ≤ bitToggles)
    (hFloor : 2 * eLandauer ≤ cUnit * vdd * vdd) :
    2 * bitErasures * eLandauer ≤ bitToggles * (cUnit * vdd * vdd) := by
  have hReassoc : 2 * bitErasures * eLandauer = bitErasures * (2 * eLandauer) := by
    rw [nat_mul_comm 2 bitErasures, nat_mul_assoc]
  rw [hReassoc]
  exact nat_mul_le_mul hErase hFloor

/-- Concrete SKY130 `300 K` witness: even at conservative `1 fF` nodal capacitance and
    `landauerFloorUnit = 3 zJ > 2.871 zJ`, each `1.8 V` CMOS flip dissipates
    `1,620,000 zJ > 500,000 * (k_B * 300 K * ln 2)`. -/
theorem sky130_300k_exceeds_500k_landauer :
    500000 * (2 * landauerFloorUnit) <
      sky130Corner.cUnitFf * sky130Corner.vdd * sky130Corner.vdd :=
  nat_lt_of_ble_succ_true rfl

theorem sky130_300k_flip_exceeds_landauer :
    2 * landauerFloorUnit ≤ sky130Corner.cUnitFf * sky130Corner.vdd * sky130Corner.vdd :=
  nat_le_of_ble_true _ _ rfl

/-- Structurally recursive finite sum over `Fin n` in pure `CIC_0`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | k + 1, f =>
    sumFin k (fun i => f ⟨i.val, Nat.le.step i.isLt⟩) + f ⟨k, Nat.le.refl⟩

theorem sumFin_mono : ∀ (n : Nat) (f g : Fin n → Nat),
    (∀ i : Fin n, f i ≤ g i) → sumFin n f ≤ sumFin n g
  | 0, _, _, _ => Nat.le.refl
  | k + 1, f, g, hle =>
    nat_add_le_add
      (sumFin_mono k (fun i => f ⟨i.val, Nat.le.step i.isLt⟩)
                     (fun i => g ⟨i.val, Nat.le.step i.isLt⟩)
                     (fun i => hle ⟨i.val, Nat.le.step i.isLt⟩))
      (hle ⟨k, Nat.le.refl⟩)

theorem sumFin_le_n : ∀ (n : Nat) (f : Fin n → Nat),
    (∀ i : Fin n, f i ≤ 1) → sumFin n f ≤ n
  | 0, _, _ => Nat.le.refl
  | k + 1, f, hle =>
    nat_add_le_add
      (sumFin_le_n k (fun i => f ⟨i.val, Nat.le.step i.isLt⟩)
                     (fun i => hle ⟨i.val, Nat.le.step i.isLt⟩))
      (hle ⟨k, Nat.le.refl⟩)

theorem sumFin_eq_zero : ∀ (n : Nat) (f : Fin n → Nat),
    (∀ i : Fin n, f i = 0) → sumFin n f = 0
  | 0, _, _ => rfl
  | k + 1, f, hz => by
    unfold sumFin
    rw [sumFin_eq_zero k (fun i => f ⟨i.val, Nat.le.step i.isLt⟩)
                         (fun i => hz ⟨i.val, Nat.le.step i.isLt⟩),
        hz ⟨k, Nat.le.refl⟩]

theorem sumFin_congr : ∀ (n : Nat) (f g : Fin n → Nat),
    (∀ i : Fin n, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | k + 1, f, g, heq => by
    unfold sumFin
    rw [sumFin_congr k (fun i => f ⟨i.val, Nat.le.step i.isLt⟩)
                       (fun i => g ⟨i.val, Nat.le.step i.isLt⟩)
                       (fun i => heq ⟨i.val, Nat.le.step i.isLt⟩),
        heq ⟨k, Nat.le.refl⟩]

/-! ### Layer `L2`: `Fin n`-Indexed `RtlCore0` Lowering (`SOC-001`, `SOC-002`, `SOC-009`, `SOC-004`) -/

/-! #### `SOC-001`: 64-Bit Structural CMOS `pp_vault_gate` -/

/-- Exact 64-bit Vault physical-address window (`0x8000_1000 .. 0x8000_1FFF`):
    bits `[12]` and `[31]` must be `1`, all other upper bits `[13..30] ∪ [32..63]` must be `0`. -/
def vaultAddrExpectBit (idx : Nat) : Bool :=
  match Nat.beq idx 12 with
  | true => true
  | false => Nat.beq idx 31

def cmosBitMatch (w : SwitchVal4) (expect : Bool) : SwitchVal4 :=
  match expect with
  | true => w
  | false => cmosInv w

/-- Structural CMOS address comparator checking `addr[63:12] == 52'h00000_80001`. -/
def cmosInVaultAddrPrefix (addr : Fin 64 → SwitchVal4) : (k : Nat) → k ≤ 64 → SwitchVal4
  | 0, _ => .high1
  | j + 1, hlt =>
    let rest := cmosInVaultAddrPrefix addr j (nat_le_of_succ_le hlt)
    match Nat.ble 12 j with
    | false => rest
    | true => cmosAnd2 rest (cmosBitMatch (addr ⟨j, hlt⟩) (vaultAddrExpectBit j))

def cmosInVaultAddr (addr : Fin 64 → SwitchVal4) : SwitchVal4 :=
  cmosInVaultAddrPrefix addr 64 Nat.le.refl

/-- Outputs of the 64-bit transistor-level `pp_vault_gate` CMOS circuit. -/
structure CmosVaultGateOut where
  vaultCE       : SwitchVal4
  vaultWE       : SwitchVal4
  zeroizeStrobe : SwitchVal4
  rdataBus      : Fin 64 → SwitchVal4

/-- Structural transistor-level 64-bit `pp_vault_gate` (`SOC-001`) built strictly from
    complementary CMOS `cmosAnd2` and `cmosMux2` gates. -/
def cmosVaultGate
    (privM inVault pmpAllow isWrite zeroizeReq : SwitchVal4)
    (vaultRawRdata : Fin 64 → SwitchVal4) : CmosVaultGateOut :=
  let ce := cmosAnd2 (cmosAnd2 privM inVault) pmpAllow
  let we := cmosAnd2 ce isWrite
  let ze := cmosAnd2 privM zeroizeReq
  let rd := fun (i : Fin 64) => cmosMux2 ce (vaultRawRdata i) .low0
  { vaultCE := ce, vaultWE := we, zeroizeStrobe := ze, rdataBus := rd }

/-- Full 2-bit privilege + 64-bit address `pp_vault_gate` wrapper (`priv_mode == 2'b11`). -/
def cmosVaultGateFull
    (priv0 priv1 : SwitchVal4) (addr : Fin 64 → SwitchVal4)
    (pmpAllow isWrite zeroizeReq : SwitchVal4)
    (vaultRawRdata : Fin 64 → SwitchVal4) : CmosVaultGateOut :=
  cmosVaultGate (cmosAnd2 priv0 priv1) (cmosInVaultAddr addr) pmpAllow isWrite zeroizeReq vaultRawRdata

theorem cmosAnd2_low0_left (x : SwitchVal4) (hnc : x ≠ .shortConflict) :
    cmosAnd2 .low0 x = .low0 := by
  cases x with
  | low0 => rfl
  | high1 => rfl
  | metaX => rfl
  | shortConflict => exact False.elim (hnc rfl)

theorem cmosMux2_low0_select_low0 (x : SwitchVal4) (hnc : x ≠ .shortConflict) :
    cmosMux2 .low0 x .low0 = .low0 := by
  cases x with
  | low0 => rfl
  | high1 => rfl
  | metaX => rfl
  | shortConflict => exact False.elim (hnc rfl)

/-- **Pure-`CIC_0` `SOC-001` Vault Gate Isolation Theorem (`cmos0_vault_gate_blocks_non_mmode`)**:
    When `privM = low0` (non-M-mode), all three control strobes (`vaultCE`, `vaultWE`,
    `zeroizeStrobe`) and EVERY wire `i : Fin 64` of the 64-bit read-data bus evaluate
    identically to `.low0`, independent of all 64 vault secret bits and all address/write/PMP inputs. -/
theorem cmos0_vault_gate_blocks_non_mmode
    (inVault pmpAllow isWrite zeroizeReq : Bool)
    (vaultRawRdata : Fin 64 → Bool) :
    let out := cmosVaultGate .low0 (ofBool inVault) (ofBool pmpAllow) (ofBool isWrite)
                 (ofBool zeroizeReq) (fun i => ofBool (vaultRawRdata i))
    out.vaultCE = .low0 ∧
    out.vaultWE = .low0 ∧
    out.zeroizeStrobe = .low0 ∧
    (∀ i : Fin 64, out.rdataBus i = .low0) := by
  have hnc : ∀ b : Bool, ofBool b ≠ .shortConflict := fun b => by
    cases b <;> exact fun h => SwitchVal4.noConfusion h
  have h1 : cmosAnd2 .low0 (ofBool inVault) = .low0 :=
    cmosAnd2_low0_left (ofBool inVault) (hnc inVault)
  have hce : cmosAnd2 (cmosAnd2 .low0 (ofBool inVault)) (ofBool pmpAllow) = .low0 := by
    rw [h1]
    exact cmosAnd2_low0_left (ofBool pmpAllow) (hnc pmpAllow)
  have hwe : cmosAnd2 (cmosAnd2 (cmosAnd2 .low0 (ofBool inVault)) (ofBool pmpAllow))
               (ofBool isWrite) = .low0 := by
    rw [hce]
    exact cmosAnd2_low0_left (ofBool isWrite) (hnc isWrite)
  have hze : cmosAnd2 .low0 (ofBool zeroizeReq) = .low0 :=
    cmosAnd2_low0_left (ofBool zeroizeReq) (hnc zeroizeReq)
  refine ⟨hce, hwe, hze, ?_⟩
  intro i
  change cmosMux2 (cmosAnd2 (cmosAnd2 .low0 (ofBool inVault)) (ofBool pmpAllow))
           (ofBool (vaultRawRdata i)) .low0 = .low0
  rw [hce]
  exact cmosMux2_low0_select_low0 (ofBool (vaultRawRdata i)) (hnc (vaultRawRdata i))

/-- Stronger `SwitchVal4` non-shorted variant: even if the raw vault SRAM bus or control
    wires carry `metaX`, `privM = low0` forces all 64 read-data wires cleanly to `.low0`. -/
theorem cmos0_vault_gate_blocks_non_mmode_switch4
    (inVault pmpAllow isWrite zeroizeReq : SwitchVal4)
    (vaultRawRdata : Fin 64 → SwitchVal4)
    (hInv : inVault ≠ .shortConflict)
    (hPmp : pmpAllow ≠ .shortConflict)
    (hWr : isWrite ≠ .shortConflict)
    (hZr : zeroizeReq ≠ .shortConflict)
    (hRd : ∀ i : Fin 64, vaultRawRdata i ≠ .shortConflict) :
    let out := cmosVaultGate .low0 inVault pmpAllow isWrite zeroizeReq vaultRawRdata
    out.vaultCE = .low0 ∧
    out.vaultWE = .low0 ∧
    out.zeroizeStrobe = .low0 ∧
    (∀ i : Fin 64, out.rdataBus i = .low0) := by
  have h1 : cmosAnd2 .low0 inVault = .low0 := cmosAnd2_low0_left inVault hInv
  have hce : cmosAnd2 (cmosAnd2 .low0 inVault) pmpAllow = .low0 := by
    rw [h1]; exact cmosAnd2_low0_left pmpAllow hPmp
  have hwe : cmosAnd2 (cmosAnd2 (cmosAnd2 .low0 inVault) pmpAllow) isWrite = .low0 := by
    rw [hce]; exact cmosAnd2_low0_left isWrite hWr
  have hze : cmosAnd2 .low0 zeroizeReq = .low0 := cmosAnd2_low0_left zeroizeReq hZr
  refine ⟨hce, hwe, hze, ?_⟩
  intro i
  change cmosMux2 (cmosAnd2 (cmosAnd2 .low0 inVault) pmpAllow) (vaultRawRdata i) .low0 = .low0
  rw [hce]
  exact cmosMux2_low0_select_low0 (vaultRawRdata i) (hRd i)

/-! #### `SOC-002`: 8-Bit Structural CMOS `pp_pmp_lock_byte` with Dual-Phase Master-Slave `DFF` -/

/-- Canonical index of bit 7 (`L` lock bit) in an 8-bit PMP config byte. -/
def pmpLockBitIdx : Fin 8 := ⟨7, Nat.le.refl⟩

/-- Combinational next-byte CMOS mux for `pp_pmp_lock_byte` (`L = oldCfg[7]`). -/
def cmosPmpLockByteComb (oldCfg newCfg : Fin 8 → SwitchVal4) (i : Fin 8) : SwitchVal4 :=
  cmosMux2 (oldCfg pmpLockBitIdx) (oldCfg i) (newCfg i)

/-- Clocked 8-bit `pp_pmp_lock_byte` step over 8 dual-phase master-slave DFFs with active-high
    synchronous `reset`. -/
def cmosPmpLockByteStep (timing : DffTiming) (regState : Fin 8 → DffState)
    (reset : SwitchVal4) (newCfg : Fin 8 → SwitchVal4) (i : Fin 8) : DffState :=
  let curBit := fun (j : Fin 8) => (regState j).slave
  let heldOrNew := cmosPmpLockByteComb curBit newCfg i
  let dIn := cmosMux2 reset .low0 heldOrNew
  stepMasterSlaveDff timing (regState i) dIn

/-- Build a validly latched 8-bit DFF bank from an 8-bit boolean register value. -/
def mkLatchedByte (bits : Fin 8 → Bool) (i : Fin 8) : DffState :=
  { master := ofBool (bits i), slave := ofBool (bits i) }

/-- **Pure-`CIC_0` `SOC-002` PMP Lock Byte Immutability Theorem (`cmos0_pmp_lock_byte_immutable`)**:
    When bit 7 (`lockBit`) of the latched 8-bit PMP register is `.high1` and `reset = .low0`
    under clean non-overlapping master-slave DFF timing (`clkOverlap = 0`, setup & hold met),
    EVERY bit `i : Fin 8` retains its locked state across arbitrary write attempts `newCfg`. -/
theorem cmos0_pmp_lock_byte_immutable
    (timing : DffTiming)
    (oldCfg newCfg : Fin 8 → Bool)
    (regState : Fin 8 → DffState)
    (hLatched : ∀ i : Fin 8, (regState i).slave = ofBool (oldCfg i))
    (hLock : oldCfg pmpLockBitIdx = true)
    (hNoOverlap : timing.clkOverlap = 0)
    (hSetup : timing.tSetup ≤ timing.dataToClkMargin)
    (hHold : timing.tHold ≤ timing.clkToDataMargin) :
    ∀ i : Fin 8,
      (cmosPmpLockByteStep timing regState .low0 (fun j => ofBool (newCfg j)) i).slave =
        ofBool (oldCfg i) ∧
      (cmosPmpLockByteStep timing regState .low0 (fun j => ofBool (newCfg j)) i).master =
        ofBool (oldCfg i) := by
  intro i
  unfold cmosPmpLockByteStep cmosPmpLockByteComb
  dsimp only
  have hLockVal : (regState pmpLockBitIdx).slave = .high1 := by
    rw [hLatched pmpLockBitIdx, hLock]; rfl
  have hCur : (regState i).slave = ofBool (oldCfg i) := hLatched i
  have hMux1 : cmosMux2 (regState pmpLockBitIdx).slave (regState i).slave (ofBool (newCfg i)) =
               ofBool (oldCfg i) := by
    rw [hLockVal, hCur]
    cases oldCfg i <;> cases newCfg i <;> rfl
  have hMux2 : cmosMux2 .low0 .low0 (ofBool (oldCfg i)) = ofBool (oldCfg i) := by
    cases oldCfg i <;> rfl
  rw [hMux1, hMux2, stepMasterSlaveDff_valid timing (regState i) (ofBool (oldCfg i)) hNoOverlap hSetup hHold]
  exact ⟨rfl, rfl⟩

/-! #### `SOC-009`: 32-Bit Structural CMOS `pp_custom0_dec` Privilege Guard -/

/-- Outputs of the transistor-level `pp_custom0_dec` CMOS decoder. -/
structure CmosCustom0DecOut where
  isCustom0      : SwitchVal4
  isPpMac61      : SwitchVal4
  isPpZeroize    : SwitchVal4
  mac61En        : SwitchVal4
  zeroizeEn      : SwitchVal4
  illegalCustom0 : SwitchVal4

def fin32 (k : Nat) (h : Nat.ble (Nat.succ k) 32 = true) : Fin 32 :=
  ⟨k, nat_lt_of_ble_succ_true h⟩

/-- Structural CMOS decoder sub-block: `opcode = insn[6:0] == 7'h0B`. -/
def cmosCustom0Opcode (insn : Fin 32 → SwitchVal4) : SwitchVal4 :=
  cmosAnd2
    (cmosAnd2 (cmosAnd2 (insn (fin32 0 rfl)) (insn (fin32 1 rfl)))
              (cmosAnd2 (cmosInv (insn (fin32 2 rfl))) (insn (fin32 3 rfl))))
    (cmosAnd2 (cmosAnd2 (cmosInv (insn (fin32 4 rfl))) (cmosInv (insn (fin32 5 rfl))))
              (cmosInv (insn (fin32 6 rfl))))

/-- Structural CMOS decoder sub-block: `funct3 = insn[14:12] == 3'b000`. -/
def cmosCustom0Funct3Zero (insn : Fin 32 → SwitchVal4) : SwitchVal4 :=
  cmosAnd2 (cmosAnd2 (cmosInv (insn (fin32 12 rfl))) (cmosInv (insn (fin32 13 rfl))))
           (cmosInv (insn (fin32 14 rfl)))

/-- Structural CMOS decoder sub-block: `funct3 = insn[14:12] == 3'b001`. -/
def cmosCustom0Funct3One (insn : Fin 32 → SwitchVal4) : SwitchVal4 :=
  cmosAnd2 (cmosAnd2 (insn (fin32 12 rfl)) (cmosInv (insn (fin32 13 rfl))))
           (cmosInv (insn (fin32 14 rfl)))

/-- Structural CMOS decoder sub-block: `fmt = insn[26:25] == 2'b00`. -/
def cmosCustom0FmtZero (insn : Fin 32 → SwitchVal4) : SwitchVal4 :=
  cmosAnd2 (cmosInv (insn (fin32 25 rfl))) (cmosInv (insn (fin32 26 rfl)))

/-- Structural CMOS decoder sub-block: `funct7 = insn[31:25] == 7'b0000000`. -/
def cmosCustom0Funct7Zero (insn : Fin 32 → SwitchVal4) : SwitchVal4 :=
  cmosAnd2 (cmosCustom0FmtZero insn)
    (cmosAnd2 (cmosAnd2 (cmosInv (insn (fin32 27 rfl))) (cmosInv (insn (fin32 28 rfl))))
              (cmosAnd2 (cmosInv (insn (fin32 29 rfl)))
                        (cmosAnd2 (cmosInv (insn (fin32 30 rfl))) (cmosInv (insn (fin32 31 rfl))))))

/-- Structural CMOS decoder sub-block: `rs2 = insn[24:20] == 5'b00000`. -/
def cmosCustom0Rs2Zero (insn : Fin 32 → SwitchVal4) : SwitchVal4 :=
  cmosAnd2
    (cmosAnd2 (cmosInv (insn (fin32 20 rfl))) (cmosInv (insn (fin32 21 rfl))))
    (cmosAnd2 (cmosInv (insn (fin32 22 rfl)))
              (cmosAnd2 (cmosInv (insn (fin32 23 rfl))) (cmosInv (insn (fin32 24 rfl)))))

/-- Structural transistor-level `pp_custom0_dec` (`SOC-009`) over 32 instruction wires and
    2 privilege-mode wires (`priv_mode[1:0]`). -/
def cmosCustom0Dec (insn : Fin 32 → SwitchVal4) (priv0 priv1 : SwitchVal4) : CmosCustom0DecOut :=
  let isCustom0 := cmosCustom0Opcode insn
  let isPpMac61 := cmosAnd2 (cmosAnd2 isCustom0 (cmosCustom0Funct3Zero insn)) (cmosCustom0FmtZero insn)
  let isPpZeroize :=
    cmosAnd2 (cmosAnd2 (cmosAnd2 isCustom0 (cmosCustom0Funct3One insn)) (cmosCustom0Funct7Zero insn))
             (cmosCustom0Rs2Zero insn)
  let isMmode := cmosAnd2 priv0 priv1
  let mac61En := isPpMac61
  let zeroizeEn := cmosAnd2 isPpZeroize isMmode
  let illegalCustom0 := cmosAnd2 (cmosAnd2 isCustom0 (cmosInv mac61En)) (cmosInv zeroizeEn)
  { isCustom0 := isCustom0
  , isPpMac61 := isPpMac61
  , isPpZeroize := isPpZeroize
  , mac61En := mac61En
  , zeroizeEn := zeroizeEn
  , illegalCustom0 := illegalCustom0 }

private theorem cmosAnd2_eq_high1_elim {a b : SwitchVal4} (h : cmosAnd2 a b = .high1) :
    a = .high1 ∧ b = .high1 := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact SwitchVal4.noConfusion h

private theorem cmosAnd2_low0_right (x : SwitchVal4) (hnc : x ≠ .shortConflict) :
    cmosAnd2 x .low0 = .low0 := by
  cases x with
  | low0 => rfl
  | high1 => rfl
  | metaX => rfl
  | shortConflict => exact False.elim (hnc rfl)

private theorem cmosInv_neq_conflict {x : SwitchVal4} (h : x ≠ .shortConflict) :
    cmosInv x ≠ .shortConflict := by
  cases x with
  | low0 => exact fun hc => SwitchVal4.noConfusion hc
  | high1 => exact fun hc => SwitchVal4.noConfusion hc
  | metaX => exact fun hc => SwitchVal4.noConfusion hc
  | shortConflict => exact False.elim (h rfl)

private theorem cmosAnd2_neq_conflict {a b : SwitchVal4}
    (ha : a ≠ .shortConflict) (hb : b ≠ .shortConflict) :
    cmosAnd2 a b ≠ .shortConflict := by
  cases a <;> cases b <;>
    first
    | exact fun hc => SwitchVal4.noConfusion hc
    | exact False.elim (ha rfl)
    | exact False.elim (hb rfl)

/-- **Pure-`CIC_0` `SOC-009` Custom-0 Zeroize Privilege Gate Theorem (`cmos0_custom0_zeroize_blocks_non_mmode`)**:
    For ANY 32-bit instruction word and ANY non-M privilege encoding (`priv_mode ≠ 2'b11`),
    `zeroizeEn` is identically `.low0`, AND whenever the instruction encodes `pp.zeroize`
    (`isPpZeroize = .high1`), `illegalCustom0 = .high1` (hardware trap `mcause = 2`). -/
theorem cmos0_custom0_zeroize_blocks_non_mmode
    (insn : Fin 32 → Bool) (priv0 priv1 : Bool)
    (hNonM : ¬ (priv0 = true ∧ priv1 = true)) :
    let out := cmosCustom0Dec (fun i => ofBool (insn i)) (ofBool priv0) (ofBool priv1)
    out.zeroizeEn = .low0 ∧
    (out.isPpZeroize = .high1 → out.illegalCustom0 = .high1) := by
  have hIsM : cmosAnd2 (ofBool priv0) (ofBool priv1) = .low0 := by
    cases priv0 with
    | false => cases priv1 <;> rfl
    | true =>
      cases priv1 with
      | false => rfl
      | true => exact False.elim (hNonM ⟨rfl, rfl⟩)
  let sw : Fin 32 → SwitchVal4 := fun i => ofBool (insn i)
  have hncBit : ∀ i : Fin 32, sw i ≠ .shortConflict := fun i => by
    change ofBool (insn i) ≠ .shortConflict
    cases insn i <;> exact fun h => SwitchVal4.noConfusion h
  have hncInv : ∀ i : Fin 32, cmosInv (sw i) ≠ .shortConflict :=
    fun i => cmosInv_neq_conflict (hncBit i)
  have hncOp : cmosCustom0Opcode sw ≠ .shortConflict :=
    cmosAnd2_neq_conflict
      (cmosAnd2_neq_conflict (cmosAnd2_neq_conflict (hncBit _) (hncBit _)) (cmosAnd2_neq_conflict (hncInv _) (hncBit _)))
      (cmosAnd2_neq_conflict (cmosAnd2_neq_conflict (hncInv _) (hncInv _)) (hncInv _))
  have hncF3_1 : cmosCustom0Funct3One sw ≠ .shortConflict :=
    cmosAnd2_neq_conflict (cmosAnd2_neq_conflict (hncBit _) (hncInv _)) (hncInv _)
  have hncFmt0 : cmosCustom0FmtZero sw ≠ .shortConflict :=
    cmosAnd2_neq_conflict (hncInv _) (hncInv _)
  have hncF7_0 : cmosCustom0Funct7Zero sw ≠ .shortConflict :=
    cmosAnd2_neq_conflict hncFmt0
      (cmosAnd2_neq_conflict (cmosAnd2_neq_conflict (hncInv _) (hncInv _))
        (cmosAnd2_neq_conflict (hncInv _) (cmosAnd2_neq_conflict (hncInv _) (hncInv _))))
  have hncRs2 : cmosCustom0Rs2Zero sw ≠ .shortConflict :=
    cmosAnd2_neq_conflict (cmosAnd2_neq_conflict (hncInv _) (hncInv _))
      (cmosAnd2_neq_conflict (hncInv _) (cmosAnd2_neq_conflict (hncInv _) (hncInv _)))
  have hncIsZ :
      cmosAnd2 (cmosAnd2 (cmosAnd2 (cmosCustom0Opcode sw) (cmosCustom0Funct3One sw))
                         (cmosCustom0Funct7Zero sw))
               (cmosCustom0Rs2Zero sw) ≠ .shortConflict :=
    cmosAnd2_neq_conflict (cmosAnd2_neq_conflict (cmosAnd2_neq_conflict hncOp hncF3_1) hncF7_0) hncRs2
  have hZe :
      cmosAnd2
        (cmosAnd2 (cmosAnd2 (cmosAnd2 (cmosCustom0Opcode sw) (cmosCustom0Funct3One sw))
                            (cmosCustom0Funct7Zero sw))
                  (cmosCustom0Rs2Zero sw))
        (cmosAnd2 (ofBool priv0) (ofBool priv1)) = .low0 := by
    rw [hIsM]
    exact cmosAnd2_low0_right _ hncIsZ
  unfold cmosCustom0Dec
  dsimp only
  refine ⟨hZe, ?_⟩
  intro hIsZ
  have h1 := (cmosAnd2_eq_high1_elim hIsZ).1
  have h2 := (cmosAnd2_eq_high1_elim h1).1
  have hCustom0 : cmosCustom0Opcode sw = .high1 := (cmosAnd2_eq_high1_elim h2).1
  have hF3_1 : cmosCustom0Funct3One sw = .high1 := (cmosAnd2_eq_high1_elim h2).2
  have hBit12 : sw (fin32 12 rfl) = .high1 :=
    (cmosAnd2_eq_high1_elim (cmosAnd2_eq_high1_elim hF3_1).1).1
  have hInv12 : cmosInv (sw (fin32 12 rfl)) = .low0 := by
    rw [hBit12]; rfl
  have hF3_0 : cmosCustom0Funct3Zero sw = .low0 := by
    unfold cmosCustom0Funct3Zero
    rw [hInv12, cmosAnd2_low0_left _ (hncInv _), cmosAnd2_low0_left _ (hncInv _)]
  have hMac0 :
      cmosAnd2 (cmosAnd2 (cmosCustom0Opcode sw) (cmosCustom0Funct3Zero sw))
               (cmosCustom0FmtZero sw) = .low0 := by
    rw [hCustom0, hF3_0]
    exact cmosAnd2_low0_left _ hncFmt0
  rw [hMac0, hZe, hCustom0]
  rfl

/-! #### `SOC-004`: 64-Bit Structural CMOS `LandauerTile` Bit-Slice & Energy Bound -/

/-- Transistor-level single-bit `1 -> 0` erasure detector (`old AND NOT new`). -/
def cmosBitEraseGate (oldBit newBit : SwitchVal4) : SwitchVal4 :=
  cmosAnd2 oldBit (cmosInv newBit)

/-- Transistor-level single-bit Hamming toggle detector (`old XOR new`). -/
def cmosBitToggleGate (oldBit newBit : SwitchVal4) : SwitchVal4 :=
  cmosXor2 oldBit newBit

/-- Convert a restored logic bit into `Nat ∈ {0, 1}` for structural hardware counting. -/
def switchBitNat (v : SwitchVal4) : Nat :=
  match v with
  | .high1 => 1
  | .low0 => 0
  | .metaX => 0
  | .shortConflict => 0

/-- 64-bit CMOS hardware erasure counter (`sum_{i : Fin 64} (old[i] & ~new[i])`). -/
def cmosLandauerErasures64 (old new : Fin 64 → SwitchVal4) : Nat :=
  sumFin 64 (fun i => switchBitNat (cmosBitEraseGate (old i) (new i)))

/-- 64-bit CMOS hardware toggle counter (`sum_{i : Fin 64} (old[i] ^ new[i])`). -/
def cmosLandauerToggles64 (old new : Fin 64 → SwitchVal4) : Nat :=
  sumFin 64 (fun i => switchBitNat (cmosBitToggleGate (old i) (new i)))

theorem cmosBitErase_le_toggle (a b : Bool) :
    switchBitNat (cmosBitEraseGate (ofBool a) (ofBool b)) ≤
      switchBitNat (cmosBitToggleGate (ofBool a) (ofBool b)) := by
  cases a <;> cases b <;> exact nat_le_of_ble_true _ _ rfl

theorem switchBitNat_le_one (v : SwitchVal4) : switchBitNat v ≤ 1 := by
  cases v <;> exact nat_le_of_ble_true _ _ rfl

/-- **Pure-`CIC_0` `SOC-004` CMOS Landauer Slice Energy Bound (`cmos0_landauer_slice_energy_bound`)**:
    For ANY process corner `c` whose per-flip CMOS switching energy `1/2 C V^2` exceeds
    `eLandauer` (`2 * eLandauer ≤ c.cUnitFf * c.vdd * c.vdd`) and ANY 64-bit register
    transition `old ↦ new`:
    1. Transistor-level erasures `≤` transistor-level toggles `≤ 64`.
    2. Total irreversible Landauer dissipation floor `≤` total CMOS nodal switching energy. -/
theorem cmos0_landauer_slice_energy_bound
    (c : ProcessCornerSpec) (eLandauer : Nat)
    (hFloor : 2 * eLandauer ≤ c.cUnitFf * c.vdd * c.vdd)
    (old new : Fin 64 → Bool) :
    let erasures := cmosLandauerErasures64 (fun i => ofBool (old i)) (fun i => ofBool (new i))
    let toggles  := cmosLandauerToggles64  (fun i => ofBool (old i)) (fun i => ofBool (new i))
    erasures ≤ toggles ∧
    toggles ≤ 64 ∧
    2 * erasures * eLandauer ≤ cmosToggleEnergy c toggles := by
  have hEL :
      cmosLandauerErasures64 (fun i => ofBool (old i)) (fun i => ofBool (new i)) ≤
      cmosLandauerToggles64  (fun i => ofBool (old i)) (fun i => ofBool (new i)) :=
    sumFin_mono 64 _ _ (fun i => cmosBitErase_le_toggle (old i) (new i))
  have hT64 :
      cmosLandauerToggles64 (fun i => ofBool (old i)) (fun i => ofBool (new i)) ≤ 64 :=
    sumFin_le_n 64 _ (fun i => switchBitNat_le_one _)
  exact ⟨hEL, hT64, cmos_over_landauer_switching_floor _ _ c.cUnitFf c.vdd eLandauer hEL hFloor⟩

/-- Concrete SKY130 `300 K` 64-bit Landauer slice corollary: every erased bit costs
    `> 500,000 × k_B T ln 2` in CMOS dynamic switching energy. -/
theorem cmos0_landauer_slice_sky130_300k (old new : Fin 64 → Bool) :
    let erasures := cmosLandauerErasures64 (fun i => ofBool (old i)) (fun i => ofBool (new i))
    let toggles  := cmosLandauerToggles64  (fun i => ofBool (old i)) (fun i => ofBool (new i))
    2 * erasures * (500000 * landauerFloorUnit) ≤ cmosToggleEnergy sky130Corner toggles := by
  have hEL :
      cmosLandauerErasures64 (fun i => ofBool (old i)) (fun i => ofBool (new i)) ≤
      cmosLandauerToggles64  (fun i => ofBool (old i)) (fun i => ofBool (new i)) :=
    sumFin_mono 64 _ _ (fun i => cmosBitErase_le_toggle (old i) (new i))
  have hFloor500k :
      2 * (500000 * landauerFloorUnit) ≤
        sky130Corner.cUnitFf * sky130Corner.vdd * sky130Corner.vdd :=
    nat_le_of_ble_true _ _ rfl
  exact cmos_over_landauer_switching_floor _ _ sky130Corner.cUnitFf sky130Corner.vdd
          (500000 * landauerFloorUnit) hEL hFloor500k

end PhysProofSoC.Cmos0
