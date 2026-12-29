import PhysProofSoC.Hdl
import PhysProofSoC.VerilogSemantics

/-!
# PhysProofSoC.VerilogPrinterSound — formal soundness of `PhysProofSoC.Hdl.Module.verilog`

Proves that `PhysProofSoC.Hdl.Expr.verilog` and `PhysProofSoC.Hdl.Module.verilog` preserve the exact
cycle-by-cycle semantics of every well-named, printable, acyclic `Hdl.Module` when parsed from text by
`Verilog.parseVerilogModule` and executed under the independent IEEE 1364-2005 semantics in
`PhysProofSoC.VerilogSemantics`:

* `parseHexLit_hexLit`: `hexLit w c.toNat` parses back to `⟨w, c⟩` for all `w > 0` and `c : BitVec w`.
* `parseExpr_verilog` & `evalVExpr_verilog`: every printable `Expr` parses from `e.verilog N` and evaluates
  under IEEE 1364-2005 bit-length & signedness rules to `e.eval st ws`.
* `parseModule_verilog`: every well-named, printable, acyclic `Module` parses from `m.verilog N inputs`.
* `verilog_reset_sound`, `verilog_step_sound`, `verilog_run_sound`, `verilog_module_sound`: synchronous
  reset, combinational wire settlement, single clock cycle, and `n`-cycle execution agree bit-for-bit on
  every register, wire, memory cell, and output port.
* Negative controls: concrete witnesses showing that unprintable `bits` slices, dropping `$signed` on `<`
  or `>>>`, dropping outer `$unsigned` on `$signed(x) >>> k` in an unsigned context, reserved Verilog-2005
  keyword identifiers, and colliding signal names fail or diverge.

See the scope note at the top of `PhysProofSoC.VerilogSemantics` for the model limits (2-state `0`/`1` only,
definite initial values, unsigned right-hand sides, `rst = 0` during `run` with reset as a separate step, and
permissive parser).
-/

namespace PhysProofSoC.VerilogPrinterSound

open PhysProofSoC.Hdl
open PhysProofSoC.Verilog

variable {R W : Nat → Type} {M : Nat → Nat → Type}

/-! ### 1. Well-Formedness & External Input Semantics -/

/-- All declared identifiers in an emitted Verilog-2005 module. -/
def declaredNames (N : Names R W M) (inputs : List (String × Σ w, R w)) : List String :=
  ["clk", "rst"] ++
  inputs.map (·.1) ++
  N.outputs.map (·.1) ++
  N.regs.map (fun ⟨_, r⟩ => N.reg r) ++
  N.wires.map (fun ⟨_, x⟩ => N.wire x) ++
  N.mems.map (fun ⟨_, _, m⟩ => N.mem m)

/-- Well-formedness of signal naming and width invariants for printing valid Verilog-2005. -/
structure NamesWf (N : Names R W M) (inputs : List (String × Σ w, R w)) : Prop where
  modValid       : validVerilogIdent N.module = true
  headerNoNl     : ∀ line ∈ N.header, ¬('\n' ∈ line.toList)
  declsNodup     : (declaredNames N inputs).Nodup
  inputRegsNodup : (inputs.map fun (_, ⟨_, r⟩) => N.reg r).Nodup
  allIdentsValid : ∀ s ∈ declaredNames N inputs, validVerilogIdent s = true
  regsComplete   : ∀ {w} (r : R w), (⟨w, r⟩ : Σ w, R w) ∈ N.regs
  wiresComplete  : ∀ {w} (x : W w), (⟨w, x⟩ : Σ w, W w) ∈ N.wires
  memsComplete   : ∀ {a d} (m : M a d), (⟨a, d, m⟩ : Σ a, Σ d, M a d) ∈ N.mems
  regsPos        : ∀ p ∈ N.regs, 0 < p.1
  wiresPos       : ∀ p ∈ N.wires, 0 < p.1
  memsPos        : ∀ p ∈ N.mems, 0 < p.1 ∧ 0 < p.2.1
  outputsPos     : ∀ p ∈ N.outputs, 0 < p.2.1
  inputsPos      : ∀ p ∈ inputs, 0 < p.2.1

/-- Well-formedness of an acyclic, printable `Hdl.Module`. -/
structure ModuleWf (m : Module R W M) : Prop where
  acyclic        : m.Acyclic
  nextPrintable  : ∀ {w} (r : R w), (m.next r).printable = true
  wirePrintable  : ∀ {w} (x : W w), (m.wire x).printable = true
  writePrintable : ∀ {a d} (k : M a d),
    ((m.write k).en.printable && (m.write k).addr.printable && (m.write k).data.printable) = true

/-- Port name overriding register `r`, if `r` is driven by an external input port in `inputs`. -/
def inputPortFor (N : Names R W M) (inputs : List (String × Σ w, R w)) {w : Nat} (r : R w) : Option String :=
  (inputs.find? fun (_, ⟨_, i⟩) => N.reg i == N.reg r).map (·.1)

/-- Well-typed external input values driven strictly on declared input ports. -/
def InputsValid (inputs : List (String × Σ w, R w)) (inps : VInputEnv) : Prop :=
  (∀ p ∈ inputs, ∃ v : BitVec p.2.1, inps p.1 = some ⟨p.2.1, v⟩) ∧
  (∀ s, s ∉ inputs.map (·.1) → inps s = none)

/-- One clock cycle of `m` with external input port overrides `inputs` carrying values `inps`. -/
def _root_.PhysProofSoC.Hdl.Module.stepWithInputs (m : Module R W M) (N : Names R W M)
    (inputs : List (String × Σ w, R w)) (inps : VInputEnv) (st : State R M) : State R M where
  reg {w} r :=
    match inputPortFor N inputs r with
    | some pname =>
      match inps pname with
      | some ⟨w', v⟩ => if h : w' = w then h ▸ v else (m.next r).eval st (m.settle st)
      | none => (m.next r).eval st (m.settle st)
    | none => (m.next r).eval st (m.settle st)
  mem k addr :=
    if (m.write k).en.eval st (m.settle st) = 1#1 ∧ addr = (m.write k).addr.eval st (m.settle st)
    then (m.write k).data.eval st (m.settle st) else st.mem k addr

/-- `n` clock cycles of `m` with cycle-indexed external input port values. -/
def _root_.PhysProofSoC.Hdl.Module.runWithInputs (m : Module R W M) (N : Names R W M)
    (inputs : List (String × Σ w, R w)) : Nat → (Nat → VInputEnv) → State R M → State R M
  | 0, _, st => st
  | n + 1, inps, st =>
    m.runWithInputs N inputs n (fun i => inps (i + 1)) (m.stepWithInputs N inputs (inps 0) st)

/-- Synchronous reset state of `m` (registers set to `m.init`, memories preserved). -/
def _root_.PhysProofSoC.Hdl.Module.resetState (m : Module R W M) (st : State R M) : State R M where
  reg r := m.init r
  mem := st.mem

/-! #### Basic List, Uniqueness & Injectivity Lemmas -/

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α} (hnd : (l.map f).Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (heq : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases ha with
    | head =>
      cases hb with
      | head => rfl
      | tail _ hb' => exfalso; exact hnd.1 (heq ▸ List.mem_map.mpr ⟨b, hb', rfl⟩)
    | tail _ ha' =>
      cases hb with
      | head => exfalso; exact hnd.1 (heq.symm ▸ List.mem_map.mpr ⟨a, ha', rfl⟩)
      | tail _ hb' => exact ih hnd.2 ha' hb'

theorem nodup_append_disjoint {α : Type} {l₁ l₂ : List α} (h : (l₁ ++ l₂).Nodup) :
    l₁.Nodup ∧ l₂.Nodup ∧ (∀ x ∈ l₁, x ∉ l₂) := by
  have h' := List.nodup_append.mp h
  exact ⟨h'.1, h'.2.1, fun x hx1 hx2 => h'.2.2 x hx1 x hx2 rfl⟩

theorem find?_eq_some_of_nodup {α : Type} [BEq α] [LawfulBEq α] {β : Type} (key : β → α)
    {l : List β} (hnd : (l.map key).Nodup) {x : β} (hx : x ∈ l) :
    l.find? (fun y => key y == key x) = some x := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases hx with
    | head => simp [List.find?]
    | tail _ hx' =>
      have hne : (key a == key x) = false := by
        cases h : (key a == key x)
        · rfl
        · exfalso; exact hnd.1 ((eq_of_beq h) ▸ List.mem_map.mpr ⟨x, hx', rfl⟩)
      simp [List.find?, hne, ih hnd.2 hx']

theorem find?_eq_none_of_not_mem {α : Type} [BEq α] [LawfulBEq α] {β : Type} (key : β → α)
    {l : List β} {k : α} (h : k ∉ l.map key) :
    l.find? (fun y => key y == k) = none := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (key a == k) = false := by
      cases hq : (key a == k)
      · rfl
      · exact absurd (eq_of_beq hq).symm h.1
    simp [List.find?, hne, ih h.2]

theorem find?_append_left {α : Type} (p : α → Bool) (l₁ l₂ : List α) {x : α}
    (h : l₁.find? p = some x) : (l₁ ++ l₂).find? p = some x := by
  induction l₁ with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.cons_append, List.find?] at h ⊢
    cases hp : p a
    · simp only [hp] at h ⊢; exact ih h
    · simp only [hp] at h ⊢; exact h

theorem find?_append_right {α : Type} (p : α → Bool) (l₁ l₂ : List α)
    (h : l₁.find? p = none) : (l₁ ++ l₂).find? p = l₂.find? p := by
  induction l₁ with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, List.find?] at h ⊢
    cases hp : p a
    · simp only [hp] at h ⊢; exact ih h
    · simp only [hp] at h; cases h

theorem find?_map {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    (l.map f).find? p = (l.find? (fun a => p (f a))).map f := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.find?]
    cases p (f a) <;> simp [ih]

/-! #### Namespace Disjointness from `NamesWf` -/

section NamesWfLemmas
variable {N : Names R W M} {inputs : List (String × Σ w, R w)}

theorem NamesWf.ns_nodups (hN : NamesWf N inputs) :
    (inputs.map (·.1)).Nodup ∧
    (N.outputs.map (·.1)).Nodup ∧
    (N.regs.map (fun ⟨_, r⟩ => N.reg r)).Nodup ∧
    (N.wires.map (fun ⟨_, x⟩ => N.wire x)).Nodup ∧
    (N.mems.map (fun ⟨_, _, m⟩ => N.mem m)).Nodup := by
  have h := hN.declsNodup
  unfold declaredNames at h
  obtain ⟨h1, hm, _⟩ := nodup_append_disjoint h
  obtain ⟨h2, hw, _⟩ := nodup_append_disjoint h1
  obtain ⟨h3, hr, _⟩ := nodup_append_disjoint h2
  obtain ⟨h4, ho, _⟩ := nodup_append_disjoint h3
  obtain ⟨_, hi, _⟩ := nodup_append_disjoint h4
  exact ⟨hi, ho, hr, hw, hm⟩

theorem NamesWf.reg_inj (hN : NamesWf N inputs) {w₁ w₂ : Nat} {r₁ : R w₁} {r₂ : R w₂}
    (heq : N.reg r₁ = N.reg r₂) : (⟨w₁, r₁⟩ : Σ w, R w) = ⟨w₂, r₂⟩ :=
  nodup_map_inj hN.ns_nodups.2.2.1 (hN.regsComplete r₁) (hN.regsComplete r₂) heq

theorem NamesWf.wire_inj (hN : NamesWf N inputs) {w₁ w₂ : Nat} {x₁ : W w₁} {x₂ : W w₂}
    (heq : N.wire x₁ = N.wire x₂) : (⟨w₁, x₁⟩ : Σ w, W w) = ⟨w₂, x₂⟩ :=
  nodup_map_inj hN.ns_nodups.2.2.2.1 (hN.wiresComplete x₁) (hN.wiresComplete x₂) heq

theorem NamesWf.mem_inj (hN : NamesWf N inputs) {a₁ d₁ a₂ d₂ : Nat} {m₁ : M a₁ d₁} {m₂ : M a₂ d₂}
    (heq : N.mem m₁ = N.mem m₂) : (⟨a₁, d₁, m₁⟩ : Σ a, Σ d, M a d) = ⟨a₂, d₂, m₂⟩ :=
  nodup_map_inj hN.ns_nodups.2.2.2.2 (hN.memsComplete m₁) (hN.memsComplete m₂) heq

theorem NamesWf.reg_mem_names (hN : NamesWf N inputs) {w : Nat} (r : R w) :
    N.reg r ∈ N.regs.map (fun ⟨_, r⟩ => N.reg r) :=
  List.mem_map.mpr ⟨⟨w, r⟩, hN.regsComplete r, rfl⟩

theorem NamesWf.wire_mem_names (hN : NamesWf N inputs) {w : Nat} (x : W w) :
    N.wire x ∈ N.wires.map (fun ⟨_, x⟩ => N.wire x) :=
  List.mem_map.mpr ⟨⟨w, x⟩, hN.wiresComplete x, rfl⟩

theorem NamesWf.mem_mem_names (hN : NamesWf N inputs) {a d : Nat} (k : M a d) :
    N.mem k ∈ N.mems.map (fun ⟨_, _, m⟩ => N.mem m) :=
  List.mem_map.mpr ⟨⟨a, d, k⟩, hN.memsComplete k, rfl⟩

theorem NamesWf.disjoint_helper (hN : NamesWf N inputs) :
    let cr := ["clk", "rst"]
    let ip := inputs.map (·.1)
    let op := N.outputs.map (·.1)
    let rg := N.regs.map (fun ⟨_, r⟩ => N.reg r)
    let wr := N.wires.map (fun ⟨_, x⟩ => N.wire x)
    let mm := N.mems.map (fun ⟨_, _, m⟩ => N.mem m)
    (∀ s ∈ cr, s ∉ ip ∧ s ∉ op ∧ s ∉ rg ∧ s ∉ wr ∧ s ∉ mm) ∧
    (∀ s ∈ ip, s ∉ op ∧ s ∉ rg ∧ s ∉ wr ∧ s ∉ mm) ∧
    (∀ s ∈ op, s ∉ rg ∧ s ∉ wr ∧ s ∉ mm) ∧
    (∀ s ∈ rg, s ∉ wr ∧ s ∉ mm) ∧
    (∀ s ∈ wr, s ∉ mm) := by
  have h := hN.declsNodup
  unfold declaredNames at h
  obtain ⟨h1, _, d_m⟩ := nodup_append_disjoint h
  obtain ⟨h2, _, d_w⟩ := nodup_append_disjoint h1
  obtain ⟨h3, _, d_r⟩ := nodup_append_disjoint h2
  obtain ⟨h4, _, d_o⟩ := nodup_append_disjoint h3
  obtain ⟨_, _, d_i⟩ := nodup_append_disjoint h4
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact ⟨d_i s hs, d_o s (List.mem_append_left _ hs),
      d_r s (List.mem_append_left _ (List.mem_append_left _ hs)),
      d_w s (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hs))),
      d_m s (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hs))))⟩
  · exact ⟨d_o s (List.mem_append_right _ hs),
      d_r s (List.mem_append_left _ (List.mem_append_right _ hs)),
      d_w s (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs))),
      d_m s (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs))))⟩
  · exact ⟨d_r s (List.mem_append_right _ hs),
      d_w s (List.mem_append_left _ (List.mem_append_right _ hs)),
      d_m s (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))⟩
  · exact ⟨d_w s (List.mem_append_right _ hs),
      d_m s (List.mem_append_left _ (List.mem_append_right _ hs))⟩
  · exact d_m s (List.mem_append_right _ hs)

theorem NamesWf.reg_valid (hN : NamesWf N inputs) {w : Nat} (r : R w) :
    validVerilogIdent (N.reg r) = true := by
  apply hN.allIdentsValid
  unfold declaredNames
  simp only [List.mem_append]
  left; left; right; exact hN.reg_mem_names r

theorem NamesWf.wire_valid (hN : NamesWf N inputs) {w : Nat} (x : W w) :
    validVerilogIdent (N.wire x) = true := by
  apply hN.allIdentsValid
  unfold declaredNames
  simp only [List.mem_append]
  left; right; exact hN.wire_mem_names x

theorem NamesWf.mem_valid (hN : NamesWf N inputs) {a d : Nat} (k : M a d) :
    validVerilogIdent (N.mem k) = true := by
  apply hN.allIdentsValid
  unfold declaredNames
  simp only [List.mem_append]
  right; exact hN.mem_mem_names k

theorem NamesWf.ref_valid (hN : NamesWf N inputs) {w : Nat} (x : Ref R W w) :
    validVerilogIdent (x.verilog N) = true := by
  cases x with
  | reg r => exact hN.reg_valid r
  | wire x => exact hN.wire_valid x

theorem NamesWf.input_valid (hN : NamesWf N inputs) {p} (hp : p ∈ inputs) :
    validVerilogIdent p.1 = true := by
  apply hN.allIdentsValid
  unfold declaredNames
  simp only [List.mem_append, List.mem_map]
  left; left; left; left; right
  exact ⟨p, hp, rfl⟩

theorem NamesWf.output_valid (hN : NamesWf N inputs) {p} (hp : p ∈ N.outputs) :
    validVerilogIdent p.1 = true := by
  apply hN.allIdentsValid
  unfold declaredNames
  simp only [List.mem_append, List.mem_map]
  left; left; left; right
  exact ⟨p, hp, rfl⟩

theorem NamesWf.reg_pos (hN : NamesWf N inputs) {w : Nat} (r : R w) : 0 < w :=
  hN.regsPos ⟨w, r⟩ (hN.regsComplete r)

theorem NamesWf.wire_pos (hN : NamesWf N inputs) {w : Nat} (x : W w) : 0 < w :=
  hN.wiresPos ⟨w, x⟩ (hN.wiresComplete x)

theorem NamesWf.mem_pos (hN : NamesWf N inputs) {a d : Nat} (k : M a d) : 0 < a ∧ 0 < d :=
  hN.memsPos ⟨a, d, k⟩ (hN.memsComplete k)

end NamesWfLemmas

/-! ### 2. Decimal & Hex Literal Printing/Parsing Round-Trips -/

theorem decDigitVal?_digitChar {d : Nat} (hd : d < 10) :
    decDigitVal? (Nat.digitChar d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _ + 10 => omega

theorem isDecDigit_digitChar {d : Nat} (hd : d < 10) :
    isDecDigit (Nat.digitChar d) = true := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _ + 10 => omega

theorem hexDigitVal?_digitChar {d : Nat} (hd : d < 16) :
    hexDigitVal? (Nat.digitChar d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | _ + 16 => omega

theorem hexDigit_isSome_digitChar {d : Nat} (hd : d < 16) :
    (hexDigitVal? (Nat.digitChar d)).isSome = true := by
  rw [hexDigitVal?_digitChar hd]; rfl

theorem parseDecDigits_toDigitsCore (fuel n : Nat) (hn : n < fuel) (ds : List Char) :
    parseDecDigits 0 (Nat.toDigitsCore 10 fuel n ds) = parseDecDigits n ds := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ f ih =>
    rw [Nat.toDigitsCore.eq_2]
    dsimp only
    split
    · rename_i hdiv
      have hmod : n % 10 = n := Nat.mod_eq_of_lt (by omega)
      have hlt : n % 10 < 10 := Nat.mod_lt n (by omega)
      simp only [parseDecDigits, decDigitVal?_digitChar hlt]
      simp [hmod]
    · rename_i hdiv
      rw [ih (n / 10) (by omega)]
      have hlt : n % 10 < 10 := Nat.mod_lt n (by omega)
      simp only [parseDecDigits, decDigitVal?_digitChar hlt]
      have heq : n / 10 * 10 + n % 10 = n := by omega
      rw [heq]

theorem toDigitsCore_all_dec (fuel n : Nat) (hn : n < fuel) (ds : List Char)
    (hds : ds.all isDecDigit = true) :
    (Nat.toDigitsCore 10 fuel n ds).all isDecDigit = true := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ f ih =>
    rw [Nat.toDigitsCore.eq_2]
    dsimp only
    have hd : isDecDigit (Nat.digitChar (n % 10)) = true := isDecDigit_digitChar (Nat.mod_lt n (by omega))
    split
    · simp [hd, hds]
    · exact ih (n / 10) (by omega) _ (by simp [hd, hds])

theorem toDigitsCore_nonempty (fuel n : Nat) (hn : n < fuel) (ds : List Char) :
    Nat.toDigitsCore 10 fuel n ds ≠ [] := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ f ih =>
    rw [Nat.toDigitsCore.eq_2]
    dsimp only
    split
    · simp
    · exact ih (n / 10) (by omega) _

theorem toString_nat_props (n : Nat) :
    ∃ c cs, (toString n).toList = c :: cs ∧
      isDecDigit c = true ∧ cs.all isDecDigit = true ∧
      parseDecDigits 0 (c :: cs) = some n := by
  have hstr : (toString n).toList = Nat.toDigitsCore 10 (n + 1) n [] := by
    show (Nat.repr n).toList = Nat.toDigits 10 n
    simp [Nat.repr]
  have hne := toDigitsCore_nonempty (n + 1) n (Nat.lt_succ_self n) []
  have hall := toDigitsCore_all_dec (n + 1) n (Nat.lt_succ_self n) [] rfl
  have hparse := parseDecDigits_toDigitsCore (n + 1) n (Nat.lt_succ_self n) []
  cases h : Nat.toDigitsCore 10 (n + 1) n [] with
  | nil => exact absurd h hne
  | cons c cs =>
    rw [h] at hall hparse
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact ⟨c, cs, hstr.trans h, hall.1, hall.2, hparse⟩

theorem parseHexDigits_hexDigits_aux (k v acc : Nat) (tail : List Char) :
    parseHexDigits acc (hexDigits k v tail) =
      parseHexDigits (acc * 16 ^ k + v % 16 ^ k) tail := by
  induction k generalizing v acc tail with
  | zero => simp [hexDigits, Nat.mod_one]
  | succ k ih =>
    simp only [hexDigits]
    rw [ih (v / 16) acc (Nat.digitChar (v % 16) :: tail)]
    have hlt : v % 16 < 16 := Nat.mod_lt v (by omega)
    simp only [parseHexDigits, hexDigitVal?_digitChar hlt]
    congr 1
    have hpow : 16 ^ (k + 1) = 16 ^ k * 16 := Nat.pow_succ 16 k
    have hrem : (v / 16) % 16 ^ k * 16 + v % 16 = v % (16 ^ k * 16) := by
      have h1 : v = (v / 16) * 16 + v % 16 := (Nat.div_add_mod' v 16).symm
      have h2 : v / 16 = (v / 16 / 16 ^ k) * 16 ^ k + (v / 16) % 16 ^ k :=
        (Nat.div_add_mod' (v / 16) (16 ^ k)).symm
      have hlt2 : (v / 16) % 16 ^ k * 16 + v % 16 < 16 ^ k * 16 := by
        have := Nat.mod_lt (v / 16) (Nat.pow_pos (a := 16) (n := k) (by omega))
        omega
      have h3 : v = (v / 16 / 16 ^ k) * (16 ^ k * 16) + ((v / 16) % 16 ^ k * 16 + v % 16) := by
        calc v = (v / 16) * 16 + v % 16 := h1
          _ = ((v / 16 / 16 ^ k) * 16 ^ k + (v / 16) % 16 ^ k) * 16 + v % 16 := by rw [← h2]
          _ = (v / 16 / 16 ^ k) * (16 ^ k * 16) + ((v / 16) % 16 ^ k * 16 + v % 16) := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      have h4 : v % (16 ^ k * 16) =
          ((v / 16 / 16 ^ k) * (16 ^ k * 16) + ((v / 16) % 16 ^ k * 16 + v % 16)) % (16 ^ k * 16) :=
        congrArg (· % (16 ^ k * 16)) h3
      rw [h4, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt2]
    rw [hpow, ← hrem, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem hexDigits_all_hex (k v : Nat) (acc : List Char)
    (hacc : acc.all (fun ch => (hexDigitVal? ch).isSome) = true) :
    (hexDigits k v acc).all (fun ch => (hexDigitVal? ch).isSome) = true := by
  induction k generalizing v acc with
  | zero => exact hacc
  | succ k ih =>
    simp only [hexDigits]
    apply ih
    simp [hexDigit_isSome_digitChar (Nat.mod_lt v (by omega)), hacc]

theorem hexDigits_length (k v : Nat) (acc : List Char) :
    (hexDigits k v acc).length = k + acc.length := by
  induction k generalizing v acc with
  | zero => simp [hexDigits]
  | succ k ih =>
    simp only [hexDigits, ih, List.length_cons]
    omega

theorem two_pow_le_sixteen_pow_ceil (w : Nat) : 2 ^ w ≤ 16 ^ ((w + 3) / 4) := by
  have h1 : 16 ^ ((w + 3) / 4) = 2 ^ (4 * ((w + 3) / 4)) := by
    rw [show (16 : Nat) = 2 ^ 4 by rfl, ← Nat.pow_mul]
  rw [h1]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-! ### 3. Compositional Character-Level Lexing -/

/-- `rest` starts with a delimiter that cannot merge with a preceding identifier, number, or operator. -/
def sepHead : List Char → Prop
  | [] => True
  | c :: _ => c ∈ [' ', '\n', '\r', '\t', '(', ')', '[', ']', '{', '}', ',', ';', ':', '?']

theorem sepHead_not_identCont {c : Char} {cs : List Char} (h : sepHead (c :: cs)) :
    isIdentCont c = false := by
  simp only [sepHead, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem sepHead_not_decDigit {c : Char} {cs : List Char} (h : sepHead (c :: cs)) :
    isDecDigit c = false := by
  simp only [sepHead, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem sepHead_not_hexDigit {c : Char} {cs : List Char} (h : sepHead (c :: cs)) :
    (hexDigitVal? c).isSome = false := by
  simp only [sepHead, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem sepHead_not_quote {c : Char} {cs : List Char} (h : sepHead (c :: cs)) : c ≠ '\'' := by
  simp only [sepHead, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem scanWhile_append_stop (p : Char → Bool) (xs rest : List Char)
    (hxs : xs.all p = true) (hstop : ∀ c cs, rest = c :: cs → p c = false) :
    scanWhile p (xs ++ rest) = (xs, rest) := by
  induction xs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c cs => simp [scanWhile, hstop c cs rfl]
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hxs
    simp only [List.cons_append, scanWhile, hxs.1, ↓reduceIte, ih hxs.2]

theorem classifyWord_validIdent {s : String} (hv : validVerilogIdent s = true) :
    classifyWord s = .ident s := by
  unfold validVerilogIdent at hv
  cases h : s.toList with
  | nil => rw [h] at hv; simp at hv
  | cons c cs =>
    rw [h] at hv
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
    have hnotkw : verilog2005Keywords.contains s = false := hv.2
    unfold classifyWord
    split
    all_goals first
      | (subst_vars; exact absurd hnotkw (by decide))
      | (rw [hnotkw]; rfl)

theorem isIdentStart_not_ws {c : Char} (hc : isIdentStart c = true) : isWs c = false := by
  cases hws : isWs c
  · rfl
  · unfold isWs at hws
    simp only [Bool.or_eq_true, beq_iff_eq] at hws
    rcases hws with ((rfl | rfl) | rfl) | rfl <;> simp [isIdentStart] at hc

theorem isDecDigit_not_ws_ident {c : Char} (hc : isDecDigit c = true) :
    isWs c = false ∧ isIdentStart c = false := by
  constructor
  · cases hws : isWs c
    · rfl
    · unfold isWs at hws
      simp only [Bool.or_eq_true, beq_iff_eq] at hws
      rcases hws with ((rfl | rfl) | rfl) | rfl <;> simp [isDecDigit] at hc
  · cases hid : isIdentStart c
    · rfl
    · unfold isIdentStart at hid; unfold isDecDigit at hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hid hc
      have : 'a'.toNat = 97 ∧ 'z'.toNat = 122 ∧ 'A'.toNat = 65 ∧ 'Z'.toNat = 90 ∧
             '_'.toNat = 95 ∧ '0'.toNat = 48 ∧ '9'.toNat = 57 := by decide
      have h0 : '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat := hc
      rcases hid with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h1
      · have : 'a'.toNat ≤ c.toNat := h1; omega
      · have : 'A'.toNat ≤ c.toNat := h1; omega
      · subst h1; simp at h0

theorem tokenize_ident_append {s : String} (hv : validVerilogIdent s = true)
    (rest : List Char) (hrest : sepHead rest) :
    tokenize (s.toList ++ rest) = (tokenize rest).map (.ident s :: ·) := by
  have hv' := hv
  unfold validVerilogIdent at hv'
  cases hs : s.toList with
  | nil => rw [hs] at hv'; simp at hv'
  | cons c cs =>
    rw [hs] at hv'
    simp only [Bool.and_eq_true] at hv'
    have hstart : isIdentStart c = true := hv'.1.1
    have hcont : cs.all isIdentCont = true := hv'.1.2
    have hws := isIdentStart_not_ws hstart
    have hscan : scanWhile isIdentCont (cs ++ rest) = (cs, rest) :=
      scanWhile_append_stop isIdentCont cs rest hcont (fun c' cs' h => sepHead_not_identCont (h ▸ hrest))
    have hstr : String.ofList (c :: cs) = s := by rw [← hs, String.ofList_toList]
    simp only [List.cons_append]
    conv => lhs; rw [tokenize.eq_def]
    simp only [hws, Bool.false_eq_true, ↓reduceIte, hstart, hscan, hstr, classifyWord_validIdent hv]

theorem tokenize_nat_append (n : Nat) (rest : List Char) (hrest : sepHead rest) :
    tokenize ((toString n).toList ++ rest) = (tokenize rest).map (.natLit n :: ·) := by
  obtain ⟨c, cs, hstr, hdec, hall, hparse⟩ := toString_nat_props n
  rw [hstr, List.cons_append]
  have ⟨hws, hid⟩ := isDecDigit_not_ws_ident hdec
  have hscan : scanWhile isDecDigit (cs ++ rest) = (cs, rest) :=
    scanWhile_append_stop isDecDigit cs rest hall (fun c' cs' h => sepHead_not_decDigit (h ▸ hrest))
  have hnum : scanNumber c (cs ++ rest) = some (.natLit n, rest) := by
    unfold scanNumber
    simp only [hscan, hparse]
    cases rest with
    | nil => rfl
    | cons r1 r2 =>
      have hne : r1 ≠ '\'' := sepHead_not_quote hrest
      cases r2 with
      | nil => simp
      | cons r2a r2b =>
        split
        · rename_i hq; exact absurd (List.cons.inj hq).1 hne
        · rfl
  conv => lhs; rw [tokenize.eq_def]
  simp only [hws, hid, Bool.false_eq_true, ↓reduceIte, hdec]
  split <;> simp_all

theorem tokenize_hexLit_append (w : Nat) (hw : 0 < w) (v : Nat) (hv : v < 2 ^ w)
    (rest : List Char) (hrest : sepHead rest) :
    tokenize ((hexLit w v).toList ++ rest) = (tokenize rest).map (.sizedLit w v :: ·) := by
  have hlt16 : v < 16 ^ ((w + 3) / 4) := Nat.lt_of_lt_of_le hv (two_pow_le_sixteen_pow_ceil w)
  have hkpos : 0 < (w + 3) / 4 := by omega
  obtain ⟨c, cs, hwstr, hdec, hall, hparse⟩ := toString_nat_props w
  have ⟨hws, hid⟩ := isDecDigit_not_ws_ident hdec
  have hhd_all : (hexDigits ((w + 3) / 4) v []).all (fun ch => (hexDigitVal? ch).isSome) = true :=
    hexDigits_all_hex _ _ [] rfl
  have hhd_len : (hexDigits ((w + 3) / 4) v []).length = (w + 3) / 4 := by
    rw [hexDigits_length]; simp
  have hhd_ne : (hexDigits ((w + 3) / 4) v []).isEmpty = false := by
    cases h : hexDigits ((w + 3) / 4) v [] with
    | nil => rw [h] at hhd_len; simp at hhd_len; omega
    | cons _ _ => rfl
  have hhd_parse : parseHexDigits 0 (hexDigits ((w + 3) / 4) v []) = some v := by
    rw [parseHexDigits_hexDigits_aux, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hlt16]
    rfl
  have hstr : (hexLit w v).toList =
      (toString w).toList ++ ['\'', 'h'] ++ hexDigits ((w + 3) / 4) v [] := by
    unfold hexLit
    have h1 : (s!"{w}'h{String.ofList (hexDigits ((w + 3) / 4) v [])}").toList =
        (toString w).toList ++ "'h".toList ++ (String.ofList (hexDigits ((w + 3) / 4) v [])).toList := by
      simp [toString, String.toList_append, List.append_assoc]
    simpa [String.toList_ofList] using h1
  rw [hstr, hwstr]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hscan1 : scanWhile isDecDigit (cs ++ '\'' :: 'h' :: (hexDigits ((w + 3) / 4) v [] ++ rest)) =
      (cs, '\'' :: 'h' :: (hexDigits ((w + 3) / 4) v [] ++ rest)) :=
    scanWhile_append_stop isDecDigit cs _ hall (fun c' cs' h => by cases h; rfl)
  have hscan2 : scanWhile (fun ch => (hexDigitVal? ch).isSome) (hexDigits ((w + 3) / 4) v [] ++ rest) =
      (hexDigits ((w + 3) / 4) v [], rest) :=
    scanWhile_append_stop _ _ rest hhd_all (fun c' cs' h => sepHead_not_hexDigit (h ▸ hrest))
  have hwne : (w == 0) = false := beq_false_of_ne (by omega)
  have hnum : scanNumber c (cs ++ '\'' :: 'h' :: (hexDigits ((w + 3) / 4) v [] ++ rest)) =
      some (.sizedLit w v, rest) := by
    unfold scanNumber
    simp only [hscan1, hparse, hscan2, hwne, hhd_ne, hhd_parse, beq_self_eq_true, Bool.true_or,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, Option.map_some]
  conv => lhs; rw [tokenize.eq_def]
  simp only [hws, hid, Bool.false_eq_true, ↓reduceIte, hdec]
  split <;> simp_all

theorem tokenize_decZeroLit_append (w : Nat) (hw : 0 < w)
    (rest : List Char) (hrest : sepHead rest) :
    tokenize ((s!"{w}'d0").toList ++ rest) = (tokenize rest).map (.sizedLit w 0 :: ·) := by
  obtain ⟨c, cs, hwstr, hdec, hall, hparse⟩ := toString_nat_props w
  have ⟨hws, hid⟩ := isDecDigit_not_ws_ident hdec
  have hstr : (s!"{w}'d0").toList = (toString w).toList ++ ['\'', 'd', '0'] := by
    have : (s!"{w}'d0").toList = (toString w).toList ++ "'d0".toList := by simp [toString, String.toList_append]
    simpa using this
  rw [hstr, hwstr]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hscan1 : scanWhile isDecDigit (cs ++ '\'' :: 'd' :: '0' :: rest) =
      (cs, '\'' :: 'd' :: '0' :: rest) :=
    scanWhile_append_stop isDecDigit cs _ hall (fun c' cs' h => by cases h; rfl)
  have hscan2 : scanWhile isDecDigit ('0' :: rest) = (['0'], rest) :=
    scanWhile_append_stop isDecDigit ['0'] rest rfl (fun c' cs' h => sepHead_not_decDigit (h ▸ hrest))
  have hwne : (w == 0) = false := beq_false_of_ne (by omega)
  have hnum : scanNumber c (cs ++ '\'' :: 'd' :: '0' :: rest) = some (.sizedLit w 0, rest) := by
    unfold scanNumber
    simp only [hscan1, hparse, hscan2, hwne]
    rfl
  conv => lhs; rw [tokenize.eq_def]
  simp only [hws, hid, Bool.false_eq_true, ↓reduceIte, hdec]
  split <;> simp_all

/-- Headline round-trip theorem for `Hdl.hexLit`: printing `hexLit w c.toNat` and parsing it back via
    `parseVerilogExpr` and `evalVExpr` recovers the exact `BitVec w` for all `w > 0` and `c : BitVec w`. -/
theorem parseHexLit_hexLit (w : Nat) (hw : 0 < w) (c : BitVec w) :
    parseVerilogExpr (hexLit w c.toNat) = some (.sizedLit w c.toNat) ∧
    (∀ ty env, evalVExpr ty env w false (.sizedLit w c.toNat) = some c) := by
  constructor
  · unfold parseVerilogExpr tokenizeString
    have htok := tokenize_hexLit_append w hw c.toNat c.isLt [] trivial
    rw [List.append_nil] at htok
    simp [htok, tokenize, parseVExprTokens, parseCond, parseLogAnd, parseLogAndTail,
      parseBitOr, parseBitOrTail, parseBitXor, parseBitXorTail, parseBitAnd, parseBitAndTail,
      parseEq, parseEqTail, parseRel, parseRelTail, parseShift, parseShiftTail,
      parseAddSub, parseAddSubTail, parseUnary, parsePrimary]
  · intro ty env
    simp [evalVExpr, hw, resizeBV, BitVec.setWidth_eq, BitVec.ofNat_toNat]

/-- Exact token sequence produced by lexing `e.verilog N`. -/
def exprTokens (N : Names R W M) : {w : Nat} → Expr R W M w → List VTok
  | _, .ref x => [.ident (x.verilog N)]
  | w, .lit c => [.sizedLit w c.toNat]
  | _, .not x => [.lparen, .tilde] ++ exprTokens N x ++ [.rparen]
  | _, .and x y => [.lparen] ++ exprTokens N x ++ [.amp] ++ exprTokens N y ++ [.rparen]
  | _, .or x y => [.lparen] ++ exprTokens N x ++ [.pipe] ++ exprTokens N y ++ [.rparen]
  | _, .xor x y => [.lparen] ++ exprTokens N x ++ [.caret] ++ exprTokens N y ++ [.rparen]
  | _, .add x y => [.lparen] ++ exprTokens N x ++ [.plus] ++ exprTokens N y ++ [.rparen]
  | _, .sub x y => [.lparen] ++ exprTokens N x ++ [.minus] ++ exprTokens N y ++ [.rparen]
  | _, .eq x y => [.lparen] ++ exprTokens N x ++ [.eqEq] ++ exprTokens N y ++ [.rparen]
  | _, .ult x y => [.lparen] ++ exprTokens N x ++ [.lt] ++ exprTokens N y ++ [.rparen]
  | _, .slt x y => [.lparen, .sysSigned, .lparen] ++ exprTokens N x ++
      [.rparen, .lt, .sysSigned, .lparen] ++ exprTokens N y ++ [.rparen, .rparen]
  | _, .shl x k => [.lparen] ++ exprTokens N x ++ [.shl] ++ exprTokens N k ++ [.rparen]
  | _, .lshr x k => [.lparen] ++ exprTokens N x ++ [.shr] ++ exprTokens N k ++ [.rparen]
  | _, .ashr x k => [.sysUnsigned, .lparen, .sysSigned, .lparen] ++ exprTokens N x ++
      [.rparen, .ashr] ++ exprTokens N k ++ [.rparen]
  | _, .mux c t f => [.lparen] ++ exprTokens N c ++ [.question] ++ exprTokens N t ++
      [.colon] ++ exprTokens N f ++ [.rparen]
  | _, .bits x lo n =>
    if n = 1 then [.ident (x.verilog N), .lbracket, .natLit lo, .rbracket]
    else [.ident (x.verilog N), .lbracket, .natLit (lo + n - 1), .colon, .natLit lo, .rbracket]
  | _, .cat hi lo => [.lbrace] ++ exprTokens N hi ++ [.comma] ++ exprTokens N lo ++ [.rbrace]
  | v, .zext (w := w) x _ => [.lbrace, .sizedLit (v - w) 0, .comma, .ident (x.verilog N), .rbrace]
  | v, .sext (w := w) x _ =>
    [.lbrace, .lbrace, .natLit (v - w), .lbrace, .ident (x.verilog N), .lbracket, .natLit (w - 1),
     .rbracket, .rbrace, .rbrace, .comma, .ident (x.verilog N), .rbrace]
  | _, .read k x => [.ident (N.mem k), .lbracket] ++ exprTokens N x ++ [.rbracket]

-- Single-character and fixed-operator tokenize step lemmas
theorem tokenize_ws {c : Char} (hc : isWs c = true) (rest : List Char) :
    tokenize (c :: rest) = tokenize rest := by
  conv => lhs; rw [tokenize.eq_def]
  simp [hc]

theorem tokenize_lparen (rest : List Char) :
    tokenize ('(' :: rest) = (tokenize rest).map (.lparen :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_rparen (rest : List Char) :
    tokenize (')' :: rest) = (tokenize rest).map (.rparen :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_lbracket (rest : List Char) :
    tokenize ('[' :: rest) = (tokenize rest).map (.lbracket :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_rbracket (rest : List Char) :
    tokenize (']' :: rest) = (tokenize rest).map (.rbracket :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_lbrace (rest : List Char) :
    tokenize ('{' :: rest) = (tokenize rest).map (.lbrace :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_rbrace (rest : List Char) :
    tokenize ('}' :: rest) = (tokenize rest).map (.rbrace :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_comma (rest : List Char) :
    tokenize (',' :: rest) = (tokenize rest).map (.comma :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_semi (rest : List Char) :
    tokenize (';' :: rest) = (tokenize rest).map (.semi :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_colon (rest : List Char) :
    tokenize (':' :: rest) = (tokenize rest).map (.colon :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_question (rest : List Char) :
    tokenize ('?' :: rest) = (tokenize rest).map (.question :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_tilde (rest : List Char) :
    tokenize ('~' :: rest) = (tokenize rest).map (.tilde :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_bang (rest : List Char) :
    tokenize ('!' :: rest) = (tokenize rest).map (.bang :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_pipe (rest : List Char) :
    tokenize ('|' :: rest) = (tokenize rest).map (.pipe :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_caret (rest : List Char) :
    tokenize ('^' :: rest) = (tokenize rest).map (.caret :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_plus (rest : List Char) :
    tokenize ('+' :: rest) = (tokenize rest).map (.plus :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_minus (rest : List Char) :
    tokenize ('-' :: rest) = (tokenize rest).map (.minus :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_at (rest : List Char) :
    tokenize ('@' :: rest) = (tokenize rest).map (.at :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  rfl
theorem tokenize_amp_sp (rest : List Char) :
    tokenize ('&' :: ' ' :: rest) = (tokenize rest).map (.amp :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  simp [isWs, isIdentStart, isDecDigit, tokenize_ws]
theorem tokenize_ampAmp_sp (rest : List Char) :
    tokenize ('&' :: '&' :: ' ' :: rest) = (tokenize rest).map (.ampAmp :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  simp [isWs, isIdentStart, isDecDigit, tokenize_ws]
theorem tokenize_eq_sp (rest : List Char) :
    tokenize ('=' :: ' ' :: rest) = (tokenize rest).map (.eq :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  simp [isWs, isIdentStart, isDecDigit, tokenize_ws]
theorem tokenize_eqEq_sp (rest : List Char) :
    tokenize ('=' :: '=' :: ' ' :: rest) = (tokenize rest).map (.eqEq :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  simp [isWs, isIdentStart, isDecDigit, tokenize_ws]
theorem tokenize_lt_sp (rest : List Char) :
    tokenize ('<' :: ' ' :: rest) = (tokenize rest).map (.lt :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  simp [isWs, isIdentStart, isDecDigit, tokenize_ws]
theorem tokenize_ltEq_sp (rest : List Char) :
    tokenize ('<' :: '=' :: ' ' :: rest) = (tokenize rest).map (.ltEq :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  simp [isWs, isIdentStart, isDecDigit, tokenize_ws]
theorem tokenize_shl_sp (rest : List Char) :
    tokenize ('<' :: '<' :: ' ' :: rest) = (tokenize rest).map (.shl :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  simp [isWs, isIdentStart, isDecDigit, tokenize_ws]
theorem tokenize_shr_sp (rest : List Char) :
    tokenize ('>' :: '>' :: ' ' :: rest) = (tokenize rest).map (.shr :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  simp [isWs, isIdentStart, isDecDigit, tokenize_ws]
theorem tokenize_ashr_sp (rest : List Char) :
    tokenize ('>' :: '>' :: '>' :: ' ' :: rest) = (tokenize rest).map (.ashr :: ·) := by
  conv => lhs; rw [tokenize.eq_def]
  simp [isWs, isIdentStart, isDecDigit, tokenize_ws]
theorem tokenize_sysSigned_lparen (rest : List Char) :
    tokenize ('$' :: 's' :: 'i' :: 'g' :: 'n' :: 'e' :: 'd' :: '(' :: rest) =
      (tokenize rest).map (fun ts => .sysSigned :: .lparen :: ts) := by
  conv => lhs; rw [tokenize.eq_def]
  have hs : scanWhile isIdentCont ('s' :: 'i' :: 'g' :: 'n' :: 'e' :: 'd' :: '(' :: rest) =
      (['s', 'i', 'g', 'n', 'e', 'd'], '(' :: rest) :=
    scanWhile_append_stop isIdentCont ['s', 'i', 'g', 'n', 'e', 'd'] ('(' :: rest) rfl (fun _ _ h => by cases h; rfl)
  have h1 : isWs '$' = false := rfl
  have h2 : isIdentStart '$' = false := rfl
  have h3 : isDecDigit '$' = false := rfl
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hs]
  simp [tokenize_lparen, Function.comp_def]
theorem tokenize_sysUnsigned_lparen (rest : List Char) :
    tokenize ('$' :: 'u' :: 'n' :: 's' :: 'i' :: 'g' :: 'n' :: 'e' :: 'd' :: '(' :: rest) =
      (tokenize rest).map (fun ts => .sysUnsigned :: .lparen :: ts) := by
  conv => lhs; rw [tokenize.eq_def]
  have hs : scanWhile isIdentCont ('u' :: 'n' :: 's' :: 'i' :: 'g' :: 'n' :: 'e' :: 'd' :: '(' :: rest) =
      (['u', 'n', 's', 'i', 'g', 'n', 'e', 'd'], '(' :: rest) :=
    scanWhile_append_stop isIdentCont ['u', 'n', 's', 'i', 'g', 'n', 'e', 'd'] ('(' :: rest) rfl (fun _ _ h => by cases h; rfl)
  have h1 : isWs '$' = false := rfl
  have h2 : isIdentStart '$' = false := rfl
  have h3 : isDecDigit '$' = false := rfl
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hs]
  simp [tokenize_lparen, Function.comp_def]

theorem option_map_append_cons {α : Type} (o : Option (List α)) (a : α) (l : List α) :
    (o.map (l ++ ·)).map (a :: ·) = o.map ((a :: l) ++ ·) := by
  cases o <;> rfl

theorem option_map_append_append {α : Type} (o : Option (List α)) (l₁ l₂ : List α) :
    (o.map (l₂ ++ ·)).map (l₁ ++ ·) = o.map ((l₁ ++ l₂) ++ ·) := by
  cases o <;> simp [List.append_assoc]

/-- Compositional lexing theorem for all 20 constructors of `Expr.verilog`. -/
theorem tokenize_expr_append {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) {w : Nat} (e : Expr R W M w) (he : e.printable = true)
    (rest : List Char) (hrest : sepHead rest) :
    tokenize ((e.verilog N).toList ++ rest) = (tokenize rest).map (exprTokens N e ++ ·) := by
  induction e generalizing rest with
  | ref x =>
    simp only [Expr.verilog, exprTokens]
    exact tokenize_ident_append (hN.ref_valid x) rest hrest
  | lit c =>
    rename_i w
    simp only [Expr.printable, decide_eq_true_eq] at he
    simp only [Expr.verilog, exprTokens]
    exact tokenize_hexLit_append w he c.toNat c.isLt rest hrest
  | not x ih =>
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ('(' :: '~' :: ((x.verilog N).toList ++ ')' :: rest)) = _
    rw [tokenize_lparen, tokenize_tilde, ih he (')' :: rest) (by simp [sepHead]), tokenize_rparen]
    cases tokenize rest <;> simp
  | and x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ('(' :: ((x.verilog N).toList ++ ' ' :: '&' :: ' ' :: ((y.verilog N).toList ++ ')' :: rest))) = _
    rw [tokenize_lparen, ihx he.1 _ (by simp [sepHead]), tokenize_ws rfl, tokenize_amp_sp,
      ihy he.2 _ (by simp [sepHead]), tokenize_rparen]
    cases tokenize rest <;> simp
  | or x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ('(' :: ((x.verilog N).toList ++ ' ' :: '|' :: ' ' :: ((y.verilog N).toList ++ ')' :: rest))) = _
    rw [tokenize_lparen, ihx he.1 _ (by simp [sepHead]), tokenize_ws rfl, tokenize_pipe,
      tokenize_ws rfl, ihy he.2 _ (by simp [sepHead]), tokenize_rparen]
    cases tokenize rest <;> simp
  | xor x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ('(' :: ((x.verilog N).toList ++ ' ' :: '^' :: ' ' :: ((y.verilog N).toList ++ ')' :: rest))) = _
    rw [tokenize_lparen, ihx he.1 _ (by simp [sepHead]), tokenize_ws rfl, tokenize_caret,
      tokenize_ws rfl, ihy he.2 _ (by simp [sepHead]), tokenize_rparen]
    cases tokenize rest <;> simp
  | add x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ('(' :: ((x.verilog N).toList ++ ' ' :: '+' :: ' ' :: ((y.verilog N).toList ++ ')' :: rest))) = _
    rw [tokenize_lparen, ihx he.1 _ (by simp [sepHead]), tokenize_ws rfl, tokenize_plus,
      tokenize_ws rfl, ihy he.2 _ (by simp [sepHead]), tokenize_rparen]
    cases tokenize rest <;> simp
  | sub x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ('(' :: ((x.verilog N).toList ++ ' ' :: '-' :: ' ' :: ((y.verilog N).toList ++ ')' :: rest))) = _
    rw [tokenize_lparen, ihx he.1 _ (by simp [sepHead]), tokenize_ws rfl, tokenize_minus,
      tokenize_ws rfl, ihy he.2 _ (by simp [sepHead]), tokenize_rparen]
    cases tokenize rest <;> simp
  | eq x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ('(' :: ((x.verilog N).toList ++ ' ' :: '=' :: '=' :: ' ' :: ((y.verilog N).toList ++ ')' :: rest))) = _
    rw [tokenize_lparen, ihx he.1 _ (by simp [sepHead]), tokenize_ws rfl, tokenize_eqEq_sp,
      ihy he.2 _ (by simp [sepHead]), tokenize_rparen]
    cases tokenize rest <;> simp
  | ult x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ('(' :: ((x.verilog N).toList ++ ' ' :: '<' :: ' ' :: ((y.verilog N).toList ++ ')' :: rest))) = _
    rw [tokenize_lparen, ihx he.1 _ (by simp [sepHead]), tokenize_ws rfl, tokenize_lt_sp,
      ihy he.2 _ (by simp [sepHead]), tokenize_rparen]
    cases tokenize rest <;> simp
  | slt x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ('(' :: '$' :: 's' :: 'i' :: 'g' :: 'n' :: 'e' :: 'd' :: '(' ::
      ((x.verilog N).toList ++ ')' :: ' ' :: '<' :: ' ' :: '$' :: 's' :: 'i' :: 'g' :: 'n' :: 'e' :: 'd' :: '(' ::
      ((y.verilog N).toList ++ ')' :: ')' :: rest))) = _
    rw [tokenize_lparen, tokenize_sysSigned_lparen, ihx he.1 _ (by simp [sepHead]),
      tokenize_rparen, tokenize_ws rfl, tokenize_lt_sp, tokenize_sysSigned_lparen,
      ihy he.2 _ (by simp [sepHead]), tokenize_rparen, tokenize_rparen]
    cases tokenize rest <;> simp
  | shl x k ihx ihk =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ('(' :: ((x.verilog N).toList ++ ' ' :: '<' :: '<' :: ' ' :: ((k.verilog N).toList ++ ')' :: rest))) = _
    rw [tokenize_lparen, ihx he.1 _ (by simp [sepHead]), tokenize_ws rfl, tokenize_shl_sp,
      ihk he.2 _ (by simp [sepHead]), tokenize_rparen]
    cases tokenize rest <;> simp
  | lshr x k ihx ihk =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ('(' :: ((x.verilog N).toList ++ ' ' :: '>' :: '>' :: ' ' :: ((k.verilog N).toList ++ ')' :: rest))) = _
    rw [tokenize_lparen, ihx he.1 _ (by simp [sepHead]), tokenize_ws rfl, tokenize_shr_sp,
      ihk he.2 _ (by simp [sepHead]), tokenize_rparen]
    cases tokenize rest <;> simp
  | ashr x k ihx ihk =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ('$' :: 'u' :: 'n' :: 's' :: 'i' :: 'g' :: 'n' :: 'e' :: 'd' :: '(' ::
      '$' :: 's' :: 'i' :: 'g' :: 'n' :: 'e' :: 'd' :: '(' ::
      ((x.verilog N).toList ++ ')' :: ' ' :: '>' :: '>' :: '>' :: ' ' :: ((k.verilog N).toList ++ ')' :: rest))) = _
    rw [tokenize_sysUnsigned_lparen, tokenize_sysSigned_lparen, ihx he.1 _ (by simp [sepHead]),
      tokenize_rparen, tokenize_ws rfl, tokenize_ashr_sp, ihk he.2 _ (by simp [sepHead]),
      tokenize_rparen]
    cases tokenize rest <;> simp
  | mux c t f ihc iht ihf =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ('(' :: ((c.verilog N).toList ++ ' ' :: '?' :: ' ' ::
      ((t.verilog N).toList ++ ' ' :: ':' :: ' ' :: ((f.verilog N).toList ++ ')' :: rest)))) = _
    rw [tokenize_lparen, ihc he.1.1 _ (by simp [sepHead]), tokenize_ws rfl, tokenize_question,
      tokenize_ws rfl, iht he.1.2 _ (by simp [sepHead]), tokenize_ws rfl, tokenize_colon,
      tokenize_ws rfl, ihf he.2 _ (by simp [sepHead]), tokenize_rparen]
    cases tokenize rest <;> simp
  | bits x lo n =>
    simp only [Expr.verilog, exprTokens]
    split
    · simp only [String.toList_append, List.append_assoc]
      change tokenize ((x.verilog N).toList ++ ('[' :: ((toString lo).toList ++ ']' :: rest))) = _
      rw [tokenize_ident_append (hN.ref_valid x) _ (by simp [sepHead]), tokenize_lbracket,
        tokenize_nat_append lo _ (by simp [sepHead]), tokenize_rbracket]
      cases tokenize rest <;> simp
    · simp only [String.toList_append, List.append_assoc]
      change tokenize ((x.verilog N).toList ++ ('[' :: ((toString (lo + n - 1)).toList ++
        (':' :: ((toString lo).toList ++ ']' :: rest))))) = _
      rw [tokenize_ident_append (hN.ref_valid x) _ (by simp [sepHead]), tokenize_lbracket,
        tokenize_nat_append (lo + n - 1) _ (by simp [sepHead]), tokenize_colon,
        tokenize_nat_append lo _ (by simp [sepHead]), tokenize_rbracket]
      cases tokenize rest <;> simp
  | cat hi lo ihh ihl =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ('{' :: ((hi.verilog N).toList ++ ',' :: ' ' :: ((lo.verilog N).toList ++ '}' :: rest))) = _
    rw [tokenize_lbrace, ihh he.1 _ (by simp [sepHead]), tokenize_comma, tokenize_ws rfl,
      ihl he.2 _ (by simp [sepHead]), tokenize_rbrace]
    cases tokenize rest <;> simp
  | zext x v =>
    rename_i w
    simp only [Expr.printable, decide_eq_true_eq] at he
    simp only [Expr.verilog, exprTokens]
    have hstr : (s!"\{{v - w}'d0, {x.verilog N}}").toList =
        '{' :: ((s!"{v - w}'d0").toList ++ ',' :: ' ' :: ((x.verilog N).toList ++ ['}'])) := by
      have h1 : (s!"\{{v - w}'d0, {x.verilog N}}").toList =
          "{".toList ++ (toString (v - w)).toList ++ "'d0, ".toList ++ (x.verilog N).toList ++ "}".toList := by
        simp [toString, String.toList_append, List.append_assoc]
      have h2 : (s!"{v - w}'d0").toList = (toString (v - w)).toList ++ "'d0".toList := by
        simp [toString, String.toList_append]
      rw [h1, h2]
      simp [List.append_assoc]
    rw [hstr]
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    rw [tokenize_lbrace, tokenize_decZeroLit_append (v - w) (by omega) _ (by simp [sepHead]),
      tokenize_comma, tokenize_ws rfl, tokenize_ident_append (hN.ref_valid x) _ (by simp [sepHead]),
      tokenize_rbrace]
    cases tokenize rest <;> rfl
  | sext x v =>
    rename_i w
    simp only [Expr.printable, decide_eq_true_eq] at he
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ('{' :: '{' :: ((toString (v - w)).toList ++ '{' :: ((x.verilog N).toList ++
      '[' :: ((toString (w - 1)).toList ++ ']' :: '}' :: '}' :: ',' :: ' ' :: ((x.verilog N).toList ++ '}' :: rest))))) = _
    rw [tokenize_lbrace, tokenize_lbrace, tokenize_nat_append (v - w) _ (by simp [sepHead]),
      tokenize_lbrace, tokenize_ident_append (hN.ref_valid x) _ (by simp [sepHead]),
      tokenize_lbracket, tokenize_nat_append (w - 1) _ (by simp [sepHead]),
      tokenize_rbracket, tokenize_rbrace, tokenize_rbrace, tokenize_comma, tokenize_ws rfl,
      tokenize_ident_append (hN.ref_valid x) _ (by simp [sepHead]), tokenize_rbrace]
    cases tokenize rest <;> simp
  | read k x ih =>
    simp only [Expr.verilog, exprTokens, String.toList_append, List.append_assoc]
    change tokenize ((N.mem k).toList ++ ('[' :: ((x.verilog N).toList ++ ']' :: rest))) = _
    rw [tokenize_ident_append (hN.mem_valid k) _ (by simp [sepHead]), tokenize_lbracket,
      ih he _ (by simp [sepHead]), tokenize_rbracket]
    cases tokenize rest <;> simp

/-! ### 4. Compositional Recursive-Descent Parsing (`parseExpr_verilog`, `parseModule_verilog`) -/

/-- Exact Verilog-2005 AST produced by parsing `e.verilog N`. -/
def exprToVExpr (N : Names R W M) : {w : Nat} → Expr R W M w → VExpr
  | _, .ref x => .ident (x.verilog N)
  | w, .lit c => .sizedLit w c.toNat
  | _, .not x => .unOp .bitNot (exprToVExpr N x)
  | _, .and x y => .binOp .bitAnd (exprToVExpr N x) (exprToVExpr N y)
  | _, .or x y => .binOp .bitOr (exprToVExpr N x) (exprToVExpr N y)
  | _, .xor x y => .binOp .bitXor (exprToVExpr N x) (exprToVExpr N y)
  | _, .add x y => .binOp .add (exprToVExpr N x) (exprToVExpr N y)
  | _, .sub x y => .binOp .sub (exprToVExpr N x) (exprToVExpr N y)
  | _, .eq x y => .binOp .eq (exprToVExpr N x) (exprToVExpr N y)
  | _, .ult x y => .binOp .lt (exprToVExpr N x) (exprToVExpr N y)
  | _, .slt x y => .binOp .lt (.signed (exprToVExpr N x)) (.signed (exprToVExpr N y))
  | _, .shl x k => .binOp .shl (exprToVExpr N x) (exprToVExpr N k)
  | _, .lshr x k => .binOp .lshr (exprToVExpr N x) (exprToVExpr N k)
  | _, .ashr x k => .unsigned (.binOp .ashr (.signed (exprToVExpr N x)) (exprToVExpr N k))
  | _, .mux c t f => .cond (exprToVExpr N c) (exprToVExpr N t) (exprToVExpr N f)
  | _, .bits x lo n =>
    if n = 1 then .index (x.verilog N) (.natLit lo)
    else .slice (x.verilog N) (lo + n - 1) lo
  | _, .cat hi lo => .concat (exprToVExpr N hi) (exprToVExpr N lo)
  | v, .zext (w := w) x _ => .concat (.sizedLit (v - w) 0) (.ident (x.verilog N))
  | v, .sext (w := w) x _ =>
    .concat (.repl (v - w) (.index (x.verilog N) (.natLit (w - 1)))) (.ident (x.verilog N))
  | _, .read k x => .index (N.mem k) (exprToVExpr N x)

/-- Token list head cannot continue a primary or infix expression. -/
def notInfixTok : List VTok → Prop
  | [] => True
  | t :: _ =>
    t ≠ .lbracket ∧ t ≠ .plus ∧ t ≠ .minus ∧ t ≠ .shl ∧ t ≠ .shr ∧ t ≠ .ashr ∧
    t ≠ .lt ∧ t ≠ .eqEq ∧ t ≠ .amp ∧ t ≠ .caret ∧ t ≠ .pipe ∧ t ≠ .ampAmp ∧ t ≠ .question

theorem notInfix_rparen (r : List VTok) : notInfixTok (.rparen :: r) := by
  simp [notInfixTok]
theorem notInfix_rbracket (r : List VTok) : notInfixTok (.rbracket :: r) := by
  simp [notInfixTok]
theorem notInfix_rbrace (r : List VTok) : notInfixTok (.rbrace :: r) := by
  simp [notInfixTok]
theorem notInfix_comma (r : List VTok) : notInfixTok (.comma :: r) := by
  simp [notInfixTok]
theorem notInfix_semi (r : List VTok) : notInfixTok (.semi :: r) := by
  simp [notInfixTok]
theorem notInfix_colon (r : List VTok) : notInfixTok (.colon :: r) := by
  simp [notInfixTok]

/-- `exprTokens N e` never starts with `~`, `!`, or an unsized `natLit`. -/
theorem exprTokens_head_safe (N : Names R W M) {w : Nat} (e : Expr R W M w) :
    ∃ t ts, exprTokens N e = t :: ts ∧ t ≠ .tilde ∧ t ≠ .bang ∧ (∀ n, t ≠ .natLit n) := by
  cases e with
  | bits x lo n =>
    unfold exprTokens
    split <;> exact ⟨_, _, rfl, (fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h)⟩
  | _ => exact ⟨_, _, rfl, (fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h)⟩

theorem parseUnary_of_primary {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (ht : ∀ r, ts ≠ .tilde :: r ∧ ts ≠ .bang :: r)
    (hp : parsePrimary (fuel + 1) ts = some (e, rest)) :
    parseUnary (fuel + 1) ts = some (e, rest) := by
  cases ts with
  | nil => simp [parsePrimary] at hp
  | cons t r =>
    have ⟨h1, h2⟩ := ht r
    have ht1 : t ≠ .tilde := fun h => h1 (h ▸ rfl)
    have ht2 : t ≠ .bang := fun h => h2 (h ▸ rfl)
    cases t <;> first | exact absurd rfl ht1 | exact absurd rfl ht2 | simpa [parseUnary] using hp

theorem parseAddSubTail_stop (fuel : Nat) (e : VExpr) {rest : List VTok}
    (h1 : ∀ r, rest ≠ .plus :: r) (h2 : ∀ r, rest ≠ .minus :: r) :
    parseAddSubTail fuel e rest = some (e, rest) := by
  cases fuel with
  | zero => simp [parseAddSubTail]
  | succ f =>
    cases rest with
    | nil => simp [parseAddSubTail]
    | cons t r =>
      cases t <;> first | exact absurd rfl (h1 r) | exact absurd rfl (h2 r) | simp [parseAddSubTail]

theorem parseShiftTail_stop (fuel : Nat) (e : VExpr) {rest : List VTok}
    (h1 : ∀ r, rest ≠ .shl :: r) (h2 : ∀ r, rest ≠ .shr :: r) (h3 : ∀ r, rest ≠ .ashr :: r) :
    parseShiftTail fuel e rest = some (e, rest) := by
  cases fuel with
  | zero => simp [parseShiftTail]
  | succ f =>
    cases rest with
    | nil => simp [parseShiftTail]
    | cons t r =>
      cases t <;> first | exact absurd rfl (h1 r) | exact absurd rfl (h2 r) | exact absurd rfl (h3 r) | simp [parseShiftTail]

theorem parseRelTail_stop (fuel : Nat) (e : VExpr) {rest : List VTok}
    (h1 : ∀ r, rest ≠ .lt :: r) :
    parseRelTail fuel e rest = some (e, rest) := by
  cases fuel with
  | zero => simp [parseRelTail]
  | succ f =>
    cases rest with
    | nil => simp [parseRelTail]
    | cons t r =>
      cases t <;> first | exact absurd rfl (h1 r) | simp [parseRelTail]

theorem parseEqTail_stop (fuel : Nat) (e : VExpr) {rest : List VTok}
    (h1 : ∀ r, rest ≠ .eqEq :: r) :
    parseEqTail fuel e rest = some (e, rest) := by
  cases fuel with
  | zero => simp [parseEqTail]
  | succ f =>
    cases rest with
    | nil => simp [parseEqTail]
    | cons t r =>
      cases t <;> first | exact absurd rfl (h1 r) | simp [parseEqTail]

theorem parseBitAndTail_stop (fuel : Nat) (e : VExpr) {rest : List VTok}
    (h1 : ∀ r, rest ≠ .amp :: r) :
    parseBitAndTail fuel e rest = some (e, rest) := by
  cases fuel with
  | zero => simp [parseBitAndTail]
  | succ f =>
    cases rest with
    | nil => simp [parseBitAndTail]
    | cons t r =>
      cases t <;> first | exact absurd rfl (h1 r) | simp [parseBitAndTail]

theorem parseBitXorTail_stop (fuel : Nat) (e : VExpr) {rest : List VTok}
    (h1 : ∀ r, rest ≠ .caret :: r) :
    parseBitXorTail fuel e rest = some (e, rest) := by
  cases fuel with
  | zero => simp [parseBitXorTail]
  | succ f =>
    cases rest with
    | nil => simp [parseBitXorTail]
    | cons t r =>
      cases t <;> first | exact absurd rfl (h1 r) | simp [parseBitXorTail]

theorem parseBitOrTail_stop (fuel : Nat) (e : VExpr) {rest : List VTok}
    (h1 : ∀ r, rest ≠ .pipe :: r) :
    parseBitOrTail fuel e rest = some (e, rest) := by
  cases fuel with
  | zero => simp [parseBitOrTail]
  | succ f =>
    cases rest with
    | nil => simp [parseBitOrTail]
    | cons t r =>
      cases t <;> first | exact absurd rfl (h1 r) | simp [parseBitOrTail]

theorem parseLogAndTail_stop (fuel : Nat) (e : VExpr) {rest : List VTok}
    (h1 : ∀ r, rest ≠ .ampAmp :: r) :
    parseLogAndTail fuel e rest = some (e, rest) := by
  cases fuel with
  | zero => simp [parseLogAndTail]
  | succ f =>
    cases rest with
    | nil => simp [parseLogAndTail]
    | cons t r =>
      cases t <;> first | exact absurd rfl (h1 r) | simp [parseLogAndTail]

theorem parseCond_of_unary {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (hu : parseUnary (fuel + 1) ts = some (e, rest))
    (hstop : notInfixTok rest) :
    parseCond (fuel + 1) ts = some (e, rest) := by
  have hplus : ∀ r, rest ≠ .plus :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.1 rfl
  have hminus : ∀ r, rest ≠ .minus :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.1 rfl
  have hshl : ∀ r, rest ≠ .shl :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.1 rfl
  have hshr : ∀ r, rest ≠ .shr :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.1 rfl
  have hashr : ∀ r, rest ≠ .ashr :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.1 rfl
  have hlt : ∀ r, rest ≠ .lt :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.2.1 rfl
  have heq : ∀ r, rest ≠ .eqEq :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.2.2.1 rfl
  have hamp : ∀ r, rest ≠ .amp :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.2.2.2.1 rfl
  have hcar : ∀ r, rest ≠ .caret :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.2.2.2.2.1 rfl
  have hpip : ∀ r, rest ≠ .pipe :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.2.2.2.2.2.1 rfl
  have haa : ∀ r, rest ≠ .ampAmp :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  have hq : ∀ r, rest ≠ .question :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.2.2.2.2.2.2.2 rfl
  simp only [parseCond, parseLogAnd, parseBitOr, parseBitXor, parseBitAnd, parseEq, parseRel,
    parseShift, parseAddSub, hu, bind, Option.bind,
    parseAddSubTail_stop fuel e hplus hminus,
    parseShiftTail_stop fuel e hshl hshr hashr,
    parseRelTail_stop fuel e hlt,
    parseEqTail_stop fuel e heq,
    parseBitAndTail_stop fuel e hamp,
    parseBitXorTail_stop fuel e hcar,
    parseBitOrTail_stop fuel e hpip,
    parseLogAndTail_stop fuel e haa]

theorem parseCond_of_primary {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (ht : ∀ r, ts ≠ .tilde :: r ∧ ts ≠ .bang :: r)
    (hp : parsePrimary (fuel + 1) ts = some (e, rest))
    (hstop : notInfixTok rest) :
    parseCond (fuel + 1) ts = some (e, rest) :=
  parseCond_of_unary (parseUnary_of_primary ht hp) hstop

theorem parseCond_of_logAnd {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (h : parseLogAnd (fuel + 1) ts = some (e, rest)) (hstop : notInfixTok rest) :
    parseCond (fuel + 1) ts = some (e, rest) := by
  have _hq : ∀ r, rest ≠ .question :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.2.2.2.2.2.2.2 rfl
  simp only [parseCond, h, bind, Option.bind]

theorem parseCond_of_bitOr {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (h : parseBitOr (fuel + 1) ts = some (e, rest)) (hstop : notInfixTok rest) :
    parseCond (fuel + 1) ts = some (e, rest) := by
  have haa : ∀ r, rest ≠ .ampAmp :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  exact parseCond_of_logAnd (by simp only [parseLogAnd, h, bind, Option.bind, parseLogAndTail_stop fuel e haa]) hstop

theorem parseCond_of_bitXor {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (h : parseBitXor (fuel + 1) ts = some (e, rest)) (hstop : notInfixTok rest) :
    parseCond (fuel + 1) ts = some (e, rest) := by
  have hpip : ∀ r, rest ≠ .pipe :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.2.2.2.2.2.1 rfl
  exact parseCond_of_bitOr (by simp only [parseBitOr, h, bind, Option.bind, parseBitOrTail_stop fuel e hpip]) hstop

theorem parseCond_of_bitAnd {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (h : parseBitAnd (fuel + 1) ts = some (e, rest)) (hstop : notInfixTok rest) :
    parseCond (fuel + 1) ts = some (e, rest) := by
  have hcar : ∀ r, rest ≠ .caret :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.2.2.2.2.1 rfl
  exact parseCond_of_bitXor (by simp only [parseBitXor, h, bind, Option.bind, parseBitXorTail_stop fuel e hcar]) hstop

theorem parseCond_of_eq {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (h : parseEq (fuel + 1) ts = some (e, rest)) (hstop : notInfixTok rest) :
    parseCond (fuel + 1) ts = some (e, rest) := by
  have hamp : ∀ r, rest ≠ .amp :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.2.2.2.1 rfl
  exact parseCond_of_bitAnd (by simp only [parseBitAnd, h, bind, Option.bind, parseBitAndTail_stop fuel e hamp]) hstop

theorem parseCond_of_rel {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (h : parseRel (fuel + 1) ts = some (e, rest)) (hstop : notInfixTok rest) :
    parseCond (fuel + 1) ts = some (e, rest) := by
  have heq : ∀ r, rest ≠ .eqEq :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.2.2.1 rfl
  exact parseCond_of_eq (by simp only [parseEq, h, bind, Option.bind, parseEqTail_stop fuel e heq]) hstop

theorem parseCond_of_shift {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (h : parseShift (fuel + 1) ts = some (e, rest)) (hstop : notInfixTok rest) :
    parseCond (fuel + 1) ts = some (e, rest) := by
  have hlt : ∀ r, rest ≠ .lt :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.2.1 rfl
  exact parseCond_of_rel (by simp only [parseRel, h, bind, Option.bind, parseRelTail_stop fuel e hlt]) hstop

theorem parseCond_of_addSub {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (h : parseAddSub (fuel + 1) ts = some (e, rest)) (hstop : notInfixTok rest) :
    parseCond (fuel + 1) ts = some (e, rest) := by
  have hshl : ∀ r, rest ≠ .shl :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.1 rfl
  have hshr : ∀ r, rest ≠ .shr :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.1 rfl
  have hashr : ∀ r, rest ≠ .ashr :: r := fun r hr => by rw [hr] at hstop; exact hstop.2.2.2.2.2.1 rfl
  exact parseCond_of_shift (by simp only [parseShift, h, bind, Option.bind, parseShiftTail_stop fuel e hshl hshr hashr]) hstop

theorem parseAddSub_of_unary {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (hu : parseUnary (fuel + 1) ts = some (e, rest))
    (h1 : ∀ r, rest ≠ .plus :: r) (h2 : ∀ r, rest ≠ .minus :: r) :
    parseAddSub (fuel + 1) ts = some (e, rest) := by
  simp only [parseAddSub, hu, bind, Option.bind, parseAddSubTail_stop fuel e h1 h2]

theorem parseShift_of_unary {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (hu : parseUnary (fuel + 1) ts = some (e, rest))
    (h1 : ∀ r, rest ≠ .plus :: r) (h2 : ∀ r, rest ≠ .minus :: r)
    (h3 : ∀ r, rest ≠ .shl :: r) (h4 : ∀ r, rest ≠ .shr :: r) (h5 : ∀ r, rest ≠ .ashr :: r) :
    parseShift (fuel + 1) ts = some (e, rest) := by
  simp only [parseShift, parseAddSub_of_unary hu h1 h2, bind, Option.bind,
    parseShiftTail_stop fuel e h3 h4 h5]

theorem parseRel_of_unary {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (hu : parseUnary (fuel + 1) ts = some (e, rest))
    (h1 : ∀ r, rest ≠ .plus :: r) (h2 : ∀ r, rest ≠ .minus :: r)
    (h3 : ∀ r, rest ≠ .shl :: r) (h4 : ∀ r, rest ≠ .shr :: r) (h5 : ∀ r, rest ≠ .ashr :: r)
    (h6 : ∀ r, rest ≠ .lt :: r) :
    parseRel (fuel + 1) ts = some (e, rest) := by
  simp only [parseRel, parseShift_of_unary hu h1 h2 h3 h4 h5, bind, Option.bind,
    parseRelTail_stop fuel e h6]

theorem parseEq_of_unary {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (hu : parseUnary (fuel + 1) ts = some (e, rest))
    (h1 : ∀ r, rest ≠ .plus :: r) (h2 : ∀ r, rest ≠ .minus :: r)
    (h3 : ∀ r, rest ≠ .shl :: r) (h4 : ∀ r, rest ≠ .shr :: r) (h5 : ∀ r, rest ≠ .ashr :: r)
    (h6 : ∀ r, rest ≠ .lt :: r) (h7 : ∀ r, rest ≠ .eqEq :: r) :
    parseEq (fuel + 1) ts = some (e, rest) := by
  simp only [parseEq, parseRel_of_unary hu h1 h2 h3 h4 h5 h6, bind, Option.bind,
    parseEqTail_stop fuel e h7]

theorem parseBitAnd_of_unary {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (hu : parseUnary (fuel + 1) ts = some (e, rest))
    (h1 : ∀ r, rest ≠ .plus :: r) (h2 : ∀ r, rest ≠ .minus :: r)
    (h3 : ∀ r, rest ≠ .shl :: r) (h4 : ∀ r, rest ≠ .shr :: r) (h5 : ∀ r, rest ≠ .ashr :: r)
    (h6 : ∀ r, rest ≠ .lt :: r) (h7 : ∀ r, rest ≠ .eqEq :: r) (h8 : ∀ r, rest ≠ .amp :: r) :
    parseBitAnd (fuel + 1) ts = some (e, rest) := by
  simp only [parseBitAnd, parseEq_of_unary hu h1 h2 h3 h4 h5 h6 h7, bind, Option.bind,
    parseBitAndTail_stop fuel e h8]

theorem parseBitXor_of_unary {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (hu : parseUnary (fuel + 1) ts = some (e, rest))
    (h1 : ∀ r, rest ≠ .plus :: r) (h2 : ∀ r, rest ≠ .minus :: r)
    (h3 : ∀ r, rest ≠ .shl :: r) (h4 : ∀ r, rest ≠ .shr :: r) (h5 : ∀ r, rest ≠ .ashr :: r)
    (h6 : ∀ r, rest ≠ .lt :: r) (h7 : ∀ r, rest ≠ .eqEq :: r) (h8 : ∀ r, rest ≠ .amp :: r)
    (h9 : ∀ r, rest ≠ .caret :: r) :
    parseBitXor (fuel + 1) ts = some (e, rest) := by
  simp only [parseBitXor, parseBitAnd_of_unary hu h1 h2 h3 h4 h5 h6 h7 h8, bind, Option.bind,
    parseBitXorTail_stop fuel e h9]

theorem parseBitOr_of_unary {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (hu : parseUnary (fuel + 1) ts = some (e, rest))
    (h1 : ∀ r, rest ≠ .plus :: r) (h2 : ∀ r, rest ≠ .minus :: r)
    (h3 : ∀ r, rest ≠ .shl :: r) (h4 : ∀ r, rest ≠ .shr :: r) (h5 : ∀ r, rest ≠ .ashr :: r)
    (h6 : ∀ r, rest ≠ .lt :: r) (h7 : ∀ r, rest ≠ .eqEq :: r) (h8 : ∀ r, rest ≠ .amp :: r)
    (h9 : ∀ r, rest ≠ .caret :: r) (h10 : ∀ r, rest ≠ .pipe :: r) :
    parseBitOr (fuel + 1) ts = some (e, rest) := by
  simp only [parseBitOr, parseBitXor_of_unary hu h1 h2 h3 h4 h5 h6 h7 h8 h9, bind, Option.bind,
    parseBitOrTail_stop fuel e h10]

theorem parseLogAnd_of_unary {fuel : Nat} {ts : List VTok} {e : VExpr} {rest : List VTok}
    (hu : parseUnary (fuel + 1) ts = some (e, rest))
    (h1 : ∀ r, rest ≠ .plus :: r) (h2 : ∀ r, rest ≠ .minus :: r)
    (h3 : ∀ r, rest ≠ .shl :: r) (h4 : ∀ r, rest ≠ .shr :: r) (h5 : ∀ r, rest ≠ .ashr :: r)
    (h6 : ∀ r, rest ≠ .lt :: r) (h7 : ∀ r, rest ≠ .eqEq :: r) (h8 : ∀ r, rest ≠ .amp :: r)
    (h9 : ∀ r, rest ≠ .caret :: r) (h10 : ∀ r, rest ≠ .pipe :: r) (h11 : ∀ r, rest ≠ .ampAmp :: r) :
    parseLogAnd (fuel + 1) ts = some (e, rest) := by
  simp only [parseLogAnd, parseBitOr_of_unary hu h1 h2 h3 h4 h5 h6 h7 h8 h9 h10, bind, Option.bind,
    parseLogAndTail_stop fuel e h11]

/-- Compositional parsing theorem: `parsePrimary` parses `exprTokens N e ++ rest` to `exprToVExpr N e`. -/
theorem parsePrimary_exprTokens (N : Names R W M) {w : Nat} (e : Expr R W M w) :
    ∀ (fuel : Nat) (rest : List VTok),
      (exprTokens N e).length ≤ fuel →
      (∀ r, rest ≠ .lbracket :: r) →
      parsePrimary fuel (exprTokens N e ++ rest) = some (exprToVExpr N e, rest) := by
  induction e with
  | ref x =>
    intro fuel rest hfuel hrest
    cases fuel with
    | zero => simp [exprTokens] at hfuel
    | succ f =>
      simp only [exprTokens, List.singleton_append, exprToVExpr]
      cases rest with
      | nil => simp [parsePrimary]
      | cons t r =>
        cases t <;> first | exact absurd rfl (hrest r) | simp [parsePrimary]
  | lit c =>
    intro fuel rest hfuel _
    cases fuel with
    | zero => simp [exprTokens] at hfuel
    | succ f => simp [exprTokens, exprToVExpr, parsePrimary]
  | not x ih =>
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 => simp [exprTokens] at hfuel; try omega
    | f + 3 =>
      simp only [exprTokens, List.append_assoc, List.cons_append, List.nil_append, exprToVExpr]
      have hlen : (exprTokens N x).length ≤ f + 1 := by simp [exprTokens] at hfuel; omega
      have hx := ih (f + 1) (.rparen :: rest) hlen (fun _ h => by cases h)
      have ⟨t, ts, heq, hnt, hnb, _⟩ := exprTokens_head_safe N x
      have hux := parseUnary_of_primary (fun r => by rw [heq, List.cons_append]; exact ⟨fun h => hnt (List.cons.inj h).1, fun h => hnb (List.cons.inj h).1⟩) hx
      have hu : parseUnary (f + 2) (.tilde :: (exprTokens N x ++ .rparen :: rest)) = some (.unOp .bitNot (exprToVExpr N x), .rparen :: rest) := by
        simp [parseUnary, hux]
      have hc := parseCond_of_unary hu (notInfix_rparen rest)
      simp [parsePrimary, hc, expectTok]
  | and x y ihx ihy =>
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 => simp [exprTokens] at hfuel; try omega
    | f + 3 =>
      simp only [exprTokens, List.append_assoc, List.cons_append, List.nil_append, exprToVExpr]
      have hx := ihx (f + 2) (.amp :: (exprTokens N y ++ .rparen :: rest)) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have hy := ihy (f + 1) (.rparen :: rest) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have ⟨tx, tsx, hxe, hntx, hnbx, _⟩ := exprTokens_head_safe N x
      have ⟨ty, tsy, hye, hnty, hnby, _⟩ := exprTokens_head_safe N y
      have hux := parseUnary_of_primary (fun r => by rw [hxe, List.cons_append]; exact ⟨fun h => hntx (List.cons.inj h).1, fun h => hnbx (List.cons.inj h).1⟩) hx
      have huy := parseUnary_of_primary (fun r => by rw [hye, List.cons_append]; exact ⟨fun h => hnty (List.cons.inj h).1, fun h => hnby (List.cons.inj h).1⟩) hy
      have hex := parseEq_of_unary hux (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      have hey := parseEq_of_unary huy (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      have hba : parseBitAnd (f + 2) (exprTokens N x ++ .amp :: (exprTokens N y ++ .rparen :: rest)) = some (.binOp .bitAnd (exprToVExpr N x) (exprToVExpr N y), .rparen :: rest) := by
        simp only [parseBitAnd, hex, bind, Option.bind, parseBitAndTail, hey,
          parseBitAndTail_stop f (.binOp .bitAnd (exprToVExpr N x) (exprToVExpr N y)) (rest := .rparen :: rest) (fun _ h => by cases h)]
      have hc := parseCond_of_bitAnd hba (notInfix_rparen rest)
      simp [parsePrimary, hc, expectTok]
  | or x y ihx ihy =>
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 => simp [exprTokens] at hfuel; try omega
    | f + 3 =>
      simp only [exprTokens, List.append_assoc, List.cons_append, List.nil_append, exprToVExpr]
      have hx := ihx (f + 2) (.pipe :: (exprTokens N y ++ .rparen :: rest)) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have hy := ihy (f + 1) (.rparen :: rest) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have ⟨tx, tsx, hxe, hntx, hnbx, _⟩ := exprTokens_head_safe N x
      have ⟨ty, tsy, hye, hnty, hnby, _⟩ := exprTokens_head_safe N y
      have hux := parseUnary_of_primary (fun r => by rw [hxe, List.cons_append]; exact ⟨fun h => hntx (List.cons.inj h).1, fun h => hnbx (List.cons.inj h).1⟩) hx
      have huy := parseUnary_of_primary (fun r => by rw [hye, List.cons_append]; exact ⟨fun h => hnty (List.cons.inj h).1, fun h => hnby (List.cons.inj h).1⟩) hy
      have hxx := parseBitXor_of_unary hux (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      have hxy := parseBitXor_of_unary huy (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      have hbo : parseBitOr (f + 2) (exprTokens N x ++ .pipe :: (exprTokens N y ++ .rparen :: rest)) = some (.binOp .bitOr (exprToVExpr N x) (exprToVExpr N y), .rparen :: rest) := by
        simp only [parseBitOr, hxx, bind, Option.bind, parseBitOrTail, hxy,
          parseBitOrTail_stop f (.binOp .bitOr (exprToVExpr N x) (exprToVExpr N y)) (rest := .rparen :: rest) (fun _ h => by cases h)]
      have hc := parseCond_of_bitOr hbo (notInfix_rparen rest)
      simp [parsePrimary, hc, expectTok]
  | xor x y ihx ihy =>
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 => simp [exprTokens] at hfuel; try omega
    | f + 3 =>
      simp only [exprTokens, List.append_assoc, List.cons_append, List.nil_append, exprToVExpr]
      have hx := ihx (f + 2) (.caret :: (exprTokens N y ++ .rparen :: rest)) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have hy := ihy (f + 1) (.rparen :: rest) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have ⟨tx, tsx, hxe, hntx, hnbx, _⟩ := exprTokens_head_safe N x
      have ⟨ty, tsy, hye, hnty, hnby, _⟩ := exprTokens_head_safe N y
      have hux := parseUnary_of_primary (fun r => by rw [hxe, List.cons_append]; exact ⟨fun h => hntx (List.cons.inj h).1, fun h => hnbx (List.cons.inj h).1⟩) hx
      have huy := parseUnary_of_primary (fun r => by rw [hye, List.cons_append]; exact ⟨fun h => hnty (List.cons.inj h).1, fun h => hnby (List.cons.inj h).1⟩) hy
      have hax := parseBitAnd_of_unary hux (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      have hay := parseBitAnd_of_unary huy (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      have hbx : parseBitXor (f + 2) (exprTokens N x ++ .caret :: (exprTokens N y ++ .rparen :: rest)) = some (.binOp .bitXor (exprToVExpr N x) (exprToVExpr N y), .rparen :: rest) := by
        simp only [parseBitXor, hax, bind, Option.bind, parseBitXorTail, hay,
          parseBitXorTail_stop f (.binOp .bitXor (exprToVExpr N x) (exprToVExpr N y)) (rest := .rparen :: rest) (fun _ h => by cases h)]
      have hc := parseCond_of_bitXor hbx (notInfix_rparen rest)
      simp [parsePrimary, hc, expectTok]
  | add x y ihx ihy =>
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 => simp [exprTokens] at hfuel; try omega
    | f + 3 =>
      simp only [exprTokens, List.append_assoc, List.cons_append, List.nil_append, exprToVExpr]
      have hx := ihx (f + 2) (.plus :: (exprTokens N y ++ .rparen :: rest)) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have hy := ihy (f + 1) (.rparen :: rest) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have ⟨tx, tsx, hxe, hntx, hnbx, _⟩ := exprTokens_head_safe N x
      have ⟨ty, tsy, hye, hnty, hnby, _⟩ := exprTokens_head_safe N y
      have hux := parseUnary_of_primary (fun r => by rw [hxe, List.cons_append]; exact ⟨fun h => hntx (List.cons.inj h).1, fun h => hnbx (List.cons.inj h).1⟩) hx
      have huy := parseUnary_of_primary (fun r => by rw [hye, List.cons_append]; exact ⟨fun h => hnty (List.cons.inj h).1, fun h => hnby (List.cons.inj h).1⟩) hy
      have has : parseAddSub (f + 2) (exprTokens N x ++ .plus :: (exprTokens N y ++ .rparen :: rest)) = some (.binOp .add (exprToVExpr N x) (exprToVExpr N y), .rparen :: rest) := by
        simp only [parseAddSub, hux, bind, Option.bind, parseAddSubTail, huy,
          parseAddSubTail_stop f (.binOp .add (exprToVExpr N x) (exprToVExpr N y)) (rest := .rparen :: rest) (fun _ h => by cases h) (fun _ h => by cases h)]
      have hc := parseCond_of_addSub has (notInfix_rparen rest)
      simp [parsePrimary, hc, expectTok]
  | sub x y ihx ihy =>
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 => simp [exprTokens] at hfuel; try omega
    | f + 3 =>
      simp only [exprTokens, List.append_assoc, List.cons_append, List.nil_append, exprToVExpr]
      have hx := ihx (f + 2) (.minus :: (exprTokens N y ++ .rparen :: rest)) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have hy := ihy (f + 1) (.rparen :: rest) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have ⟨tx, tsx, hxe, hntx, hnbx, _⟩ := exprTokens_head_safe N x
      have ⟨ty, tsy, hye, hnty, hnby, _⟩ := exprTokens_head_safe N y
      have hux := parseUnary_of_primary (fun r => by rw [hxe, List.cons_append]; exact ⟨fun h => hntx (List.cons.inj h).1, fun h => hnbx (List.cons.inj h).1⟩) hx
      have huy := parseUnary_of_primary (fun r => by rw [hye, List.cons_append]; exact ⟨fun h => hnty (List.cons.inj h).1, fun h => hnby (List.cons.inj h).1⟩) hy
      have has : parseAddSub (f + 2) (exprTokens N x ++ .minus :: (exprTokens N y ++ .rparen :: rest)) = some (.binOp .sub (exprToVExpr N x) (exprToVExpr N y), .rparen :: rest) := by
        simp only [parseAddSub, hux, bind, Option.bind, parseAddSubTail, huy,
          parseAddSubTail_stop f (.binOp .sub (exprToVExpr N x) (exprToVExpr N y)) (rest := .rparen :: rest) (fun _ h => by cases h) (fun _ h => by cases h)]
      have hc := parseCond_of_addSub has (notInfix_rparen rest)
      simp [parsePrimary, hc, expectTok]
  | eq x y ihx ihy =>
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 => simp [exprTokens] at hfuel; try omega
    | f + 3 =>
      simp only [exprTokens, List.append_assoc, List.cons_append, List.nil_append, exprToVExpr]
      have hx := ihx (f + 2) (.eqEq :: (exprTokens N y ++ .rparen :: rest)) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have hy := ihy (f + 1) (.rparen :: rest) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have ⟨tx, tsx, hxe, hntx, hnbx, _⟩ := exprTokens_head_safe N x
      have ⟨ty, tsy, hye, hnty, hnby, _⟩ := exprTokens_head_safe N y
      have hux := parseUnary_of_primary (fun r => by rw [hxe, List.cons_append]; exact ⟨fun h => hntx (List.cons.inj h).1, fun h => hnbx (List.cons.inj h).1⟩) hx
      have huy := parseUnary_of_primary (fun r => by rw [hye, List.cons_append]; exact ⟨fun h => hnty (List.cons.inj h).1, fun h => hnby (List.cons.inj h).1⟩) hy
      have hrx := parseRel_of_unary hux (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      have hry := parseRel_of_unary huy (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      have heq : parseEq (f + 2) (exprTokens N x ++ .eqEq :: (exprTokens N y ++ .rparen :: rest)) = some (.binOp .eq (exprToVExpr N x) (exprToVExpr N y), .rparen :: rest) := by
        simp only [parseEq, hrx, bind, Option.bind, parseEqTail, hry,
          parseEqTail_stop f (.binOp .eq (exprToVExpr N x) (exprToVExpr N y)) (rest := .rparen :: rest) (fun _ h => by cases h)]
      have hc := parseCond_of_eq heq (notInfix_rparen rest)
      simp [parsePrimary, hc, expectTok]
  | ult x y ihx ihy =>
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 => simp [exprTokens] at hfuel; try omega
    | f + 3 =>
      simp only [exprTokens, List.append_assoc, List.cons_append, List.nil_append, exprToVExpr]
      have hx := ihx (f + 2) (.lt :: (exprTokens N y ++ .rparen :: rest)) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have hy := ihy (f + 1) (.rparen :: rest) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have ⟨tx, tsx, hxe, hntx, hnbx, _⟩ := exprTokens_head_safe N x
      have ⟨ty, tsy, hye, hnty, hnby, _⟩ := exprTokens_head_safe N y
      have hux := parseUnary_of_primary (fun r => by rw [hxe, List.cons_append]; exact ⟨fun h => hntx (List.cons.inj h).1, fun h => hnbx (List.cons.inj h).1⟩) hx
      have huy := parseUnary_of_primary (fun r => by rw [hye, List.cons_append]; exact ⟨fun h => hnty (List.cons.inj h).1, fun h => hnby (List.cons.inj h).1⟩) hy
      have hsx := parseShift_of_unary hux (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      have hsy := parseShift_of_unary huy (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      have hrel : parseRel (f + 2) (exprTokens N x ++ .lt :: (exprTokens N y ++ .rparen :: rest)) = some (.binOp .lt (exprToVExpr N x) (exprToVExpr N y), .rparen :: rest) := by
        simp only [parseRel, hsx, bind, Option.bind, parseRelTail, hsy,
          parseRelTail_stop f (.binOp .lt (exprToVExpr N x) (exprToVExpr N y)) (rest := .rparen :: rest) (fun _ h => by cases h)]
      have hc := parseCond_of_rel hrel (notInfix_rparen rest)
      simp [parsePrimary, hc, expectTok]
  | slt x y ihx ihy =>
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 | 3 => simp [exprTokens] at hfuel; try omega
    | f + 4 =>
      simp only [exprTokens, List.append_assoc, List.cons_append, List.nil_append, exprToVExpr]
      have hx := ihx (f + 2) (.rparen :: .lt :: .sysSigned :: .lparen :: (exprTokens N y ++ .rparen :: .rparen :: rest)) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have hy := ihy (f + 1) (.rparen :: .rparen :: rest) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have ⟨tx, tsx, hxe, hntx, hnbx, _⟩ := exprTokens_head_safe N x
      have ⟨ty, tsy, hye, hnty, hnby, _⟩ := exprTokens_head_safe N y
      have hcx := parseCond_of_primary (fun r => by rw [hxe, List.cons_append]; exact ⟨fun h => hntx (List.cons.inj h).1, fun h => hnbx (List.cons.inj h).1⟩) hx (notInfix_rparen _)
      have hcy := parseCond_of_primary (fun r => by rw [hye, List.cons_append]; exact ⟨fun h => hnty (List.cons.inj h).1, fun h => hnby (List.cons.inj h).1⟩) hy (notInfix_rparen _)
      have hux : parseUnary (f + 3) (.sysSigned :: .lparen :: (exprTokens N x ++ .rparen :: .lt :: .sysSigned :: .lparen :: (exprTokens N y ++ .rparen :: .rparen :: rest))) =
          some (.signed (exprToVExpr N x), .lt :: .sysSigned :: .lparen :: (exprTokens N y ++ .rparen :: .rparen :: rest)) := by
        simp [parseUnary, parsePrimary, hcx, expectTok]
      have huy : parseUnary (f + 2) (.sysSigned :: .lparen :: (exprTokens N y ++ .rparen :: .rparen :: rest)) =
          some (.signed (exprToVExpr N y), .rparen :: rest) := by
        simp [parseUnary, parsePrimary, hcy, expectTok]
      have hsx := parseShift_of_unary hux (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      have hsy := parseShift_of_unary huy (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      have hrel : parseRel (f + 3) (.sysSigned :: .lparen :: (exprTokens N x ++ .rparen :: .lt :: .sysSigned :: .lparen :: (exprTokens N y ++ .rparen :: .rparen :: rest))) =
          some (.binOp .lt (.signed (exprToVExpr N x)) (.signed (exprToVExpr N y)), .rparen :: rest) := by
        simp only [parseRel, hsx, bind, Option.bind, parseRelTail, hsy,
          parseRelTail_stop (f + 1) (.binOp .lt (.signed (exprToVExpr N x)) (.signed (exprToVExpr N y))) (rest := .rparen :: rest) (fun _ h => by cases h)]
      have hc := parseCond_of_rel hrel (notInfix_rparen rest)
      simp [parsePrimary, hc, expectTok]
  | shl x k ihx ihk =>
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 => simp [exprTokens] at hfuel; try omega
    | f + 3 =>
      simp only [exprTokens, List.append_assoc, List.cons_append, List.nil_append, exprToVExpr]
      have hx := ihx (f + 2) (.shl :: (exprTokens N k ++ .rparen :: rest)) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have hk := ihk (f + 1) (.rparen :: rest) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have ⟨tx, tsx, hxe, hntx, hnbx, _⟩ := exprTokens_head_safe N x
      have ⟨tk, tsk, hke, hntk, hnbk, _⟩ := exprTokens_head_safe N k
      have hux := parseUnary_of_primary (fun r => by rw [hxe, List.cons_append]; exact ⟨fun h => hntx (List.cons.inj h).1, fun h => hnbx (List.cons.inj h).1⟩) hx
      have huk := parseUnary_of_primary (fun r => by rw [hke, List.cons_append]; exact ⟨fun h => hntk (List.cons.inj h).1, fun h => hnbk (List.cons.inj h).1⟩) hk
      have hax := parseAddSub_of_unary hux (fun _ h => by cases h) (fun _ h => by cases h)
      have hak := parseAddSub_of_unary huk (fun _ h => by cases h) (fun _ h => by cases h)
      have hsh : parseShift (f + 2) (exprTokens N x ++ .shl :: (exprTokens N k ++ .rparen :: rest)) = some (.binOp .shl (exprToVExpr N x) (exprToVExpr N k), .rparen :: rest) := by
        simp only [parseShift, hax, bind, Option.bind, parseShiftTail, hak,
          parseShiftTail_stop f (.binOp .shl (exprToVExpr N x) (exprToVExpr N k)) (rest := .rparen :: rest) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
      have hc := parseCond_of_shift hsh (notInfix_rparen rest)
      simp [parsePrimary, hc, expectTok]
  | lshr x k ihx ihk =>
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 => simp [exprTokens] at hfuel; try omega
    | f + 3 =>
      simp only [exprTokens, List.append_assoc, List.cons_append, List.nil_append, exprToVExpr]
      have hx := ihx (f + 2) (.shr :: (exprTokens N k ++ .rparen :: rest)) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have hk := ihk (f + 1) (.rparen :: rest) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have ⟨tx, tsx, hxe, hntx, hnbx, _⟩ := exprTokens_head_safe N x
      have ⟨tk, tsk, hke, hntk, hnbk, _⟩ := exprTokens_head_safe N k
      have hux := parseUnary_of_primary (fun r => by rw [hxe, List.cons_append]; exact ⟨fun h => hntx (List.cons.inj h).1, fun h => hnbx (List.cons.inj h).1⟩) hx
      have huk := parseUnary_of_primary (fun r => by rw [hke, List.cons_append]; exact ⟨fun h => hntk (List.cons.inj h).1, fun h => hnbk (List.cons.inj h).1⟩) hk
      have hax := parseAddSub_of_unary hux (fun _ h => by cases h) (fun _ h => by cases h)
      have hak := parseAddSub_of_unary huk (fun _ h => by cases h) (fun _ h => by cases h)
      have hsh : parseShift (f + 2) (exprTokens N x ++ .shr :: (exprTokens N k ++ .rparen :: rest)) = some (.binOp .lshr (exprToVExpr N x) (exprToVExpr N k), .rparen :: rest) := by
        simp only [parseShift, hax, bind, Option.bind, parseShiftTail, hak,
          parseShiftTail_stop f (.binOp .lshr (exprToVExpr N x) (exprToVExpr N k)) (rest := .rparen :: rest) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
      have hc := parseCond_of_shift hsh (notInfix_rparen rest)
      simp [parsePrimary, hc, expectTok]
  | ashr x k ihx ihk =>
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 => simp [exprTokens] at hfuel; try omega
    | f + 3 =>
      simp only [exprTokens, List.append_assoc, List.cons_append, List.nil_append, exprToVExpr]
      have hx := ihx (f + 1) (.rparen :: .ashr :: (exprTokens N k ++ .rparen :: rest)) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have hk := ihk (f + 1) (.rparen :: rest) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have ⟨tx, tsx, hxe, hntx, hnbx, _⟩ := exprTokens_head_safe N x
      have ⟨tk, tsk, hke, hntk, hnbk, _⟩ := exprTokens_head_safe N k
      have hcx := parseCond_of_primary (fun r => by rw [hxe, List.cons_append]; exact ⟨fun h => hntx (List.cons.inj h).1, fun h => hnbx (List.cons.inj h).1⟩) hx (notInfix_rparen _)
      have huk := parseUnary_of_primary (fun r => by rw [hke, List.cons_append]; exact ⟨fun h => hntk (List.cons.inj h).1, fun h => hnbk (List.cons.inj h).1⟩) hk
      have hux : parseUnary (f + 2) (.sysSigned :: .lparen :: (exprTokens N x ++ .rparen :: .ashr :: (exprTokens N k ++ .rparen :: rest))) =
          some (.signed (exprToVExpr N x), .ashr :: (exprTokens N k ++ .rparen :: rest)) := by
        simp [parseUnary, parsePrimary, hcx, expectTok]
      have hax := parseAddSub_of_unary hux (fun _ h => by cases h) (fun _ h => by cases h)
      have hak := parseAddSub_of_unary huk (fun _ h => by cases h) (fun _ h => by cases h)
      have hsh : parseShift (f + 2) (.sysSigned :: .lparen :: (exprTokens N x ++ .rparen :: .ashr :: (exprTokens N k ++ .rparen :: rest))) =
          some (.binOp .ashr (.signed (exprToVExpr N x)) (exprToVExpr N k), .rparen :: rest) := by
        simp only [parseShift, hax, bind, Option.bind, parseShiftTail, hak,
          parseShiftTail_stop f (.binOp .ashr (.signed (exprToVExpr N x)) (exprToVExpr N k)) (rest := .rparen :: rest) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)]
      have hc := parseCond_of_shift hsh (notInfix_rparen rest)
      simp [parsePrimary, hc, expectTok]
  | mux c t f ihc iht ihf =>
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 => simp [exprTokens] at hfuel; try omega
    | fl + 3 =>
      simp only [exprTokens, List.append_assoc, List.cons_append, List.nil_append, exprToVExpr]
      have hc0 := ihc (fl + 2) (.question :: (exprTokens N t ++ .colon :: (exprTokens N f ++ .rparen :: rest))) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have ht := iht (fl + 1) (.colon :: (exprTokens N f ++ .rparen :: rest)) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have hf := ihf (fl + 1) (.rparen :: rest) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have ⟨tc, tsc, hce, hntc, hnbc, _⟩ := exprTokens_head_safe N c
      have ⟨tt, tst, hte, hntt, hnbt, _⟩ := exprTokens_head_safe N t
      have ⟨tf, tsf, hfe, hntf, hnbf, _⟩ := exprTokens_head_safe N f
      have huc := parseUnary_of_primary (fun r => by rw [hce, List.cons_append]; exact ⟨fun h => hntc (List.cons.inj h).1, fun h => hnbc (List.cons.inj h).1⟩) hc0
      have hlc := parseLogAnd_of_unary huc (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      have hct := parseCond_of_primary (fun r => by rw [hte, List.cons_append]; exact ⟨fun h => hntt (List.cons.inj h).1, fun h => hnbt (List.cons.inj h).1⟩) ht (notInfix_colon _)
      have hcf := parseCond_of_primary (fun r => by rw [hfe, List.cons_append]; exact ⟨fun h => hntf (List.cons.inj h).1, fun h => hnbf (List.cons.inj h).1⟩) hf (notInfix_rparen _)
      have hcond : parseCond (fl + 2) (exprTokens N c ++ .question :: (exprTokens N t ++ .colon :: (exprTokens N f ++ .rparen :: rest))) =
          some (.cond (exprToVExpr N c) (exprToVExpr N t) (exprToVExpr N f), .rparen :: rest) := by
        conv => lhs; rw [parseCond]
        simp only [hlc, bind, Option.bind, hct, expectTok, beq_self_eq_true, ↓reduceIte, hcf]
      simp [parsePrimary, hcond, expectTok]
  | bits x lo n =>
    intro fuel rest hfuel _
    simp only [exprTokens, exprToVExpr]
    split
    · rename_i hn1
      simp only [exprTokens, hn1, ↓reduceIte, List.length_cons, List.length_nil] at hfuel
      match fuel with
      | 0 | 1 => omega
      | fl + 2 =>
        have hc : parseCond (fl + 1) (.natLit lo :: .rbracket :: rest) = some (.natLit lo, .rbracket :: rest) :=
          parseCond_of_primary (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (by simp [parsePrimary]) (notInfix_rbracket _)
        simp [parsePrimary, hc, expectTok]
    · rename_i hn1
      simp only [exprTokens, hn1, ↓reduceIte, List.length_cons, List.length_nil] at hfuel
      match fuel with
      | 0 => omega
      | fl + 1 => simp [parsePrimary]
  | cat hi lo ihh ihl =>
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 => simp [exprTokens] at hfuel; try omega
    | fl + 3 =>
      simp only [exprTokens, List.append_assoc, List.cons_append, List.nil_append, exprToVExpr]
      have hh := ihh (fl + 2) (.comma :: (exprTokens N lo ++ .rbrace :: rest)) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have hl := ihl (fl + 1) (.rbrace :: rest) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have ⟨th, tsh, hhe, hnth, hnbh, hnnath⟩ := exprTokens_head_safe N hi
      have ⟨tl, tsl, hle, hntl, hnbl, _⟩ := exprTokens_head_safe N lo
      have hch := parseCond_of_primary (fun r => by rw [hhe, List.cons_append]; exact ⟨fun h => hnth (List.cons.inj h).1, fun h => hnbh (List.cons.inj h).1⟩) hh (notInfix_comma _)
      have hcl := parseCond_of_primary (fun r => by rw [hle, List.cons_append]; exact ⟨fun h => hntl (List.cons.inj h).1, fun h => hnbl (List.cons.inj h).1⟩) hl (notInfix_rbrace _)
      have hstep : parsePrimary (fl + 3) (.lbrace :: (exprTokens N hi ++ .comma :: (exprTokens N lo ++ .rbrace :: rest))) =
          (parseCond (fl + 2) (exprTokens N hi ++ .comma :: (exprTokens N lo ++ .rbrace :: rest))).bind
            (fun p => parseConcatRest (fl + 2) p.1 p.2) := by
        rw [hhe, List.cons_append]
        cases th with
        | natLit k => exact absurd rfl (hnnath k)
        | _ => simp [parsePrimary, bind, Option.bind]
      rw [hstep, hch]
      simp [parseConcatRest, hcl]
  | zext x v =>
    rename_i wx
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 => simp [exprTokens] at hfuel
    | fl + 3 =>
      have hc1 : parseCond (fl + 2) (.sizedLit (v - wx) 0 :: .comma :: .ident (x.verilog N) :: .rbrace :: rest) =
          some (.sizedLit (v - wx) 0, .comma :: .ident (x.verilog N) :: .rbrace :: rest) :=
        parseCond_of_primary (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (by simp [parsePrimary]) (notInfix_comma _)
      have hc2 : parseCond (fl + 1) (.ident (x.verilog N) :: .rbrace :: rest) =
          some (.ident (x.verilog N), .rbrace :: rest) :=
        parseCond_of_primary (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (by simp [parsePrimary]) (notInfix_rbrace _)
      simp [exprTokens, exprToVExpr, parsePrimary, hc1, parseConcatRest, hc2]
  | sext x v =>
    rename_i wx
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 | 2 | 3 => simp [exprTokens] at hfuel
    | fl + 4 =>
      have hcIdx : parseCond (fl + 1) (.natLit (wx - 1) :: .rbracket :: .rbrace :: .rbrace :: .comma :: .ident (x.verilog N) :: .rbrace :: rest) =
          some (.natLit (wx - 1), .rbracket :: .rbrace :: .rbrace :: .comma :: .ident (x.verilog N) :: .rbrace :: rest) :=
        parseCond_of_primary (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (by simp [parsePrimary]) (notInfix_rbracket _)
      have hcInner : parseCond (fl + 2) (.ident (x.verilog N) :: .lbracket :: .natLit (wx - 1) :: .rbracket :: .rbrace :: .rbrace :: .comma :: .ident (x.verilog N) :: .rbrace :: rest) =
          some (.index (x.verilog N) (.natLit (wx - 1)), .rbrace :: .rbrace :: .comma :: .ident (x.verilog N) :: .rbrace :: rest) :=
        parseCond_of_primary (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (by simp [parsePrimary, hcIdx, expectTok]) (notInfix_rbrace _)
      have hcRepl : parseCond (fl + 3) (.lbrace :: .natLit (v - wx) :: .lbrace :: .ident (x.verilog N) :: .lbracket :: .natLit (wx - 1) :: .rbracket :: .rbrace :: .rbrace :: .comma :: .ident (x.verilog N) :: .rbrace :: rest) =
          some (.repl (v - wx) (.index (x.verilog N) (.natLit (wx - 1))), .comma :: .ident (x.verilog N) :: .rbrace :: rest) :=
        parseCond_of_primary (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (by simp [parsePrimary, hcInner, expectTok]) (notInfix_comma _)
      have hc2 : parseCond (fl + 2) (.ident (x.verilog N) :: .rbrace :: rest) =
          some (.ident (x.verilog N), .rbrace :: rest) :=
        parseCond_of_primary (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (by simp [parsePrimary]) (notInfix_rbrace _)
      simp [exprTokens, exprToVExpr, parsePrimary, hcRepl, parseConcatRest, hc2]
  | read k x ih =>
    intro fuel rest hfuel _
    match fuel with
    | 0 | 1 => simp [exprTokens] at hfuel; try omega
    | fl + 2 =>
      simp only [exprTokens, List.append_assoc, List.cons_append, List.nil_append, exprToVExpr]
      have hx := ih (fl + 1) (.rbracket :: rest) (by simp [exprTokens] at hfuel; omega) (fun _ h => by cases h)
      have ⟨tx, tsx, hxe, hntx, hnbx, hnnatx⟩ := exprTokens_head_safe N x
      have hcx := parseCond_of_primary (fun r => by rw [hxe, List.cons_append]; exact ⟨fun h => hntx (List.cons.inj h).1, fun h => hnbx (List.cons.inj h).1⟩) hx (notInfix_rbracket _)
      have hstep : parsePrimary (fl + 2) (.ident (N.mem k) :: .lbracket :: (exprTokens N x ++ .rbracket :: rest)) =
          ((parseCond (fl + 1) (exprTokens N x ++ .rbracket :: rest)).bind fun p =>
            (expectTok .rbracket p.2).bind fun r3 => some (.index (N.mem k) p.1, r3)) := by
        rw [hxe, List.cons_append]
        cases tx with
        | natLit n => exact absurd rfl (hnnatx n)
        | _ => simp [parsePrimary, bind, Option.bind]
      rw [hstep, hcx]
      simp [expectTok]

theorem parseVExprTokens_exprTokens (N : Names R W M) {w : Nat} (e : Expr R W M w)
    (rest : List VTok) (hstop : notInfixTok rest) :
    parseVExprTokens (exprTokens N e ++ rest) = some (exprToVExpr N e, rest) := by
  unfold parseVExprTokens
  have ⟨t, ts, heq, hnt, hnb, _⟩ := exprTokens_head_safe N e
  have hp := parsePrimary_exprTokens N e ((exprTokens N e ++ rest).length + 1) rest
    (by simp; omega) (fun r hr => by rw [hr] at hstop; exact hstop.1 rfl)
  exact parseCond_of_primary
    (fun r => by rw [heq, List.cons_append]; exact ⟨fun h => hnt (List.cons.inj h).1, fun h => hnb (List.cons.inj h).1⟩)
    hp hstop

/-- Headline expression parser round-trip theorem: parsing `e.verilog N` yields `exprToVExpr N e`. -/
theorem parseExpr_verilog {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) {w : Nat} (e : Expr R W M w) (he : e.printable = true) :
    parseVerilogExpr (e.verilog N) = some (exprToVExpr N e) := by
  unfold parseVerilogExpr tokenizeString
  have htok := tokenize_expr_append hN e he [] trivial
  rw [List.append_nil] at htok
  simp only [htok, tokenize, Option.map_some, List.append_nil]
  have hp := parseVExprTokens_exprTokens N e [] trivial
  rw [List.append_nil] at hp
  simp [hp]

/-! #### Module-Level Lexing & Parsing Round-Trip -/

/-- Expected parsed `VModule` for `m.verilog N inputs`. -/
def moduleToVModule (m : Module R W M) (N : Names R W M)
    (inputs : List (String × Σ w, R w)) : VModule where
  name := N.module
  ports :=
    [{ dir := .input, width := 1, name := "clk" },
     { dir := .input, width := 1, name := "rst" }] ++
    inputs.map (fun (name, ⟨w, _⟩) => { dir := .input, width := w, name := name }) ++
    N.outputs.map (fun (name, ⟨w, _⟩) => { dir := .output, width := w, name := name })
  regs := N.regs.map fun ⟨w, r⟩ => { width := w, name := N.reg r }
  mems := N.mems.map fun ⟨a, d, k⟩ => { dataWidth := d, depth := 2 ^ a, name := N.mem k }
  wires := N.wires.map fun ⟨w, x⟩ => { width := w, name := N.wire x }
  assigns :=
    (N.wires.map fun ⟨_, x⟩ => { lhs := N.wire x, rhs := exprToVExpr N (m.wire x) }) ++
    (N.outputs.map fun (name, ⟨_, x⟩) => { lhs := name, rhs := .ident (x.verilog N) })
  resetStmts := N.regs.map fun ⟨w, r⟩ => { lhs := N.reg r, rhs := .sizedLit w (m.init r).toNat }
  nextStmts := N.regs.map fun ⟨_, r⟩ =>
    { lhs := N.reg r
      rhs := match inputPortFor N inputs r with
        | some p => .ident p
        | none => exprToVExpr N (m.next r) }
  memWrites := N.mems.map fun ⟨_, _, k⟩ =>
    let p := m.write k
    { cond := .binOp .logAnd (.unOp .logNot (.ident "rst")) (exprToVExpr N p.en)
      mem := N.mem k
      addr := exprToVExpr N p.addr
      data := exprToVExpr N p.data }

/-- Range tokens `[w-1:0]` for `w > 1`, empty for `w = 1`. -/
def rangeTokens (w : Nat) : List VTok :=
  if w = 1 then [] else [.lbracket, .natLit (w - 1), .colon, .natLit 0, .rbracket]

theorem tokenize_range_append (w : Nat) (rest : List Char) :
    tokenize ((range w).toList ++ rest) = (tokenize rest).map (rangeTokens w ++ ·) := by
  unfold range rangeTokens
  split
  · simp
  · simp only [String.toList_append, List.append_assoc]
    change tokenize ('[' :: ((toString (w - 1)).toList ++ ':' :: ((toString 0).toList ++ ']' :: ' ' :: rest))) = _
    rw [tokenize_lbracket, tokenize_nat_append (w - 1) _ (by simp [sepHead]), tokenize_colon,
      tokenize_nat_append 0 _ (by simp [sepHead]), tokenize_rbracket, tokenize_ws rfl]
    cases tokenize rest <;> simp

theorem parseOptRange_rangeTokens (w : Nat) (hw : 0 < w) (rest : List VTok)
    (hrest : ∀ r, rest ≠ .lbracket :: r) :
    parseOptRange (rangeTokens w ++ rest) = some (w, rest) := by
  unfold rangeTokens
  split
  · rename_i hw1
    subst hw1
    simp only [List.nil_append]
    cases rest with
    | nil => rfl
    | cons t r =>
      cases t <;> first | exact absurd rfl (hrest r) | rfl
  · rename_i hne
    have hgt : w - 1 > 0 := by omega
    have hadd : w - 1 + 1 = w := by omega
    simp [parseOptRange, hgt, hadd]

theorem dropLine_no_nl (cs rest : List Char) (h : ¬('\n' ∈ cs)) :
    dropLine (cs ++ '\n' :: rest) = rest := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    have hne : c ≠ '\n' := fun heq => h.1 heq.symm
    simp only [List.cons_append]
    by_cases hc : c = '\n'
    · exact absurd hc hne
    · simp only [dropLine]
      exact ih h.2

theorem tokenize_kw_append (s : String) (k : VKw) (hkw : classifyWord s = .kw k)
    (hc : match s.toList with | [] => False | c :: cs => isIdentStart c = true ∧ cs.all isIdentCont = true)
    (rest : List Char) (hrest : sepHead rest) :
    tokenize (s.toList ++ rest) = (tokenize rest).map (.kw k :: ·) := by
  cases hs : s.toList with
  | nil => rw [hs] at hc; exact hc.elim
  | cons c cs =>
    rw [hs] at hc
    have hws := isIdentStart_not_ws hc.1
    have hscan : scanWhile isIdentCont (cs ++ rest) = (cs, rest) :=
      scanWhile_append_stop isIdentCont cs rest hc.2 (fun c' cs' h => sepHead_not_identCont (h ▸ hrest))
    have hstr : String.ofList (c :: cs) = s := by rw [← hs, String.ofList_toList]
    simp only [List.cons_append]
    conv => lhs; rw [tokenize.eq_def]
    simp only [hws, Bool.false_eq_true, ↓reduceIte, hc.1, hscan, hstr, hkw]

-- Helper: `String.intercalate sep xs` to `List Char`
theorem intercalate_toList_cons (sep x : String) (xs : List String) (hne : xs ≠ []) :
    (String.intercalate sep (x :: xs)).toList =
      x.toList ++ sep.toList ++ (String.intercalate sep xs).toList := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons y ys =>
    rw [String.intercalate_cons_cons, String.toList_append, String.toList_append]

theorem intercalate_append_nonempty (sep : String) (l₁ l₂ : List String) (h₂ : l₂ ≠ []) :
    (String.intercalate sep (l₁ ++ l₂)).toList =
      (match l₁ with | [] => [] | _ => (String.intercalate sep l₁).toList ++ sep.toList) ++
      (String.intercalate sep l₂).toList := by
  induction l₁ with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append]
      rw [intercalate_toList_cons sep a l₂ h₂, String.intercalate_singleton]
    | cons b bs =>
      simp only [List.cons_append]
      rw [String.intercalate_cons_cons, String.intercalate_cons_cons,
        String.toList_append, String.toList_append, String.toList_append, String.toList_append]
      have ih' := ih
      simp only [List.cons_append] at ih'
      rw [ih']
      simp [List.append_assoc]

theorem tokenize_header_lines (lines : List String) (hno : ∀ s ∈ lines, ¬('\n' ∈ s.toList))
    (rest : List Char) :
    tokenize ((String.intercalate "\n" (lines.map (s!"// {·}"))).toList ++ '\n' :: rest) =
      tokenize rest := by
  induction lines with
  | nil =>
    simp only [List.map_nil, String.intercalate_nil, String.toList_empty, List.nil_append]
    exact tokenize_ws (c := '\n') rfl rest
  | cons l ls ih =>
    simp only [List.mem_cons] at hno
    have hl : ¬('\n' ∈ l.toList) := hno l (Or.inl rfl)
    have hls : ∀ s ∈ ls, ¬('\n' ∈ s.toList) := fun s hs => hno s (Or.inr hs)
    have hpref : (s!"// {l}").toList = '/' :: '/' :: ' ' :: l.toList := by
      simp [toString, String.toList_append]
    have hno' : ¬('\n' ∈ (' ' :: l.toList)) := by simp [hl]
    have h1 : isWs '/' = false := rfl
    have h2 : isIdentStart '/' = false := rfl
    have h3 : isDecDigit '/' = false := rfl
    have h4 : ('/' == '$') = false := rfl
    cases ls with
    | nil =>
      simp only [List.map_cons, List.map_nil, String.intercalate_singleton, hpref, List.cons_append]
      conv => lhs; rw [tokenize.eq_def]
      simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
      have hd := dropLine_no_nl (' ' :: l.toList) rest hno'
      simpa [List.cons_append] using congrArg tokenize hd
    | cons l2 ls2 =>
      have hne : (l2 :: ls2).map (s!"// {·}") ≠ [] := by simp
      rw [List.map_cons, intercalate_toList_cons "\n" (s!"// {l}") _ hne, hpref]
      simp only [List.append_assoc, List.cons_append]
      conv => lhs; rw [tokenize.eq_def]
      simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
      have hd := dropLine_no_nl (' ' :: l.toList)
        ((String.intercalate "\n" ((l2 :: ls2).map (s!"// {·}"))).toList ++ '\n' :: rest) hno'
      have hd' : dropLine (' ' :: (l.toList ++ ('\n' ::
          ((String.intercalate "\n" ((l2 :: ls2).map (s!"// {·}"))).toList ++ '\n' :: rest)))) =
          (String.intercalate "\n" ((l2 :: ls2).map (s!"// {·}"))).toList ++ '\n' :: rest := by
        simpa [List.cons_append, List.append_assoc] using hd
      change tokenize (dropLine (' ' :: (l.toList ++ ('\n' ::
          ((String.intercalate "\n" ((l2 :: ls2).map (s!"// {·}"))).toList ++ '\n' :: rest))))) = _
      rw [hd']
      exact ih hls

theorem tokenize_spaces4 (rest : List Char) :
    tokenize (' ' :: ' ' :: ' ' :: ' ' :: rest) = tokenize rest := by
  repeat rw [tokenize_ws (c := ' ') rfl]

theorem tokenize_spaces8 (rest : List Char) :
    tokenize (' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: rest) = tokenize rest := by
  repeat rw [tokenize_ws (c := ' ') rfl]

theorem tokenize_spaces12 (rest : List Char) :
    tokenize (' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: rest) =
      tokenize rest := by
  repeat rw [tokenize_ws (c := ' ') rfl]

theorem tokenize_port_line_in (w : Nat) (name : String) (hv : validVerilogIdent name = true)
    (rest : List Char) (hrest : sepHead rest) :
    tokenize ((s!"    input  wire {range w}{name}").toList ++ rest) =
      (tokenize rest).map (([.kw .kwInput, .kw .kwWire] ++ rangeTokens w ++ [.ident name]) ++ ·) := by
  simp only [String.toList_append, List.append_assoc]
  change tokenize (' ' :: ' ' :: ' ' :: ' ' :: 'i' :: 'n' :: 'p' :: 'u' :: 't' :: ' ' :: ' ' ::
    'w' :: 'i' :: 'r' :: 'e' :: ' ' :: ((range w).toList ++ (name.toList ++ rest))) = _
  rw [tokenize_spaces4]
  have h1 := tokenize_kw_append "input" .kwInput rfl ⟨rfl, rfl⟩
    (' ' :: ' ' :: 'w' :: 'i' :: 'r' :: 'e' :: ' ' :: ((range w).toList ++ (name.toList ++ rest)))
    (by simp [sepHead])
  have h2 := tokenize_kw_append "wire" .kwWire rfl ⟨rfl, rfl⟩
    (' ' :: ((range w).toList ++ (name.toList ++ rest)))
    (by simp [sepHead])
  change tokenize ("input".toList ++ _) = _
  rw [h1, tokenize_ws rfl, tokenize_ws rfl]
  change (tokenize ("wire".toList ++ _)).map _ = _
  rw [h2, tokenize_ws rfl, tokenize_range_append w, tokenize_ident_append hv rest hrest]
  cases tokenize rest <;> simp

theorem tokenize_port_line_out (w : Nat) (name : String) (hv : validVerilogIdent name = true)
    (rest : List Char) (hrest : sepHead rest) :
    tokenize ((s!"    output wire {range w}{name}").toList ++ rest) =
      (tokenize rest).map (([.kw .kwOutput, .kw .kwWire] ++ rangeTokens w ++ [.ident name]) ++ ·) := by
  simp only [String.toList_append, List.append_assoc]
  change tokenize (' ' :: ' ' :: ' ' :: ' ' :: 'o' :: 'u' :: 't' :: 'p' :: 'u' :: 't' :: ' ' ::
    'w' :: 'i' :: 'r' :: 'e' :: ' ' :: ((range w).toList ++ (name.toList ++ rest))) = _
  rw [tokenize_spaces4]
  have h1 := tokenize_kw_append "output" .kwOutput rfl ⟨rfl, rfl⟩
    (' ' :: 'w' :: 'i' :: 'r' :: 'e' :: ' ' :: ((range w).toList ++ (name.toList ++ rest)))
    (by simp [sepHead])
  have h2 := tokenize_kw_append "wire" .kwWire rfl ⟨rfl, rfl⟩
    (' ' :: ((range w).toList ++ (name.toList ++ rest)))
    (by simp [sepHead])
  change tokenize ("output".toList ++ _) = _
  rw [h1, tokenize_ws rfl]
  change (tokenize ("wire".toList ++ _)).map _ = _
  rw [h2, tokenize_ws rfl, tokenize_range_append w, tokenize_ident_append hv rest hrest]
  cases tokenize rest <;> simp

def portDeclTokens (p : VPortDecl) : List VTok :=
  (match p.dir with | .input => [.kw .kwInput, .kw .kwWire] | .output => [.kw .kwOutput, .kw .kwWire]) ++
  rangeTokens p.width ++ [.ident p.name]

def portListTokens : List VPortDecl → List VTok
  | [] => []
  | [p] => portDeclTokens p
  | p :: ps => portDeclTokens p ++ [.comma] ++ portListTokens ps

theorem parsePortDecl_tokens (p : VPortDecl) (hp : 0 < p.width) (rest : List VTok) :
    parsePortDecl (portDeclTokens p ++ rest) = some (p, rest) := by
  cases p with | mk dir w name =>
  cases dir <;> simp only [portDeclTokens, List.append_assoc, List.cons_append, List.nil_append, parsePortDecl,
    parseOptRange_rangeTokens w hp (.ident name :: rest) (fun _ h => by cases h), expectIdent,
    bind, Option.bind]

theorem parsePortList_tokens (ps : List VPortDecl) (hps : ∀ p ∈ ps, 0 < p.width)
    (fuel : Nat) (hfuel : ps.length ≤ fuel) (rest : List VTok) :
    parsePortList fuel (portListTokens ps ++ .rparen :: rest) = some (ps, rest) := by
  induction ps generalizing fuel with
  | nil => simp [portListTokens, parsePortList]
  | cons p ps ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      have hp := hps p (List.mem_cons_self ..)
      have hps' : ∀ q ∈ ps, 0 < q.width := fun q hq => hps q (List.mem_cons_of_mem _ hq)
      cases ps with
      | nil =>
        have hpd := parsePortDecl_tokens p hp (.rparen :: rest)
        cases p with | mk dir w name =>
        cases dir <;> simp only [portListTokens, portDeclTokens, List.append_assoc, List.cons_append,
          List.nil_append, parsePortList] at hpd ⊢ <;> rw [hpd] <;> rfl
      | cons q qs =>
        have hpd := parsePortDecl_tokens p hp (.comma :: (portListTokens (q :: qs) ++ .rparen :: rest))
        have hih := ih hps' f (by simp at hfuel; omega)
        cases p with | mk dir w name =>
        cases dir <;> simp only [portListTokens, portDeclTokens, List.append_assoc, List.cons_append,
          List.nil_append, parsePortList] at hpd ⊢ <;> rw [hpd] <;> simp only [bind, Option.bind] <;> rw [hih] <;> rfl

theorem tokenize_comma_nl_list {α : Type} (f : α → String) (g : α → List VTok)
    (hf : ∀ a rest, sepHead rest → tokenize ((f a).toList ++ rest) = (tokenize rest).map (g a ++ ·))
    (l : List α) (hne : l ≠ []) (rest : List Char) (hrest : sepHead rest) :
    tokenize ((String.intercalate ",\n" (l.map f)).toList ++ rest) =
      (tokenize rest).map (
        (match l with
         | [] => []
         | a :: as => g a ++ as.flatMap (fun b => .comma :: g b)) ++ ·) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.map_cons, List.map_nil, String.intercalate_singleton, List.flatMap_nil, List.append_nil]
      exact hf a rest hrest
    | cons b bs =>
      have hne' : b :: bs ≠ [] := by simp
      have hneM : (b :: bs).map f ≠ [] := by simp
      rw [List.map_cons, intercalate_toList_cons ",\n" (f a) _ hneM]
      simp only [List.append_assoc]
      change tokenize ((f a).toList ++ (',' :: '\n' :: ((String.intercalate ",\n" ((b :: bs).map f)).toList ++ rest))) = _
      rw [hf a _ (by simp [sepHead]), tokenize_comma, tokenize_ws rfl, ih hne']
      cases tokenize rest <;> simp

theorem tokenize_nl_list {α : Type} (f : α → String) (g : α → List VTok)
    (hf : ∀ a rest, sepHead rest → tokenize ((f a).toList ++ rest) = (tokenize rest).map (g a ++ ·))
    (l : List α) (rest : List Char) :
    tokenize ((match l with | [] => [] | _ => (String.intercalate "\n" (l.map f)).toList ++ ['\n']) ++ rest) =
      (tokenize rest).map (l.flatMap g ++ ·) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.map_cons, List.map_nil, String.intercalate_singleton, List.append_assoc,
        List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hf a ('\n' :: rest) (by simp [sepHead]), tokenize_ws rfl]
    | cons b bs =>
      have hneM : (b :: bs).map f ≠ [] := by simp
      rw [List.map_cons, intercalate_toList_cons "\n" (f a) ((b :: bs).map f) hneM]
      simp only [List.append_assoc]
      change tokenize ((f a).toList ++ ('\n' :: ((String.intercalate "\n" ((b :: bs).map f)).toList ++ '\n' :: rest))) = _
      rw [hf a _ (by simp [sepHead]), tokenize_ws rfl]
      have ih' := ih
      simp only [List.append_assoc, List.cons_append, List.nil_append] at ih'
      rw [ih']
      cases tokenize rest <;> simp

theorem flatMap_port_eq_portListTokens (ps : List VPortDecl) (p : VPortDecl) :
    portDeclTokens p ++ ps.flatMap (fun q => .comma :: portDeclTokens q) =
      portListTokens (p :: ps) := by
  induction ps generalizing p with
  | nil => simp [portListTokens]
  | cons q qs ih =>
    simp only [portListTokens, List.flatMap_cons, List.cons_append, List.append_assoc]
    congr 1; congr 1
    exact ih q

theorem tokenize_reg_line (w : Nat) (name : String) (hv : validVerilogIdent name = true)
    (rest : List Char) (_hrest : sepHead rest) :
    tokenize ((s!"    reg  {range w}{name};").toList ++ rest) =
      (tokenize rest).map (([.kw .kwReg] ++ rangeTokens w ++ [.ident name, .semi]) ++ ·) := by
  simp only [String.toList_append, List.append_assoc]
  change tokenize (' ' :: ' ' :: ' ' :: ' ' :: 'r' :: 'e' :: 'g' :: ' ' :: ' ' ::
    ((range w).toList ++ (name.toList ++ ';' :: rest))) = _
  rw [tokenize_spaces4]
  have h1 := tokenize_kw_append "reg" .kwReg rfl ⟨rfl, rfl⟩
    (' ' :: ' ' :: ((range w).toList ++ (name.toList ++ ';' :: rest))) (by simp [sepHead])
  change tokenize ("reg".toList ++ _) = _
  rw [h1, tokenize_ws rfl, tokenize_ws rfl, tokenize_range_append w,
    tokenize_ident_append hv _ (by simp [sepHead]), tokenize_semi]
  cases tokenize rest <;> simp

theorem tokenize_mem_line (a d : Nat) (name : String) (hv : validVerilogIdent name = true)
    (rest : List Char) (_hrest : sepHead rest) :
    tokenize ((s!"    reg  {range d}{name} [0:{2 ^ a - 1}];").toList ++ rest) =
      (tokenize rest).map
        (([.kw .kwReg] ++ rangeTokens d ++
          [.ident name, .lbracket, .natLit 0, .colon, .natLit (2 ^ a - 1), .rbracket, .semi]) ++ ·) := by
  simp only [String.toList_append, List.append_assoc]
  change tokenize (' ' :: ' ' :: ' ' :: ' ' :: 'r' :: 'e' :: 'g' :: ' ' :: ' ' ::
    ((range d).toList ++ (name.toList ++ ' ' :: '[' :: ((toString 0).toList ++ ':' :: ((toString (2 ^ a - 1)).toList ++ ']' :: ';' :: rest))))) = _
  rw [tokenize_spaces4]
  have h1 := tokenize_kw_append "reg" .kwReg rfl ⟨rfl, rfl⟩
    (' ' :: ' ' :: ((range d).toList ++ (name.toList ++ ' ' :: '[' :: ((toString 0).toList ++ ':' :: ((toString (2 ^ a - 1)).toList ++ ']' :: ';' :: rest)))))
    (by simp [sepHead])
  change tokenize ("reg".toList ++ _) = _
  rw [h1, tokenize_ws rfl, tokenize_ws rfl, tokenize_range_append d,
    tokenize_ident_append hv _ (by simp [sepHead]), tokenize_ws rfl, tokenize_lbracket,
    tokenize_nat_append 0 _ (by simp [sepHead]), tokenize_colon,
    tokenize_nat_append (2 ^ a - 1) _ (by simp [sepHead]), tokenize_rbracket, tokenize_semi]
  cases tokenize rest <;> simp

theorem tokenize_wire_line (w : Nat) (name : String) (hv : validVerilogIdent name = true)
    (rest : List Char) (_hrest : sepHead rest) :
    tokenize ((s!"    wire {range w}{name};").toList ++ rest) =
      (tokenize rest).map (([.kw .kwWire] ++ rangeTokens w ++ [.ident name, .semi]) ++ ·) := by
  simp only [String.toList_append, List.append_assoc]
  change tokenize (' ' :: ' ' :: ' ' :: ' ' :: 'w' :: 'i' :: 'r' :: 'e' :: ' ' ::
    ((range w).toList ++ (name.toList ++ ';' :: rest))) = _
  rw [tokenize_spaces4]
  have h1 := tokenize_kw_append "wire" .kwWire rfl ⟨rfl, rfl⟩
    (' ' :: ((range w).toList ++ (name.toList ++ ';' :: rest))) (by simp [sepHead])
  change tokenize ("wire".toList ++ _) = _
  rw [h1, tokenize_ws rfl, tokenize_range_append w,
    tokenize_ident_append hv _ (by simp [sepHead]), tokenize_semi]
  cases tokenize rest <;> simp

theorem tokenize_assign_expr_line {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) (lhs : String) (hlhs : validVerilogIdent lhs = true)
    {w : Nat} (e : Expr R W M w) (he : e.printable = true)
    (rest : List Char) :
    tokenize ((s!"    assign {lhs} = {e.verilog N};").toList ++ rest) =
      (tokenize rest).map (([.kw .kwAssign, .ident lhs, .eq] ++ exprTokens N e ++ [.semi]) ++ ·) := by
  simp only [String.toList_append, List.append_assoc]
  change tokenize (' ' :: ' ' :: ' ' :: ' ' :: 'a' :: 's' :: 's' :: 'i' :: 'g' :: 'n' :: ' ' ::
    (lhs.toList ++ ' ' :: '=' :: ' ' :: ((e.verilog N).toList ++ ';' :: rest))) = _
  rw [tokenize_spaces4]
  have h1 := tokenize_kw_append "assign" .kwAssign rfl ⟨rfl, rfl⟩
    (' ' :: (lhs.toList ++ ' ' :: '=' :: ' ' :: ((e.verilog N).toList ++ ';' :: rest))) (by simp [sepHead])
  change tokenize ("assign".toList ++ _) = _
  rw [h1, tokenize_ws rfl, tokenize_ident_append hlhs _ (by simp [sepHead]), tokenize_ws rfl,
    tokenize_eq_sp, tokenize_expr_append hN e he _ (by simp [sepHead]), tokenize_semi]
  cases tokenize rest <;> simp

theorem tokenize_assign_ref_line (lhs rhs : String)
    (hlhs : validVerilogIdent lhs = true) (hrhs : validVerilogIdent rhs = true)
    (rest : List Char) :
    tokenize ((s!"    assign {lhs} = {rhs};").toList ++ rest) =
      (tokenize rest).map ([.kw .kwAssign, .ident lhs, .eq, .ident rhs, .semi] ++ ·) := by
  simp only [String.toList_append, List.append_assoc]
  change tokenize (' ' :: ' ' :: ' ' :: ' ' :: 'a' :: 's' :: 's' :: 'i' :: 'g' :: 'n' :: ' ' ::
    (lhs.toList ++ ' ' :: '=' :: ' ' :: (rhs.toList ++ ';' :: rest))) = _
  rw [tokenize_spaces4]
  have h1 := tokenize_kw_append "assign" .kwAssign rfl ⟨rfl, rfl⟩
    (' ' :: (lhs.toList ++ ' ' :: '=' :: ' ' :: (rhs.toList ++ ';' :: rest))) (by simp [sepHead])
  change tokenize ("assign".toList ++ _) = _
  rw [h1, tokenize_ws rfl, tokenize_ident_append hlhs _ (by simp [sepHead]), tokenize_ws rfl,
    tokenize_eq_sp, tokenize_ident_append hrhs _ (by simp [sepHead]), tokenize_semi]
  cases tokenize rest <;> simp

theorem tokenize_reset_line (lhs : String) (hlhs : validVerilogIdent lhs = true)
    (w : Nat) (hw : 0 < w) (v : Nat) (hv : v < 2 ^ w) (rest : List Char) :
    tokenize ((s!"            {lhs} <= {hexLit w v};").toList ++ rest) =
      (tokenize rest).map ([.ident lhs, .ltEq, .sizedLit w v, .semi] ++ ·) := by
  simp only [String.toList_append, List.append_assoc]
  change tokenize (' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' ::
    (lhs.toList ++ ' ' :: '<' :: '=' :: ' ' :: ((hexLit w v).toList ++ ';' :: rest))) = _
  rw [tokenize_spaces12, tokenize_ident_append hlhs _ (by simp [sepHead]), tokenize_ws rfl,
    tokenize_ltEq_sp, tokenize_hexLit_append w hw v hv _ (by simp [sepHead]), tokenize_semi]
  cases tokenize rest <;> simp

theorem tokenize_next_line_ident (lhs rhs : String)
    (hlhs : validVerilogIdent lhs = true) (hrhs : validVerilogIdent rhs = true)
    (rest : List Char) :
    tokenize ((s!"            {lhs} <= {rhs};").toList ++ rest) =
      (tokenize rest).map ([.ident lhs, .ltEq, .ident rhs, .semi] ++ ·) := by
  simp only [String.toList_append, List.append_assoc]
  change tokenize (' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' ::
    (lhs.toList ++ ' ' :: '<' :: '=' :: ' ' :: (rhs.toList ++ ';' :: rest))) = _
  rw [tokenize_spaces12, tokenize_ident_append hlhs _ (by simp [sepHead]), tokenize_ws rfl,
    tokenize_ltEq_sp, tokenize_ident_append hrhs _ (by simp [sepHead]), tokenize_semi]
  cases tokenize rest <;> simp

theorem tokenize_next_line_expr {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) (lhs : String) (hlhs : validVerilogIdent lhs = true)
    {w : Nat} (e : Expr R W M w) (he : e.printable = true) (rest : List Char) :
    tokenize ((s!"            {lhs} <= {e.verilog N};").toList ++ rest) =
      (tokenize rest).map (([.ident lhs, .ltEq] ++ exprTokens N e ++ [.semi]) ++ ·) := by
  simp only [String.toList_append, List.append_assoc]
  change tokenize (' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' ::
    (lhs.toList ++ ' ' :: '<' :: '=' :: ' ' :: ((e.verilog N).toList ++ ';' :: rest))) = _
  rw [tokenize_spaces12, tokenize_ident_append hlhs _ (by simp [sepHead]), tokenize_ws rfl,
    tokenize_ltEq_sp, tokenize_expr_append hN e he _ (by simp [sepHead]), tokenize_semi]
  cases tokenize rest <;> simp

theorem tokenize_memwrite_line {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) {a d : Nat} (k : M a d) (p : WritePort R W M a d)
    (hp : (p.en.printable && p.addr.printable && p.data.printable) = true) (rest : List Char) :
    tokenize ((s!"    always @(posedge clk) if (!rst && {p.en.verilog N}) {N.mem k}[{p.addr.verilog N}] <= {p.data.verilog N};").toList ++ rest) =
      (tokenize rest).map
        (([.kw .kwAlways, .at, .lparen, .kw .kwPosedge, .ident "clk", .rparen, .kw .kwIf, .lparen,
           .bang, .ident "rst", .ampAmp] ++ exprTokens N p.en ++ [.rparen, .ident (N.mem k), .lbracket] ++
          exprTokens N p.addr ++ [.rbracket, .ltEq] ++ exprTokens N p.data ++ [.semi]) ++ ·) := by
  simp only [Bool.and_eq_true] at hp
  simp only [String.toList_append, List.append_assoc]
  change tokenize (' ' :: ' ' :: ' ' :: ' ' :: 'a' :: 'l' :: 'w' :: 'a' :: 'y' :: 's' :: ' ' :: '@' :: '(' ::
    'p' :: 'o' :: 's' :: 'e' :: 'd' :: 'g' :: 'e' :: ' ' :: 'c' :: 'l' :: 'k' :: ')' :: ' ' ::
    'i' :: 'f' :: ' ' :: '(' :: '!' :: 'r' :: 's' :: 't' :: ' ' :: '&' :: '&' :: ' ' ::
    ((p.en.verilog N).toList ++ ')' :: ' ' :: ((N.mem k).toList ++ '[' ::
    ((p.addr.verilog N).toList ++ ']' :: ' ' :: '<' :: '=' :: ' ' :: ((p.data.verilog N).toList ++ ';' :: rest))))) = _
  rw [tokenize_spaces4]
  have hAlways := tokenize_kw_append "always" .kwAlways rfl ⟨rfl, rfl⟩
    (' ' :: '@' :: '(' :: 'p' :: 'o' :: 's' :: 'e' :: 'd' :: 'g' :: 'e' :: ' ' :: 'c' :: 'l' :: 'k' :: ')' :: ' ' ::
     'i' :: 'f' :: ' ' :: '(' :: '!' :: 'r' :: 's' :: 't' :: ' ' :: '&' :: '&' :: ' ' ::
     ((p.en.verilog N).toList ++ ')' :: ' ' :: ((N.mem k).toList ++ '[' ::
     ((p.addr.verilog N).toList ++ ']' :: ' ' :: '<' :: '=' :: ' ' :: ((p.data.verilog N).toList ++ ';' :: rest)))))
    (by simp [sepHead])
  have hPosedge := tokenize_kw_append "posedge" .kwPosedge rfl ⟨rfl, rfl⟩
    (' ' :: 'c' :: 'l' :: 'k' :: ')' :: ' ' :: 'i' :: 'f' :: ' ' :: '(' :: '!' :: 'r' :: 's' :: 't' :: ' ' :: '&' :: '&' :: ' ' ::
     ((p.en.verilog N).toList ++ ')' :: ' ' :: ((N.mem k).toList ++ '[' ::
     ((p.addr.verilog N).toList ++ ']' :: ' ' :: '<' :: '=' :: ' ' :: ((p.data.verilog N).toList ++ ';' :: rest)))))
    (by simp [sepHead])
  have hClk := tokenize_ident_append (s := "clk") rfl
    (')' :: ' ' :: 'i' :: 'f' :: ' ' :: '(' :: '!' :: 'r' :: 's' :: 't' :: ' ' :: '&' :: '&' :: ' ' ::
     ((p.en.verilog N).toList ++ ')' :: ' ' :: ((N.mem k).toList ++ '[' ::
     ((p.addr.verilog N).toList ++ ']' :: ' ' :: '<' :: '=' :: ' ' :: ((p.data.verilog N).toList ++ ';' :: rest)))))
    (by simp [sepHead])
  have hIf := tokenize_kw_append "if" .kwIf rfl ⟨rfl, rfl⟩
    (' ' :: '(' :: '!' :: 'r' :: 's' :: 't' :: ' ' :: '&' :: '&' :: ' ' ::
     ((p.en.verilog N).toList ++ ')' :: ' ' :: ((N.mem k).toList ++ '[' ::
     ((p.addr.verilog N).toList ++ ']' :: ' ' :: '<' :: '=' :: ' ' :: ((p.data.verilog N).toList ++ ';' :: rest)))))
    (by simp [sepHead])
  have hRst := tokenize_ident_append (s := "rst") rfl
    (' ' :: '&' :: '&' :: ' ' ::
     ((p.en.verilog N).toList ++ ')' :: ' ' :: ((N.mem k).toList ++ '[' ::
     ((p.addr.verilog N).toList ++ ']' :: ' ' :: '<' :: '=' :: ' ' :: ((p.data.verilog N).toList ++ ';' :: rest)))))
    (by simp [sepHead])
  change tokenize ("always".toList ++ _) = _
  rw [hAlways, tokenize_ws rfl, tokenize_at, tokenize_lparen]
  change (((tokenize ("posedge".toList ++ _)).map _).map _).map _ = _
  rw [hPosedge, tokenize_ws rfl]
  change ((((tokenize ("clk".toList ++ _)).map _).map _).map _).map _ = _
  rw [hClk, tokenize_rparen, tokenize_ws rfl]
  change ((((((tokenize ("if".toList ++ _)).map _).map _).map _).map _).map _).map _ = _
  rw [hIf, tokenize_ws rfl, tokenize_lparen, tokenize_bang]
  change (((((((((tokenize ("rst".toList ++ _)).map _).map _).map _).map _).map _).map _).map _).map _).map _ = _
  rw [hRst, tokenize_ws rfl, tokenize_ampAmp_sp,
    tokenize_expr_append hN p.en hp.1.1 _ (by simp [sepHead]),
    tokenize_rparen, tokenize_ws rfl, tokenize_ident_append (hN.mem_valid k) _ (by simp [sepHead]),
    tokenize_lbracket, tokenize_expr_append hN p.addr hp.1.2 _ (by simp [sepHead]),
    tokenize_rbracket, tokenize_ws rfl, tokenize_ltEq_sp,
    tokenize_expr_append hN p.data hp.2 _ (by simp [sepHead]), tokenize_semi]
  cases tokenize rest <;> simp

/-! #### Section Parsers Matching Tokenized Sections -/

theorem parseRegAndMemDecls_regs_mems
    (rs : List VRegDecl) (ms : List VMemDecl)
    (hrs : ∀ r ∈ rs, 0 < r.width)
    (hms : ∀ m ∈ ms, 0 < m.dataWidth ∧ 0 < m.depth)
    (fuel : Nat) (hfuel : rs.length + ms.length ≤ fuel)
    (rest : List VTok) (hrest : ∀ r, rest ≠ .kw .kwReg :: r) :
    parseRegAndMemDecls fuel
      (rs.flatMap (fun r => [.kw .kwReg] ++ rangeTokens r.width ++ [.ident r.name, .semi]) ++
       ms.flatMap (fun m => [.kw .kwReg] ++ rangeTokens m.dataWidth ++
         [.ident m.name, .lbracket, .natLit 0, .colon, .natLit (m.depth - 1), .rbracket, .semi]) ++
       rest) = some (rs, ms, rest) := by
  induction rs generalizing fuel with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append, List.length_nil, Nat.zero_add] at hfuel ⊢
    induction ms generalizing fuel with
    | nil =>
      simp only [List.flatMap_nil, List.nil_append]
      cases fuel with
      | zero => rfl
      | succ f =>
        cases rest with
        | nil => rfl
        | cons t r =>
          cases t with
          | kw k =>
            cases k with
            | kwReg => exact absurd rfl (hrest r)
            | _ => rfl
          | _ => rfl
    | cons m ms ih =>
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
        have hm := hms m (List.mem_cons_self ..)
        have hms' : ∀ x ∈ ms, 0 < x.dataWidth ∧ 0 < x.depth := fun x hx => hms x (List.mem_cons_of_mem _ hx)
        simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
          parseRegAndMemDecls]
        rw [parseOptRange_rangeTokens m.dataWidth hm.1 _ (fun _ h => by cases h)]
        simp only [expectIdent, bind, Option.bind]
        have ih' := ih hms' f (by simp at hfuel; omega)
        simp only [List.cons_append, List.nil_append] at ih'
        rw [ih']
        have hsub : m.depth - 1 + 1 = m.depth := by omega
        simp [hsub]
  | cons r rs ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      have hr := hrs r (List.mem_cons_self ..)
      have hrs' : ∀ x ∈ rs, 0 < x.width := fun x hx => hrs x (List.mem_cons_of_mem _ hx)
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
        parseRegAndMemDecls]
      rw [parseOptRange_rangeTokens r.width hr _ (fun _ h => by cases h)]
      simp only [expectIdent, bind, Option.bind]
      have ih' := ih hrs' f (by simp at hfuel; omega)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at ih'
      rw [ih']

theorem parseWireDecls_wires (ws : List VWireDecl) (hws : ∀ w ∈ ws, 0 < w.width)
    (fuel : Nat) (hfuel : ws.length ≤ fuel)
    (rest : List VTok) (hrest : ∀ r, rest ≠ .kw .kwWire :: r) :
    parseWireDecls fuel
      (ws.flatMap (fun w => [.kw .kwWire] ++ rangeTokens w.width ++ [.ident w.name, .semi]) ++ rest) =
      some (ws, rest) := by
  induction ws generalizing fuel with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append]
    cases fuel with
    | zero => rfl
    | succ f =>
      cases rest with
      | nil => rfl
      | cons t r =>
        cases t with
        | kw k =>
          cases k with
          | kwWire => exact absurd rfl (hrest r)
          | _ => rfl
        | _ => rfl
  | cons w ws ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      have hw := hws w (List.mem_cons_self ..)
      have hws' : ∀ x ∈ ws, 0 < x.width := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append, parseWireDecls]
      rw [parseOptRange_rangeTokens w.width hw _ (fun _ h => by cases h)]
      simp only [expectIdent, expectTok, beq_self_eq_true, ↓reduceIte, bind, Option.bind]
      have ih' := ih hws' f (by simp at hfuel; omega)
      simp only [List.cons_append, List.nil_append] at ih'
      rw [ih']

theorem parseAssigns_list (as : List (VContAssign × List VTok))
    (has : ∀ p ∈ as, ∀ rest, notInfixTok rest → parseVExprTokens (p.2 ++ rest) = some (p.1.rhs, rest))
    (fuel : Nat) (hfuel : as.length ≤ fuel)
    (rest : List VTok) (hrest : ∀ r, rest ≠ .kw .kwAssign :: r) :
    parseAssigns fuel
      (as.flatMap (fun p => [.kw .kwAssign, .ident p.1.lhs, .eq] ++ p.2 ++ [.semi]) ++ rest) =
      some (as.map (·.1), rest) := by
  induction as generalizing fuel with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append, List.map_nil]
    cases fuel with
    | zero => rfl
    | succ f =>
      cases rest with
      | nil => rfl
      | cons t r =>
        cases t with
        | kw k =>
          cases k with
          | kwAssign => exact absurd rfl (hrest r)
          | _ => rfl
        | _ => rfl
  | cons a as ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      have ha := has a (List.mem_cons_self ..)
      have has' : ∀ p ∈ as, ∀ r, notInfixTok r → parseVExprTokens (p.2 ++ r) = some (p.1.rhs, r) :=
        fun p hp => has p (List.mem_cons_of_mem _ hp)
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
        List.map_cons, parseAssigns, expectIdent, expectTok, beq_self_eq_true, ↓reduceIte,
        bind, Option.bind]
      rw [ha _ (notInfix_semi _)]
      simp only [beq_self_eq_true, ↓reduceIte]
      have ih' := ih has' f (by simp at hfuel; omega)
      simp only [List.cons_append, List.nil_append] at ih'
      rw [ih']

theorem parseRegUpdates_list (us : List (VRegUpdate × List VTok))
    (hus : ∀ p ∈ us, ∀ rest, notInfixTok rest → parseVExprTokens (p.2 ++ rest) = some (p.1.rhs, rest))
    (fuel : Nat) (hfuel : us.length ≤ fuel)
    (rest : List VTok) :
    parseRegUpdates fuel
      (us.flatMap (fun p => [.ident p.1.lhs, .ltEq] ++ p.2 ++ [.semi]) ++ .kw .kwEnd :: rest) =
      some (us.map (·.1), rest) := by
  induction us generalizing fuel with
  | nil => simp [parseRegUpdates]
  | cons u us ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      have hu := hus u (List.mem_cons_self ..)
      have hus' : ∀ p ∈ us, ∀ r, notInfixTok r → parseVExprTokens (p.2 ++ r) = some (p.1.rhs, r) :=
        fun p hp => hus p (List.mem_cons_of_mem _ hp)
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
        List.map_cons, parseRegUpdates, bind, Option.bind]
      rw [hu _ (notInfix_semi _)]
      simp only [expectTok, beq_self_eq_true, ↓reduceIte]
      have ih' := ih hus' f (by simp at hfuel; omega)
      simp only [List.cons_append, List.nil_append] at ih'
      rw [ih']

theorem parseVExprTokens_notRstAnd (N : Names R W M) (e : Expr R W M 1) (rest : List VTok) :
    parseVExprTokens (.bang :: .ident "rst" :: .ampAmp :: (exprTokens N e ++ .rparen :: rest)) =
      some (.binOp .logAnd (.unOp .logNot (.ident "rst")) (exprToVExpr N e), .rparen :: rest) := by
  unfold parseVExprTokens
  let n := (exprTokens N e ++ .rparen :: rest).length + 2
  have hfl : (.bang :: .ident "rst" :: .ampAmp :: (exprTokens N e ++ .rparen :: rest)).length + 1 = n + 2 := by
    simp [n]
  rw [hfl]
  have he := parsePrimary_exprTokens N e (n + 1) (.rparen :: rest) (by simp [n]; omega) (fun _ h => by cases h)
  have ⟨t, ts, hteq, hnt, hnb, _⟩ := exprTokens_head_safe N e
  have hue := parseUnary_of_primary
    (fun r => by rw [hteq, List.cons_append]; exact ⟨fun h => hnt (List.cons.inj h).1, fun h => hnb (List.cons.inj h).1⟩)
    he
  have huL : parseUnary (n + 2) (.bang :: .ident "rst" :: .ampAmp :: (exprTokens N e ++ .rparen :: rest)) =
      some (.unOp .logNot (.ident "rst"), .ampAmp :: (exprTokens N e ++ .rparen :: rest)) := by
    simp [parseUnary, parsePrimary]
  have hboL := parseBitOr_of_unary huL (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  have hboR := parseBitOr_of_unary hue (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  have hla : parseLogAnd (n + 2) (.bang :: .ident "rst" :: .ampAmp :: (exprTokens N e ++ .rparen :: rest)) =
      some (.binOp .logAnd (.unOp .logNot (.ident "rst")) (exprToVExpr N e), .rparen :: rest) := by
    simp only [parseLogAnd, hboL, bind, Option.bind, parseLogAndTail, hboR,
      parseLogAndTail_stop n (.binOp .logAnd (.unOp .logNot (.ident "rst")) (exprToVExpr N e))
        (rest := .rparen :: rest) (fun _ h => by cases h)]
  exact parseCond_of_logAnd hla (notInfix_rparen rest)

theorem parseMemWrites_list {N : Names R W M} (m : Module R W M)
    (ms : List (Σ a, Σ d, M a d))
    (fuel : Nat) (hfuel : ms.length ≤ fuel)
    (rest : List VTok) (hrest : ∀ r, rest ≠ .kw .kwAlways :: r) :
    parseMemWrites fuel
      (ms.flatMap (fun ⟨_, _, k⟩ =>
        let p := m.write k
        [.kw .kwAlways, .at, .lparen, .kw .kwPosedge, .ident "clk", .rparen, .kw .kwIf, .lparen,
         .bang, .ident "rst", .ampAmp] ++ exprTokens N p.en ++ [.rparen, .ident (N.mem k), .lbracket] ++
        exprTokens N p.addr ++ [.rbracket, .ltEq] ++ exprTokens N p.data ++ [.semi]) ++ rest) =
      some (ms.map (fun ⟨_, _, k⟩ =>
        let p := m.write k
        { cond := .binOp .logAnd (.unOp .logNot (.ident "rst")) (exprToVExpr N p.en)
          mem := N.mem k
          addr := exprToVExpr N p.addr
          data := exprToVExpr N p.data }), rest) := by
  induction ms generalizing fuel with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append, List.map_nil]
    cases fuel with
    | zero => rfl
    | succ f =>
      cases rest with
      | nil => rfl
      | cons t r =>
        cases t with
        | kw k =>
          cases k with
          | kwAlways => exact absurd rfl (hrest r)
          | _ => rfl
        | _ => rfl
  | cons entry ms ih =>
    rcases entry with ⟨a, d, k⟩
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
        List.map_cons, parseMemWrites, bind, Option.bind]
      rw [parseVExprTokens_notRstAnd N (m.write k).en]
      simp only [expectTok, expectIdent, beq_self_eq_true, ↓reduceIte]
      rw [parseVExprTokens_exprTokens N (m.write k).addr _ (notInfix_rbracket _)]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [parseVExprTokens_exprTokens N (m.write k).data _ (notInfix_semi _)]
      simp only [beq_self_eq_true, ↓reduceIte]
      have ih' := ih f (by simp at hfuel; omega)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at ih'
      rw [ih']

/-- Complete token stream produced by lexing `m.verilog N inputs`. -/
def moduleTokens (m : Module R W M) (N : Names R W M)
    (inputs : List (String × Σ w, R w)) : List VTok :=
  let vm := moduleToVModule m N inputs
  [.kw .kwModule, .ident N.module, .lparen] ++
  portListTokens vm.ports ++ [.rparen, .semi] ++
  vm.regs.flatMap (fun r => [.kw .kwReg] ++ rangeTokens r.width ++ [.ident r.name, .semi]) ++
  vm.mems.flatMap (fun md => [.kw .kwReg] ++ rangeTokens md.dataWidth ++
    [.ident md.name, .lbracket, .natLit 0, .colon, .natLit (md.depth - 1), .rbracket, .semi]) ++
  vm.wires.flatMap (fun w => [.kw .kwWire] ++ rangeTokens w.width ++ [.ident w.name, .semi]) ++
  N.wires.flatMap (fun ⟨_, x⟩ => [.kw .kwAssign, .ident (N.wire x), .eq] ++ exprTokens N (m.wire x) ++ [.semi]) ++
  N.outputs.flatMap (fun (name, ⟨_, x⟩) => [.kw .kwAssign, .ident name, .eq, .ident (x.verilog N), .semi]) ++
  [.kw .kwAlways, .at, .lparen, .kw .kwPosedge, .ident "clk", .rparen, .kw .kwBegin,
   .kw .kwIf, .lparen, .ident "rst", .rparen, .kw .kwBegin] ++
  N.regs.flatMap (fun ⟨w, r⟩ => [.ident (N.reg r), .ltEq, .sizedLit w (m.init r).toNat, .semi]) ++
  [.kw .kwEnd, .kw .kwElse, .kw .kwBegin] ++
  N.regs.flatMap (fun ⟨_, r⟩ =>
    [.ident (N.reg r), .ltEq] ++
    (match inputPortFor N inputs r with
     | some p => [.ident p]
     | none => exprTokens N (m.next r)) ++ [.semi]) ++
  [.kw .kwEnd, .kw .kwEnd] ++
  N.mems.flatMap (fun ⟨_, _, k⟩ =>
    let p := m.write k
    [.kw .kwAlways, .at, .lparen, .kw .kwPosedge, .ident "clk", .rparen, .kw .kwIf, .lparen,
     .bang, .ident "rst", .ampAmp] ++ exprTokens N p.en ++ [.rparen, .ident (N.mem k), .lbracket] ++
    exprTokens N p.addr ++ [.rbracket, .ltEq] ++ exprTokens N p.data ++ [.semi]) ++
  [.kw .kwEndmodule]

theorem tokenize_module {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (m : Module R W M) (hN : NamesWf N inputs) (hm : ModuleWf m) :
    tokenizeString (m.verilog N inputs) = some (moduleTokens m N inputs) := by
  unfold tokenizeString Module.verilog
  dsimp only
  -- Break the newline-intercalated list into its sections using `intercalate_append_nonempty`
  let hdr := N.header.map (s!"// {·}")
  let portLines :=
    ["    input  wire clk", "    input  wire rst"] ++
    (inputs.map (fun (name, ⟨w, _⟩) => s!"    input  wire {range w}{name}") ++
    N.outputs.map (fun (name, ⟨w, _⟩) => s!"    output wire {range w}{name}"))
  let regLines := N.regs.map fun ⟨w, r⟩ => s!"    reg  {range w}{N.reg r};"
  let memLines := N.mems.map fun ⟨a, d, k⟩ => s!"    reg  {range d}{N.mem k} [0:{2 ^ a - 1}];"
  let wireLines := N.wires.map fun ⟨w, x⟩ => s!"    wire {range w}{N.wire x};"
  let assignLines := N.wires.map fun ⟨_, x⟩ => s!"    assign {N.wire x} = {(m.wire x).verilog N};"
  let outLines := N.outputs.map fun (name, ⟨_, x⟩) => s!"    assign {name} = {x.verilog N};"
  let resetLines := N.regs.map fun ⟨w, r⟩ => s!"            {N.reg r} <= {hexLit w (m.init r).toNat};"
  let nextLines := N.regs.map fun ⟨_, r⟩ =>
    s!"            {N.reg r} <= {(inputPortFor N inputs r).getD ((m.next r).verilog N)};"
  let writeLines := N.mems.map fun ⟨_, _, k⟩ =>
    let p := m.write k
    s!"    always @(posedge clk) if (!rst && {p.en.verilog N}) {N.mem k}[{p.addr.verilog N}] <= {p.data.verilog N};"
  change tokenize (String.intercalate "\n"
    (hdr ++ [s!"module {N.module} ("] ++ [String.intercalate ",\n" portLines] ++ [");"] ++
     regLines ++ memLines ++ wireLines ++ [""] ++ assignLines ++ [""] ++ outLines ++
     ["", "    always @(posedge clk) begin", "        if (rst) begin"] ++
     resetLines ++ ["        end else begin"] ++ nextLines ++ ["        end", "    end"] ++
     writeLines ++ ["endmodule", ""])).toList = some (moduleTokens m N inputs)
  -- Helper for splitting `intercalate "\n"` with non-empty tail
  have hTail : ∀ (a : String) (l : List String), l ≠ [] →
      (String.intercalate "\n" (a :: l)).toList = a.toList ++ '\n' :: (String.intercalate "\n" l).toList := by
    intro a l hl
    simpa [List.append_assoc] using intercalate_toList_cons "\n" a l hl
  -- Step 1: Strip header comments
  have h1 : ∀ (rest : List String) (hne : rest ≠ []),
      tokenize ((String.intercalate "\n" (hdr ++ rest)).toList) =
      tokenize ((String.intercalate "\n" rest).toList) := by
    intro rest hne
    rw [intercalate_append_nonempty "\n" hdr rest hne]
    cases hhdr : N.header with
    | nil => simp [hdr, hhdr]
    | cons h0 hs =>
      simp only [hdr, hhdr, List.map_cons, List.append_assoc]
      have hnl : ∀ s ∈ h0 :: hs, ¬('\n' ∈ s.toList) := fun s hs' => hN.headerNoNl s (hhdr ▸ hs')
      simpa [List.append_assoc] using tokenize_header_lines (h0 :: hs) hnl (String.intercalate "\n" rest).toList
  -- Apply h1 to strip header
  rw [show hdr ++ [s!"module {N.module} ("] ++ [String.intercalate ",\n" portLines] ++ [");"] ++
      regLines ++ memLines ++ wireLines ++ [""] ++ assignLines ++ [""] ++ outLines ++
      ["", "    always @(posedge clk) begin", "        if (rst) begin"] ++
      resetLines ++ ["        end else begin"] ++ nextLines ++ ["        end", "    end"] ++
      writeLines ++ ["endmodule", ""] =
      hdr ++ ([s!"module {N.module} (", String.intercalate ",\n" portLines, ");"] ++
        regLines ++ memLines ++ wireLines ++ [""] ++ assignLines ++ [""] ++ outLines ++
        ["", "    always @(posedge clk) begin", "        if (rst) begin"] ++
        resetLines ++ ["        end else begin"] ++ nextLines ++ ["        end", "    end"] ++
        writeLines ++ ["endmodule", ""]) by simp [List.append_assoc]]
  rw [h1 _ (by simp)]
  simp only [List.cons_append, List.nil_append]
  -- Step 2: `module <name> (`
  rw [hTail _ _ (by simp), hTail _ _ (by simp), hTail _ _ (by simp)]
  -- Peel `module <name> (\n`
  have hMod : ∀ (rest : List Char),
      tokenize ((s!"module {N.module} (").toList ++ '\n' :: rest) =
      (tokenize rest).map (fun ts => .kw .kwModule :: .ident N.module :: .lparen :: ts) := by
    intro rest
    simp only [String.toList_append, List.append_assoc]
    change tokenize ("module".toList ++ (' ' :: (N.module.toList ++ ' ' :: '(' :: '\n' :: rest))) = _
    rw [tokenize_kw_append "module" .kwModule rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
      tokenize_ws rfl, tokenize_ident_append hN.modValid _ (by simp [sepHead]),
      tokenize_ws rfl, tokenize_lparen, tokenize_ws rfl]
    cases tokenize rest <;> simp
  rw [hMod]
  -- Step 3: port list
  have hPorts : ∀ (rest : List Char), sepHead rest →
      tokenize ((String.intercalate ",\n" portLines).toList ++ rest) =
      (tokenize rest).map (portListTokens (moduleToVModule m N inputs).ports ++ ·) := by
    intro rest hrest
    let allPorts := (moduleToVModule m N inputs).ports
    let fmtPort : VPortDecl → String := fun p =>
      match p.dir with
      | .input => s!"    input  wire {range p.width}{p.name}"
      | .output => s!"    output wire {range p.width}{p.name}"
    have hPortEq : portLines = allPorts.map fmtPort := by
      simp only [portLines, allPorts, moduleToVModule, fmtPort, range, List.map_append,
        List.map_cons, List.map_map, Function.comp_def, List.cons_append,
        List.nil_append, ite_true]
      rfl
    rw [hPortEq]
    have hPortTok : ∀ (p : VPortDecl) (r : List Char), p ∈ allPorts → sepHead r →
        tokenize ((fmtPort p).toList ++ r) = (tokenize r).map (portDeclTokens p ++ ·) := by
      intro p r hp hr
      have hv : validVerilogIdent p.name = true := by
        simp only [allPorts, moduleToVModule, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_map] at hp
        rcases hp with ((rfl | rfl) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
        · rfl
        · rfl
        · exact hN.input_valid hq
        · exact hN.output_valid hq
      cases p with | mk dir w name =>
      cases dir
      · exact tokenize_port_line_in w name hv r hr
      · exact tokenize_port_line_out w name hv r hr
    -- Induction on non-empty port list
    have hgen : ∀ (l : List VPortDecl), l ≠ [] → (∀ p ∈ l, p ∈ allPorts) →
        ∀ r, sepHead r →
        tokenize ((String.intercalate ",\n" (l.map fmtPort)).toList ++ r) =
          (tokenize r).map (portListTokens l ++ ·) := by
      intro l
      induction l with
      | nil => intro hne; exact absurd rfl hne
      | cons a as ih =>
        intro _ hmem r hr
        cases as with
        | nil =>
          simp only [List.map_cons, List.map_nil, String.intercalate, portListTokens]
          exact hPortTok a r (hmem a (List.mem_cons_self ..)) hr
        | cons b bs =>
          have hneM : (b :: bs).map fmtPort ≠ [] := by simp
          rw [List.map_cons, intercalate_toList_cons ",\n" (fmtPort a) _ hneM]
          simp only [List.append_assoc]
          change tokenize ((fmtPort a).toList ++ (',' :: '\n' :: ((String.intercalate ",\n" ((b :: bs).map fmtPort)).toList ++ r))) = _
          rw [hPortTok a _ (hmem a (List.mem_cons_self ..)) (by simp [sepHead]),
            tokenize_comma, tokenize_ws rfl,
            ih (by simp) (fun q hq => hmem q (List.mem_cons_of_mem _ hq)) r hr]
          cases tokenize r <;> simp [portListTokens, List.append_assoc]
    exact hgen allPorts (by simp [allPorts, moduleToVModule]) (fun _ h => h) rest hrest
  rw [hPorts _ (by simp [sepHead]), tokenize_ws rfl]
  -- Step 4: `);`
  change ((tokenize (')' :: ';' :: '\n' :: _)).map _).map _ = _
  rw [tokenize_rparen, tokenize_semi, tokenize_ws rfl]
  -- Step 5: Helper for section lists followed by non-empty tail
  have hSec : ∀ {α : Type} (l : List α) (f : α → String) (g : α → List VTok)
      (hf : ∀ a ∈ l, ∀ r, sepHead r → tokenize ((f a).toList ++ r) = (tokenize r).map (g a ++ ·))
      (tail : List String) (htail : tail ≠ []),
      tokenize ((String.intercalate "\n" (l.map f ++ tail)).toList) =
      (tokenize ((String.intercalate "\n" tail).toList)).map (l.flatMap g ++ ·) := by
    intro α l f g hf tail htail
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.cons_append]
      have hne : as.map f ++ tail ≠ [] := by
        cases as <;> simp [htail]
      rw [hTail _ _ hne, hf a (List.mem_cons_self ..) _ (by simp [sepHead]), tokenize_ws rfl,
        ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))]
      cases tokenize (String.intercalate "\n" tail).toList <;> simp [List.append_assoc]
  -- Step 5a: regs, mems, wires
  rw [show regLines ++ memLines ++ wireLines ++ [""] ++ assignLines ++ [""] ++ outLines ++
      ["", "    always @(posedge clk) begin", "        if (rst) begin"] ++
      resetLines ++ ["        end else begin"] ++ nextLines ++ ["        end", "    end"] ++
      writeLines ++ ["endmodule", ""] =
      regLines ++ (memLines ++ (wireLines ++ ("" :: (assignLines ++ ("" :: (outLines ++
        ("" :: "    always @(posedge clk) begin" :: "        if (rst) begin" ::
        (resetLines ++ ("        end else begin" :: (nextLines ++ ("        end" :: "    end" ::
        (writeLines ++ ["endmodule", ""])))))))))))) by simp [List.append_assoc]]
  rw [hSec N.regs _ (fun ⟨w, r⟩ => [.kw .kwReg] ++ rangeTokens w ++ [.ident (N.reg r), .semi])
    (fun ⟨w, r⟩ _ r' hr' => tokenize_reg_line w (N.reg r) (hN.reg_valid r) r' hr') _ (by simp)]
  rw [hSec N.mems _ (fun ⟨a, d, k⟩ => [.kw .kwReg] ++ rangeTokens d ++
      [.ident (N.mem k), .lbracket, .natLit 0, .colon, .natLit (2 ^ a - 1), .rbracket, .semi])
    (fun ⟨a, d, k⟩ _ r' hr' => tokenize_mem_line a d (N.mem k) (hN.mem_valid k) r' hr') _ (by simp)]
  rw [hSec N.wires _ (fun ⟨w, x⟩ => [.kw .kwWire] ++ rangeTokens w ++ [.ident (N.wire x), .semi])
    (fun ⟨w, x⟩ _ r' hr' => tokenize_wire_line w (N.wire x) (hN.wire_valid x) r' hr') _ (by simp)]
  -- Blank line
  rw [hTail "" _ (by simp)]; simp only [String.toList_empty, List.nil_append]; rw [tokenize_ws (c := '\n') rfl]
  -- Assign wires
  dsimp only [assignLines]
  rw [hSec N.wires _ (fun ⟨_, x⟩ => [.kw .kwAssign, .ident (N.wire x), .eq] ++ exprTokens N (m.wire x) ++ [.semi])
    (fun ⟨_, x⟩ _ r' _ => tokenize_assign_expr_line hN (N.wire x) (hN.wire_valid x) (m.wire x) (hm.wirePrintable x) r') _ (by simp)]
  -- Blank line
  rw [hTail "" _ (by simp)]; simp only [String.toList_empty, List.nil_append]; rw [tokenize_ws (c := '\n') rfl]
  -- Assign outputs
  dsimp only [outLines]
  rw [hSec N.outputs _ (fun (name, ⟨_, x⟩) => [.kw .kwAssign, .ident name, .eq, .ident (x.verilog N), .semi])
    (fun p hp r' _ => tokenize_assign_ref_line p.1 (p.2.2.verilog N) (hN.output_valid hp) (hN.ref_valid p.2.2) r') _ (by simp)]
  -- Blank line + `always @(posedge clk) begin` + `if (rst) begin`
  rw [hTail "" _ (by simp)]; simp only [String.toList_empty, List.nil_append]; rw [tokenize_ws (c := '\n') rfl]
  rw [hTail _ _ (by simp), hTail _ _ (by simp)]
  have hAlwaysBegin : ∀ (rest : List Char),
      tokenize (("    always @(posedge clk) begin").toList ++ '\n' ::
        (("        if (rst) begin").toList ++ '\n' :: rest)) =
      (tokenize rest).map
        ([.kw .kwAlways, .at, .lparen, .kw .kwPosedge, .ident "clk", .rparen, .kw .kwBegin,
          .kw .kwIf, .lparen, .ident "rst", .rparen, .kw .kwBegin] ++ ·) := by
    intro rest
    change tokenize (' ' :: ' ' :: ' ' :: ' ' :: 'a' :: 'l' :: 'w' :: 'a' :: 'y' :: 's' :: ' ' :: '@' :: '(' ::
      'p' :: 'o' :: 's' :: 'e' :: 'd' :: 'g' :: 'e' :: ' ' :: 'c' :: 'l' :: 'k' :: ')' :: ' ' ::
      'b' :: 'e' :: 'g' :: 'i' :: 'n' :: '\n' ::
      ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: 'i' :: 'f' :: ' ' :: '(' ::
      'r' :: 's' :: 't' :: ')' :: ' ' :: 'b' :: 'e' :: 'g' :: 'i' :: 'n' :: '\n' :: rest) = _
    rw [tokenize_spaces4]
    change tokenize ("always".toList ++ _) = _
    rw [tokenize_kw_append "always" .kwAlways rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
      tokenize_ws rfl, tokenize_at, tokenize_lparen]
    change (((tokenize ("posedge".toList ++ _)).map _).map _).map _ = _
    rw [tokenize_kw_append "posedge" .kwPosedge rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]), tokenize_ws rfl]
    change ((((tokenize ("clk".toList ++ _)).map _).map _).map _).map _ = _
    rw [tokenize_ident_append (s := "clk") rfl _ (by simp [sepHead]), tokenize_rparen, tokenize_ws rfl]
    change ((((((tokenize ("begin".toList ++ _)).map _).map _).map _).map _).map _).map _ = _
    rw [tokenize_kw_append "begin" .kwBegin rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]), tokenize_ws rfl,
      tokenize_spaces8]
    change (((((((tokenize ("if".toList ++ _)).map _).map _).map _).map _).map _).map _).map _ = _
    rw [tokenize_kw_append "if" .kwIf rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]), tokenize_ws rfl, tokenize_lparen]
    change (((((((((tokenize ("rst".toList ++ _)).map _).map _).map _).map _).map _).map _).map _).map _).map _ = _
    rw [tokenize_ident_append (s := "rst") rfl _ (by simp [sepHead]), tokenize_rparen, tokenize_ws rfl]
    change (((((((((((tokenize ("begin".toList ++ _)).map _).map _).map _).map _).map _).map _).map _).map _).map _).map _).map _ = _
    rw [tokenize_kw_append "begin" .kwBegin rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]), tokenize_ws rfl]
    cases tokenize rest <;> simp
  rw [hAlwaysBegin]
  -- Reset lines
  rw [hSec N.regs _ (fun ⟨w, r⟩ => [.ident (N.reg r), .ltEq, .sizedLit w (m.init r).toNat, .semi])
    (fun ⟨w, r⟩ _ r' _ => tokenize_reset_line (N.reg r) (hN.reg_valid r) w (hN.reg_pos r) (m.init r).toNat (m.init r).isLt r')
    _ (by simp)]
  -- `end else begin`
  rw [hTail _ _ (by simp)]
  have hElseBegin : ∀ (rest : List Char),
      tokenize (("        end else begin").toList ++ '\n' :: rest) =
      (tokenize rest).map ([.kw .kwEnd, .kw .kwElse, .kw .kwBegin] ++ ·) := by
    intro rest
    change tokenize (' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: 'e' :: 'n' :: 'd' :: ' ' ::
      'e' :: 'l' :: 's' :: 'e' :: ' ' :: 'b' :: 'e' :: 'g' :: 'i' :: 'n' :: '\n' :: rest) = _
    rw [tokenize_spaces8]
    change tokenize ("end".toList ++ _) = _
    rw [tokenize_kw_append "end" .kwEnd rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]), tokenize_ws rfl]
    change (tokenize ("else".toList ++ _)).map _ = _
    rw [tokenize_kw_append "else" .kwElse rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]), tokenize_ws rfl]
    change ((tokenize ("begin".toList ++ _)).map _).map _ = _
    rw [tokenize_kw_append "begin" .kwBegin rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]), tokenize_ws rfl]
    cases tokenize rest <;> simp
  rw [hElseBegin]
  -- Next lines
  dsimp only [nextLines]
  rw [hSec N.regs _ (fun ⟨_, r⟩ =>
      [.ident (N.reg r), .ltEq] ++
      (match inputPortFor N inputs r with | some p => [.ident p] | none => exprTokens N (m.next r)) ++ [.semi])
    (fun ⟨w, r⟩ _ r' _ => by
      change tokenize ((s!"            {N.reg r} <= {(inputPortFor N inputs r).getD ((m.next r).verilog N)};").toList ++ r') = _
      cases hp : inputPortFor N inputs r with
      | none =>
        simp only [hp, Option.getD_none]
        exact tokenize_next_line_expr hN (N.reg r) (hN.reg_valid r) (m.next r) (hm.nextPrintable r) r'
      | some pname =>
        simp only [hp, Option.getD_some]
        unfold inputPortFor at hp
        simp only [Option.map_eq_some_iff] at hp
        obtain ⟨entry, hfind, rfl⟩ := hp
        have hmem : entry ∈ inputs := List.mem_of_find?_eq_some hfind
        exact tokenize_next_line_ident (N.reg r) entry.1 (hN.reg_valid r) (hN.input_valid hmem) r')
    _ (by simp)]
  -- `end`, `end`
  rw [hTail _ _ (by simp), hTail _ _ (by simp)]
  have hEndEnd : ∀ (rest : List Char),
      tokenize (("        end").toList ++ '\n' :: (("    end").toList ++ '\n' :: rest)) =
      (tokenize rest).map ([.kw .kwEnd, .kw .kwEnd] ++ ·) := by
    intro rest
    change tokenize (' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: 'e' :: 'n' :: 'd' :: '\n' ::
      ' ' :: ' ' :: ' ' :: ' ' :: 'e' :: 'n' :: 'd' :: '\n' :: rest) = _
    rw [tokenize_spaces8]
    change tokenize ("end".toList ++ _) = _
    rw [tokenize_kw_append "end" .kwEnd rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]), tokenize_ws rfl, tokenize_spaces4]
    change (tokenize ("end".toList ++ _)).map _ = _
    rw [tokenize_kw_append "end" .kwEnd rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]), tokenize_ws rfl]
    cases tokenize rest <;> simp
  rw [hEndEnd]
  -- Mem writes
  rw [hSec N.mems _ (fun ⟨_, _, k⟩ =>
      let p := m.write k
      [.kw .kwAlways, .at, .lparen, .kw .kwPosedge, .ident "clk", .rparen, .kw .kwIf, .lparen,
       .bang, .ident "rst", .ampAmp] ++ exprTokens N p.en ++ [.rparen, .ident (N.mem k), .lbracket] ++
      exprTokens N p.addr ++ [.rbracket, .ltEq] ++ exprTokens N p.data ++ [.semi])
    (fun ⟨_, _, k⟩ _ r' _ => tokenize_memwrite_line hN k (m.write k) (hm.writePrintable k) r')
    _ (by simp)]
  -- `endmodule\n`
  have hEndmod : tokenize ((String.intercalate "\n" ["endmodule", ""]).toList) = some [.kw .kwEndmodule] := by
    change tokenize ("endmodule".toList ++ ['\n']) = some [.kw .kwEndmodule]
    rw [tokenize_kw_append "endmodule" .kwEndmodule rfl ⟨rfl, rfl⟩ ['\n'] (by simp [sepHead]),
      tokenize_ws rfl, tokenize]
    rfl
  rw [hEndmod]
  -- Collapse nested Option.map into `some (moduleTokens m N inputs)`
  simp [moduleTokens, moduleToVModule, List.flatMap_map, List.append_assoc]

/-- Headline module parser round-trip theorem: `parseVerilogModule (m.verilog N inputs)` succeeds and
    produces the exact structured AST `moduleToVModule m N inputs`. -/
theorem parseModule_verilog {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (m : Module R W M) (hN : NamesWf N inputs) (hm : ModuleWf m) :
    parseVerilogModule (m.verilog N inputs) = some (moduleToVModule m N inputs) := by
  unfold parseVerilogModule
  rw [tokenize_module m hN hm]
  simp only [Option.bind_some]
  unfold parseVModuleTokens moduleTokens
  let vm := moduleToVModule m N inputs
  let sRegs : List VTok := vm.regs.flatMap (fun r => [.kw .kwReg] ++ rangeTokens r.width ++ [.ident r.name, .semi])
  let sMems : List VTok := vm.mems.flatMap (fun md => [.kw .kwReg] ++ rangeTokens md.dataWidth ++
    [.ident md.name, .lbracket, .natLit 0, .colon, .natLit (md.depth - 1), .rbracket, .semi])
  let sWires : List VTok := vm.wires.flatMap (fun w => [.kw .kwWire] ++ rangeTokens w.width ++ [.ident w.name, .semi])
  let sAssignW : List VTok := N.wires.flatMap (fun ⟨_, x⟩ => [.kw .kwAssign, .ident (N.wire x), .eq] ++ exprTokens N (m.wire x) ++ [.semi])
  let sAssignO : List VTok := N.outputs.flatMap (fun (name, ⟨_, x⟩) => [.kw .kwAssign, .ident name, .eq, .ident (x.verilog N), .semi])
  let sReset : List VTok := N.regs.flatMap (fun ⟨w, r⟩ => [.ident (N.reg r), .ltEq, .sizedLit w (m.init r).toNat, .semi])
  let sNext : List VTok := N.regs.flatMap (fun ⟨_, r⟩ =>
    [.ident (N.reg r), .ltEq] ++
    (match inputPortFor N inputs r with
     | some p => [.ident p]
     | none => exprTokens N (m.next r)) ++ [.semi])
  let sMemW : List VTok := N.mems.flatMap (fun ⟨_, _, k⟩ =>
    let p := m.write k
    [.kw .kwAlways, .at, .lparen, .kw .kwPosedge, .ident "clk", .rparen, .kw .kwIf, .lparen,
     .bang, .ident "rst", .ampAmp] ++ exprTokens N p.en ++ [.rparen, .ident (N.mem k), .lbracket] ++
    exprTokens N p.addr ++ [.rbracket, .ltEq] ++ exprTokens N p.data ++ [.semi])
  let ts :=
    [.kw .kwModule, .ident N.module, .lparen] ++
    portListTokens vm.ports ++ [.rparen, .semi] ++
    sRegs ++ sMems ++ sWires ++ sAssignW ++ sAssignO ++
    [.kw .kwAlways, .at, .lparen, .kw .kwPosedge, .ident "clk", .rparen, .kw .kwBegin,
     .kw .kwIf, .lparen, .ident "rst", .rparen, .kw .kwBegin] ++
    sReset ++ [.kw .kwEnd, .kw .kwElse, .kw .kwBegin] ++
    sNext ++ [.kw .kwEnd, .kw .kwEnd] ++ sMemW ++ [.kw .kwEndmodule]
  change (do
    let n := ts.length + 1
    let r1 ← expectTok (.kw .kwModule) ts
    let (modName, r2) ← expectIdent r1
    let r3 ← expectTok .lparen r2
    let (ports, r4) ← parsePortList n r3
    let r5 ← expectTok .semi r4
    let (regs, mems, r6) ← parseRegAndMemDecls n r5
    let (wires, r7) ← parseWireDecls n r6
    let (assigns, r8) ← parseAssigns n r7
    let r9 ← expectTok (.kw .kwAlways) r8
    let r10 ← expectTok .at r9
    let r11 ← expectTok .lparen r10
    let r12 ← expectTok (.kw .kwPosedge) r11
    let r13 ← expectTok (.ident "clk") r12
    let r14 ← expectTok .rparen r13
    let r15 ← expectTok (.kw .kwBegin) r14
    let r16 ← expectTok (.kw .kwIf) r15
    let r17 ← expectTok .lparen r16
    let r18 ← expectTok (.ident "rst") r17
    let r19 ← expectTok .rparen r18
    let r20 ← expectTok (.kw .kwBegin) r19
    let (resetStmts, r21) ← parseRegUpdates n r20
    let r22 ← expectTok (.kw .kwElse) r21
    let r23 ← expectTok (.kw .kwBegin) r22
    let (nextStmts, r24) ← parseRegUpdates n r23
    let r25 ← expectTok (.kw .kwEnd) r24
    let (memWrites, r26) ← parseMemWrites n r25
    let r27 ← expectTok (.kw .kwEndmodule) r26
    if r27.isEmpty then
      some {
        name := modName, ports := ports, regs := regs, mems := mems, wires := wires
        assigns := assigns, resetStmts := resetStmts, nextStmts := nextStmts, memWrites := memWrites
      }
    else none) = some vm
  -- Fuel bounds: every section list has length ≤ ts.length
  have hfm_ge : ∀ {α : Type} (f : α → List VTok) (l : List α), (∀ a ∈ l, 1 ≤ (f a).length) →
      l.length ≤ (l.flatMap f).length := by
    intro α f l h
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      omega
  have hlen_ports : vm.ports.length ≤ ts.length + 1 := by
    have hp : ∀ ps : List VPortDecl, ps.length ≤ (portListTokens ps).length := by
      intro ps; induction ps with
      | nil => simp [portListTokens]
      | cons a as ih =>
        cases as with
        | nil => cases a.dir <;> simp [portListTokens, portDeclTokens] <;> omega
        | cons b bs =>
          simp only [portListTokens, List.length_cons, List.length_append] at ih ⊢
          cases a.dir <;> simp [portDeclTokens] <;> omega
    have h1 := hp vm.ports
    simp only [ts, List.length_append, List.length_cons, List.length_nil]
    omega
  have hlen_rm : vm.regs.length + vm.mems.length ≤ ts.length + 1 := by
    have h1 : vm.regs.length ≤ sRegs.length := hfm_ge _ vm.regs (fun _ _ => by simp)
    have h2 : vm.mems.length ≤ sMems.length := hfm_ge _ vm.mems (fun _ _ => by simp)
    simp only [ts, List.length_append, List.length_cons, List.length_nil]
    omega
  have hlen_wires : vm.wires.length ≤ ts.length + 1 := by
    have h1 : vm.wires.length ≤ sWires.length := hfm_ge _ vm.wires (fun _ _ => by simp)
    simp only [ts, List.length_append, List.length_cons, List.length_nil]
    omega
  have hlen_assigns : N.wires.length + N.outputs.length ≤ ts.length + 1 := by
    have h1 : N.wires.length ≤ sAssignW.length := hfm_ge _ N.wires (fun _ _ => by simp)
    have h2 : N.outputs.length ≤ sAssignO.length := hfm_ge _ N.outputs (fun _ _ => by simp)
    simp only [ts, List.length_append, List.length_cons, List.length_nil]
    omega
  have hlen_regs : N.regs.length ≤ ts.length + 1 := by
    have h1 : N.regs.length ≤ sReset.length := hfm_ge _ N.regs (fun _ _ => by simp)
    simp only [ts, List.length_append, List.length_cons, List.length_nil]
    omega
  have hlen_mems : N.mems.length ≤ ts.length + 1 := by
    have h1 : N.mems.length ≤ sMemW.length := hfm_ge _ N.mems (fun _ _ => by simp)
    simp only [ts, List.length_append, List.length_cons, List.length_nil]
    omega
  -- Positivity bounds for port/reg/mem/wire parsers
  have hports_pos : ∀ p ∈ vm.ports, 0 < p.width := by
    intro p hp
    simp only [vm, moduleToVModule, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hp
    rcases hp with ((rfl | rfl) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · simp
    · simp
    · exact hN.inputsPos q hq
    · exact hN.outputsPos q hq
  have hregs_pos : ∀ r ∈ vm.regs, 0 < r.width := by
    intro r hr; simp only [vm, moduleToVModule, List.mem_map] at hr
    obtain ⟨q, hq, rfl⟩ := hr; exact hN.regsPos q hq
  have hmems_pos : ∀ md ∈ vm.mems, 0 < md.dataWidth ∧ 0 < md.depth := by
    intro md hmd; simp only [vm, moduleToVModule, List.mem_map] at hmd
    obtain ⟨⟨a, d, k⟩, hk, rfl⟩ := hmd
    exact ⟨(hN.memsPos ⟨a, d, k⟩ hk).2, Nat.pow_pos (by omega)⟩
  have hwires_pos : ∀ w ∈ vm.wires, 0 < w.width := by
    intro w hw; simp only [vm, moduleToVModule, List.mem_map] at hw
    obtain ⟨q, hq, rfl⟩ := hw; exact hN.wiresPos q hq
  -- Step through `parseVModuleTokens` keeping `fuel := ts.length + 1` opaque
  generalize hfuel_eq : ts.length + 1 = fuel at hlen_ports hlen_rm hlen_wires hlen_assigns hlen_regs hlen_mems ⊢
  simp only [ts, List.append_assoc, List.cons_append, List.nil_append,
    expectTok, expectIdent, beq_self_eq_true, ↓reduceIte, bind, Option.bind]
  rw [parsePortList_tokens vm.ports hports_pos fuel hlen_ports]
  simp only [beq_self_eq_true, ↓reduceIte]
  -- Non-reg head for `rest` after regs+mems
  have hafter_rm : ∀ r,
      sWires ++ (sAssignW ++ (sAssignO ++
      (.kw .kwAlways :: .at :: .lparen :: .kw .kwPosedge :: .ident "clk" :: .rparen :: .kw .kwBegin ::
       .kw .kwIf :: .lparen :: .ident "rst" :: .rparen :: .kw .kwBegin ::
       (sReset ++ (.kw .kwEnd :: .kw .kwElse :: .kw .kwBegin ::
       (sNext ++ (.kw .kwEnd :: .kw .kwEnd :: (sMemW ++ [.kw .kwEndmodule])))))))) ≠ .kw .kwReg :: r := by
    intro r
    dsimp only [sWires, sAssignW, sAssignO]
    cases vm.wires with
    | cons _ _ => simp
    | nil =>
      cases N.wires with
      | cons _ _ => simp
      | nil =>
        cases N.outputs with
        | cons _ _ => simp
        | nil => simp
  have hrm := parseRegAndMemDecls_regs_mems vm.regs vm.mems hregs_pos hmems_pos fuel hlen_rm _ hafter_rm
  change parseRegAndMemDecls fuel (sRegs ++ sMems ++ _) = _ at hrm
  rw [List.append_assoc] at hrm
  rw [hrm]
  dsimp only [bind, Option.bind]
  -- Non-wire head for `rest` after wires
  have hafter_w : ∀ r,
      sAssignW ++ (sAssignO ++
      (.kw .kwAlways :: .at :: .lparen :: .kw .kwPosedge :: .ident "clk" :: .rparen :: .kw .kwBegin ::
       .kw .kwIf :: .lparen :: .ident "rst" :: .rparen :: .kw .kwBegin ::
       (sReset ++ (.kw .kwEnd :: .kw .kwElse :: .kw .kwBegin ::
       (sNext ++ (.kw .kwEnd :: .kw .kwEnd :: (sMemW ++ [.kw .kwEndmodule]))))))) ≠ .kw .kwWire :: r := by
    intro r
    dsimp only [sAssignW, sAssignO]
    cases N.wires with
    | cons _ _ => simp
    | nil =>
      cases N.outputs with
      | cons _ _ => simp
      | nil => simp
  have hw := parseWireDecls_wires vm.wires hwires_pos fuel hlen_wires _ hafter_w
  change parseWireDecls fuel (sWires ++ _) = _ at hw
  rw [hw]
  dsimp only [bind, Option.bind]
  -- Assigns (internal wires ++ outputs)
  let assignPairs : List (VContAssign × List VTok) :=
    N.wires.map (fun ⟨_, x⟩ => ({ lhs := N.wire x, rhs := exprToVExpr N (m.wire x) }, exprTokens N (m.wire x))) ++
    N.outputs.map (fun (name, ⟨_, x⟩) => ({ lhs := name, rhs := .ident (x.verilog N) }, [.ident (x.verilog N)]))
  have hAssignToks :
      assignPairs.flatMap (fun p => [.kw .kwAssign, .ident p.1.lhs, .eq] ++ p.2 ++ [.semi]) =
      sAssignW ++ sAssignO := by
    simp [assignPairs, sAssignW, sAssignO, List.flatMap_append, List.flatMap_map]
  let restAfterAssigns : List VTok :=
    .kw .kwAlways :: .at :: .lparen :: .kw .kwPosedge :: .ident "clk" :: .rparen :: .kw .kwBegin ::
    .kw .kwIf :: .lparen :: .ident "rst" :: .rparen :: .kw .kwBegin ::
    (sReset ++ (.kw .kwEnd :: .kw .kwElse :: .kw .kwBegin ::
    (sNext ++ (.kw .kwEnd :: .kw .kwEnd :: (sMemW ++ [.kw .kwEndmodule])))))
  have hAssignParse := parseAssigns_list assignPairs (by
    intro p hp r hr
    simp only [assignPairs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨⟨_, x⟩, _, rfl⟩ | ⟨⟨name, ⟨_, x⟩⟩, _, rfl⟩
    · exact parseVExprTokens_exprTokens N (m.wire x) r hr
    · exact parseVExprTokens_exprTokens N (.ref x) r hr)
    fuel (by simp [assignPairs]; exact hlen_assigns) restAfterAssigns
    (fun _ h => by dsimp only [restAfterAssigns] at h; cases h)
  rw [hAssignToks, List.append_assoc] at hAssignParse
  change (parseAssigns fuel (sAssignW ++ (sAssignO ++ restAfterAssigns))).bind _ = _
  rw [hAssignParse]
  dsimp only [restAfterAssigns]
  simp only [beq_self_eq_true, ↓reduceIte, Option.bind]
  -- Reset updates
  let resetPairs : List (VRegUpdate × List VTok) :=
    N.regs.map (fun ⟨w, r⟩ => ({ lhs := N.reg r, rhs := .sizedLit w (m.init r).toNat }, [.sizedLit w (m.init r).toNat]))
  have hResetToks :
      resetPairs.flatMap (fun p => [.ident p.1.lhs, .ltEq] ++ p.2 ++ [.semi]) = sReset := by
    simp [resetPairs, sReset, List.flatMap_map]
  have hResetParse := parseRegUpdates_list resetPairs (by
    intro p hp r hr
    simp only [resetPairs, List.mem_map] at hp
    obtain ⟨⟨w, reg⟩, _, rfl⟩ := hp
    exact parseVExprTokens_exprTokens N (.lit (m.init reg)) r hr)
    fuel (by simp [resetPairs]; exact hlen_regs)
    (.kw .kwElse :: .kw .kwBegin :: (sNext ++ (.kw .kwEnd :: .kw .kwEnd :: (sMemW ++ [.kw .kwEndmodule]))))
  rw [hResetToks] at hResetParse
  rw [hResetParse]
  simp only [beq_self_eq_true, ↓reduceIte]
  -- Next updates
  let nextPairs : List (VRegUpdate × List VTok) :=
    N.regs.map (fun ⟨_, r⟩ =>
      match inputPortFor N inputs r with
      | some p => ({ lhs := N.reg r, rhs := .ident p }, [.ident p])
      | none => ({ lhs := N.reg r, rhs := exprToVExpr N (m.next r) }, exprTokens N (m.next r)))
  have hNextToks :
      nextPairs.flatMap (fun p => [.ident p.1.lhs, .ltEq] ++ p.2 ++ [.semi]) = sNext := by
    simp only [nextPairs, sNext, List.flatMap_map]
    congr 1; funext ⟨_, r⟩; cases inputPortFor N inputs r <;> rfl
  have hNextParse := parseRegUpdates_list nextPairs (by
    intro p hp r hr
    simp only [nextPairs, List.mem_map] at hp
    obtain ⟨⟨_, reg⟩, _, rfl⟩ := hp
    cases hpi : inputPortFor N inputs reg with
    | some pname =>
      unfold parseVExprTokens
      have hp1 : parsePrimary (([VTok.ident pname] ++ r).length + 1) ([VTok.ident pname] ++ r) = some (.ident pname, r) := by
        simp only [List.singleton_append]
        cases r with
        | nil => simp [parsePrimary]
        | cons t r' =>
          cases t <;> first | exact absurd rfl hr.1 | simp [parsePrimary]
      exact parseCond_of_primary (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) hp1 hr
    | none =>
      exact parseVExprTokens_exprTokens N (m.next reg) r hr)
    fuel (by simp [nextPairs]; exact hlen_regs)
    (.kw .kwEnd :: (sMemW ++ [.kw .kwEndmodule]))
  rw [hNextToks] at hNextParse
  rw [hNextParse]
  simp only [beq_self_eq_true, ↓reduceIte]
  -- Mem writes
  have hmw := parseMemWrites_list (N := N) m N.mems fuel hlen_mems [.kw .kwEndmodule] (fun _ h => by cases h)
  change parseMemWrites fuel (sMemW ++ [.kw .kwEndmodule]) = _ at hmw
  rw [hmw]
  simp only [beq_self_eq_true, ↓reduceIte, List.isEmpty_nil]
  -- Match VModule fields
  congr 1
  have hAssEq : assignPairs.map (·.1) = vm.assigns := by
    simp [assignPairs, vm, moduleToVModule, List.map_append, List.map_map, Function.comp_def]
  have hRstEq : resetPairs.map (·.1) = vm.resetStmts := by
    simp [resetPairs, vm, moduleToVModule, List.map_map, Function.comp_def]
  have hNxtEq : nextPairs.map (·.1) = vm.nextStmts := by
    simp only [nextPairs, vm, moduleToVModule, List.map_map, Function.comp_def]
    congr 1; funext ⟨_, r⟩; cases inputPortFor N inputs r <;> rfl
  simp [hAssEq, hRstEq, hNxtEq, vm, moduleToVModule]

/-! ### 5. IEEE 1364-2005 Expression Evaluation Soundness -/

-- `tyEnv` lookup properties for `moduleToVModule m N inputs`.
section TyEnvLemmas
variable {m : Module R W M} {N : Names R W M} {inputs : List (String × Σ w, R w)}

theorem tyEnv_sig_clk (_hN : NamesWf N inputs) :
    (moduleToVModule m N inputs).tyEnv.sig "clk" = some (1, false) := by
  simp [VModule.tyEnv, moduleToVModule, List.find?]

theorem tyEnv_sig_rst (_hN : NamesWf N inputs) :
    (moduleToVModule m N inputs).tyEnv.sig "rst" = some (1, false) := by
  simp [VModule.tyEnv, moduleToVModule, List.find?]

theorem tyEnv_sig_input (hN : NamesWf N inputs) {p} (hp : p ∈ inputs) :
    (moduleToVModule m N inputs).tyEnv.sig p.1 = some (p.2.1, false) := by
  have hd := hN.disjoint_helper
  have hnd := hN.ns_nodups.1
  have hnotclk : ("clk" == p.1) = false := beq_false_of_ne (fun h => (hd.1 "clk" (by simp)).1 (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
  have hnotrst : ("rst" == p.1) = false := beq_false_of_ne (fun h => (hd.1 "rst" (by simp)).1 (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
  unfold VModule.tyEnv
  dsimp only [moduleToVModule]
  have hf1 : (inputs.map (fun (name, ⟨w, _⟩) => ({ dir := .input, width := w, name := name } : VPortDecl))).find?
      (fun q => q.name == p.1) = some { dir := .input, width := p.2.1, name := p.1 } := by
    rw [find?_map]
    have hf := find?_eq_some_of_nodup (fun x : String × Σ w, R w => x.1) hnd hp
    simp only [hf, Option.map_some]
  simp only [List.cons_append, List.nil_append, List.find?, hnotclk, hnotrst,
    find?_append_left _ _ _ hf1]

theorem tyEnv_sig_output (hN : NamesWf N inputs) {p} (hp : p ∈ N.outputs) :
    (moduleToVModule m N inputs).tyEnv.sig p.1 = some (p.2.1, false) := by
  have hd := hN.disjoint_helper
  have hnd := hN.ns_nodups.2.1
  have hmem : p.1 ∈ N.outputs.map (·.1) := List.mem_map.mpr ⟨p, hp, rfl⟩
  have hnotclk : ("clk" == p.1) = false := beq_false_of_ne (fun h => (hd.1 "clk" (by simp)).2.1 (h ▸ hmem))
  have hnotrst : ("rst" == p.1) = false := beq_false_of_ne (fun h => (hd.1 "rst" (by simp)).2.1 (h ▸ hmem))
  have hnotinp : p.1 ∉ inputs.map (·.1) := fun h => (hd.2.1 p.1 h).1 hmem
  unfold VModule.tyEnv
  dsimp only [moduleToVModule]
  have hf_in : (inputs.map (fun (name, ⟨w, _⟩) => ({ dir := .input, width := w, name := name } : VPortDecl))).find?
      (fun q => q.name == p.1) = none := by
    rw [find?_map]
    have := find?_eq_none_of_not_mem (fun x : String × Σ w, R w => x.1) hnotinp
    simp [this]
  have hf_out : (N.outputs.map (fun (name, ⟨w, _⟩) => ({ dir := .output, width := w, name := name } : VPortDecl))).find?
      (fun q => q.name == p.1) = some { dir := .output, width := p.2.1, name := p.1 } := by
    rw [find?_map]
    have hf := find?_eq_some_of_nodup (fun x : String × Σ w, Ref R W w => x.1) hnd hp
    simp only [hf, Option.map_some]
  simp only [List.cons_append, List.nil_append, List.find?, hnotclk, hnotrst,
    find?_append_right _ _ _ hf_in, hf_out]

theorem tyEnv_sig_reg (hN : NamesWf N inputs) {w : Nat} (r : R w) :
    (moduleToVModule m N inputs).tyEnv.sig (N.reg r) = some (w, false) := by
  have hd := hN.disjoint_helper
  have hnd := hN.ns_nodups.2.2.1
  have hmem := hN.reg_mem_names r
  have hnotclk : ("clk" == N.reg r) = false := beq_false_of_ne (fun h => (hd.1 "clk" (by simp)).2.2.1 (h ▸ hmem))
  have hnotrst : ("rst" == N.reg r) = false := beq_false_of_ne (fun h => (hd.1 "rst" (by simp)).2.2.1 (h ▸ hmem))
  have hnotinp : N.reg r ∉ inputs.map (·.1) := fun h => (hd.2.1 _ h).2.1 hmem
  have hnotout : N.reg r ∉ N.outputs.map (·.1) := fun h => (hd.2.2.1 _ h).1 hmem
  unfold VModule.tyEnv
  dsimp only [moduleToVModule]
  have hf_in : (inputs.map (fun (name, ⟨w, _⟩) => ({ dir := .input, width := w, name := name } : VPortDecl))).find?
      (fun q => q.name == N.reg r) = none := by
    rw [find?_map]; simp [find?_eq_none_of_not_mem (fun x : String × Σ w, R w => x.1) hnotinp]
  have hf_out : (N.outputs.map (fun (name, ⟨w, _⟩) => ({ dir := .output, width := w, name := name } : VPortDecl))).find?
      (fun q => q.name == N.reg r) = none := by
    rw [find?_map]; simp [find?_eq_none_of_not_mem (fun x : String × Σ w, Ref R W w => x.1) hnotout]
  have hf_reg : (N.regs.map (fun ⟨w, r⟩ => ({ width := w, name := N.reg r } : VRegDecl))).find?
      (fun q => q.name == N.reg r) = some { width := w, name := N.reg r } := by
    rw [find?_map]
    have hf := find?_eq_some_of_nodup (fun x : Σ w, R w => N.reg x.2) hnd (hN.regsComplete r)
    simp only [hf, Option.map_some]
  simp only [List.cons_append, List.nil_append, List.find?, hnotclk, hnotrst,
    find?_append_right _ _ _ hf_in, hf_out, hf_reg]

theorem tyEnv_sig_wire (hN : NamesWf N inputs) {w : Nat} (x : W w) :
    (moduleToVModule m N inputs).tyEnv.sig (N.wire x) = some (w, false) := by
  have hd := hN.disjoint_helper
  have hnd := hN.ns_nodups.2.2.2.1
  have hmem := hN.wire_mem_names x
  have hnotclk : ("clk" == N.wire x) = false := beq_false_of_ne (fun h => (hd.1 "clk" (by simp)).2.2.2.1 (h ▸ hmem))
  have hnotrst : ("rst" == N.wire x) = false := beq_false_of_ne (fun h => (hd.1 "rst" (by simp)).2.2.2.1 (h ▸ hmem))
  have hnotinp : N.wire x ∉ inputs.map (·.1) := fun h => (hd.2.1 _ h).2.2.1 hmem
  have hnotout : N.wire x ∉ N.outputs.map (·.1) := fun h => (hd.2.2.1 _ h).2.1 hmem
  have hnotreg : N.wire x ∉ N.regs.map (fun ⟨_, r⟩ => N.reg r) := fun h => (hd.2.2.2.1 _ h).1 hmem
  unfold VModule.tyEnv
  dsimp only [moduleToVModule]
  have hf_in : (inputs.map (fun (name, ⟨w, _⟩) => ({ dir := .input, width := w, name := name } : VPortDecl))).find?
      (fun q => q.name == N.wire x) = none := by
    rw [find?_map]; simp [find?_eq_none_of_not_mem (fun x : String × Σ w, R w => x.1) hnotinp]
  have hf_out : (N.outputs.map (fun (name, ⟨w, _⟩) => ({ dir := .output, width := w, name := name } : VPortDecl))).find?
      (fun q => q.name == N.wire x) = none := by
    rw [find?_map]; simp [find?_eq_none_of_not_mem (fun x : String × Σ w, Ref R W w => x.1) hnotout]
  have hf_reg : (N.regs.map (fun ⟨w, r⟩ => ({ width := w, name := N.reg r } : VRegDecl))).find?
      (fun q => q.name == N.wire x) = none := by
    rw [find?_map]; simp [find?_eq_none_of_not_mem (fun x : Σ w, R w => N.reg x.2) hnotreg]
  have hf_wire : (N.wires.map (fun ⟨w, y⟩ => ({ width := w, name := N.wire y } : VWireDecl))).find?
      (fun q => q.name == N.wire x) = some { width := w, name := N.wire x } := by
    rw [find?_map]
    have hf := find?_eq_some_of_nodup (fun x : Σ w, W w => N.wire x.2) hnd (hN.wiresComplete x)
    simp only [hf, Option.map_some]
  simp only [List.cons_append, List.nil_append, List.find?, hnotclk, hnotrst,
    find?_append_right _ _ _ hf_in, hf_out, hf_reg, hf_wire]

theorem tyEnv_sig_ref (hN : NamesWf N inputs) {w : Nat} (x : Ref R W w) :
    (moduleToVModule m N inputs).tyEnv.sig (x.verilog N) = some (w, false) := by
  cases x with
  | reg r => exact tyEnv_sig_reg hN r
  | wire y => exact tyEnv_sig_wire hN y

theorem tyEnv_sig_mem_none (hN : NamesWf N inputs) {a d : Nat} (k : M a d) :
    (moduleToVModule m N inputs).tyEnv.sig (N.mem k) = none := by
  have hd := hN.disjoint_helper
  have hmem := hN.mem_mem_names k
  have hnotclk : ("clk" == N.mem k) = false := beq_false_of_ne (fun h => (hd.1 "clk" (by simp)).2.2.2.2 (h ▸ hmem))
  have hnotrst : ("rst" == N.mem k) = false := beq_false_of_ne (fun h => (hd.1 "rst" (by simp)).2.2.2.2 (h ▸ hmem))
  have hnotinp : N.mem k ∉ inputs.map (·.1) := fun h => (hd.2.1 _ h).2.2.2 hmem
  have hnotout : N.mem k ∉ N.outputs.map (·.1) := fun h => (hd.2.2.1 _ h).2.2 hmem
  have hnotreg : N.mem k ∉ N.regs.map (fun ⟨_, r⟩ => N.reg r) := fun h => (hd.2.2.2.1 _ h).2 hmem
  have hnotwire : N.mem k ∉ N.wires.map (fun ⟨_, x⟩ => N.wire x) := fun h => hd.2.2.2.2 _ h hmem
  unfold VModule.tyEnv
  dsimp only [moduleToVModule]
  have hf_in : (inputs.map (fun (name, ⟨w, _⟩) => ({ dir := .input, width := w, name := name } : VPortDecl))).find?
      (fun q => q.name == N.mem k) = none := by
    rw [find?_map]; simp [find?_eq_none_of_not_mem (fun x : String × Σ w, R w => x.1) hnotinp]
  have hf_out : (N.outputs.map (fun (name, ⟨w, _⟩) => ({ dir := .output, width := w, name := name } : VPortDecl))).find?
      (fun q => q.name == N.mem k) = none := by
    rw [find?_map]; simp [find?_eq_none_of_not_mem (fun x : String × Σ w, Ref R W w => x.1) hnotout]
  have hf_reg : (N.regs.map (fun ⟨w, r⟩ => ({ width := w, name := N.reg r } : VRegDecl))).find?
      (fun q => q.name == N.mem k) = none := by
    rw [find?_map]; simp [find?_eq_none_of_not_mem (fun x : Σ w, R w => N.reg x.2) hnotreg]
  have hf_wire : (N.wires.map (fun ⟨w, y⟩ => ({ width := w, name := N.wire y } : VWireDecl))).find?
      (fun q => q.name == N.mem k) = none := by
    rw [find?_map]; simp [find?_eq_none_of_not_mem (fun x : Σ w, W w => N.wire x.2) hnotwire]
  simp only [List.cons_append, List.nil_append, List.find?, hnotclk, hnotrst,
    find?_append_right _ _ _ hf_in, hf_out, hf_reg, hf_wire]

theorem tyEnv_mem (hN : NamesWf N inputs) {a d : Nat} (k : M a d) :
    (moduleToVModule m N inputs).tyEnv.mem (N.mem k) = some (2 ^ a, d) := by
  have hnd := hN.ns_nodups.2.2.2.2
  unfold VModule.tyEnv
  dsimp only [moduleToVModule]
  rw [find?_map]
  have hf := find?_eq_some_of_nodup (fun x : Σ a, Σ d, M a d => N.mem x.2.2) hnd (hN.memsComplete k)
  simp only [hf, Option.map_some]

end TyEnvLemmas

/-! #### Bitvector Helpers for `bits`, `zext`, `sext`, `bvReplicate` -/

theorem nat_max_self (n : Nat) : max n n = n := Nat.max_self n

theorem resizeBV_self {w : Nat} (s : Bool) (x : BitVec w) : resizeBV w s x = x := by
  cases s <;> simp [resizeBV, BitVec.signExtend_eq, BitVec.setWidth_eq]

theorem extractLsb'_one_eq_ofBool {w : Nat} (x : BitVec w) (lo : Nat) :
    x.extractLsb' lo 1 = BitVec.ofBool (x.getLsbD lo) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp

theorem zeroExtend_eq_append_zero {w v : Nat} (_h : w < v) (x : BitVec w) :
    resizeBV v false ((0#(v - w)) ++ x) = x.zeroExtend v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [resizeBV, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, decide_eq_true hi, Bool.true_and]
  split
  · rfl
  · rename_i hge
    have : x.getLsbD i = false := BitVec.getLsbD_of_ge x i (by omega)
    simp [this]

theorem getLsbD_bvReplicate_one (k : Nat) (b : Bool) (i : Nat) (hi : i < k * 1) :
    (bvReplicate k (BitVec.ofBool b)).getLsbD i = b := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    simp only [bvReplicate, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    split
    · rename_i hlt
      exact ih i hlt
    · rename_i hge
      have hi0 : i - k * 1 = 0 := by omega
      rw [hi0]
      simp

theorem signExtend_eq_append_repl {w v : Nat} (_hw : 0 < w) (h : w < v) (x : BitVec w) :
    resizeBV v false (bvReplicate (v - w) (BitVec.ofBool (x.getLsbD (w - 1))) ++ x) =
      x.signExtend v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [resizeBV, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_signExtend, decide_eq_true hi, Bool.true_and]
  split
  · rfl
  · rename_i hge
    have hlt : i - w < (v - w) * 1 := by omega
    rw [getLsbD_bvReplicate_one (v - w) (x.getLsbD (w - 1)) (i - w) hlt, BitVec.msb_eq_getLsbD_last]

/-- Semantic correspondence between an `Hdl` state/wire valuation and a Verilog `VEnv`. -/
def EnvMatches (N : Names R W M) (st : State R M) (ws : Wires W) (env : VEnv) : Prop :=
  (∀ {w} (r : R w), env.sig (N.reg r) = some ⟨w, st.reg r⟩) ∧
  (∀ {w} (x : W w), env.sig (N.wire x) = some ⟨w, ws x⟩) ∧
  (∀ {a d} (k : M a d) (addr : BitVec a), env.mem (N.mem k) addr.toNat = some ⟨d, st.mem k addr⟩)

theorem EnvMatches.ref_val {N : Names R W M} {st : State R M} {ws : Wires W} {env : VEnv}
    (h : EnvMatches N st ws env) {w : Nat} (x : Ref R W w) :
    env.sig (x.verilog N) = some ⟨w, x.val st ws⟩ := by
  cases x with
  | reg r => exact h.1 r
  | wire y => exact h.2.1 y

theorem selfWidth_exprToVExpr {m : Module R W M} {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) {w : Nat} (e : Expr R W M w) (he : e.printable = true) :
    selfWidth (moduleToVModule m N inputs).tyEnv (exprToVExpr N e) = some w := by
  induction e with
  | ref x =>
    simp only [Expr.printable, decide_eq_true_eq] at he
    simp [exprToVExpr, selfWidth, tyEnv_sig_ref hN x, he]
  | lit c =>
    simp only [Expr.printable, decide_eq_true_eq] at he
    simp [exprToVExpr, selfWidth, he]
  | not x ih =>
    simp [exprToVExpr, selfWidth, ih he]
  | and x y ihx ihy | or x y ihx ihy | xor x y ihx ihy | add x y ihx ihy | sub x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp [exprToVExpr, selfWidth, ihx he.1, ihy he.2]
  | eq x y ihx ihy | ult x y ihx ihy | slt x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp [exprToVExpr, selfWidth, ihx he.1, ihy he.2]
  | shl x k ihx ihk | lshr x k ihx ihk | ashr x k ihx ihk =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp [exprToVExpr, selfWidth, ihx he.1, ihk he.2]
  | mux c t f ihc iht ihf =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp [exprToVExpr, selfWidth, ihc he.1.1, iht he.1.2, ihf he.2]
  | bits x lo n =>
    rename_i wx
    simp only [Expr.printable, decide_eq_true_eq] at he
    simp only [exprToVExpr]
    split
    · rename_i hn1
      subst hn1
      have hlt : lo < wx := by omega
      simp [selfWidth, tyEnv_sig_ref hN x, he.1, hlt]
    · have hle : lo ≤ lo + n - 1 := by omega
      have hlt : lo + n - 1 < wx := by omega
      have hsub : lo + n - 1 - lo + 1 = n := by omega
      simp [selfWidth, tyEnv_sig_ref hN x, he.1, hle, hlt, hsub]
  | cat hi lo ihh ihl =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp [exprToVExpr, selfWidth, ihh he.1, ihl he.2]
  | zext x v =>
    rename_i wx
    simp only [Expr.printable, decide_eq_true_eq] at he
    have hsub : 0 < v - wx := by omega
    have hadd : v - wx + wx = v := by omega
    simp [exprToVExpr, selfWidth, tyEnv_sig_ref hN x, he.1, hsub, hadd]
  | sext x v =>
    rename_i wx
    simp only [Expr.printable, decide_eq_true_eq] at he
    have hsub : 0 < v - wx := by omega
    have hlt : wx - 1 < wx := by omega
    have hpos : 0 < wx := by omega
    have hadd : v - wx + wx = v := by omega
    simp [exprToVExpr, selfWidth, tyEnv_sig_ref hN x, he.1, hsub, hlt, hpos, hadd]
  | read k x ih =>
    simp [exprToVExpr, selfWidth, tyEnv_sig_mem_none hN k, tyEnv_mem hN k, (hN.mem_pos k).2, ih he]

theorem selfSigned_exprToVExpr {m : Module R W M} {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) {w : Nat} (e : Expr R W M w) (he : e.printable = true) :
    selfSigned (moduleToVModule m N inputs).tyEnv (exprToVExpr N e) = some false := by
  induction e with
  | ref x =>
    simp [exprToVExpr, selfSigned, tyEnv_sig_ref hN x]
  | lit c =>
    simp only [Expr.printable, decide_eq_true_eq] at he
    simp [exprToVExpr, selfSigned, he]
  | not x ih =>
    simp [exprToVExpr, selfSigned, ih he]
  | and x y ihx ihy | or x y ihx ihy | xor x y ihx ihy | add x y ihx ihy | sub x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp [exprToVExpr, selfSigned, ihx he.1, ihy he.2]
  | eq x y ihx ihy | ult x y ihx ihy | slt x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp [exprToVExpr, selfSigned, ihx he.1, ihy he.2]
  | shl x k ihx ihk | lshr x k ihx ihk | ashr x k ihx ihk =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp [exprToVExpr, selfSigned, ihx he.1, ihk he.2]
  | mux c t f ihc iht ihf =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp [exprToVExpr, selfSigned, ihc he.1.1, iht he.1.2, ihf he.2]
  | bits x lo n =>
    rename_i wx
    simp only [Expr.printable, decide_eq_true_eq] at he
    simp only [exprToVExpr]
    split
    · rename_i hn1; subst hn1
      have hlt : lo < wx := by omega
      simp [selfSigned, tyEnv_sig_ref hN x, he.1, hlt]
    · have hle : lo ≤ lo + n - 1 := by omega
      have hlt : lo + n - 1 < wx := by omega
      simp [selfSigned, tyEnv_sig_ref hN x, he.1, hle, hlt]
  | cat hi lo ihh ihl =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp [exprToVExpr, selfSigned, ihh he.1, ihl he.2]
  | zext x v =>
    rename_i wx
    simp only [Expr.printable, decide_eq_true_eq] at he
    have hsub : 0 < v - wx := by omega
    simp [exprToVExpr, selfSigned, tyEnv_sig_ref hN x, hsub]
  | sext x v =>
    rename_i wx
    simp only [Expr.printable, decide_eq_true_eq] at he
    have hsub : 0 < v - wx := by omega
    have hlt : wx - 1 < wx := by omega
    simp [exprToVExpr, selfSigned, tyEnv_sig_ref hN x, he.1, hsub, hlt]
  | read k x ih =>
    simp [exprToVExpr, selfSigned, tyEnv_sig_mem_none hN k, tyEnv_mem hN k, (hN.mem_pos k).2, ih he]

/-- Core IEEE 1364-2005 evaluation soundness for `exprToVExpr N e`:
    under `NamesWf`, every printable `e : Expr R W M w` evaluates at width `w` (for any outer signedness
    flag `ctxSigned`) to `e.eval st ws`. -/
theorem evalVExpr_exprToVExpr {m : Module R W M} {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) {st : State R M} {ws : Wires W} {env : VEnv}
    (henv : EnvMatches N st ws env) {w : Nat} (e : Expr R W M w) (he : e.printable = true)
    (ctxSigned : Bool) :
    evalVExpr (moduleToVModule m N inputs).tyEnv env w ctxSigned (exprToVExpr N e) = some (e.eval st ws) := by
  induction e generalizing ctxSigned with
  | ref x =>
    simp only [Expr.printable, decide_eq_true_eq] at he
    simp [exprToVExpr, evalVExpr, tyEnv_sig_ref hN x, he, henv.ref_val x, resizeBV_self, Expr.eval]
  | lit c =>
    simp only [Expr.printable, decide_eq_true_eq] at he
    simp [exprToVExpr, evalVExpr, he, resizeBV_self, BitVec.ofNat_toNat, Expr.eval]
  | not x ih =>
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he,
      selfSigned_exprToVExpr hN x he, Bool.and_false, bind, Option.bind]
    rw [nat_max_self]
    simp [ih he false, resizeBV_self, Expr.eval]
  | and x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self, nat_max_self]
    simp [ihx he.1 false, ihy he.2 false, resizeBV_self, Expr.eval]
  | or x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self, nat_max_self]
    simp [ihx he.1 false, ihy he.2 false, resizeBV_self, Expr.eval]
  | xor x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self, nat_max_self]
    simp [ihx he.1 false, ihy he.2 false, resizeBV_self, Expr.eval]
  | add x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self, nat_max_self]
    simp [ihx he.1 false, ihy he.2 false, resizeBV_self, Expr.eval]
  | sub x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self, nat_max_self]
    simp [ihx he.1 false, ihy he.2 false, resizeBV_self, Expr.eval]
  | eq x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self]
    simp [ihx he.1 false, ihy he.2 false, resizeBV_self, Expr.eval]
  | ult x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self]
    simp [ihx he.1 false, ihy he.2 false, resizeBV_self, Expr.eval]
  | slt x y ihx ihy =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [exprToVExpr, evalVExpr, selfWidth, selfSigned,
      selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2,
      Option.map_some, Bool.and_true, bind, Option.bind]
    rw [nat_max_self]
    simp [ihx he.1 false, ihy he.2 false, resizeBV_self, Expr.eval]
  | shl x k ihx ihk =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN k he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN k he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self]
    simp [ihx he.1 false, ihk he.2 false, resizeBV_self, Expr.eval]
  | lshr x k ihx ihk =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN k he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN k he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self]
    simp [ihx he.1 false, ihk he.2 false, resizeBV_self, Expr.eval]
  | ashr x k ihx ihk =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [exprToVExpr, evalVExpr, selfWidth, selfSigned,
      selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN k he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN k he.2,
      Option.map_some, Bool.and_true, bind, Option.bind]
    rw [nat_max_self]
    simp [ihx he.1 false, ihk he.2 false, resizeBV_self, Expr.eval]
  | mux c t f ihc iht ihf =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [exprToVExpr, evalVExpr,
      selfWidth_exprToVExpr hN c he.1.1, selfWidth_exprToVExpr hN t he.1.2, selfWidth_exprToVExpr hN f he.2,
      selfSigned_exprToVExpr hN c he.1.1, selfSigned_exprToVExpr hN t he.1.2, selfSigned_exprToVExpr hN f he.2,
      Bool.and_false, ihc he.1.1 false, bind, Option.bind, Expr.eval]
    rw [nat_max_self, nat_max_self]
    have hbit : ∀ b : BitVec 1, (b != 0#1) = true ↔ b = 1#1 := by
      intro b; match b with | 0#1 => decide | 1#1 => decide
    by_cases hc : c.eval st ws = 1#1
    · have hne : (c.eval st ws != 0#1) = true := (hbit _).mpr hc
      simp [hc, iht he.1.2 false, resizeBV_self]
    · have hne : (c.eval st ws != 0#1) = false := by
        cases h : (c.eval st ws != 0#1)
        · rfl
        · exact absurd ((hbit _).mp h) hc
      simp [hc, hne, ihf he.2 false, resizeBV_self]
  | bits x lo n =>
    rename_i wx
    simp only [Expr.printable, decide_eq_true_eq] at he
    simp only [exprToVExpr, Expr.eval]
    split
    · rename_i hn1; subst hn1
      have hlt : lo < wx := by omega
      simp [evalVExpr, tyEnv_sig_ref hN x, he.1, hlt, henv.ref_val x, resizeBV_self,
        extractLsb'_one_eq_ofBool]
    · have hle : lo ≤ lo + n - 1 := by omega
      have hlt : lo + n - 1 < wx := by omega
      have hsub : lo + n - 1 - lo + 1 = n := by omega
      simp only [evalVExpr, tyEnv_sig_ref hN x, he.1, hle, hlt, Bool.and_self, decide_true, ↓reduceIte,
        henv.ref_val x, dite_true, bind, Option.bind]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [resizeBV, hi, hsub]
  | cat hi lo ihh ihl =>
    simp only [Expr.printable, Bool.and_eq_true] at he
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN hi he.1, selfWidth_exprToVExpr hN lo he.2,
      selfSigned_exprToVExpr hN hi he.1, selfSigned_exprToVExpr hN lo he.2,
      ihh he.1 false, ihl he.2 false, resizeBV_self, Expr.eval, bind, Option.bind]
  | zext x v =>
    rename_i wx
    simp only [Expr.printable, decide_eq_true_eq] at he
    have hsub : 0 < v - wx := by omega
    simp only [exprToVExpr, evalVExpr, selfWidth, selfSigned, tyEnv_sig_ref hN x, he.1, hsub,
      ↓reduceIte, henv.ref_val x, dite_true, resizeBV_self, Expr.eval, bind, Option.bind]
    exact congrArg some (zeroExtend_eq_append_zero he.2 (x.val st ws))
  | sext x v =>
    rename_i wx
    simp only [Expr.printable, decide_eq_true_eq] at he
    have hsub : 0 < v - wx := by omega
    have hlt : wx - 1 < wx := by omega
    have hpos : 0 < wx := by omega
    simp only [exprToVExpr, evalVExpr, selfWidth, selfSigned, tyEnv_sig_ref hN x, he.1, hsub, hlt,
      hpos, ↓reduceIte, henv.ref_val x, dite_true, resizeBV_self, Expr.eval, bind, Option.bind]
    exact congrArg some (signExtend_eq_append_repl hpos he.2 (x.val st ws))
  | read k x ih =>
    simp only [exprToVExpr, evalVExpr, tyEnv_sig_mem_none hN k, tyEnv_mem hN k, (hN.mem_pos k).2,
      ↓reduceIte, selfWidth_exprToVExpr hN x he, selfSigned_exprToVExpr hN x he, ih he false,
      BitVec.isLt, henv.2.2 k (x.eval st ws), dite_true, resizeBV_self, Expr.eval, bind, Option.bind]

/-- Headline expression soundness theorem: for any printable `e : Expr R W M w`, parsing `e.verilog N`
    succeeds and IEEE 1364-2005 evaluation equals `e.eval st ws`. -/
theorem evalVExpr_verilog {m : Module R W M} {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) {st : State R M} {ws : Wires W} {env : VEnv}
    (henv : EnvMatches N st ws env) {w : Nat} (e : Expr R W M w) (he : e.printable = true) :
    ∃ ve, parseVerilogExpr (e.verilog N) = some ve ∧
      evalVExpr (moduleToVModule m N inputs).tyEnv env w false ve = some (e.eval st ws) :=
  ⟨exprToVExpr N e, parseExpr_verilog hN e he, evalVExpr_exprToVExpr hN henv e he false⟩

/-! ### 6. Combinational Wire Settlement, Reset, Single-Cycle & Multi-Cycle Simulation Soundness -/

/-- State correspondence between `Hdl.State R M` and Verilog `VState`. -/
def StateMatches (N : Names R W M) (st : State R M) (vst : VState) : Prop :=
  (∀ {w} (r : R w), vst.regs (N.reg r) = some ⟨w, st.reg r⟩) ∧
  (∀ {a d} (k : M a d) (addr : BitVec a), vst.mems (N.mem k) addr.toNat = some ⟨d, st.mem k addr⟩)

/-- Canonical `VState` encoding an `Hdl.State`. -/
def stateToVState (N : Names R W M) (st : State R M) : VState where
  regs name :=
    (N.regs.find? (fun ⟨_, r⟩ => N.reg r == name)).map fun ⟨w, r⟩ => ⟨w, st.reg r⟩
  mems name idx :=
    (N.mems.find? (fun ⟨_, _, k⟩ => N.mem k == name)).bind fun ⟨a, d, k⟩ =>
      if idx < 2 ^ a then some ⟨d, st.mem k (BitVec.ofNat a idx)⟩ else none

theorem stateToVState_matches {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) (st : State R M) :
    StateMatches N st (stateToVState N st) := by
  constructor
  · intro w r
    unfold stateToVState
    have hf := find?_eq_some_of_nodup (fun x : Σ w, R w => N.reg x.2) hN.ns_nodups.2.2.1 (hN.regsComplete r)
    simp [hf]
  · intro a d k addr
    unfold stateToVState
    have hf := find?_eq_some_of_nodup (fun x : Σ a, Σ d, M a d => N.mem x.2.2) hN.ns_nodups.2.2.2.2 (hN.memsComplete k)
    simp [hf, addr.isLt, BitVec.ofNat_toNat]

/-- Rank-compression lemmas showing any acyclic DAG of `N.wires` wires settles in `≤ N.wires.length` rounds. -/
theorem filter_lt_le_of_le (l : List Nat) {a b : Nat} (hab : a ≤ b) :
    (l.filter (· < a)).length ≤ (l.filter (· < b)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases h1 : x < a
    · have h2 : x < b := by omega
      simp [h1, h2]; exact ih
    · by_cases h2 : x < b <;> simp [h1, h2] <;> omega

theorem filter_lt_lt_of_mem (l : List Nat) {a b : Nat} (ha : a ∈ l) (hab : a < b) :
    (l.filter (· < a)).length < (l.filter (· < b)).length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases ha with
    | head =>
      have h1 : ¬(a < a) := by omega
      have hle := filter_lt_le_of_le xs (Nat.le_of_lt hab)
      simp [h1, hab]; omega
    | tail _ ha' =>
      have hlt := ih ha'
      by_cases h1 : x < a
      · have h2 : x < b := by omega
        simp [h1, h2]; omega
      · by_cases h2 : x < b <;> simp [h1, h2] <;> omega

theorem filter_lt_lt_length_of_mem (l : List Nat) {a : Nat} (ha : a ∈ l) :
    (l.filter (· < a)).length < l.length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases ha with
    | head =>
      have h1 : ¬(a < a) := by omega
      have hle : (xs.filter (· < a)).length ≤ xs.length := List.length_filter_le _ _
      simp [h1]; omega
    | tail _ ha' =>
      have hlt := ih ha'
      by_cases h1 : x < a
      · simp only [h1, decide_true, ↓reduceIte, List.length_cons]
        exact Nat.succ_lt_succ hlt
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Nat.lt_succ_of_lt hlt

/-- Helper: `mkVEnv` resolves every register, wire, input, and memory without shadowing. -/
theorem mkVEnv_sig_reg {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) {st : State R M} {vst : VState} (hst : StateMatches N st vst)
    {inps : VInputEnv} (hinps : InputsValid inputs inps) (ws : VWireEnv) (rst : Bool)
    {w : Nat} (r : R w) :
    (mkVEnv vst ws inps rst).sig (N.reg r) = some ⟨w, st.reg r⟩ := by
  have hd := hN.disjoint_helper
  have hmem := hN.reg_mem_names r
  have hnr : N.reg r ≠ "rst" := fun h => (hd.1 "rst" (by simp)).2.2.1 (h ▸ hmem)
  have hnc : N.reg r ≠ "clk" := fun h => (hd.1 "clk" (by simp)).2.2.1 (h ▸ hmem)
  have hni : N.reg r ∉ inputs.map (·.1) := fun h => (hd.2.1 _ h).2.1 hmem
  simp [mkVEnv, hnr, hnc, hinps.2 _ hni, hst.1 r]

theorem mkVEnv_sig_wire {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) {vst : VState}
    (hregs_none : ∀ s, s ∈ N.wires.map (fun ⟨_, x⟩ => N.wire x) → vst.regs s = none)
    {inps : VInputEnv} (hinps : InputsValid inputs inps) (ws : VWireEnv) (rst : Bool)
    {w : Nat} (x : W w) :
    (mkVEnv vst ws inps rst).sig (N.wire x) = ws (N.wire x) := by
  have hd := hN.disjoint_helper
  have hmem := hN.wire_mem_names x
  have hnr : N.wire x ≠ "rst" := fun h => (hd.1 "rst" (by simp)).2.2.2.1 (h ▸ hmem)
  have hnc : N.wire x ≠ "clk" := fun h => (hd.1 "clk" (by simp)).2.2.2.1 (h ▸ hmem)
  have hni : N.wire x ∉ inputs.map (·.1) := fun h => (hd.2.1 _ h).2.2.1 hmem
  simp [mkVEnv, hnr, hnc, hinps.2 _ hni, hregs_none _ hmem]

/-- Stronger state matching that also tracks that `vst.regs` has no stray bindings on wire/port names. -/
def StateMatchesClean (N : Names R W M) (st : State R M) (vst : VState) : Prop :=
  StateMatches N st vst ∧
  (∀ s, s ∉ N.regs.map (fun ⟨_, r⟩ => N.reg r) → vst.regs s = none)

theorem stateToVState_matchesClean {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) (st : State R M) :
    StateMatchesClean N st (stateToVState N st) := by
  refine ⟨stateToVState_matches hN st, fun s hs => ?_⟩
  unfold stateToVState
  have hf := find?_eq_none_of_not_mem (fun x : Σ w, R w => N.reg x.2) hs
  simp [hf]

/-- Expression evaluation congruence on `VEnv` when two environments agree on all signals below depth `k`. -/
theorem evalVExpr_congr_belowDepth {m : Module R W M} {N : Names R W M}
    {inputs : List (String × Σ w, R w)} (hN : NamesWf N inputs)
    {st : State R M} {vst : VState} (hst : StateMatchesClean N st vst)
    {inps : VInputEnv} (hinps : InputsValid inputs inps) (rst : Bool)
    {ws : VWireEnv} {k : Nat}
    (hws : ∀ {w} (y : W w), m.depth y < k → ws (N.wire y) = some ⟨w, m.settle st y⟩)
    {w : Nat} (e : Expr R W M w) (he : e.printable = true) (hbd : e.belowDepth m.depth k = true) :
    evalVExpr (moduleToVModule m N inputs).tyEnv (mkVEnv vst ws inps rst) w false (exprToVExpr N e) =
      some (e.eval st (m.settle st)) := by
  -- Construct a total wire assignment `ws'` matching `m.settle st` everywhere, and prove `mkVEnv` agrees on every wire read by `e`
  have hreg : ∀ {w'} (r : R w'), (mkVEnv vst ws inps rst).sig (N.reg r) = some ⟨w', st.reg r⟩ :=
    fun r => mkVEnv_sig_reg hN hst.1 hinps ws rst r
  have hwire : ∀ {w'} (y : W w'), m.depth y < k → (mkVEnv vst ws inps rst).sig (N.wire y) = some ⟨w', m.settle st y⟩ := by
    intro w' y hy
    have hnotreg : N.wire y ∉ N.regs.map (fun ⟨_, r⟩ => N.reg r) :=
      fun h => (hN.disjoint_helper.2.2.2.1 _ h).1 (hN.wire_mem_names y)
    rw [mkVEnv_sig_wire hN (fun s hs => hst.2 s (fun hr => (hN.disjoint_helper.2.2.2.1 _ hr).1 hs)) hinps ws rst y]
    exact hws y hy
  -- Direct structural induction on `e` (generalizing `ctxSigned`)
  suffices ∀ (ctxSigned : Bool),
      evalVExpr (moduleToVModule m N inputs).tyEnv (mkVEnv vst ws inps rst) w ctxSigned (exprToVExpr N e) =
        some (e.eval st (m.settle st)) from this false
  induction e with
  | ref x =>
    intro ctxSigned
    simp only [Expr.printable, decide_eq_true_eq] at he
    have href : (mkVEnv vst ws inps rst).sig (x.verilog N) = some ⟨_, x.val st (m.settle st)⟩ := by
      cases x with
      | reg r => exact hreg r
      | wire y => exact hwire y (of_decide_eq_true hbd)
    simp [exprToVExpr, evalVExpr, tyEnv_sig_ref hN x, he, href, resizeBV_self, Expr.eval]
  | lit c =>
    intro ctxSigned
    simp only [Expr.printable, decide_eq_true_eq] at he
    simp [exprToVExpr, evalVExpr, he, resizeBV_self, BitVec.ofNat_toNat, Expr.eval]
  | not x ih =>
    intro ctxSigned
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he, selfSigned_exprToVExpr hN x he,
      Bool.and_false, bind, Option.bind]
    rw [nat_max_self]
    simp [ih he hbd false, resizeBV_self, Expr.eval]
  | and x y ihx ihy =>
    intro ctxSigned
    simp only [Expr.printable, Expr.belowDepth, Bool.and_eq_true] at he hbd
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self, nat_max_self]
    simp [ihx he.1 hbd.1 false, ihy he.2 hbd.2 false, resizeBV_self, Expr.eval]
  | or x y ihx ihy =>
    intro ctxSigned
    simp only [Expr.printable, Expr.belowDepth, Bool.and_eq_true] at he hbd
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self, nat_max_self]
    simp [ihx he.1 hbd.1 false, ihy he.2 hbd.2 false, resizeBV_self, Expr.eval]
  | xor x y ihx ihy =>
    intro ctxSigned
    simp only [Expr.printable, Expr.belowDepth, Bool.and_eq_true] at he hbd
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self, nat_max_self]
    simp [ihx he.1 hbd.1 false, ihy he.2 hbd.2 false, resizeBV_self, Expr.eval]
  | add x y ihx ihy =>
    intro ctxSigned
    simp only [Expr.printable, Expr.belowDepth, Bool.and_eq_true] at he hbd
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self, nat_max_self]
    simp [ihx he.1 hbd.1 false, ihy he.2 hbd.2 false, resizeBV_self, Expr.eval]
  | sub x y ihx ihy =>
    intro ctxSigned
    simp only [Expr.printable, Expr.belowDepth, Bool.and_eq_true] at he hbd
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self, nat_max_self]
    simp [ihx he.1 hbd.1 false, ihy he.2 hbd.2 false, resizeBV_self, Expr.eval]
  | eq x y ihx ihy =>
    intro ctxSigned
    simp only [Expr.printable, Expr.belowDepth, Bool.and_eq_true] at he hbd
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self]
    simp [ihx he.1 hbd.1 false, ihy he.2 hbd.2 false, resizeBV_self, Expr.eval]
  | ult x y ihx ihy =>
    intro ctxSigned
    simp only [Expr.printable, Expr.belowDepth, Bool.and_eq_true] at he hbd
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self]
    simp [ihx he.1 hbd.1 false, ihy he.2 hbd.2 false, resizeBV_self, Expr.eval]
  | slt x y ihx ihy =>
    intro ctxSigned
    simp only [Expr.printable, Expr.belowDepth, Bool.and_eq_true] at he hbd
    simp only [exprToVExpr, evalVExpr, selfWidth, selfSigned,
      selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN y he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN y he.2,
      Option.map_some, Bool.and_true, bind, Option.bind]
    rw [nat_max_self]
    simp [ihx he.1 hbd.1 false, ihy he.2 hbd.2 false, resizeBV_self, Expr.eval]
  | shl x s ihx ihs =>
    intro ctxSigned
    simp only [Expr.printable, Expr.belowDepth, Bool.and_eq_true] at he hbd
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN s he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN s he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self]
    simp [ihx he.1 hbd.1 false, ihs he.2 hbd.2 false, resizeBV_self, Expr.eval]
  | lshr x s ihx ihs =>
    intro ctxSigned
    simp only [Expr.printable, Expr.belowDepth, Bool.and_eq_true] at he hbd
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN s he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN s he.2, Bool.and_false, bind, Option.bind]
    rw [nat_max_self]
    simp [ihx he.1 hbd.1 false, ihs he.2 hbd.2 false, resizeBV_self, Expr.eval]
  | ashr x s ihx ihs =>
    intro ctxSigned
    simp only [Expr.printable, Expr.belowDepth, Bool.and_eq_true] at he hbd
    simp only [exprToVExpr, evalVExpr, selfWidth, selfSigned,
      selfWidth_exprToVExpr hN x he.1, selfWidth_exprToVExpr hN s he.2,
      selfSigned_exprToVExpr hN x he.1, selfSigned_exprToVExpr hN s he.2,
      Option.map_some, Bool.and_true, bind, Option.bind]
    rw [nat_max_self]
    simp [ihx he.1 hbd.1 false, ihs he.2 hbd.2 false, resizeBV_self, Expr.eval]
  | mux c t f ihc iht ihf =>
    intro ctxSigned
    simp only [Expr.printable, Expr.belowDepth, Bool.and_eq_true] at he hbd
    simp only [exprToVExpr, evalVExpr,
      selfWidth_exprToVExpr hN c he.1.1, selfWidth_exprToVExpr hN t he.1.2, selfWidth_exprToVExpr hN f he.2,
      selfSigned_exprToVExpr hN c he.1.1, selfSigned_exprToVExpr hN t he.1.2, selfSigned_exprToVExpr hN f he.2,
      Bool.and_false, ihc he.1.1 hbd.1.1 false, bind, Option.bind, Expr.eval]
    rw [nat_max_self, nat_max_self]
    have hbit : ∀ b : BitVec 1, (b != 0#1) = true ↔ b = 1#1 := by
      intro b; match b with | 0#1 => decide | 1#1 => decide
    by_cases hc : c.eval st (m.settle st) = 1#1
    · have hne : (c.eval st (m.settle st) != 0#1) = true := (hbit _).mpr hc
      simp [hc, iht he.1.2 hbd.1.2 false, resizeBV_self]
    · have hne : (c.eval st (m.settle st) != 0#1) = false := by
        cases h : (c.eval st (m.settle st) != 0#1)
        · rfl
        · exact absurd ((hbit _).mp h) hc
      simp [hc, hne, ihf he.2 hbd.2 false, resizeBV_self]
  | bits x lo n =>
    intro ctxSigned; rename_i wx
    simp only [Expr.printable, decide_eq_true_eq] at he
    have href : (mkVEnv vst ws inps rst).sig (x.verilog N) = some ⟨wx, x.val st (m.settle st)⟩ := by
      cases x with
      | reg r => exact hreg r
      | wire y => exact hwire y (of_decide_eq_true hbd)
    simp only [exprToVExpr, Expr.eval]
    split
    · rename_i hn1; subst hn1
      have hlt : lo < wx := by omega
      simp [evalVExpr, tyEnv_sig_ref hN x, he.1, hlt, href, resizeBV_self, extractLsb'_one_eq_ofBool]
    · have hle : lo ≤ lo + n - 1 := by omega
      have hlt : lo + n - 1 < wx := by omega
      have hsub : lo + n - 1 - lo + 1 = n := by omega
      simp only [evalVExpr, tyEnv_sig_ref hN x, he.1, hle, hlt, Bool.and_self, decide_true, ↓reduceIte,
        href, dite_true, bind, Option.bind]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [resizeBV, hi, hsub]
  | cat hi lo ihh ihl =>
    intro ctxSigned
    simp only [Expr.printable, Expr.belowDepth, Bool.and_eq_true] at he hbd
    simp only [exprToVExpr, evalVExpr, selfWidth_exprToVExpr hN hi he.1, selfWidth_exprToVExpr hN lo he.2,
      selfSigned_exprToVExpr hN hi he.1, selfSigned_exprToVExpr hN lo he.2,
      ihh he.1 hbd.1 false, ihl he.2 hbd.2 false, resizeBV_self, Expr.eval, bind, Option.bind]
  | zext x v =>
    intro ctxSigned; rename_i wx
    simp only [Expr.printable, decide_eq_true_eq] at he
    have href : (mkVEnv vst ws inps rst).sig (x.verilog N) = some ⟨wx, x.val st (m.settle st)⟩ := by
      cases x with
      | reg r => exact hreg r
      | wire y => exact hwire y (of_decide_eq_true hbd)
    have hsub : 0 < v - wx := by omega
    simp only [exprToVExpr, evalVExpr, selfWidth, selfSigned, tyEnv_sig_ref hN x, he.1, hsub,
      ↓reduceIte, href, dite_true, resizeBV_self, Expr.eval, bind, Option.bind]
    exact congrArg some (zeroExtend_eq_append_zero he.2 (x.val st (m.settle st)))
  | sext x v =>
    intro ctxSigned; rename_i wx
    simp only [Expr.printable, decide_eq_true_eq] at he
    have href : (mkVEnv vst ws inps rst).sig (x.verilog N) = some ⟨wx, x.val st (m.settle st)⟩ := by
      cases x with
      | reg r => exact hreg r
      | wire y => exact hwire y (of_decide_eq_true hbd)
    have hsub : 0 < v - wx := by omega
    have hlt : wx - 1 < wx := by omega
    have hpos : 0 < wx := by omega
    simp only [exprToVExpr, evalVExpr, selfWidth, selfSigned, tyEnv_sig_ref hN x, he.1, hsub, hlt,
      hpos, ↓reduceIte, href, dite_true, resizeBV_self, Expr.eval, bind, Option.bind]
    exact congrArg some (signExtend_eq_append_repl hpos he.2 (x.val st (m.settle st)))
  | read memk x ih =>
    intro ctxSigned
    have hmem : (mkVEnv vst ws inps rst).mem (N.mem memk) (x.eval st (m.settle st)).toNat =
        some ⟨_, st.mem memk (x.eval st (m.settle st))⟩ := hst.1.2 memk (x.eval st (m.settle st))
    simp only [exprToVExpr, evalVExpr, tyEnv_sig_mem_none hN memk, tyEnv_mem hN memk,
      (hN.mem_pos memk).2, ↓reduceIte, selfWidth_exprToVExpr hN x he,
      selfSigned_exprToVExpr hN x he, ih he hbd false, BitVec.isLt,
      hmem, dite_true, resizeBV_self, Expr.eval, bind, Option.bind]

/-- Combinational wire settlement soundness: `settleVWires` agrees bit-for-bit with `m.settle` on
    every wire and every output port, and satisfies the declarative equilibrium `IsSettled`. -/
theorem settleVWires_sound {m : Module R W M} {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) (hm : ModuleWf m)
    {st : State R M} {vst : VState} (hst : StateMatchesClean N st vst)
    {inps : VInputEnv} (hinps : InputsValid inputs inps) (rst : Bool) :
    let vm := moduleToVModule m N inputs
    let vws := settleVWires vm vst inps rst
    (∀ {w} (x : W w), vws (N.wire x) = some ⟨w, m.settle st x⟩) ∧
    (∀ p ∈ N.outputs, vws p.1 = some ⟨p.2.1, p.2.2.val st (m.settle st)⟩) ∧
    IsSettled vm vst inps rst vws := by
  intro vm vws
  let depths := N.wires.map (fun ⟨_, x⟩ => m.depth x)
  have hAssignWire : ∀ {w} (x : W w),
      vm.assigns.find? (fun a => a.lhs == N.wire x) =
        some { lhs := N.wire x, rhs := exprToVExpr N (m.wire x) } := by
    intro w x
    dsimp only [vm, moduleToVModule]
    have hf : (N.wires.map fun ⟨_, y⟩ => ({ lhs := N.wire y, rhs := exprToVExpr N (m.wire y) } : VContAssign)).find?
        (fun a => a.lhs == N.wire x) = some { lhs := N.wire x, rhs := exprToVExpr N (m.wire x) } := by
      rw [find?_map]
      have h1 := find?_eq_some_of_nodup (fun y : Σ w, W w => N.wire y.2) hN.ns_nodups.2.2.2.1 (hN.wiresComplete x)
      simp only [h1, Option.map_some]
    exact find?_append_left _ _ _ hf
  have hAssignOut : ∀ p ∈ N.outputs,
      vm.assigns.find? (fun a => a.lhs == p.1) =
        some { lhs := p.1, rhs := .ident (p.2.2.verilog N) } := by
    intro p hp
    dsimp only [vm, moduleToVModule]
    have hnotwire : p.1 ∉ N.wires.map (fun ⟨_, y⟩ => N.wire y) :=
      fun h => (hN.disjoint_helper.2.2.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)).2.1 h
    have hf1 : (N.wires.map fun ⟨_, y⟩ => ({ lhs := N.wire y, rhs := exprToVExpr N (m.wire y) } : VContAssign)).find?
        (fun a => a.lhs == p.1) = none := by
      rw [find?_map]; simp [find?_eq_none_of_not_mem (fun y : Σ w, W w => N.wire y.2) hnotwire]
    rw [find?_append_right _ _ _ hf1, find?_map]
    have h2 := find?_eq_some_of_nodup (fun q : String × Σ w, Ref R W w => q.1) hN.ns_nodups.2.1 hp
    simp only [h2, Option.map_some]
  -- Induction on rank bound `r`: after `r` rounds, all wires with `(depths.filter (· < depth x)).length < r` are settled
  have hRounds : ∀ (r : Nat) {w : Nat} (x : W w),
      (depths.filter (· < m.depth x)).length < r →
      settleVRounds vm vst inps rst r (N.wire x) = some ⟨w, m.settle st x⟩ := by
    intro r
    induction r with
    | zero => intro _ _ h; omega
    | succ r ih =>
      intro w x hr
      simp only [settleVRounds, settleVStep, hAssignWire x]
      dsimp only [vm]
      rw [tyEnv_sig_wire hN x]
      have hsub : ∀ {w'} (y : W w'), m.depth y < m.depth x →
          settleVRounds (moduleToVModule m N inputs) vst inps rst r (N.wire y) = some ⟨w', m.settle st y⟩ := by
        intro w' y hy
        have hmemy : m.depth y ∈ depths := List.mem_map.mpr ⟨⟨w', y⟩, hN.wiresComplete y, rfl⟩
        have hlt := filter_lt_lt_of_mem depths hmemy hy
        exact ih y (by omega)
      dsimp only
      rw [evalVExpr_congr_belowDepth hN hst hinps rst hsub (m.wire x) (hm.wirePrintable x) (hm.acyclic x)]
      rw [← m.settle_eq hm.acyclic st x]
      rfl
  have hAllWires : ∀ (r : Nat), N.wires.length ≤ r → ∀ {w : Nat} (x : W w),
      settleVRounds vm vst inps rst r (N.wire x) = some ⟨w, m.settle st x⟩ := by
    intro r hr w x
    have hmemx : m.depth x ∈ depths := List.mem_map.mpr ⟨⟨w, x⟩, hN.wiresComplete x, rfl⟩
    have hlt : (depths.filter (· < m.depth x)).length < depths.length :=
      filter_lt_lt_length_of_mem depths hmemx
    have hlen : depths.length = N.wires.length := List.length_map ..
    exact hRounds r x (by omega)
  have hLenGe : N.wires.length ≤ vm.assigns.length := by
    simp [vm, moduleToVModule]
  have hWiresDone : ∀ {w : Nat} (x : W w), vws (N.wire x) = some ⟨w, m.settle st x⟩ :=
    hAllWires (vm.assigns.length + 1) (by omega)
  have hPrevWires : ∀ {w : Nat} (x : W w),
      settleVRounds vm vst inps rst vm.assigns.length (N.wire x) = some ⟨w, m.settle st x⟩ :=
    hAllWires vm.assigns.length hLenGe
  have hOutsDone : ∀ p ∈ N.outputs, vws p.1 = some ⟨p.2.1, p.2.2.val st (m.settle st)⟩ := by
    intro p hp
    change settleVStep vm vst inps rst (settleVRounds vm vst inps rst vm.assigns.length) p.1 = _
    simp only [settleVStep, hAssignOut p hp]
    dsimp only [vm]
    rw [tyEnv_sig_output hN hp]
    have hpos := hN.outputsPos p hp
    have href : (mkVEnv vst (settleVRounds (moduleToVModule m N inputs) vst inps rst
        (moduleToVModule m N inputs).assigns.length) inps rst).sig (p.2.2.verilog N) =
        some ⟨p.2.1, p.2.2.val st (m.settle st)⟩ := by
      cases hr : p.2.2 with
      | reg r => exact mkVEnv_sig_reg hN hst.1 hinps _ rst r
      | wire y =>
        simp only [Ref.verilog, Ref.val]
        rw [mkVEnv_sig_wire hN (fun s hs => hst.2 s (fun h => (hN.disjoint_helper.2.2.2.1 _ h).1 hs)) hinps _ rst y]
        exact hPrevWires y
    have hsig := tyEnv_sig_ref (m := m) hN p.2.2
    simp only [bind, Option.bind, Option.map, evalVExpr, hsig, hpos, ↓reduceIte, href, dite_true,
      resizeBV_self]
  refine ⟨hWiresDone, hOutsDone, ?_⟩
  -- Prove `IsSettled vm vst inps rst vws`
  intro a ha
  have henv : EnvMatches N st (m.settle st) (mkVEnv vst vws inps rst) := by
    refine ⟨fun r => mkVEnv_sig_reg hN hst.1 hinps vws rst r, fun x => ?_, fun k addr => hst.1.2 k addr⟩
    rw [mkVEnv_sig_wire hN (fun s hs => hst.2 s (fun h => (hN.disjoint_helper.2.2.2.1 _ h).1 hs)) hinps vws rst x]
    exact hWiresDone x
  simp only [vm, moduleToVModule, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨⟨w, x⟩, _, rfl⟩ | ⟨p, hp, rfl⟩
  · refine ⟨w, m.settle st x, tyEnv_sig_wire hN x, ?_, hWiresDone x⟩
    dsimp only [vm]
    rw [evalVExpr_exprToVExpr hN henv (m.wire x) (hm.wirePrintable x) false, ← m.settle_eq hm.acyclic st x]
  · refine ⟨p.2.1, p.2.2.val st (m.settle st), tyEnv_sig_output hN hp, ?_, hOutsDone p hp⟩
    dsimp only [vm]
    have hpos := hN.outputsPos p hp
    simp [evalVExpr, tyEnv_sig_ref hN p.2.2, hpos, henv.ref_val p.2.2, resizeBV_self]

/-- Uniqueness of continuous-assignment equilibrium: any wire valuation satisfying `IsSettled`
    agrees with `m.settle st` on every wire and every output port. -/
theorem settleVWires_unique {m : Module R W M} {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) (hm : ModuleWf m)
    {st : State R M} {vst : VState} (hst : StateMatchesClean N st vst)
    {inps : VInputEnv} (hinps : InputsValid inputs inps) (rst : Bool)
    (ws : VWireEnv) (hset : IsSettled (moduleToVModule m N inputs) vst inps rst ws) :
    (∀ {w} (x : W w), ws (N.wire x) = some ⟨w, m.settle st x⟩) ∧
    (∀ p ∈ N.outputs, ws p.1 = some ⟨p.2.1, p.2.2.val st (m.settle st)⟩) := by
  have hWires : ∀ (k : Nat) {w : Nat} (x : W w), m.depth x < k →
      ws (N.wire x) = some ⟨w, m.settle st x⟩ := by
    intro k
    induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro w x hx
      have hmem : ({ lhs := N.wire x, rhs := exprToVExpr N (m.wire x) } : VContAssign) ∈
          (moduleToVModule m N inputs).assigns :=
        List.mem_append_left _ (List.mem_map.mpr ⟨⟨w, x⟩, hN.wiresComplete x, rfl⟩)
      obtain ⟨w', v', hty, heval, hwsx⟩ := hset _ hmem
      have htyx := tyEnv_sig_wire (m := m) hN x
      rw [htyx] at hty
      injection hty with hpair
      have hweq : w = w' := (Prod.mk.inj hpair).1
      subst hweq
      have hsub : ∀ {w''} (y : W w''), m.depth y < m.depth x → ws (N.wire y) = some ⟨w'', m.settle st y⟩ :=
        fun y hy => ih y (by omega)
      have hev := evalVExpr_congr_belowDepth hN hst hinps rst hsub (m.wire x) (hm.wirePrintable x) (hm.acyclic x)
      rw [hev] at heval
      injection heval with hv
      rw [hwsx, ← hv, ← m.settle_eq hm.acyclic st x]
  have hAllW : ∀ {w} (x : W w), ws (N.wire x) = some ⟨w, m.settle st x⟩ :=
    fun x => hWires (m.depth x + 1) x (Nat.lt_succ_self _)
  refine ⟨hAllW, fun p hp => ?_⟩
  have hmem : ({ lhs := p.1, rhs := .ident (p.2.2.verilog N) } : VContAssign) ∈
      (moduleToVModule m N inputs).assigns :=
    List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  obtain ⟨w', v', hty, heval, hwsp⟩ := hset _ hmem
  have htyp := tyEnv_sig_output (m := m) hN hp
  rw [htyp] at hty
  injection hty with hpair
  have hweq : p.2.1 = w' := (Prod.mk.inj hpair).1
  subst hweq
  have henv : EnvMatches N st (m.settle st) (mkVEnv vst ws inps rst) := by
    refine ⟨fun r => mkVEnv_sig_reg hN hst.1 hinps ws rst r, fun x => ?_, fun k addr => hst.1.2 k addr⟩
    rw [mkVEnv_sig_wire hN (fun s hs => hst.2 s (fun h => (hN.disjoint_helper.2.2.2.1 _ h).1 hs)) hinps ws rst x]
    exact hAllW x
  have hpos := hN.outputsPos p hp
  simp only [evalVExpr, tyEnv_sig_ref hN p.2.2, hpos, ↓reduceIte, henv.ref_val p.2.2, dite_true,
    resizeBV_self, bind, Option.bind, Option.some.injEq] at heval
  rw [hwsp, ← heval]

/-- Helper: `evalRegUpdates` evaluates a list of register updates into a `List (String × DynBV)`. -/
theorem evalRegUpdates_map {α : Type} (ty : VTyEnv) (env : VEnv)
    (l : List α) (f : α → VRegUpdate) (val : α → DynBV)
    (h : ∀ a ∈ l, ty.sig (f a).lhs = some ((val a).1, false) ∧
                  evalVExpr ty env (val a).1 false (f a).rhs = some (val a).2) :
    evalRegUpdates ty env (l.map f) = some (l.map fun a => ((f a).lhs, val a)) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (List.mem_cons_self ..)
    have has := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, evalRegUpdates, ha.1, ha.2, has, bind, Option.bind]

/-- Helper: `applyMemWrites` on reset (`rst = true`) leaves all memories unchanged. -/
theorem applyMemWrites_reset {m : Module R W M} {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) (hm : ModuleWf m)
    {st : State R M} {vst : VState} (hst : StateMatchesClean N st vst)
    {inps : VInputEnv} (hinps : InputsValid inputs inps)
    (vws : VWireEnv) (hvws : ∀ {w} (x : W w), vws (N.wire x) = some ⟨w, m.settle st x⟩)
    (ms : List (Σ a, Σ d, M a d)) (mems : String → Nat → Option DynBV) :
    applyMemWrites (moduleToVModule m N inputs).tyEnv (mkVEnv vst vws inps true)
      (ms.map fun ⟨_, _, k⟩ =>
        let p := m.write k
        { cond := .binOp .logAnd (.unOp .logNot (.ident "rst")) (exprToVExpr N p.en)
          mem := N.mem k, addr := exprToVExpr N p.addr, data := exprToVExpr N p.data })
      mems = some mems := by
  have henv : EnvMatches N st (m.settle st) (mkVEnv vst vws inps true) := by
    refine ⟨fun r => mkVEnv_sig_reg hN hst.1 hinps vws true r, fun x => ?_, fun k addr => hst.1.2 k addr⟩
    rw [mkVEnv_sig_wire hN (fun s hs => hst.2 s (fun h => (hN.disjoint_helper.2.2.2.1 _ h).1 hs)) hinps vws true x]
    exact hvws x
  induction ms with
  | nil => rfl
  | cons entry ms ih =>
    rcases entry with ⟨a, d, k⟩
    have hwp := hm.writePrintable k
    simp only [Bool.and_eq_true] at hwp
    have hev_en := evalVExpr_exprToVExpr (m := m) hN henv (m.write k).en hwp.1.1 false
    have hrst : evalVExpr (moduleToVModule m N inputs).tyEnv (mkVEnv vst vws inps true) 1 false
        (.unOp .logNot (.ident "rst")) = some 0#1 := by
      simp [evalVExpr, selfWidth, selfSigned, tyEnv_sig_rst hN, mkVEnv, resizeBV_self]
    have hcond : evalVExpr (moduleToVModule m N inputs).tyEnv (mkVEnv vst vws inps true) 1 false
        (.binOp .logAnd (.unOp .logNot (.ident "rst")) (exprToVExpr N (m.write k).en)) = some 0#1 := by
      conv => lhs; rw [evalVExpr]
      simp [selfWidth, selfSigned, tyEnv_sig_rst hN,
        selfWidth_exprToVExpr hN (m.write k).en hwp.1.1,
        selfSigned_exprToVExpr hN (m.write k).en hwp.1.1,
        hrst, hev_en, resizeBV_self]
    have hsw_c : selfWidth (moduleToVModule m N inputs).tyEnv
        (.binOp .logAnd (.unOp .logNot (.ident "rst")) (exprToVExpr N (m.write k).en)) = some 1 := by
      simp [selfWidth, tyEnv_sig_rst hN, selfWidth_exprToVExpr hN (m.write k).en hwp.1.1]
    have hss_c : selfSigned (moduleToVModule m N inputs).tyEnv
        (.binOp .logAnd (.unOp .logNot (.ident "rst")) (exprToVExpr N (m.write k).en)) = some false := by
      simp [selfSigned, tyEnv_sig_rst hN, selfSigned_exprToVExpr hN (m.write k).en hwp.1.1]
    simp only [List.map_cons, applyMemWrites, tyEnv_mem hN k, hsw_c, hss_c, hcond,
      bind, Option.bind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact ih

/-- Helper: `applyMemWrites` on a non-reset clock edge (`rst = false`) applies every enabled write. -/
theorem applyMemWrites_step {m : Module R W M} {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) (hm : ModuleWf m)
    {st : State R M} {vst : VState} (hst : StateMatchesClean N st vst)
    {inps : VInputEnv} (hinps : InputsValid inputs inps)
    (vws : VWireEnv) (hvws : ∀ {w} (x : W w), vws (N.wire x) = some ⟨w, m.settle st x⟩) :
    ∀ (ms : List (Σ a, Σ d, M a d)) (_hnd : (ms.map fun ⟨_, _, k⟩ => N.mem k).Nodup)
      (mems : String → Nat → Option DynBV),
      ∃ mems',
        applyMemWrites (moduleToVModule m N inputs).tyEnv (mkVEnv vst vws inps false)
          (ms.map fun ⟨_, _, k⟩ =>
            let p := m.write k
            { cond := .binOp .logAnd (.unOp .logNot (.ident "rst")) (exprToVExpr N p.en)
              mem := N.mem k, addr := exprToVExpr N p.addr, data := exprToVExpr N p.data })
          mems = some mems' ∧
        (∀ {a d} (k : M a d) (addr : BitVec a),
          mems' (N.mem k) addr.toNat =
            if (N.mem k ∈ ms.map fun ⟨_, _, k'⟩ => N.mem k') ∧
               (m.write k).en.eval st (m.settle st) = 1#1 ∧
               addr = (m.write k).addr.eval st (m.settle st)
            then some ⟨d, (m.write k).data.eval st (m.settle st)⟩
            else mems (N.mem k) addr.toNat) := by
  have henv : EnvMatches N st (m.settle st) (mkVEnv vst vws inps false) := by
    refine ⟨fun r => mkVEnv_sig_reg hN hst.1 hinps vws false r, fun x => ?_, fun k addr => hst.1.2 k addr⟩
    rw [mkVEnv_sig_wire hN (fun s hs => hst.2 s (fun h => (hN.disjoint_helper.2.2.2.1 _ h).1 hs)) hinps vws false x]
    exact hvws x
  intro ms
  induction ms with
  | nil =>
    intro _ mems
    exact ⟨mems, rfl, fun k addr => by simp only [List.map_nil, List.not_mem_nil, false_and, ↓reduceIte]⟩
  | cons entry ms ih =>
    rcases entry with ⟨a₀, d₀, k₀⟩
    intro hnd mems
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hwp := hm.writePrintable k₀
    simp only [Bool.and_eq_true] at hwp
    have hev_en := evalVExpr_exprToVExpr (m := m) hN henv (m.write k₀).en hwp.1.1 false
    have hev_addr := evalVExpr_exprToVExpr (m := m) hN henv (m.write k₀).addr hwp.1.2 false
    have hev_data := evalVExpr_exprToVExpr (m := m) hN henv (m.write k₀).data hwp.2 false
    have hbit : ∀ b : BitVec 1, (b != 0#1) = true ↔ b = 1#1 := by
      intro b; match b with | 0#1 => decide | 1#1 => decide
    have hrst : evalVExpr (moduleToVModule m N inputs).tyEnv (mkVEnv vst vws inps false) 1 false
        (.unOp .logNot (.ident "rst")) = some 1#1 := by
      simp [evalVExpr, selfWidth, selfSigned, tyEnv_sig_rst hN, mkVEnv, resizeBV_self]
    have hcond : evalVExpr (moduleToVModule m N inputs).tyEnv (mkVEnv vst vws inps false) 1 false
        (.binOp .logAnd (.unOp .logNot (.ident "rst")) (exprToVExpr N (m.write k₀).en)) =
        some (BitVec.ofBool ((m.write k₀).en.eval st (m.settle st) != 0#1)) := by
      conv => lhs; rw [evalVExpr]
      simp [selfWidth, selfSigned, tyEnv_sig_rst hN,
        selfWidth_exprToVExpr hN (m.write k₀).en hwp.1.1,
        selfSigned_exprToVExpr hN (m.write k₀).en hwp.1.1,
        hrst, hev_en, resizeBV_self]
    let mems1 : String → Nat → Option DynBV :=
      if (m.write k₀).en.eval st (m.settle st) = 1#1 then
        fun nm idx =>
          if nm == N.mem k₀ && idx == ((m.write k₀).addr.eval st (m.settle st)).toNat
          then some ⟨d₀, (m.write k₀).data.eval st (m.settle st)⟩
          else mems nm idx
      else mems
    obtain ⟨mems', hrun', hspec'⟩ := ih hnd.2 mems1
    have hsw_c : selfWidth (moduleToVModule m N inputs).tyEnv
        (.binOp .logAnd (.unOp .logNot (.ident "rst")) (exprToVExpr N (m.write k₀).en)) = some 1 := by
      simp [selfWidth, tyEnv_sig_rst hN, selfWidth_exprToVExpr hN (m.write k₀).en hwp.1.1]
    have hss_c : selfSigned (moduleToVModule m N inputs).tyEnv
        (.binOp .logAnd (.unOp .logNot (.ident "rst")) (exprToVExpr N (m.write k₀).en)) = some false := by
      simp [selfSigned, tyEnv_sig_rst hN, selfSigned_exprToVExpr hN (m.write k₀).en hwp.1.1]
    refine ⟨mems', ?_, ?_⟩
    · simp only [List.map_cons, applyMemWrites, tyEnv_mem hN k₀, hsw_c, hss_c, hcond,
        bind, Option.bind]
      by_cases hen : (m.write k₀).en.eval st (m.settle st) = 1#1
      · have hne1 : ((m.write k₀).en.eval st (m.settle st) != 0#1) = true := (hbit _).mpr hen
        have hne2 : (BitVec.ofBool true != 0#1) = true := rfl
        simp only [hne1, hne2, ↓reduceIte, selfWidth_exprToVExpr hN (m.write k₀).addr hwp.1.2,
          selfSigned_exprToVExpr hN (m.write k₀).addr hwp.1.2, hev_addr, BitVec.isLt, hev_data]
        have hm1 : mems1 = fun nm idx =>
            if nm == N.mem k₀ && idx == ((m.write k₀).addr.eval st (m.settle st)).toNat
            then some ⟨d₀, (m.write k₀).data.eval st (m.settle st)⟩ else mems nm idx := by
          simp [mems1, hen]
        rw [← hm1]
        exact hrun'
      · have hne1 : ((m.write k₀).en.eval st (m.settle st) != 0#1) = false := by
          cases h : ((m.write k₀).en.eval st (m.settle st) != 0#1)
          · rfl
          · exact absurd ((hbit _).mp h) hen
        have hne2 : (BitVec.ofBool false != 0#1) = false := rfl
        simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
        have hm1 : mems1 = mems := by simp [mems1, hen]
        rw [← hm1]
        exact hrun'
    · intro a d k addr
      rw [hspec' k addr]
      by_cases hks : (⟨a, d, k⟩ : Σ a, Σ d, M a d) = ⟨a₀, d₀, k₀⟩
      · cases hks
        have hnotin : N.mem k₀ ∉ ms.map (fun ⟨_, _, k'⟩ => N.mem k') := hnd.1
        simp only [hnotin, false_and, ↓reduceIte, List.map_cons, List.mem_cons, true_or, true_and]
        dsimp only [mems1]
        by_cases hen : (m.write k₀).en.eval st (m.settle st) = 1#1
        · by_cases had : addr = (m.write k₀).addr.eval st (m.settle st)
          · subst had; simp [hen]
          · have hnat : addr.toNat ≠ ((m.write k₀).addr.eval st (m.settle st)).toNat :=
              fun h => had (BitVec.eq_of_toNat_eq h)
            simp [hen, had, hnat]
        · simp [hen]
      · have hne_name : N.mem k ≠ N.mem k₀ := fun h => hks (hN.mem_inj h)
        have hmem_iff : (N.mem k ∈ (⟨a₀, d₀, k₀⟩ :: ms).map (fun ⟨_, _, k'⟩ => N.mem k')) ↔
            (N.mem k ∈ ms.map (fun ⟨_, _, k'⟩ => N.mem k')) := by simp [hne_name]
        simp only [hmem_iff]
        split
        · rfl
        · dsimp only [mems1]
          split
          · simp [hne_name]
          · rfl

/-- Headline synchronous reset soundness theorem: clocking `vm` with `rst = true` sets every
    register to `m.init` and preserves every memory cell untouched. -/
theorem verilog_reset_sound {m : Module R W M} {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) (hm : ModuleWf m)
    {st : State R M} {vst : VState} (hst : StateMatchesClean N st vst)
    {inps : VInputEnv} (hinps : InputsValid inputs inps) :
    ∃ vst',
      resetVModule (moduleToVModule m N inputs) inps vst = some vst' ∧
      StateMatchesClean N (m.resetState st) vst' := by
  let vm := moduleToVModule m N inputs
  obtain ⟨hvws, _, _⟩ := settleVWires_sound hN hm hst hinps true
  unfold resetVModule stepVModule
  dsimp only [↓reduceIte]
  have hRegUpd : evalRegUpdates vm.tyEnv (mkVEnv vst (settleVWires vm vst inps true) inps true) vm.resetStmts =
      some (N.regs.map fun ⟨w, r⟩ => (N.reg r, (⟨w, m.init r⟩ : DynBV))) := by
    apply evalRegUpdates_map
    intro ⟨w, r⟩ hr
    refine ⟨tyEnv_sig_reg hN r, ?_⟩
    simp [evalVExpr, hN.reg_pos r, resizeBV_self, BitVec.ofNat_toNat]
  have hMemUpd : applyMemWrites vm.tyEnv (mkVEnv vst (settleVWires vm vst inps true) inps true)
      vm.memWrites vst.mems = some vst.mems :=
    applyMemWrites_reset hN hm hst hinps (settleVWires vm vst inps true) hvws N.mems vst.mems
  dsimp only [vm] at hRegUpd hMemUpd
  simp only [↓reduceIte, hRegUpd, hMemUpd, bind, Option.bind]
  refine ⟨_, rfl, ⟨?_, ?_⟩, ?_⟩
  · intro w r
    dsimp only
    rw [find?_map]
    have hf := find?_eq_some_of_nodup (fun x : Σ w, R w => N.reg x.2) hN.ns_nodups.2.2.1 (hN.regsComplete r)
    simp [hf, Module.resetState]
  · intro a d k addr
    exact hst.1.2 k addr
  · intro s hs
    dsimp only
    rw [find?_map]
    have hf := find?_eq_none_of_not_mem (fun x : Σ w, R w => N.reg x.2) hs
    simp [hf, hst.2 s hs]

/-- Headline single-cycle soundness theorem: one non-reset clock edge of `moduleToVModule m N inputs`
    matches `m.stepWithInputs N inputs inps st` bit-for-bit on every register, memory cell, wire, and output port. -/
theorem verilog_step_sound {m : Module R W M} {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) (hm : ModuleWf m)
    {st : State R M} {vst : VState} (hst : StateMatchesClean N st vst)
    {inps : VInputEnv} (hinps : InputsValid inputs inps) :
    ∃ vst',
      stepVModule (moduleToVModule m N inputs) false inps vst = some vst' ∧
      StateMatchesClean N (m.stepWithInputs N inputs inps st) vst' ∧
      (∀ {w} (x : W w), settleVWires (moduleToVModule m N inputs) vst inps false (N.wire x) = some ⟨w, m.settle st x⟩) ∧
      (∀ p ∈ N.outputs, outputVModule (moduleToVModule m N inputs) vst inps false p.1 =
        some ⟨p.2.1, p.2.2.val st (m.settle st)⟩) := by
  let vm := moduleToVModule m N inputs
  obtain ⟨hvws, houts, _⟩ := settleVWires_sound hN hm hst hinps false
  have henv : EnvMatches N st (m.settle st) (mkVEnv vst (settleVWires vm vst inps false) inps false) := by
    refine ⟨fun r => mkVEnv_sig_reg hN hst.1 hinps _ false r, fun x => ?_, fun k addr => hst.1.2 k addr⟩
    rw [mkVEnv_sig_wire hN (fun s hs => hst.2 s (fun h => (hN.disjoint_helper.2.2.2.1 _ h).1 hs)) hinps _ false x]
    exact hvws x
  have hRegUpd : evalRegUpdates vm.tyEnv (mkVEnv vst (settleVWires vm vst inps false) inps false) vm.nextStmts =
      some (N.regs.map fun ⟨w, r⟩ => (N.reg r, (⟨w, (m.stepWithInputs N inputs inps st).reg r⟩ : DynBV))) := by
    apply evalRegUpdates_map
    intro ⟨w, r⟩ _
    refine ⟨tyEnv_sig_reg hN r, ?_⟩
    dsimp only [Module.stepWithInputs]
    cases hp : inputPortFor N inputs r with
    | none =>
      exact evalVExpr_exprToVExpr hN henv (m.next r) (hm.nextPrintable r) false
    | some pname =>
      unfold inputPortFor at hp
      simp only [Option.map_eq_some_iff] at hp
      obtain ⟨⟨pnm, ⟨wi, ri⟩⟩, hfind, rfl⟩ := hp
      have hmem : (pnm, ⟨wi, ri⟩) ∈ inputs := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      dsimp only at hpred
      have hreq : (⟨wi, ri⟩ : Σ w, R w) = ⟨w, r⟩ := hN.reg_inj (eq_of_beq hpred)
      cases hreq
      obtain ⟨vin, hvin⟩ := hinps.1 (pnm, ⟨w, r⟩) hmem
      have hty := tyEnv_sig_input (m := m) hN hmem
      have hpos := hN.inputsPos (pnm, ⟨w, r⟩) hmem
      have hd := hN.disjoint_helper
      have hmemp : pnm ∈ inputs.map (·.1) := List.mem_map.mpr ⟨(pnm, ⟨w, r⟩), hmem, rfl⟩
      have hnr : pnm ≠ "rst" := fun h => (hd.1 "rst" (by simp)).1 (h ▸ hmemp)
      have hnc : pnm ≠ "clk" := fun h => (hd.1 "clk" (by simp)).1 (h ▸ hmemp)
      have hsig : (mkVEnv vst (settleVWires vm vst inps false) inps false).sig pnm = some ⟨w, vin⟩ := by
        simp [mkVEnv, hnr, hnc, hvin]
      dsimp only [vm] at hsig ⊢
      simp [evalVExpr, hty, hpos, hsig, hvin, resizeBV_self, Option.bind]
  obtain ⟨mems', hMemUpd, hMemSpec⟩ :=
    applyMemWrites_step hN hm hst hinps (settleVWires vm vst inps false) hvws N.mems hN.ns_nodups.2.2.2.2 vst.mems
  change applyMemWrites vm.tyEnv (mkVEnv vst (settleVWires vm vst inps false) inps false)
    vm.memWrites vst.mems = some mems' at hMemUpd
  dsimp only [vm] at hRegUpd hMemUpd
  unfold stepVModule
  simp only [Bool.false_eq_true, ↓reduceIte, hRegUpd, hMemUpd, bind, Option.bind]
  refine ⟨_, rfl, ⟨⟨?_, ?_⟩, ?_⟩, hvws, houts⟩
  · intro w r
    dsimp only
    rw [find?_map]
    have hf := find?_eq_some_of_nodup (fun x : Σ w, R w => N.reg x.2) hN.ns_nodups.2.2.1 (hN.regsComplete r)
    simp [hf]
  · intro a d k addr
    dsimp only
    rw [hMemSpec k addr]
    simp only [hN.mem_mem_names k, true_and, Module.stepWithInputs]
    split
    · rfl
    · exact hst.1.2 k addr
  · intro s hs
    dsimp only
    rw [find?_map]
    have hf := find?_eq_none_of_not_mem (fun x : Σ w, R w => N.reg x.2) hs
    simp [hf, hst.2 s hs]

/-- Headline multi-cycle simulation soundness theorem: for any `n : Nat` clock cycles, any initial
    matching state `st`/`vst`, and any well-typed external input stream `inps`, `runVModule` agrees
    bit-for-bit with `m.runWithInputs` on every register, memory cell, wire, and output port. -/
theorem verilog_run_sound {m : Module R W M} {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) (hm : ModuleWf m)
    (n : Nat) (inps : Nat → VInputEnv) (hinps : ∀ t, InputsValid inputs (inps t))
    {st : State R M} {vst : VState} (hst : StateMatchesClean N st vst) :
    ∃ vst',
      runVModule (moduleToVModule m N inputs) n inps vst = some vst' ∧
      StateMatchesClean N (m.runWithInputs N inputs n inps st) vst' ∧
      (∀ {w} (x : W w),
        settleVWires (moduleToVModule m N inputs) vst' (inps n) false (N.wire x) =
          some ⟨w, m.settle (m.runWithInputs N inputs n inps st) x⟩) ∧
      (∀ p ∈ N.outputs,
        outputVModule (moduleToVModule m N inputs) vst' (inps n) false p.1 =
          some ⟨p.2.1, p.2.2.val (m.runWithInputs N inputs n inps st)
            (m.settle (m.runWithInputs N inputs n inps st))⟩) := by
  induction n generalizing inps st vst with
  | zero =>
    obtain ⟨hw, ho, _⟩ := settleVWires_sound hN hm hst (hinps 0) false
    exact ⟨vst, rfl, hst, hw, ho⟩
  | succ n ih =>
    obtain ⟨vst1, hstep, hmatch1, _, _⟩ := verilog_step_sound hN hm hst (hinps 0)
    obtain ⟨vst', hrun, hmatch', hw', ho'⟩ := ih (fun i => inps (i + 1)) (fun t => hinps (t + 1)) hmatch1
    refine ⟨vst', ?_, hmatch', hw', ho'⟩
    simp [runVModule, hstep, hrun]

/-- End-to-end printer soundness theorem: parsing `m.verilog N inputs` from string text succeeds,
    and both synchronous reset (`rst = true`) and arbitrary `n`-cycle execution from any state (or
    from reset) match `m` bit-for-bit on every register, memory cell, combinational wire, and output port. -/
theorem verilog_module_sound {m : Module R W M} {N : Names R W M} {inputs : List (String × Σ w, R w)}
    (hN : NamesWf N inputs) (hm : ModuleWf m) :
    ∃ vm,
      parseVerilogModule (m.verilog N inputs) = some vm ∧
      (∀ (st : State R M) (vst : VState) (inps : VInputEnv),
        StateMatchesClean N st vst → InputsValid inputs inps →
        ∃ vst', resetVModule vm inps vst = some vst' ∧ StateMatchesClean N (m.resetState st) vst') ∧
      (∀ (n : Nat) (inps : Nat → VInputEnv) (st : State R M) (vst : VState),
        StateMatchesClean N st vst → (∀ t, InputsValid inputs (inps t)) →
        ∃ vst',
          runVModule vm n inps vst = some vst' ∧
          StateMatchesClean N (m.runWithInputs N inputs n inps st) vst' ∧
          (∀ {w} (x : W w),
            settleVWires vm vst' (inps n) false (N.wire x) =
              some ⟨w, m.settle (m.runWithInputs N inputs n inps st) x⟩) ∧
          (∀ p ∈ N.outputs,
            outputVModule vm vst' (inps n) false p.1 =
              some ⟨p.2.1, p.2.2.val (m.runWithInputs N inputs n inps st)
                (m.settle (m.runWithInputs N inputs n inps st))⟩)) :=
  ⟨moduleToVModule m N inputs,
   parseModule_verilog m hN hm,
   fun _ _ _ hst hin => verilog_reset_sound hN hm hst hin,
   fun n inps _ _ hst hin => verilog_run_sound hN hm n inps hin hst⟩

/-! ### 7. Concrete Negative Controls (Non-Vacuity & Sharpness) -/

section NegativeControls

private theorem tokenize_nil : tokenize [] = some [] := by
  rw [tokenize.eq_def]

private inductive ToyR : Nat → Type
  | x4 : ToyR 4
  | a8 : ToyR 8
  | b8 : ToyR 8

private inductive ToyW : Nat → Type
  | w8 : ToyW 8

private inductive ToyM : Nat → Nat → Type

private def toyTyEnv : VTyEnv where
  sig := fun
    | "x4" => some (4, false)
    | "a8" => some (8, false)
    | "b8" => some (8, false)
    | _ => none
  mem := fun _ => none

private def toyEnv : VEnv where
  sig := fun
    | "x4" => some ⟨4, 0xF#4⟩
    | "a8" => some ⟨8, 0xFF#8⟩ -- -1 as signed 8-bit, 255 as unsigned
    | "b8" => some ⟨8, 0x01#8⟩ -- +1
    | _ => none
  mem := fun _ _ => none

/-- Negative control (a): an out-of-bounds `bits` slice (`lo + n = 6 > 4`) is rejected by `Expr.printable`,
    and under IEEE 1364-2005 semantics `x4[5:2]` fails bounds-checked evaluation (`= none`), whereas
    `Expr.eval` zero-pads the out-of-range bits to `0x3#4`. -/
theorem neg_ctrl_unprintable_bits :
    let e : Expr ToyR ToyW ToyM 4 := .bits (.reg .x4) 2 4
    let st : State ToyR ToyM := {
      reg := fun | .x4 => 0xF#4 | .a8 => 0xFF#8 | .b8 => 0x01#8
      mem := fun k => nomatch k
    }
    e.printable = false ∧
    e.eval st (fun | .w8 => 0#8) = 0x3#4 ∧
    parseVerilogExpr "x4[5:2]" = some (.slice "x4" 5 2) ∧
    evalVExpr toyTyEnv toyEnv 4 false (.slice "x4" 5 2) = none := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  unfold parseVerilogExpr tokenizeString
  have ht : tokenize "x4[5:2]".toList = some [.ident "x4", .lbracket, .natLit 5, .colon, .natLit 2, .rbracket] := by
    change tokenize ("x4".toList ++ '[' :: ((toString (5 : Nat)).toList ++ ':' :: ((toString (2 : Nat)).toList ++ [']']))) = _
    rw [tokenize_ident_append (s := "x4") rfl _ (by simp [sepHead]),
      tokenize_lbracket,
      tokenize_nat_append 5 _ (by simp [sepHead]),
      tokenize_colon,
      tokenize_nat_append 2 _ (by simp [sepHead]),
      tokenize_rbracket,
      tokenize_nil]
    rfl
  rw [ht]
  have hp : parseVExprTokens [.ident "x4", .lbracket, .natLit 5, .colon, .natLit 2, .rbracket] =
      some (.slice "x4" 5 2, []) := by
    unfold parseVExprTokens
    exact parseCond_of_primary (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      (by simp [parsePrimary])
      (by simp [notInfixTok])
  simp [hp]

/-- Negative control (b): dropping `$signed(...)` on `Expr.slt` (`a8 < b8` instead of
    `$signed(a8) < $signed(b8)`) diverges on `-1 < +1` (`0xFF` vs `0x01`): `Expr.slt` yields `1#1`,
    while IEEE 1364-2005 unsigned `<` yields `0#1`. -/
theorem neg_ctrl_slt_without_signed :
    let e : Expr ToyR ToyW ToyM 1 := .slt (.ref (.reg .a8)) (.ref (.reg .b8))
    let st : State ToyR ToyM := {
      reg := fun | .x4 => 0xF#4 | .a8 => 0xFF#8 | .b8 => 0x01#8
      mem := fun k => nomatch k
    }
    e.eval st (fun | .w8 => 0#8) = 1#1 ∧
    parseVerilogExpr "(a8 < b8)" = some (.binOp .lt (.ident "a8") (.ident "b8")) ∧
    evalVExpr toyTyEnv toyEnv 1 false (.binOp .lt (.ident "a8") (.ident "b8")) = some 0#1 ∧
    evalVExpr toyTyEnv toyEnv 1 false (.binOp .lt (.signed (.ident "a8")) (.signed (.ident "b8"))) = some 1#1 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  unfold parseVerilogExpr tokenizeString
  have ht : tokenize "(a8 < b8)".toList = some [.lparen, .ident "a8", .lt, .ident "b8", .rparen] := by
    change tokenize ('(' :: ("a8".toList ++ ' ' :: '<' :: ' ' :: ("b8".toList ++ [')']))) = _
    rw [tokenize_lparen,
      tokenize_ident_append (s := "a8") rfl _ (by simp [sepHead]),
      tokenize_ws (c := ' ') rfl,
      tokenize_lt_sp,
      tokenize_ident_append (s := "b8") rfl _ (by simp [sepHead]),
      tokenize_rparen,
      tokenize_nil]
    rfl
  rw [ht]
  have hp : parseVExprTokens [.lparen, .ident "a8", .lt, .ident "b8", .rparen] =
      some (.binOp .lt (.ident "a8") (.ident "b8"), []) := by
    unfold parseVExprTokens
    exact parseCond_of_primary (fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      (by simp [parsePrimary, parseCond, parseLogAnd, parseBitOr, parseBitXor, parseBitAnd,
                parseEq, parseRel, parseShift, parseAddSub, parseUnary,
                parseAddSubTail, parseShiftTail, parseRelTail, parseEqTail,
                parseBitAndTail, parseBitXorTail, parseBitOrTail, parseLogAndTail, expectTok])
      (by simp [notInfixTok])
  simp [hp]

/-- Negative control (c1): dropping `$signed(...)` on `Expr.ashr` (`a8 >>> 8'h01` on `0x80`) performs
    a logical right shift (`0x40`) instead of an arithmetic right shift (`0xC0`). -/
theorem neg_ctrl_ashr_without_signed :
    let env80 : VEnv := {
      sig := fun | "a8" => some ⟨8, 0x80#8⟩ | _ => none
      mem := fun _ _ => none
    }
    let st : State ToyR ToyM := {
      reg := fun | .x4 => 0 | .a8 => 0x80#8 | .b8 => 0x01#8
      mem := fun k => nomatch k
    }
    let e : Expr ToyR ToyW ToyM 8 := .ashr (.ref (.reg .a8)) (.lit 1#8)
    e.eval st (fun | .w8 => 0#8) = 0xC0#8 ∧
    evalVExpr toyTyEnv env80 8 false (.binOp .ashr (.ident "a8") (.sizedLit 8 1)) = some 0x40#8 ∧
    evalVExpr toyTyEnv env80 8 false (.unsigned (.binOp .ashr (.signed (.ident "a8")) (.sizedLit 8 1))) = some 0xC0#8 := by
  decide

/-- Negative control (c2): dropping the outer `$unsigned(...)` wrapper around `$signed(a8) >>> 8'h01`
    inside an unsigned addition `($signed(a8) >>> 8'h01) + 8'h00` causes IEEE 1364-2005 §5.5.1 unsigned
    context coercion to turn `>>>` into a logical shift (`0x40`), whereas the printed wrapper
    `$unsigned($signed(a8) >>> 8'h01) + 8'h00` preserves arithmetic shift (`0xC0`). -/
theorem neg_ctrl_ashr_without_unsigned_wrapper :
    let env80 : VEnv := {
      sig := fun | "a8" => some ⟨8, 0x80#8⟩ | _ => none
      mem := fun _ _ => none
    }
    let unwrapped : VExpr := .binOp .add (.binOp .ashr (.signed (.ident "a8")) (.sizedLit 8 1)) (.sizedLit 8 0)
    let wrapped   : VExpr := .binOp .add (.unsigned (.binOp .ashr (.signed (.ident "a8")) (.sizedLit 8 1))) (.sizedLit 8 0)
    evalVExpr toyTyEnv env80 8 false unwrapped = some 0x40#8 ∧
    evalVExpr toyTyEnv env80 8 false wrapped = some 0xC0#8 := by
  decide

private def toyBadKeywordNames : Names ToyR ToyW ToyM where
  module := "bad_kw"
  header := []
  reg := fun | .x4 => "wire" | .a8 => "a8" | .b8 => "b8" -- "wire" is a Verilog-2005 keyword!
  wire := fun | .w8 => "w8"
  mem := fun k => nomatch k
  regs := [⟨4, .x4⟩, ⟨8, .a8⟩, ⟨8, .b8⟩]
  wires := [⟨8, .w8⟩]
  mems := []
  outputs := []

private def toyCollidingNames : Names ToyR ToyW ToyM where
  module := "bad_dup"
  header := []
  reg := fun | .x4 => "x4" | .a8 => "dup" | .b8 => "b8"
  wire := fun | .w8 => "dup" -- collides with reg `a8`!
  mem := fun k => nomatch k
  regs := [⟨4, .x4⟩, ⟨8, .a8⟩, ⟨8, .b8⟩]
  wires := [⟨8, .w8⟩]
  mems := []
  outputs := []

private def toyMod : Module ToyR ToyW ToyM where
  wire := fun | .w8 => .lit 0x55#8
  depth := fun | .w8 => 0
  init := fun | .x4 => 0 | .a8 => 0xAA#8 | .b8 => 0
  next := fun | .x4 => .ref (.reg .x4) | .a8 => .ref (.wire .w8) | .b8 => .ref (.reg .b8)
  write := fun k => nomatch k

/-- Negative control (d1): using a reserved Verilog-2005 keyword (`"wire"`) as a register name breaks
    `validVerilogIdent` and causes `parseVerilogModule` to reject the emitted text (`= none`). -/
theorem neg_ctrl_keyword_ident_breaks_parse :
    validVerilogIdent "wire" = false ∧
    parseVerilogModule (toyMod.verilog toyBadKeywordNames []) = none := by
  refine ⟨by decide, ?_⟩
  unfold parseVerilogModule tokenizeString Module.verilog
  simp only [toyBadKeywordNames, toyMod, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.append_nil]
  have hTail : ∀ (a : String) (l : List String), l ≠ [] →
      (String.intercalate "\n" (a :: l)).toList = a.toList ++ '\n' :: (String.intercalate "\n" l).toList := by
    intro a l hl
    simpa [List.append_assoc] using intercalate_toList_cons "\n" a l hl
  rw [hTail _ _ (by simp), hTail _ _ (by simp), hTail _ _ (by simp), hTail _ _ (by simp)]
  have hPorts : (String.intercalate ",\n" ["    input  wire clk", "    input  wire rst"]).toList =
      (s!"    input  wire {range 1}clk").toList ++ ',' :: '\n' :: (s!"    input  wire {range 1}rst").toList := by
    decide
  rw [hPorts]
  simp only [List.append_assoc, List.cons_append]
  have hpref : ∀ rest,
      tokenize ((s!"module {"bad_kw"} (").toList ++ '\n' ::
        ((s!"    input  wire {range 1}clk").toList ++ ',' :: '\n' ::
        ((s!"    input  wire {range 1}rst").toList ++ '\n' ::
        ((");").toList ++ '\n' ::
        ((s!"    reg  {range 4}{"wire"};").toList ++ '\n' :: rest))))) =
      (tokenize rest).map
        ([.kw .kwModule, .ident "bad_kw", .lparen,
          .kw .kwInput, .kw .kwWire, .ident "clk", .comma,
          .kw .kwInput, .kw .kwWire, .ident "rst", .rparen, .semi,
          .kw .kwReg, .lbracket, .natLit 3, .colon, .natLit 0, .rbracket, .kw .kwWire, .semi] ++ ·) := by
    intro rest
    change tokenize ("module".toList ++ ' ' :: ("bad_kw".toList ++ ' ' :: '(' :: '\n' ::
      ((s!"    input  wire {range 1}clk").toList ++ ',' :: '\n' ::
      ((s!"    input  wire {range 1}rst").toList ++ '\n' :: ')' :: ';' :: '\n' ::
      ' ' :: ' ' :: ' ' :: ' ' :: ("reg".toList ++ ' ' :: ' ' ::
      ((range 4).toList ++ ("wire".toList ++ ';' :: '\n' :: rest))))))) = _
    rw [tokenize_kw_append "module" .kwModule rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
      tokenize_ws (c := ' ') rfl,
      tokenize_ident_append (s := "bad_kw") rfl _ (by simp [sepHead]),
      tokenize_ws (c := ' ') rfl, tokenize_lparen, tokenize_ws (c := '\n') rfl,
      tokenize_port_line_in 1 "clk" rfl _ (by simp [sepHead]),
      tokenize_comma, tokenize_ws (c := '\n') rfl,
      tokenize_port_line_in 1 "rst" rfl _ (by simp [sepHead]),
      tokenize_ws (c := '\n') rfl, tokenize_rparen, tokenize_semi, tokenize_ws (c := '\n') rfl,
      tokenize_spaces4,
      tokenize_kw_append "reg" .kwReg rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
      tokenize_ws (c := ' ') rfl, tokenize_ws (c := ' ') rfl,
      tokenize_range_append 4,
      tokenize_kw_append "wire" .kwWire rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
      tokenize_semi, tokenize_ws (c := '\n') rfl]
    cases tokenize rest <;> rfl
  rw [hpref]
  cases tokenize _ with
  | none => rfl
  | some rest =>
    simp only [Option.map_some, parseVModuleTokens, List.cons_append,
      List.nil_append, expectTok, expectIdent, beq_self_eq_true, ↓reduceIte, bind, Option.bind]
    have hlen : 2 ≤ (VTok.kw VKw.kwModule :: VTok.ident "bad_kw" :: VTok.lparen ::
        VTok.kw VKw.kwInput :: VTok.kw VKw.kwWire :: VTok.ident "clk" :: VTok.comma ::
        VTok.kw VKw.kwInput :: VTok.kw VKw.kwWire :: VTok.ident "rst" :: VTok.rparen :: VTok.semi ::
        VTok.kw VKw.kwReg :: VTok.lbracket :: VTok.natLit 3 :: VTok.colon :: VTok.natLit 0 ::
        VTok.rbracket :: VTok.kw VKw.kwWire :: VTok.semi :: rest).length + 1 := by simp
    generalize hf : (VTok.kw VKw.kwModule :: _).length + 1 = f at hlen ⊢
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
    simp [parsePortList, parsePortDecl, parseOptRange, expectIdent,
      parseRegAndMemDecls, bind, Option.bind]

/-- Negative control (d2): colliding register/wire names (`"dup"`) violate `NamesWf` (`¬ declaredNames.Nodup`)
    and cause signal-lookup shadowing where `mkVEnv` resolves `"dup"` to the register (`0xAA`) instead of
    the wire (`0x55`), diverging from `Hdl.Module.step`. -/
theorem neg_ctrl_colliding_ident_breaks_wf :
    ¬ NamesWf toyCollidingNames [] ∧
    (∃ vm, parseVerilogModule (toyMod.verilog toyCollidingNames []) = some vm ∧
      let st : State ToyR ToyM := { reg := fun | .x4 => 0 | .a8 => 0xAA#8 | .b8 => 0, mem := fun k => nomatch k }
      let vst : VState := { regs := fun | "x4" => some ⟨4, 0⟩ | "dup" => some ⟨8, 0xAA#8⟩ | "b8" => some ⟨8, 0⟩ | _ => none
                            mems := fun _ _ => none }
      (toyMod.step st).reg .a8 = 0x55#8 ∧
      (stepVModule vm false (fun _ => none) vst).bind (fun s => s.regs "dup") = some ⟨8, 0xAA#8⟩) := by
  constructor
  · intro hwf
    have hnd : (declaredNames toyCollidingNames []).Nodup := hwf.declsNodup
    have : ¬ (declaredNames toyCollidingNames []).Nodup := by decide
    exact this hnd
  · refine ⟨moduleToVModule toyMod toyCollidingNames [], ?_, by decide, by decide⟩
    unfold parseVerilogModule tokenizeString
    have htok : tokenize (toyMod.verilog toyCollidingNames []).toList =
        some (moduleTokens toyMod toyCollidingNames []) := by
      unfold Module.verilog
      simp only [toyCollidingNames, toyMod, Expr.verilog, Ref.verilog,
        Option.getD, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.append_nil, List.find?, Option.map_none]
      have hTail : ∀ (a b : String) (l : List String),
          (String.intercalate "\n" (a :: b :: l)).toList = a.toList ++ '\n' :: (String.intercalate "\n" (b :: l)).toList := by
        intro a b l
        simp [List.append_assoc]
      have hPorts : (String.intercalate ",\n" ["    input  wire clk", "    input  wire rst"]).toList =
          (s!"    input  wire {range 1}clk").toList ++ ',' :: '\n' :: (s!"    input  wire {range 1}rst").toList := by
        decide
      repeat rw [hTail]
      rw [String.intercalate_singleton, hPorts]
      simp only [String.toList_empty, List.nil_append, List.append_assoc, List.cons_append]
      have hmod : ∀ r, tokenize ((s!"module {"bad_dup"} (").toList ++ '\n' :: r) =
          (tokenize r).map ([.kw .kwModule, .ident "bad_dup", .lparen] ++ ·) := by
        intro r
        change tokenize ("module".toList ++ ' ' :: ("bad_dup".toList ++ ' ' :: '(' :: '\n' :: r)) = _
        rw [tokenize_kw_append "module" .kwModule rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
          tokenize_ws (c := ' ') rfl,
          tokenize_ident_append (s := "bad_dup") rfl _ (by simp [sepHead]),
          tokenize_ws (c := ' ') rfl, tokenize_lparen, tokenize_ws (c := '\n') rfl]
        cases tokenize r <;> rfl
      have hsemi : ∀ r, tokenize ((");").toList ++ '\n' :: r) = (tokenize r).map ([.rparen, .semi] ++ ·) := by
        intro r
        change tokenize (')' :: ';' :: '\n' :: r) = _
        rw [tokenize_rparen, tokenize_semi, tokenize_ws (c := '\n') rfl]
        cases tokenize r <;> rfl
      have hass : ∀ r, tokenize ((s!"    assign {"dup"} = {hexLit 8 (0x55#8).toNat};").toList ++ '\n' :: r) =
          (tokenize r).map ([.kw .kwAssign, .ident "dup", .eq, .sizedLit 8 0x55, .semi] ++ ·) := by
        intro r
        change tokenize (' ' :: ' ' :: ' ' :: ' ' :: ("assign".toList ++ ' ' :: ("dup".toList ++
          ' ' :: '=' :: ' ' :: ((hexLit 8 0x55).toList ++ ';' :: '\n' :: r)))) = _
        rw [tokenize_spaces4,
          tokenize_kw_append "assign" .kwAssign rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
          tokenize_ws (c := ' ') rfl,
          tokenize_ident_append (s := "dup") rfl _ (by simp [sepHead]),
          tokenize_ws (c := ' ') rfl,
          tokenize_eq_sp,
          tokenize_hexLit_append 8 (by omega) 0x55 (by omega) _ (by simp [sepHead]),
          tokenize_semi, tokenize_ws (c := '\n') rfl]
        cases tokenize r <;> rfl
      have halways : ∀ r, tokenize (("    always @(posedge clk) begin").toList ++ '\n' ::
          (("        if (rst) begin").toList ++ '\n' :: r)) =
          (tokenize r).map ([.kw .kwAlways, .at, .lparen, .kw .kwPosedge, .ident "clk", .rparen,
            .kw .kwBegin, .kw .kwIf, .lparen, .ident "rst", .rparen, .kw .kwBegin] ++ ·) := by
        intro r
        change tokenize (' ' :: ' ' :: ' ' :: ' ' :: ("always".toList ++ ' ' :: '@' :: '(' ::
          ("posedge".toList ++ ' ' :: ("clk".toList ++ ')' :: ' ' :: ("begin".toList ++ '\n' ::
          ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ("if".toList ++ ' ' :: '(' ::
          ("rst".toList ++ ')' :: ' ' :: ("begin".toList ++ '\n' :: r)))))))) = _
        rw [tokenize_spaces4,
          tokenize_kw_append "always" .kwAlways rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
          tokenize_ws (c := ' ') rfl, tokenize_at, tokenize_lparen,
          tokenize_kw_append "posedge" .kwPosedge rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
          tokenize_ws (c := ' ') rfl,
          tokenize_ident_append (s := "clk") rfl _ (by simp [sepHead]),
          tokenize_rparen, tokenize_ws (c := ' ') rfl,
          tokenize_kw_append "begin" .kwBegin rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
          tokenize_ws (c := '\n') rfl, tokenize_spaces8,
          tokenize_kw_append "if" .kwIf rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
          tokenize_ws (c := ' ') rfl, tokenize_lparen,
          tokenize_ident_append (s := "rst") rfl _ (by simp [sepHead]),
          tokenize_rparen, tokenize_ws (c := ' ') rfl,
          tokenize_kw_append "begin" .kwBegin rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
          tokenize_ws (c := '\n') rfl]
        cases tokenize r <;> rfl
      have helse : ∀ r, tokenize (("        end else begin").toList ++ '\n' :: r) =
          (tokenize r).map ([.kw .kwEnd, .kw .kwElse, .kw .kwBegin] ++ ·) := by
        intro r
        change tokenize (' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' ::
          ("end".toList ++ ' ' :: ("else".toList ++ ' ' :: ("begin".toList ++ '\n' :: r)))) = _
        rw [tokenize_spaces8,
          tokenize_kw_append "end" .kwEnd rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
          tokenize_ws (c := ' ') rfl,
          tokenize_kw_append "else" .kwElse rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
          tokenize_ws (c := ' ') rfl,
          tokenize_kw_append "begin" .kwBegin rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
          tokenize_ws (c := '\n') rfl]
        cases tokenize r <;> rfl
      have hend : tokenize (("        end").toList ++ '\n' :: (("    end").toList ++ '\n' ::
          (("endmodule").toList ++ ['\n']))) =
          some [.kw .kwEnd, .kw .kwEnd, .kw .kwEndmodule] := by
        change tokenize (' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' :: ' ' ::
          ("end".toList ++ '\n' :: ' ' :: ' ' :: ' ' :: ' ' :: ("end".toList ++ '\n' ::
          ("endmodule".toList ++ ['\n'])))) = _
        rw [tokenize_spaces8,
          tokenize_kw_append "end" .kwEnd rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
          tokenize_ws (c := '\n') rfl, tokenize_spaces4,
          tokenize_kw_append "end" .kwEnd rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
          tokenize_ws (c := '\n') rfl,
          tokenize_kw_append "endmodule" .kwEndmodule rfl ⟨rfl, rfl⟩ _ (by simp [sepHead]),
          tokenize_ws (c := '\n') rfl, tokenize_nil]
        rfl
      rw [hmod,
        tokenize_port_line_in 1 "clk" rfl _ (by simp [sepHead]),
        tokenize_comma, tokenize_ws (c := '\n') rfl,
        tokenize_port_line_in 1 "rst" rfl _ (by simp [sepHead]),
        tokenize_ws (c := '\n') rfl, hsemi,
        tokenize_reg_line 4 "x4" rfl _ (by simp [sepHead]), tokenize_ws (c := '\n') rfl,
        tokenize_reg_line 8 "dup" rfl _ (by simp [sepHead]), tokenize_ws (c := '\n') rfl,
        tokenize_reg_line 8 "b8" rfl _ (by simp [sepHead]), tokenize_ws (c := '\n') rfl,
        tokenize_wire_line 8 "dup" rfl _ (by simp [sepHead]),
        tokenize_ws (c := '\n') rfl, tokenize_ws (c := '\n') rfl,
        hass,
        tokenize_ws (c := '\n') rfl, tokenize_ws (c := '\n') rfl,
        halways,
        tokenize_reset_line "x4" rfl 4 (by omega) (0 : BitVec 4).toNat (by decide), tokenize_ws (c := '\n') rfl,
        tokenize_reset_line "dup" rfl 8 (by omega) (0xAA#8).toNat (by decide), tokenize_ws (c := '\n') rfl,
        tokenize_reset_line "b8" rfl 8 (by omega) (0 : BitVec 8).toNat (by decide), tokenize_ws (c := '\n') rfl,
        helse,
        tokenize_next_line_ident "x4" "x4" rfl rfl, tokenize_ws (c := '\n') rfl,
        tokenize_next_line_ident "dup" "dup" rfl rfl, tokenize_ws (c := '\n') rfl,
        tokenize_next_line_ident "b8" "b8" rfl rfl, tokenize_ws (c := '\n') rfl,
        hend]
      rfl
    rw [htok]
    have hmt : moduleTokens toyMod toyCollidingNames [] =
        [.kw .kwModule, .ident "bad_dup", .lparen,
         .kw .kwInput, .kw .kwWire, .ident "clk", .comma,
         .kw .kwInput, .kw .kwWire, .ident "rst", .rparen, .semi,
         .kw .kwReg, .lbracket, .natLit 3, .colon, .natLit 0, .rbracket, .ident "x4", .semi,
         .kw .kwReg, .lbracket, .natLit 7, .colon, .natLit 0, .rbracket, .ident "dup", .semi,
         .kw .kwReg, .lbracket, .natLit 7, .colon, .natLit 0, .rbracket, .ident "b8", .semi,
         .kw .kwWire, .lbracket, .natLit 7, .colon, .natLit 0, .rbracket, .ident "dup", .semi,
         .kw .kwAssign, .ident "dup", .eq, .sizedLit 8 0x55, .semi,
         .kw .kwAlways, .at, .lparen, .kw .kwPosedge, .ident "clk", .rparen, .kw .kwBegin,
         .kw .kwIf, .lparen, .ident "rst", .rparen, .kw .kwBegin,
         .ident "x4", .ltEq, .sizedLit 4 0, .semi,
         .ident "dup", .ltEq, .sizedLit 8 0xAA, .semi,
         .ident "b8", .ltEq, .sizedLit 8 0, .semi,
         .kw .kwEnd, .kw .kwElse, .kw .kwBegin,
         .ident "x4", .ltEq, .ident "x4", .semi,
         .ident "dup", .ltEq, .ident "dup", .semi,
         .ident "b8", .ltEq, .ident "b8", .semi,
         .kw .kwEnd, .kw .kwEnd, .kw .kwEndmodule] := rfl
    rw [hmt]
    have hlit85 : ∀ r, notInfixTok r → parseVExprTokens (.sizedLit 8 0x55 :: r) = some (.sizedLit 8 0x55, r) :=
      fun r hr => parseVExprTokens_exprTokens toyCollidingNames (.lit 0x55#8) r hr
    have hlit40 : ∀ r, notInfixTok r → parseVExprTokens (.sizedLit 4 0 :: r) = some (.sizedLit 4 0, r) :=
      fun r hr => parseVExprTokens_exprTokens toyCollidingNames (.lit 0#4) r hr
    have hlitAA : ∀ r, notInfixTok r → parseVExprTokens (.sizedLit 8 0xAA :: r) = some (.sizedLit 8 0xAA, r) :=
      fun r hr => parseVExprTokens_exprTokens toyCollidingNames (.lit 0xAA#8) r hr
    have hlit80 : ∀ r, notInfixTok r → parseVExprTokens (.sizedLit 8 0 :: r) = some (.sizedLit 8 0, r) :=
      fun r hr => parseVExprTokens_exprTokens toyCollidingNames (.lit 0#8) r hr
    have hidx4 : ∀ r, notInfixTok r → parseVExprTokens (.ident "x4" :: r) = some (.ident "x4", r) :=
      fun r hr => parseVExprTokens_exprTokens toyCollidingNames (.ref (.reg .x4)) r hr
    have hiddup : ∀ r, notInfixTok r → parseVExprTokens (.ident "dup" :: r) = some (.ident "dup", r) :=
      fun r hr => parseVExprTokens_exprTokens toyCollidingNames (.ref (.reg .a8)) r hr
    have hidb8 : ∀ r, notInfixTok r → parseVExprTokens (.ident "b8" :: r) = some (.ident "b8", r) :=
      fun r hr => parseVExprTokens_exprTokens toyCollidingNames (.ref (.reg .b8)) r hr
    have h3 : (3 > 0) = True := by decide
    have h7 : (7 > 0) = True := by decide
    simp only [parseVModuleTokens, List.length,
      expectTok, expectIdent, parsePortList, parsePortDecl, parseOptRange, parseRegAndMemDecls,
      parseWireDecls, parseAssigns, parseRegUpdates, parseMemWrites,
      bind, Option.bind, beq_self_eq_true, ↓reduceIte, List.isEmpty, h3, h7,
      hlit85 _ (notInfix_semi _), hlit40 _ (notInfix_semi _), hlitAA _ (notInfix_semi _),
      hlit80 _ (notInfix_semi _), hidx4 _ (notInfix_semi _), hiddup _ (notInfix_semi _),
      hidb8 _ (notInfix_semi _)]
    rfl

end NegativeControls

end PhysProofSoC.VerilogPrinterSound
