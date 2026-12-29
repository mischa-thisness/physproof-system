import PhysProofISA.Bits

/-!
# PhysProofSoC.Hdl — a small hardware language whose widths are types

A module of this language has registers, wires and memories. Each of the three is a family of names that Lean indexes
by width, so an expression with a wrong width does not type-check, and there is no "undeclared signal".

* **Meaning.** `Module.step` is one clock cycle, a function on states. A wire means what its defining expression
  evaluates to (`Module.settle_eq`). That needs a design without combinational loops, which `Module.Acyclic` states and
  each design proves.
* **Printing.** `Module.verilog` prints Verilog-2005. In every printed expression the operands of an operator have the
  width of its context, because the types say so. Verilog's rule that widens operands to the context therefore never
  changes a value. This differs from `PhysProofSoC.RtlIr`, which computes in 128 bits.

Soundness of `Module.verilog` against our Lean model of the IEEE 1364-2005 subset is proved in
`PhysProofSoC.VerilogPrinterSound` and instantiated on all three `Core64*` cores in `PhysProofSoC.Core64PrinterSound`
(about the emitted Lean strings). `silicon/scripts/core_lockstep.py` checks that the committed `.v` file matches the
emitter and compares it with the ISA model under Verilator.
-/

namespace PhysProofSoC.Hdl

variable {R W : Nat → Type} {M : Nat → Nat → Type}

/-- A signal: a register or a wire. -/
inductive Ref (R W : Nat → Type) (w : Nat) where
  | reg (r : R w)
  | wire (x : W w)

/-- Expressions of width `w`. A part of a signal can be selected, and a signal can be extended, but not an
    expression: Verilog has no syntax for the former. -/
inductive Expr (R W : Nat → Type) (M : Nat → Nat → Type) : Nat → Type where
  | ref  {w} (x : Ref R W w) : Expr R W M w
  | lit  {w} (c : BitVec w) : Expr R W M w
  | not  {w} (x : Expr R W M w) : Expr R W M w
  | and  {w} (x y : Expr R W M w) : Expr R W M w
  | or   {w} (x y : Expr R W M w) : Expr R W M w
  | xor  {w} (x y : Expr R W M w) : Expr R W M w
  | add  {w} (x y : Expr R W M w) : Expr R W M w
  | sub  {w} (x y : Expr R W M w) : Expr R W M w
  | eq   {w} (x y : Expr R W M w) : Expr R W M 1
  | ult  {w} (x y : Expr R W M w) : Expr R W M 1
  | slt  {w} (x y : Expr R W M w) : Expr R W M 1
  | shl  {w v} (x : Expr R W M w) (k : Expr R W M v) : Expr R W M w
  | lshr {w v} (x : Expr R W M w) (k : Expr R W M v) : Expr R W M w
  | ashr {w v} (x : Expr R W M w) (k : Expr R W M v) : Expr R W M w
  | mux  {w} (c : Expr R W M 1) (t f : Expr R W M w) : Expr R W M w
  | bits {w} (x : Ref R W w) (lo n : Nat) : Expr R W M n
  | cat  {v w} (hi : Expr R W M v) (lo : Expr R W M w) : Expr R W M (v + w)
  | zext {w} (x : Ref R W w) (v : Nat) : Expr R W M v
  | sext {w} (x : Ref R W w) (v : Nat) : Expr R W M v
  | read {a d} (m : M a d) (addr : Expr R W M a) : Expr R W M d

variable {w : Nat}

/-- Contents of all registers and memories. -/
structure State (R : Nat → Type) (M : Nat → Nat → Type) where
  reg : ∀ {w}, R w → BitVec w
  mem : ∀ {a d}, M a d → BitVec a → BitVec d

/-- Values of all wires. -/
abbrev Wires (W : Nat → Type) := ∀ {w}, W w → BitVec w

def Ref.val (st : State R M) (ws : Wires W) : Ref R W w → BitVec w
  | .reg r  => st.reg r
  | .wire x => ws x

/-- Value of an expression in a state, for given values of the wires. -/
def Expr.eval (st : State R M) (ws : Wires W) : {w : Nat} → Expr R W M w → BitVec w
  | _, .ref x      => x.val st ws
  | _, .lit c      => c
  | _, .not x      => ~~~ x.eval st ws
  | _, .and x y    => x.eval st ws &&& y.eval st ws
  | _, .or x y     => x.eval st ws ||| y.eval st ws
  | _, .xor x y    => x.eval st ws ^^^ y.eval st ws
  | _, .add x y    => x.eval st ws + y.eval st ws
  | _, .sub x y    => x.eval st ws - y.eval st ws
  | _, .eq x y     => BitVec.ofBool (x.eval st ws == y.eval st ws)
  | _, .ult x y    => BitVec.ofBool (BitVec.ult (x.eval st ws) (y.eval st ws))
  | _, .slt x y    => BitVec.ofBool (BitVec.slt (x.eval st ws) (y.eval st ws))
  | _, .shl x k    => x.eval st ws <<< (k.eval st ws).toNat
  | _, .lshr x k   => x.eval st ws >>> (k.eval st ws).toNat
  | _, .ashr x k   => (x.eval st ws).sshiftRight (k.eval st ws).toNat
  | _, .mux c t f  => if c.eval st ws = 1#1 then t.eval st ws else f.eval st ws
  | _, .bits x lo n => (x.val st ws).extractLsb' lo n
  | _, .cat hi lo  => hi.eval st ws ++ lo.eval st ws
  | _, .zext x v   => (x.val st ws).zeroExtend v
  | _, .sext x v   => (x.val st ws).signExtend v
  | _, .read m k   => st.mem m (k.eval st ws)

/-- The write port of a memory: at the clock edge, `data` goes to `addr` if `en` is 1. -/
structure WritePort (R W : Nat → Type) (M : Nat → Nat → Type) (a d : Nat) where
  en   : Expr R W M 1
  addr : Expr R W M a
  data : Expr R W M d

/-- A synchronous module with one clock. `depth` numbers the wires so that each one uses only wires with a smaller
    number; see `Acyclic`. -/
structure Module (R W : Nat → Type) (M : Nat → Nat → Type) where
  wire  : ∀ {w}, W w → Expr R W M w
  depth : ∀ {w}, W w → Nat
  init  : ∀ {w}, R w → BitVec w
  next  : ∀ {w}, R w → Expr R W M w
  write : ∀ {a d}, M a d → WritePort R W M a d

def Ref.belowDepth (depth : ∀ {w}, W w → Nat) (k : Nat) : Ref R W w → Bool
  | .reg _  => true
  | .wire x => decide (depth x < k)

/-- Every wire in the expression has a depth smaller than `k`. -/
def Expr.belowDepth (depth : ∀ {w}, W w → Nat) (k : Nat) : {w : Nat} → Expr R W M w → Bool
  | _, .ref x      => x.belowDepth depth k
  | _, .lit _      => true
  | _, .not x      => x.belowDepth depth k
  | _, .and x y | _, .or x y | _, .xor x y | _, .add x y | _, .sub x y
  | _, .eq x y | _, .ult x y | _, .slt x y
  | _, .shl x y | _, .lshr x y | _, .ashr x y
  | _, .cat x y    => x.belowDepth depth k && y.belowDepth depth k
  | _, .mux c t f  => c.belowDepth depth k && t.belowDepth depth k && f.belowDepth depth k
  | _, .bits x _ _ | _, .zext x _ | _, .sext x _ => x.belowDepth depth k
  | _, .read _ x   => x.belowDepth depth k

theorem Ref.val_congr {depth : ∀ {w}, W w → Nat} {k : Nat} {st : State R M} {ws ws' : Wires W}
    (h : ∀ {w} (x : W w), depth x < k → ws x = ws' x) (r : Ref R W w) (hr : r.belowDepth depth k = true) :
    r.val st ws = r.val st ws' := by
  cases r with
  | reg r => rfl
  | wire x => exact h x (of_decide_eq_true hr)

/-- An expression that uses only wires below `k` has the same value for two assignments that agree there. -/
theorem Expr.eval_congr {depth : ∀ {w}, W w → Nat} {k : Nat} {st : State R M} {ws ws' : Wires W}
    (h : ∀ {w} (x : W w), depth x < k → ws x = ws' x) (e : Expr R W M w) (he : e.belowDepth depth k = true) :
    e.eval st ws = e.eval st ws' := by
  induction e with
  | ref x => exact Ref.val_congr h x he
  | lit c => rfl
  | not x ih => simp only [eval, ih he]
  | and x y ihx ihy | or x y ihx ihy | xor x y ihx ihy | add x y ihx ihy | sub x y ihx ihy
  | eq x y ihx ihy | ult x y ihx ihy | slt x y ihx ihy
  | shl x y ihx ihy | lshr x y ihx ihy | ashr x y ihx ihy
  | cat x y ihx ihy =>
    have hb := (Bool.and_eq_true _ _).mp he
    simp only [eval, ihx hb.1, ihy hb.2]
  | mux c t f ihc iht ihf =>
    have hb := (Bool.and_eq_true _ _).mp he
    have hc := (Bool.and_eq_true _ _).mp hb.1
    simp only [eval, ihc hc.1, iht hc.2, ihf hb.2]
  | bits x _ _ | zext x _ | sext x _ => simp only [eval, Ref.val_congr h x he]
  | read m x ih => simp only [eval, ih he]

namespace Module

variable (m : Module R W M)

/-- No combinational loop: every wire uses only wires with a smaller depth. -/
def Acyclic : Prop := ∀ {w} (x : W w), (m.wire x).belowDepth m.depth (m.depth x) = true

/-- Values of the wires after `k` rounds of evaluation that start from 0. -/
def rounds (st : State R M) : Nat → {w : Nat} → W w → BitVec w
  | 0,     _, _ => 0
  | k + 1, _, x => (m.wire x).eval st (rounds st k)

/-- The value that a wire settles to. -/
def settle (st : State R M) {w : Nat} (x : W w) : BitVec w := m.rounds st (m.depth x + 1) x

theorem rounds_stable (h : m.Acyclic) (st : State R M) :
    ∀ (j k : Nat) {w : Nat} (x : W w), m.depth x < j → m.depth x < k → m.rounds st j x = m.rounds st k x
  | 0, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | _, 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | j + 1, k + 1, _, x, hj, hk =>
    Expr.eval_congr (fun y hy => rounds_stable h st j k y
      (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hj)) (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hk))) _ (h x)

/-- A settled wire has the value of its defining expression, which is what `assign` means. -/
theorem settle_eq (h : m.Acyclic) (st : State R M) {w : Nat} (x : W w) :
    m.settle st x = (m.wire x).eval st (m.settle st) :=
  Expr.eval_congr (fun y hy => m.rounds_stable h st _ _ y hy (Nat.lt_succ_self _)) _ (h x)

/-- The settled values are the only ones that satisfy all assignments. So nothing depends on the order in which a
    simulator evaluates them. -/
theorem settle_unique (h : m.Acyclic) (st : State R M) (ws : Wires W)
    (hws : ∀ {w} (x : W w), ws x = (m.wire x).eval st ws) {w : Nat} (x : W w) : ws x = m.settle st x := by
  have key : ∀ (k : Nat) {w : Nat} (x : W w), m.depth x < k → ws x = m.settle st x := by
    intro k
    induction k with
    | zero => intro _ _ hx; exact absurd hx (Nat.not_lt_zero _)
    | succ k ih =>
      intro _ x hx
      rw [hws x, m.settle_eq h st x]
      exact Expr.eval_congr (fun y hy => ih y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hx))) _ (h x)
  exact key _ x (Nat.lt_succ_self _)

/-- One clock cycle. -/
def step (st : State R M) : State R M where
  reg r := (m.next r).eval st (m.settle st)
  mem k addr :=
    if (m.write k).en.eval st (m.settle st) = 1#1 ∧ addr = (m.write k).addr.eval st (m.settle st)
    then (m.write k).data.eval st (m.settle st) else st.mem k addr

/-- `n` clock cycles. -/
def run : Nat → State R M → State R M
  | 0,     st => st
  | n + 1, st => run n (m.step st)

end Module

/-! ### Verilog-2005 -/

/-- Names for the printer, and lists of all signals. -/
structure Names (R W : Nat → Type) (M : Nat → Nat → Type) where
  module  : String
  header  : List String
  reg     : ∀ {w}, R w → String
  wire    : ∀ {w}, W w → String
  mem     : ∀ {a d}, M a d → String
  regs    : List (Σ w, R w)
  wires   : List (Σ w, W w)
  mems    : List (Σ a, Σ d, M a d)
  /-- Signals that leave the module, with the name of the port. -/
  outputs : List (String × Σ w, Ref R W w)

def hexDigits : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | k + 1, v, acc => hexDigits k (v / 16) (Nat.digitChar (v % 16) :: acc)

def hexLit (w v : Nat) : String := s!"{w}'h{String.ofList (hexDigits ((w + 3) / 4) v [])}"

def range (w : Nat) : String := if w = 1 then "" else s!"[{w - 1}:0] "

variable (N : Names R W M)

def Ref.verilog : Ref R W w → String
  | .reg r  => N.reg r
  | .wire x => N.wire x

/-- `>>>` and `<` are signed only if both operands are, and the context can take that away. `$signed` and
    `$unsigned` evaluate their argument by itself, so the context has no say. -/
def Expr.verilog : {w : Nat} → Expr R W M w → String
  | _, .ref x      => x.verilog N
  | w, .lit c      => hexLit w c.toNat
  | _, .not x      => s!"(~{x.verilog})"
  | _, .and x y    => s!"({x.verilog} & {y.verilog})"
  | _, .or x y     => s!"({x.verilog} | {y.verilog})"
  | _, .xor x y    => s!"({x.verilog} ^ {y.verilog})"
  | _, .add x y    => s!"({x.verilog} + {y.verilog})"
  | _, .sub x y    => s!"({x.verilog} - {y.verilog})"
  | _, .eq x y     => s!"({x.verilog} == {y.verilog})"
  | _, .ult x y    => s!"({x.verilog} < {y.verilog})"
  | _, .slt x y    => s!"($signed({x.verilog}) < $signed({y.verilog}))"
  | _, .shl x k    => s!"({x.verilog} << {k.verilog})"
  | _, .lshr x k   => s!"({x.verilog} >> {k.verilog})"
  | _, .ashr x k   => s!"$unsigned($signed({x.verilog}) >>> {k.verilog})"
  | _, .mux c t f  => s!"({c.verilog} ? {t.verilog} : {f.verilog})"
  | _, .bits x lo n => if n = 1 then s!"{x.verilog N}[{lo}]" else s!"{x.verilog N}[{lo + n - 1}:{lo}]"
  | _, .cat hi lo  => s!"\{{hi.verilog}, {lo.verilog}}"
  | v, .zext (w := w) x _ => s!"\{{v - w}'d0, {x.verilog N}}"
  | v, .sext (w := w) x _ => s!"\{\{{v - w}\{{x.verilog N}[{w - 1}]}}, {x.verilog N}}"
  | _, .read k x   => s!"{N.mem k}[{x.verilog}]"

/-- The forms that Verilog cannot express or gives another meaning: a part outside the signal, an extension that does
    not extend, and a selection from a signal of one bit. -/
def Expr.printable : {w : Nat} → Expr R W M w → Bool
  | w, .ref _ | w, .lit _ => decide (0 < w)
  | _, .not x      => x.printable
  | _, .and x y | _, .or x y | _, .xor x y | _, .add x y | _, .sub x y
  | _, .eq x y | _, .ult x y | _, .slt x y
  | _, .shl x y | _, .lshr x y | _, .ashr x y
  | _, .cat x y    => x.printable && y.printable
  | _, .mux c t f  => c.printable && t.printable && f.printable
  | _, .bits (w := w) _ lo n => decide (1 < w ∧ 0 < n ∧ lo + n ≤ w)
  | v, .zext (w := w) _ _ => decide (0 < w ∧ w < v)
  | v, .sext (w := w) _ _ => decide (1 < w ∧ w < v)
  | _, .read _ x   => x.printable

/-- The module as text. `inputs` are the registers that get their next value from outside, each with the name of its port. Their
    expression in `m.next` is not printed. -/
def Module.verilog (m : Module R W M) (inputs : List (String × Σ w, R w) := []) : String :=
  let port (r : String) : Option String := (inputs.find? fun (_, ⟨_, i⟩) => N.reg i == r).map (·.1)
  let ports := inputs.map (fun (name, ⟨w, _⟩) => s!"    input  wire {range w}{name}") ++
    N.outputs.map fun (name, ⟨w, _⟩) => s!"    output wire {range w}{name}"
  let regs  := N.regs.map fun ⟨w, r⟩ => s!"    reg  {range w}{N.reg r};"
  let mems  := N.mems.map fun ⟨a, d, k⟩ => s!"    reg  {range d}{N.mem k} [0:{2 ^ a - 1}];"
  let wires := N.wires.map fun ⟨w, x⟩ => s!"    wire {range w}{N.wire x};"
  let assigns := N.wires.map fun ⟨_, x⟩ => s!"    assign {N.wire x} = {(m.wire x).verilog N};"
  let outs  := N.outputs.map fun (name, ⟨_, x⟩) => s!"    assign {name} = {x.verilog N};"
  let reset := N.regs.map fun ⟨w, r⟩ => s!"            {N.reg r} <= {hexLit w (m.init r).toNat};"
  let next  := N.regs.map fun ⟨_, r⟩ => s!"            {N.reg r} <= {(port (N.reg r)).getD ((m.next r).verilog N)};"
  let write := N.mems.map fun ⟨_, _, k⟩ =>
    let p := m.write k
    s!"    always @(posedge clk) if (!rst && {p.en.verilog N}) {N.mem k}[{p.addr.verilog N}] <= {p.data.verilog N};"
  String.intercalate "\n" <|
    N.header.map (s!"// {·}") ++
    [s!"module {N.module} ("] ++
    [String.intercalate ",\n" (["    input  wire clk", "    input  wire rst"] ++ ports)] ++ [");"] ++
    regs ++ mems ++ wires ++ [""] ++ assigns ++ [""] ++ outs ++
    ["", "    always @(posedge clk) begin", "        if (rst) begin"] ++
    reset ++ ["        end else begin"] ++ next ++ ["        end", "    end"] ++ write ++ ["endmodule", ""]

end PhysProofSoC.Hdl
