import PhysProofSoC.Core64Irq
import PhysProofISA.Stage3Clint

/-!
# PhysProofSoC.Core64Clint — the processor with a timer that programs can set

`coreClint` is the processor `coreIrq` of `PhysProofSoC.Core64Irq` with the registers `msip`, `mtimecmp` and `mtime` in the memory
map (`PhysProofISA.Stage3Clint`). `coreIrq` is in it with all its expressions (`lift`), in which the wire `lines` takes the place of
the input for the interrupt lines.

* `tick` counts clock cycles from the reset on, and `mtime` is `tick` plus `offset`. `tickHeld` is `tick` in the first cycle of
  the instruction in execution, so an instruction sees one value of `mtime`.
* The wire `dev` says that the load or store in the phase `exec` reaches a register of the timer, with an address that is translated and
  that PMP allows. `coreIrq` would go to the phase `trap` with an access fault, because there is no memory. Here the instruction ends in
  this cycle instead: it writes `rd` or the register, and `pc` goes on.
* The external line is the input that is left (`ext`).

`PhysProofSoC.Core64ClintCorrect` proves that this circuit runs every program as the model does. `clint_trace`
(`PhysProofSoC.ClintTrace`) runs both on small programs, which is a test.
-/

namespace PhysProofSoC.Hdl

variable {R W R' W' : Nat → Type} {M : Nat → Nat → Type}

/-- The same expression with other signals in the places of the registers and wires. -/
def Expr.subst (f : ∀ {w}, Ref R W w → Ref R' W' w) : {w : Nat} → Expr R W M w → Expr R' W' M w
  | _, .ref x       => .ref (f x)
  | _, .lit c       => .lit c
  | _, .not x       => .not (x.subst f)
  | _, .and x y     => .and (x.subst f) (y.subst f)
  | _, .or x y      => .or (x.subst f) (y.subst f)
  | _, .xor x y     => .xor (x.subst f) (y.subst f)
  | _, .add x y     => .add (x.subst f) (y.subst f)
  | _, .sub x y     => .sub (x.subst f) (y.subst f)
  | _, .eq x y      => .eq (x.subst f) (y.subst f)
  | _, .ult x y     => .ult (x.subst f) (y.subst f)
  | _, .slt x y     => .slt (x.subst f) (y.subst f)
  | _, .shl x k     => .shl (x.subst f) (k.subst f)
  | _, .lshr x k    => .lshr (x.subst f) (k.subst f)
  | _, .ashr x k    => .ashr (x.subst f) (k.subst f)
  | _, .mux c x y   => .mux (c.subst f) (x.subst f) (y.subst f)
  | _, .bits x lo n => .bits (f x) lo n
  | _, .cat x y     => .cat (x.subst f) (y.subst f)
  | _, .zext x v    => .zext (f x) v
  | _, .sext x v    => .sext (f x) v
  | _, .read m k    => .read m (k.subst f)

/-- The value of an expression after a substitution is its value in a state that gives the signals the values of their
    substitutes. -/
theorem Expr.eval_subst (f : ∀ {w}, Ref R W w → Ref R' W' w) {st : State R M} {ws : Wires W} {st' : State R' M} {ws' : Wires W'}
    (h : ∀ {w} (x : Ref R W w), (f x).val st' ws' = x.val st ws)
    (hm : ∀ {a d} (m : M a d), st'.mem m = st.mem m) {w : Nat} (e : Expr R W M w) :
    (e.subst f).eval st' ws' = e.eval st ws := by
  induction e <;> simp_all [subst, eval]

end PhysProofSoC.Hdl

namespace PhysProofSoC.Core64Clint

open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R W M Csr)
open PhysProofSoC.Core64Irq (RI WI EI coreIrq)
open PhysProofISA.Rv64 PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq PhysProofISA.Stage3Clint

/-- Registers. `irq .lines` is not used: the wire `lines` takes its place. -/
inductive RC : Nat → Type where
  | irq {w : Nat} (r : RI w) : RC w
  /-- The external interrupt line. An input. -/
  | ext : RC 1
  /-- Clock cycles since the reset. -/
  | tick : RC 64
  /-- `tick` in the first cycle of the instruction in execution. -/
  | tickHeld : RC 64
  | msip : RC 1
  | mtimecmp : RC 64
  /-- `mtime` minus `tick`. -/
  | offset : RC 64

/-- Wires. -/
inductive WC : Nat → Type where
  | irq {w : Nat} (x : WI w) : WC w
  | mtime : WC 64
  | mtip  : WC 1
  /-- The interrupt lines: external, timer, software. -/
  | lines : WC 3
  /-- The access in the phase `exec` is aligned, has four or eight bytes, and its address is that of the register. -/
  | atMsip : WC 1
  | atCmp  : WC 1
  | atTime : WC 1
  /-- This cycle is an access to the timer. -/
  | dev    : WC 1
  /-- The register that the access names, as the instruction sees it. -/
  | old    : WC 64
  /-- The word for an access of four bytes. -/
  | word   : WC 32
  /-- What a load gives. -/
  | loaded : WC 64
  /-- The register after a store. -/
  | new    : WC 64
  /-- This cycle is a store to the timer. -/
  | put    : WC 1

abbrev EC := Expr RC WC M

/-- A signal of `coreIrq` in this circuit. -/
def place : {w : Nat} → Ref RI WI w → Ref RC WC w
  | _, .reg .lines => .wire .lines
  | _, .reg r      => .reg (.irq r)
  | _, .wire x     => .wire (.irq x)

/-- An expression of `coreIrq` in this circuit. -/
abbrev lift {w : Nat} (e : EI w) : EC w := e.subst place

abbrev ci {w : Nat} (x : W w) : Ref RC WC w := .wire (.irq (.core x))
abbrev cr {w : Nat} (r : R w) : Ref RC WC w := .reg (.irq (.core r))
abbrev wi {w : Nat} (x : WC w) : Ref RC WC w := .wire x
abbrev re {w : Nat} (r : RC w) : Ref RC WC w := .reg r

/-- The access is in the doubleword at `a`. -/
def inDword (a : BitVec 64) : EC 1 := .eq (.bits (ci .addr) 3 61) (.lit (a.extractLsb' 3 61))

/-- The access is aligned and has four or eight bytes. -/
def wide : EC 1 := .and (.ref (ci .aligned)) (.bits (ci .size) 1 1)

/-- Definition of each wire. -/
def wire : {w : Nat} → WC w → EC w
  | _, .irq x  => lift (Core64Irq.wire x)
  | _, .mtime  => .add (.ref (re .tick)) (.ref (re .offset))
  | _, .mtip   => .not (.ult (w := 64) (.ref (wi .mtime)) (.ref (re .mtimecmp)))
  | _, .lines  => ((Expr.ref (re .ext)).cat (.ref (wi .mtip))).cat (.ref (re .msip))
  | _, .atMsip => .and (.eq (.ref (ci .addr)) (.lit MSIP_ADDR)) (.eq (.ref (ci .size)) (.lit 3#3))
  | _, .atCmp  => .and (inDword MTIMECMP_ADDR) wide
  | _, .atTime => .and (inDword MTIME_ADDR) wide
  | _, .dev    => .and (.and (.ref (ci .inExec)) (.or (.ref (ci .isLoad)) (.ref (ci .isStore))))
      (.and (.ref (ci .permitted)) (.or (.ref (wi .atMsip)) (.or (.ref (wi .atCmp)) (.ref (wi .atTime)))))
  | _, .old    => .mux (.ref (wi .atMsip)) (.zext (re .msip) 64) <| .mux (.ref (wi .atCmp)) (.ref (re .mtimecmp))
      (.add (.ref (re .tickHeld)) (.ref (re .offset)))
  | _, .word   => .mux (.bits (ci .addr) 2 1) (.bits (wi .old) 32 32) (.bits (wi .old) 0 32)
  -- Bit 2 of `size` says that the access has eight bytes, bit 2 of `f3` that a load has no sign.
  | _, .loaded => .mux (.bits (ci .size) 2 1) (.ref (wi .old)) <|
      .mux (.bits (ci .f3) 2 1) (.zext (wi .word) 64) (.sext (wi .word) 64)
  | _, .new    => .mux (.bits (ci .size) 2 1) (.ref (cr .b)) <|
      .mux (.bits (ci .addr) 2 1) (.cat (v := 32) (w := 32) (.bits (cr .b) 0 32) (.bits (wi .old) 0 32))
        (.cat (v := 32) (w := 32) (.bits (wi .old) 32 32) (.bits (cr .b) 0 32))
  | _, .put    => .and (.ref (wi .dev)) (.ref (ci .isStore))

/-- Order in which the wires can be computed. -/
def depth : {w : Nat} → WC w → Nat
  | _, .irq x => Core64Irq.depth x + 3
  | _, .mtime => 0
  | _, .mtip  => 1
  | _, .lines => 2
  | _, .atMsip | _, .atCmp | _, .atTime => 19
  | _, .dev | _, .old => 20
  | _, .word | _, .put => 21
  | _, .loaded | _, .new => 22

/-- Next value of each register. -/
def next : {w : Nat} → RC w → EC w
  | _, .irq (.core .phase) => .mux (.ref (wi .dev)) (.lit Core64.Phase.fetch) (lift (Core64Irq.next (.core .phase)))
  | _, .irq (.core .pc) => .mux (.ref (wi .dev)) (.ref (ci .pc4)) (lift (Core64Irq.next (.core .pc)))
  | _, .irq r => lift (Core64Irq.next r)
  | _, .ext => .ref (re .ext)
  | _, .tick => .add (.ref (re .tick)) (.lit 1#64)
  | _, .tickHeld => .mux (.ref (ci .begins)) (.ref (re .tick)) (.ref (re .tickHeld))
  | _, .msip => .mux (.and (.ref (wi .put)) (.ref (wi .atMsip))) (.bits (cr .b) 0 1) (.ref (re .msip))
  | _, .mtimecmp => .mux (.and (.ref (wi .put)) (.ref (wi .atCmp))) (.ref (wi .new)) (.ref (re .mtimecmp))
  | _, .offset => .mux (.and (.ref (wi .put)) (.ref (wi .atTime))) (.sub (.ref (wi .new)) (.ref (re .tickHeld))) (.ref (re .offset))

/-- Write ports of the memories. -/
def write : {a d : Nat} → M a d → WritePort RC WC M a d
  | _, _, .regs =>
    { en := .or (lift (Core64Irq.write .regs).en)
        (.and (.and (.ref (wi .dev)) (.ref (ci .isLoad))) (.not (.eq (.ref (ci .rd)) (.lit 0#5))))
      addr := lift (Core64Irq.write .regs).addr
      data := .mux (.ref (wi .dev)) (.ref (wi .loaded)) (lift (Core64Irq.write .regs).data) }
  | _, _, .bank i => { en := lift (Core64Irq.write (.bank i)).en, addr := lift (Core64Irq.write (.bank i)).addr
                       data := lift (Core64Irq.write (.bank i)).data }

/-- Value of each register at reset. -/
def init : {w : Nat} → RC w → BitVec w
  | _, .irq r => Core64Irq.init r
  | _, .mtimecmp => 0xFFFFFFFFFFFFFFFF#64
  | _, _ => 0

def coreClint : Module RC WC M where
  wire  := wire
  depth := depth
  init  := init
  next  := next
  write := write

theorem belowDepth_lift {w : Nat} (e : EI w) (k : Nat) (h : e.belowDepth Core64Irq.depth k = true) :
    (lift e).belowDepth depth (k + 3) = true := by
  have hr {w : Nat} (x : Ref RI WI w) (h : x.belowDepth Core64Irq.depth k = true) : (place x).belowDepth depth (k + 3) = true := by
    cases x with
    | wire x => exact decide_eq_true (Nat.add_lt_add_right (of_decide_eq_true h) 3)
    | reg r => cases r <;> first | rfl | exact decide_eq_true (by show 2 < k + 3; omega)
  induction e <;> simp_all [Expr.subst, Expr.belowDepth]

theorem coreClint_acyclic : coreClint.Acyclic := by
  intro w x
  cases x
  case irq x => exact belowDepth_lift _ _ (Core64Irq.coreIrq_acyclic x)
  all_goals rfl

/-! ### The external line -/

/-- The state with the value `l` on the external line. -/
def drive (l : BitVec 1) (s : State RC M) : State RC M where
  reg := fun
    | .ext => l
    | r => s.reg r
  mem := s.mem

/-- `n` clock cycles. In cycle `i` the external line has the value `ext i`. -/
def run : Nat → (Nat → BitVec 1) → State RC M → State RC M
  | 0,     _,   s => s
  | n + 1, ext, s => run n (fun i => ext (i + 1)) (coreClint.step (drive (ext 0) s))

/-- The part of the state that belongs to `coreIrq`, with the lines that it sees. -/
def inner (s : State RC M) : State RI M where
  reg := fun
    | .lines => coreClint.settle s .lines
    | r => s.reg (.irq r)
  mem := s.mem

/-! ### The layer below -/

theorem place_val (s : State RC M) {w : Nat} (x : Ref RI WI w) :
    (place x).val s (coreClint.settle s) = x.val (inner s) (fun y => coreClint.settle s (.irq y)) := by
  cases x with
  | wire x => rfl
  | reg r => cases r <;> rfl

theorem eval_lift (s : State RC M) {w : Nat} (e : EI w) :
    (lift e).eval s (coreClint.settle s) = e.eval (inner s) (fun y => coreClint.settle s (.irq y)) :=
  Expr.eval_subst place (place_val s) (fun _ => rfl) e

/-- The wires of `coreIrq` have the values that they have in `coreIrq` by itself. -/
theorem settle_irq (s : State RC M) {w : Nat} (x : WI w) : coreClint.settle s (.irq x) = coreIrq.settle (inner s) x :=
  coreIrq.settle_unique Core64Irq.coreIrq_acyclic (inner s) (fun y => coreClint.settle s (.irq y))
    (fun y => (coreClint.settle_eq coreClint_acyclic s (.irq y)).trans (eval_lift s _)) x

theorem lift_eq (s : State RC M) {w : Nat} (e : EI w) :
    (lift e).eval s (coreClint.settle s) = e.eval (inner s) (coreIrq.settle (inner s)) :=
  Expr.eval_subst place (fun x => by
    cases x with
    | wire x => exact settle_irq s x
    | reg r => cases r <;> rfl) (fun _ => rfl) e

end PhysProofSoC.Core64Clint
