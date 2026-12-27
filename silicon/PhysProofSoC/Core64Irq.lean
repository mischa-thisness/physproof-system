import PhysProofSoC.Core64
import PhysProofISA.Stage3Interrupts

/-!
# PhysProofSoC.Core64Irq — the processor with interrupts

`coreIrq` is the processor `core` of `PhysProofSoC.Core64` with everything that interrupts need. All registers, wires and
memories of `core` are in it, with their expressions (`lift`). Around them:

* `lines` holds the three interrupt lines. It is an input: every cycle gets its value from outside (`drive`). The signals have
  to be synchronous to the clock, so a source with another clock needs a synchronizer in front. They have to stay until they
  are served: the processor looks at them in the first cycle of an instruction and while it waits after `wfi`, and misses a
  pulse in between.
* `mie`, and `soft` for the bits of `mip` that software writes.
* In the first cycle of an instruction the wire `take` says that an interrupt comes first. Then the processor writes `mepc`,
  `mcause`, `mtval` and `mstatus` and goes to the handler, all in this one cycle, and the instruction does not start.
* After `wfi` the wire `wake` starts the processor again.
* An instruction that reads `mie` or `mip` gets the value from here, because `core` reads 0. It sees the lines as they were in
  its first cycle (`held`).

`PhysProofSoC.Core64IrqCorrect` proves that `coreIrq` does what `PhysProofISA.Stage3Irq.stepIrq` does.
-/

namespace PhysProofSoC.Hdl

variable {R W R' W' : Nat → Type} {M : Nat → Nat → Type}

def Ref.map (f : ∀ {w}, R w → R' w) (g : ∀ {w}, W w → W' w) {w : Nat} : Ref R W w → Ref R' W' w
  | .reg r  => .reg (f r)
  | .wire x => .wire (g x)

/-- The same expression in a larger circuit. -/
def Expr.map (f : ∀ {w}, R w → R' w) (g : ∀ {w}, W w → W' w) : {w : Nat} → Expr R W M w → Expr R' W' M w
  | _, .ref x       => .ref (x.map f g)
  | _, .lit c       => .lit c
  | _, .not x       => .not (x.map f g)
  | _, .and x y     => .and (x.map f g) (y.map f g)
  | _, .or x y      => .or (x.map f g) (y.map f g)
  | _, .xor x y     => .xor (x.map f g) (y.map f g)
  | _, .add x y     => .add (x.map f g) (y.map f g)
  | _, .sub x y     => .sub (x.map f g) (y.map f g)
  | _, .eq x y      => .eq (x.map f g) (y.map f g)
  | _, .ult x y     => .ult (x.map f g) (y.map f g)
  | _, .slt x y     => .slt (x.map f g) (y.map f g)
  | _, .shl x k     => .shl (x.map f g) (k.map f g)
  | _, .lshr x k    => .lshr (x.map f g) (k.map f g)
  | _, .ashr x k    => .ashr (x.map f g) (k.map f g)
  | _, .mux c x y   => .mux (c.map f g) (x.map f g) (y.map f g)
  | _, .bits x lo n => .bits (x.map f g) lo n
  | _, .cat x y     => .cat (x.map f g) (y.map f g)
  | _, .zext x v    => .zext (x.map f g) v
  | _, .sext x v    => .sext (x.map f g) v
  | _, .read m k    => .read m (k.map f g)

end PhysProofSoC.Hdl

namespace PhysProofSoC.Core64Irq

open PhysProofSoC.Hdl
open PhysProofSoC.Core64 (R W M Csr)
open PhysProofISA.Rv64 PhysProofISA.Stage3Isa PhysProofISA.Stage3Irq

/-- Registers. -/
inductive RI : Nat → Type where
  | core {w : Nat} (r : R w) : RI w
  /-- The interrupt lines: software, timer, external. An input. -/
  | lines : RI 3
  /-- The lines in the first cycle of the instruction in execution. -/
  | held : RI 3
  | mie  : RI 64
  /-- The bits of `mip` that software writes. -/
  | soft : RI 64

/-- Wires. -/
inductive WI : Nat → Type where
  | core {w : Nat} (x : W w) : WI w
  /-- `mip` now, and the interrupts in it that `mie` enables. -/
  | mip     : WI 64
  | pend    : WI 64
  | somePend : WI 1
  /-- The mode and `MIE` allow interrupts. -/
  | irqOn   : WI 1
  | take    : WI 1
  | wake    : WI 1
  /-- Number of the interrupt that comes first. -/
  | code    : WI 4
  /-- An instruction that accesses `mie` or `mip` is in the phase `exec`. -/
  | access  : WI 1
  /-- `mip` as the instruction in execution sees it. -/
  | mipHeld : WI 64
  | old     : WI 64
  | new     : WI 64
  | we      : WI 1

abbrev EI := Expr RI WI M

/-- An expression of `core` in this circuit. -/
abbrev lift {w : Nat} (e : Core64.E w) : EI w := e.map (fun r => .core r) (fun x => .core x)

abbrev ci {w : Nat} (x : W w) : Ref RI WI w := .wire (.core x)
abbrev cr {w : Nat} (r : R w) : Ref RI WI w := .reg (.core r)
abbrev wi {w : Nat} (x : WI w) : Ref RI WI w := .wire x
abbrev re {w : Nat} (r : RI w) : Ref RI WI w := .reg r

/-- The lines in their places in `mip`, with the bits that software writes. -/
def mipOf (l : RI 3) : EI 64 :=
  .or (.ref (re .soft)) ((((((((Expr.lit 0#52).cat (.bits (re l) 2 1)).cat (.lit 0#3)).cat (.bits (re l) 1 1)).cat
    (.lit 0#3)).cat (.bits (re l) 0 1)).cat (.lit 0#3) : EI (52 + 1 + 3 + 1 + 3 + 1 + 3)))

def isCsrNo (n : BitVec 12) : EI 1 := .eq (.ref (ci .csrNo)) (.lit n)

/-- Definition of each wire. -/
def wire : {w : Nat} → WI w → EI w
  | _, .core x   => lift (Core64.wire x)
  | _, .mip      => mipOf .lines
  | _, .pend     => .and (.ref (wi .mip)) (.ref (re .mie))
  | _, .somePend => .not (.eq (.ref (wi .pend)) (.lit 0#64))
  | _, .irqOn    => .or (.not (.eq (.ref (cr .priv)) (.lit PRIV_M))) (.bits (cr (.csr .mstatus)) 3 1)
  | _, .take     => .and (.ref (ci .begins)) (.and (.ref (wi .irqOn)) (.ref (wi .somePend)))
  | _, .wake     => .and (.eq (.ref (cr .phase)) (.lit Core64.Phase.halted)) (.ref (wi .somePend))
  | _, .code     => .mux (.bits (wi .pend) 11 1) (.lit 11#4) <| .mux (.bits (wi .pend) 3 1) (.lit 3#4) <|
      .mux (.bits (wi .pend) 7 1) (.lit 7#4) <| .mux (.bits (wi .pend) 9 1) (.lit 9#4) <|
      .mux (.bits (wi .pend) 1 1) (.lit 1#4) (.lit 5#4)
  | _, .access   => .and (.and (.ref (ci .inExec)) (.ref (ci .isCsr))) (.or (isCsrNo CSR_MIE) (isCsrNo CSR_MIP))
  | _, .mipHeld  => mipOf .held
  | _, .old      => .mux (isCsrNo CSR_MIE) (.ref (re .mie)) (.ref (wi .mipHeld))
  | _, .new      => .mux (.bits (ci .f3) 1 1)
      (.mux (.bits (ci .f3) 0 1) (.and (.ref (wi .old)) (.not (.ref (ci .csrSrc)))) (.or (.ref (wi .old)) (.ref (ci .csrSrc))))
      (.ref (ci .csrSrc))
  | _, .we       => .and (.ref (wi .access)) (.ref (ci .csrWrites))

/-- Order in which the wires can be computed. -/
def depth : {w : Nat} → WI w → Nat
  | _, .core x => Core64.depth x
  | _, .mip | _, .mipHeld | _, .irqOn => 0
  | _, .pend | _, .old => 1
  | _, .somePend | _, .code | _, .new => 2
  | _, .take | _, .wake => 3
  | _, .access => 4
  | _, .we => 5

/-- The control registers when an interrupt is taken. -/
def entered : Csr → EI 64
  | .mepc    => .ref (cr .pc)
  | .mcause  => ((Expr.lit 1#1).cat (.lit 0#59)).cat (.ref (wi .code))
  | .mtval   => .lit 0#64
  | .mstatus => .or (.or (.and (.ref (cr (.csr .mstatus))) (.lit (~~~0x1888#64))) (.shl (.zext (cr .priv) 64) (.lit 11#4)))
      (.shl (.and (.ref (cr (.csr .mstatus))) (.lit 8#64)) (.lit 4#3))
  | c        => .ref (cr (.csr c))

/-- The address of the handler. -/
def handler : EI 64 := .add (.and (.ref (cr (.csr .mtvec))) (.lit (~~~3#64)))
  (.mux (.bits (cr (.csr .mtvec)) 0 1) (((Expr.lit 0#58).cat (.ref (wi .code))).cat (.lit 0#2) : EI (58 + 4 + 2)) (.lit 0#64))

/-- Next value of each register. -/
def next : {w : Nat} → RI w → EI w
  | _, .core .phase => .mux (.or (.ref (wi .take)) (.ref (wi .wake))) (.lit Core64.Phase.fetch) (lift (Core64.next .phase))
  | _, .core .physical => .mux (.or (.ref (wi .take)) (.ref (wi .wake))) (.lit 0#1) (lift (Core64.next .physical))
  | _, .core .pc => .mux (.ref (wi .take)) handler (lift (Core64.next .pc))
  | _, .core .priv => .mux (.ref (wi .take)) (.lit PRIV_M) (lift (Core64.next .priv))
  | _, .core (.csr c) => .mux (.ref (wi .take)) (entered c) (lift (Core64.next (.csr c)))
  | _, .core r => lift (Core64.next r)
  | _, .lines => .ref (re .lines)
  | _, .held => .mux (.ref (ci .begins)) (.ref (re .lines)) (.ref (re .held))
  | _, .mie  => .mux (.and (.ref (wi .we)) (isCsrNo CSR_MIE)) (.and (.ref (wi .new)) (.lit MIE_FIELDS)) (.ref (re .mie))
  | _, .soft => .mux (.and (.ref (wi .we)) (isCsrNo CSR_MIP)) (.and (.ref (wi .new)) (.lit MIP_FIELDS)) (.ref (re .soft))

/-- Write ports of the memories. -/
def write : {a d : Nat} → M a d → WritePort RI WI M a d
  | _, _, .regs => { en := lift (Core64.write .regs).en, addr := lift (Core64.write .regs).addr
                     data := .mux (.ref (wi .access)) (.ref (wi .old)) (lift (Core64.write .regs).data) }
  | _, _, .bank i => { en := lift (Core64.write (.bank i)).en, addr := lift (Core64.write (.bank i)).addr
                       data := lift (Core64.write (.bank i)).data }

/-- Value of each register at reset. -/
def init : {w : Nat} → RI w → BitVec w
  | _, .core r => Core64.init r
  | _, _ => 0

def coreIrq : Module RI WI M where
  wire  := wire
  depth := depth
  init  := init
  next  := next
  write := write

theorem belowDepth_lift {w : Nat} (e : Core64.E w) (k : Nat) : (lift e).belowDepth depth k = e.belowDepth Core64.depth k := by
  have hr {w : Nat} (x : Ref R W w) : (x.map (fun r => (.core r : RI _)) (fun x => (.core x : WI _))).belowDepth depth k =
      x.belowDepth Core64.depth k := by cases x <;> rfl
  induction e <;> simp_all [Expr.map, Expr.belowDepth]

theorem coreIrq_acyclic : coreIrq.Acyclic := by
  intro w x
  cases x
  case core x => exact (belowDepth_lift _ _).trans (Core64.core_acyclic x)
  all_goals rfl

/-! ### The lines -/

/-- The state with the values `l` on the lines. -/
def drive (l : BitVec 3) (s : State RI M) : State RI M where
  reg := fun
    | .lines => l
    | r => s.reg r
  mem := s.mem

/-- `n` clock cycles. In cycle `i` the lines have the values `lines i`. -/
def run : Nat → (Nat → BitVec 3) → State RI M → State RI M
  | 0,     _,     s => s
  | n + 1, lines, s => run n (fun i => lines (i + 1)) (coreIrq.step (drive (lines 0) s))

/-- The part of the state that belongs to `core`. -/
def inner (s : State RI M) : State R M where
  reg r := s.reg (.core r)
  mem   := s.mem

end PhysProofSoC.Core64Irq
