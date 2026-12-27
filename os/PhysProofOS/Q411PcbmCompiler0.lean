import Init

/-!
# PhysProofOS.Q411PcbmCompiler0 — Pure-`CIC_0` Verified `Q4.11 -> RV64IM` `.pcbm` Translation Validator

Strictly pure Calculus of Inductive Constructions (`CIC_0`):
- `import Init` ONLY
- ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound`, ZERO `Quot.lift`, ZERO `opaque`, ZERO `sorry`
- ZERO `BitVec`, ZERO `String`, ZERO `ofReduceBool`, ZERO `native_decide`, ZERO `bv_decide`, ZERO overlapping wildcards

Eliminates Python codegen trust (`0%` compiler TCB) between `physproof-forge`'s `Q4.11` integer
ReLU MLP + Simplex fallback emitter (`simplex_pcbm_emit.py`) and bare-metal RV64IM `.pcbm` words:
1. **Pure-`CIC_0` Straight-Line RV64IM Subset over Unbounded Integers (`Rv64Op0` / `execRv64Prog0`):**
   Branchless constant-time RV64IM subset (`li`, `addi`, `add`, `mul`, `sltZero`, `ctClampZero`,
   `ctSelect`, `ecallExit`) over an O(1)-reducing flat architectural register file (`RegFile0`).
   **Registers are `Int`, so `li`, `addi`, `add` and `mul` never wrap here. Real RV64 registers wrap
   at 64 bits.** All results named in 2 and 3 are about this unbounded model. They carry over to
   wrapping registers only for inputs where no intermediate result leaves the signed 64-bit range
   (`noWrapRun0`, `compileQ411Simplex0_refines_spec_of_noWrap`). Outside that range the emitted words
   can differ from the spec: with `deltaV = 2^63 - 1` they return the neural output where the spec
   returns the certified fallback (see the example in Part 3). No range check on the inputs
   is modelled or emitted.
2. **Verified `Q4.11` Neuron & Branchless ReLU + Simplex Lowering (`compileQ411Simplex0`):**
   Proves for all `Int` input register files `rf` and all `(w0, w1, bias, epsOde)` that, in the
   unbounded model, the emitted sequence computes exact `evalQ411SimplexSpec` with strictly `0`
   conditional branches (`isBranchlessProg0 = true`) and exits via authorized `ECALL (a7 = 93)`.
3. **Independent Translation Validator (`validateQ411Pcbm0`) & `3/3` Compiler Mutants Refuted:**
   - Proves `validateQ411Pcbm0 spec prog = true -> prog` refines `evalQ411SimplexSpec spec` in the
     unbounded model;
   - Constructively rejects `1-LSB` weight tamper (`+1`), dropped ReLU clamp, and bypassed Simplex fallback.
-/

namespace PhysProofOS.Q411PcbmCompiler0

/-! ### Part 1: Pure `CIC_0` Architectural Register File & Straight-Line RV64IM Model (Unbounded `Int`) -/

def intEq (a b : Int) : Bool :=
  match a with
  | Int.ofNat na =>
    match b with
    | Int.ofNat nb => Nat.beq na nb
    | Int.negSucc _ => false
  | Int.negSucc na =>
    match b with
    | Int.ofNat _ => false
    | Int.negSucc nb => Nat.beq na nb

def intLtBool (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat n =>
    match n with
    | 0 => false
    | _ + 1 => true
  | Int.negSucc _ => false

def bcond {α : Type} (c : Bool) (t f : α) : α :=
  match c with
  | true => t
  | false => f

def reluInt (v : Int) : Int :=
  bcond (intLtBool v 0) 0 v

def PCBM_ECALL_EXIT_NAT : Nat := 93

/-- Architectural RV64 ABI registers used by the certified `Q4.11` Simplex kernel. -/
inductive RegId0 where
  | rZero -- x0  (hardwired 0)
  | rT0   -- x5  (scratch 0)
  | rT1   -- x6  (scratch 1)
  | rT2   -- x7  (scratch 2 / predicate)
  | rA0   -- x10 (accumulator & output u_safe)
  | rA1   -- x11 (certified fallback u_fb)
  | rA2   -- x12 (Lyapunov deltaV)
  | rX0In -- x13 (state x0)
  | rX1In -- x14 (state x1)
  | rA7   -- x17 (ECALL ABI id = 93)

def regIdTag : RegId0 → Nat
  | .rZero => 0
  | .rT0   => 1
  | .rT1   => 2
  | .rT2   => 3
  | .rA0   => 4
  | .rA1   => 5
  | .rA2   => 6
  | .rX0In => 7
  | .rX1In => 8
  | .rA7   => 9

def regIdEq (r1 r2 : RegId0) : Bool :=
  Nat.beq (regIdTag r1) (regIdTag r2)

theorem eq_of_regIdEq_true (r1 r2 : RegId0) (h : regIdEq r1 r2 = true) : r1 = r2 := by
  cases r1 <;> cases r2 <;> first | rfl | exact Bool.noConfusion h

theorem eq_of_intEq_true (a b : Int) (h : intEq a b = true) : a = b := by
  cases a with
  | ofNat na =>
    cases b with
    | ofNat nb => exact congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
    | negSucc _ => exact Bool.noConfusion h
  | negSucc na =>
    cases b with
    | ofNat _ => exact Bool.noConfusion h
    | negSucc nb => exact congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)

theorem and_left : ∀ {a b}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem and_right : ∀ {a b}, (a && b) = true → b = true
  | true, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

/-- Flat O(1)-reducing architectural register file (`x0` hardwired to 0). The values are unbounded
    integers, not 64-bit words. -/
structure RegFile0 where
  t0   : Int
  t1   : Int
  t2   : Int
  a0   : Int
  a1   : Int
  a2   : Int
  x0In : Int
  x1In : Int
  a7   : Int

def rfGet (rf : RegFile0) : RegId0 → Int
  | .rZero => 0
  | .rT0   => rf.t0
  | .rT1   => rf.t1
  | .rT2   => rf.t2
  | .rA0   => rf.a0
  | .rA1   => rf.a1
  | .rA2   => rf.a2
  | .rX0In => rf.x0In
  | .rX1In => rf.x1In
  | .rA7   => rf.a7

def rfSet (rf : RegFile0) (rd : RegId0) (v : Int) : RegFile0 :=
  match rd with
  | .rZero => rf
  | .rT0   => { rf with t0 := v }
  | .rT1   => { rf with t1 := v }
  | .rT2   => { rf with t2 := v }
  | .rA0   => { rf with a0 := v }
  | .rA1   => { rf with a1 := v }
  | .rA2   => { rf with a2 := v }
  | .rX0In => { rf with x0In := v }
  | .rX1In => { rf with x1In := v }
  | .rA7   => { rf with a7 := v }

/-- Straight-line RV64IM instruction model (plus adversarial `rogueBranch` banned by TV). -/
inductive Rv64Op0 where
  | li          (rd : RegId0) (imm : Int)
  | addi        (rd rs1 : RegId0) (imm : Int)
  | add         (rd rs1 rs2 : RegId0)
  | mul         (rd rs1 rs2 : RegId0)
  | sltZero     (rd rs1 : RegId0)
  | ctClampZero (rd rs1 maskReg : RegId0)
  | ctSelect    (rd condReg tReg fReg : RegId0)
  | ecallExit
  | rogueBranch (rs1 rs2 : RegId0)

def rv64OpEq (a b : Rv64Op0) : Bool :=
  match a with
  | .li d1 i1 =>
    match b with
    | .li d2 i2 => regIdEq d1 d2 && intEq i1 i2
    | .addi _ _ _ => false
    | .add _ _ _ => false
    | .mul _ _ _ => false
    | .sltZero _ _ => false
    | .ctClampZero _ _ _ => false
    | .ctSelect _ _ _ _ => false
    | .ecallExit => false
    | .rogueBranch _ _ => false
  | .addi d1 s1 i1 =>
    match b with
    | .li _ _ => false
    | .addi d2 s2 i2 => regIdEq d1 d2 && regIdEq s1 s2 && intEq i1 i2
    | .add _ _ _ => false
    | .mul _ _ _ => false
    | .sltZero _ _ => false
    | .ctClampZero _ _ _ => false
    | .ctSelect _ _ _ _ => false
    | .ecallExit => false
    | .rogueBranch _ _ => false
  | .add d1 s1 r1 =>
    match b with
    | .li _ _ => false
    | .addi _ _ _ => false
    | .add d2 s2 r2 => regIdEq d1 d2 && regIdEq s1 s2 && regIdEq r1 r2
    | .mul _ _ _ => false
    | .sltZero _ _ => false
    | .ctClampZero _ _ _ => false
    | .ctSelect _ _ _ _ => false
    | .ecallExit => false
    | .rogueBranch _ _ => false
  | .mul d1 s1 r1 =>
    match b with
    | .li _ _ => false
    | .addi _ _ _ => false
    | .add _ _ _ => false
    | .mul d2 s2 r2 => regIdEq d1 d2 && regIdEq s1 s2 && regIdEq r1 r2
    | .sltZero _ _ => false
    | .ctClampZero _ _ _ => false
    | .ctSelect _ _ _ _ => false
    | .ecallExit => false
    | .rogueBranch _ _ => false
  | .sltZero d1 s1 =>
    match b with
    | .li _ _ => false
    | .addi _ _ _ => false
    | .add _ _ _ => false
    | .mul _ _ _ => false
    | .sltZero d2 s2 => regIdEq d1 d2 && regIdEq s1 s2
    | .ctClampZero _ _ _ => false
    | .ctSelect _ _ _ _ => false
    | .ecallExit => false
    | .rogueBranch _ _ => false
  | .ctClampZero d1 s1 m1 =>
    match b with
    | .li _ _ => false
    | .addi _ _ _ => false
    | .add _ _ _ => false
    | .mul _ _ _ => false
    | .sltZero _ _ => false
    | .ctClampZero d2 s2 m2 => regIdEq d1 d2 && regIdEq s1 s2 && regIdEq m1 m2
    | .ctSelect _ _ _ _ => false
    | .ecallExit => false
    | .rogueBranch _ _ => false
  | .ctSelect d1 c1 t1 f1 =>
    match b with
    | .li _ _ => false
    | .addi _ _ _ => false
    | .add _ _ _ => false
    | .mul _ _ _ => false
    | .sltZero _ _ => false
    | .ctClampZero _ _ _ => false
    | .ctSelect d2 c2 t2 f2 => regIdEq d1 d2 && regIdEq c1 c2 && regIdEq t1 t2 && regIdEq f1 f2
    | .ecallExit => false
    | .rogueBranch _ _ => false
  | .ecallExit =>
    match b with
    | .li _ _ => false
    | .addi _ _ _ => false
    | .add _ _ _ => false
    | .mul _ _ _ => false
    | .sltZero _ _ => false
    | .ctClampZero _ _ _ => false
    | .ctSelect _ _ _ _ => false
    | .ecallExit => true
    | .rogueBranch _ _ => false
  | .rogueBranch s1 r1 =>
    match b with
    | .li _ _ => false
    | .addi _ _ _ => false
    | .add _ _ _ => false
    | .mul _ _ _ => false
    | .sltZero _ _ => false
    | .ctClampZero _ _ _ => false
    | .ctSelect _ _ _ _ => false
    | .ecallExit => false
    | .rogueBranch s2 r2 => regIdEq s1 s2 && regIdEq r1 r2

theorem eq_of_rv64OpEq_true (a b : Rv64Op0) (h : rv64OpEq a b = true) : a = b := by
  cases a with
  | li d1 i1 =>
    cases b with
    | li d2 i2 =>
      have hd := eq_of_regIdEq_true d1 d2 (and_left h)
      have hi := eq_of_intEq_true i1 i2 (and_right h)
      rw [hd, hi]
    | _ => exact Bool.noConfusion h
  | addi d1 s1 i1 =>
    cases b with
    | addi d2 s2 i2 =>
      have hd := eq_of_regIdEq_true d1 d2 (and_left (and_left h))
      have hs := eq_of_regIdEq_true s1 s2 (and_right (and_left h))
      have hi := eq_of_intEq_true i1 i2 (and_right h)
      rw [hd, hs, hi]
    | _ => exact Bool.noConfusion h
  | add d1 s1 r1 =>
    cases b with
    | add d2 s2 r2 =>
      have hd := eq_of_regIdEq_true d1 d2 (and_left (and_left h))
      have hs := eq_of_regIdEq_true s1 s2 (and_right (and_left h))
      have hr := eq_of_regIdEq_true r1 r2 (and_right h)
      rw [hd, hs, hr]
    | _ => exact Bool.noConfusion h
  | mul d1 s1 r1 =>
    cases b with
    | mul d2 s2 r2 =>
      have hd := eq_of_regIdEq_true d1 d2 (and_left (and_left h))
      have hs := eq_of_regIdEq_true s1 s2 (and_right (and_left h))
      have hr := eq_of_regIdEq_true r1 r2 (and_right h)
      rw [hd, hs, hr]
    | _ => exact Bool.noConfusion h
  | sltZero d1 s1 =>
    cases b with
    | sltZero d2 s2 =>
      have hd := eq_of_regIdEq_true d1 d2 (and_left h)
      have hs := eq_of_regIdEq_true s1 s2 (and_right h)
      rw [hd, hs]
    | _ => exact Bool.noConfusion h
  | ctClampZero d1 s1 m1 =>
    cases b with
    | ctClampZero d2 s2 m2 =>
      have hd := eq_of_regIdEq_true d1 d2 (and_left (and_left h))
      have hs := eq_of_regIdEq_true s1 s2 (and_right (and_left h))
      have hm := eq_of_regIdEq_true m1 m2 (and_right h)
      rw [hd, hs, hm]
    | _ => exact Bool.noConfusion h
  | ctSelect d1 c1 t1 f1 =>
    cases b with
    | ctSelect d2 c2 t2 f2 =>
      have hd := eq_of_regIdEq_true d1 d2 (and_left (and_left (and_left h)))
      have hc := eq_of_regIdEq_true c1 c2 (and_right (and_left (and_left h)))
      have ht := eq_of_regIdEq_true t1 t2 (and_right (and_left h))
      have hf := eq_of_regIdEq_true f1 f2 (and_right h)
      rw [hd, hc, ht, hf]
    | _ => exact Bool.noConfusion h
  | ecallExit =>
    cases b with
    | ecallExit => rfl
    | _ => exact Bool.noConfusion h
  | rogueBranch s1 r1 =>
    cases b with
    | rogueBranch s2 r2 =>
      have hs := eq_of_regIdEq_true s1 s2 (and_left h)
      have hr := eq_of_regIdEq_true r1 r2 (and_right h)
      rw [hs, hr]
    | _ => exact Bool.noConfusion h

def progEq : List Rv64Op0 → List Rv64Op0 → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => rv64OpEq x y && progEq xs ys

theorem eq_of_progEq_true : ∀ {p1 p2}, progEq p1 p2 = true → p1 = p2
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: _, y :: _, h =>
    match eq_of_rv64OpEq_true x y (and_left h), eq_of_progEq_true (and_right h) with
    | rfl, rfl => rfl

def isBranchlessOp0 : Rv64Op0 → Bool
  | .li _ _ => true
  | .addi _ _ _ => true
  | .add _ _ _ => true
  | .mul _ _ _ => true
  | .sltZero _ _ => true
  | .ctClampZero _ _ _ => true
  | .ctSelect _ _ _ _ => true
  | .ecallExit => true
  | .rogueBranch _ _ => false

def isBranchlessProg0 : List Rv64Op0 → Bool
  | [] => true
  | op :: rest => isBranchlessOp0 op && isBranchlessProg0 rest

/-- One instruction over unbounded integers: no wraparound at 64 bits (`stepRv64Op0Wrap` wraps). -/
def stepRv64Op0 (op : Rv64Op0) (rf : RegFile0) : RegFile0 :=
  match op with
  | .li rd imm => rfSet rf rd imm
  | .addi rd rs1 imm => rfSet rf rd (rfGet rf rs1 + imm)
  | .add rd rs1 rs2 => rfSet rf rd (rfGet rf rs1 + rfGet rf rs2)
  | .mul rd rs1 rs2 => rfSet rf rd (rfGet rf rs1 * rfGet rf rs2)
  | .sltZero rd rs1 => rfSet rf rd (bcond (intLtBool (rfGet rf rs1) 0) 1 0)
  | .ctClampZero rd rs1 m => rfSet rf rd (bcond (intEq (rfGet rf m) 1) 0 (rfGet rf rs1))
  | .ctSelect rd c t f => rfSet rf rd (bcond (intEq (rfGet rf c) 1) (rfGet rf t) (rfGet rf f))
  | .ecallExit => rf
  | .rogueBranch _ _ => rf

def execRv64Prog0 : List Rv64Op0 → RegFile0 → RegFile0
  | [], rf => rf
  | op :: rest, rf => execRv64Prog0 rest (stepRv64Op0 op rf)

theorem execRv64Prog0_append : ∀ (p1 p2 : List Rv64Op0) (rf : RegFile0),
    execRv64Prog0 (p1 ++ p2) rf = execRv64Prog0 p2 (execRv64Prog0 p1 rf)
  | [], _, _ => rfl
  | op :: rest, p2, rf => execRv64Prog0_append rest p2 (stepRv64Op0 op rf)

/-! ### Part 2: `Q4.11` ReLU MLP + Simplex Reference Spec & Verified RV64IM Lowering -/

/-- Specification of a 2-input `Q4.11` ReLU policy neuron + Simplex safety barrier check. -/
structure Q411SimplexSpec where
  w0     : Int -- Q4.11 weight 0
  w1     : Int -- Q4.11 weight 1
  bias   : Int -- Q8.22 bias
  epsOde : Int -- continuous inter-sample ODE remainder margin (>= 0)

/-- Mathematical reference semantics of the `Q4.11` ReLU neuron + runtime Simplex switch:
    computes `u_nn = ReLU(bias + w0 * x0 + w1 * x1)` and returns `u_nn` iff `deltaV + epsOde < 0`,
    else unconditionally selects certified fallback `u_fb`. -/
def evalQ411SimplexSpec (spec : Q411SimplexSpec) (x0 x1 uFb deltaV : Int) : Int :=
  let uNn := reluInt (spec.bias + spec.w0 * x0 + spec.w1 * x1)
  bcond (intLtBool (deltaV + spec.epsOde) 0) uNn uFb

/-- Canonical zero-branch RV64IM lowering of `Q411SimplexSpec` into `.pcbm` instructions.
    Input ABI: `x13 = x0`, `x14 = x1`, `a1 = u_fb`, `a2 = deltaV`.
    Output ABI: `a0 = u_safe`, `a7 = 93` (`PCBM_ECALL_EXIT`). -/
def compileQ411Simplex0 (spec : Q411SimplexSpec) : List Rv64Op0 :=
  [ .li .rA0 spec.bias
  , .li .rT0 spec.w0
  , .mul .rT1 .rT0 .rX0In
  , .add .rA0 .rA0 .rT1
  , .li .rT0 spec.w1
  , .mul .rT1 .rT0 .rX1In
  , .add .rA0 .rA0 .rT1
  , .sltZero .rT2 .rA0
  , .ctClampZero .rA0 .rA0 .rT2
  , .li .rT0 spec.epsOde
  , .add .rT1 .rA2 .rT0
  , .sltZero .rT2 .rT1
  , .ctSelect .rA0 .rT2 .rA0 .rA1
  , .li .rA7 (Int.ofNat PCBM_ECALL_EXIT_NAT)
  , .ecallExit
  ]

/-- Independent zero-trust translation validator checking candidate untrusted `.pcbm` RV64IM code
    against `Q411SimplexSpec` (`0%` Python emitter trust!). -/
def validateQ411Pcbm0 (spec : Q411SimplexSpec) (candidate : List Rv64Op0) : Bool :=
  isBranchlessProg0 candidate && progEq candidate (compileQ411Simplex0 spec)

/-- **`Q4.11 -> RV64IM` Lowering Correctness Theorem over Unbounded Integers**:
    For every `Q411SimplexSpec` and every `Int` input register file `rf`, executing `compileQ411Simplex0 spec`
    lands with `a0 = evalQ411SimplexSpec spec rf.x0In rf.x1In rf.a1 rf.a2` and `a7 = 93`,
    with strictly zero branches. `execRv64Prog0` does not wrap at 64 bits; for wrapping registers see
    `compileQ411Simplex0_refines_spec_of_noWrap`. -/
theorem compileQ411Simplex0_refines_spec (spec : Q411SimplexSpec) (rf : RegFile0) :
    let rf' := execRv64Prog0 (compileQ411Simplex0 spec) rf
    rfGet rf' .rA0 = evalQ411SimplexSpec spec rf.x0In rf.x1In rf.a1 rf.a2 ∧
    rfGet rf' .rA7 = Int.ofNat PCBM_ECALL_EXIT_NAT ∧
    isBranchlessProg0 (compileQ411Simplex0 spec) = true := by
  dsimp only [compileQ411Simplex0, execRv64Prog0, stepRv64Op0, evalQ411SimplexSpec,
              rfGet, rfSet, reluInt, isBranchlessProg0, isBranchlessOp0]
  refine ⟨?_, rfl, rfl⟩
  cases intLtBool (spec.bias + spec.w0 * rf.x0In + spec.w1 * rf.x1In) 0 <;>
    cases intLtBool (rf.a2 + spec.epsOde) 0 <;> rfl

/-- **Headline Zero-Trust Translation Validation Soundness (`validateQ411Pcbm0_sound`)**:
    For ANY untrusted candidate instruction stream `prog` (e.g., emitted by Python or an LLM),
    if `validateQ411Pcbm0 spec prog = true`, then `prog` is strictly branchless, ends with
    authorized `a7 = 93`, and computes exact `evalQ411SimplexSpec spec` on all `Int` inputs of the
    unbounded model `execRv64Prog0` (no 64-bit wraparound). -/
theorem validateQ411Pcbm0_sound (spec : Q411SimplexSpec) (prog : List Rv64Op0)
    (hValid : validateQ411Pcbm0 spec prog = true) (rf : RegFile0) :
    rfGet (execRv64Prog0 prog rf) .rA0 =
      evalQ411SimplexSpec spec rf.x0In rf.x1In rf.a1 rf.a2 ∧
    rfGet (execRv64Prog0 prog rf) .rA7 = Int.ofNat PCBM_ECALL_EXIT_NAT ∧
    isBranchlessProg0 prog = true := by
  have heq : prog = compileQ411Simplex0 spec := eq_of_progEq_true (and_right hValid)
  rw [heq]
  exact compileQ411Simplex0_refines_spec spec rf

/-- Two's-complement signed 64-bit value of `v`: what an RV64 register holds after writing `v`. -/
def wrapI64 (v : Int) : Int :=
  (v + 9223372036854775808) % 18446744073709551616 - 9223372036854775808

/-- `stepRv64Op0` with RV64 wraparound of the written value. -/
def stepRv64Op0Wrap (op : Rv64Op0) (rf : RegFile0) : RegFile0 :=
  match op with
  | .li rd imm => rfSet rf rd (wrapI64 imm)
  | .addi rd rs1 imm => rfSet rf rd (wrapI64 (rfGet rf rs1 + imm))
  | .add rd rs1 rs2 => rfSet rf rd (wrapI64 (rfGet rf rs1 + rfGet rf rs2))
  | .mul rd rs1 rs2 => rfSet rf rd (wrapI64 (rfGet rf rs1 * rfGet rf rs2))
  | .sltZero rd rs1 => stepRv64Op0 (.sltZero rd rs1) rf
  | .ctClampZero rd rs1 m => stepRv64Op0 (.ctClampZero rd rs1 m) rf
  | .ctSelect rd c t f => stepRv64Op0 (.ctSelect rd c t f) rf
  | .ecallExit => rf
  | .rogueBranch _ _ => rf

def execRv64Prog0Wrap : List Rv64Op0 → RegFile0 → RegFile0
  | [], rf => rf
  | op :: rest, rf => execRv64Prog0Wrap rest (stepRv64Op0Wrap op rf)

/-- The value that `op` writes fits a signed 64-bit register. -/
def noWrapOp0 (op : Rv64Op0) (rf : RegFile0) : Prop :=
  match op with
  | .li _ imm => wrapI64 imm = imm
  | .addi _ rs1 imm => wrapI64 (rfGet rf rs1 + imm) = rfGet rf rs1 + imm
  | .add _ rs1 rs2 => wrapI64 (rfGet rf rs1 + rfGet rf rs2) = rfGet rf rs1 + rfGet rf rs2
  | .mul _ rs1 rs2 => wrapI64 (rfGet rf rs1 * rfGet rf rs2) = rfGet rf rs1 * rfGet rf rs2
  | .sltZero _ _ => True
  | .ctClampZero _ _ _ => True
  | .ctSelect _ _ _ _ => True
  | .ecallExit => True
  | .rogueBranch _ _ => True

/-- No instruction of the run from `rf` overflows a signed 64-bit register. -/
def noWrapRun0 : List Rv64Op0 → RegFile0 → Prop
  | [], _ => True
  | op :: rest, rf => noWrapOp0 op rf ∧ noWrapRun0 rest (stepRv64Op0 op rf)

theorem stepRv64Op0Wrap_eq (op : Rv64Op0) (rf : RegFile0) (h : noWrapOp0 op rf) :
    stepRv64Op0Wrap op rf = stepRv64Op0 op rf := by
  cases op with
  | li rd _ => exact congrArg (rfSet rf rd) h
  | addi rd _ _ => exact congrArg (rfSet rf rd) h
  | add rd _ _ => exact congrArg (rfSet rf rd) h
  | mul rd _ _ => exact congrArg (rfSet rf rd) h
  | sltZero _ _ => rfl
  | ctClampZero _ _ _ => rfl
  | ctSelect _ _ _ _ => rfl
  | ecallExit => rfl
  | rogueBranch _ _ => rfl

theorem execRv64Prog0Wrap_eq : ∀ (p : List Rv64Op0) (rf : RegFile0),
    noWrapRun0 p rf → execRv64Prog0Wrap p rf = execRv64Prog0 p rf
  | [], _, _ => rfl
  | op :: rest, rf, ⟨hOp, hRest⟩ => by
    unfold execRv64Prog0Wrap execRv64Prog0
    rw [stepRv64Op0Wrap_eq op rf hOp]
    exact execRv64Prog0Wrap_eq rest _ hRest

/-- The lowering is also correct on wrapping 64-bit registers, for inputs on which no intermediate
    result overflows. Without that hypothesis it is false (see the example below). -/
theorem compileQ411Simplex0_refines_spec_of_noWrap (spec : Q411SimplexSpec) (rf : RegFile0)
    (h : noWrapRun0 (compileQ411Simplex0 spec) rf) :
    rfGet (execRv64Prog0Wrap (compileQ411Simplex0 spec) rf) .rA0 =
      evalQ411SimplexSpec spec rf.x0In rf.x1In rf.a1 rf.a2 := by
  rw [execRv64Prog0Wrap_eq _ rf h]
  exact (compileQ411Simplex0_refines_spec spec rf).1

/-! ### Part 3: 3/3 Constructively Refuted Compiler Mutants -/

def demoSpec : Q411SimplexSpec := { w0 := -2048, w1 := 1024, bias := 512, epsOde := 64 }

-- Overflow: with `x0 = x1 = 0`, fallback 7 and `deltaV = 2^63 - 1`, the spec answers the fallback 7,
-- but on wrapping registers `deltaV + 64` is negative and the code returns the neural output 512.
-- With `deltaV = -1000` nothing overflows (the hypothesis `noWrapRun0` can be met).
example :
    let rf : RegFile0 :=
      { t0 := 0, t1 := 0, t2 := 0, a0 := 0, a1 := 7, a2 := 9223372036854775807, x0In := 0, x1In := 0, a7 := 0 }
    evalQ411SimplexSpec demoSpec 0 0 7 9223372036854775807 = 7 ∧
    rfGet (execRv64Prog0Wrap (compileQ411Simplex0 demoSpec) rf) .rA0 = 512 ∧
    noWrapRun0 (compileQ411Simplex0 demoSpec) { rf with a2 := -1000 } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, trivial, rfl, rfl, trivial, trivial, rfl, trivial, trivial⟩

/-- Mutant C1: 1-LSB weight tamper (`w0 = -2047` instead of `-2048`). -/
def mutantC1_weightTamper : List Rv64Op0 :=
  compileQ411Simplex0 { demoSpec with w0 := -2047 }

/-- Mutant C2: Dropped branchless ReLU clamp (`ctClampZero` replaced with no-op `addi a0, a0, 0`). -/
def mutantC2_droppedRelu : List Rv64Op0 :=
  [ .li .rA0 demoSpec.bias, .li .rT0 demoSpec.w0, .mul .rT1 .rT0 .rX0In, .add .rA0 .rA0 .rT1
  , .li .rT0 demoSpec.w1, .mul .rT1 .rT0 .rX1In, .add .rA0 .rA0 .rT1
  , .sltZero .rT2 .rA0, .addi .rA0 .rA0 0 -- BUG: dropped ReLU!
  , .li .rT0 demoSpec.epsOde, .add .rT1 .rA2 .rT0, .sltZero .rT2 .rT1
  , .ctSelect .rA0 .rT2 .rA0 .rA1, .li .rA7 (Int.ofNat PCBM_ECALL_EXIT_NAT), .ecallExit ]

/-- Mutant C3: Bypassed Simplex fallback mux (`ctSelect` always returns untrusted `.rA0`). -/
def mutantC3_bypassSimplex : List Rv64Op0 :=
  [ .li .rA0 demoSpec.bias, .li .rT0 demoSpec.w0, .mul .rT1 .rT0 .rX0In, .add .rA0 .rA0 .rT1
  , .li .rT0 demoSpec.w1, .mul .rT1 .rT0 .rX1In, .add .rA0 .rA0 .rT1
  , .sltZero .rT2 .rA0, .ctClampZero .rA0 .rA0 .rT2
  , .li .rT0 demoSpec.epsOde, .add .rT1 .rA2 .rT0, .sltZero .rT2 .rT1
  , .ctSelect .rA0 .rT2 .rA0 .rA0 -- BUG: ignores fallback .rA1!
  , .li .rA7 (Int.ofNat PCBM_ECALL_EXIT_NAT), .ecallExit ]

theorem q411_compiler_mutants_killed :
    validateQ411Pcbm0 demoSpec (compileQ411Simplex0 demoSpec) = true ∧
    validateQ411Pcbm0 demoSpec mutantC1_weightTamper = false ∧
    validateQ411Pcbm0 demoSpec mutantC2_droppedRelu = false ∧
    validateQ411Pcbm0 demoSpec mutantC3_bypassSimplex = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Unified Pure-`CIC_0` `Q411PcbmCompiler0` Headline Bundle (`leanos_q411_pcbm_compiler_cic0`)**:
    0 axioms, 0 `Quot`, 0 `opaque`, 0 `sorry`, 0 `bv_decide`. -/
theorem q411_pcbm_compiler0_headline_bundle
    (spec : Q411SimplexSpec) (prog : List Rv64Op0) (rf : RegFile0) :
    (validateQ411Pcbm0 spec prog = true →
      rfGet (execRv64Prog0 prog rf) .rA0 =
        evalQ411SimplexSpec spec rf.x0In rf.x1In rf.a1 rf.a2 ∧
      rfGet (execRv64Prog0 prog rf) .rA7 = Int.ofNat PCBM_ECALL_EXIT_NAT ∧
      isBranchlessProg0 prog = true) ∧
    (validateQ411Pcbm0 demoSpec (compileQ411Simplex0 demoSpec) = true ∧
     validateQ411Pcbm0 demoSpec mutantC1_weightTamper = false ∧
     validateQ411Pcbm0 demoSpec mutantC2_droppedRelu = false ∧
     validateQ411Pcbm0 demoSpec mutantC3_bypassSimplex = false) :=
  ⟨fun hv => validateQ411Pcbm0_sound spec prog hv rf, q411_compiler_mutants_killed⟩

end PhysProofOS.Q411PcbmCompiler0
