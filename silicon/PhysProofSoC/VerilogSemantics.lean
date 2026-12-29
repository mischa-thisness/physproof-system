/-!
# PhysProofSoC.VerilogSemantics — independent Verilog-2005 AST, parser, and IEEE 1364-2005 semantics

An independent formal model of the Verilog-2005 subset emitted by `PhysProofSoC.Hdl.Module.verilog`:

* **Syntax & Lexer/Parser:** Character-level lexer (`tokenize`) supporting `//` line comments, IEEE 1364-2005
  Annex B reserved keywords, sized hex/decimal literals (`w'h...`, `w'd...`), unsized decimal literals, `$signed`,
  `$unsigned`, and maximal-munch operators (`>>>`, `>>`, `<<`, `<=`, `==`, `&&`, ...); recursive-descent parser
  (`parseVerilogModule : String → Option VModule`) with full IEEE 1364-2005 operator precedence.
* **Semantics:** IEEE 1364-2005 §5.4–§5.5 bit-length and signedness-aware expression evaluation
  (`selfWidth`, `selfSigned`, `evalVExpr`, with top-level right-hand sides evaluated as unsigned — `ctxSigned = false`
  in `settleVStep`, `IsSettled`, `evalRegUpdates`, and `applyMemWrites` — which is right only for text like the printed
  one, where no right-hand side is signed), continuous-assignment wire settlement (`settleVWires`, `IsSettled`),
  synchronous non-blocking reset/step (`resetVModule`, `stepVModule`), and `n`-cycle execution (`runVModule`).

This module does not import `PhysProofSoC.Hdl`. The soundness proof connecting `Hdl.Module.verilog` to this
independent semantics lives in `PhysProofSoC.VerilogPrinterSound`, and its instantiation on the three RV64IM
cores lives in `PhysProofSoC.Core64PrinterSound`.

Scope note: this is our own formalization of the IEEE 1364-2005 subset written in Lean, not an official standard
semantics. It is a 2-state model (`0`/`1` only, no `x`/`z`) starting from a definite value in every register and memory
cell (power-on unknown state is not covered), failing closed on out-of-bounds selects or undeclared signals; right-hand
sides are evaluated as unsigned (`ctxSigned = false` in `settleVStep`, `IsSettled`, `evalRegUpdates`, and
`applyMemWrites`), which is right only for text like the printed one, where no right-hand side is signed; `runVModule`
holds `rst = 0` in every cycle while reset is proved as a separate single step (`resetVModule`); and the parser accepts
some constructs the standard forbids (such as an unsized number inside `{...}`), so `"parses"` does not mean `"legal
Verilog-2005"`. External Verilog simulators and synthesis tools (Verilator, Icarus, Yosys) and byte-for-byte equality
with the committed `.v` files are checked separately by `silicon/scripts/core*_lockstep.py`.
-/

namespace PhysProofSoC.Verilog

/-! ### 1. Lexical Predicates & IEEE 1364-2005 Annex B Reserved Keywords -/

/-- ASCII identifier start character `[A-Za-z_]`. -/
def isIdentStart (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

/-- ASCII identifier continuation character `[A-Za-z0-9_]`. -/
def isIdentCont (c : Char) : Bool :=
  isIdentStart c || ('0' ≤ c && c ≤ '9')

/-- ASCII decimal digit `[0-9]`. -/
def isDecDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- Value of an ASCII decimal digit. -/
def decDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat) else none

/-- Value of an ASCII hexadecimal digit `[0-9a-fA-F]`. -/
def hexDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- ASCII whitespace characters skipped by the Verilog-2005 lexer. -/
def isWs (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\r' || c == '\t'

/-- IEEE 1364-2005 Annex B reserved keywords (124 keywords, including `uwire` and `unsigned`). -/
def verilog2005Keywords : List String :=
  [ "always", "and", "assign", "automatic", "begin", "buf", "bufif0", "bufif1",
    "case", "casex", "casez", "cell", "cmos", "config", "deassign", "default",
    "defparam", "design", "disable", "edge", "else", "end", "endcase", "endconfig",
    "endfunction", "endgenerate", "endmodule", "endprimitive", "endspecify",
    "endtable", "endtask", "event", "for", "force", "forever", "fork", "function",
    "generate", "genvar", "highz0", "highz1", "if", "ifnone", "incdir", "include",
    "initial", "inout", "input", "instance", "integer", "join", "large", "liblist",
    "library", "localparam", "macromodule", "medium", "module", "nand", "negedge",
    "nmos", "nor", "noshowcancelled", "not", "notif0", "notif1", "or", "output",
    "parameter", "pmos", "posedge", "primitive", "pull0", "pull1", "pulldown",
    "pullup", "pulsestyle_onevent", "pulsestyle_ondetect", "rcmos", "real",
    "realtime", "reg", "release", "repeat", "rnmos", "rpmos", "rtran", "rtranif0",
    "rtranif1", "scalared", "showcancelled", "signed", "small", "specify",
    "specparam", "strong0", "strong1", "supply0", "supply1", "table", "task",
    "time", "tran", "tranif0", "tranif1", "tri", "tri0", "tri1", "triand", "trior",
    "trireg", "unsigned", "use", "uwire", "vectored", "wait", "wand", "weak0",
    "weak1", "while", "wire", "wor", "xnor", "xor" ]

/-- Valid simple Verilog-2005 identifier (non-empty `[A-Za-z_][A-Za-z0-9_]*`, not a reserved keyword). -/
def validVerilogIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isIdentStart c && cs.all isIdentCont && !verilog2005Keywords.contains s

/-! ### 2. Independent Verilog-2005 AST -/

/-- Unary operators in the Verilog-2005 subset. -/
inductive VUnOp where
  | bitNot  -- `~x`
  | logNot  -- `!x`
  deriving DecidableEq, Repr

/-- Binary operators in the Verilog-2005 subset. -/
inductive VBinOp where
  | bitAnd  -- `&`
  | bitOr   -- `|`
  | bitXor  -- `^`
  | add     -- `+`
  | sub     -- `-`
  | eq      -- `==`
  | lt      -- `<`
  | logAnd  -- `&&`
  | shl     -- `<<`
  | lshr    -- `>>`
  | ashr    -- `>>>`
  deriving DecidableEq, Repr

/-- Verilog-2005 expressions. -/
inductive VExpr where
  | ident    (name : String)
  | sizedLit (width : Nat) (val : Nat)
  | natLit   (val : Nat)
  | unOp     (op : VUnOp) (x : VExpr)
  | binOp    (op : VBinOp) (x y : VExpr)
  | cond     (c t f : VExpr)
  | signed   (x : VExpr)
  | unsigned (x : VExpr)
  | index    (name : String) (idx : VExpr)
  | slice    (name : String) (hi lo : Nat)
  | concat   (hi lo : VExpr)
  | repl     (count : Nat) (x : VExpr)
  deriving DecidableEq, Repr

/-- Port direction. -/
inductive VPortDir where
  | input
  | output
  deriving DecidableEq, Repr

/-- Module port declaration (`input wire [w-1:0] name` or `output wire [w-1:0] name`). -/
structure VPortDecl where
  dir   : VPortDir
  width : Nat
  name  : String
  deriving DecidableEq, Repr

/-- Register declaration (`reg [w-1:0] name;`). -/
structure VRegDecl where
  width : Nat
  name  : String
  deriving DecidableEq, Repr

/-- Wire declaration (`wire [w-1:0] name;`). -/
structure VWireDecl where
  width : Nat
  name  : String
  deriving DecidableEq, Repr

/-- Memory array declaration (`reg [dataWidth-1:0] name [0:depth-1];`). -/
structure VMemDecl where
  dataWidth : Nat
  depth     : Nat
  name      : String
  deriving DecidableEq, Repr

/-- Continuous assignment (`assign lhs = rhs;`). -/
structure VContAssign where
  lhs : String
  rhs : VExpr
  deriving DecidableEq, Repr

/-- Non-blocking register update (`lhs <= rhs;`). -/
structure VRegUpdate where
  lhs : String
  rhs : VExpr
  deriving DecidableEq, Repr

/-- Synchronous conditional memory write (`always @(posedge clk) if (cond) mem[addr] <= data;`). -/
structure VMemWrite where
  cond : VExpr
  mem  : String
  addr : VExpr
  data : VExpr
  deriving DecidableEq, Repr

/-- Parsed Verilog-2005 synchronous module. -/
structure VModule where
  name       : String
  ports      : List VPortDecl
  regs       : List VRegDecl
  mems       : List VMemDecl
  wires      : List VWireDecl
  assigns    : List VContAssign
  resetStmts : List VRegUpdate
  nextStmts  : List VRegUpdate
  memWrites  : List VMemWrite
  deriving DecidableEq, Repr

/-! ### 3. Character-Level Lexer -/

/-- Keywords actively parsed by the module grammar. -/
inductive VKw where
  | kwModule | kwEndmodule | kwInput | kwOutput | kwWire | kwReg
  | kwAssign | kwAlways | kwPosedge | kwBegin | kwEnd | kwIf | kwElse
  deriving DecidableEq, Repr

/-- Lexer tokens. -/
inductive VTok where
  | ident      (s : String)
  | kw         (k : VKw)
  | reservedKw (s : String)
  | sysSigned
  | sysUnsigned
  | sizedLit   (width val : Nat)
  | natLit     (val : Nat)
  | lparen | rparen
  | lbracket | rbracket
  | lbrace | rbrace
  | comma | semi | colon | at | question
  | tilde | bang
  | amp | ampAmp
  | pipe | caret | plus | minus
  | eq | eqEq
  | lt | ltEq | shl
  | shr | ashr
  deriving DecidableEq, Repr

/-- Classify a scanned word as a grammar keyword, other reserved IEEE 1364-2005 keyword, or identifier. -/
def classifyWord (s : String) : VTok :=
  match s with
  | "module"    => .kw .kwModule
  | "endmodule" => .kw .kwEndmodule
  | "input"     => .kw .kwInput
  | "output"    => .kw .kwOutput
  | "wire"      => .kw .kwWire
  | "reg"       => .kw .kwReg
  | "assign"    => .kw .kwAssign
  | "always"    => .kw .kwAlways
  | "posedge"   => .kw .kwPosedge
  | "begin"     => .kw .kwBegin
  | "end"       => .kw .kwEnd
  | "if"        => .kw .kwIf
  | "else"      => .kw .kwElse
  | _           => if verilog2005Keywords.contains s then .reservedKw s else .ident s

/-- Consume characters matching `p`, returning `(matched, rest)`. -/
def scanWhile (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
    if p c then
      let (m, r) := scanWhile p cs
      (c :: m, r)
    else ([], c :: cs)

theorem scanWhile_snd_length_le (p : Char → Bool) (cs : List Char) :
    (scanWhile p cs).2.length ≤ cs.length := by
  induction cs with
  | nil => simp [scanWhile]
  | cons c cs ih =>
    simp only [scanWhile]
    split
    · exact Nat.le_trans ih (Nat.le_succ _)
    · exact Nat.le_refl _

/-- Drop characters up to and including the next `'\n'` (for `//` line comments). -/
def dropLine : List Char → List Char
  | [] => []
  | '\n' :: cs => cs
  | _ :: cs => dropLine cs

theorem dropLine_length_le (cs : List Char) : (dropLine cs).length ≤ cs.length := by
  induction cs with
  | nil => simp [dropLine]
  | cons c cs ih =>
    by_cases hc : c = '\n'
    · subst hc; simp [dropLine]
    · simp only [dropLine]; exact Nat.le_trans ih (Nat.le_succ _)

/-- Parse a non-empty sequence of decimal digits into a `Nat`. -/
def parseDecDigits (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
    match decDigitVal? c with
    | some d => parseDecDigits (acc * 10 + d) cs
    | none => none

/-- Parse a non-empty sequence of hexadecimal digits into a `Nat`. -/
def parseHexDigits (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
    match hexDigitVal? c with
    | some d => parseHexDigits (acc * 16 + d) cs
    | none => none

/-- Scan a sized (`w'h...`, `w'd...`) or unsized decimal literal starting at first digit `c`. -/
def scanNumber (c : Char) (cs : List Char) : Option (VTok × List Char) :=
  let (wDigits, rest1) := scanWhile isDecDigit cs
  match parseDecDigits 0 (c :: wDigits) with
  | none => none
  | some n =>
    match rest1 with
    | '\'' :: base :: rest2 =>
      if base == 'h' || base == 'H' then
        let (hDigits, rest3) := scanWhile (fun ch => (hexDigitVal? ch).isSome) rest2
        if n == 0 || hDigits.isEmpty then none
        else (parseHexDigits 0 hDigits).map fun v => (.sizedLit n v, rest3)
      else if base == 'd' || base == 'D' then
        let (dDigits, rest3) := scanWhile isDecDigit rest2
        if n == 0 || dDigits.isEmpty then none
        else (parseDecDigits 0 dDigits).map fun v => (.sizedLit n v, rest3)
      else none
    | _ => some (.natLit n, rest1)

theorem scanNumber_snd_length_lt (c : Char) (cs : List Char) (tok : VTok) (rest : List Char)
    (h : scanNumber c cs = some (tok, rest)) : rest.length < (c :: cs).length := by
  unfold scanNumber at h
  have h1 := scanWhile_snd_length_le isDecDigit cs
  cases hpd : parseDecDigits 0 (c :: (scanWhile isDecDigit cs).1) with
  | none => simp [hpd] at h
  | some n =>
    simp only [hpd] at h
    split at h
    · rename_i base rest2 heq
      rw [heq] at h1
      split at h
      · split at h
        · cases h
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨_, _, _, rfl⟩ := h
          have h2 := scanWhile_snd_length_le (fun ch => (hexDigitVal? ch).isSome) rest2
          simp only [List.length_cons] at h1 ⊢
          omega
      · split at h
        · split at h
          · cases h
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
            obtain ⟨_, _, _, rfl⟩ := h
            have h2 := scanWhile_snd_length_le isDecDigit rest2
            simp only [List.length_cons] at h1 ⊢
            omega
        · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact Nat.lt_succ_of_le h1

/-- Character-level Verilog-2005 lexer with maximal munch and `//` line comments. -/
def tokenize : List Char → Option (List VTok)
  | [] => some []
  | c :: cs =>
    if isWs c then
      tokenize cs
    else if isIdentStart c then
      let p := scanWhile isIdentCont cs
      have : p.2.length < (c :: cs).length :=
        Nat.lt_succ_of_le (scanWhile_snd_length_le isIdentCont cs)
      (tokenize p.2).map (classifyWord (String.ofList (c :: p.1)) :: ·)
    else if isDecDigit c then
      match h : scanNumber c cs with
      | none => none
      | some (tok, rest) =>
        have : rest.length < (c :: cs).length := scanNumber_snd_length_lt c cs tok rest h
        (tokenize rest).map (tok :: ·)
    else if c == '$' then
      let p := scanWhile isIdentCont cs
      have : p.2.length < (c :: cs).length :=
        Nat.lt_succ_of_le (scanWhile_snd_length_le isIdentCont cs)
      match String.ofList p.1 with
      | "signed" => (tokenize p.2).map (.sysSigned :: ·)
      | "unsigned" => (tokenize p.2).map (.sysUnsigned :: ·)
      | _ => none
    else
      match c, cs with
      | '/', '/' :: rest =>
        have : (dropLine rest).length < ('/' :: '/' :: rest).length :=
          Nat.lt_of_le_of_lt (dropLine_length_le rest) (by simp; omega)
        tokenize (dropLine rest)
      | '>', '>' :: '>' :: rest => (tokenize rest).map (.ashr :: ·)
      | '>', '>' :: rest => (tokenize rest).map (.shr :: ·)
      | '<', '<' :: rest => (tokenize rest).map (.shl :: ·)
      | '<', '=' :: rest => (tokenize rest).map (.ltEq :: ·)
      | '=', '=' :: rest => (tokenize rest).map (.eqEq :: ·)
      | '&', '&' :: rest => (tokenize rest).map (.ampAmp :: ·)
      | '(', rest => (tokenize rest).map (.lparen :: ·)
      | ')', rest => (tokenize rest).map (.rparen :: ·)
      | '[', rest => (tokenize rest).map (.lbracket :: ·)
      | ']', rest => (tokenize rest).map (.rbracket :: ·)
      | '{', rest => (tokenize rest).map (.lbrace :: ·)
      | '}', rest => (tokenize rest).map (.rbrace :: ·)
      | ',', rest => (tokenize rest).map (.comma :: ·)
      | ';', rest => (tokenize rest).map (.semi :: ·)
      | ':', rest => (tokenize rest).map (.colon :: ·)
      | '@', rest => (tokenize rest).map (.at :: ·)
      | '?', rest => (tokenize rest).map (.question :: ·)
      | '~', rest => (tokenize rest).map (.tilde :: ·)
      | '!', rest => (tokenize rest).map (.bang :: ·)
      | '&', rest => (tokenize rest).map (.amp :: ·)
      | '|', rest => (tokenize rest).map (.pipe :: ·)
      | '^', rest => (tokenize rest).map (.caret :: ·)
      | '+', rest => (tokenize rest).map (.plus :: ·)
      | '-', rest => (tokenize rest).map (.minus :: ·)
      | '=', rest => (tokenize rest).map (.eq :: ·)
      | '<', rest => (tokenize rest).map (.lt :: ·)
      | _, _ => none
termination_by cs => cs.length
decreasing_by all_goals (first | assumption | (simp_wf <;> omega))

/-- Tokenize a Verilog-2005 source string. -/
def tokenizeString (s : String) : Option (List VTok) :=
  tokenize s.toList

/-! ### 4. Recursive-Descent Verilog-2005 Parser -/

/-- Consume an expected exact token. -/
def expectTok (t : VTok) : List VTok → Option (List VTok)
  | x :: rest => if x == t then some rest else none
  | [] => none

/-- Parse an identifier token. -/
def expectIdent : List VTok → Option (String × List VTok)
  | .ident s :: rest => some (s, rest)
  | _ => none

/-- Parse a natural-number literal token. -/
def expectNat : List VTok → Option (Nat × List VTok)
  | .natLit n :: rest => some (n, rest)
  | _ => none

/-- Parse an optional vector range `[hi:0]`, returning width `hi + 1` (or `1` if omitted). -/
def parseOptRange : List VTok → Option (Nat × List VTok)
  | .lbracket :: .natLit hi :: .colon :: .natLit 0 :: .rbracket :: rest =>
    if hi > 0 then some (hi + 1, rest) else none
  | rest => some (1, rest)

-- Recursive-descent expression parser following IEEE 1364-2005 operator precedence:
-- `cond (? :)` < `logAnd (&&)` < `bitOr (|)` < `bitXor (^)` < `bitAnd (&)` <
-- `eq (==)` < `rel (<)` < `shift (<<, >>, >>>)` < `addSub (+, -)` < `unary (~, !)` < `primary`.
mutual
/-- Parse conditional (`c ? t : f`) and higher-precedence Verilog-2005 expressions. -/
def parseCond : Nat → List VTok → Option (VExpr × List VTok)
  | 0, _ => none
  | fuel + 1, ts => do
    let (e, r1) ← parseLogAnd (fuel + 1) ts
    match r1 with
    | .question :: r2 =>
      let (t, r3) ← parseCond fuel r2
      let r4 ← expectTok .colon r3
      let (f, r5) ← parseCond fuel r4
      some (.cond e t f, r5)
    | _ => some (e, r1)

def parseLogAnd : Nat → List VTok → Option (VExpr × List VTok)
  | 0, _ => none
  | fuel + 1, ts => do
    let (lhs, r1) ← parseBitOr (fuel + 1) ts
    parseLogAndTail fuel lhs r1

def parseLogAndTail : Nat → VExpr → List VTok → Option (VExpr × List VTok)
  | 0, acc, ts => some (acc, ts)
  | fuel + 1, acc, .ampAmp :: r1 => do
    let (rhs, r2) ← parseBitOr (fuel + 1) r1
    parseLogAndTail fuel (.binOp .logAnd acc rhs) r2
  | _, acc, ts => some (acc, ts)

def parseBitOr : Nat → List VTok → Option (VExpr × List VTok)
  | 0, _ => none
  | fuel + 1, ts => do
    let (lhs, r1) ← parseBitXor (fuel + 1) ts
    parseBitOrTail fuel lhs r1

def parseBitOrTail : Nat → VExpr → List VTok → Option (VExpr × List VTok)
  | 0, acc, ts => some (acc, ts)
  | fuel + 1, acc, .pipe :: r1 => do
    let (rhs, r2) ← parseBitXor (fuel + 1) r1
    parseBitOrTail fuel (.binOp .bitOr acc rhs) r2
  | _, acc, ts => some (acc, ts)

def parseBitXor : Nat → List VTok → Option (VExpr × List VTok)
  | 0, _ => none
  | fuel + 1, ts => do
    let (lhs, r1) ← parseBitAnd (fuel + 1) ts
    parseBitXorTail fuel lhs r1

def parseBitXorTail : Nat → VExpr → List VTok → Option (VExpr × List VTok)
  | 0, acc, ts => some (acc, ts)
  | fuel + 1, acc, .caret :: r1 => do
    let (rhs, r2) ← parseBitAnd (fuel + 1) r1
    parseBitXorTail fuel (.binOp .bitXor acc rhs) r2
  | _, acc, ts => some (acc, ts)

def parseBitAnd : Nat → List VTok → Option (VExpr × List VTok)
  | 0, _ => none
  | fuel + 1, ts => do
    let (lhs, r1) ← parseEq (fuel + 1) ts
    parseBitAndTail fuel lhs r1

def parseBitAndTail : Nat → VExpr → List VTok → Option (VExpr × List VTok)
  | 0, acc, ts => some (acc, ts)
  | fuel + 1, acc, .amp :: r1 => do
    let (rhs, r2) ← parseEq (fuel + 1) r1
    parseBitAndTail fuel (.binOp .bitAnd acc rhs) r2
  | _, acc, ts => some (acc, ts)

def parseEq : Nat → List VTok → Option (VExpr × List VTok)
  | 0, _ => none
  | fuel + 1, ts => do
    let (lhs, r1) ← parseRel (fuel + 1) ts
    parseEqTail fuel lhs r1

def parseEqTail : Nat → VExpr → List VTok → Option (VExpr × List VTok)
  | 0, acc, ts => some (acc, ts)
  | fuel + 1, acc, .eqEq :: r1 => do
    let (rhs, r2) ← parseRel (fuel + 1) r1
    parseEqTail fuel (.binOp .eq acc rhs) r2
  | _, acc, ts => some (acc, ts)

def parseRel : Nat → List VTok → Option (VExpr × List VTok)
  | 0, _ => none
  | fuel + 1, ts => do
    let (lhs, r1) ← parseShift (fuel + 1) ts
    parseRelTail fuel lhs r1

def parseRelTail : Nat → VExpr → List VTok → Option (VExpr × List VTok)
  | 0, acc, ts => some (acc, ts)
  | fuel + 1, acc, .lt :: r1 => do
    let (rhs, r2) ← parseShift (fuel + 1) r1
    parseRelTail fuel (.binOp .lt acc rhs) r2
  | _, acc, ts => some (acc, ts)

def parseShift : Nat → List VTok → Option (VExpr × List VTok)
  | 0, _ => none
  | fuel + 1, ts => do
    let (lhs, r1) ← parseAddSub (fuel + 1) ts
    parseShiftTail fuel lhs r1

def parseShiftTail : Nat → VExpr → List VTok → Option (VExpr × List VTok)
  | 0, acc, ts => some (acc, ts)
  | fuel + 1, acc, .shl :: r1 => do
    let (rhs, r2) ← parseAddSub (fuel + 1) r1
    parseShiftTail fuel (.binOp .shl acc rhs) r2
  | fuel + 1, acc, .shr :: r1 => do
    let (rhs, r2) ← parseAddSub (fuel + 1) r1
    parseShiftTail fuel (.binOp .lshr acc rhs) r2
  | fuel + 1, acc, .ashr :: r1 => do
    let (rhs, r2) ← parseAddSub (fuel + 1) r1
    parseShiftTail fuel (.binOp .ashr acc rhs) r2
  | _, acc, ts => some (acc, ts)

def parseAddSub : Nat → List VTok → Option (VExpr × List VTok)
  | 0, _ => none
  | fuel + 1, ts => do
    let (lhs, r1) ← parseUnary (fuel + 1) ts
    parseAddSubTail fuel lhs r1

def parseAddSubTail : Nat → VExpr → List VTok → Option (VExpr × List VTok)
  | 0, acc, ts => some (acc, ts)
  | fuel + 1, acc, .plus :: r1 => do
    let (rhs, r2) ← parseUnary (fuel + 1) r1
    parseAddSubTail fuel (.binOp .add acc rhs) r2
  | fuel + 1, acc, .minus :: r1 => do
    let (rhs, r2) ← parseUnary (fuel + 1) r1
    parseAddSubTail fuel (.binOp .sub acc rhs) r2
  | _, acc, ts => some (acc, ts)

def parseUnary : Nat → List VTok → Option (VExpr × List VTok)
  | 0, _ => none
  | fuel + 1, .tilde :: r1 => do
    let (x, r2) ← parseUnary fuel r1
    some (.unOp .bitNot x, r2)
  | fuel + 1, .bang :: r1 => do
    let (x, r2) ← parseUnary fuel r1
    some (.unOp .logNot x, r2)
  | fuel + 1, ts => parsePrimary (fuel + 1) ts

def parsePrimary : Nat → List VTok → Option (VExpr × List VTok)
  | 0, _ => none
  | _ + 1, .sizedLit w v :: rest => some (.sizedLit w v, rest)
  | _ + 1, .natLit n :: rest => some (.natLit n, rest)
  | fuel + 1, .lparen :: r1 => do
    let (e, r2) ← parseCond fuel r1
    let r3 ← expectTok .rparen r2
    some (e, r3)
  | fuel + 1, .sysSigned :: .lparen :: r1 => do
    let (e, r2) ← parseCond fuel r1
    let r3 ← expectTok .rparen r2
    some (.signed e, r3)
  | fuel + 1, .sysUnsigned :: .lparen :: r1 => do
    let (e, r2) ← parseCond fuel r1
    let r3 ← expectTok .rparen r2
    some (.unsigned e, r3)
  | fuel + 1, .lbrace :: .natLit k :: .lbrace :: r1 => do
    let (e, r2) ← parseCond fuel r1
    let r3 ← expectTok .rbrace r2
    let r4 ← expectTok .rbrace r3
    some (.repl k e, r4)
  | fuel + 1, .lbrace :: r1 => do
    let (first, r2) ← parseCond fuel r1
    parseConcatRest fuel first r2
  | _ + 1, .ident s :: .lbracket :: .natLit hi :: .colon :: .natLit lo :: .rbracket :: rest =>
    some (.slice s hi lo, rest)
  | fuel + 1, .ident s :: .lbracket :: r1 => do
    let (idx, r2) ← parseCond fuel r1
    let r3 ← expectTok .rbracket r2
    some (.index s idx, r3)
  | _ + 1, .ident s :: rest => some (.ident s, rest)
  | _, _ => none

def parseConcatRest : Nat → VExpr → List VTok → Option (VExpr × List VTok)
  | _, acc, .rbrace :: rest => some (acc, rest)
  | 0, _, _ => none
  | fuel + 1, acc, .comma :: r1 => do
    let (next, r2) ← parseCond fuel r1
    parseConcatRest fuel (.concat acc next) r2
  | _, _, _ => none
end

/-- Parse a single Verilog-2005 expression from a token stream. -/
def parseVExprTokens (ts : List VTok) : Option (VExpr × List VTok) :=
  parseCond (ts.length + 1) ts

/-- Parse a complete Verilog-2005 expression string (must consume all tokens). -/
def parseVerilogExpr (s : String) : Option VExpr := do
  let ts ← tokenizeString s
  let (e, rest) ← parseVExprTokens ts
  if rest.isEmpty then some e else none

/-! #### Module-Level Parser -/

/-- Parse a single port declaration (`input|output wire [w-1:0] name`). -/
def parsePortDecl : List VTok → Option (VPortDecl × List VTok)
  | .kw .kwInput :: .kw .kwWire :: r1 => do
    let (w, r2) ← parseOptRange r1
    let (name, r3) ← expectIdent r2
    some ({ dir := .input, width := w, name := name }, r3)
  | .kw .kwOutput :: .kw .kwWire :: r1 => do
    let (w, r2) ← parseOptRange r1
    let (name, r3) ← expectIdent r2
    some ({ dir := .output, width := w, name := name }, r3)
  | _ => none

/-- Parse a comma-separated port list terminated by `)`. -/
def parsePortList : Nat → List VTok → Option (List VPortDecl × List VTok)
  | _, .rparen :: rest => some ([], rest)
  | 0, _ => none
  | fuel + 1, ts => do
    let (p, r1) ← parsePortDecl ts
    match r1 with
    | .comma :: r2 =>
      let (ps, r3) ← parsePortList fuel r2
      some (p :: ps, r3)
    | .rparen :: r2 => some ([p], r2)
    | _ => none

/-- Parse consecutive `reg` declarations (both scalar/vector registers and memory arrays). -/
def parseRegAndMemDecls : Nat → List VTok → Option (List VRegDecl × List VMemDecl × List VTok)
  | 0, ts => some ([], [], ts)
  | fuel + 1, .kw .kwReg :: r1 => do
    let (w, r2) ← parseOptRange r1
    let (name, r3) ← expectIdent r2
    match r3 with
    | .semi :: r4 =>
      let (rs, ms, r5) ← parseRegAndMemDecls fuel r4
      some ({ width := w, name := name } :: rs, ms, r5)
    | .lbracket :: .natLit 0 :: .colon :: .natLit hi :: .rbracket :: .semi :: r4 =>
      let (rs, ms, r5) ← parseRegAndMemDecls fuel r4
      some (rs, { dataWidth := w, depth := hi + 1, name := name } :: ms, r5)
    | _ => none
  | _, ts => some ([], [], ts)

/-- Parse consecutive `wire` declarations. -/
def parseWireDecls : Nat → List VTok → Option (List VWireDecl × List VTok)
  | 0, ts => some ([], ts)
  | fuel + 1, .kw .kwWire :: r1 => do
    let (w, r2) ← parseOptRange r1
    let (name, r3) ← expectIdent r2
    let r4 ← expectTok .semi r3
    let (ws, r5) ← parseWireDecls fuel r4
    some ({ width := w, name := name } :: ws, r5)
  | _, ts => some ([], ts)

/-- Parse consecutive `assign lhs = rhs;` statements. -/
def parseAssigns : Nat → List VTok → Option (List VContAssign × List VTok)
  | 0, ts => some ([], ts)
  | fuel + 1, .kw .kwAssign :: r1 => do
    let (lhs, r2) ← expectIdent r1
    let r3 ← expectTok .eq r2
    let (rhs, r4) ← parseVExprTokens r3
    let r5 ← expectTok .semi r4
    let (as, r6) ← parseAssigns fuel r5
    some ({ lhs := lhs, rhs := rhs } :: as, r6)
  | _, ts => some ([], ts)

/-- Parse consecutive non-blocking register assignments `lhs <= rhs;` until `end`. -/
def parseRegUpdates : Nat → List VTok → Option (List VRegUpdate × List VTok)
  | _, .kw .kwEnd :: rest => some ([], rest)
  | 0, _ => none
  | fuel + 1, .ident lhs :: .ltEq :: r1 => do
    let (rhs, r2) ← parseVExprTokens r1
    let r3 ← expectTok .semi r2
    let (us, r4) ← parseRegUpdates fuel r3
    some ({ lhs := lhs, rhs := rhs } :: us, r4)
  | _, _ => none

/-- Parse consecutive synchronous memory-write `always` blocks:
    `always @(posedge clk) if (cond) mem[addr] <= data;` -/
def parseMemWrites : Nat → List VTok → Option (List VMemWrite × List VTok)
  | 0, ts => some ([], ts)
  | fuel + 1, .kw .kwAlways :: .at :: .lparen :: .kw .kwPosedge :: .ident "clk" :: .rparen ::
      .kw .kwIf :: .lparen :: r1 => do
    let (cond, r2) ← parseVExprTokens r1
    let r3 ← expectTok .rparen r2
    let (mem, r4) ← expectIdent r3
    let r5 ← expectTok .lbracket r4
    let (addr, r6) ← parseVExprTokens r5
    let r7 ← expectTok .rbracket r6
    let r8 ← expectTok .ltEq r7
    let (data, r9) ← parseVExprTokens r8
    let r10 ← expectTok .semi r9
    let (mws, r11) ← parseMemWrites fuel r10
    some ({ cond := cond, mem := mem, addr := addr, data := data } :: mws, r11)
  | _, ts => some ([], ts)

/-- Parse a complete Verilog-2005 module from a token stream. -/
def parseVModuleTokens (ts : List VTok) : Option VModule := do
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
      name := modName
      ports := ports
      regs := regs
      mems := mems
      wires := wires
      assigns := assigns
      resetStmts := resetStmts
      nextStmts := nextStmts
      memWrites := memWrites
    }
  else none

/-- Parse a complete Verilog-2005 module from source text. -/
def parseVerilogModule (src : String) : Option VModule :=
  (tokenizeString src).bind parseVModuleTokens

/-! ### 5. IEEE 1364-2005 Bit-Length, Signedness & Evaluation Semantics -/

/-- A dynamically-width-tagged bitvector value. -/
abbrev DynBV := Σ w : Nat, BitVec w

/-- Static declaration environment extracted from a `VModule`. -/
structure VTyEnv where
  /-- Width and signedness of a declared signal (port, reg, or wire). -/
  sig : String → Option (Nat × Bool)
  /-- `(depth, dataWidth)` of a declared memory array. -/
  mem : String → Option (Nat × Nat)

/-- Static type environment of a parsed `VModule`. All ports/regs/wires in this subset are unsigned. -/
def VModule.tyEnv (vm : VModule) : VTyEnv where
  sig name :=
    match vm.ports.find? (fun p => p.name == name) with
    | some p => some (p.width, false)
    | none =>
      match vm.regs.find? (fun r => r.name == name) with
      | some r => some (r.width, false)
      | none =>
        match vm.wires.find? (fun w => w.name == name) with
        | some w => some (w.width, false)
        | none => none
  mem name :=
    (vm.mems.find? (fun m => m.name == name)).map fun m => (m.depth, m.dataWidth)

/-- Dynamic evaluation environment for expressions. -/
structure VEnv where
  sig : String → Option DynBV
  mem : String → Nat → Option DynBV

/-- Resize a bitvector `x : BitVec w` to `targetW` bits using sign-extension if `signedExt` else zero-extension
    (IEEE 1364-2005 §5.4.1 / §5.5.1). -/
def resizeBV {w : Nat} (targetW : Nat) (signedExt : Bool) (x : BitVec w) : BitVec targetW :=
  if signedExt then x.signExtend targetW else x.zeroExtend targetW

/-- Replicate a `w`-bit vector `k` times (`{k{x}}`, IEEE 1364-2005 §5.1.14). -/
def bvReplicate {w : Nat} : (k : Nat) → BitVec w → BitVec (k * w)
  | 0, _ => (0#0).cast (Nat.zero_mul w).symm
  | k + 1, x => (x ++ bvReplicate k x).cast (by rw [Nat.succ_mul, Nat.add_comm])

/-- Self-determined bit-length `L(e)` per IEEE 1364-2005 Table 5-22. -/
def selfWidth (ty : VTyEnv) : VExpr → Option Nat
  | .ident s => (ty.sig s).bind fun (w, _) => if 0 < w then some w else none
  | .sizedLit w _ => if 0 < w then some w else none
  | .natLit _ => some 32
  | .unOp .bitNot x => selfWidth ty x
  | .unOp .logNot x => (selfWidth ty x).map fun _ => 1
  | .binOp .bitAnd x y | .binOp .bitOr x y | .binOp .bitXor x y
  | .binOp .add x y | .binOp .sub x y => do
    let wx ← selfWidth ty x
    let wy ← selfWidth ty y
    some (max wx wy)
  | .binOp .eq x y | .binOp .lt x y | .binOp .logAnd x y => do
    let _ ← selfWidth ty x
    let _ ← selfWidth ty y
    some 1
  | .binOp .shl x k | .binOp .lshr x k | .binOp .ashr x k => do
    let wx ← selfWidth ty x
    let _ ← selfWidth ty k
    some wx
  | .cond c t f => do
    let _ ← selfWidth ty c
    let wt ← selfWidth ty t
    let wf ← selfWidth ty f
    some (max wt wf)
  | .signed x => selfWidth ty x
  | .unsigned x => selfWidth ty x
  | .index s idx =>
    match ty.sig s with
    | some (w, _) =>
      if 1 < w then
        match idx with
        | .natLit i => if i < w then some 1 else none
        | _ => (selfWidth ty idx).map fun _ => 1
      else none
    | none =>
      match ty.mem s with
      | some (_, d) =>
        if 0 < d then (selfWidth ty idx).map fun _ => d else none
      | none => none
  | .slice s hi lo =>
    match ty.sig s with
    | some (w, _) => if 1 < w && lo ≤ hi && hi < w then some (hi - lo + 1) else none
    | none => none
  | .concat hi lo => do
    let wh ← selfWidth ty hi
    let wl ← selfWidth ty lo
    some (wh + wl)
  | .repl k x => do
    if 0 < k then
      let wx ← selfWidth ty x
      some (k * wx)
    else none

/-- Self-determined signedness per IEEE 1364-2005 §5.5.1. -/
def selfSigned (ty : VTyEnv) : VExpr → Option Bool
  | .ident s => (ty.sig s).map fun (_, sgn) => sgn
  | .sizedLit w _ => if 0 < w then some false else none
  | .natLit _ => some true
  | .unOp .bitNot x => selfSigned ty x
  | .unOp .logNot x => (selfSigned ty x).map fun _ => false
  | .binOp .bitAnd x y | .binOp .bitOr x y | .binOp .bitXor x y
  | .binOp .add x y | .binOp .sub x y => do
    let sx ← selfSigned ty x
    let sy ← selfSigned ty y
    some (sx && sy)
  | .binOp .eq x y | .binOp .lt x y | .binOp .logAnd x y => do
    let _ ← selfSigned ty x
    let _ ← selfSigned ty y
    some false
  | .binOp .shl x k | .binOp .lshr x k | .binOp .ashr x k => do
    let sx ← selfSigned ty x
    let _ ← selfSigned ty k
    some sx
  | .cond c t f => do
    let _ ← selfSigned ty c
    let st ← selfSigned ty t
    let sf ← selfSigned ty f
    some (st && sf)
  | .signed x => (selfSigned ty x).map fun _ => true
  | .unsigned x => (selfSigned ty x).map fun _ => false
  | .index s idx =>
    match ty.sig s with
    | some (w, _) =>
      if 1 < w then
        match idx with
        | .natLit i => if i < w then some false else none
        | _ => (selfSigned ty idx).map fun _ => false
      else none
    | none =>
      match ty.mem s with
      | some (_, d) => if 0 < d then (selfSigned ty idx).map fun _ => false else none
      | none => none
  | .slice s hi lo =>
    match ty.sig s with
    | some (w, _) => if 1 < w && lo ≤ hi && hi < w then some false else none
    | none => none
  | .concat hi lo => do
    let _ ← selfSigned ty hi
    let _ ← selfSigned ty lo
    some false
  | .repl k x =>
    if 0 < k then (selfSigned ty x).map fun _ => false else none

/-- Context-determined IEEE 1364-2005 expression evaluation at target width `ctxW` and signedness `ctxSigned`.
    Explicitly implements IEEE 1364-2005 §5.4.2 (context width propagation) and §5.5.1 (unsigned coercion of
    operands and shifts when either operand or outer context is unsigned, and self-determined isolation inside
    `$signed`, `$unsigned`, concatenation, replication, shift RHS, relational operands, and conditions). -/
def evalVExpr (ty : VTyEnv) (env : VEnv) (ctxW : Nat) (ctxSigned : Bool) : VExpr → Option (BitVec ctxW)
  | .ident s => do
    let (dw, ds) ← ty.sig s
    if 0 < dw then
      let ⟨vw, v⟩ ← env.sig s
      if h : vw = dw then
        some (resizeBV ctxW (ctxSigned && ds) (h ▸ v))
      else none
    else none
  | .sizedLit w v =>
    if 0 < w then
      some (resizeBV ctxW false (BitVec.ofNat w v))
    else none
  | .natLit n =>
    some (resizeBV ctxW ctxSigned (BitVec.ofNat 32 n))
  | .unOp .bitNot x => do
    let wx ← selfWidth ty x
    let sx ← selfSigned ty x
    let effW := max ctxW wx
    let effS := ctxSigned && sx
    let vx ← evalVExpr ty env effW effS x
    some (resizeBV ctxW effS (~~~ vx))
  | .unOp .logNot x => do
    let wx ← selfWidth ty x
    let sx ← selfSigned ty x
    let vx ← evalVExpr ty env wx sx x
    some (resizeBV ctxW false (BitVec.ofBool (vx == 0#wx)))
  | .binOp .bitAnd x y => do
    let wx ← selfWidth ty x; let wy ← selfWidth ty y
    let sx ← selfSigned ty x; let sy ← selfSigned ty y
    let effW := max ctxW (max wx wy)
    let effS := ctxSigned && sx && sy
    let vx ← evalVExpr ty env effW effS x
    let vy ← evalVExpr ty env effW effS y
    some (resizeBV ctxW effS (vx &&& vy))
  | .binOp .bitOr x y => do
    let wx ← selfWidth ty x; let wy ← selfWidth ty y
    let sx ← selfSigned ty x; let sy ← selfSigned ty y
    let effW := max ctxW (max wx wy)
    let effS := ctxSigned && sx && sy
    let vx ← evalVExpr ty env effW effS x
    let vy ← evalVExpr ty env effW effS y
    some (resizeBV ctxW effS (vx ||| vy))
  | .binOp .bitXor x y => do
    let wx ← selfWidth ty x; let wy ← selfWidth ty y
    let sx ← selfSigned ty x; let sy ← selfSigned ty y
    let effW := max ctxW (max wx wy)
    let effS := ctxSigned && sx && sy
    let vx ← evalVExpr ty env effW effS x
    let vy ← evalVExpr ty env effW effS y
    some (resizeBV ctxW effS (vx ^^^ vy))
  | .binOp .add x y => do
    let wx ← selfWidth ty x; let wy ← selfWidth ty y
    let sx ← selfSigned ty x; let sy ← selfSigned ty y
    let effW := max ctxW (max wx wy)
    let effS := ctxSigned && sx && sy
    let vx ← evalVExpr ty env effW effS x
    let vy ← evalVExpr ty env effW effS y
    some (resizeBV ctxW effS (vx + vy))
  | .binOp .sub x y => do
    let wx ← selfWidth ty x; let wy ← selfWidth ty y
    let sx ← selfSigned ty x; let sy ← selfSigned ty y
    let effW := max ctxW (max wx wy)
    let effS := ctxSigned && sx && sy
    let vx ← evalVExpr ty env effW effS x
    let vy ← evalVExpr ty env effW effS y
    some (resizeBV ctxW effS (vx - vy))
  | .binOp .eq x y => do
    let wx ← selfWidth ty x; let wy ← selfWidth ty y
    let sx ← selfSigned ty x; let sy ← selfSigned ty y
    let opW := max wx wy
    let opS := sx && sy
    let vx ← evalVExpr ty env opW opS x
    let vy ← evalVExpr ty env opW opS y
    some (resizeBV ctxW false (BitVec.ofBool (vx == vy)))
  | .binOp .lt x y => do
    let wx ← selfWidth ty x; let wy ← selfWidth ty y
    let sx ← selfSigned ty x; let sy ← selfSigned ty y
    let opW := max wx wy
    let opS := sx && sy
    let vx ← evalVExpr ty env opW opS x
    let vy ← evalVExpr ty env opW opS y
    let b := if opS then BitVec.slt vx vy else BitVec.ult vx vy
    some (resizeBV ctxW false (BitVec.ofBool b))
  | .binOp .logAnd x y => do
    let wx ← selfWidth ty x; let wy ← selfWidth ty y
    let sx ← selfSigned ty x; let sy ← selfSigned ty y
    let vx ← evalVExpr ty env wx sx x
    let vy ← evalVExpr ty env wy sy y
    some (resizeBV ctxW false (BitVec.ofBool (vx != 0#wx && vy != 0#wy)))
  | .binOp .shl x k => do
    let wx ← selfWidth ty x; let sx ← selfSigned ty x
    let wk ← selfWidth ty k; let sk ← selfSigned ty k
    let effW := max ctxW wx
    let effS := ctxSigned && sx
    let vx ← evalVExpr ty env effW effS x
    let vk ← evalVExpr ty env wk sk k
    some (resizeBV ctxW effS (vx <<< vk.toNat))
  | .binOp .lshr x k => do
    let wx ← selfWidth ty x; let sx ← selfSigned ty x
    let wk ← selfWidth ty k; let sk ← selfSigned ty k
    let effW := max ctxW wx
    let effS := ctxSigned && sx
    let vx ← evalVExpr ty env effW effS x
    let vk ← evalVExpr ty env wk sk k
    some (resizeBV ctxW effS (vx >>> vk.toNat))
  | .binOp .ashr x k => do
    let wx ← selfWidth ty x; let sx ← selfSigned ty x
    let wk ← selfWidth ty k; let sk ← selfSigned ty k
    let effW := max ctxW wx
    let effS := ctxSigned && sx
    let vx ← evalVExpr ty env effW effS x
    let vk ← evalVExpr ty env wk sk k
    let res := if effS then vx.sshiftRight vk.toNat else vx >>> vk.toNat
    some (resizeBV ctxW effS res)
  | .cond c t f => do
    let wc ← selfWidth ty c; let sc ← selfSigned ty c
    let wt ← selfWidth ty t; let st ← selfSigned ty t
    let wf ← selfWidth ty f; let sf ← selfSigned ty f
    let vc ← evalVExpr ty env wc sc c
    let effW := max ctxW (max wt wf)
    let effS := ctxSigned && st && sf
    let vr ← if vc != 0#wc then evalVExpr ty env effW effS t else evalVExpr ty env effW effS f
    some (resizeBV ctxW effS vr)
  | .signed x => do
    let wx ← selfWidth ty x; let sx ← selfSigned ty x
    let vx ← evalVExpr ty env wx sx x
    some (resizeBV ctxW ctxSigned vx)
  | .unsigned x => do
    let wx ← selfWidth ty x; let sx ← selfSigned ty x
    let vx ← evalVExpr ty env wx sx x
    some (resizeBV ctxW false vx)
  | .index s idx =>
    match ty.sig s with
    | some (dw, _) =>
      if 1 < dw then do
        let ⟨vw, v⟩ ← env.sig s
        if h : vw = dw then
          let i ← match idx with
            | .natLit n => some n
            | _ => do
              let wi ← selfWidth ty idx
              let si ← selfSigned ty idx
              let vi ← evalVExpr ty env wi si idx
              some vi.toNat
          if i < dw then
            some (resizeBV ctxW false (BitVec.ofBool ((h ▸ v).getLsbD i)))
          else none
        else none
      else none
    | none =>
      match ty.mem s with
      | some (depth, d) =>
        if 0 < d then do
          let wi ← selfWidth ty idx
          let si ← selfSigned ty idx
          let vi ← evalVExpr ty env wi si idx
          if vi.toNat < depth then
            let ⟨vw, v⟩ ← env.mem s vi.toNat
            if h : vw = d then
              some (resizeBV ctxW false (h ▸ v))
            else none
          else none
        else none
      | none => none
  | .slice s hi lo => do
    let (dw, _) ← ty.sig s
    if 1 < dw && lo ≤ hi && hi < dw then
      let ⟨vw, v⟩ ← env.sig s
      if h : vw = dw then
        let sub := (h ▸ v).extractLsb' lo (hi - lo + 1)
        some (resizeBV ctxW false sub)
      else none
    else none
  | .concat hi lo => do
    let wh ← selfWidth ty hi; let sh ← selfSigned ty hi
    let wl ← selfWidth ty lo; let sl ← selfSigned ty lo
    let vhi ← evalVExpr ty env wh sh hi
    let vlo ← evalVExpr ty env wl sl lo
    some (resizeBV ctxW false (vhi ++ vlo))
  | .repl k x =>
    if 0 < k then do
      let wx ← selfWidth ty x; let sx ← selfSigned ty x
      let vx ← evalVExpr ty env wx sx x
      some (resizeBV ctxW false (bvReplicate k vx))
    else none

/-- Self-determined evaluation of a `VExpr` at its own IEEE 1364-2005 width and signedness. -/
def evalVExprSelf (ty : VTyEnv) (env : VEnv) (e : VExpr) : Option (Σ w, Bool × BitVec w) := do
  let w ← selfWidth ty e
  let s ← selfSigned ty e
  let v ← evalVExpr ty env w s e
  some ⟨w, s, v⟩

/-! ### 6. Module-Level Simulation Semantics (`VState`, Settlement, Reset, Step, Multi-Cycle Run) -/

/-- Dynamic state of a Verilog-2005 module: register contents and memory arrays. -/
structure VState where
  regs : String → Option DynBV
  mems : String → Nat → Option DynBV

/-- Dynamic combinational wire (and output port) values. -/
abbrev VWireEnv := String → Option DynBV

/-- External input port values driven at a clock edge (excluding `clk` and `rst`). -/
abbrev VInputEnv := String → Option DynBV

/-- Assemble the expression evaluation environment from registers, wires, external inputs, and `rst`. -/
def mkVEnv (st : VState) (ws : VWireEnv) (inps : VInputEnv) (rst : Bool) : VEnv where
  sig name :=
    if name == "rst" then some ⟨1, BitVec.ofBool rst⟩
    else if name == "clk" then some ⟨1, 1#1⟩
    else match inps name with
      | some v => some v
      | none =>
        match st.regs name with
        | some v => some v
        | none => ws name
  mem := st.mems

/-- Declarative IEEE 1364-2005 continuous-assignment equilibrium: every `assign lhs = rhs;` holds simultaneously. -/
def IsSettled (vm : VModule) (st : VState) (inps : VInputEnv) (rst : Bool) (ws : VWireEnv) : Prop :=
  ∀ a ∈ vm.assigns, ∃ w v,
    vm.tyEnv.sig a.lhs = some (w, false) ∧
    evalVExpr vm.tyEnv (mkVEnv st ws inps rst) w false a.rhs = some v ∧
    ws a.lhs = some ⟨w, v⟩

/-- One round of evaluating all `assign` statements of `vm`. -/
def settleVStep (vm : VModule) (st : VState) (inps : VInputEnv) (rst : Bool) (ws : VWireEnv) : VWireEnv :=
  fun name =>
    match vm.assigns.find? (fun a => a.lhs == name) with
    | none => none
    | some a =>
      match vm.tyEnv.sig name with
      | none => none
      | some (w, _) =>
        (evalVExpr vm.tyEnv (mkVEnv st ws inps rst) w false a.rhs).map fun v => ⟨w, v⟩

/-- `k` rounds of combinational propagation starting from zero-initialized wires. -/
def settleVRounds (vm : VModule) (st : VState) (inps : VInputEnv) (rst : Bool) : Nat → VWireEnv
  | 0 => fun name => (vm.tyEnv.sig name).map fun (w, _) => ⟨w, 0#w⟩
  | k + 1 => settleVStep vm st inps rst (settleVRounds vm st inps rst k)

/-- Settled combinational wire and output port values (`vm.assigns.length + 1` rounds suffices for any acyclic DAG). -/
def settleVWires (vm : VModule) (st : VState) (inps : VInputEnv) (rst : Bool) : VWireEnv :=
  settleVRounds vm st inps rst (vm.assigns.length + 1)

/-- Evaluate a list of non-blocking register updates simultaneously in pre-edge environment `env`. -/
def evalRegUpdates (ty : VTyEnv) (env : VEnv) :
    List VRegUpdate → Option (List (String × DynBV))
  | [] => some []
  | u :: us => do
    let (w, _) ← ty.sig u.lhs
    let v ← evalVExpr ty env w false u.rhs
    let rest ← evalRegUpdates ty env us
    some ((u.lhs, ⟨w, v⟩) :: rest)

/-- Apply a list of synchronous memory writes in pre-edge environment `env`. -/
def applyMemWrites (ty : VTyEnv) (env : VEnv) :
    List VMemWrite → (String → Nat → Option DynBV) → Option (String → Nat → Option DynBV)
  | [], mems => some mems
  | mw :: mws, mems => do
    let (depth, d) ← ty.mem mw.mem
    let wc ← selfWidth ty mw.cond
    let sc ← selfSigned ty mw.cond
    let vc ← evalVExpr ty env wc sc mw.cond
    let mems' ←
      if vc != 0#wc then do
        let wa ← selfWidth ty mw.addr
        let sa ← selfSigned ty mw.addr
        let va ← evalVExpr ty env wa sa mw.addr
        if va.toNat < depth then do
          let vd ← evalVExpr ty env d false mw.data
          some (fun m idx => if m == mw.mem && idx == va.toNat then some ⟨d, vd⟩ else mems m idx)
        else none
      else some mems
    applyMemWrites ty env mws mems'

/-- One synchronous rising clock edge (`@(posedge clk)`) with reset flag `rst` and external inputs `inps`. -/
def stepVModule (vm : VModule) (rst : Bool) (inps : VInputEnv) (st : VState) : Option VState := do
  let ws := settleVWires vm st inps rst
  let env := mkVEnv st ws inps rst
  let stmts := if rst then vm.resetStmts else vm.nextStmts
  let regVals ← evalRegUpdates vm.tyEnv env stmts
  let mems' ← applyMemWrites vm.tyEnv env vm.memWrites st.mems
  some {
    regs := fun name =>
      match regVals.find? (fun p => p.1 == name) with
      | some (_, v) => some v
      | none => st.regs name
    mems := mems'
  }

/-- Synchronous reset clock edge (`rst = true`). -/
def resetVModule (vm : VModule) (inps : VInputEnv) (st : VState) : Option VState :=
  stepVModule vm true inps st

/-- Multi-cycle execution (`n` non-reset rising clock edges with cycle-indexed external inputs). -/
def runVModule (vm : VModule) : Nat → (Nat → VInputEnv) → VState → Option VState
  | 0, _, st => some st
  | n + 1, inps, st =>
    (stepVModule vm false (inps 0) st).bind (runVModule vm n (fun i => inps (i + 1)))

/-- Output port valuation of `vm` in state `st` under external inputs `inps` and reset `rst`. -/
def outputVModule (vm : VModule) (st : VState) (inps : VInputEnv) (rst : Bool) (port : String) : Option DynBV :=
  settleVWires vm st inps rst port

end PhysProofSoC.Verilog
