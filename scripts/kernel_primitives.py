"""Do the names a Lean kernel computes natively mean what the kernel assumes?

Lean kernels evaluate ``Nat.add``, ``Nat.mul`` and a dozen other functions with machine
arithmetic, and read number and string literals, **by name**. They assume that the export
comes from a benign Lean prelude. The Forge also accepts closures written by search loops,
where that assumption is not free: a file that defines ``Nat.add n m := 0`` lets the kernel
prove ``False`` with zero axioms (compare the "bad prelude" tests of the Lean Kernel Arena).

This guard removes the assumption instead of trusting a hash:

1. ``Nat`` and ``Bool`` must have exactly their canonical constructors. A file without ``Nat`` may
   not use the names of its constructors and functions for anything else, and the same holds for
   ``Bool``: ``nanoda_lib`` takes ``Nat.succ Nat.zero`` for 1 because of the names alone.
2. For functions with simple defining equations (``LAWS``) it writes a small *audit closure*:
   the file's own definitions with every accelerated name renamed, so that nothing is computed
   natively, plus one theorem per equation, stated for free variables. If the kernel accepts
   it, induction on numerals shows that native arithmetic agrees with the file. ``Nat.div`` and
   ``Nat.mod`` do not unfold for free variables. Their equations come with a proof by induction
   (``_division_proof``), written for the definitions of Lean v4.37.0. Nobody has to trust it:
   if it does not fit the file, the kernel refuses the audit closure. It makes both results
   provably equal, which is enough: a proof may replace a closed number by an equal one.
3. Accelerated functions without equations (``Nat.gcd``, ``Nat.land``, ...) are renamed in the
   closure that is checked, so the kernel has to use the file's own definition. This also holds
   for a ``Nat.div`` or ``Nat.mod`` that is not built from the parts the proof is about.
4. If string literals occur, their expansion ``String.ofList [Char.ofNat c, ...]`` has to be
   well typed. That is a closure of its own (``string_text``). Lean's ``Char`` rests on proofs such
   as ``55296 < 1114112``, so there the functions of step 2 may be computed natively. No step may
   rest on a later one: what steps 2 and 4 look at must not contain string literals itself.

Renaming a constant does not change what a file proves. The other names ``nanoda_lib`` knows are
harmless: it reduces ``Quot.lift`` only if a ``quot`` record declares it, and ``eagerReduce`` only
changes the order of evaluation.

The price: an honest proof that needs fast ``Nat.gcd`` or bit operations may be rejected.

One assumption no file can be checked for. ``nanoda_lib`` numbers open variables with 16 bits and
relies on a build that stops at an overflow. In any other build the numbers start again at 0, two
variables look the same, and ``False`` has a proof. A few definitions unfold to as many variables
as one likes, so the build itself has to be tested: ``counting_probe`` writes the texts for that.

Standard library only, ``KERNEL_AUTHORITY == 0``: this module gives no verdict of its own. A kernel
has to judge all these texts, and ``python -m forge.nanoda_fastpath`` does the whole check.
"""
from __future__ import annotations

import json
import re
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, Iterable, Iterator, List, Sequence, Set, Tuple, Union

KERNEL_AUTHORITY = 0
SCHEMA_KERNEL_PRIMITIVES = "physproof-kernel-primitives/v1"
AUDIT_PREFIX = "_forge_audit"

# Defining equations (left side, right side) over variables n, m. Terms: "n", "m", "0",
# ("s", t) successor, ("p", t) predecessor by recursion, (function, a, b), "true", "false",
# ("quot", k, x, y) and ("rest", k, x, y): subtract y from x at most k times, as long as y <= x.
LAWS: Dict[str, Tuple[Tuple[Any, Any], ...]] = {
    "Nat.add": ((("Nat.add", "n", "0"), "n"), (("Nat.add", "n", ("s", "m")), ("s", ("Nat.add", "n", "m")))),
    "Nat.sub": ((("Nat.sub", "n", "0"), "n"), (("Nat.sub", "n", ("s", "m")), ("p", ("Nat.sub", "n", "m")))),
    "Nat.mul": ((("Nat.mul", "n", "0"), "0"), (("Nat.mul", "n", ("s", "m")), ("Nat.add", ("Nat.mul", "n", "m"), "n"))),
    "Nat.pow": ((("Nat.pow", "n", "0"), ("s", "0")), (("Nat.pow", "n", ("s", "m")), ("Nat.mul", ("Nat.pow", "n", "m"), "n"))),
    "Nat.shiftLeft": (
        (("Nat.shiftLeft", "n", "0"), "n"),
        (("Nat.shiftLeft", "n", ("s", "m")), ("Nat.shiftLeft", ("Nat.mul", ("s", ("s", "0")), "n"), "m")),
    ),
    "Nat.beq": (
        (("Nat.beq", "0", "0"), "true"),
        (("Nat.beq", "0", ("s", "m")), "false"),
        (("Nat.beq", ("s", "n"), "0"), "false"),
        (("Nat.beq", ("s", "n"), ("s", "m")), ("Nat.beq", "n", "m")),
    ),
    "Nat.ble": (
        (("Nat.ble", "0", "0"), "true"),
        (("Nat.ble", "0", ("s", "m")), "true"),
        (("Nat.ble", ("s", "n"), "0"), "false"),
        (("Nat.ble", ("s", "n"), ("s", "m")), ("Nat.ble", "n", "m")),
    ),
    # x < k and 0 < y, so quot and rest never run out of steps
    "Nat.div": (
        (("Nat.div", "n", "0"), "0"),
        (("Nat.div", "n", ("s", "m")), ("quot", ("s", "n"), "n", ("s", "m"))),
    ),
    "Nat.mod": (
        (("Nat.mod", "0", "m"), "0"),
        (("Nat.mod", ("s", "n"), "0"), ("s", "n")),
        (("Nat.mod", ("s", "n"), ("s", "m")), ("rest", ("s", ("s", "n")), ("s", "n"), ("s", "m"))),
    ),
}
# What the proofs of these equations are about. If a part is missing, the function loses its special name.
_DIVISION_PARTS = (
    "Nat.sub", "Nat.ble", "Nat.le", "Nat.decLe", "Nat.decLt", "Nat.lt_succ_self", "Nat.div_rec_fuel_lemma", "Not",
    "Decidable", "Decidable.decide", "Decidable.reflects_decide", "Bool.Reflects", "dite",
)
PARTS: Dict[str, Tuple[str, ...]] = {
    "Nat.div": (*_DIVISION_PARTS, "Nat.div.go"),
    "Nat.mod": (*_DIVISION_PARTS, "Nat.modCore.go", "ite"),
}
# Computed natively by at least one Lean kernel, but without equations here.
UNVERIFIED = ("Nat.gcd", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftRight", "Nat.log2")
# What the expansion of a string literal is made of.
STRING_NAMES = ("String", "String.ofList", "List", "List.nil", "List.cons", "Char", "Char.ofNat")

_DECL_KEYS = ("def", "thm", "axiom", "opaque", "quot", "inductive")
_NAME_KEYS = ("name", "typeName", "induct", "ctor", "param", "pre")
_NAME_LIST_KEYS = ("all", "levelParams", "ctors")
_EXPR_KEYS = ("type", "value", "body", "fn", "arg", "struct", "rhs", "expr")
_LEVEL_KEYS = ("us", "sort", "succ", "max", "imax")

Name = Tuple[Union[str, int], ...]

# Made once: `json.dumps` with options makes a new encoder for each record, and there are millions of records.
_key = json.JSONEncoder(sort_keys=True).encode
_line = json.JSONEncoder(sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode


class KernelPrimitivesError(ValueError):
    """The export cannot be read, or refers to something it does not declare."""


@dataclass
class PrimitiveAudit:
    """What was found, and the texts a kernel has to accept. Without violations nothing is proved yet."""

    violations: List[str] = field(default_factory=list)
    law_checked: List[str] = field(default_factory=list)
    deaccelerated: List[str] = field(default_factory=list)
    nat_literals: bool = False
    string_literals: bool = False
    audit_text: str = ""  # the equations, with nothing accelerated; empty if none are needed
    audit_targets: List[str] = field(default_factory=list)
    string_text: str = ""  # the expansion of string literals, to be judged after the equations
    string_targets: List[str] = field(default_factory=list)
    kernel_text: str = ""  # the closure as it was read here, to be checked in place of the file

    def report(self) -> Dict[str, Any]:
        return {
            "schema": SCHEMA_KERNEL_PRIMITIVES,
            "kernel_authority": KERNEL_AUTHORITY,
            "violations": list(self.violations),
            "law_checked": list(self.law_checked),
            "deaccelerated": list(self.deaccelerated),
            "nat_literals": self.nat_literals,
            "string_literals": self.string_literals,
        }


def _name(dotted: str) -> Name:
    return tuple(dotted.split("."))


def _show(name: Name) -> str:
    return ".".join(str(part) for part in name)


def _parse(text: str) -> Iterator[Dict[str, Any]]:
    """The lines of an export as JSON. A key that occurs twice is an error, because readers
    disagree about which of the two counts."""

    def unique(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        if len(dict(pairs)) != len(pairs):
            raise KernelPrimitivesError(f"repeated key in {str(pairs)[:80]}")
        return dict(pairs)

    decode = json.JSONDecoder(object_pairs_hook=unique).decode
    for line in text.split("\n"):  # splitlines() would also cut at characters that may occur in strings
        if line.strip():
            yield decode(line)


# Which table the number under a key refers to: names (``in``), levels (``il``) or terms (``ie``).
_TABLE_OF = {
    **dict.fromkeys((*_NAME_KEYS, *_NAME_LIST_KEYS), "in"), **dict.fromkeys(_LEVEL_KEYS, "il"), **dict.fromkeys(_EXPR_KEYS, "ie"),
}
_LIST_KEYS = frozenset((*_NAME_LIST_KEYS, *_LEVEL_KEYS))


def _references(v: Any, key: str = "") -> List[Tuple[str, Any]]:
    """Every reference to a name (``in``), level (``il``) or term (``ie``) in a record."""
    found: List[Tuple[str, Any]] = []
    _collect_references(v, key, found)
    return found


def _collect_references(v: Any, key: str, found: List[Tuple[str, Any]]) -> None:
    if isinstance(v, dict):
        for k, x in v.items():
            if type(x) is not int:
                _collect_references(x, k, found)
            elif k in _TABLE_OF:  # most values are numbers, so this saves most of the calls
                found.append((_TABLE_OF[k], x))
    elif isinstance(v, list):
        key = key if key in _LIST_KEYS else ""
        for x in v:
            _collect_references(x, key, found)
    elif key in _TABLE_OF:
        found.append((_TABLE_OF[key], v))


class _Closure:
    """An export as Python objects. Equal names, levels and terms are stored once, as kernels demand."""

    def __init__(self, records: Iterable[Dict[str, Any]] = ()):
        self.records: List[Dict[str, Any]] = []
        self.names: List[Name] = [()]
        self.levels: List[Dict[str, Any]] = [{}]  # level 0 is zero
        self.exprs: List[Dict[str, Any]] = []
        self.decls: Dict[Name, Dict[str, Any]] = {}
        self.name_ids: Dict[Name, int] = {(): 0}
        self._ids: Dict[str, int] = {}
        for rec in records:
            self.read(rec)

    def read(self, rec: Dict[str, Any], key: str = "") -> None:
        tables = {"in": self.names, "il": self.levels, "ie": self.exprs}
        tag = next((t for t in tables if t in rec), "")
        body = {k: v for k, v in rec.items() if k != tag}
        key = key or (_key(body) if tag else "")  # `_intern` knows it already
        declared = [] if tag else self._declared(rec)
        numbered = not tag or rec[tag] == len(tables[tag])
        if len(body) != 1 or not numbered or key in self._ids or any(n in self.decls for n in declared):
            raise KernelPrimitivesError(f"malformed, misnumbered or repeated record {str(rec)[:80]}")
        for table, i in _references({} if "meta" in rec else body):
            if type(i) is not int or not 0 <= i < len(tables[table]):
                raise KernelPrimitivesError(f"reference to nothing in {str(rec)[:80]}")
        self.records.append(rec)
        self.decls.update(dict.fromkeys(declared, rec))
        if tag:
            self._ids[key] = rec[tag]
        if tag == "in":
            part = body["str"] if "str" in body else body["num"]
            name = self.names[part["pre"]] + (str(part["str"]) if "str" in body else int(part["i"]),)
            self.name_ids[name] = len(self.names)
            self.names.append(name)
        elif tag:
            tables[tag].append(body)

    def _declared(self, rec: Dict[str, Any]) -> List[Name]:
        if "inductive" in rec:
            return [self.names[x["name"]] for part in ("types", "ctors", "recs") for x in rec["inductive"][part]]
        return [self.names[rec[key]["name"]] for key in _DECL_KEYS if key in rec]

    # -- writing --------------------------------------------------------------
    def name(self, name: Name) -> int:
        if name not in self.name_ids:
            pre, last = self.name(name[:-1]), name[-1]
            part = {"num": {"pre": pre, "i": last}} if isinstance(last, int) else {"str": {"pre": pre, "str": last}}
            self.read({"in": len(self.names), **part})
        return self.name_ids[name]

    def _intern(self, tag: str, table: List[Dict[str, Any]], body: Dict[str, Any]) -> int:
        key = _key(body)
        if key not in self._ids:
            self.read({tag: len(table), **body}, key)
        return self._ids[key]

    def level(self, body: Dict[str, Any]) -> int:
        return self._intern("il", self.levels, body)

    def expr(self, body: Dict[str, Any]) -> int:
        return self._intern("ie", self.exprs, body)

    def const(self, dotted: str, *levels: int) -> int:
        return self.expr({"const": {"name": self.name(_name(dotted)), "us": list(levels)}})

    def app(self, fn: int, *args: int) -> int:
        for a in args:
            fn = self.expr({"app": {"fn": fn, "arg": a}})
        return fn

    def term(self, text: str, spelled: Dict[str, str]) -> int:
        """Read ``(f a b)``, ``(fun x T t)``, ``(all x T t)`` for a product, and ``Prop``. ``c:0`` and ``c:1``
        are constants at universe level 0 and 1. ``spelled`` gives the names used in this closure."""
        tokens = iter(re.findall(r"[()]|[^\s()]+", text))

        def tree(token: str) -> Any:
            return [tree(t) for t in iter(lambda: next(tokens), ")")] if token == "(" else token

        def build(t: Any, scope: Tuple[str, ...]) -> int:
            if isinstance(t, list) and t[0] in ("fun", "all"):
                kind, (_, x, ty, body) = "lam" if t[0] == "fun" else "forallE", t
                names = {"name": self.name((x,)), "type": build(ty, scope), "body": build(body, (x, *scope))}
                return self.expr({kind: {**names, "binderInfo": "default"}})
            if isinstance(t, list):
                return self.app(*(build(x, scope) for x in t))
            if t in scope:
                return self.expr({"bvar": scope.index(t)})
            if t == "Prop":
                return self.expr({"sort": 0})
            name, _, level = t.partition(":")
            return self.const(spelled.get(name, name), *([self.level({"succ": 0}) if level == "1" else 0] if level else []))

        return build(tree(next(tokens)), ())

    def theorem(self, dotted: str, statement: str, proof: str, spelled: Dict[str, str]) -> str:
        me, ty, val = self.name(_name(dotted)), self.term(statement, spelled), self.term(proof, spelled)
        self.read({"thm": {"all": [me], "levelParams": [], "name": me, "type": ty, "value": val}})
        return dotted

    def text(self) -> str:
        out = "".join(_line(r) + "\n" for r in self.records)
        try:
            out.encode("utf-8")
        except UnicodeEncodeError as exc:
            raise KernelPrimitivesError("unreadable export: a string contains half a character") from exc
        return out

    # -- reading --------------------------------------------------------------
    @staticmethod
    def children(body: Dict[str, Any]) -> List[int]:
        """Immediate subterms of an expression record."""
        payload = next(iter(body.values()))
        return [payload[k] for k in _EXPR_KEYS if k in payload] if isinstance(payload, dict) else []

    def cone(self, names: Iterable[Name]) -> List[Dict[str, Any]]:
        """Records of everything the given declarations depend on, in file order."""
        wanted: Set[int] = set()
        seen: Set[int] = set()
        todo = list(names)
        while todo:
            name = todo.pop()
            rec = self.decls.get(name)
            if rec is None:
                raise KernelPrimitivesError(f"{_show(name)!r} is used but not declared")
            if id(rec) in wanted:
                continue
            wanted.add(id(rec))
            stack = [i for table, i in _references(rec) if table == "ie"]
            while stack:
                i = stack.pop()
                if i in seen:
                    continue
                seen.add(i)
                body = self.exprs[i]
                if "const" in body:
                    todo.append(self.names[body["const"]["name"]])
                stack += self.children(body)
        return [r for r in self.records if id(r) in wanted]

    def extract(self, decls: Iterable[Dict[str, Any]], rename: Dict[Name, Name]) -> "_Closure":
        """A closure with only these declarations, numbered from scratch, with some constants renamed."""
        out = _Closure(r for r in self.records if "meta" in r)
        done: Dict[int, int] = {}

        def name(i: int) -> int:
            return out.name(rename.get(self.names[i], self.names[i]))

        def level(i: int) -> int:
            return out.level({k: convert(k, v) for k, v in self.levels[i].items()}) if i else 0

        def convert(key: str, v: Any) -> Any:
            if isinstance(v, dict):
                return {k: convert(k, x) for k, x in v.items()}
            if isinstance(v, list):
                if key in _NAME_LIST_KEYS and all(isinstance(x, int) for x in v):
                    return [name(x) for x in v]
                return [level(x) if key in _LEVEL_KEYS else convert(key, x) for x in v]
            if key in _NAME_KEYS:
                return name(v)
            if key in _LEVEL_KEYS:
                return level(v)
            return expr(v) if key in _EXPR_KEYS else v

        def expr(root: int) -> int:
            stack = [root]  # children first; terms are too deep for recursion
            while stack:
                i = stack[-1]
                todo = [c for c in self.children(self.exprs[i]) if c not in done] if i not in done else []
                if todo:
                    stack += todo
                    continue
                if i not in done:
                    done[i] = out.expr({k: convert(k, v) for k, v in self.exprs[i].items()})
                stack.pop()
            return done[root]

        for rec in decls:
            out.read({k: convert(k, v) for k, v in rec.items()})
        return out


def read_records(text: str) -> List[Dict[str, Any]]:
    """The records of an export, once their numbering and all their references have been checked."""
    return _Closure(_parse(text)).records


def _enum_problem(c: _Closure, name: str, ctors: Sequence[Tuple[str, bool]]) -> str:
    """Empty if ``name : Type`` has exactly these constructors, each ``name`` or ``name -> name``."""
    rec = c.decls[_name(name)].get("inductive", {"types": []})
    if [c.names[t["name"]] for t in rec["types"]] != [_name(name)]:
        return f"{name} is not an inductive type of its own"
    if c.levels[c.exprs[rec["types"][0]["type"]].get("sort", 0)] != {"succ": 0}:  # so it has no parameters
        return f"{name} is not in Type"
    found = [_show(c.names[x["name"]]) for x in rec["ctors"]]
    if found != [f"{name}.{short}" for short, _ in ctors]:
        return f"{name} has the constructors {found}"
    me = c.const(name)
    for x, (short, recursive) in zip(rec["ctors"], ctors):
        arrow = c.exprs[x["type"]].get("forallE", {})
        if (arrow.get("type"), arrow.get("body")) != (me, me) if recursive else x["type"] != me:
            return f"{name}.{short} has the wrong type"
    return ""


def _spell(t: Any) -> str:
    """A term of ``LAWS`` in the notation of ``_Closure.term``."""
    if isinstance(t, str):
        return {"0": "Nat.zero", "true": "Bool.true", "false": "Bool.false"}.get(t, t)
    head, args = t[0], [_spell(x) for x in t[1:]]
    if head == "p":  # by the recursor of the file's own Nat
        return f"(Nat.rec:1 (fun _ Nat Nat) Nat.zero (fun k Nat (fun _ Nat k)) {args[0]})"
    if head in ("quot", "rest"):
        steps, x, y = args
        less, more = _DIVISION[head]
        body = f"(Bool.rec:1 (fun _ Bool Nat) {less('x_')} {more(f'(r_ (Nat.sub x_ {y}))')} (Nat.ble {y} x_))"
        step = f"(fun k_ Nat (fun r_ (all _ Nat Nat) (fun x_ Nat {body})))"
        return f"(Nat.rec:1 (fun _ Nat (all _ Nat Nat)) (fun x_ Nat {less('x_')}) {step} {steps} {x})"
    return f"({'Nat.succ' if head == 's' else head} {' '.join(args)})"


# The result if x < y, and what one subtraction adds to the result for x - y.
_DIVISION = {"quot": (lambda x: "Nat.zero", lambda r: f"(Nat.succ {r})"), "rest": (lambda x: x, lambda r: r)}
_PREDICATE = "(all _ Nat Prop)"


def _division_lemmas(kind: str, go: str) -> Iterator[Tuple[str, str, str]]:
    """Name, statement and proof: the file's loop ``go`` computes ``quot`` or ``rest``."""
    # Case distinction on a decision
    false, true = (f"(all r (Bool.Reflects Bool.{b} c) (S (Decidable.intro c Bool.{b} r)))" for b in ("false", "true"))
    on_bool = f"(Bool.rec:0 (fun b Bool (all r (Bool.Reflects b c) (S (Decidable.intro c b r)))) hf ht b)"
    yield (
        "cases",
        f"(all c Prop (all S (all _ (Decidable c) Prop) (all _ {false} (all _ {true} (all d (Decidable c) (S d))))))",
        f"(fun c Prop (fun S (all _ (Decidable c) Prop) (fun hf {false} (fun ht {true} (fun d (Decidable c) "
        f"(Decidable.rec:0 c S (fun b Bool {on_bool}) d))))))",
    )
    # Nothing is less than zero
    trivial, proof = "(all p Prop (all _ p p))", "(fun p Prop (fun q p q))"
    motive = f"(Nat.rec:1 (fun _ Nat Prop) G (fun _ Nat (fun _ Prop {trivial})) m)"
    below = "(Nat.le (Nat.succ x) {})".format
    yield (
        "no_steps_left",
        f"(all x Nat (all G Prop (all _ {below('Nat.zero')} G)))",
        f"(fun x Nat (fun G Prop (fun h {below('Nat.zero')} (Nat.le.rec (Nat.succ x) "
        f"(fun m Nat (fun _ {below('m')} {motive})) {proof} (fun m Nat (fun _ {below('m')} (fun _ {motive} {proof}))) Nat.zero h))))",
    )

    # Induction on the number of steps k
    def claim(k: str, x: str = "x") -> str:
        return f"(all P {_PREDICATE} (all _ (P {_spell((kind, k, x, 'y'))}) (P ({go} y hy {k} {x} h))))"

    positive = "(Nat.le (Nat.succ Nat.zero) y)"
    all_x = "(all x Nat (all h {} {}))".format
    fuel = "(Nat.div_rec_fuel_lemma x y k hy r h)"
    less, more = _DIVISION[kind]
    again = more(f"({go} y hy k (Nat.sub x y) {fuel})")
    loop = f"(dite:1 Nat (Nat.le y x) d (fun r (Nat.le y x) {again}) (fun _ (Not (Nat.le y x)) {less('x')}))"
    step = _by_cases(kind, "k", "x", "y", loop, f"(ih (Nat.sub x y) {fuel} (fun v Nat (P {more('v')})) p)")
    yield (
        "go",
        f"(all y Nat (all hy {positive} (all k Nat {all_x(below('k'), claim('k'))})))",
        f"(fun y Nat (fun hy {positive} (fun k Nat (Nat.rec:0 (fun k Nat {all_x(below('k'), claim('k'))}) "
        f"(fun x Nat (fun h {below('Nat.zero')} ({AUDIT_PREFIX}.{kind}.no_steps_left x {claim('Nat.zero')} h))) "
        f"(fun k Nat (fun ih {all_x(below('k'), claim('k'))} (fun x Nat (fun h {below('(Nat.succ k)')} "
        f"(fun P {_PREDICATE} {step}))))) k))))",
    )


def _by_cases(kind: str, k: str, x: str, y: str, value: str, if_true: str) -> str:
    """Proof of ``P (quot (k+1) x y) -> P value`` by deciding y <= x. ``value`` depends on the decision ``d``,
    and ``if_true`` proves the case y <= x from ``r : y <= x`` and ``p``. For x < y both sides are equal."""
    le, (less, more) = f"(Nat.le {y} {x})", _DIVISION[kind]
    again = more(_spell((kind, k, f"(Nat.sub {x} {y})", y)))
    both = f"(P (Bool.rec:1 (fun _ Bool Nat) {less(x)} {again} (Decidable.decide {le} d)))"
    return (
        f"({AUDIT_PREFIX}.{kind}.cases {le} (fun d (Decidable {le}) (all _ {both} (P {value}))) "
        f"(fun r (Bool.Reflects Bool.false {le}) (fun p (P {less(x)}) p)) "
        f"(fun r (Bool.Reflects Bool.true {le}) (fun p (P {again}) {if_true})) (Nat.decLe {y} {x}))"
    )


def _division_proof(function: str, claim: Callable[[str], str]) -> str:
    """Proof of the equation with ``quot`` or ``rest``. ``claim(m)`` is that equation for m."""
    kind = "quot" if function == "Nat.div" else "rest"

    def case(m: str) -> str:
        y = f"(Nat.succ {m})"
        positive = f"(Decidable.reflects_decide (Nat.le (Nat.succ Nat.zero) {y}) (Nat.decLt Nat.zero {y}))"
        if kind == "quot":
            start = _spell(("quot", ("s", "n"), "n", y))
            return f"(fun p (P {start}) ({AUDIT_PREFIX}.quot.go {y} {positive} (Nat.succ n) n (Nat.lt_succ_self n) P p))"
        x = "(Nat.succ n)"  # Nat.mod asks y <= x once more before it starts the loop
        rest = f"{y} {positive} {x} (Nat.sub {x} {y}) (Nat.div_rec_fuel_lemma {x} {y} {x} {positive} r (Nat.lt_succ_self {x}))"
        le = f"(Nat.le {y} {x})"
        loop = f"(dite:1 Nat {le} d (fun r {le} (Nat.modCore.go {rest})) (fun _ (Not {le}) {x}))"
        return _by_cases("rest", x, x, y, f"(ite:1 Nat {le} d {loop} {x})", f"({AUDIT_PREFIX}.rest.go {rest} P p)")

    # Whether 0 < m + 1 is only computed for a number that is visibly 1 or more than 1
    return (
        f"(fun P {_PREDICATE} (fun n Nat (fun m Nat (Nat.rec:0 (fun m Nat {claim('m')}) {case('Nat.zero')} "
        f"(fun m Nat (fun _ {claim('m')} {case('(Nat.succ m)')})) m))))"
    )


def _add_law_theorems(c: _Closure, function: str, spelled: Dict[str, str]) -> List[str]:
    """Append the equations of ``function``; ``spelled`` gives the names used in this closure."""
    predicate = "(all _ Bool Prop)" if function in ("Nat.beq", "Nat.ble") else _PREDICATE
    if function in PARTS:
        kind, go = ("quot", "Nat.div.go") if function == "Nat.div" else ("rest", "Nat.modCore.go")
        for lemma, statement, proof in _division_lemmas(kind, go):
            c.theorem(f"{AUDIT_PREFIX}.{kind}.{lemma}", statement, proof, spelled)
    added = []
    for k, (left, right) in enumerate(LAWS[function]):
        claim = lambda m: re.sub(r"\bm\b", m, f"(all _ (P {_spell(right)}) (P {_spell(left)}))")
        proof = f"(fun P {predicate} (fun n Nat (fun m Nat (fun h (P {_spell(right)}) h))))"
        if right[0] in _DIVISION:  # does not unfold
            proof = _division_proof(function, claim)
        statement = f"(all P {predicate} (all n Nat (all m Nat {claim('m')})))"
        added.append(c.theorem(f"{AUDIT_PREFIX}.{function}.law{k}", statement, proof, spelled))
    return added


def _add_string_theorems(c: _Closure) -> List[str]:
    """``String.ofList []`` and ``String.ofList (Char.ofNat k :: l)`` are strings."""
    added = []
    for k, chars in enumerate(("(List.nil:0 Char)", "(List.cons:0 Char (Char.ofNat k) l)")):
        word = f"(P (String.ofList {chars}))"
        frame = "({0} P (all _ String Prop) ({0} k Nat ({0} l (List:0 Char) ({0} h {1} {2}))))".format
        added.append(c.theorem(f"{AUDIT_PREFIX}.String.law{k}", frame("all", word, word), frame("fun", word, "h"), {}))
    return added


def _fresh_names(c: _Closure) -> Dict[Name, Name]:
    """A new, unaccelerated name for every accelerated one."""
    out: Dict[Name, Name] = {}
    for name in map(_name, (*LAWS, *UNVERIFIED)):
        last = f"{name[-1]}_as_defined_here"
        while name[:-1] + (last,) in c.name_ids:
            last += "_"
        out[name] = name[:-1] + (last,)
    return out


def _prepare(text: str, audit: PrimitiveAudit) -> None:
    c = _Closure(_parse(text))
    has = lambda dotted: _name(dotted) in c.decls
    audit.nat_literals = any("natVal" in e for e in c.exprs)
    audit.string_literals = any("strVal" in e for e in c.exprs)
    lawful = [n for n in LAWS if has(n) and all(map(has, PARTS.get(n, ())))]

    if audit.nat_literals and not has("Nat"):
        audit.violations.append("number literals are used but Nat is not declared")
    for name in ("Nat.zero", "Nat.succ", "Bool.false", "Bool.true", *LAWS, *UNVERIFIED):
        owner = name.partition(".")[0]
        if has(name) and not has(owner):
            audit.violations.append(f"{name} is declared but {owner} is not")
    if has("Nat"):
        audit.violations += filter(None, [_enum_problem(c, "Nat", (("zero", False), ("succ", True)))])
    if has("Bool"):
        audit.violations += filter(None, [_enum_problem(c, "Bool", (("false", False), ("true", False)))])
    if audit.violations:
        return

    fresh = _fresh_names(c)
    audit.law_checked = lawful
    audit.deaccelerated = [n for n in (*LAWS, *UNVERIFIED) if has(n) and n not in lawful]
    slow = {_name(n): fresh[_name(n)] for n in audit.deaccelerated}

    def part(roots: Iterable[str], rename: Dict[Name, Name]) -> _Closure:
        small = c.extract(c.cone(map(_name, roots)), rename)
        if any("strVal" in e for e in small.exprs):
            raise KernelPrimitivesError("numbers or strings are defined with string literals")
        return small

    if lawful:
        small = part([*lawful, *(x for n in lawful for x in PARTS.get(n, ()))], fresh)
        for n in lawful:
            audit.audit_targets += _add_law_theorems(small, n, {d: _show(fresh[_name(d)]) for d in LAWS})
        audit.audit_text = small.text()
    if audit.string_literals:
        small = part(STRING_NAMES, slow)
        audit.string_targets = _add_string_theorems(small)
        audit.string_text = small.text()
    if slow:
        c = c.extract([r for r in c.records if any(k in r for k in _DECL_KEYS)], slow)
    audit.kernel_text = c.text()


def prepare_primitive_audit(text: str) -> PrimitiveAudit:
    """Static checks, plus the texts whose acceptance by a kernel makes its shortcuts sound."""
    audit = PrimitiveAudit()
    try:
        _prepare(text, audit)
    except KernelPrimitivesError as exc:
        audit.violations.append(str(exc))
    except (LookupError, TypeError, ValueError, AttributeError, StopIteration, RecursionError) as exc:
        audit.violations.append(f"unreadable export: {exc!r}"[:300])
    return audit


def counting_probe(honest: bool, bits: int = 16) -> Tuple[str, str]:
    """A closure to test a kernel build with, and the name of its only theorem.

    The theorem: if ``a -> a`` holds for all a, b, so does ``a -> b``, where 2^bits - 1 unused variables lie between a and
    b. A kernel that counts them with that many bits and starts again at 0 mixes up a and b and agrees. The ``honest``
    text ends in ``a -> a`` both times. A sound build has to accept that one, or its refusal of the other means nothing.
    """
    c = _Closure([{"meta": {
        "exporter": {"name": "physproof-forge/counting-probe", "version": "1"},
        "format": {"version": "3.1.0"},
        "lean": {"githash": "", "version": "none"},
    }}])

    def define(name: str, body: str) -> str:  # a proposition about the proposition p
        me, ty, val = c.name((name,)), c.term("(all p Prop Prop)", {}), c.term(f"(fun p Prop {body})", {})
        c.read({"def": {"all": [me], "hints": "abbrev", "levelParams": [], "name": me, "safety": "safe", "type": ty, "value": val}})
        return name

    def far(side: str) -> str:  # p behind 2^bits - 1 variables; each definition doubles their number
        first = 2 ** (bits // 2) - 1
        last = define(f"{side}0", "(all x Prop " * first + "p" + ")" * first)
        for k in range(1, bits - bits // 2 + 1):
            last = define(f"{side}{k}", f"(all x Prop ({last} ({last} p)))")
        return last

    same, other = define("Same", "(all x Prop (all _ p p))"), define("Other", "(all x Prop (all _ p x))")
    given = f"(all x Prop ({far('Left')} ({same} x)))"
    claim = f"(all x Prop ({far('Right')} ({same if honest else other} x)))"
    c.theorem("claim", f"(all _ {given} {claim})", f"(fun h {given} h)", {})
    return c.text(), "claim"
