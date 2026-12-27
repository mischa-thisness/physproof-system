#!/usr/bin/env python3
"""Layer 1 Indigenous Epistemic Gate: Pure-Python lean4export 3.1.0 NDJSON Binder & Target-Type Digest Auditor.

Ratified by Executive Council CNL-20261209-F1FD (zero NoCompiler IP, zero unsafe, zero TOML mirror,
zero Lean execution, 0 B Wasm closure bloat).

Audits every exported `lean4export 3.1.0` `.ndjson.gz` proof closure in `physproof-system`:
  1. Verifies strict safety & standard axioms (`<= {propext, Classical.choice, Quot.sound}`, 0 unsafe decls).
  2. Recursively unfolds user `def`/`abbrev` with their arguments, `And`/`Prod`/`Exists`/`Subtype`, functions from
     types that are visibly inhabited, and 1-constructor `structure` fields in hypothesis binder positions to reject:
       - vacuous contradictions (`False`, `Empty`, `PEmpty`, `Not True`), even smuggled inside helper defs/structs;
       - leaked internal static-checker hypotheses (`checkBlockCt`, `checkBlockCtOk`)
         on non-soundness headline theorems;
       - vacuous conclusions (`True`, `Exists _ True`, syntactic `a = a`) and restated hypotheses (`P -> P`).
  3. Computes alpha-invariant canonical SHA-256 digests of BOTH the target theorem type (`target_type_sha256`)
     and its transitive `PhysProof*` definition cone, private definitions included (`target_type_cone_sha256`), ignoring alpha-renamable
     binder names so benign variable renames produce 0% false-positive churn while any semantic signature or
     upstream helper-definition drift fails closed against `scripts/headline_signature_pins.json`.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
import hashlib
import json
import os
import pathlib
import sys
import time
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
DEFAULT_PINS_PATH = REPO_ROOT / "scripts" / "headline_signature_pins.json"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
SUPPORTED_TIERS = frozenset({"kernel_pure", "zero_axiom"})
DEFAULT_TIER = "kernel_pure"


def resolve_entry_tier(spec: dict[str, Any] | None = None, cli_tier: str = DEFAULT_TIER) -> str:
    """Resolve effective audit tier from CLI `--tier` and optional per-entry config."""
    if cli_tier not in SUPPORTED_TIERS:
        raise ValueError(f"Unsupported tier {cli_tier!r} (expected one of {sorted(SUPPORTED_TIERS)})")
    if cli_tier == "zero_axiom":
        return "zero_axiom"
    if spec is not None:
        audit_tier = spec.get("audit_tier")
        if audit_tier is not None:
            if audit_tier not in SUPPORTED_TIERS:
                raise ValueError(
                    f"Unsupported per-entry audit_tier {audit_tier!r} "
                    f"(expected one of {sorted(SUPPORTED_TIERS)})"
                )
            return str(audit_tier)
        if spec.get("tier") == "zero_axiom":
            return "zero_axiom"
    return "kernel_pure"

# Soundness meta-theorems whose mathematical statement legitimately quantifies over a checker returning true/some.
ALLOWED_CHECKER_SOUNDNESS_META_THEOREMS = frozenset(
    {
        "PhysProofISA.ConstTime.checkBlockCt_trace_sound",
    }
)

# Internal checker/oracle predicates that must NEVER appear as unverified hypotheses on concrete headline theorems.
FORBIDDEN_CHECKER_HYP_CONSTS = frozenset(
    {
        "PhysProofISA.ConstTime.checkBlockCt",
        "PhysProofISA.ConstTime.checkBlockCtOk",
    }
)

VACUOUS_FALSE_CONSTS = frozenset({"False", "Empty", "PEmpty"})
CONJUNCTIVE_CONSTS = frozenset({"And", "Prod", "PProd"})
EXISTENTIAL_CONSTS = frozenset({"Exists", "Sigma", "PSigma", "Subtype"})
# Types with a value for all arguments. `_is_inhabited` finds that for other types in their constructors.
INHABITED_CONSTS = frozenset({"Nat", "Bool", "Char", "String", "BitVec"})
# Lean calls a private definition `_private.<module>.0.<name>`.
CONE_PREFIXES = ("PhysProof", "_private.PhysProof")


def _format_name_segment(seg: str) -> str:
    """Escape a Lean `Name.str` segment containing `.`, `«`, `»`, or empty string."""
    if not seg or "." in seg or "«" in seg or "»" in seg:
        return f"«{seg}»"
    return seg


class NdjsonExport:
    """Parsed in-memory representation of a lean4export 3.1.0 NDJSON file."""

    def __init__(self) -> None:
        self.format_version: str = ""
        self.names: dict[int, str] = {0: ""}
        self.name_segments: dict[int, tuple[tuple[str, Any], ...]] = {0: ()}
        self.levels: dict[int, Any] = {0: ("zero",)}
        self.exprs: dict[int, tuple[str, Any]] = {}
        self.thms: dict[str, dict[str, Any]] = {}
        self.defs: dict[str, dict[str, Any]] = {}
        self.inductives: dict[str, dict[str, Any]] = {}
        self.axioms: dict[str, dict[str, Any]] = {}
        self.opaques: dict[str, dict[str, Any]] = {}
        self.quots: dict[str, dict[str, Any]] = {}
        self.unsafe_decls: list[str] = []
        self.unknown_expr_kinds: list[str] = []
        self.duplicate_decls: list[str] = []
        self.schema_violations: list[str] = []
        self._loose: dict[int, int] = {}
        self._fresh_id: int | None = None

    @classmethod
    def load_bytes(cls, raw: bytes) -> "NdjsonExport":
        exp = cls()
        kind_keys = frozenset({"meta", "in", "il", "ie", "thm", "def", "axiom", "opaque", "quot", "inductive"})
        for lineno, raw_line in enumerate(raw.splitlines(), start=1):
            if not raw_line:
                continue
            obj = json.loads(raw_line)
            if not isinstance(obj, dict):
                exp.schema_violations.append(f"L{lineno}:non_object")
                continue
            matched_kinds = kind_keys.intersection(obj.keys())
            if len(matched_kinds) != 1:
                exp.schema_violations.append(f"L{lineno}:nanoda_96_multi_kind:{sorted(matched_kinds)}")
                continue
            rec_kind = next(iter(matched_kinds))
            if rec_kind in ("meta", "thm", "def", "axiom", "opaque", "quot", "inductive") and len(obj) != 1:
                exp.schema_violations.append(f"L{lineno}:nanoda_96_extra_keys:{rec_kind}:{sorted(obj.keys())}")
                continue
            if "in" in obj:
                idx = obj["in"]
                if "str" in obj:
                    pre_id = obj["str"]["pre"]
                    pre = exp.names.get(pre_id, "")
                    s = obj["str"]["str"]
                    fs = _format_name_segment(s)
                    exp.names[idx] = f"{pre}.{fs}" if pre else fs
                    exp.name_segments[idx] = exp.name_segments.get(pre_id, ()) + (("str", s),)
                elif "num" in obj:
                    pre_id = obj["num"]["pre"]
                    pre = exp.names.get(pre_id, "")
                    i = obj["num"]["i"]
                    exp.names[idx] = f"{pre}.{i}" if pre else str(i)
                    exp.name_segments[idx] = exp.name_segments.get(pre_id, ()) + (("num", i),)
            elif "il" in obj:
                idx = obj["il"]
                if "succ" in obj:
                    exp.levels[idx] = ("succ", obj["succ"])
                elif "max" in obj:
                    exp.levels[idx] = ("max", obj["max"][0], obj["max"][1])
                elif "imax" in obj:
                    exp.levels[idx] = ("imax", obj["imax"][0], obj["imax"][1])
                elif "param" in obj:
                    exp.levels[idx] = ("param", obj["param"])
            elif "ie" in obj:
                idx = obj["ie"]
                matched = False
                for kind in ("app", "lam", "forallE", "letE", "const", "bvar", "sort", "proj", "natVal", "strVal", "mdata"):
                    if kind in obj:
                        exp.exprs[idx] = (kind, obj[kind])
                        matched = True
                        break
                if not matched:
                    extra_keys = sorted(k for k in obj.keys() if k != "ie")
                    exp.unknown_expr_kinds.append(f"ie:{idx}:{extra_keys}")
            elif "thm" in obj:
                t = obj["thm"]
                name = exp.names[t["name"]]
                if name in exp.thms or name in exp.defs or name in exp.axioms:
                    exp.duplicate_decls.append(name)
                exp.thms[name] = t
            elif "def" in obj:
                d = obj["def"]
                name = exp.names[d["name"]]
                if name in exp.thms or name in exp.defs or name in exp.axioms:
                    exp.duplicate_decls.append(name)
                exp.defs[name] = d
                if d.get("safety", "safe") != "safe":
                    exp.unsafe_decls.append(f"def:{name}({d.get('safety')})")
            elif "inductive" in obj:
                ind = obj["inductive"]
                for ty in ind.get("types", []):
                    tname = exp.names[ty["name"]]
                    if tname in exp.inductives:
                        exp.duplicate_decls.append(tname)
                    exp.inductives[tname] = {
                        "type_rec": ty,
                        "ctors": ind.get("ctors", []),
                        "numParams": ty.get("numParams", 0),
                        "isUnsafe": bool(ty.get("isUnsafe", False)),
                    }
                    if ty.get("isUnsafe"):
                        exp.unsafe_decls.append(f"inductive:{tname}")
            elif "axiom" in obj:
                ax = obj["axiom"]
                name = exp.names[ax["name"]]
                if name in exp.axioms or name in exp.thms or name in exp.defs:
                    exp.duplicate_decls.append(name)
                exp.axioms[name] = ax
                if ax.get("isUnsafe"):
                    exp.unsafe_decls.append(f"axiom:{name}")
            elif "opaque" in obj:
                op = obj["opaque"]
                name = exp.names[op["name"]]
                exp.opaques[name] = op
                if op.get("isUnsafe"):
                    exp.unsafe_decls.append(f"opaque:{name}")
            elif "quot" in obj:
                q = obj["quot"]
                name = exp.names[q["name"]]
                exp.quots[name] = q
            elif "meta" in obj:
                exp.format_version = obj["meta"].get("format", {}).get("version", "")
        return exp

    def level_canon(self, lid: int, cache: dict[int, str]) -> str:
        if lid in cache:
            return cache[lid]
        node = self.levels.get(lid, ("zero",))
        tag = node[0]
        if tag == "zero":
            res = "0"
        elif tag == "param":
            res = f"P({self.names.get(node[1], '?')})"
        elif tag == "succ":
            res = f"S({self.level_canon(node[1], cache)})"
        elif tag == "max":
            res = f"M({self.level_canon(node[1], cache)},{self.level_canon(node[2], cache)})"
        elif tag == "imax":
            res = f"I({self.level_canon(node[1], cache)},{self.level_canon(node[2], cache)})"
        else:
            res = f"?({lid})"
        cache[lid] = res
        return res

    def expr_canon_hash(
        self,
        eid: int,
        cache: dict[int, str],
        lvl_cache: dict[int, str],
        referenced_consts: set[str] | None = None,
    ) -> str:
        """Alpha-invariant structural SHA-256 of an expression (ignores binder names)."""
        if eid in cache:
            if referenced_consts is not None:
                self._collect_consts(eid, referenced_consts, set())
            return cache[eid]

        # Iterative post-order traversal to handle deep proof/type expressions safely.
        stack: list[tuple[int, bool]] = [(eid, False)]
        while stack:
            cur, expanded = stack.pop()
            if cur in cache:
                continue
            kind, val = self.exprs[cur]
            if not expanded:
                children: list[int] = []
                if kind == "app":
                    children = [val["fn"], val["arg"]]
                elif kind in ("lam", "forallE"):
                    children = [val["type"], val["body"]]
                elif kind == "letE":
                    children = [val["type"], val["value"], val["body"]]
                elif kind == "proj":
                    children = [val["struct"]]
                elif kind == "mdata":
                    children = [val["expr"]]
                if children:
                    stack.append((cur, True))
                    for ch in children:
                        if ch not in cache:
                            stack.append((ch, False))
                    continue

            if kind == "bvar":
                payload = f"BV:{val}"
            elif kind == "sort":
                payload = f"SR:{self.level_canon(val, lvl_cache)}"
            elif kind == "const":
                cname = self.names[val["name"]]
                us = ",".join(self.level_canon(u, lvl_cache) for u in val.get("us", []))
                payload = f"CN:{cname}[{us}]"
            elif kind == "app":
                payload = f"AP:{cache[val['fn']]}:{cache[val['arg']]}"
            elif kind == "lam":
                # Deliberately omit val["name"] for alpha-invariance across benign variable renames.
                payload = f"LM:{val.get('binderInfo', 'default')}:{cache[val['type']]}:{cache[val['body']]}"
            elif kind == "forallE":
                payload = f"FA:{val.get('binderInfo', 'default')}:{cache[val['type']]}:{cache[val['body']]}"
            elif kind == "letE":
                payload = f"LT:{int(bool(val.get('nondep', False)))}:{cache[val['type']]}:{cache[val['value']]}:{cache[val['body']]}"
            elif kind == "proj":
                tname = self.names[val["typeName"]]
                payload = f"PR:{tname}.{val['idx']}:{cache[val['struct']]}"
            elif kind == "natVal":
                payload = f"NV:{val}"
            elif kind == "strVal":
                payload = f"SV:{json.dumps(val, ensure_ascii=False)}"
            elif kind == "mdata":
                payload = cache[val["expr"]]
            else:
                payload = f"UK:{kind}"
            cache[cur] = hashlib.sha256(payload.encode("utf-8")).hexdigest()

        if referenced_consts is not None:
            self._collect_consts(eid, referenced_consts, set())
        return cache[eid]

    def _collect_consts(self, eid: int, out: set[str], seen: set[int]) -> None:
        stack = [eid]
        while stack:
            cur = stack.pop()
            if cur in seen or cur not in self.exprs:
                continue
            seen.add(cur)
            kind, val = self.exprs[cur]
            if kind == "const":
                out.add(self.names[val["name"]])
            elif kind == "app":
                stack.append(val["fn"])
                stack.append(val["arg"])
            elif kind in ("lam", "forallE"):
                stack.append(val["type"])
                stack.append(val["body"])
            elif kind == "letE":
                stack.append(val["type"])
                stack.append(val["value"])
                stack.append(val["body"])
            elif kind == "proj":
                out.add(self.names[val["typeName"]])
                stack.append(val["struct"])
            elif kind == "mdata":
                stack.append(val["expr"])

    def unwrap_mdata(self, eid: int) -> int:
        while eid in self.exprs and self.exprs[eid][0] == "mdata":
            eid = self.exprs[eid][1]["expr"]
        return eid

    def get_app_fn_args(self, eid: int) -> tuple[int, list[int]]:
        args: list[int] = []
        cur = self.unwrap_mdata(eid)
        while cur in self.exprs and self.exprs[cur][0] == "app":
            ap = self.exprs[cur][1]
            args.append(ap["arg"])
            cur = self.unwrap_mdata(ap["fn"])
        args.reverse()
        return cur, args

    def strip_lams(self, eid: int, max_lams: int | None = None) -> int:
        cur = self.unwrap_mdata(eid)
        n = 0
        while cur in self.exprs and self.exprs[cur][0] == "lam":
            if max_lams is not None and n >= max_lams:
                break
            cur = self.unwrap_mdata(self.exprs[cur][1]["body"])
            n += 1
        return cur

    @staticmethod
    def _children(kind: str, val: Any) -> list[tuple[str, int]]:
        """The keys of the subexpressions of a node, each with the number of variables that the node binds there."""
        if kind == "app":
            return [("fn", 0), ("arg", 0)]
        if kind in ("lam", "forallE"):
            return [("type", 0), ("body", 1)]
        if kind == "letE":
            return [("type", 0), ("value", 0), ("body", 1)]
        return [("struct", 0)] if kind == "proj" else [("expr", 0)] if kind == "mdata" else []

    def _loose_bound(self, eid: int) -> int:
        """One more than the greatest free de Bruijn index, or 0 if the expression is closed."""
        stack = [eid]
        while stack:
            cur = stack[-1]
            kind, val = self.exprs[cur]
            children = self._children(kind, val)
            todo = [val[key] for key, _ in children if val[key] not in self._loose]
            if cur not in self._loose and todo:
                stack += todo
                continue
            stack.pop()
            self._loose[cur] = val + 1 if kind == "bvar" else max((self._loose[val[key]] - n for key, n in children), default=0)
            self._loose[cur] = max(self._loose[cur], 0)
        return self._loose[eid]

    def _add_expr(self, kind: str, val: Any) -> int:
        if self._fresh_id is None:
            self._fresh_id = max(self.exprs, default=0)
        self._fresh_id += 1
        self.exprs[self._fresh_id] = (kind, val)
        return self._fresh_id

    def _instantiate(self, eid: int, args: list[int]) -> int:
        """Replace the innermost `len(args)` free variables by `args`; the last one replaces variable 0."""
        done: dict[tuple[int, int], int] = {}
        stack = [(eid, 0)]
        while stack:
            cur, depth = node = stack[-1]
            kind, val = self.exprs[cur]
            if self._loose_bound(cur) <= depth:
                done[node] = cur
            elif kind == "bvar":
                i = val - depth
                done[node] = self._lift(args[-1 - i], depth) if i < len(args) else self._add_expr("bvar", val - len(args))
            else:
                children = [(key, (val[key], depth + n)) for key, n in self._children(kind, val)]
                todo = [child for _, child in children if child not in done]
                if todo:
                    stack += todo
                    continue
                done[node] = self._add_expr(kind, {**val, **{key: done[child] for key, child in children}})
            stack.pop()
        return done[eid, 0]

    def _lift(self, eid: int, by: int) -> int:
        """Rename the free variables for use under `by` more binders."""
        n = self._loose_bound(eid)
        if by == 0 or n == 0:
            return eid
        return self._instantiate(eid, [self._add_expr("bvar", i + by) for i in reversed(range(n))])

    def _apply(self, fn: int, args: list[int]) -> int:
        """Apply `fn` to `args` and reduce its leading lambdas."""
        fn, rest = self.unwrap_mdata(fn), args
        while rest and self.exprs[fn][0] == "lam":
            body, n = fn, 0
            while n < len(rest) and self.exprs[body][0] == "lam":
                body = self.unwrap_mdata(self.exprs[body][1]["body"])
                n += 1
            fn, rest = self.unwrap_mdata(self._instantiate(body, rest[:n])), rest[n:]
        for arg in rest:
            fn = self._add_expr("app", {"fn": fn, "arg": arg})
        return fn

    def _ctor_field_types(self, ind: dict[str, Any], ctor: dict[str, Any], args: list[int]) -> list[dict[str, Any]]:
        """The fields of a constructor, with the parameters of the inductive type replaced by `args`."""
        n_params = int(ind.get("numParams", 0))
        cur = self.unwrap_mdata(ctor["type"])
        for _ in range(n_params):
            if self.exprs[cur][0] != "forallE":
                return []
            cur = self.unwrap_mdata(self.exprs[cur][1]["body"])
        if len(args) >= n_params > 0:
            cur = self._instantiate(cur, args[:n_params])
        return self.peel_forall(cur)[0]

    def _is_inhabited(self, eid: int, depth: int = 0, seen: frozenset[str] = frozenset()) -> bool:
        """Whether the type visibly has a value, whatever its free variables stand for. `False` means unknown."""
        if depth > 12 or eid not in self.exprs:
            return False
        cur = self.unwrap_mdata(eid)
        kind, val = self.exprs[cur]
        if kind == "sort" or self._is_true_expr(cur):
            return True
        if kind == "forallE":
            return self._is_inhabited(val["body"], depth + 1, seen)
        fn, args = self.get_app_fn_args(cur)
        if self.exprs[fn][0] != "const":
            return False
        cname = self.names[self.exprs[fn][1]["name"]]
        if cname in INHABITED_CONSTS:
            return True
        if cname in self.defs:
            return self._is_inhabited(self._apply(self.defs[cname]["value"], args), depth + 1, seen)
        ind = self.inductives.get(cname)
        if ind is None or cname in seen or len(args) != ind["numParams"] or ind["type_rec"].get("numIndices"):
            return False
        return any(
            all(self._is_inhabited(f["type"], depth + 1, seen | {cname}) for f in self._ctor_field_types(ind, ctor, args))
            for ctor in ind["ctors"]
            if ctor.get("induct", ind["type_rec"]["name"]) == ind["type_rec"]["name"]
        )

    def _restates(self, hyp: int, conclusion: int, shift: int) -> bool:
        """Whether the hypothesis, moved under `shift` more binders, is the conclusion. Binder names don't count."""
        lvl_cache: dict[int, str] = {}
        seen: set[tuple[int, int, int]] = set()
        stack = [(hyp, conclusion, 0)]
        while stack:
            a, b, depth = stack.pop()
            a, b = self.unwrap_mdata(a), self.unwrap_mdata(b)
            if (a, b, depth) in seen:
                continue
            seen.add((a, b, depth))
            (kind, x), (kind_b, y) = self.exprs[a], self.exprs[b]
            if kind != kind_b:
                return False
            if kind == "bvar":
                same = y == (x if x < depth else x + shift)
            elif kind == "sort":
                same = self.level_canon(x, lvl_cache) == self.level_canon(y, lvl_cache)
            elif kind == "const":
                levels = [[self.level_canon(u, lvl_cache) for u in c.get("us", [])] for c in (x, y)]
                same = self.names[x["name"]] == self.names[y["name"]] and levels[0] == levels[1]
            elif kind == "proj":
                same = self.names[x["typeName"]] == self.names[y["typeName"]] and x["idx"] == y["idx"]
            else:
                same = kind not in ("natVal", "strVal") or x == y
            if not same:
                return False
            stack += [(x[key], y[key], depth + n) for key, n in self._children(kind, x)]
        return True

    def peel_forall(self, eid: int) -> tuple[list[dict[str, Any]], int]:
        binders: list[dict[str, Any]] = []
        cur = self.unwrap_mdata(eid)
        while cur in self.exprs and self.exprs[cur][0] == "forallE":
            fe = self.exprs[cur][1]
            binders.append(
                {
                    "name": self.names.get(fe["name"], "_"),
                    "binderInfo": fe.get("binderInfo", "default"),
                    "type": fe["type"],
                }
            )
            cur = self.unwrap_mdata(fe["body"])
        return binders, cur

    def _is_true_expr(self, eid: int, depth: int = 0, seen_defs: frozenset[str] = frozenset()) -> bool:
        if depth > 12 or eid not in self.exprs:
            return False
        cur = self.unwrap_mdata(eid)
        kind, val = self.exprs[cur]
        if kind == "letE":
            return self._is_true_expr(self._instantiate(val["body"], [val["value"]]), depth + 1, seen_defs)
        fn, args = self.get_app_fn_args(cur)
        if fn not in self.exprs or self.exprs[fn][0] != "const":
            return False
        cname = self.names[self.exprs[fn][1]["name"]]
        if cname == "True":
            return True
        if cname in CONJUNCTIVE_CONSTS and len(args) == 2:
            return self._is_true_expr(args[0], depth + 1, seen_defs) and self._is_true_expr(
                args[1], depth + 1, seen_defs
            )
        if cname in self.defs and not cname.startswith(("Init.", "Std.", "Lean.")):
            body = self._apply(self.defs[cname]["value"], args)
            return self._is_true_expr(body, depth + 1, seen_defs)
        return False

    def _is_vacuous_conclusion(self, eid: int, depth: int = 0, seen_defs: frozenset[str] = frozenset()) -> str | None:
        if depth > 12 or eid not in self.exprs:
            return None
        cur = self.unwrap_mdata(eid)
        kind, val = self.exprs[cur]
        if kind == "letE":
            return self._is_vacuous_conclusion(self._instantiate(val["body"], [val["value"]]), depth + 1, seen_defs)
        if self._is_true_expr(cur, depth, seen_defs):
            return "conclusion unfolds to `True`"
        fn, args = self.get_app_fn_args(cur)
        if fn in self.exprs and self.exprs[fn][0] == "const":
            cname = self.names[self.exprs[fn][1]["name"]]
            if cname == "Eq" and len(args) == 3:
                c_cache: dict[int, str] = {}
                l_cache: dict[int, str] = {}
                if self.expr_canon_hash(args[1], c_cache, l_cache) == self.expr_canon_hash(args[2], c_cache, l_cache):
                    return "conclusion is syntactic reflexivity `a = a`"
            if cname in EXISTENTIAL_CONSTS and len(args) >= 2:
                pred_body = self.strip_lams(args[-1], 1)
                if self._is_true_expr(pred_body, depth + 1, seen_defs):
                    return f"conclusion is vacuous existential `{cname} _ True`"
            if cname in self.defs and not cname.startswith(("Init.", "Std.", "Lean.")):
                body = self._apply(self.defs[cname]["value"], args)
                return self._is_vacuous_conclusion(body, depth + 1, seen_defs)
        return None

    def _inspect_hyp_expr(
        self,
        eid: int,
        *,
        allow_checker_hyps: bool,
        path: str,
        depth: int,
        seen_defs: frozenset[str],
        findings: list[str],
    ) -> None:
        """Recursively inspect a positive-polarity hypothesis expression, unfolding defs & structures."""
        if depth > 14 or eid not in self.exprs:
            return
        cur = self.unwrap_mdata(eid)
        kind, val = self.exprs[cur]

        if kind == "letE":
            self._inspect_hyp_expr(
                self._instantiate(val["body"], [val["value"]]),
                allow_checker_hyps=allow_checker_hyps,
                path=path,
                depth=depth + 1,
                seen_defs=seen_defs,
                findings=findings,
            )
            return

        if kind == "forallE":
            # `P -> False` (i.e., `¬ P`) is valid unless `P` has a proof or a value, as `True` and `Nat` do.
            if self._is_inhabited(val["type"]):
                self._inspect_hyp_expr(
                    val["body"],
                    allow_checker_hyps=allow_checker_hyps,
                    path=f"{path}.codomain",
                    depth=depth + 1,
                    seen_defs=seen_defs,
                    findings=findings,
                )
            return

        fn, args = self.get_app_fn_args(cur)
        if fn not in self.exprs or self.exprs[fn][0] != "const":
            return
        cname = self.names[self.exprs[fn][1]["name"]]

        # 1. Direct vacuous contradiction head (`False`, `Empty`, `PEmpty`)
        if cname in VACUOUS_FALSE_CONSTS:
            findings.append(f"{path}: vacuous contradiction hypothesis `{cname}`")
            return

        # 2. Negation `Not P`: reject `Not True`, otherwise legitimate negation (e.g. `a != b`)
        if cname == "Not" and len(args) == 1:
            if self._is_true_expr(args[0]):
                findings.append(f"{path}: vacuous contradiction hypothesis `Not True`")
            return

        # 3. Conjunctive wrappers (`And`, `Prod`, `PProd`): inspect BOTH arms
        if cname in CONJUNCTIVE_CONSTS and len(args) == 2:
            self._inspect_hyp_expr(
                args[0],
                allow_checker_hyps=allow_checker_hyps,
                path=f"{path}.{cname}.1",
                depth=depth + 1,
                seen_defs=seen_defs,
                findings=findings,
            )
            self._inspect_hyp_expr(
                args[1],
                allow_checker_hyps=allow_checker_hyps,
                path=f"{path}.{cname}.2",
                depth=depth + 1,
                seen_defs=seen_defs,
                findings=findings,
            )
            return

        # 4. Existential / Subtype wrappers: inspect predicate body
        if cname in EXISTENTIAL_CONSTS and len(args) >= 2:
            pred_body = self.strip_lams(args[-1], 1)
            self._inspect_hyp_expr(
                pred_body,
                allow_checker_hyps=allow_checker_hyps,
                path=f"{path}.{cname}",
                depth=depth + 1,
                seen_defs=seen_defs,
                findings=findings,
            )
            return

        # 5. Equality hypothesis `lhs = rhs`: check for leaked internal checker predicate (`checkBlockCtOk ... = true`)
        if cname == "Eq" and len(args) == 3 and not allow_checker_hyps:
            for side_idx, side_eid in ((1, args[1]), (2, args[2])):
                sfn, _ = self.get_app_fn_args(side_eid)
                if sfn in self.exprs and self.exprs[sfn][0] == "const":
                    scname = self.names[self.exprs[sfn][1]["name"]]
                    if scname in FORBIDDEN_CHECKER_HYP_CONSTS:
                        findings.append(
                            f"{path}: leaked internal static-checker hypothesis `{scname}` in equality arm {side_idx}"
                        )
            return

        # 6. Direct leaked checker predicate head
        if cname in FORBIDDEN_CHECKER_HYP_CONSTS and not allow_checker_hyps:
            findings.append(f"{path}: leaked internal static-checker hypothesis `{cname}`")
            return

        # 7. Unfold user-defined `def`/`abbrev` wrappers (`def SafePre s := Ok s ∧ False`)
        if cname in self.defs and not cname.startswith(("Init.", "Std.", "Lean.")):
            body = self._apply(self.defs[cname]["value"], args)
            self._inspect_hyp_expr(
                body,
                allow_checker_hyps=allow_checker_hyps,
                path=f"{path}->{cname}",
                depth=depth + 1,
                seen_defs=seen_defs,
                findings=findings,
            )
            return

        # 8. Unfold single-constructor user `structure` wrappers (`structure EvilWrap where ok : Ok; boom : False`)
        applied = f"{cname} {args}"  # the same type again, but not `Wrap (Wrap False)`
        if cname in self.inductives and applied not in seen_defs and not cname.startswith(("Init.", "Std.", "Lean.")):
            ind = self.inductives[cname]
            ctors = ind.get("ctors", [])
            if len(ctors) == 1:
                for f_idx, fb in enumerate(self._ctor_field_types(ind, ctors[0], args)):
                    self._inspect_hyp_expr(
                        fb["type"],
                        allow_checker_hyps=allow_checker_hyps,
                        path=f"{path}->{cname}.{fb['name'] or f'f{f_idx}'}",
                        depth=depth + 1,
                        seen_defs=seen_defs | {applied},
                        findings=findings,
                    )

    def compute_target_cone_digest(self, target_type_ie: int, expr_cache: dict[int, str], lvl_cache: dict[int, str]) -> str:
        """Compute canonical SHA-256 of target type PLUS every transitive PhysProof* def/inductive in its cone."""
        root_hash = self.expr_canon_hash(target_type_ie, expr_cache, lvl_cache)
        seed_consts: set[str] = set()
        self._collect_consts(target_type_ie, seed_consts, set())

        visited: set[str] = set()
        queue = sorted(c for c in seed_consts if c.startswith(CONE_PREFIXES))
        cone_records: list[str] = [f"TARGET:{root_hash}"]

        while queue:
            cname = queue.pop(0)
            if cname in visited:
                continue
            visited.add(cname)
            extra: set[str] = set()
            if cname in self.defs:
                d = self.defs[cname]
                th = self.expr_canon_hash(d["type"], expr_cache, lvl_cache, extra)
                vh = self.expr_canon_hash(d["value"], expr_cache, lvl_cache, extra)
                cone_records.append(f"DEF:{cname}:{th}:{vh}")
            elif cname in self.inductives:
                ind = self.inductives[cname]
                th = self.expr_canon_hash(ind["type_rec"]["type"], expr_cache, lvl_cache, extra)
                ctor_hashes = []
                for ct in ind.get("ctors", []):
                    ct_name = self.names[ct["name"]]
                    ct_h = self.expr_canon_hash(ct["type"], expr_cache, lvl_cache, extra)
                    ctor_hashes.append(f"{ct_name}={ct_h}")
                cone_records.append(f"IND:{cname}:{th}:[{','.join(ctor_hashes)}]")
            elif cname in self.opaques:
                op = self.opaques[cname]
                th = self.expr_canon_hash(op["type"], expr_cache, lvl_cache, extra)
                cone_records.append(f"OPQ:{cname}:{th}")
            for nxt in sorted(extra):
                if nxt.startswith(CONE_PREFIXES) and nxt not in visited:
                    queue.append(nxt)

        cone_records.sort()
        return hashlib.sha256("\n".join(cone_records).encode("utf-8")).hexdigest()

    def _name_matches_path(self, nid: int, expected: tuple[str, ...]) -> bool:
        segs = self.name_segments.get(nid)
        if segs is None or len(segs) != len(expected):
            return False
        return all(k == "str" and v == e for (k, v), e in zip(segs, expected))

    def _is_lvl_zero(self, lid: int) -> bool:
        return lid == 0 or self.levels.get(lid) == ("zero",)

    def _is_lvl_one(self, lid: int) -> bool:
        node = self.levels.get(lid)
        return isinstance(node, tuple) and node[0] == "succ" and self._is_lvl_zero(node[1])

    def _is_lvl_param(self, lid: int, expected_nid: int) -> bool:
        node = self.levels.get(lid)
        if not (isinstance(node, tuple) and node[0] == "param"):
            return False
        return self.name_segments.get(node[1]) == self.name_segments.get(expected_nid)

    def _is_sort_zero(self, eid: int) -> bool:
        cur = self.unwrap_mdata(eid)
        return cur in self.exprs and self.exprs[cur][0] == "sort" and self._is_lvl_zero(self.exprs[cur][1])

    def _is_sort_param(self, eid: int, u_nid: int) -> bool:
        cur = self.unwrap_mdata(eid)
        return cur in self.exprs and self.exprs[cur][0] == "sort" and self._is_lvl_param(self.exprs[cur][1], u_nid)

    def _is_bvar(self, eid: int, idx: int) -> bool:
        cur = self.unwrap_mdata(eid)
        return cur in self.exprs and self.exprs[cur][0] == "bvar" and self.exprs[cur][1] == idx

    def _as_pi(self, eid: int) -> tuple[int, int] | None:
        cur = self.unwrap_mdata(eid)
        if cur in self.exprs and self.exprs[cur][0] == "forallE":
            v = self.exprs[cur][1]
            return v["type"], v["body"]
        return None

    def _as_app(self, eid: int) -> tuple[int, int] | None:
        cur = self.unwrap_mdata(eid)
        if cur in self.exprs and self.exprs[cur][0] == "app":
            v = self.exprs[cur][1]
            return v["fn"], v["arg"]
        return None

    def _as_const_apps(self, eid: int) -> tuple[int, list[int], list[int]] | None:
        fn, args = self.get_app_fn_args(eid)
        if fn in self.exprs and self.exprs[fn][0] == "const":
            c = self.exprs[fn][1]
            return c["name"], list(c.get("us") or []), args
        return None

    def _is_rel_type(self, eid: int, lv: int, rv: int) -> bool:
        p1 = self._as_pi(eid)
        if p1 is None:
            return False
        p2 = self._as_pi(p1[1])
        return p2 is not None and self._is_bvar(p1[0], lv) and self._is_bvar(p2[0], rv) and self._is_sort_zero(p2[1])

    def _is_const_eq(self, eid: int, lvl_ok: Any) -> tuple[int, int, int] | None:
        ca = self._as_const_apps(eid)
        if ca is None:
            return None
        nid, us, args = ca
        if not self._name_matches_path(nid, ("Eq",)) or len(us) != 1 or len(args) != 3 or not lvl_ok(us[0]):
            return None
        return args[0], args[1], args[2]

    def _is_const_iff(self, eid: int) -> tuple[int, int] | None:
        ca = self._as_const_apps(eid)
        if ca is None:
            return None
        nid, us, args = ca
        if not self._name_matches_path(nid, ("Iff",)) or len(us) != 0 or len(args) != 2:
            return None
        return args[0], args[1]

    def _is_const_nonempty(self, eid: int, u_nid: int) -> int | None:
        ca = self._as_const_apps(eid)
        if ca is None:
            return None
        nid, us, args = ca
        if not self._name_matches_path(nid, ("Nonempty",)) or len(us) != 1 or len(args) != 1 or not self._is_lvl_param(us[0], u_nid):
            return None
        return args[0]

    def _is_const_quot(self, eid: int, u_nid: int) -> tuple[int, int] | None:
        ca = self._as_const_apps(eid)
        if ca is None:
            return None
        nid, us, args = ca
        if not self._name_matches_path(nid, ("Quot",)) or len(us) != 1 or len(args) != 2 or not self._is_lvl_param(us[0], u_nid):
            return None
        return args[0], args[1]

    def _is_const_quot_mk(self, eid: int, u_nid: int) -> tuple[int, int, int] | None:
        ca = self._as_const_apps(eid)
        if ca is None:
            return None
        nid, us, args = ca
        if not self._name_matches_path(nid, ("Quot", "mk")) or len(us) != 1 or len(args) != 3 or not self._is_lvl_param(us[0], u_nid):
            return None
        return args[0], args[1], args[2]

    def _verify_canonical_eq(self) -> bool:
        entry = self.inductives.get("Eq")
        if entry is None or entry.get("isUnsafe"):
            return False
        ind = entry["type_rec"]
        ups = ind.get("levelParams") or []
        if not self._name_matches_path(ind["name"], ("Eq",)) or len(ups) != 1:
            return False
        u = ups[0]
        p0 = self._as_pi(ind["type"])
        if p0 is None or not self._is_sort_param(p0[0], u) or not self._is_rel_type(p0[1], 0, 1):
            return False
        ctors = [c for c in entry.get("ctors", []) if c.get("induct") == ind["name"]]
        if len(ctors) != 1:
            return False
        c = ctors[0]
        c_ups = c.get("levelParams") or []
        if not self._name_matches_path(c["name"], ("Eq", "refl")) or c.get("numParams") != 2 or c.get("numFields") != 0 or len(c_ups) != 1 or c.get("isUnsafe"):
            return False
        cu = c_ups[0]
        cp0 = self._as_pi(c["type"])
        if cp0 is None:
            return False
        cp1 = self._as_pi(cp0[1])
        if cp1 is None or not self._is_sort_param(cp0[0], cu) or not self._is_bvar(cp1[0], 0):
            return False
        eq_app = self._is_const_eq(cp1[1], lambda l: self._is_lvl_param(l, cu))
        return eq_app is not None and self._is_bvar(eq_app[0], 1) and self._is_bvar(eq_app[1], 0) and self._is_bvar(eq_app[2], 0)

    def _verify_canonical_iff(self) -> bool:
        entry = self.inductives.get("Iff")
        if entry is None or entry.get("isUnsafe"):
            return False
        ind = entry["type_rec"]
        if not self._name_matches_path(ind["name"], ("Iff",)) or ind.get("levelParams"):
            return False
        p0 = self._as_pi(ind["type"])
        if p0 is None:
            return False
        p1 = self._as_pi(p0[1])
        if p1 is None or not self._is_sort_zero(p0[0]) or not self._is_sort_zero(p1[0]) or not self._is_sort_zero(p1[1]):
            return False
        ctors = [c for c in entry.get("ctors", []) if c.get("induct") == ind["name"]]
        if len(ctors) != 1:
            return False
        c = ctors[0]
        if not self._name_matches_path(c["name"], ("Iff", "intro")) or c.get("numParams") != 2 or c.get("numFields") != 2 or c.get("levelParams") or c.get("isUnsafe"):
            return False
        cp0 = self._as_pi(c["type"])
        cp1 = self._as_pi(cp0[1]) if cp0 else None
        cp2 = self._as_pi(cp1[1]) if cp1 else None
        cp3 = self._as_pi(cp2[1]) if cp2 else None
        if cp3 is None or not self._is_sort_zero(cp0[0]) or not self._is_sort_zero(cp1[0]):
            return False
        mp = self._as_pi(cp2[0])
        mpr = self._as_pi(cp3[0])
        if mp is None or mpr is None:
            return False
        if not (self._is_bvar(mp[0], 1) and self._is_bvar(mp[1], 1) and self._is_bvar(mpr[0], 1) and self._is_bvar(mpr[1], 3)):
            return False
        iff_app = self._is_const_iff(cp3[1])
        return iff_app is not None and self._is_bvar(iff_app[0], 3) and self._is_bvar(iff_app[1], 2)

    def _verify_canonical_nonempty(self) -> bool:
        entry = self.inductives.get("Nonempty")
        if entry is None or entry.get("isUnsafe"):
            return False
        ind = entry["type_rec"]
        ups = ind.get("levelParams") or []
        if not self._name_matches_path(ind["name"], ("Nonempty",)) or len(ups) != 1:
            return False
        u = ups[0]
        p0 = self._as_pi(ind["type"])
        if p0 is None or not self._is_sort_param(p0[0], u) or not self._is_sort_zero(p0[1]):
            return False
        ctors = [c for c in entry.get("ctors", []) if c.get("induct") == ind["name"]]
        if len(ctors) != 1:
            return False
        c = ctors[0]
        c_ups = c.get("levelParams") or []
        if not self._name_matches_path(c["name"], ("Nonempty", "intro")) or c.get("numParams") != 1 or c.get("numFields") != 1 or len(c_ups) != 1 or c.get("isUnsafe"):
            return False
        cu = c_ups[0]
        cp0 = self._as_pi(c["type"])
        cp1 = self._as_pi(cp0[1]) if cp0 else None
        if cp1 is None or not self._is_sort_param(cp0[0], cu) or not self._is_bvar(cp1[0], 0):
            return False
        ne_arg = self._is_const_nonempty(cp1[1], cu)
        return ne_arg is not None and self._is_bvar(ne_arg, 1)

    def _verify_canonical_quots(self) -> bool:
        q = self.quots.get("Quot")
        mk = self.quots.get("Quot.mk")
        if q is None or mk is None:
            return False
        q_ups = q.get("levelParams") or []
        mk_ups = mk.get("levelParams") or []
        if not self._name_matches_path(q["name"], ("Quot",)) or len(q_ups) != 1:
            return False
        if not self._name_matches_path(mk["name"], ("Quot", "mk")) or len(mk_ups) != 1:
            return False
        qu = q_ups[0]
        qp0 = self._as_pi(q["type"])
        qp1 = self._as_pi(qp0[1]) if qp0 else None
        if qp1 is None or not self._is_sort_param(qp0[0], qu) or not self._is_rel_type(qp1[0], 0, 1) or not self._is_sort_param(qp1[1], qu):
            return False
        mu = mk_ups[0]
        mp0 = self._as_pi(mk["type"])
        mp1 = self._as_pi(mp0[1]) if mp0 else None
        mp2 = self._as_pi(mp1[1]) if mp1 else None
        if mp2 is None or not self._is_sort_param(mp0[0], mu) or not self._is_rel_type(mp1[0], 0, 1) or not self._is_bvar(mp2[0], 1):
            return False
        qapp = self._is_const_quot(mp2[1], mu)
        return qapp is not None and self._is_bvar(qapp[0], 2) and self._is_bvar(qapp[1], 1)

    def is_canonical_standard_axiom(self, ax: dict[str, Any]) -> bool:
        if ax.get("isUnsafe"):
            return False
        nid = ax["name"]
        ty = ax["type"]
        ups = ax.get("levelParams") or []
        if self._name_matches_path(nid, ("propext",)):
            if ups:
                return False
            p0 = self._as_pi(ty)
            p1 = self._as_pi(p0[1]) if p0 else None
            p2 = self._as_pi(p1[1]) if p1 else None
            if p2 is None or not self._is_sort_zero(p0[0]) or not self._is_sort_zero(p1[0]):
                return False
            iff_app = self._is_const_iff(p2[0])
            if iff_app is None or not self._is_bvar(iff_app[0], 1) or not self._is_bvar(iff_app[1], 0):
                return False
            eq_app = self._is_const_eq(p2[1], self._is_lvl_one)
            if eq_app is None or not (self._is_sort_zero(eq_app[0]) and self._is_bvar(eq_app[1], 2) and self._is_bvar(eq_app[2], 1)):
                return False
            return self._verify_canonical_iff() and self._verify_canonical_eq()
        if self._name_matches_path(nid, ("Classical", "choice")):
            if len(ups) != 1:
                return False
            u = ups[0]
            p0 = self._as_pi(ty)
            p1 = self._as_pi(p0[1]) if p0 else None
            if p1 is None or not self._is_sort_param(p0[0], u) or not self._is_bvar(p1[1], 1):
                return False
            ne_arg = self._is_const_nonempty(p1[0], u)
            if ne_arg is None or not self._is_bvar(ne_arg, 0):
                return False
            return self._verify_canonical_nonempty()
        if self._name_matches_path(nid, ("Quot", "sound")):
            if len(ups) != 1:
                return False
            u = ups[0]
            p0 = self._as_pi(ty)
            p1 = self._as_pi(p0[1]) if p0 else None
            p2 = self._as_pi(p1[1]) if p1 else None
            p3 = self._as_pi(p2[1]) if p2 else None
            p4 = self._as_pi(p3[1]) if p3 else None
            if p4 is None or not self._is_sort_param(p0[0], u) or not self._is_rel_type(p1[0], 0, 1) or not self._is_bvar(p2[0], 1) or not self._is_bvar(p3[0], 2):
                return False
            rab1 = self._as_app(p4[0])
            rab0 = self._as_app(rab1[0]) if rab1 else None
            if rab0 is None or not (self._is_bvar(rab0[0], 2) and self._is_bvar(rab0[1], 1) and self._is_bvar(rab1[1], 0)):
                return False
            eq_app = self._is_const_eq(p4[1], lambda l: self._is_lvl_param(l, u))
            if eq_app is None:
                return False
            qapp = self._is_const_quot(eq_app[0], u)
            lapp = self._is_const_quot_mk(eq_app[1], u)
            rapp = self._is_const_quot_mk(eq_app[2], u)
            if qapp is None or lapp is None or rapp is None:
                return False
            if not (
                self._is_bvar(qapp[0], 4)
                and self._is_bvar(qapp[1], 3)
                and self._is_bvar(lapp[0], 4)
                and self._is_bvar(lapp[1], 3)
                and self._is_bvar(lapp[2], 2)
                and self._is_bvar(rapp[0], 4)
                and self._is_bvar(rapp[1], 3)
                and self._is_bvar(rapp[2], 1)
            ):
                return False
            return self._verify_canonical_eq() and self._verify_canonical_quots()
        return False


def audit_ndjson_bytes(
    raw: bytes,
    decl: str,
    *,
    expected_pin: dict[str, Any] | None = None,
    tier: str = DEFAULT_TIER,
) -> dict[str, Any]:
    """Run full Layer 1 NDJSON binder, vacuity, axiom, safety, tier, and digest-pin audit on one closure."""
    if tier not in SUPPORTED_TIERS:
        raise ValueError(f"Unsupported tier {tier!r} (expected one of {sorted(SUPPORTED_TIERS)})")
    exp = NdjsonExport.load_bytes(raw)
    findings: list[str] = []

    if exp.format_version != "3.1.0":
        findings.append(f"unexpected lean4export format version: {exp.format_version!r} (expected '3.1.0')")
    if exp.schema_violations:
        findings.append(f"NDJSON schema/single-kind violations (nanoda_lib#96): {exp.schema_violations[:5]}")
    if exp.unknown_expr_kinds:
        findings.append(f"unsupported expr record kinds in NDJSON export: {exp.unknown_expr_kinds[:5]}")
    if exp.duplicate_decls:
        findings.append(f"duplicate declaration names in NDJSON export: {exp.duplicate_decls[:5]}")
    if exp.unsafe_decls:
        findings.append(f"unsafe declarations in export closure: {exp.unsafe_decls[:5]}")

    sorted_axioms = sorted(exp.axioms.keys())
    sorted_quots = sorted(exp.quots.keys())
    sorted_opaques = sorted(exp.opaques.keys())

    if tier == "zero_axiom":
        if sorted_axioms:
            findings.append(f"zero_axiom tier forbids axioms in NDJSON export: {sorted_axioms}")
        if sorted_quots:
            findings.append(f"zero_axiom tier forbids quot declarations in NDJSON export: {sorted_quots}")
        if sorted_opaques:
            findings.append(f"zero_axiom tier forbids opaque declarations in NDJSON export: {sorted_opaques}")
    else:
        bad_axioms = [a for a in sorted_axioms if a not in ALLOWED_AXIOMS]
        if bad_axioms:
            findings.append(f"disallowed axioms in NDJSON export: {bad_axioms}")
        non_canon_axioms = [
            a for a in sorted_axioms if a in ALLOWED_AXIOMS and not exp.is_canonical_standard_axiom(exp.axioms[a])
        ]
        if non_canon_axioms:
            findings.append(f"non-canonical standard axioms in NDJSON export: {non_canon_axioms}")

    target_is_proof = decl in exp.thms
    if not target_is_proof:
        if decl in exp.defs:
            findings.append(f"target `{decl}` is a `def` (non-proof; target_is_proof=False)")
        else:
            findings.append(f"target theorem `{decl}` not found in NDJSON thm records")
        return {
            "ok": False,
            "decl": decl,
            "tier": tier,
            "target_is_proof": False,
            "axioms": sorted_axioms,
            "quots": sorted_quots,
            "opaques": sorted_opaques,
            "findings": findings,
        }

    thm = exp.thms[decl]
    target_type_ie = thm["type"]
    expr_cache: dict[int, str] = {}
    lvl_cache: dict[int, str] = {}
    target_type_sha256 = exp.expr_canon_hash(target_type_ie, expr_cache, lvl_cache)
    target_type_cone_sha256 = exp.compute_target_cone_digest(target_type_ie, expr_cache, lvl_cache)

    binders, conclusion_ie = exp.peel_forall(target_type_ie)
    allow_checker_hyps = decl in ALLOWED_CHECKER_SOUNDNESS_META_THEOREMS

    # Recursive hypothesis binder inspection
    for idx, b in enumerate(binders):
        b_label = f"binder[{idx}:{b['name']}]"
        exp._inspect_hyp_expr(
            b["type"],
            allow_checker_hyps=allow_checker_hyps,
            path=b_label,
            depth=0,
            seen_defs=frozenset(),
            findings=findings,
        )

    # Vacuous conclusion & restated hypothesis (`P -> P`) checks
    vac_err = exp._is_vacuous_conclusion(conclusion_ie)
    if vac_err:
        findings.append(f"vacuous conclusion: {vac_err}")
    for idx, b in enumerate(binders):
        if b["binderInfo"] == "default" and exp._restates(b["type"], conclusion_ie, len(binders) - idx):
            findings.append(f"restated hypothesis conclusion (`P -> P`): conclusion matches binder[{idx}:{b['name']}]")

    # Optional canonical digest pin enforcement
    if expected_pin is not None:
        if expected_pin.get("decl") != decl:
            findings.append(f"pin decl mismatch: expected {expected_pin.get('decl')!r}, got {decl!r}")
        if expected_pin.get("target_type_sha256") != target_type_sha256:
            findings.append(
                f"target_type_sha256 drift for `{decl}`: pinned={expected_pin.get('target_type_sha256')}, "
                f"actual={target_type_sha256}"
            )
        if expected_pin.get("target_type_cone_sha256") != target_type_cone_sha256:
            findings.append(
                f"target_type_cone_sha256 drift for `{decl}` (upstream def/structure changed): "
                f"pinned={expected_pin.get('target_type_cone_sha256')}, actual={target_type_cone_sha256}"
            )

    return {
        "ok": len(findings) == 0,
        "decl": decl,
        "tier": tier,
        "target_is_proof": True,
        "binder_count": len(binders),
        "axioms": sorted_axioms,
        "quots": sorted_quots,
        "opaques": sorted_opaques,
        "target_type_sha256": target_type_sha256,
        "target_type_cone_sha256": target_type_cone_sha256,
        "findings": findings,
    }


def _build_synthetic_ndjson(
    *,
    decl_name: str = "PhysProofOS.Demo.headline_ok",
    binder_name: str = "s",
    extra_records: list[dict[str, Any]] | None = None,
    target_type_ie: int,
    target_kind: str = "thm",
) -> bytes:
    """Build minimal valid lean4export 3.1.0 NDJSON fixture for --self-test negative controls."""
    records: list[dict[str, Any]] = [
        {"meta": {"exporter": {"name": "lean4export", "version": "3.1.0"}, "format": {"version": "3.1.0"}}},
        # Names
        {"in": 1, "str": {"pre": 0, "str": "Nat"}},
        {"in": 2, "str": {"pre": 0, "str": "Bool"}},
        {"in": 3, "str": {"pre": 0, "str": "True"}},
        {"in": 4, "str": {"pre": 0, "str": "False"}},
        {"in": 5, "str": {"pre": 0, "str": "And"}},
        {"in": 6, "str": {"pre": 0, "str": "Eq"}},
        {"in": 7, "str": {"pre": 0, "str": "Not"}},
        {"in": 8, "str": {"pre": 0, "str": "PhysProofOS"}},
        {"in": 9, "str": {"pre": 8, "str": "Demo"}},
        {"in": 10, "str": {"pre": 9, "str": decl_name.split(".")[-1]}},
        {"in": 11, "str": {"pre": 0, "str": binder_name}},
        {"in": 12, "str": {"pre": 9, "str": "RealProp"}},
        {"in": 13, "str": {"pre": 9, "str": "SafePre"}},
        {"in": 14, "str": {"pre": 9, "str": "BadWrap"}},
        {"in": 15, "str": {"pre": 14, "str": "mk"}},
        {"in": 16, "str": {"pre": 0, "str": "PhysProofISA"}},
        {"in": 17, "str": {"pre": 16, "str": "ConstTime"}},
        {"in": 18, "str": {"pre": 17, "str": "checkBlockCtOk"}},
        {"in": 19, "str": {"pre": 2, "str": "true"}},
        {"in": 20, "str": {"pre": 9, "str": "OkPred"}},
        # Levels
        {"il": 1, "succ": 0},
        # Base expressions
        {"ie": 0, "sort": 0},  # Prop
        {"ie": 1, "sort": 1},  # Type 0
        {"ie": 2, "const": {"name": 1, "us": []}},   # Nat
        {"ie": 3, "const": {"name": 2, "us": []}},   # Bool
        {"ie": 4, "const": {"name": 3, "us": []}},   # True
        {"ie": 5, "const": {"name": 4, "us": []}},   # False
        {"ie": 6, "const": {"name": 5, "us": []}},   # And
        {"ie": 7, "const": {"name": 6, "us": [1]}},  # Eq.{1}
        {"ie": 8, "const": {"name": 7, "us": []}},   # Not
        {"ie": 9, "const": {"name": 12, "us": []}},  # RealProp : Nat -> Prop
        {"ie": 10, "bvar": 0},
        {"ie": 11, "app": {"fn": 9, "arg": 10}},     # RealProp #0
        {"ie": 12, "const": {"name": 20, "us": []}}, # OkPred : Nat -> Prop
        {"ie": 13, "app": {"fn": 12, "arg": 10}},    # OkPred #0
        {"ie": 14, "const": {"name": 18, "us": []}}, # PhysProofISA.ConstTime.checkBlockCtOk
        {"ie": 15, "const": {"name": 19, "us": []}}, # Bool.true
        {"ie": 16, "app": {"fn": 14, "arg": 10}},    # checkBlockCtOk #0
        {"ie": 17, "app": {"fn": 7, "arg": 3}},      # Eq Bool
        {"ie": 18, "app": {"fn": 17, "arg": 16}},    # Eq Bool (checkBlockCtOk #0)
        {"ie": 19, "app": {"fn": 18, "arg": 15}},    # checkBlockCtOk #0 = true
        # Legitimate negation: Not (OkPred #0)
        {"ie": 20, "app": {"fn": 8, "arg": 13}},
        # Clean theorem type: forall (s : Nat), Not (OkPred s) -> RealProp s
        {"ie": 21, "forallE": {"name": 11, "type": 20, "body": 11, "binderInfo": "default"}},
        {"ie": 22, "forallE": {"name": 11, "type": 2, "body": 21, "binderInfo": "default"}},
        # Mutant 1: direct (h : False) -> RealProp s
        {"ie": 30, "forallE": {"name": 11, "type": 5, "body": 11, "binderInfo": "default"}},
        {"ie": 31, "forallE": {"name": 11, "type": 2, "body": 30, "binderInfo": "default"}},
        # Mutant 2: wrapper def SafePre s := And (OkPred s) False
        {"ie": 40, "app": {"fn": 6, "arg": 13}},
        {"ie": 41, "app": {"fn": 40, "arg": 5}},     # And (OkPred #0) False
        {"ie": 42, "lam": {"name": 11, "type": 2, "body": 41, "binderInfo": "default"}},
        {"ie": 43, "forallE": {"name": 11, "type": 2, "body": 0, "binderInfo": "default"}},
        {"def": {"name": 13, "all": [13], "levelParams": [], "type": 43, "value": 42, "hints": "abbrev", "safety": "safe"}},
        {"ie": 44, "const": {"name": 13, "us": []}},
        {"ie": 45, "app": {"fn": 44, "arg": 10}},    # SafePre #0
        {"ie": 46, "forallE": {"name": 11, "type": 45, "body": 11, "binderInfo": "default"}},
        {"ie": 47, "forallE": {"name": 11, "type": 2, "body": 46, "binderInfo": "default"}},
        # Mutant 2b: wrapper structure BadWrap (s : Nat) where ok : OkPred s; boom : False
        {"ie": 50, "const": {"name": 14, "us": []}},
        {"ie": 51, "app": {"fn": 50, "arg": 10}},    # BadWrap #0
        {"ie": 52, "forallE": {"name": 11, "type": 5, "body": 51, "binderInfo": "default"}},
        {"ie": 53, "forallE": {"name": 11, "type": 13, "body": 52, "binderInfo": "default"}},
        {"ie": 54, "forallE": {"name": 11, "type": 2, "body": 53, "binderInfo": "default"}},
        {
            "inductive": {
                "types": [{"name": 14, "levelParams": [], "type": 43, "numParams": 1, "isUnsafe": False}],
                "ctors": [{"name": 15, "induct": 14, "cidx": 0, "numParams": 1, "numFields": 2, "type": 54, "isUnsafe": False}],
            }
        },
        {"ie": 55, "forallE": {"name": 11, "type": 51, "body": 11, "binderInfo": "default"}},
        {"ie": 56, "forallE": {"name": 11, "type": 2, "body": 55, "binderInfo": "default"}},
        # Mutant 3: leaked checkBlockCtOk #0 = true hypothesis
        {"ie": 60, "forallE": {"name": 11, "type": 19, "body": 11, "binderInfo": "default"}},
        {"ie": 61, "forallE": {"name": 11, "type": 2, "body": 60, "binderInfo": "default"}},
        # Mutant 4: restated hypothesis conclusion (RealProp s -> RealProp s)
        {"ie": 68, "bvar": 1},
        {"ie": 69, "app": {"fn": 9, "arg": 68}},     # RealProp #1
        {"ie": 70, "forallE": {"name": 11, "type": 11, "body": 69, "binderInfo": "default"}},
        {"ie": 71, "forallE": {"name": 11, "type": 2, "body": 70, "binderInfo": "default"}},
        # Honest: forall x, RealProp x -> forall y, RealProp y
        {"ie": 73, "forallE": {"name": 11, "type": 2, "body": 11, "binderInfo": "default"}},
        {"ie": 74, "forallE": {"name": 11, "type": 11, "body": 73, "binderInfo": "default"}},
        {"ie": 75, "forallE": {"name": 11, "type": 2, "body": 74, "binderInfo": "default"}},
        # Mutant 5: vacuous True conclusion
        {"ie": 80, "forallE": {"name": 11, "type": 2, "body": 4, "binderInfo": "default"}},
    ]
    # Mutants 6: contradictions that only the arguments of a wrapper or a premise with a value show
    records += [
        {"in": 21, "str": {"pre": 9, "str": "Wrap"}},
        {"in": 22, "str": {"pre": 9, "str": "WrapStruct"}},
        {"in": 23, "str": {"pre": 22, "str": "mk"}},
        {"ie": 81, "lam": {"name": 11, "type": 0, "body": 10, "binderInfo": "default"}},
        {"ie": 82, "forallE": {"name": 11, "type": 0, "body": 0, "binderInfo": "default"}},
        {"def": {"name": 21, "all": [21], "levelParams": [], "type": 82, "value": 81, "hints": "abbrev", "safety": "safe"}},
        {"ie": 83, "const": {"name": 21, "us": []}},
        {"ie": 84, "app": {"fn": 83, "arg": 5}},     # Wrap False
        {"ie": 85, "app": {"fn": 83, "arg": 84}},    # Wrap (Wrap False)
        {"ie": 86, "const": {"name": 22, "us": []}},
        {"ie": 87, "app": {"fn": 86, "arg": 68}},
        {"ie": 88, "forallE": {"name": 11, "type": 10, "body": 87, "binderInfo": "default"}},
        {"ie": 89, "forallE": {"name": 11, "type": 0, "body": 88, "binderInfo": "default"}},
        {
            "inductive": {
                "types": [{"name": 22, "levelParams": [], "type": 82, "numParams": 1, "isUnsafe": False}],
                "ctors": [{"name": 23, "induct": 22, "cidx": 0, "numParams": 1, "numFields": 1, "type": 89, "isUnsafe": False}],
            }
        },
        {"ie": 209, "app": {"fn": 86, "arg": 5}},
        {"ie": 200, "app": {"fn": 86, "arg": 209}},  # WrapStruct (WrapStruct False)
        {"ie": 201, "forallE": {"name": 11, "type": 2, "body": 5, "binderInfo": "default"}},   # Nat -> False
        {"ie": 202, "forallE": {"name": 11, "type": 2, "body": 201, "binderInfo": "default"}},  # Nat -> Nat -> False
        {"ie": 203, "app": {"fn": 83, "arg": 13}},   # Wrap (OkPred #0)
        {"ie": 204, "forallE": {"name": 11, "type": 13, "body": 5, "binderInfo": "default"}},  # OkPred #0 -> False
        *({"ie": 210 + i, "forallE": {"name": 11, "type": hyp, "body": 69, "binderInfo": "default"}} for i, hyp in enumerate((85, 200, 202, 203, 204))),
        *({"ie": 220 + i, "forallE": {"name": 11, "type": 2, "body": 210 + i, "binderInfo": "default"}} for i in range(5)),
    ]
    if extra_records:
        records.extend(extra_records)
    if target_kind == "thm":
        records.append({"thm": {"name": 10, "all": [10], "levelParams": [], "type": target_type_ie, "value": 4}})
    elif target_kind == "def":
        records.append(
            {
                "def": {
                    "name": 10,
                    "all": [10],
                    "levelParams": [],
                    "type": target_type_ie,
                    "value": 4,
                    "hints": "abbrev",
                    "safety": "safe",
                }
            }
        )
    else:
        raise ValueError(f"Unsupported target_kind: {target_kind!r}")
    return ("\n".join(json.dumps(r, separators=(",", ":")) for r in records) + "\n").encode("utf-8")


def run_self_test() -> None:
    """Verify 100% kill rate on all CNL-20261209-F1FD + CNL-20261214-7FEF seeded mutants + 0% rename churn."""
    decl = "PhysProofOS.Demo.headline_ok"

    # Positive control + alpha-invariance under benign binder rename (`s` -> `state_renamed`)
    clean_a = audit_ndjson_bytes(_build_synthetic_ndjson(binder_name="s", target_type_ie=22), decl)
    clean_b = audit_ndjson_bytes(_build_synthetic_ndjson(binder_name="state_renamed", target_type_ie=22), decl)
    assert clean_a["ok"], f"Clean fixture failed: {clean_a}"
    assert clean_b["ok"], f"Renamed fixture failed: {clean_b}"
    assert clean_a["target_type_sha256"] == clean_b["target_type_sha256"], "Benign binder rename broke alpha-invariance!"
    assert clean_a["target_type_cone_sha256"] == clean_b["target_type_cone_sha256"], "Benign rename broke cone hash!"

    # Positive control for zero_axiom (CIC_0): 0 axioms, 0 quots, 0 opaques, target_is_proof=True
    cic0_ok = audit_ndjson_bytes(_build_synthetic_ndjson(target_type_ie=22), decl, tier="zero_axiom")
    assert cic0_ok["ok"] and cic0_ok["target_is_proof"], f"Clean CIC_0 fixture failed zero_axiom: {cic0_ok}"
    assert cic0_ok["axioms"] == [] and cic0_ok["quots"] == [] and cic0_ok["opaques"] == []

    # Honest theorems: `forall x, P x -> forall y, P y`, and hypotheses `Wrap (Q x)` and `Q x -> False`
    for tie in (75, 223, 224):
        res = audit_ndjson_bytes(_build_synthetic_ndjson(target_type_ie=tie), decl)
        assert res["ok"], f"Honest theorem {tie} rejected: {res['findings']}"

    # Negative controls: all adversarial mutants MUST be killed (100% kill rate)
    mutants = [
        ("direct_false_hyp", 31, "vacuous contradiction hypothesis `False`"),
        ("wrapped_def_false_hyp", 47, "vacuous contradiction hypothesis `False`"),
        ("wrapped_struct_false_hyp", 56, "vacuous contradiction hypothesis `False`"),
        ("leaked_checker_hyp", 61, "leaked internal static-checker hypothesis"),
        ("restated_conclusion", 71, "restated hypothesis conclusion"),
        ("vacuous_true_conclusion", 80, "conclusion unfolds to `True`"),
        ("false_as_def_argument", 220, "vacuous contradiction hypothesis `False`"),
        ("false_as_struct_argument", 221, "vacuous contradiction hypothesis `False`"),
        ("function_from_nat_to_false", 222, "vacuous contradiction hypothesis `False`"),
    ]
    for label, tie, expected_substr in mutants:
        res = audit_ndjson_bytes(_build_synthetic_ndjson(target_type_ie=tie), decl)
        assert not res["ok"], f"Mutant `{label}` SURVIVED Layer 1 audit!"
        joined = " | ".join(res["findings"])
        assert expected_substr in joined, f"Mutant `{label}` failed with wrong reason: {joined}"

    # The cone digest covers a private definition below a public one, and what lies below the private one
    def cone_with_leaf(leaf_value: int) -> str:
        records: list[dict[str, Any]] = [
            {"in": 300, "str": {"pre": 0, "str": "_private"}},
            {"in": 301, "str": {"pre": 300, "str": "PhysProofOS"}},
            {"in": 302, "num": {"pre": 301, "i": 0}},
            {"in": 303, "str": {"pre": 9, "str": "Public"}},
            {"in": 304, "str": {"pre": 302, "str": "hidden"}},
            {"in": 305, "str": {"pre": 9, "str": "Leaf"}},
            *({"ie": 300 + i, "const": {"name": 303 + i, "us": []}} for i in range(3)),
            {"ie": 303, "forallE": {"name": 11, "type": 300, "body": 11, "binderInfo": "default"}},
            *(
                {"def": {"name": 303 + i, "all": [303 + i], "levelParams": [], "type": 0, "value": value, "hints": "abbrev", "safety": "safe"}}
                for i, value in enumerate((301, 302, leaf_value))
            ),
        ]
        res = audit_ndjson_bytes(_build_synthetic_ndjson(target_type_ie=303, extra_records=records), decl)
        return res["target_type_cone_sha256"]

    assert cone_with_leaf(4) == cone_with_leaf(4) != cone_with_leaf(9), "Cone digest misses drift below a private definition!"

    # Zero-axiom (CIC_0) & canonical standard-axiom negative controls:
    # 1. Canonical propext passes kernel_pure and fails zero_axiom
    canonical_propext_records: list[dict[str, Any]] = [
        {"in": 90, "str": {"pre": 0, "str": "propext"}},
        {"in": 95, "str": {"pre": 6, "str": "refl"}},
        {"in": 96, "str": {"pre": 0, "str": "Iff"}},
        {"in": 97, "str": {"pre": 96, "str": "intro"}},
        {"in": 98, "str": {"pre": 0, "str": "u"}},
        {"il": 2, "param": 98},
        {"ie": 100, "sort": 2},
        {"ie": 101, "bvar": 0},
        {"ie": 102, "bvar": 1},
        {"ie": 103, "bvar": 2},
        {"ie": 104, "bvar": 3},
        {"ie": 105, "const": {"name": 6, "us": [2]}},
        {"ie": 106, "const": {"name": 96, "us": []}},
        {"ie": 107, "forallE": {"name": 11, "binderInfo": "default", "type": 102, "body": 0}},
        {"ie": 108, "forallE": {"name": 11, "binderInfo": "default", "type": 101, "body": 107}},
        {"ie": 109, "forallE": {"name": 11, "binderInfo": "implicit", "type": 100, "body": 108}},
        {"ie": 110, "app": {"fn": 105, "arg": 102}},
        {"ie": 111, "app": {"fn": 110, "arg": 101}},
        {"ie": 112, "app": {"fn": 111, "arg": 101}},
        {"ie": 113, "forallE": {"name": 11, "binderInfo": "default", "type": 101, "body": 112}},
        {"ie": 114, "forallE": {"name": 11, "binderInfo": "implicit", "type": 100, "body": 113}},
        {"ie": 115, "forallE": {"name": 11, "binderInfo": "default", "type": 0, "body": 0}},
        {"ie": 116, "forallE": {"name": 11, "binderInfo": "default", "type": 0, "body": 115}},
        {"ie": 117, "app": {"fn": 106, "arg": 104}},
        {"ie": 118, "app": {"fn": 117, "arg": 103}},
        {"ie": 119, "forallE": {"name": 11, "binderInfo": "default", "type": 102, "body": 102}},
        {"ie": 120, "forallE": {"name": 11, "binderInfo": "default", "type": 102, "body": 104}},
        {"ie": 121, "forallE": {"name": 11, "binderInfo": "default", "type": 120, "body": 118}},
        {"ie": 122, "forallE": {"name": 11, "binderInfo": "default", "type": 119, "body": 121}},
        {"ie": 123, "forallE": {"name": 11, "binderInfo": "default", "type": 0, "body": 122}},
        {"ie": 124, "forallE": {"name": 11, "binderInfo": "default", "type": 0, "body": 123}},
        {"ie": 125, "app": {"fn": 106, "arg": 102}},
        {"ie": 126, "app": {"fn": 125, "arg": 101}},
        {"ie": 127, "app": {"fn": 7, "arg": 0}},
        {"ie": 128, "app": {"fn": 127, "arg": 103}},
        {"ie": 129, "app": {"fn": 128, "arg": 102}},
        {"ie": 130, "forallE": {"name": 11, "binderInfo": "default", "type": 126, "body": 129}},
        {"ie": 131, "forallE": {"name": 11, "binderInfo": "implicit", "type": 0, "body": 130}},
        {"ie": 132, "forallE": {"name": 11, "binderInfo": "implicit", "type": 0, "body": 131}},
        {
            "inductive": {
                "types": [{"name": 6, "levelParams": [98], "type": 109, "numParams": 2, "isUnsafe": False}],
                "ctors": [{"name": 95, "induct": 6, "cidx": 0, "numParams": 2, "numFields": 0, "levelParams": [98], "type": 114, "isUnsafe": False}],
            }
        },
        {
            "inductive": {
                "types": [{"name": 96, "levelParams": [], "type": 116, "numParams": 2, "isUnsafe": False}],
                "ctors": [{"name": 97, "induct": 96, "cidx": 0, "numParams": 2, "numFields": 2, "levelParams": [], "type": 124, "isUnsafe": False}],
            }
        },
        {"axiom": {"name": 90, "levelParams": [], "type": 132, "isUnsafe": False}},
    ]
    propext_raw = _build_synthetic_ndjson(target_type_ie=22, extra_records=canonical_propext_records)
    assert audit_ndjson_bytes(propext_raw, decl, tier="kernel_pure")["ok"], "canonical propext should pass kernel_pure"
    res_px = audit_ndjson_bytes(propext_raw, decl, tier="zero_axiom")
    assert not res_px["ok"] and any("forbids axioms" in f for f in res_px["findings"]), res_px

    # 2. Forged `axiom propext : Prop`, forged 2-component `Quot.sound : False`, and dotted `«Quot.sound»` MUST FAIL kernel_pure!
    forged_px_raw = _build_synthetic_ndjson(
        target_type_ie=22,
        extra_records=[
            {"in": 90, "str": {"pre": 0, "str": "propext"}},
            {"axiom": {"name": 90, "levelParams": [], "type": 0, "isUnsafe": False}},
        ],
    )
    res_fpx = audit_ndjson_bytes(forged_px_raw, decl, tier="kernel_pure")
    assert not res_fpx["ok"] and any("non-canonical standard axioms" in f for f in res_fpx["findings"]), res_fpx

    forged_qs_raw = _build_synthetic_ndjson(
        target_type_ie=22,
        extra_records=[
            {"in": 90, "str": {"pre": 0, "str": "Quot"}},
            {"in": 91, "str": {"pre": 90, "str": "sound"}},
            {"axiom": {"name": 91, "levelParams": [], "type": 5, "isUnsafe": False}},
        ],
    )
    res_fqs = audit_ndjson_bytes(forged_qs_raw, decl, tier="kernel_pure")
    assert not res_fqs["ok"] and any("non-canonical standard axioms" in f for f in res_fqs["findings"]), res_fqs

    dotted_qs_raw = _build_synthetic_ndjson(
        target_type_ie=22,
        extra_records=[
            {"in": 90, "str": {"pre": 0, "str": "Quot.sound"}},
            {"axiom": {"name": 90, "levelParams": [], "type": 5, "isUnsafe": False}},
        ],
    )
    res_dqs = audit_ndjson_bytes(dotted_qs_raw, decl, tier="kernel_pure")
    assert not res_dqs["ok"] and any("disallowed axioms" in f and "«Quot.sound»" in f for f in res_dqs["findings"]), res_dqs

    # 3. Lean v4.38.0 `byteArrayVal` expr record fails closed
    v320_raw = _build_synthetic_ndjson(
        target_type_ie=22,
        extra_records=[{"ie": 199, "byteArrayVal": [1, 2, 3]}],
    )
    res_v320 = audit_ndjson_bytes(v320_raw, decl, tier="kernel_pure")
    assert not res_v320["ok"] and any("unsupported expr record kinds" in f for f in res_v320["findings"]), res_v320

    quot_raw = _build_synthetic_ndjson(
        target_type_ie=22,
        extra_records=[
            {"in": 91, "str": {"pre": 0, "str": "Quot"}},
            {"quot": {"name": 91, "levelParams": [], "kind": "type", "type": 1}},
        ],
    )
    assert audit_ndjson_bytes(quot_raw, decl, tier="kernel_pure")["ok"], "Quot should pass kernel_pure"
    res_qt = audit_ndjson_bytes(quot_raw, decl, tier="zero_axiom")
    assert not res_qt["ok"] and any("forbids quot" in f for f in res_qt["findings"]), res_qt

    opaque_raw = _build_synthetic_ndjson(
        target_type_ie=22,
        extra_records=[
            {"in": 92, "str": {"pre": 0, "str": "String"}},
            {"in": 93, "str": {"pre": 92, "str": "Internal"}},
            {"in": 94, "str": {"pre": 93, "str": "append"}},
            {"opaque": {"name": 94, "all": [94], "levelParams": [], "type": 2, "value": 4, "isUnsafe": False}},
        ],
    )
    assert audit_ndjson_bytes(opaque_raw, decl, tier="kernel_pure")["ok"], "opaque should pass kernel_pure"
    res_op = audit_ndjson_bytes(opaque_raw, decl, tier="zero_axiom")
    assert not res_op["ok"] and any("forbids opaque" in f for f in res_op["findings"]), res_op

    def_raw = _build_synthetic_ndjson(target_type_ie=22, target_kind="def")
    res_def = audit_ndjson_bytes(def_raw, decl, tier="zero_axiom")
    assert not res_def["ok"] and not res_def["target_is_proof"] and any("target_is_proof=False" in f for f in res_def["findings"]), res_def

    # Pin drift negative control
    bad_pin = {
        "decl": decl,
        "target_type_sha256": "0" * 64,
        "target_type_cone_sha256": clean_a["target_type_cone_sha256"],
    }
    drift_res = audit_ndjson_bytes(_build_synthetic_ndjson(target_type_ie=22), decl, expected_pin=bad_pin)
    assert not drift_res["ok"] and any("target_type_sha256 drift" in f for f in drift_res["findings"])


def _audit_gz_worker(task: tuple[str, str, str, dict[str, Any] | None, str]) -> tuple[str, str, dict[str, Any]]:
    key, decl, gz_path_str, expected_pin, tier = task
    gz_path = pathlib.Path(gz_path_str)
    if not gz_path.is_file():
        return key, decl, {"ok": False, "decl": decl, "tier": tier, "findings": [f"missing {gz_path}"]}
    raw = gzip.decompress(gz_path.read_bytes())
    return key, decl, audit_ndjson_bytes(raw, decl, expected_pin=expected_pin, tier=tier)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Layer 1 pure-Python lean4export 3.1.0 NDJSON signature & binder gate")
    ap.add_argument("--self-test", action="store_true", help="Run adversarial negative-control mutant suite")
    ap.add_argument("--audit-dir", type=pathlib.Path, default=None, help="Audit the closures of all system proofs in directory")
    ap.add_argument("--pins", type=pathlib.Path, default=DEFAULT_PINS_PATH, help="Canonical digest pin JSON path")
    ap.add_argument("--update-pins", action="store_true", help="Write/refresh canonical digest pins after passing audit")
    ap.add_argument(
        "--tier",
        choices=("kernel_pure", "zero_axiom"),
        default=DEFAULT_TIER,
        help="Verification trust tier (default: kernel_pure; zero_axiom enforces CIC_0)",
    )
    ap.add_argument("--jobs", type=int, default=min(8, max(1, os.cpu_count() or 1)), help="Parallel worker count for --audit-dir")
    args = ap.parse_args(argv)

    t0 = time.monotonic()
    if args.self_test:
        run_self_test()
        print("Layer 1 NDJSON signature gate --self-test PASSED (19/19 adversarial mutants killed, 0% rename churn).")

    if args.audit_dir is not None:
        sys.path.insert(0, str(REPO_ROOT / "scripts"))
        import export_proofs as ep  # noqa: E402

        pins_doc: dict[str, Any] = {}
        if not args.update_pins:
            if not args.pins.is_file():
                print(f"Layer 1 NDJSON signature gate FAILED: no pin file {args.pins}", file=sys.stderr)
                return 1
            pins_doc = json.loads(args.pins.read_text(encoding="utf-8")).get("proofs", {})

        tasks = [
            (
                spec["key"],
                spec["decl"],
                str(args.audit_dir / f"{spec['key']}.ndjson.gz"),
                pins_doc.get(spec["key"]),
                resolve_entry_tier(spec, args.tier),
            )
            for spec in ep.SYSTEM_PROOFS
        ]
        if args.jobs > 1 and len(tasks) > 1:
            with ProcessPoolExecutor(max_workers=args.jobs) as pool:
                results = list(pool.map(_audit_gz_worker, tasks))
        else:
            results = [_audit_gz_worker(t) for t in tasks]

        new_pins: dict[str, Any] = {}
        failures: list[str] = []
        for key, decl, res in results:
            if not args.update_pins and key not in pins_doc:
                failures.append(f"{key} ({decl}): no signature pin in {args.pins}")
            if not res["ok"]:
                for f in res["findings"]:
                    failures.append(f"{key} ({decl}): {f}")
            new_pins[key] = {
                "decl": decl,
                "binder_count": res.get("binder_count", 0),
                "target_type_sha256": res.get("target_type_sha256", ""),
                "target_type_cone_sha256": res.get("target_type_cone_sha256", ""),
            }

        if failures:
            print(f"Layer 1 NDJSON signature gate FAILED ({len(failures)} finding(s)):", file=sys.stderr)
            for f in failures:
                print(f"  - {f}", file=sys.stderr)
            return 1

        if args.update_pins:
            payload = {
                "schema": "physproof-system-headline-signature-pins-v1",
                "council_decision": "CNL-20261209-F1FD",
                "exporter_format": "lean4export 3.1.0",
                "proof_count": len(new_pins),
                "proofs": new_pins,
            }
            args.pins.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
            print(f"Updated {args.pins} ({len(new_pins)} canonical target-type + cone SHA-256 pins).")

        dt = round(time.monotonic() - t0, 2)
        print(
            f"Layer 1 NDJSON signature gate PASSED ({len(new_pins)}/{len(ep.SYSTEM_PROOFS)} closures audited, "
            f"0 vacuous binders, 0 leaked checker hyps, 0 digest drifts, {dt}s)."
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
