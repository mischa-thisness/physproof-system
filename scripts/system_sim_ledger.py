#!/usr/bin/env python3
"""Self-Improvement Memory (`SystemSIM`) for `physproof-system` RV64/SoC CEGIS & Multi-ISA `metal/` CRSI.

Standalone pure Python >= 3.10 standard-library implementation (`schema: "physproof-system-sim/v1"`,
`KERNEL_AUTHORITY == 0`, zero external dependencies, zero PII):
  - Enforces the PhysProof Constitutional Model Floor (`M#11633`, amended):
      * `run_scope="standard"` (proving, coding, swarms, audits): requires `>= Gemini Neon`
        (`XHigh` default, `High`, `Medium`, `Low`, `Orchestrator (Neon)`).
      * `run_scope="research"` (research, `/deep-research`, reconnaissance): allows `Gemini Carbon`
        (`High` default, `Medium`, `Low`, `Orchestrator (Carbon)`) as well as `Gemini Neon`.
      * `run_scope="corpus_module_swarm"`: allows `Gemini Helium` strictly when `target_module_count >= 50`.
      * Unconditionally hard-bans `Argon`, `Flash`, `Hydrogen`, `"inherit"`, and active 7B
        open-weights models across all scopes (`0` exceptions).
  - Indexes Layer 1–4 & `metal/` attempts under canonical root causes `SYS-P1..SYS-P6`:
      * `SYS-P1`: `CON_RON_WHNFCORE_FUEL`
      * `SYS-P2`: `POST_CODEGEN_CT_VIOLATION`
      * `SYS-P3`: `LP64_CALLEE_SAVED_CLOBBER`
      * `SYS-P4`: `ZERO_MATHLIB_TACTIC_OR_ESCAPE_LEAK`
      * `SYS-P5`: `CROSS_ISA_PCBM_IDIOM_TRANSFER`
      * `SYS-P6`: `MUTANT_RETENTION_REGRESSION`
  - Enforces `evaluate_repair_churn_gate()`: `<= 40%` Gen 2–3 repair churn AND `100%` mutant
    retention across `15` Lean RTL + `6` `CIC_0` CMOS + `6` forged-LRAT / RV64 VCG controls,
    where these were run. The CEGIS hook does not run them, so its verdict has no retention rate.
  - Enforces fail-closed TCB self-modification firewall (zero edits to `metal/tcb/*`, `TRUST.md`,
    `scripts/check_trust_surface.py`, `silicon/PhysProofSoC/Mutants/*`, `lean-toolchain`, etc.).
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
import datetime as dt
import hashlib
import json
from pathlib import Path
import re
from typing import Any, Mapping, Sequence

SCHEMA_SYSTEM_SIM = "physproof-system-sim/v1"
KERNEL_AUTHORITY = 0
DEFAULT_SYSTEM_POLICY_MODEL = "Gemini Neon (XHigh)"
DEFAULT_RESEARCH_POLICY_MODEL = "Gemini Carbon (High)"
MIN_CORPUS_SWARM_MODULES = 50
ALLOWED_RUN_SCOPES: frozenset[str] = frozenset({"standard", "research", "corpus_module_swarm"})

MAX_REPAIR_CHURN_RATIO = 0.40
REQUIRED_RTL_MUTANTS = 15
REQUIRED_CMOS_MUTANTS = 6
REQUIRED_FORGED_LRAT_CONTROLS = 6

CANONICAL_SYSTEM_ROOT_CAUSES: dict[str, dict[str, str]] = {
    "SYS-P1": {
        "code": "CON_RON_WHNFCORE_FUEL",
        "layer": "L1-L4",
        "description": "Lean kernel whnfCore / con-ron / con-leche reduction fuel exhaustion on large bitvec/state terms.",
    },
    "SYS-P2": {
        "code": "POST_CODEGEN_CT_VIOLATION",
        "layer": "L2-OS/metal",
        "description": "Post-codegen constant-time violation (secret-dependent branch, variable-latency op, or memory index).",
    },
    "SYS-P3": {
        "code": "LP64_CALLEE_SAVED_CLOBBER",
        "layer": "L2-OS",
        "description": "RV64 LP64 ABI violation clobbering callee-saved registers (s0-s11 / sp / ra) in leaf kernel.",
    },
    "SYS-P4": {
        "code": "ZERO_MATHLIB_TACTIC_OR_ESCAPE_LEAK",
        "layer": "L1-L4",
        "description": "Disallowed Mathlib dependency, custom axiom, sorryAx, or compiler escape hatch in zero-Mathlib core.",
    },
    "SYS-P5": {
        "code": "CROSS_ISA_PCBM_IDIOM_TRANSFER",
        "layer": "L1-metal",
        "description": "Cross-ISA RV64GC / AArch64 / x86-64 .pcbm idiom transfer or instruction compression counterexample.",
    },
    "SYS-P6": {
        "code": "MUTANT_RETENTION_REGRESSION",
        "layer": "L3-Silicon/metal",
        "description": "Regression in hardware RTL (15), pure-CIC_0 CMOS (6), or forged-LRAT / VCG (6) negative controls.",
    },
}

_AMBIGUOUS_ALIASES: frozenset[str] = frozenset(
    {"", "inherit", "default", "auto", "none", "null", "pro", "standard"}
)
_FLASH_BAN_RE = re.compile(r"\bflash(?:\s+lite)?\b")
_ARGON_BAN_RE = re.compile(r"\bargon\b")
_SUB_NEON_BAN_RE = re.compile(
    r"\b(?:hydrogen|deepseek\s+prover|kimina\s+prover|goedel\s+prover|qwen2\s*5?\s*coder|qwen|llama|mistral|7b|8b|3b|1\s*5b)\b"
)
_ORCHESTRATOR_NEON_RE = re.compile(r"^orchestrator\s+neon$")
_ORCHESTRATOR_CARBON_RE = re.compile(r"^orchestrator\s+carbon$")
_NEON_SPEC_RE = re.compile(
    r"^(?:gemini\s+(?:4\s+)?)?neon(?:\s+(low|medium|high|xhigh|extra(?:\s+high)?))?$"
)
_CARBON_SPEC_RE = re.compile(
    r"^(?:gemini\s+(?:4\s+)?)?carbon(?:\s+(low|medium|high))?$"
)
_HELIUM_SPEC_RE = re.compile(
    r"^(?:gemini\s+(?:4\s+)?)?helium(?:\s+(low|medium|high|xhigh|extra(?:\s+high)?))?$"
)
_TIER_LABELS: dict[str, str] = {
    "low": "Low",
    "medium": "Medium",
    "high": "High",
    "xhigh": "XHigh",
    "extra": "XHigh",
    "extra high": "XHigh",
}

_PII_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("windows_home_path", re.compile(r"[A-Za-z]:\\+Users\\+[^\\\s\"']+", re.IGNORECASE)),
    ("windows_posix_home_path", re.compile(r"[A-Za-z]:/+Users/+[^/\s\"']+", re.IGNORECASE)),
    ("macos_home_path", re.compile(r"/Users/[A-Za-z0-9._-]+/")),
    ("linux_home_path", re.compile(r"/home/[A-Za-z0-9._-]+/")),
    ("personal_email", re.compile(r"\b[A-Za-z0-9._%+-]+@(?:gmail|googlemail|icloud|proton|fastmail|yahoo|outlook|hotmail)\.[A-Za-z]{2,}\b", re.IGNORECASE)),
    ("tailscale_fqdn", re.compile(r"\b[A-Za-z0-9-]+\.[A-Za-z0-9-]+\.ts\.net\b", re.IGNORECASE)),
    ("private_ipv4", re.compile(r"\b(?:100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])|192\.168|172\.(?:1[6-9]|2\d|3[01])|10\.\d{1,3})\.\d{1,3}\.\d{1,3}\b")),
    ("local_hostname", re.compile(r"\b[A-Za-z0-9-]+\.(?:local|lan|home\.arpa|internal)\b", re.IGNORECASE)),
    ("secret_token", re.compile(r"\b(?:ghp_|gho_|github_pat_|cfut_|op_service_account_?|crsr_|whsec_|sk-[A-Za-z0-9]|ya29\.)[A-Za-z0-9_.-]{10,}")),
)

_FORBIDDEN_SYSTEM_EXACT: frozenset[str] = frozenset(
    {
        "trust.md",
        "lean-toolchain",
        "scripts/check_trust_surface.py",
        "scripts/lean_packages.py",
        "scripts/proof_gate.py",
        "scripts/test_proof_gate.py",
        "scripts/audit_env.lean",
        "scripts/ndjson_signature_gate.py",
        "scripts/headline_signature_pins.json",
        "silicon/physproofsoc/cmos0.lean",
        "silicon/physproofsoc/cmosmutants0.lean",
        "silicon/physproofsoc/lrat0.lean",
        "silicon/physproofsoc/q411mactile.lean",
        "os/physproofos/pccwiregate0.lean",
        "os/physproofos/q411pcbmcompiler0.lean",
    }
)
_FORBIDDEN_SYSTEM_PREFIXES: tuple[str, ...] = (
    "metal/tcb/",
    "silicon/physproofsoc/mutants/",
    ".github/",
)


class SystemModelPolicyError(ValueError):
    """Fail-closed exception raised when a model violates the Neon floor in physproof-system."""


class SystemSimFirewallError(ValueError):
    """Fail-closed exception for SystemSIM TCB or schema violations."""


@dataclass(frozen=True)
class RepairChurnGateVerdict:
    ok: bool
    repair_churn_ratio: float
    max_repair_churn_ratio: float
    mutant_retention_rate: float | None
    rtl_killed: int | None
    rtl_total: int
    cmos_killed: int | None
    cmos_total: int
    forged_lrat_killed: int | None
    forged_lrat_total: int
    violations: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def assert_system_zero_pii(text: str, *, context: str = "system_sim") -> None:
    findings: list[str] = []
    for label, rx in _PII_PATTERNS:
        m = rx.search(text)
        if m:
            findings.append(f"[{label}] {m.group(0)[:48]}")
    if findings:
        raise ValueError(f"Zero-PII scrub FAILED for {context}: {findings[:5]}")


def assert_system_model_allowed(
    model_id: str,
    *,
    run_scope: str = "standard",
    target_module_count: int = 1,
) -> str:
    """Enforce Constitutional model policy (`Neon XHigh` default; `Carbon` research-only; `Helium` >=50-mod corpus swarm)."""
    if run_scope not in ALLOWED_RUN_SCOPES:
        raise SystemModelPolicyError(f"Unsupported run_scope={run_scope!r}")
    if isinstance(target_module_count, bool) or not isinstance(target_module_count, int) or target_module_count < 1:
        raise SystemModelPolicyError(f"Invalid target_module_count={target_module_count!r}")
    if not isinstance(model_id, str):
        raise SystemModelPolicyError(f"model_id must be a string (got {type(model_id).__name__})")
    raw = model_id.strip()
    norm = re.sub(r"\s+", " ", re.sub(r"[^a-z0-9]+", " ", raw.lower())).strip()
    if not raw or norm in _AMBIGUOUS_ALIASES:
        raise SystemModelPolicyError(
            f"Ambiguous/blank model {model_id!r} forbidden in physproof-system; use '{DEFAULT_SYSTEM_POLICY_MODEL}'."
        )
    if _FLASH_BAN_RE.search(norm):
        raise SystemModelPolicyError(f"HARD-BANNED model {model_id!r}: Flash is forbidden on PhysProof (0 exceptions).")
    if _ARGON_BAN_RE.search(norm):
        raise SystemModelPolicyError(f"HARD-BANNED model {model_id!r}: Argon is forbidden on PhysProof (0 exceptions).")
    if _SUB_NEON_BAN_RE.search(norm):
        raise SystemModelPolicyError(
            f"HARD-BANNED sub-Neon model {model_id!r}: Hydrogen and active 7B open-weights models are forbidden."
        )
    m_orch_carbon = _ORCHESTRATOR_CARBON_RE.match(norm)
    m_carbon = _CARBON_SPEC_RE.match(norm)
    if m_orch_carbon or m_carbon:
        if run_scope != "research":
            raise SystemModelPolicyError(
                f"Gemini Carbon ({model_id!r}) is authorized strictly for run_scope='research' "
                f"(got run_scope={run_scope!r}); proving, coding, and swarms require '{DEFAULT_SYSTEM_POLICY_MODEL}'."
            )
        if m_orch_carbon:
            return "Orchestrator (Carbon)"
        assert m_carbon is not None
        return f"Gemini Carbon ({_TIER_LABELS[m_carbon.group(1) or 'high']})"
    if _ORCHESTRATOR_NEON_RE.match(norm):
        return "Orchestrator (Neon)"
    m_neon = _NEON_SPEC_RE.match(norm)
    if m_neon:
        return f"Gemini Neon ({_TIER_LABELS[m_neon.group(1) or 'xhigh']})"
    m_helium = _HELIUM_SPEC_RE.match(norm)
    if m_helium:
        if run_scope != "corpus_module_swarm":
            raise SystemModelPolicyError(
                f"Gemini Helium ({model_id!r}) is forbidden in run_scope={run_scope!r}; "
                f"standard physproof-system runs require >= Gemini Neon."
            )
        if target_module_count < MIN_CORPUS_SWARM_MODULES:
            raise SystemModelPolicyError(
                f"Gemini Helium ({model_id!r}) requires target_module_count >= {MIN_CORPUS_SWARM_MODULES} "
                f"(got {target_module_count})."
            )
        return f"Gemini Helium ({_TIER_LABELS[m_helium.group(1) or 'high']})"
    raise SystemModelPolicyError(
        f"Unrecognized/disallowed model {model_id!r}; physproof-system requires '{DEFAULT_SYSTEM_POLICY_MODEL}'."
    )


def assert_system_components_allowed(touched_components: Sequence[str]) -> tuple[str, ...]:
    """Fail-closed TCB firewall blocking edits to `metal/tcb/*`, `TRUST.md`, mutants, or `..`."""
    if not touched_components:
        raise SystemSimFirewallError("touched_components must be non-empty.")
    out: list[str] = []
    for raw in touched_components:
        if not isinstance(raw, str) or not raw.strip():
            raise SystemSimFirewallError(f"Invalid touched_component: {raw!r}")
        norm = raw.strip().replace("\\", "/")
        while norm.startswith("./"):
            norm = norm[2:]
        norm = norm.lstrip("/")
        parts = [p for p in norm.split("/") if p and p != "."]
        if not parts or ".." in parts:
            raise SystemSimFirewallError(f"Path traversal or empty component blocked: {raw!r}")
        clean = "/".join(parts)
        low = clean.lower()
        if (
            low in _FORBIDDEN_SYSTEM_EXACT
            or any(low.startswith(pref) or low == pref.rstrip("/") for pref in _FORBIDDEN_SYSTEM_PREFIXES)
            or parts[-1].lower() in {"trust.md", "lean-toolchain", "lakefile.toml", "lakefile.lean"}
            or any(parts[i].lower() == "metal" and parts[i + 1].lower() == "tcb" for i in range(len(parts) - 1))
        ):
            raise SystemSimFirewallError(
                f"SystemSIM TCB firewall BLOCKED immutable component {raw!r} (kernel_authority == 0)."
            )
        out.append(clean)
    return tuple(out)


def evaluate_repair_churn_gate(
    *,
    total_attempts: int,
    repair_attempts: int,
    rtl_killed: int | None = None,
    rtl_total: int = REQUIRED_RTL_MUTANTS,
    cmos_killed: int | None = None,
    cmos_total: int = REQUIRED_CMOS_MUTANTS,
    forged_lrat_killed: int | None = None,
    forged_lrat_total: int = REQUIRED_FORGED_LRAT_CONTROLS,
    max_repair_churn_ratio: float = MAX_REPAIR_CHURN_RATIO,
) -> RepairChurnGateVerdict:
    """Evaluate the `<= 40%` Gen 2–3 repair-churn gate + `100%` 27-mutant retention gate.

    A kill count of `None` means that nobody ran those mutants. The gate then judges the churn
    alone and reports no retention rate.
    """
    violations: list[str] = []
    if total_attempts <= 0:
        churn = 0.0
    else:
        churn = round(float(repair_attempts) / float(total_attempts), 4)
    if repair_attempts < 0 or total_attempts < 0 or repair_attempts > total_attempts:
        violations.append(f"invalid_attempt_counts: repair={repair_attempts}, total={total_attempts}")
    if churn > max_repair_churn_ratio:
        violations.append(
            f"repair_churn_exceeded: {churn:.4f} > {max_repair_churn_ratio:.2f} ceiling"
        )
    if rtl_total < REQUIRED_RTL_MUTANTS or (rtl_killed is not None and rtl_killed < rtl_total):
        violations.append(
            f"rtl_mutant_regression: {rtl_killed}/{rtl_total} killed (required {REQUIRED_RTL_MUTANTS}/{REQUIRED_RTL_MUTANTS})"
        )
    if cmos_total < REQUIRED_CMOS_MUTANTS or (cmos_killed is not None and cmos_killed < cmos_total):
        violations.append(
            f"cmos_mutant_regression: {cmos_killed}/{cmos_total} killed (required {REQUIRED_CMOS_MUTANTS}/{REQUIRED_CMOS_MUTANTS})"
        )
    if forged_lrat_total < REQUIRED_FORGED_LRAT_CONTROLS or (
        forged_lrat_killed is not None and forged_lrat_killed < forged_lrat_total
    ):
        violations.append(
            f"forged_lrat_control_regression: {forged_lrat_killed}/{forged_lrat_total} killed "
            f"(required {REQUIRED_FORGED_LRAT_CONTROLS}/{REQUIRED_FORGED_LRAT_CONTROLS})"
        )
    tot_m = max(1, rtl_total + cmos_total + forged_lrat_total)
    counts = (rtl_killed, cmos_killed, forged_lrat_killed)
    measured = [c for c in counts if c is not None]
    retention = round(sum(measured) / tot_m, 4) if len(measured) == len(counts) else None
    return RepairChurnGateVerdict(
        ok=len(violations) == 0,
        repair_churn_ratio=churn,
        max_repair_churn_ratio=max_repair_churn_ratio,
        mutant_retention_rate=retention,
        rtl_killed=rtl_killed,
        rtl_total=rtl_total,
        cmos_killed=cmos_killed,
        cmos_total=cmos_total,
        forged_lrat_killed=forged_lrat_killed,
        forged_lrat_total=forged_lrat_total,
        violations=tuple(violations),
    )


class SystemSimLedger:
    """Problem-indexed causal memory (`physproof-system-sim/v1`) for Layers 1–4 & `metal/`."""

    def __init__(
        self,
        *,
        policy_model: str = DEFAULT_SYSTEM_POLICY_MODEL,
        carried_from: dict[str, Any] | None = None,
        problems: list[dict[str, Any]] | None = None,
        repair_churn_gate: dict[str, Any] | None = None,
    ) -> None:
        self.policy_model = assert_system_model_allowed(policy_model, run_scope="standard", target_module_count=1)
        self.carried_from = dict(carried_from) if carried_from else None
        self.problems: list[dict[str, Any]] = [dict(p) for p in (problems or [])]
        self.repair_churn_gate: dict[str, Any] | None = dict(repair_churn_gate) if repair_churn_gate else None

    def _get_or_open_problem(self, sys_problem_id: str, *, opened_round: int) -> dict[str, Any]:
        if sys_problem_id not in CANONICAL_SYSTEM_ROOT_CAUSES:
            raise SystemSimFirewallError(
                f"Unknown canonical SystemSIM root-cause ID {sys_problem_id!r}; "
                f"expected one of {sorted(CANONICAL_SYSTEM_ROOT_CAUSES.keys())}."
            )
        for p in self.problems:
            if p["id"] == sys_problem_id:
                return p
        spec = CANONICAL_SYSTEM_ROOT_CAUSES[sys_problem_id]
        prob = {
            "id": sys_problem_id,
            "code": spec["code"],
            "layer": spec["layer"],
            "root_cause": spec["description"],
            "opened_round": int(opened_round),
            "attempts": [],
        }
        self.problems.append(prob)
        return prob

    def record_attempt(
        self,
        *,
        sys_problem_id: str,
        target_name: str,
        action_summary: str,
        observation_summary: str,
        touched_components: Sequence[str],
        predicted_targets: Sequence[str],
        fixed: Sequence[str],
        missed: Sequence[str],
        source_regressions: Sequence[str] = (),
        round_idx: int = 1,
        policy_model: str | None = None,
        ct_ok: bool = True,
        abi_ok: bool = True,
        wasm_bytes_delta: int = 0,
        reverted_or_replaced: bool = False,
        is_repair_attempt: bool = False,
        counterexample: Mapping[str, Any] | None = None,
    ) -> dict[str, Any]:
        """Validate model policy, TCB boundary, and zero-PII, then append attempt record."""
        canon_model = assert_system_model_allowed(
            policy_model or self.policy_model,
            run_scope="standard",
            target_module_count=1,
        )
        clean_components = assert_system_components_allowed(touched_components)
        preds = [str(t).strip() for t in predicted_targets if str(t).strip()]
        if not preds:
            raise SystemSimFirewallError("predicted_targets must be non-empty.")
        prob = self._get_or_open_problem(sys_problem_id, opened_round=round_idx)
        attempt_id = f"{sys_problem_id}-A{len(prob['attempts']) + 1}"
        rec: dict[str, Any] = {
            "attempt_id": attempt_id,
            "target": target_name.strip(),
            "round": int(round_idx),
            "policy_model": canon_model,
            "action": action_summary.strip(),
            "observation": observation_summary.strip(),
            "touched_components": list(clean_components),
            "predicted_targets": preds,
            "outcome": {
                "fixed": sorted(str(x).strip() for x in fixed if str(x).strip()),
                "missed": sorted(str(x).strip() for x in missed if str(x).strip()),
                "source_regressions": sorted(str(x).strip() for x in source_regressions if str(x).strip()),
                "ct_ok": bool(ct_ok),
                "abi_ok": bool(abi_ok),
                "wasm_bytes_delta": int(wasm_bytes_delta),
                "reverted_or_replaced": bool(reverted_or_replaced),
                "is_repair_attempt": bool(is_repair_attempt),
            },
        }
        if counterexample:
            rec["counterexample"] = dict(counterexample)
        assert_system_zero_pii(json.dumps(rec, sort_keys=True), context="system_sim_record_attempt")
        prob["attempts"].append(rec)
        return rec

    def carry_forward_cross_isa(
        self,
        *,
        source_isa: str,
        target_isas: Sequence[str],
        next_policy_model: str | None = None,
        session_tag: str = "",
    ) -> dict[str, Any]:
        """Record a cross-ISA continual carry-forward provenance block (`RV64IM -> AArch64/x86_64`)."""
        canon_next = assert_system_model_allowed(
            next_policy_model or self.policy_model,
            run_scope="standard",
            target_module_count=1,
        )
        clean_targets = [str(x).strip() for x in target_isas if str(x).strip()]
        if not str(source_isa).strip() or not clean_targets:
            raise SystemSimFirewallError("source_isa and target_isas must be non-empty for cross-ISA carry-forward.")
        carried = {
            "prior_ledger_sha256": self.ledger_sha256(),
            "prior_policy_model": self.policy_model,
            "next_policy_model": canon_next,
            "source_isa": str(source_isa).strip(),
            "target_isas": clean_targets,
            "prior_problem_count": len(self.problems),
            "prior_attempt_count": sum(len(p.get("attempts", [])) for p in self.problems),
            "session_tag": str(session_tag).strip(),
        }
        assert_system_zero_pii(json.dumps(carried, sort_keys=True), context="system_sim_carry_forward")
        self.policy_model = canon_next
        self.carried_from = carried
        return carried

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": SCHEMA_SYSTEM_SIM,
            "kernel_authority": KERNEL_AUTHORITY,
            "policy_model": self.policy_model,
            "canonical_root_causes": sorted(CANONICAL_SYSTEM_ROOT_CAUSES.keys()),
            "carried_from": self.carried_from,
            "repair_churn_gate": self.repair_churn_gate,
            "problems": sorted(self.problems, key=lambda p: str(p["id"])),
        }

    def ledger_sha256(self) -> str:
        raw = json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(raw.encode("utf-8")).hexdigest()

    def save(self, path: Path) -> str:
        raw = json.dumps(self.to_dict(), indent=2, sort_keys=True) + "\n"
        assert_system_zero_pii(raw, context=f"system_sim_save:{path.name}")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(raw, encoding="utf-8")
        return self.ledger_sha256()

    @classmethod
    def load(cls, path: Path) -> "SystemSimLedger":
        raw = path.read_text(encoding="utf-8")
        assert_system_zero_pii(raw, context=f"system_sim_load:{path.name}")
        doc = json.loads(raw)
        if not isinstance(doc, dict) or doc.get("schema") != SCHEMA_SYSTEM_SIM:
            raise SystemSimFirewallError(
                f"Invalid SystemSIM schema: {doc.get('schema') if isinstance(doc, dict) else None!r}"
            )
        if doc.get("kernel_authority") != KERNEL_AUTHORITY:
            raise SystemSimFirewallError(f"Invalid kernel_authority: {doc.get('kernel_authority')!r}")
        return cls(
            policy_model=str(doc.get("policy_model") or DEFAULT_SYSTEM_POLICY_MODEL),
            carried_from=doc.get("carried_from"),
            problems=doc.get("problems") or [],
            repair_churn_gate=doc.get("repair_churn_gate"),
        )


def seed_ledger_from_cegis_results(
    results: Mapping[str, Any],
    *,
    policy_model: str = DEFAULT_SYSTEM_POLICY_MODEL,
) -> SystemSimLedger:
    """Deterministically emit seed `SystemSIM` records from the results of `rv64_cegis_superopt.py`.

    Does NOT touch any `.lean` file or `.bin` ROM (`wasm_bytes_delta == 0`).
    """
    ledger = SystemSimLedger(policy_model=policy_model)
    total_attempts = 0
    repair_attempts = 0

    for target_name in sorted(results.keys()):
        res = results[target_name]
        is_ct_upgrade = (not bool(getattr(res, "baseline_ct_ok", True))) and bool(getattr(res, "opt_ct_ok", True))
        root_pid = "SYS-P2" if is_ct_upgrade else "SYS-P5"
        trace = list(getattr(res, "cegis_trace", ()) or ())
        for idx, step in enumerate(trace, start=1):
            total_attempts += 1
            verified = bool(getattr(step, "verified", False))
            cand_len = int(getattr(step, "candidate_len", 0))
            step_reason = str(getattr(step, "reason", "cegis_step"))
            cex_raw = getattr(step, "counterexample", None)
            cex_fmt = {f"x{k}": f"0x{int(v):x}" for k, v in sorted(cex_raw.items())} if isinstance(cex_raw, Mapping) else None
            # Count post-counterexample refinement attempts (after initial baseline failure) for Gen 2-3 churn metric
            is_repair = (idx >= 2) and (not verified)
            if is_repair:
                repair_attempts += 1
            ledger.record_attempt(
                sys_problem_id=root_pid,
                target_name=target_name,
                action_summary=(
                    f"Candidate {idx}: try a {cand_len}-insn branchless LP64 RV64IM program "
                    f"(baseline={len(getattr(res, 'baseline_words', ()))} insns)"
                ),
                observation_summary=(
                    f"Verified {cand_len}-insn winner ({getattr(res, 'verified_vectors', 0)} vectors, "
                    f"CT={getattr(res, 'opt_ct_ok', False)}, ABI={getattr(res, 'opt_abi_ok', False)})"
                    if verified
                    else f"Refuted candidate ({cand_len} insns): {step_reason}"
                ),
                touched_components=["os/scripts/rv64_cegis_superopt.py"],
                predicted_targets=[target_name],
                fixed=[target_name] if verified else [],
                missed=[] if verified else [target_name],
                round_idx=idx,
                policy_model=policy_model,
                ct_ok=bool(getattr(res, "opt_ct_ok", False)) if verified else False,
                abi_ok=bool(getattr(res, "opt_abi_ok", False)) if verified else True,
                wasm_bytes_delta=0,
                reverted_or_replaced=not verified,
                is_repair_attempt=is_repair,
                counterexample=cex_fmt,
            )

    verdict = evaluate_repair_churn_gate(
        total_attempts=total_attempts,
        repair_attempts=repair_attempts,
    )
    ledger.repair_churn_gate = verdict.to_dict()
    return ledger
