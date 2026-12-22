#!/usr/bin/env python3
"""Lightweight public stdio MCP server for OMathGeo (`omathgeo-mcp`).

Route-A zero-leakage boundary:
  - Offline tools read ONLY public `lib/dsl/` and `lib/theorems/` (never `lib/checker/`,
    `lib/model.py`, `lib/lean_export/`, or `lib/grading/`).
  - Remote tools call the hosted OMathGeo API (`/api/verify` and `/api/diagnose`) over HTTPS.
"""
from __future__ import annotations

import json
import os
import re
import sys
import urllib.error
import urllib.request
from difflib import get_close_matches
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from lib.dsl import constructions as C  # noqa: E402
from lib.dsl import predicates as P  # noqa: E402
from lib.dsl import rules as R  # noqa: E402
from lib.dsl.parser import parse as parse_proof  # noqa: E402
from lib.dsl.semantic_catalog import (  # noqa: E402
    LOGIC_SIGNATURES,
    QUANTIFIER_SIGNATURES,
    TERM_SIGNATURES,
    construction_signature,
    predicate_argument_types,
    predicate_definition,
)
from lib.theorems import load as load_theorems  # noqa: E402
from lib.theorems import parse_theorem  # noqa: E402

DEFAULT_API_URL = os.environ.get("OMATH_GEO_API_URL", "https://geo.omath.fun").rstrip("/")

TOOLS: list[dict[str, Any]] = [
    {
        "name": "lookup_geometry",
        "description": (
            "Look up exact OMathGeo DSL signatures for predicates (60), constructions (43), "
            "built-in rules (23), numeric terms, quantifiers, and logical operators."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "names": {
                    "type": "array",
                    "items": {"type": "string"},
                    "minItems": 1,
                    "maxItems": 12,
                },
            },
            "required": ["names"],
            "additionalProperties": False,
        },
        "annotations": {"readOnlyHint": True, "idempotentHint": True},
    },
    {
        "name": "search_rules",
        "description": (
            "Search OMathGeo theorems, axioms, and definitions by keyword or prefix "
            "(`topic:...`, `kind:...`, `prem:...`, `concl:...`) to get exact rule IDs and signatures."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "query": {"type": "string", "minLength": 2},
                "limit": {"type": "integer", "minimum": 1, "maximum": 12},
            },
            "required": ["query"],
            "additionalProperties": False,
        },
        "annotations": {"readOnlyHint": True, "idempotentHint": True},
    },
    {
        "name": "lookup_rules",
        "description": "Look up exact built-in or theorem rule IDs and return full signatures (with fuzzy suggestions).",
        "inputSchema": {
            "type": "object",
            "properties": {
                "names": {
                    "type": "array",
                    "items": {"type": "string"},
                    "minItems": 1,
                    "maxItems": 12,
                },
            },
            "required": ["names"],
            "additionalProperties": False,
        },
        "annotations": {"readOnlyHint": True, "idempotentHint": True},
    },
    {
        "name": "check_dsl_syntax",
        "description": (
            "Offline local syntax & vocabulary pre-check for `.thm` or `problem_dsl + proof_dsl` "
            "(checks parser syntax, registered predicates/constructions, and rule ID existence)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "thm": {"type": "string"},
                "problem_dsl": {"type": "string"},
                "proof_dsl": {"type": "string"},
            },
            "additionalProperties": False,
        },
        "annotations": {"readOnlyHint": True, "idempotentHint": True},
    },
    {
        "name": "verify_theorem",
        "description": (
            "Call hosted POST /api/verify for strict theorem-library verification: enforces topological DAG, "
            "rule unification, WFD guards, and deterministic Lean 4 elaboration (no lake execution)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "thm": {"type": "string"},
                "id": {"type": "string"},
                "proof": {"type": "string"},
            },
            "additionalProperties": False,
        },
        "annotations": {"readOnlyHint": True, "idempotentHint": False},
    },
    {
        "name": "diagnose_proof",
        "description": (
            "Call hosted POST /api/diagnose for DAG-free proof & solution diagnosis: combines rule checking "
            "and multi-instance counterexample probing to return step-level verdicts "
            "(VERIFIED_EXPLICIT / VERIFIED_MODULO_IMPLICIT / SUBSTANTIVE_GAP / CLAIM_FALSE / SCOPE_NARROWING)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "thm": {"type": "string"},
                "problem_dsl": {"type": "string"},
                "proof_dsl": {"type": "string"},
                "steps": {"type": "array", "items": {"type": "object"}},
                "aux_constructions_dsl": {"type": "string"},
                "n_instances": {"type": "integer", "minimum": 1, "maximum": 5},
                "include_lean": {"type": "boolean"},
                "id": {"type": "string"},
            },
            "additionalProperties": False,
        },
        "annotations": {"readOnlyHint": True, "idempotentHint": False},
    },
]

_THEOREMS_CACHE: dict[str, Any] | None = None


def _get_theorems() -> dict[str, Any]:
    global _THEOREMS_CACHE
    if _THEOREMS_CACHE is None:
        _THEOREMS_CACHE = load_theorems()
    return _THEOREMS_CACHE


def _format_theorem_sig(tid: str, t: Any) -> dict[str, Any]:
    return {
        "id": tid,
        "kind": getattr(t, "kind", "theorem"),
        "topic": getattr(t, "topic", ""),
        "params": getattr(t, "params", []),
        "premises": [str(p) for p in (getattr(t, "premise", None) or [])],
        "conclusions": [str(c) for c in (getattr(t, "conclude", None) or [])],
    }


def _builtin_rule_names() -> dict[str, Any]:
    return {
        **{k: {"kind": "builtin", "spec": str(v)} for k, v in R.BUILTIN.items()},
        **{k: {"kind": "algebra_meta"} for k in R.ALGEBRA_META},
        **{k: {"kind": "exhaustiveness"} for k in R.EXHAUSTIVENESS},
    }


def _tool_lookup_geometry(args: dict[str, Any]) -> dict[str, Any]:
    names = [str(n).strip() for n in args.get("names", []) if str(n).strip()]
    results: dict[str, Any] = {}
    unknown: list[str] = []
    builtins = _builtin_rule_names()
    for name in names:
        if name in P.PREDICATES:
            results[name] = {
                "category": "predicate",
                "arg_types": predicate_argument_types(name),
                "definition": predicate_definition(name),
            }
            continue
        if name in C.CONSTRUCTIONS:
            results[name] = {"category": "construction", "signature": construction_signature(name)}
            continue
        if name in builtins:
            results[name] = {"category": "builtin_rule", **builtins[name]}
            continue
        if name in TERM_SIGNATURES:
            results[name] = {"category": "term", "signature": TERM_SIGNATURES[name]}
            continue
        if name in QUANTIFIER_SIGNATURES:
            results[name] = {"category": "quantifier", "signature": QUANTIFIER_SIGNATURES[name]}
            continue
        if name in LOGIC_SIGNATURES:
            results[name] = {"category": "logic", "signature": LOGIC_SIGNATURES[name]}
            continue
        unknown.append(name)
    return {"ok": len(unknown) == 0, "found": results, "unknown": unknown}


def _tool_search_rules(args: dict[str, Any]) -> dict[str, Any]:
    query = str(args.get("query", "")).strip()
    limit = max(1, min(12, int(args.get("limit", 8))))
    terms = [t.lower() for t in re.split(r"\s+", query) if t]
    lib = _get_theorems()
    matches: list[dict[str, Any]] = []

    for tid, t in sorted(lib.items()):
        kind = str(getattr(t, "kind", "")).lower()
        topic = str(getattr(t, "topic", "")).lower()
        prem_txt = " ".join(str(p) for p in (getattr(t, "premise", None) or [])).lower()
        concl_txt = " ".join(str(c) for c in (getattr(t, "conclude", None) or [])).lower()
        ref_txt = str(getattr(t, "ref", "")).lower()
        full_txt = f"{tid.lower()} {kind} {topic} {ref_txt} {prem_txt} {concl_txt}"

        ok = True
        for term in terms:
            if term.startswith("topic:"):
                ok = term[6:] in topic
            elif term.startswith("kind:"):
                ok = term[5:] == kind
            elif term.startswith("prem:"):
                ok = term[5:] in prem_txt
            elif term.startswith("concl:"):
                ok = term[6:] in concl_txt
            else:
                ok = term in full_txt
            if not ok:
                break
        if ok:
            matches.append(_format_theorem_sig(tid, t))
            if len(matches) >= limit:
                break

    return {"ok": True, "query": query, "count": len(matches), "matches": matches}


def _tool_lookup_rules(args: dict[str, Any]) -> dict[str, Any]:
    names = [str(n).strip() for n in args.get("names", []) if str(n).strip()]
    lib = _get_theorems()
    builtins = _builtin_rule_names()
    all_ids = sorted(set(lib.keys()) | set(builtins.keys()))
    found: dict[str, Any] = {}
    unknown: list[str] = []
    suggestions: dict[str, list[str]] = {}

    for name in names:
        if name in lib:
            found[name] = _format_theorem_sig(name, lib[name])
        elif name in builtins:
            found[name] = {"id": name, "kind": "builtin_rule", **builtins[name]}
        else:
            unknown.append(name)
            suggestions[name] = get_close_matches(name, all_ids, n=5, cutoff=0.45)

    return {"ok": len(unknown) == 0, "found": found, "unknown": unknown, "suggestions": suggestions}


def _tool_check_dsl_syntax(args: dict[str, Any]) -> dict[str, Any]:
    thm_src = str(args.get("thm") or "")
    problem_dsl = str(args.get("problem_dsl") or "")
    proof_dsl = str(args.get("proof_dsl") or "")
    eff_id = "local_check"
    proof_text = ""

    if thm_src.strip():
        try:
            thm = parse_theorem(thm_src, "<mcp:syntax>")
            eff_id = thm.id
            proof_text = thm.proof
        except Exception as exc:  # noqa: BLE001
            return {
                "ok": False,
                "category": "parse_error",
                "line": getattr(exc, "line", 0) or 0,
                "detail": str(exc),
                "hint": getattr(exc, "hint", "") or "Check .thm syntax against docs/DSL.md.",
            }
        if not proof_text.strip():
            return {"ok": True, "id": eff_id, "has_proof": False, "warnings": [], "note": "Statement parsed cleanly (empty proof block)."}
    elif problem_dsl.strip() or proof_dsl.strip():
        proof_text = "\n".join(p for p in (problem_dsl.strip(), proof_dsl.strip()) if p)
    else:
        return {"ok": False, "category": "invalid_request", "detail": "Provide `thm` or `problem_dsl`/`proof_dsl`."}

    try:
        ps = parse_proof(proof_text, eff_id)
    except Exception as exc:  # noqa: BLE001
        return {
            "ok": False,
            "id": eff_id,
            "category": "parse_error",
            "line": getattr(exc, "line", 0) or 0,
            "detail": str(exc),
            "hint": getattr(exc, "hint", "") or "Check proof DSL syntax against docs/DSL.md.",
        }

    lib = _get_theorems()
    builtins = _builtin_rule_names()
    unknown_rules: list[str] = []
    steps = getattr(ps, "steps", []) or []
    for st in steps:
        rule = str(st.get("rule", "")).strip()
        if rule and rule not in lib and rule not in builtins:
            unknown_rules.append(rule)

    warnings = list(getattr(ps, "warnings", []) or [])
    ok = len(unknown_rules) == 0 and len(warnings) == 0
    return {
        "ok": ok,
        "id": eff_id,
        "steps_count": len(steps),
        "unknown_rules": sorted(set(unknown_rules)),
        "warnings": warnings,
        "note": "Offline syntax check passed. Call `diagnose_proof` or `verify_theorem` for semantic/Lean verification." if ok else "See `unknown_rules` or `warnings`.",
    }


def _post_remote_api(path: str, payload: dict[str, Any]) -> dict[str, Any]:
    base = os.environ.get("OMATH_GEO_API_URL", DEFAULT_API_URL).rstrip("/")
    url = f"{base}{path}"
    headers = {"Content-Type": "application/json", "User-Agent": "omathgeo-mcp/0.1"}
    api_key = os.environ.get("OMATH_GEO_API_KEY", "").strip()
    if api_key:
        headers["Authorization"] = f"Bearer {api_key}"
    req = urllib.request.Request(
        url,
        data=json.dumps(payload, ensure_ascii=False).encode("utf-8"),
        headers=headers,
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=30.0) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        body = exc.read().decode("utf-8", errors="replace")
        try:
            return json.loads(body)
        except Exception:  # noqa: BLE001
            return {"ok": False, "category": f"http_{exc.code}", "detail": body or str(exc)}
    except Exception as exc:  # noqa: BLE001
        return {
            "ok": False,
            "category": "remote_api_unreachable",
            "detail": f"Failed to reach {url}: {exc}",
            "hint": "Check network connectivity or OMATH_GEO_API_URL.",
        }


def call_tool(name: str, arguments: dict[str, Any] | None = None) -> dict[str, Any]:
    """Dispatch one MCP tool call and return a JSON-serializable result dict."""
    args = arguments or {}
    if name == "lookup_geometry":
        return _tool_lookup_geometry(args)
    if name == "search_rules":
        return _tool_search_rules(args)
    if name == "lookup_rules":
        return _tool_lookup_rules(args)
    if name == "check_dsl_syntax":
        return _tool_check_dsl_syntax(args)
    if name == "verify_theorem":
        return _post_remote_api("/api/verify", args)
    if name == "diagnose_proof":
        return _post_remote_api("/api/diagnose", args)
    raise ValueError(f"Unknown MCP tool: {name}")


def _write_msg(msg: dict[str, Any]) -> None:
    sys.stdout.write(json.dumps(msg, ensure_ascii=False) + "\n")
    sys.stdout.flush()


def main() -> int:
    """Run a minimal dependency-free stdio JSON-RPC MCP server."""
    for raw in sys.stdin:
        line = raw.strip()
        if not line:
            continue
        try:
            req = json.loads(line)
        except json.JSONDecodeError as exc:
            _write_msg({"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": str(exc)}})
            continue

        req_id = req.get("id")
        method = req.get("method", "")
        params = req.get("params") or {}

        if method == "initialize":
            _write_msg({
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "protocolVersion": params.get("protocolVersion", "2024-11-05"),
                    "capabilities": {"tools": {}},
                    "serverInfo": {"name": "omathgeo-mcp", "version": "0.1.0"},
                },
            })
        elif method == "notifications/initialized":
            continue
        elif method == "tools/list":
            _write_msg({"jsonrpc": "2.0", "id": req_id, "result": {"tools": TOOLS}})
        elif method == "tools/call":
            t_name = str(params.get("name", ""))
            t_args = params.get("arguments") or {}
            try:
                res = call_tool(t_name, t_args)
                _write_msg({
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": {"content": [{"type": "text", "text": json.dumps(res, ensure_ascii=False, indent=2)}]},
                })
            except Exception as exc:  # noqa: BLE001
                _write_msg({
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": {
                        "isError": True,
                        "content": [{"type": "text", "text": json.dumps({"ok": False, "detail": str(exc)})}],
                    },
                })
        elif req_id is not None:
            _write_msg({"jsonrpc": "2.0", "id": req_id, "error": {"code": -32601, "message": f"Method not found: {method}"}})
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
