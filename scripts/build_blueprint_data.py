#!/usr/bin/env python3
"""Build static JSON data for the OMathGeo Blueprint site (`geo.omath.fun`).

Outputs (default: `blueprint/web/public/data/`):
  - `blueprint.json`        : summary metrics, 5-state DAG nodes/edges, Lean 4 snippets, 3-track roadmap
  - `flow/en/<id>.json`     : English two-column proof, proof tree & algebraic steps
  - `flow/zh/<id>.json`     : Chinese two-column proof, proof tree & algebraic steps

Runs identically in both `euclid-skills` and the exported `OMathGeo` open-source repository.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from lib.theorems import TOPIC_ZH_TO_EN
from lib.theorems import load as load_theorems
from lib.theorems.metrics import (
    EUCLIDEAN_AXIOMS,
    compute_library_metrics,
    select_optimization_candidates,
)
from lib.theorems.texts import theorem_text
from lib.viz.flow_tree import build_flow

SETS_DIR = ROOT / "lib/theorems/sets"
LEAN_DIR = ROOT / "lean/GeoLib"
TASKS_PATH = ROOT / "blueprint/tasks.yaml"
DEFAULT_OUT = ROOT / "blueprint/web/public/data"


def _read_set(name: str) -> set[str]:
    p = SETS_DIR / f"{name}.set"
    if not p.exists():
        return set()
    return {
        line.strip()
        for line in p.read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.strip().startswith("#")
    }


def _extract_lean_statements() -> dict[str, str]:
    p = LEAN_DIR / "Statements.lean"
    if not p.exists():
        return {}
    txt = p.read_text(encoding="utf-8")
    out: dict[str, list[str]] = {}
    # Match `  name : ∀ ...` fields inside CoreStatementAxioms and UnprovedStatements
    # NOTE: Use `\Z` (NOT `$`, because `re.M` makes `$` match end-of-line and truncate at line 1!)
    pat = re.compile(
        r"(^  ([a-z][A-Za-z0-9_]+) : ∀.*?)(?=\n  [a-z][A-Za-z0-9_]+ : ∀|\n\n(?:--|class|end|theorem)|\Z)",
        re.M | re.S,
    )
    for m in pat.finditer(txt):
        block = m.group(1).strip()
        raw_id = m.group(2)
        base_id = re.sub(r"_c\d+$", "", raw_id)
        out.setdefault(base_id, []).append(block)
    return {k: "\n\n".join(v) for k, v in out.items()}


def _extract_mathlib_data() -> tuple[dict[str, str], set[str], set[str], dict[str, str], dict[str, str]]:
    """Return `(mathlib_theorems, model_verified_ids, witness_audited_ids, model_proofs, model_proof_sources)`."""
    mathlib_dir = LEAN_DIR / "Mathlib"
    mathlib_theorems: dict[str, str] = {}
    model_proofs_raw: dict[str, list[str]] = {}
    model_proof_sources: dict[str, str] = {}

    thm_file = mathlib_dir / "Theorems.lean"
    if thm_file.exists():
        txt = thm_file.read_text(encoding="utf-8")
        parts = re.split(r"(?=^theorem\s+)", txt, flags=re.M)
        for part in parts:
            m = re.match(r"^theorem\s+([A-Za-z0-9_]+)\s*\n", part)
            if m:
                code = re.sub(r"\nend\s+GeoLib\.Mathlib\.Theorems\s*\Z", "", part.strip()).strip()
                mathlib_theorems[m.group(1)] = code

    model_verified: set[str] = set(mathlib_theorems.keys())
    mathlib_root = LEAN_DIR / "Mathlib.lean"
    if mathlib_root.exists():
        m_inst = re.search(
            r"instance\s+instUnprovedStatementsE2\s*:\s*GeoLib\.UnprovedStatements\s+E2\s+where\b(.*?)(?:\n(?:instance|theorem|lemma|end)\b|\Z)",
            mathlib_root.read_text(encoding="utf-8"),
            re.S,
        )
        if m_inst:
            for name in re.findall(r"^\s+([a-z][A-Za-z0-9_]+)\s*:=", m_inst.group(1), re.M):
                model_verified.add(re.sub(r"_c\d+$", "", name))

    # Extract full `lemma u_<id>` / `theorem u_<id>` proofs from Mathlib/*Unproved.lean
    decl_pat = re.compile(
        r"(^(?:private\s+)?(?:theorem|lemma)\s+(?:u_([A-Za-z0-9_]+)|([A-Za-z0-9_]+)_R2)\b.*?)"
        r"(?=\n(?:--\s*──|(?:private\s+)?(?:theorem|lemma|def|instance)\s+|end\s+GeoLib)|\Z)",
        re.M | re.S,
    )
    for fname in ("OrderUnproved.lean", "AngleUnproved.lean", "CircleUnproved.lean"):
        p = mathlib_dir / fname
        if p.exists():
            txt = p.read_text(encoding="utf-8")
            rel_src = f"lean/GeoLib/Mathlib/{fname}"
            for m in decl_pat.finditer(txt):
                raw = m.group(2) or m.group(3)
                base = re.sub(r"_c\d+$", "", raw)
                block = m.group(1).strip()
                model_verified.add(base)
                model_proofs_raw.setdefault(base, []).append(block)
                model_proof_sources[base] = rel_src

    # Extract `CoreStatementAxioms R2` proofs (axioms & predicate definitions) from Model/R2/CoreAxioms.lean
    core_ax = LEAN_DIR / "Model" / "R2" / "CoreAxioms.lean"
    if core_ax.exists():
        txt = core_ax.read_text(encoding="utf-8")
        rel_src = "lean/GeoLib/Model/R2/CoreAxioms.lean"
        # Index helper lemmas in CoreAxioms.lean so 1-line delegations can display their underlying proof too
        helper_blocks: dict[str, str] = {}
        helper_pat = re.compile(
            r"(^(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_]+)\b.*?)"
            r"(?=\n(?:--\s|(?:private\s+)?(?:theorem|lemma|def|instance)\s+|end\s+GeoLib)|\Z)",
            re.M | re.S,
        )
        for hm in helper_pat.finditer(txt):
            helper_blocks[hm.group(2)] = hm.group(1).strip()

        inst_m = re.search(
            r"^(?:noncomputable\s+)?instance\s*(?:[A-Za-z0-9_]+\s*)?:\s*(?:GeoLib\.)?CoreStatementAxioms\s+R2\s+where\b(.*?)"
            r"(?=\n^(?:noncomputable\s+)?(?:instance|theorem|lemma|end)\b|\Z)",
            txt,
            re.M | re.S,
        )
        if inst_m:
            inst_body = inst_m.group(1)
            field_pat = re.compile(
                r"(^  ([a-z][A-Za-z0-9_]+)\b.*?)(?=\n  [a-z][A-Za-z0-9_]+\b|\Z)",
                re.M | re.S,
            )
            for fm in field_pat.finditer(inst_body):
                raw = fm.group(2)
                base = re.sub(r"_c\d+$", "", raw)
                fblock = fm.group(1).rstrip()
                # Strip trailing top-level section comment lines that belong to the next field
                fblock_lines = fblock.splitlines()
                while fblock_lines and fblock_lines[-1].lstrip().startswith("--"):
                    fblock_lines.pop()
                fblock = "\n".join(fblock_lines).strip()
                model_verified.add(base)
                if base not in model_proofs_raw:
                    # Check if RHS delegates to a local helper lemma
                    used_helpers = [
                        h_code
                        for h_name, h_code in helper_blocks.items()
                        if re.search(rf"\b{re.escape(h_name)}\b", fblock)
                    ]
                    combined = ("\n\n".join(used_helpers) + "\n\n" + fblock).strip() if used_helpers else fblock
                    model_proofs_raw.setdefault(base, []).append(combined)
                    model_proof_sources[base] = rel_src
        else:
            for name in re.findall(r"\b([a-z][A-Za-z0-9_]+)\s*:=", txt):
                model_verified.add(re.sub(r"_c\d+$", "", name))

    witness_audited: set[str] = set()
    wfile = mathlib_dir / "WitnessAudit.lean"
    if wfile.exists():
        witness_audited = set(re.findall(r"^theorem\s+witness_([A-Za-z0-9_]+)\s*:", wfile.read_text(encoding="utf-8"), re.M))

    model_proofs = {k: "\n\n".join(v) for k, v in model_proofs_raw.items()}
    return mathlib_theorems, model_verified, witness_audited, model_proofs, model_proof_sources


def _extract_lean_proofs() -> dict[str, str]:
    p = LEAN_DIR / "Proofs.lean"
    if not p.exists():
        return {}
    txt = p.read_text(encoding="utf-8")
    out: dict[str, str] = {}
    parts = re.split(r"(?=^theorem\s+proof_)", txt, flags=re.M)
    for part in parts:
        m = re.match(r"^theorem\s+proof_([A-Za-z0-9_]+)", part)
        if m:
            code = re.sub(r"\nend\s+GeoLib\.Proofs\s*$", "", part.strip()).strip()
            out[m.group(1)] = code
    return out


def _extract_deps(proof_code: str, all_ids: set[str], self_id: str) -> list[str]:
    deps: set[str] = set()
    for d in re.findall(r"\bproof_([A-Za-z0-9_]+)\b", proof_code):
        if d != self_id and d in all_ids:
            deps.add(d)
    for s in re.findall(r"GeoLib\.Statements\.([A-Za-z0-9_]+)", proof_code):
        base = s if s in all_ids else re.sub(r"_c\d+$", "", s)
        if base != self_id and base in all_ids:
            deps.add(base)
    return sorted(deps)


PARALLEL_AXIOMS = set(EUCLIDEAN_AXIOMS)


def _count_lean_steps(proof_code: str) -> int:
    """Count primitive inference steps (`have` / `let` / `exact` / `refine`) in a Lean proof."""
    if not proof_code:
        return 0
    return max(1, len(re.findall(r"^\s*(?:have|let|exact|refine|obtain|rcases)\b", proof_code, re.M)))


def _format_statement(tid: str, locale: str) -> tuple[str, str]:
    tt = theorem_text(tid, locale)
    name = tt.name or tid
    stmt = re.sub(r"\{([A-Za-z0-9_]+)\}", r"\1", tt.template or "").strip()
    return name, stmt


def build_blueprint_data(out_dir: Path, *, write_flows: bool = True) -> dict:
    lib = load_theorems()
    try:
        from scripts.export_omath_geo import render_clean_thm as _render_clean_thm
    except ImportError:
        _render_clean_thm = None

    def _strip_private_sections(raw_text: str) -> str:
        out_lines: list[str] = []
        skip_indent: int | None = None
        for ln in raw_text.splitlines():
            stripped = ln.lstrip()
            indent = len(ln) - len(stripped)
            if skip_indent is not None:
                if stripped and indent <= skip_indent and re.match(r"^[A-Za-z_]\w*\s*:", stripped):
                    skip_indent = None
                else:
                    continue
            if re.match(r"^(?:witness|counter)\s*:", stripped):
                skip_indent = indent
                continue
            out_lines.append(ln)
        return "\n".join(out_lines).strip()

    def _clean_thm_source(tid: str) -> str:
        t_ = lib.get(tid)
        if not t_:
            return ""
        if _render_clean_thm is not None:
            return _render_clean_thm(t_, include_proof=bool(t_.proof.strip())).strip()
        src_name = getattr(t_, "source", None) or f"{tid}.thm"
        p_ = ROOT / "lib/theorems" / src_name
        if p_.exists():
            return _strip_private_sections(p_.read_text(encoding="utf-8"))
        return ""
    basic = _read_set("basic")
    implicit = _read_set("implicit")
    classical = _read_set("classical")
    tasks_raw = yaml.safe_load(TASKS_PATH.read_text(encoding="utf-8")) if TASKS_PATH.exists() else {}
    tracks = tasks_raw.get("tracks", {})

    lean_stmts = _extract_lean_statements()
    lean_proofs = _extract_lean_proofs()
    mathlib_theorems, model_verified_ids, witness_audited_ids, model_proofs, model_proof_sources = _extract_mathlib_data()
    all_ids = set(lib.keys())

    # Determine which IDs belong to the Blueprint graph:
    # Start from `basic` closure and union all proved theorems in Proofs.lean plus all
    # CoreStatementAxioms / UnprovedStatements entries in Statements.lean so zero Lean
    # assumptions are hidden from the Blueprint graph (#165).
    visited = set(basic)
    q = list(basic)
    while q:
        cur = q.pop()
        code = lean_proofs.get(cur)
        if not code:
            continue
        for dep in _extract_deps(code, all_ids, cur):
            if dep not in visited:
                visited.add(dep)
                q.append(dep)
    exported_ids = visited | (set(lean_proofs.keys()) & all_ids) | (set(lean_stmts.keys()) & all_ids)

    nodes_by_id: dict[str, dict] = {}
    edges: list[dict[str, str]] = []
    used_by: dict[str, set[str]] = {}

    for tid in sorted(exported_ids):
        t = lib[tid]
        en_name, en_stmt = _format_statement(tid, "en")
        zh_name, zh_stmt = _format_statement(tid, "zh")
        is_proved = tid in lean_proofs
        has_dsl = bool(t.proof)
        mathlib_sig = mathlib_theorems.get(tid, "")
        is_model_verified = (tid in model_verified_ids) or (t.kind in ("axiom", "definition"))
        is_witness_audited = tid in witness_audited_ids
        if t.kind == "axiom":
            status = "axiom"
        elif t.kind == "definition":
            status = "definition"
        elif is_proved:
            status = "verified"
        elif has_dsl:
            status = "compiler_gap"
        elif is_model_verified:
            status = "mathlib_backed"
        else:
            status = "ready"

        set_name = (
            "basic" if tid in basic
            else ("implicit" if tid in implicit else ("classical" if tid in classical else "definition"))
        )
        deps = _extract_deps(lean_proofs[tid], exported_ids, tid) if is_proved else []
        for d in deps:
            edges.append({"source": d, "target": tid})
            used_by.setdefault(d, set()).add(tid)

        topics = [TOPIC_ZH_TO_EN.get(x, x) for x in (t.topic or [])]
        lean_stmt = lean_stmts.get(tid, "")
        if not lean_stmt and is_proved:
            lean_stmt = lean_proofs[tid].split(":= by", 1)[0].strip()

        if t.kind == "axiom":
            verification_tier = "axiom"
        elif t.kind == "definition":
            verification_tier = "definition"
        elif is_proved and mathlib_sig:
            verification_tier = "mathlib_proved"
        elif is_model_verified:
            verification_tier = "mathlib_backed"
        else:
            verification_tier = "open_conjecture"

        nodes_by_id[tid] = {
            "id": tid,
            "kind": t.kind,
            "set": set_name,
            "isImplicit": tid in implicit,
            "status": status,
            "verificationTier": verification_tier,
            "modelVerified": is_model_verified,
            "witnessAudited": is_witness_audited,
            "mathlibTheorem": mathlib_sig,
            "modelProof": model_proofs.get(tid, ""),
            "modelProofSource": model_proof_sources.get(tid, ""),
            "topics": topics,
            "en": {"name": en_name, "statement": en_stmt},
            "zh": {"name": zh_name, "statement": zh_stmt},
            "deps": deps,
            "usedBy": [],
            "hasProof": has_dsl,
            "leanVerified": is_proved,
            "thmSource": _clean_thm_source(tid),
            "leanStatement": lean_stmt,
            "leanProof": lean_proofs.get(tid, ""),
        }

    # Add Track 1 open theorems from blueprint/tasks.yaml
    for item in tracks.get("track1_theorems", []):
        tid = item["id"]
        if tid in nodes_by_id:
            continue
        prereqs = [p for p in (item.get("prereqs") or []) if p in nodes_by_id or any(x["id"] == p for x in tracks.get("track1_theorems", []))]
        all_prereqs_green = all(
            nodes_by_id.get(p, {}).get("status") in ("verified", "mathlib_backed", "axiom", "definition")
            for p in prereqs
        )
        status = "ready" if (item.get("status") != "planned" and all_prereqs_green) else "planned"
        en_stmt = _format_statement(tid, "en")[1] if tid in lib else ""
        zh_stmt = _format_statement(tid, "zh")[1] if tid in lib else ""
        nodes_by_id[tid] = {
            "id": tid,
            "kind": "theorem",
            "set": "track1",
            "status": status,
            "verificationTier": "open_conjecture",
            "modelVerified": tid in model_verified_ids,
            "witnessAudited": tid in witness_audited_ids,
            "mathlibTheorem": mathlib_theorems.get(tid, ""),
            "topics": item.get("topics") or [],
            "reference": item.get("reference", ""),
            "difficulty": item.get("difficulty", "medium"),
            "en": {"name": item["title_en"], "statement": en_stmt},
            "zh": {"name": item["title_zh"], "statement": zh_stmt},
            "deps": prereqs,
            "usedBy": [],
            "hasProof": False,
            "leanVerified": False,
            "thmSource": _clean_thm_source(tid),
            "leanStatement": lean_stmts.get(tid, ""),
            "leanProof": "",
        }
        for p in prereqs:
            edges.append({"source": p, "target": tid})
            used_by.setdefault(p, set()).add(tid)

    for tid, consumers in used_by.items():
        if tid in nodes_by_id:
            nodes_by_id[tid]["usedBy"] = sorted(consumers)

    # ---- Empirical Metamathematics metrics (#147) & Superaxiom Unlock Impact (#148) ----
    # 1. Ancestor & descendant closures + topological depth + Neutral vs Euclidean fingerprint
    anc_memo: dict[str, set[str]] = {}
    depth_memo: dict[str, int] = {}
    visiting_anc: set[str] = set()

    def _ancestors(u: str) -> set[str]:
        if u in anc_memo:
            return anc_memo[u]
        if u in visiting_anc:
            return set()
        visiting_anc.add(u)
        res: set[str] = set()
        for d in nodes_by_id.get(u, {}).get("deps", []):
            if d in nodes_by_id:
                res.add(d)
                res |= _ancestors(d)
        visiting_anc.discard(u)
        anc_memo[u] = res
        return res

    visiting_d: set[str] = set()

    def _depth(u: str) -> int:
        if u in depth_memo:
            return depth_memo[u]
        if u in visiting_d:
            return 0
        visiting_d.add(u)
        n_ = nodes_by_id.get(u)
        if not n_ or n_["kind"] != "theorem":
            d_ = 0
        else:
            deps_ = [d for d in n_["deps"] if d in nodes_by_id]
            d_ = (max((_depth(d) for d in deps_), default=0) + 1) if deps_ else 1
        visiting_d.discard(u)
        depth_memo[u] = d_
        return d_

    desc_memo: dict[str, set[str]] = {}
    visiting_desc: set[str] = set()

    def _descendants(u: str) -> set[str]:
        if u in desc_memo:
            return desc_memo[u]
        if u in visiting_desc:
            return set()
        visiting_desc.add(u)
        res: set[str] = set()
        for c in nodes_by_id.get(u, {}).get("usedBy", []):
            if c in nodes_by_id:
                res.add(c)
                res |= _descendants(c)
        visiting_desc.discard(u)
        desc_memo[u] = res
        return res

    mc_memo: dict[str, int] = {}
    visiting_mc: set[str] = set()

    def _machine_steps(u: str) -> int:
        if u in mc_memo:
            return mc_memo[u]
        if u in visiting_mc:
            return 0
        visiting_mc.add(u)
        n_ = nodes_by_id.get(u)
        if not n_:
            val = 0
        elif not n_["leanVerified"]:
            val = 1 if n_["kind"] in ("axiom", "definition") else 0
        else:
            local = _count_lean_steps(n_.get("leanProof", ""))
            val = local + sum(_machine_steps(d) for d in n_["deps"] if d in nodes_by_id)
        visiting_mc.discard(u)
        mc_memo[u] = val
        return val

    lib_metrics = compute_library_metrics(
        lib,
        implicit_ids=implicit,
        deps_override={tid: n["deps"] for tid, n in nodes_by_id.items() if tid in lib and n["leanVerified"]},
    )

    for tid, node in nodes_by_id.items():
        anc = _ancestors(tid)
        desc = _descendants(tid)
        node["depth"] = _depth(tid)
        node["unlocksCount"] = len(desc)
        node["isNeutral"] = (tid not in PARALLEL_AXIOMS) and not bool(anc & PARALLEL_AXIOMS)
        node["machineCodeSteps"] = _machine_steps(tid)
        m = lib_metrics.get(tid)
        if m is not None:
            node["axiomCount"] = m.axiom_count
            node["axioms"] = list(m.axioms)
            node["pastLightCone"] = m.past_light_cone
            node["implicitDeps"] = m.implicit_deps
            node["directImplicitDeps"] = m.direct_implicit_deps
            node["directRefs"] = m.direct_refs
            node["proofSteps"] = m.proof_steps
            node["auxConstructions"] = m.aux_constructions
            node["dagSteps"] = m.dag_steps
            node["expandedSteps"] = m.expanded_steps

    # 2. Transitive Reduction (Skeleton edges): edge (u -> v) is skeleton iff no intermediate node w != u,v
    #    has w in usedBy(u) (or reachable from u) and v in descendants(w) (i.e. u ->+ w ->+ v).
    for e in edges:
        u, v = e["source"], e["target"]
        u_out = nodes_by_id.get(u, {}).get("usedBy", [])
        e["skeleton"] = not any(
            w != v and w in nodes_by_id and v in _descendants(w)
            for w in u_out
        )

    # 3. Track 2 implicit lemmas sorted by downstream unlock impact (Superaxiom ranking, #148)
    implicit_tasks = []
    for tid in tracks.get("track3_axioms", {}).get("implicit_unproved", []):
        n_ = nodes_by_id.get(tid)
        if not n_:
            continue
        implicit_tasks.append({
            "id": tid,
            "title_en": n_["en"]["name"],
            "title_zh": n_["zh"]["name"],
            "statement_en": n_["en"]["statement"],
            "statement_zh": n_["zh"]["statement"],
            "topics": n_["topics"],
            "unlocksCount": n_["unlocksCount"],
            "depth": n_["depth"],
            "modelVerified": bool(n_.get("modelVerified")),
        })
    implicit_tasks.sort(key=lambda x: (-x["unlocksCount"], x["id"]))

    # 4. Proof Optimization Challenge candidates (Wolfram-inspired Proof Golf & Refactor)
    optimization_candidates = []
    for item in select_optimization_candidates(lib_metrics, lib, limit=10):
        n_ = nodes_by_id.get(item["id"])
        if not n_:
            continue
        optimization_candidates.append({
            **item,
            "title_en": n_["en"]["name"],
            "title_zh": n_["zh"]["name"],
            "topics": n_["topics"],
        })

    # Write bilingual flow JSONs for all proved theorems in exported_ids
    flow_count = 0
    if write_flows:
        for loc in ("en", "zh"):
            fdir = out_dir / "flow" / loc
            fdir.mkdir(parents=True, exist_ok=True)
            for tid in sorted(exported_ids):
                t = lib[tid]
                if not t.proof:
                    continue
                flow = build_flow(tid, lib, locale=loc)
                # Mark implicit steps so UI can toggle hide/show implicit steps
                for row in flow.get("rows", []):
                    r = row.get("rule")
                    if r and r in implicit:
                        row["isImplicit"] = True
                (fdir / f"{tid}.json").write_text(
                    json.dumps(flow, ensure_ascii=False, separators=(",", ":")),
                    encoding="utf-8",
                )
                if loc == "en":
                    flow_count += 1

    # Compute live summary
    summary = tasks_raw.get("summary") or {}
    summary.update({
        "graph_nodes": len(nodes_by_id),
        "graph_edges": len(edges),
        "verified_nodes": sum(1 for n in nodes_by_id.values() if n["status"] == "verified"),
        "ready_nodes": sum(1 for n in nodes_by_id.values() if n["status"] == "ready"),
        "compiler_gap_nodes": sum(1 for n in nodes_by_id.values() if n["status"] == "compiler_gap"),
        "planned_nodes": sum(1 for n in nodes_by_id.values() if n["status"] == "planned"),
        "axiom_nodes": sum(1 for n in nodes_by_id.values() if n["status"] == "axiom"),
        "definition_nodes": sum(1 for n in nodes_by_id.values() if n["status"] == "definition"),
        "mathlib_exported_nodes": sum(1 for n in nodes_by_id.values() if n.get("mathlibTheorem")),
        "model_verified_nodes": sum(1 for n in nodes_by_id.values() if n.get("modelVerified")),
        "witness_audited_nodes": sum(1 for n in nodes_by_id.values() if n.get("witnessAudited")),
        "mathlib_backed_nodes": sum(1 for n in nodes_by_id.values() if n.get("verificationTier") == "mathlib_backed"),
        "implicit_ids": sorted(implicit & exported_ids),
        "neutral_geometry_count": sum(1 for n in nodes_by_id.values() if n["kind"] == "theorem" and n["leanVerified"] and n["isNeutral"]),
        "euclidean_geometry_count": sum(1 for n in nodes_by_id.values() if n["kind"] == "theorem" and n["leanVerified"] and not n["isNeutral"]),
        "max_depth": max((n["depth"] for n in nodes_by_id.values()), default=0),
        "skeleton_edges": sum(1 for e in edges if e.get("skeleton")),
    })

    payload = {
        "schema": 1,
        "project": "OMathGeo",
        "repoUrl": "https://github.com/mathedu4all/omath-geo",
        "embedBaseUrl": "https://omath.fun",
        "summary": summary,
        "nodes": [nodes_by_id[k] for k in sorted(nodes_by_id)],
        "edges": edges,
        "tracks": {
            **tracks,
            "implicit_tasks": implicit_tasks,
            "optimization_candidates": optimization_candidates,
        },
    }

    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "blueprint.json").write_text(
        json.dumps(payload, ensure_ascii=False, separators=(",", ":")),
        encoding="utf-8",
    )
    return {"nodes": len(nodes_by_id), "edges": len(edges), "flows": flow_count}


def main() -> int:
    ap = argparse.ArgumentParser(description="Build static JSON data for OMathGeo Blueprint site")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output directory")
    ap.add_argument("--no-flows", action="store_true", help="Skip generating per-theorem flow JSON files")
    args = ap.parse_args()

    stats = build_blueprint_data(args.out, write_flows=not args.no_flows)
    print(f"Built Blueprint data in {args.out}: {stats['nodes']} nodes, {stats['edges']} edges, {stats['flows']} bilingual flows")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
