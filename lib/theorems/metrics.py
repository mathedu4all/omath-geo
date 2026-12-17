"""Empirical metamathematics & proof-quality metrics for OMathGeo.

Inspired by Stephen Wolfram, *The Empirical Metamathematics of Euclid and Beyond*
(arXiv:2107.07337, 2021). Computes deterministic, graph-theoretic and syntactic
metrics purely from `.thm` proofs (with optional Lean dependency graph override)
so both the Blueprint UI and `scripts/check_thm.py --diff-metrics` evaluate
proof improvements against a single canonical DAG.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Mapping

from lib.dsl import parser as dsl_parser

# Axioms strictly equivalent to / depending on Euclid's Parallel Postulate (P5).
# Note: `parallel_judgment_corresponding_angle` (Euclid I.28) holds in Neutral Geometry.
EUCLIDEAN_AXIOMS: frozenset[str] = frozenset(
    {
        "parallel_unique",
        "perp_parallel_transfer",
        "perp_parallel_perp_postulate",
        "area_rectangle",
    }
)

ROOT = Path(__file__).resolve().parent.parent.parent
IMPLICIT_SET_PATH = ROOT / "lib" / "theorems" / "sets" / "implicit.set"


def load_implicit_set() -> set[str]:
    """Load the set of `implicit` diagram/order lemma IDs."""
    if not IMPLICIT_SET_PATH.exists():
        return set()
    return {
        ln.strip()
        for ln in IMPLICIT_SET_PATH.read_text(encoding="utf-8").splitlines()
        if ln.strip() and not ln.strip().startswith("#")
    }


@dataclass(frozen=True)
class ProofMetrics:
    theorem_id: str
    has_proof: bool
    is_neutral: bool
    axiom_count: int
    axioms: tuple[str, ...]
    depth: int
    past_light_cone: int
    future_light_cone: int
    implicit_deps: int
    direct_implicit_deps: int
    direct_refs: int
    proof_steps: int
    aux_constructions: int
    dag_steps: int
    expanded_steps: int

    def pareto_vector(self) -> tuple[int, int, int, int, int, int, int, int]:
        """Lower-is-better vector used for Pareto dominance checks."""
        return (
            0 if self.is_neutral else 1,
            self.axiom_count,
            self.implicit_deps,
            self.depth,
            self.past_light_cone,
            self.dag_steps,
            self.aux_constructions,
            self.proof_steps,
        )

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["axioms"] = list(self.axioms)
        return d


def parse_local_proof_stats(thm: Any, all_ids: set[str]) -> tuple[int, int, int, list[str]]:
    """Return `(proof_steps, aux_constructions, direct_refs, direct_dep_ids)` for a Theorem."""
    src = (getattr(thm, "proof_body", "") or getattr(thm, "proof", "") or "").strip()
    if not src:
        return 0, 0, 0, []
    script = dsl_parser.parse(src)
    steps = len(script.steps) + sum(len(c.get("steps", [])) for c in script.cases)
    aux = len(script.construction) + sum(len(c.get("construction", [])) for c in script.cases)
    all_refs = set(script.theorem_refs)
    deps = sorted(r for r in all_refs if r in all_ids and r != thm.id)
    return steps, aux, len(all_refs), deps


def compute_library_metrics(
    lib: Mapping[str, Any],
    *,
    implicit_ids: set[str] | None = None,
    deps_override: Mapping[str, list[str]] | None = None,
) -> dict[str, ProofMetrics]:
    """Compute Wolfram-inspired metamathematical proof metrics across `lib`."""
    implicit = load_implicit_set() if implicit_ids is None else set(implicit_ids)
    all_ids = set(lib.keys())

    local_steps: dict[str, int] = {}
    local_aux: dict[str, int] = {}
    local_refs: dict[str, int] = {}
    deps_map: dict[str, list[str]] = {}
    used_by: dict[str, set[str]] = {tid: set() for tid in all_ids}

    for tid, thm in lib.items():
        steps, aux, n_refs, dsl_deps = parse_local_proof_stats(thm, all_ids)
        local_steps[tid] = steps
        local_aux[tid] = aux
        local_refs[tid] = n_refs
        if deps_override is not None and tid in deps_override:
            deps = sorted({d for d in deps_override[tid] if d in all_ids and d != tid})
        else:
            deps = dsl_deps
        deps_map[tid] = deps
        for d in deps:
            used_by.setdefault(d, set()).add(tid)

    anc_memo: dict[str, set[str]] = {}
    vis_anc: set[str] = set()

    def _ancestors(u: str) -> set[str]:
        if u in anc_memo:
            return anc_memo[u]
        if u in vis_anc:
            return set()
        vis_anc.add(u)
        res: set[str] = set()
        for d in deps_map.get(u, ()):
            res.add(d)
            res |= _ancestors(d)
        vis_anc.discard(u)
        anc_memo[u] = res
        return res

    desc_memo: dict[str, set[str]] = {}
    vis_desc: set[str] = set()

    def _descendants(u: str) -> set[str]:
        if u in desc_memo:
            return desc_memo[u]
        if u in vis_desc:
            return set()
        vis_desc.add(u)
        res: set[str] = set()
        for c in used_by.get(u, ()):
            res.add(c)
            res |= _descendants(c)
        vis_desc.discard(u)
        desc_memo[u] = res
        return res

    depth_memo: dict[str, int] = {}
    vis_depth: set[str] = set()

    def _depth(u: str) -> int:
        if u in depth_memo:
            return depth_memo[u]
        if u in vis_depth:
            return 0
        vis_depth.add(u)
        thm = lib.get(u)
        if not thm or thm.kind != "theorem":
            val = 0
        else:
            ds = deps_map.get(u, ())
            val = (max((_depth(d) for d in ds), default=0) + 1) if ds else 1
        vis_depth.discard(u)
        depth_memo[u] = val
        return val

    exp_memo: dict[str, int] = {}
    vis_exp: set[str] = set()

    def _expanded_steps(u: str) -> int:
        if u in exp_memo:
            return exp_memo[u]
        if u in vis_exp:
            return 0
        vis_exp.add(u)
        thm = lib.get(u)
        if not thm:
            val = 0
        elif thm.kind != "theorem" or not thm.proof:
            val = 1
        else:
            val = max(1, local_steps[u]) + sum(_expanded_steps(d) for d in deps_map.get(u, ()))
        vis_exp.discard(u)
        exp_memo[u] = val
        return val

    out: dict[str, ProofMetrics] = {}
    for tid, thm in lib.items():
        anc = _ancestors(tid)
        desc = _descendants(tid)
        axioms_used = sorted(
            a for a in (anc | ({tid} if thm.kind == "axiom" else set()))
            if a in lib and lib[a].kind == "axiom"
        )
        is_neutral = (tid not in EUCLIDEAN_AXIOMS) and not bool(anc & EUCLIDEAN_AXIOMS)
        past_theorems = [a for a in anc if a in lib and lib[a].kind == "theorem"]
        implicit_count = sum(1 for a in anc if a in implicit)
        direct_implicit_count = sum(1 for d in deps_map.get(tid, ()) if d in implicit)
        has_proof = bool(thm.proof)
        if has_proof:
            dag_steps = local_steps[tid] + sum(local_steps[a] for a in anc if local_steps.get(a, 0) > 0)
        else:
            dag_steps = 0

        out[tid] = ProofMetrics(
            theorem_id=tid,
            has_proof=has_proof,
            is_neutral=is_neutral,
            axiom_count=len(axioms_used),
            axioms=tuple(axioms_used),
            depth=_depth(tid),
            past_light_cone=len(past_theorems),
            future_light_cone=len(desc),
            implicit_deps=implicit_count,
            direct_implicit_deps=direct_implicit_count,
            direct_refs=local_refs[tid],
            proof_steps=local_steps[tid],
            aux_constructions=local_aux[tid],
            dag_steps=dag_steps,
            expanded_steps=_expanded_steps(tid) if has_proof else 0,
        )
    return out


METRIC_FIELDS: tuple[tuple[str, str, str], ...] = (
    ("is_neutral", "Geometry", "Neutral > Euclidean"),
    ("axiom_count", "Axiom Footprint", "lower"),
    ("implicit_deps", "Implicit Deps", "lower"),
    ("depth", "Causal Depth", "lower"),
    ("past_light_cone", "Past Light Cone", "lower"),
    ("dag_steps", "DAG Total Steps", "lower"),
    ("aux_constructions", "Aux Constructions", "lower"),
    ("proof_steps", "DSL Steps", "lower"),
    ("direct_refs", "Direct Refs", "info"),
    ("expanded_steps", "Expanded Cost", "info"),
)


def compare_proof_metrics(old: ProofMetrics, new: ProofMetrics) -> dict[str, Any]:
    """Compare two proofs of the same theorem using Pareto dominance.

    Returns dict with:
      - verdict: `STRICTLY_BETTER` | `EQUAL` | `TRADE_OFF` | `REGRESSION`
      - tier: improvement tier string when `STRICTLY_BETTER`, else `""`
      - improved / worsened: lists of metric keys
      - deltas: per-metric `{old, new, delta}` map
    """
    ov = old.pareto_vector()
    nv = new.pareto_vector()
    keys = (
        "is_neutral",
        "axiom_count",
        "implicit_deps",
        "depth",
        "past_light_cone",
        "dag_steps",
        "aux_constructions",
        "proof_steps",
    )
    improved: list[str] = []
    worsened: list[str] = []
    for k, a, b in zip(keys, ov, nv):
        if b < a:
            improved.append(k)
        elif b > a:
            worsened.append(k)

    if improved and not worsened:
        verdict = "STRICTLY_BETTER"
        if any(k in ("is_neutral", "axiom_count", "implicit_deps") for k in improved):
            tier = "Tier 1 (Axiom / Purity)"
        elif any(k in ("depth", "past_light_cone") for k in improved):
            tier = "Tier 2 (Graph Structure)"
        else:
            tier = "Tier 3 (Conciseness)"
    elif not improved and not worsened:
        verdict = "EQUAL"
        tier = ""
    elif worsened and not improved:
        verdict = "REGRESSION"
        tier = ""
    else:
        verdict = "TRADE_OFF"
        tier = ""

    deltas: dict[str, dict[str, Any]] = {}
    for field_name, _, _ in METRIC_FIELDS:
        a = getattr(old, field_name)
        b = getattr(new, field_name)
        delta = (int(b) - int(a)) if isinstance(a, (int, bool)) and isinstance(b, (int, bool)) else None
        deltas[field_name] = {"old": a, "new": b, "delta": delta}

    return {
        "verdict": verdict,
        "tier": tier,
        "improved": improved,
        "worsened": worsened,
        "deltas": deltas,
    }


def select_optimization_candidates(
    metrics: Mapping[str, ProofMetrics],
    lib: Mapping[str, Any],
    *,
    limit: int = 10,
) -> list[dict[str, Any]]:
    """Select the highest-value existing proved theorems for Proof Golf & Refactor."""
    scored: list[tuple[float, str, str]] = []
    for tid, m in metrics.items():
        thm = lib.get(tid)
        if not thm or thm.kind != "theorem" or not m.has_proof:
            continue
        # Only highlight proofs with concrete local room to simplify
        if m.proof_steps < 14 and m.aux_constructions < 2 and m.direct_implicit_deps == 0:
            continue
        leverage = 1.0 + 0.12 * min(m.future_light_cone, 40)
        score = (
            m.proof_steps * 1.2
            + m.aux_constructions * 5.0
            + m.direct_implicit_deps * 8.0
            + max(0, m.depth - 8) * 1.0
        ) * leverage

        if m.future_light_cone >= 10 and (m.proof_steps >= 16 or m.aux_constructions >= 2):
            reason = "high_leverage"
        elif m.direct_implicit_deps >= 2:
            reason = "implicit_debt"
        elif m.aux_constructions >= 4:
            reason = "many_aux"
        else:
            reason = "long_proof"
        scored.append((score, tid, reason))

    scored.sort(key=lambda x: (-x[0], x[1]))
    results: list[dict[str, Any]] = []
    for score, tid, reason in scored[:limit]:
        m = metrics[tid]
        results.append(
            {
                "id": tid,
                "reason": reason,
                "score": round(score, 1),
                "proofSteps": m.proof_steps,
                "auxConstructions": m.aux_constructions,
                "depth": m.depth,
                "pastLightCone": m.past_light_cone,
                "futureLightCone": m.future_light_cone,
                "axiomCount": m.axiom_count,
                "implicitDeps": m.implicit_deps,
                "isNeutral": m.is_neutral,
            }
        )
    return results
