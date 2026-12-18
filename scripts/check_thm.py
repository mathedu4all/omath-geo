#!/usr/bin/env python3
"""Local DSL syntax / i18n / DAG checker + Hosted Verify API client for OMathGeo contributors & AI agents.

Usage:
    # 1. Local syntax, i18n, and DAG check (no API key needed)
    python3 scripts/check_thm.py pythagorean_theorem

    # 2. Remote DSL -> Lean 4 compilation via Hosted Verify API (free for individual contributors & sponsors)
    export OMATH_GEO_API_KEY="omgeo_..."
    python3 scripts/check_thm.py pythagorean_theorem --remote

    # 3. Compile via Verify API AND independently verify the returned Lean 4 proof in your local Lean 4 kernel
    python3 scripts/check_thm.py pythagorean_theorem --remote --lean
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from lib.dsl import parser as dsl_parser  # noqa: E402
from lib.dsl import rules as R  # noqa: E402
from lib.theorems import load as load_theorems  # noqa: E402
from lib.theorems import parse_theorem  # noqa: E402
from lib.theorems.metrics import (  # noqa: E402
    METRIC_FIELDS,
    ProofMetrics,
    compare_proof_metrics,
    compute_library_metrics,
)
from lib.viz.flow_tree import build_flow  # noqa: E402

DEFAULT_API_URL = "https://geo.omath.fun/api/verify"
ALL_BUILTIN_RULES = set(R.BUILTIN) | {"angle_ray_transfer", "para_collinear_transfer"}


def check_local(tid: str) -> tuple[bool, list[str], Path | None]:
    """Run local DSL parse, rule-reference, cycle, and bilingual i18n/flow checks."""
    errors: list[str] = []
    thm_path = ROOT / "lib" / "theorems" / f"{tid}.thm"
    if not thm_path.exists():
        return False, [f"File not found: {thm_path}"], None

    try:
        lib = load_theorems()
    except Exception as exc:  # noqa: BLE001
        return False, [f"Failed to parse theorem library: {exc}"], thm_path

    if tid not in lib:
        return False, [f"Theorem ID '{tid}' not loaded from {thm_path.name}"], thm_path

    thm = lib[tid]
    if thm.kind == "theorem" and not thm.proof:
        errors.append("kind is 'theorem' but proof: block is empty")

    # Parse DSL proof, check cited rules exist, and verify no self/cyclic reference
    if thm.proof:
        parsed_cache: dict[str, set[str]] = {}

        def _cited_rules(t_id: str) -> set[str]:
            if t_id not in parsed_cache:
                t_obj = lib.get(t_id)
                if t_obj and t_obj.proof:
                    parsed_cache[t_id] = set(dsl_parser.parse(t_obj.proof).theorem_refs)
                else:
                    parsed_cache[t_id] = set()
            return parsed_cache[t_id]

        try:
            script = dsl_parser.parse(thm.proof)
            parsed_cache[tid] = set(script.theorem_refs)
            for w in script.warnings:
                print(f"  [warn] {w}", file=sys.stderr)
        except Exception as exc:  # noqa: BLE001
            errors.append(f"DSL parse error: {exc}")
            return False, errors, thm_path

        for rule in sorted(parsed_cache[tid]):
            if rule == tid:
                errors.append(f"Circular self-reference: proof cites '{tid}'")
            elif rule not in lib and rule not in ALL_BUILTIN_RULES:
                errors.append(f"Unknown rule '{rule}' (not in lib/theorems/ or built-in rules)")

        # Check transitive cycle via DFS
        visiting: set[str] = set()
        visited: set[str] = set()

        def _has_cycle(cur: str, path: list[str]) -> list[str] | None:
            if cur in visiting:
                return [*path, cur]
            if cur in visited:
                return None
            visiting.add(cur)
            for dep in _cited_rules(cur):
                if dep in lib:
                    cyc = _has_cycle(dep, [*path, cur])
                    if cyc:
                        return cyc
            visiting.remove(cur)
            visited.add(cur)
            return None

        cyc = _has_cycle(tid, [])
        if cyc:
            errors.append(f"Dependency cycle detected: {' -> '.join(cyc)}")

    # Check bilingual i18n files exist & flow_tree renders in both en and zh
    for loc in ("en", "zh"):
        yp = ROOT / "lib" / "theorems" / "i18n" / loc / f"{tid}.yaml"
        if not yp.exists():
            errors.append(f"Missing i18n file: lib/theorems/i18n/{loc}/{tid}.yaml")
    if not errors and thm.proof:
        for loc in ("en", "zh"):
            try:
                flow = build_flow(tid, lib, locale=loc)
                if not flow or not flow.get("rows"):
                    errors.append(f"flow_tree({loc}) produced empty proof rows")
            except Exception as exc:  # noqa: BLE001
                errors.append(f"flow_tree({loc}) failed: {exc}")

    return len(errors) == 0, errors, thm_path


def call_verify_api(tid: str, thm_source: str, api_url: str, api_key: str, timeout: int) -> dict:
    """POST .thm source to the Hosted Verify API to compile DSL -> Lean 4 and get step diagnostics."""
    payload = json.dumps({"id": tid, "thm": thm_source}).encode("utf-8")
    headers = {
        "Content-Type": "application/json",
        "User-Agent": "OMathGeo-CLI/0.1",
    }
    if api_key:
        headers["Authorization"] = f"Bearer {api_key}"
    req = urllib.request.Request(api_url, data=payload, headers=headers, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        body = exc.read().decode("utf-8", errors="replace")[:400]
        if exc.code in (404, 502, 503):
            return {
                "ok": False,
                "category": "api_unavailable",
                "detail": (
                    f"Hosted Verify API ({api_url}) returned HTTP {exc.code}. "
                    "The hosted compile service is currently rolling out; "
                    "you can still open a PR with your locally-checked .thm and maintainers' CI will run Lean 4 verification."
                ),
            }
        return {"ok": False, "category": f"http_{exc.code}", "detail": body}
    except Exception as exc:  # noqa: BLE001
        return {"ok": False, "category": "network_error", "detail": str(exc)}


def verify_lean_locally(tid: str, lean_code: str) -> tuple[bool, str]:
    """Independently type-check returned Lean 4 proof code in the contributor's local Lean 4 kernel."""
    lean_dir = ROOT / "lean"
    if not (lean_dir / "lakefile.lean").exists():
        return False, "lean/lakefile.lean not found"
    if "sorry" in lean_code:
        return False, "Refusing proof containing 'sorry'"

    renamed = re.sub(
        rf"^theorem\s+proof_{re.escape(tid)}\b",
        f"theorem local_check_{tid}",
        lean_code,
        count=1,
        flags=re.M,
    )
    snippet = (
        "import GeoLib.Basic\n"
        "import GeoLib.Predicates\n"
        "import GeoLib.Builtins\n"
        "import GeoLib.Statements\n"
        "import GeoLib.Proofs\n\n"
        "namespace GeoLib.Proofs\n"
        f"{renamed}\n"
        f"#print axioms local_check_{tid}\n"
        "end GeoLib.Proofs\n"
    )
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=lean_dir, prefix=f"_check_{tid}_", delete=False, encoding="utf-8"
    ) as tmp:
        tmp.write(snippet)
        tmp_path = Path(tmp.name)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=180,
        )
        if proc.returncode != 0:
            return False, (proc.stderr or proc.stdout).strip()[:1200]
        combined = f"{proc.stdout}\n{proc.stderr}"
        m_ax = re.search(r"depends on axioms:\s*\[([^\]]*)\]", combined)
        if m_ax:
            allowed = {"propext", "Classical.choice", "Quot.sound"}
            used = {a.strip() for a in m_ax.group(1).split(",") if a.strip()}
            disallowed = sorted(used - allowed)
            if disallowed:
                return False, f"Disallowed Lean axioms in proof: {', '.join(disallowed)}"
        elif "does not depend on any axioms" not in combined:
            return False, f"Could not verify `#print axioms` output:\n{combined.strip()[:800]}"
        return True, ""
    except FileNotFoundError:
        return False, "`lake` not found on PATH. Install Lean 4 via elan (https://github.com/leanprover/elan)."
    finally:
        tmp_path.unlink(missing_ok=True)


def _fmt_metric_val(field: str, val: object) -> str:
    if field == "is_neutral":
        return "Neutral" if val else "Euclidean (P5)"
    return str(val)


def print_metrics(m: ProofMetrics) -> None:
    """Print Wolfram-inspired metamathematical proof quality metrics."""
    print(f"\n[METRICS] {m.theorem_id} (Wolfram Empirical Metamathematics):")
    print(f"  Geometry          : {'Neutral Geometry (no P5)' if m.is_neutral else 'Euclidean (uses P5)'}")
    print(f"  Axiom Footprint   : {m.axiom_count}" + (f" ({', '.join(m.axioms)})" if m.axioms else ""))
    print(f"  Implicit Deps     : {m.implicit_deps} (direct: {m.direct_implicit_deps})")
    print(f"  Causal Depth      : {m.depth}")
    print(f"  Past Light Cone   : {m.past_light_cone} upstream theorems")
    print(f"  Future Light Cone : {m.future_light_cone} downstream nodes")
    print(f"  DSL Steps / Aux   : {m.proof_steps} steps, {m.aux_constructions} aux constructions, {m.direct_refs} direct refs")
    print(f"  DAG / Expanded    : {m.dag_steps} DAG steps / {m.expanded_steps} expanded axiom-tree cost")


def _load_baseline_theorem(tid: str, base: str):
    """Load baseline Theorem from a file path or git revision (default HEAD)."""
    p = Path(base)
    if p.exists() and p.is_file():
        return parse_theorem(p.read_text(encoding="utf-8"), p.name), str(p)
    rel = f"lib/theorems/{tid}.thm"
    proc = subprocess.run(
        ["git", "show", f"{base}:{rel}"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Could not read baseline '{base}:{rel}' ({proc.stderr.strip()})")
    return parse_theorem(proc.stdout, f"{tid}.thm"), f"{base}:{rel}"


def print_diff_metrics(tid: str, base: str) -> int:
    """Compare working-tree theorem proof against baseline using single-DAG Pareto metrics."""
    lib_new = load_theorems()
    if tid not in lib_new:
        print(f"[METRICS FAIL] Theorem '{tid}' not found.")
        return 1
    try:
        old_thm, base_label = _load_baseline_theorem(tid, base)
    except Exception as exc:  # noqa: BLE001
        print(f"[METRICS FAIL] {exc}")
        return 1

    lib_old = dict(lib_new)
    lib_old[tid] = old_thm
    m_old = compute_library_metrics(lib_old)[tid]
    m_new = compute_library_metrics(lib_new)[tid]

    if not m_old.has_proof:
        print(f"\n[DIFF METRICS] {tid}: baseline ({base_label}) has no proof; showing new proof metrics.")
        print_metrics(m_new)
        return 0

    cmp = compare_proof_metrics(m_old, m_new)
    print(f"\n[DIFF METRICS] {tid}  ({base_label} -> working tree)")
    print(f"  {'Metric':<20} {'Before':<16} {'After':<16} {'Delta'}")
    print(f"  {'-' * 20} {'-' * 16} {'-' * 16} {'-' * 12}")
    for field_name, label, _ in METRIC_FIELDS:
        d = cmp["deltas"][field_name]
        old_s = _fmt_metric_val(field_name, d["old"])
        new_s = _fmt_metric_val(field_name, d["new"])
        if field_name == "is_neutral":
            delta_s = "Neutral!" if (not d["old"] and d["new"]) else ("+P5" if (d["old"] and not d["new"]) else "=")
        else:
            dv = d["delta"]
            delta_s = f"{dv:+d}" if isinstance(dv, int) and dv != 0 else "="
        print(f"  {label:<20} {old_s:<16} {new_s:<16} {delta_s}")

    verdict = cmp["verdict"]
    tier = f" — {cmp['tier']}" if cmp["tier"] else ""
    print(f"\n  Verdict: {verdict}{tier}")
    if verdict == "STRICTLY_BETTER":
        print("  Ready to replace the single canonical proof (Pareto improvement, zero DAG cycles).")
    elif verdict == "TRADE_OFF":
        print(
            f"  Improved: {', '.join(cmp['improved'])} | Worsened: {', '.join(cmp['worsened'])}. "
            "Single-DAG policy keeps one canonical proof per theorem; explain the trade-off in your PR."
        )
    elif verdict == "REGRESSION":
        print("  New proof is Pareto-worse than baseline; consider keeping or refining the original proof.")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Check an OMathGeo .thm file locally and optionally via Verify API + Lean 4")
    ap.add_argument("theorem_id", help="Theorem ID (stem of lib/theorems/<id>.thm)")
    ap.add_argument("--metrics", action="store_true", help="Print Wolfram-inspired proof quality metrics")
    ap.add_argument("--diff-metrics", action="store_true", help="Compare proof quality metrics against baseline (default: HEAD)")
    ap.add_argument("--base", default="HEAD", help="Git ref or file path for --diff-metrics baseline (default: HEAD)")
    ap.add_argument("--remote", action="store_true", help="Compile .thm -> Lean 4 via Hosted Verify API")
    ap.add_argument("--lean", action="store_true", help="Verify returned Lean 4 code in local `lake env lean` kernel")
    ap.add_argument("--save-lean", type=Path, default=None, help="Optional path to save returned Lean 4 code")
    ap.add_argument("--api-url", default=os.environ.get("OMATH_GEO_API_URL", DEFAULT_API_URL))
    ap.add_argument("--api-key", default=os.environ.get("OMATH_GEO_API_KEY", ""))
    ap.add_argument("--timeout", type=int, default=60)
    args = ap.parse_args()

    ok, errors, thm_path = check_local(args.theorem_id)
    if not ok:
        print(f"[LOCAL FAIL] {args.theorem_id}:")
        for e in errors:
            print(f"  - {e}")
        return 1
    print(f"[LOCAL OK] {args.theorem_id}: DSL syntax, DAG acyclicity, and EN/ZH i18n/flow_tree passed.")

    if args.diff_metrics:
        rc = print_diff_metrics(args.theorem_id, args.base)
        if rc != 0:
            return rc
    elif args.metrics:
        lib = load_theorems()
        print_metrics(compute_library_metrics(lib)[args.theorem_id])

    if not args.remote:
        return 0

    assert thm_path is not None
    if not args.api_key:
        print(
            "[INFO] OMATH_GEO_API_KEY is not set. Individual contributors & sponsors can request a free API key "
            "(see CONTRIBUTING.md). Sending unauthenticated request (subject to free-tier rate limits)..."
        )
    res = call_verify_api(args.theorem_id, thm_path.read_text(encoding="utf-8"), args.api_url, args.api_key, args.timeout)
    if not res.get("ok"):
        print(f"[REMOTE FAIL] category={res.get('category')} detail={res.get('detail')}")
        return 2

    lean_code = res.get("lean_code", "")
    print(f"[REMOTE OK] Compiled to Lean 4 ({len(lean_code)} chars, zero sorry).")
    if args.save_lean and lean_code:
        args.save_lean.write_text(lean_code, encoding="utf-8")
        print(f"[SAVED] Lean 4 code -> {args.save_lean}")

    if args.lean:
        if not lean_code:
            print("[LEAN FAIL] Verify API did not return lean_code")
            return 3
        ok_lean, err = verify_lean_locally(args.theorem_id, lean_code)
        if not ok_lean:
            print(f"[LEAN FAIL] Local Lean 4 kernel rejected proof:\n{err}")
            return 3
        print("[LEAN OK] Independently verified in local Lean 4 kernel (`lake env lean`)!")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
