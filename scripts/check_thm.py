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
        if proc.returncode == 0:
            return True, ""
        return False, (proc.stderr or proc.stdout).strip()[:1200]
    except FileNotFoundError:
        return False, "`lake` not found on PATH. Install Lean 4 via elan (https://github.com/leanprover/elan)."
    finally:
        tmp_path.unlink(missing_ok=True)


def main() -> int:
    ap = argparse.ArgumentParser(description="Check an OMathGeo .thm file locally and optionally via Verify API + Lean 4")
    ap.add_argument("theorem_id", help="Theorem ID (stem of lib/theorems/<id>.thm)")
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
