#!/usr/bin/env python3
"""Run LLM baselines on OMathGeo Autoformalization Benchmark (Track A & Track B).

Compatible with any OpenAI-format Chat Completions API (OpenAI, DeepSeek, LiteLLM,
Gemini OpenAI-compat, Anthropic proxy, vLLM, etc.) with resumable JSONL output.

Usage:
  # Preview prompt & estimated token budget without calling any API
  python3 scripts/run_benchmark_llm.py --dataset benchmark/public.jsonl --track A --dry-run

  # Run DeepSeek / OpenAI / LiteLLM on test_public (resumable)
  export OPENAI_API_KEY=...
  python3 scripts/run_benchmark_llm.py \
    --dataset benchmark/public.jsonl --split test_public \
    --track A --locale en --model deepseek-reasoner \
    --base-url https://api.deepseek.com/v1 \
    --out results/deepseek_trackA_en.jsonl --concurrency 4
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import sys
import threading
import time
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

SYSTEM_PROMPT = """You are an expert Euclidean geometry formalizer for the OMathGeo DSL (compiled to Lean 4).

Your task: Given a locked `.thm` theorem skeleton and the exact catalog of allowed upstream theorems,
write ONLY the `proof:` block that proves the conclusion from the premises.

Strict rules:
1. Do NOT modify `theorem`, `objects:`, `premise:`, or `conclude:`. Output ONLY the proof body inside a ```thm``` fenced block (starting with auxiliary constructions or `prove : <goal>`).
2. Premises in `premise:` are automatically bound as `h1, h2, ...` in declaration order.
3. Every inference step has the form:
     step <id> : <proposition> by <rule_id> [p1, p2, ...]
4. You may ONLY cite `<rule_id>` from the provided Allowed Upstream Theorems catalog or compiler-supported built-in rules:
   - `algebra` (linear / rational / inequality algebra over cited equations)
   - `segment_reflexive`, `angle_reflexive`, `cong_symmetric`, `cong_transitive`, `eqangle_symmetric`, `eqangle_transitive`
   - `same_point_substitute`, `equation_multiply_nonzero`, `or_elim`, `rectangle_definition_satisfaction`, `rhombus_definition_satisfaction`
5. Auxiliary constructions inside `proof:` use `<sort> <name> : <op>(<args...>)`, e.g.
   `point D : foot(C, line(A, B))`, `point M : midpoint(A, B)`, `line L : parallel_through(C, line(A, B))`,
   `point O : circle_center(W)`, `circle W : circle_center_point(O, A)`,
   `point P : intersection(line(A, B), line(C, D), select: index=0)`.
   NOTE: `intersection(...)` ALWAYS requires a `select:` option (e.g. `select: index=0`).
6. Case splits MUST close every branch with `derive <goal>` or `contradiction by contradicts [p1, p2]`, AND close the split with `prove : <goal> by cases [...] covers ...`:
     case c1 : <cond>
       ...
       derive <goal>
     case c2 : ¬<cond>
       ...
       contradiction by contradicts [p1, p2]
     prove : <goal> by cases [c1, c2] covers excluded_middle(<cond>)
   (Supported `covers`: `excluded_middle(<prop>)`, `trichotomy(<a>, <b>)`, `point_position_on_line(A, B, P)`, `propositional`. Do NOT write `step <id> : contradiction ...` or use `⊥`.)
7. Never invent rule names outside the Allowed Upstream Theorems catalog and built-in rules above (and never write `by h1` or `by premise`).
"""


def _load_jsonl(path: Path) -> list[dict]:
    return [
        json.loads(line)
        for line in path.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]


def _extract_proof_block(text: str) -> str:
    m = re.search(r"```(?:thm|text|dsl)?\s*\n(.*?)```", text, re.S)
    body = m.group(1) if m else text
    # If the model echoed the whole theorem, keep only after `proof :`
    pm = re.search(r"^\s*proof\s*:\s*\n(.*)$", body, re.M | re.S)
    if pm:
        body = pm.group(1)
    return body.strip()


SUPPORTED_EXPORT_CONSTRUCTIONS = {
    "circle_center",
    "circle_center_point",
    "compose_transform",
    "extend",
    "foot",
    "image_circle",
    "image_point",
    "intersection",
    "line",
    "midpoint",
    "parallel_through",
    "perp_bisector",
    "perp_through",
    "point_on_line",
    "point_on_ray",
    "point_on_segment",
    "positive_homothety_from_radius_points",
    "ray_at_angle",
    "reflect_point",
    "translation",
}


def _construction_summary() -> str:
    sys.path.insert(0, str(ROOT))
    from lib.dsl import constructions as C
    items = []
    for name in sorted(C.CONSTRUCTIONS):
        if name not in SUPPORTED_EXPORT_CONSTRUCTIONS:
            continue
        c = C.CONSTRUCTIONS[name]
        sel = f" [select: {'/'.join(c.select)}]" if c.select else ""
        items.append(f"{name}->{c.returns}{sel}")
    return ", ".join(items)


def _build_user_prompt(
    rec: dict,
    catalog: dict[str, dict],
    few_shots: list[dict],
    track: str,
    locale: str,
    constructions_line: str = "",
) -> str:
    parts: list[str] = []

    if constructions_line:
        parts.append(f"## Available Auxiliary Constructions\n{constructions_line}\n")

    if few_shots:
        parts.append("## Few-Shot Examples\n")
        for fs in few_shots:
            parts.append(f"### Example: {fs['id']}\n```thm\n{fs['reference_thm'].strip()}\n```\n")

    # Allowed upstream catalog (strictly upstream of rec['id'])
    parts.append(f"## Allowed Upstream Theorems ({len(rec['allowed_rules'])} rules)\n")
    for rid in rec["allowed_rules"]:
        c = catalog.get(rid)
        if c:
            parts.append(f"- {c['signature']}")
    parts.append("")

    # Target problem (anonymize theorem ID & title to prevent name-memorization shortcuts)
    stmt = rec["statement_zh"] if locale == "zh" else rec["statement_en"]
    anon_skel = re.sub(
        r"^theorem\s+[A-Za-z0-9_]+",
        "theorem target_theorem",
        rec["thm_skeleton"].strip(),
        count=1,
    )
    parts.append("## Target Theorem\n")
    parts.append(f"Statement:\n{stmt}\n")

    if track == "A":
        hp = rec["human_proof_zh"] if locale == "zh" else rec["human_proof_en"]
        parts.append(f"Human-Readable Proof Outline (formalize into OMathGeo DSL):\n{hp}\n")
    else:
        parts.append("Task: Discover a synthetic proof and formalize it into OMathGeo DSL.\n")

    parts.append(f"Locked `.thm` Skeleton (do NOT alter):\n```thm\n{anon_skel}\n```\n")
    parts.append("Output ONLY the proof body inside a ```thm``` code block starting with `prove :`.")
    return "\n".join(parts)


def _call_vertex_gemini(
    base_url: str,
    api_key: str,
    model: str,
    messages: list[dict[str, str]],
    temperature: float,
    timeout: int,
) -> str:
    url = f"{base_url.rstrip('/')}/publishers/google/models/{model}:generateContent"
    sys_parts = [m["content"] for m in messages if m["role"] == "system"]
    contents = [
        {
            "role": "model" if m["role"] == "assistant" else "user",
            "parts": [{"text": m["content"]}],
        }
        for m in messages
        if m["role"] != "system"
    ]
    payload: dict = {
        "contents": contents,
        "generationConfig": {"temperature": temperature},
    }
    if sys_parts:
        payload["systemInstruction"] = {"parts": [{"text": "\n".join(sys_parts)}]}
    req = urllib.request.Request(
        url,
        data=json.dumps(payload).encode("utf-8"),
        headers={
            "Content-Type": "application/json",
            "Authorization": f"Bearer {api_key}",
            "User-Agent": "OMathGeo-Benchmark/0.1",
        },
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    parts = data["candidates"][0]["content"].get("parts", [])
    return "\n".join(p.get("text", "") for p in parts if not p.get("thought"))


def _call_chat_messages(
    base_url: str,
    api_key: str,
    model: str,
    messages: list[dict[str, str]],
    temperature: float,
    timeout: int,
    api_format: str = "openai",
) -> str:
    if api_format == "vertex-gemini":
        return _call_vertex_gemini(base_url, api_key, model, messages, temperature, timeout)
    url = base_url.rstrip("/") + "/chat/completions"
    payload = {
        "model": model,
        "messages": messages,
        "temperature": temperature,
    }
    for attempt in range(6):
        req = urllib.request.Request(
            url,
            data=json.dumps(payload).encode("utf-8"),
            headers={
                "Content-Type": "application/json",
                "Authorization": f"Bearer {api_key}",
                "User-Agent": "OMathGeo-Benchmark/0.1",
            },
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            return data["choices"][0]["message"]["content"] or ""
        except urllib.error.HTTPError as exc:
            if exc.code in (429, 500, 502, 503, 504) and attempt < 5:
                time.sleep(1.5 * (2 ** attempt))
                continue
            raise
    return ""


def main() -> int:
    ap = argparse.ArgumentParser(description="Run LLM baseline on OMathGeo Benchmark")
    ap.add_argument("--dataset", type=Path, default=ROOT / "benchmark/public.jsonl")
    ap.add_argument("--catalog", type=Path, default=ROOT / "benchmark/catalog.jsonl")
    ap.add_argument("--split", default="test_public", help="Split to evaluate (e.g. test_public, private_heldout)")
    ap.add_argument("--track", choices=("A", "B"), default="A", help="A=Proof Formalization, B=End-to-End Proving")
    ap.add_argument("--locale", choices=("en", "zh"), default="en")
    ap.add_argument("--model", default="deepseek-reasoner")
    ap.add_argument("--base-url", default="https://api.openai.com/v1")
    ap.add_argument("--api-format", choices=("openai", "vertex-gemini"), default="openai")
    ap.add_argument("--api-key-env", default="OPENAI_API_KEY")
    ap.add_argument("--config", default="~/.mathcrowd/config.json", help="Fallback config file for GatewayConfig")
    ap.add_argument("--provider", default="deepseek", help="Provider name in config file")
    ap.add_argument("--temperature", type=float, default=0.0)
    ap.add_argument("--timeout", type=int, default=180)
    ap.add_argument("--concurrency", type=int, default=4)
    ap.add_argument("--max-turns", type=int, default=1, help="1=single-shot pass@1; >1 enables verifier feedback loop")
    ap.add_argument("--remote", action="store_true", help="Verify predictions via Hosted Verify API (auto-enabled for --max-turns > 1 when eval_benchmark is absent)")
    ap.add_argument("--verify-url", default=os.environ.get("OMATH_GEO_VERIFY_URL", "https://geo.omath.fun/api/verify"))
    ap.add_argument("--verify-key", default=os.environ.get("OMATH_GEO_API_KEY", ""))
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--out", type=Path, default=ROOT / "benchmark/preds.jsonl")
    ap.add_argument("--dry-run", action="store_true", help="Print prompt stats for first item without calling API")
    args = ap.parse_args()

    all_recs = _load_jsonl(args.dataset)
    pub_recs = _load_jsonl(ROOT / "benchmark/public.jsonl") if (ROOT / "benchmark/public.jsonl").exists() else all_recs
    few_shots = [r for r in pub_recs if r.get("split") == "few_shot" and r.get("reference_thm")]
    cat_path = args.catalog
    if (
        cat_path == ROOT / "benchmark/catalog.jsonl"
        and "private" in args.dataset.name
        and (ROOT / "benchmark/private_catalog.jsonl").exists()
    ):
        cat_path = ROOT / "benchmark/private_catalog.jsonl"
    catalog = {c["id"]: c for c in _load_jsonl(cat_path)}

    targets = [r for r in all_recs if not args.split or r.get("split") == args.split]
    if args.limit > 0:
        targets = targets[: args.limit]

    constructions_line = _construction_summary()
    if args.dry_run:
        sample = targets[0]
        up = _build_user_prompt(sample, catalog, few_shots, args.track, args.locale, constructions_line)
        est_tokens = (len(SYSTEM_PROMPT) + len(up)) // 4
        print(f"Dry-run OK: {len(targets)} target items (track={args.track}, locale={args.locale})")
        print(f"Sample id={sample['id']}, allowed_rules={len(sample['allowed_rules'])}, few_shots={len(few_shots)}")
        print(f"Prompt chars: system={len(SYSTEM_PROMPT)}, user={len(up)}, est_tokens≈{est_tokens}")
        return 0

    api_key = os.environ.get(args.api_key_env, "")
    if not api_key and args.config:
        try:
            sys.path.insert(0, str(ROOT))
            from lib.model_gateway import GatewayConfig
            cfg = GatewayConfig.from_file(args.config, args.model, args.provider)
            api_key = cfg.api_key
        except Exception:
            pass
    if not api_key:
        print(f"ERROR: environment variable {args.api_key_env} is not set", file=sys.stderr)
        return 1

    done_ids: set[str] = set()
    if args.out.exists():
        kept_lines: list[str] = []
        for line in args.out.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            obj = json.loads(line)
            if obj.get("id") and not obj.get("error"):
                done_ids.add(obj["id"])
                kept_lines.append(line)
        if len(kept_lines) != len(done_ids) or kept_lines:
            args.out.write_text("\n".join(kept_lines) + ("\n" if kept_lines else ""), encoding="utf-8")
    pending = [r for r in targets if r["id"] not in done_ids]
    print(f"Running {len(pending)}/{len(targets)} items (resumed {len(done_ids)}) -> {args.out}")

    args.out.parent.mkdir(parents=True, exist_ok=True)
    eval_lib = None
    eval_fn = None
    eval_lock = threading.Lock()
    if args.remote or args.max_turns > 1:
        sys.path.insert(0, str(ROOT))
        if not args.remote:
            try:
                from lib.theorems import load as load_theorems
                from scripts.eval_benchmark import evaluate_one
                eval_lib = load_theorems()
                eval_fn = evaluate_one
            except ImportError:
                args.remote = True
        if args.remote:
            from lib.dsl.rules import BUILTIN as _BUILTIN_RULES
            _builtin_names = set(_BUILTIN_RULES)

            def _remote_evaluate_one(rec: dict, proof_body: str, _lib=None, run_lean: bool = False) -> dict:
                allowed = set(rec.get("allowed_rules") or []) | _builtin_names
                if allowed:
                    cited = re.findall(r"\bby\s+([A-Za-z_]\w*)", proof_body)
                    disallowed = [r for r in cited if r not in allowed]
                    if disallowed:
                        return {
                            "ok": False,
                            "category": "disallowed_rule",
                            "detail": f"Rule(s) not in allowed_rules for {rec['id']}: {sorted(set(disallowed))}",
                        }
                headers = {"Content-Type": "application/json"}
                if args.verify_key:
                    headers["Authorization"] = f"Bearer {args.verify_key}"
                for attempt in range(2):
                    req = urllib.request.Request(
                        args.verify_url,
                        data=json.dumps({"id": rec["id"], "proof": proof_body}).encode("utf-8"),
                        headers=headers,
                        method="POST",
                    )
                    try:
                        with urllib.request.urlopen(req, timeout=30) as resp:
                            data = json.loads(resp.read().decode("utf-8"))
                        break
                    except urllib.error.HTTPError as exc:
                        body = exc.read().decode("utf-8", errors="replace")
                        try:
                            data = json.loads(body)
                        except Exception:
                            return {"ok": False, "category": f"http_{exc.code}", "detail": body[:300]}
                        if data.get("category") == "burst_limit_exceeded" and attempt == 0:
                            time.sleep(62)
                            continue
                        break
                    except Exception as exc:  # noqa: BLE001
                        return {"ok": False, "category": "remote_error", "detail": str(exc)[:300]}
                detail = str(data.get("detail") or "")
                hint = str(data.get("hint") or "")
                if hint and hint not in detail:
                    detail = f"{detail}\nHint: {hint}".strip()
                return {
                    "ok": bool(data.get("ok")),
                    "category": str(data.get("category") or "remote_error"),
                    "detail": detail,
                }

            eval_fn = _remote_evaluate_one
            print(f"Using Hosted Verify API: {args.verify_url} (key={'set' if args.verify_key else 'free-tier'})")

    def _run_one(rec: dict) -> dict:
        up = _build_user_prompt(rec, catalog, few_shots, args.track, args.locale, constructions_line)
        messages: list[dict[str, str]] = [
            {"role": "system", "content": SYSTEM_PROMPT},
            {"role": "user", "content": up},
        ]
        t0 = time.monotonic()
        raw, proof, err = "", "", ""
        turn1_proof = ""
        turn_ok: list[bool] = []
        turn_history: list[dict] = []
        turns_used = 0
        for turn in range(1, args.max_turns + 1):
            turns_used = turn
            try:
                raw = _call_chat_messages(
                    args.base_url, api_key, args.model, messages, args.temperature, args.timeout, args.api_format
                )
                proof = _extract_proof_block(raw)
                if turn == 1:
                    turn1_proof = proof
                err = ""
            except Exception as exc:  # noqa: BLE001
                err = str(exc)[:300]
                break
            if eval_fn is None or (not args.remote and eval_lib is None):
                break
            with eval_lock:
                chk = eval_fn(rec, proof, eval_lib, run_lean=False)
            turn_ok.append(bool(chk["ok"]))
            turn_history.append({
                "turn": turn,
                "ok": bool(chk["ok"]),
                "category": chk["category"],
                "detail": chk["detail"],
                "proof": proof,
            })
            if chk["ok"]:
                break
            if turn < args.max_turns:
                messages.append({"role": "assistant", "content": raw})
                messages.append({
                    "role": "user",
                    "content": (
                        f"Verification failed on turn {turn}: category={chk['category']}, "
                        f"detail={chk['detail']}\n"
                        "Please fix the proof and output ONLY the corrected proof body inside a ```thm``` block."
                    ),
                })
        return {
            "id": rec["id"],
            "track": args.track,
            "locale": args.locale,
            "model": args.model,
            "turns": turns_used,
            "turn1_proof": turn1_proof,
            "turn_ok": turn_ok,
            "turn_history": turn_history,
            "proof": proof,
            "error": err,
            "raw_chars": len(raw),
            "latency_s": round(time.monotonic() - t0, 2),
        }

    with (
        args.out.open("a", encoding="utf-8") as fout,
        concurrent.futures.ThreadPoolExecutor(max_workers=args.concurrency) as ex,
    ):
        futs = [ex.submit(_run_one, rec) for rec in pending]
        passed_fast = 0
        for idx, fut in enumerate(concurrent.futures.as_completed(futs), 1):
            res = fut.result()
            fout.write(json.dumps(res, ensure_ascii=False) + "\n")
            fout.flush()
            if res["turn_ok"] and res["turn_ok"][-1]:
                passed_fast += 1
            tag = "PASS" if (res["turn_ok"] and res["turn_ok"][-1]) else ("ERR" if res["error"] else "FAIL")
            print(
                f"  [{idx}/{len(pending)}] {res['id']}: {tag} "
                f"(t={res['turns']}, {res['latency_s']}s, fast_pass={passed_fast}/{idx})",
                flush=True,
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
