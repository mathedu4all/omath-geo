#!/usr/bin/env python3
"""Generate the self-contained English `.thm` DSL Reference (`docs/DSL.md`).

Usage:
    python3 scripts/gen_dsl_doc.py --write
    python3 scripts/gen_dsl_doc.py --check
"""
from __future__ import annotations

import argparse
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from lib.dsl import constructions as C
from lib.dsl import predicates as P
from lib.dsl import rules as R
from lib.theorems import TOPIC_ZH_TO_EN

OUT_PATH = ROOT / "docs/DSL.md"


def _load_yaml(rel: str) -> dict:
    p = ROOT / rel
    return yaml.safe_load(p.read_text(encoding="utf-8")) if p.exists() else {}


def _en_pred_desc(pred_name: str, en_preds: dict) -> str:
    val = en_preds.get(pred_name, "")
    if isinstance(val, dict):
        return str(val.get("default", ""))
    return str(val)


def render_dsl_doc() -> str:
    en_preds = _load_yaml("lib/theorems/i18n/en/_predicates.yaml").get("predicates", {})
    en_builtin = _load_yaml("lib/theorems/i18n/en/_builtin.yaml")

    lines: list[str] = [
        "# OMathGeo `.thm` DSL Specification & Predicate Reference",
        "",
        "> Auto-generated from `lib/dsl/{predicates,constructions,rules}.py` by `scripts/gen_dsl_doc.py`.",
        "> Verify freshness with `python3 scripts/gen_dsl_doc.py --check`.",
        "",
        "This document is the canonical reference for writing synthetic Euclidean geometry theorems",
        "and proofs in OMathGeo `.thm` files (both for human contributors on Track 1 and for LLM",
        "autoformalization benchmarks).",
        "",
        "---",
        "",
        "## 1. `.thm` File Structure",
        "",
        "Each `.thm` file defines one axiom, predicate definition, or theorem:",
        "",
        "```text",
        "theorem pythagorean_theorem(A, B, C)",
        "  objects   :",
        "    point A, B, C",
        "  premise   : ∠A:C:B = 90",
        "  conclude  : |A-B|^2 = |B-C|^2 + |C-A|^2",
        "  topic     : right_triangle, similarity",
        "  kind      : theorem",
        "  proof     :",
        "    prove : |A-B|^2 = |B-C|^2 + |C-A|^2",
        "    point D : foot(C, line(A, B))",
        "    ...",
        "    step s10 : |A-B|^2 = |B-C|^2 + |C-A|^2 by algebra [s8, s9]",
        "    derive |A-B|^2 = |B-C|^2 + |C-A|^2",
        "```",
        "",
        "### Header Fields",
        "",
        "| Field | Required | Description |",
        "|---|---|---|",
        "| `theorem <id>(P1, ...)` | Yes | Unique snake_case identifier and parameter list. |",
        "| `objects:` | Yes | Declares the geometric sort of each parameter (`point`, `line`, `ray`, `circle`, `transform`, `length`). |",
        "| `premise:` | Yes | Comma-separated list of hypotheses (multiple `premise:` lines are allowed). Automatically bound as `h1, h2, ...` inside `proof:`. |",
        "| `conclude:` | Yes | One or more conclusion propositions (comma-separated). |",
        "| `topic:` | Yes | One or more canonical English topic slugs (see §7). |",
        "| `kind:` | Yes | `axiom`, `definition`, or `theorem`. Only `theorem` entries carry a `proof:` block. |",
        "| `proof:` | For `theorem` | Synthetic proof script (see §3). |",
        "",
        "---",
        "",
        "## 2. Terms, Expressions & Connectives",
        "",
        "| Category | Syntax | Meaning |",
        "|---|---|---|",
        "| Segment / Length | `A-B`, `\\|A-B\\|` | Segment `AB` and its Euclidean length `\\|AB\\|` |",
        "| Angle | `∠A:B:C` | Undirected angle `∠ABC` in degrees (`[0, 180]`) |",
        "| Directed Angle | `∠d(A, B, C)` | Directed angle `∠ABC` |",
        "| Inline Line / Ray | `line(A, B)`, `ray(A, B)` | Line through `A, B`; ray from `A` through `B` |",
        "| Triangle / Polygon | `A:B:C`, `tri(A, B, C)`, `quad(A, B, C, D)` | Triangle / quadrilateral terms |",
        "| Area & Circle Measures | `area(tri(A, B, C))`, `circleArea(W)`, `circumference(W)` | Triangle area, circle area, circle circumference |",
        "| Distance & Arc | `dist(P, L)`, `arc(W, A, B)` | Point-to-line distance; arc measure on circle `W` |",
        "| Trigonometry | `sin(∠A:B:C)`, `cos(∠A:B:C)`, `tan(∠A:B:C)` | Trig functions of degree angles |",
        "| Arithmetic & Order | `+`, `-`, `*`, `/`, `^`, `=`, `>`, `>=`, `<`, `<=` | Real arithmetic and order comparisons |",
        "| Logic | `¬P`, `P ∧ Q`, `P ∨ Q`, `P ↔ Q`, `∃ X : point, P` | Propositional connectives and existential quantification |",
        "",
        "---",
        "",
        "## 3. Proof Block Syntax",
        "",
        "Inside `proof:`:",
        "",
        "- **Goal declaration**: `prove : <proposition>`",
        "- **Auxiliary construction**: `<sort> <name> : <op>(<args...>)` (see §5)",
        "- **Inference step**: `step <id> : <proposition> by <rule_id> [p1, p2, ...]`",
        "  - `<rule_id>` is either an upstream theorem/axiom/definition ID or a built-in rule (see §6).",
        "  - `[p1, p2, ...]` cites premises (`h1`, `h2`, ...), earlier steps (`s1`, ...), or auxiliary object names (`D`, ...).",
        "- **Case split**:",
        "  ```text",
        "  case c1 : <condition>",
        "    step ...",
        "    derive <goal>",
        "  case c2 : ¬<condition>",
        "    step ...",
        "    derive <goal>",
        "  ```",
        "  Multi-way exhaustive splits (e.g. trichotomy `a < b / a = b / a > b`, collinear 3-way betweenness) are supported via exhaustiveness rules.",
        "- **Contradiction branch**: `step <id> : contradiction by contradicts [p1, p2]`",
        "- **Closing goal**: `derive <proposition>`",
        "",
        "---",
        "",
        f"## 4. Predicate Reference ({len(P.PREDICATES)} Predicates)",
        "",
        "Every predicate corresponds 1-to-1 to a Lean definition in `lean/GeoLib/Predicates.lean`.",
        "Qualifiers are passed as keyword arguments inside the predicate, e.g. `between(A, B, C, endpoints: allow)`",
        "or `para(L1, L2, mode: strict)`.",
        "",
        "| Predicate | Argument Types | Qualifiers (default) | Meaning (EN) |",
        "|---|---|---|---|",
    ]

    for name in sorted(P.PREDICATES):
        spec = P.PREDICATES[name]
        args = ", ".join(spec.argtypes)
        if spec.qualifiers:
            quals = "; ".join(
                f"`{q.field}` ∈ {{{', '.join(q.values)}}} (default `{q.default}`)"
                for q in spec.qualifiers
            )
        else:
            quals = "—"
        desc = _en_pred_desc(name, en_preds).replace("|", "\\|")
        lines.append(f"| `{name}` | `({args})` | {quals} | {desc} |")

    lines += [
        "",
        "---",
        "",
        f"## 5. Auxiliary Construction Operations ({len(C.CONSTRUCTIONS)} Ops)",
        "",
        "Used inside `proof:` to introduce auxiliary geometric objects (compiled to `GeoLib.Builtins.exists_*` in Lean 4).",
        "",
        "| Operation | Return Sort | Solutions | `select:` Options |",
        "|---|---|---|---|",
    ]
    for name in sorted(C.CONSTRUCTIONS):
        c = C.CONSTRUCTIONS[name]
        sel = ", ".join(f"`{s}`" for s in c.select) if c.select else "—"
        lines.append(f"| `{name}` | `{c.returns}` | `{c.solutions}` | {sel} |")

    lines += [
        "",
        "---",
        "",
        "## 6. Built-in & Meta Rules",
        "",
        "| Rule | Category | Description (EN) |",
        "|---|---|---|",
    ]
    all_builtin = sorted(set(R.BUILTIN) | set(R.ALGEBRA_RULES) | set(R.META_RULES) | set(R.EXHAUSTIVENESS))
    for r in all_builtin:
        if r in R.ALGEBRA_RULES:
            cat = "algebra"
        elif r in R.EXHAUSTIVENESS:
            cat = "exhaustiveness"
        elif r in R.META_RULES:
            cat = "meta"
        else:
            cat = "builtin"
        desc = str(en_builtin.get(r, "")).replace("|", "\\|")
        lines.append(f"| `{r}` | `{cat}` | {desc} |")

    en_topics = sorted(TOPIC_ZH_TO_EN.values())
    lines += [
        "",
        "---",
        "",
        f"## 7. Canonical Topic Tags ({len(en_topics)})",
        "",
        ", ".join(f"`{t}`" for t in en_topics),
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate or verify docs/DSL.md")
    ap.add_argument("--write", action="store_true", help="Write docs/DSL.md")
    ap.add_argument("--check", action="store_true", help="Check whether docs/DSL.md is up to date")
    args = ap.parse_args()

    md = render_dsl_doc()
    if args.write:
        OUT_PATH.write_text(md, encoding="utf-8")
        print(f"Wrote {OUT_PATH.relative_to(ROOT)} ({len(md.splitlines())} lines)")
        return 0
    if args.check:
        if not OUT_PATH.exists() or OUT_PATH.read_text(encoding="utf-8") != md:
            print(f"ERROR: {OUT_PATH.relative_to(ROOT)} is out of date; run python3 scripts/gen_dsl_doc.py --write")
            return 1
        print(f"OK: {OUT_PATH.relative_to(ROOT)} is up to date ({len(P.PREDICATES)} predicates, {len(C.CONSTRUCTIONS)} constructions)")
        return 0

    print(md[:1000])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
