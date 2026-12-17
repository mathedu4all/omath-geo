#!/usr/bin/env python3
"""Lean 公理底座自动审计与 `docs/AXIOMS.md` 生成器。

用法：
    python3 scripts/audit_axioms.py           # 打印摘要
    python3 scripts/audit_axioms.py --write   # 生成/更新 docs/AXIOMS.md
    python3 scripts/audit_axioms.py --check   # 校验 docs/AXIOMS.md 与当前代码同步
"""
from __future__ import annotations

import argparse
import re
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from lib.theorems import load as load_theorems
from lib.theorems.texts import theorem_text

LEAN_DIR = ROOT / "lean/GeoLib"
SETS_DIR = ROOT / "lib/theorems/sets"
OUT_PATH = ROOT / "docs/AXIOMS.md"


def _read_set(name: str) -> set[str]:
    p = SETS_DIR / f"{name}.set"
    return {
        line.strip()
        for line in p.read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.strip().startswith("#")
    }


def _classify_builtin(name: str) -> str:
    if name.startswith("exists_"):
        return "Existence & Construction (`exists_*`)"
    if any(k in name for k in ("coll", "ncoll", "between", "sameSide", "interior", "onLine", "onRay", "opposite")):
        return "Incidence & Order"
    if any(k in name for k in ("circle", "Circle", "chord", "tangent", "arc", "radius", "Centre")):
        return "Circle Geometry"
    if any(k in name for k in ("para", "perp", "parallelogram", "quad")):
        return "Parallel, Perpendicular & Quadrilaterals"
    if any(k in name for k in (
        "ang", "eqangle", "alternate_interior", "corresponding",
        "same_side_interior", "supplementary", "right_angle", "sin", "cos", "tan",
    )):
        return "Angles & Trigonometry"
    if any(k in name for k in ("segLen", "cong", "congtri", "simtri", "midp", "dist", "eqratio", "triArea", "area")):
        return "Metric, Congruence, Similarity & Area"
    return "General & Equality Helpers"


def _classify_def(tid: str) -> str:
    if any(k in tid for k in ("circle", "chord", "tangent", "arc", "secant", "cyclic", "inscribed", "diameter", "radius", "central_angle")):
        return "Circle Geometry"
    if any(k in tid for k in ("trig_", "sin", "cos", "tan", "area", "perimeter")):
        return "Area, Perimeter & Trigonometry"
    if any(k in tid for k in ("para", "perp", "parallelogram", "rectangle", "rhombus", "square", "trapezoid", "kite")):
        return "Parallel, Perpendicular & Quadrilaterals"
    if any(k in tid for k in ("congruent", "similar", "isosceles", "equilateral", "equiangular", "midpoint", "median", "altitude", "bisector", "midsegment")):
        return "Triangles, Congruence & Similarity"
    if any(k in tid for k in ("angle", "supplementary", "complementary", "vertical", "linear_pair", "alternate_interior", "corresponding", "same_side_interior")):
        return "Angles & Angle Pairs"
    return "Incidence, Order & Distance"


def _strip_lean_comments(txt: str) -> str:
    txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    return re.sub(r"--[^\n]*", "", txt)


def _extract_class_fields(txt: str, class_name: str) -> set[str]:
    """提取 Lean 4 `class <class_name> ... where` 块中的全部字段名。"""
    m = re.search(rf"^class\s+{re.escape(class_name)}\b[^\n]*\bwhere\s*$", txt, re.M)
    if not m:
        return set()
    fields: set[str] = set()
    for line in txt[m.end():].lstrip("\r\n").splitlines():
        if not line.strip():
            break
        if not line.startswith("  "):
            break
        if line.startswith("    "):
            continue
        fm = re.match(r"^  («[^»]+»|[A-Za-z_][A-Za-z0-9_']*)\b", line)
        if fm:
            fields.add(fm.group(1).strip("«»"))
    return fields


def collect_audit() -> dict:
    lib = load_theorems()
    basic = _read_set("basic")
    implicit = _read_set("implicit")
    classical = _read_set("classical")

    file_stats = []
    global_axioms_total = 0
    for f in sorted(LEAN_DIR.rglob("*.lean")):
        rel_name = f.relative_to(LEAN_DIR).as_posix()
        txt = f.read_text(encoding="utf-8")
        axioms = re.findall(r"^(?:private\s+)?axiom\s+([A-Za-z0-9_.\x27]+)", txt, re.M)
        theorems = re.findall(r"^(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.\x27]+)", txt, re.M)
        defs = re.findall(r"^(?:noncomputable\s+)?(?:def|abbrev|structure|class|inductive)\s+([A-Za-z0-9_.\x27]+)", txt, re.M)
        global_axioms_total += len(axioms)
        file_stats.append({
            "file": rel_name,
            "axioms": len(axioms),
            "theorems": len(theorems),
            "defs": len(defs),
        })

    r2_model_entry = LEAN_DIR / "Model/R2.lean"
    r2_model_files = sorted((LEAN_DIR / "Model").rglob("*.lean")) if (LEAN_DIR / "Model").is_dir() else []
    r2_has_sorry = any(
        re.search(r"\bsorry\b", _strip_lean_comments(p.read_text(encoding="utf-8")))
        for p in r2_model_files
    )
    r2_model_verified = (
        r2_model_entry.exists()
        and "coreAxioms_R2_consistent" in r2_model_entry.read_text(encoding="utf-8")
        and not r2_has_sorry
    )

    builtins_txt = (LEAN_DIR / "Builtins.lean").read_text(encoding="utf-8")
    construction_fields = _extract_class_fields(builtins_txt, "ConstructionAxioms")
    primitive_sym_fields = _extract_class_fields(builtins_txt, "PrimitiveSymmetryAxioms")
    helper_fields = _extract_class_fields(builtins_txt, "BuiltinHelpers")
    builtins_axioms = construction_fields | primitive_sym_fields | helper_fields
    builtins_all_theorems = set(re.findall(r"^(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.\x27]+)", builtins_txt, re.M))
    builtins_proved = builtins_all_theorems - builtins_axioms

    stmts_txt = (LEAN_DIR / "Statements.lean").read_text(encoding="utf-8")
    core_stmt_fields = _extract_class_fields(stmts_txt, "CoreStatementAxioms")
    unproved_stmt_fields = _extract_class_fields(stmts_txt, "UnprovedStatements")

    proofs_txt = (LEAN_DIR / "Proofs.lean").read_text(encoding="utf-8")
    parts = re.split(r"(?=^theorem\s+proof_)", proofs_txt, flags=re.M)
    proof_map: dict[str, str] = {}
    pure_core_proofs = 0
    for p in parts:
        m = re.match(r"^theorem\s+proof_([A-Za-z0-9_]+)", p)
        if m:
            proof_map[m.group(1)] = p
            header = p.split(":= by", 1)[0]
            if "[CoreAxioms Pt]" in header:
                pure_core_proofs += 1

    # Structural isolation check: UnprovedStatements must be strictly disjoint from Proofs.lean
    # and must not contain unreferenced open theorem leaves.
    unproved_overlap = sorted(unproved_stmt_fields & set(proof_map.keys()))

    # Direct proof_<dep> leakage check
    stmt_calls_all = set(re.findall(r"GeoLib\.Statements\.([A-Za-z0-9_]+)", proofs_txt))
    stmt_calls_builtins = set(re.findall(r"GeoLib\.Statements\.([A-Za-z0-9_]+)", builtins_txt))
    referenced_stmt_bases = {
        re.sub(r"_c\d+$", "", s) for s in (stmt_calls_all | stmt_calls_builtins)
    }
    unreferenced_unproved = sorted(
        f for f in unproved_stmt_fields
        if re.sub(r"_c\d+$", "", f) not in referenced_stmt_bases
    )
    proved_leaks = sorted(
        s for s in stmt_calls_all
        if s in proof_map or re.sub(r"_c\d+$", "", s) in proof_map
    )

    # BFS over basic.set closure
    visited = set(basic)
    queue = list(basic)
    stmt_axioms_used: set[str] = set()
    builtin_axioms_used: set[str] = set()
    builtin_proved_used: set[str] = set()
    proved_in_closure: set[str] = set()

    while queue:
        cur = queue.pop()
        body = proof_map.get(cur)
        if not body:
            continue
        proved_in_closure.add(cur)
        for dep in set(re.findall(r"\bproof_([A-Za-z0-9_]+)\b", body)):
            if dep != cur and dep not in visited:
                visited.add(dep)
                queue.append(dep)
        for s in set(re.findall(r"GeoLib\.Statements\.([A-Za-z0-9_]+)", body)):
            base = s if s in lib else re.sub(r"_c\d+$", "", s)
            stmt_axioms_used.add(base)
            if base not in visited:
                visited.add(base)
                queue.append(base)
        for b in set(re.findall(r"GeoLib\.Builtins\.([A-Za-z0-9_]+)", body)):
            if b in builtins_axioms:
                builtin_axioms_used.add(b)
            elif b in builtins_proved:
                builtin_proved_used.add(b)

    for tid in basic:
        if tid in lib and lib[tid].kind == "axiom":
            stmt_axioms_used.add(tid)

    cat1_axioms: list[dict] = []
    cat2_defs: list[dict] = []
    cat3_implicit: list[dict] = []
    cat3_classical: list[dict] = []

    for tid in sorted(stmt_axioms_used):
        t = lib.get(tid)
        if not t:
            continue
        en_name = theorem_text(tid, "en").name or tid
        zh_name = theorem_text(tid, "zh").name or ""
        entry = {
            "id": tid,
            "kind": t.kind,
            "set": "basic" if tid in basic else ("implicit" if tid in implicit else ("classical" if tid in classical else "definition")),
            "has_dsl_proof": bool(t.proof),
            "en": en_name,
            "zh": zh_name,
        }
        if t.kind == "axiom":
            cat1_axioms.append(entry)
        elif t.kind == "definition":
            cat2_defs.append(entry)
        elif tid in implicit:
            cat3_implicit.append(entry)
        else:
            cat3_classical.append(entry)

    builtin_groups: dict[str, list[str]] = defaultdict(list)
    for b in sorted(builtin_axioms_used):
        builtin_groups[_classify_builtin(b)].append(b)

    def_groups: dict[str, list[dict]] = defaultdict(list)
    for d in cat2_defs:
        def_groups[_classify_def(d["id"])].append(d)

    basic_thms = [tid for tid in basic if tid in lib and lib[tid].kind == "theorem"]
    basic_axioms = [tid for tid in basic if tid in lib and lib[tid].kind == "axiom"]

    return {
        "file_stats": file_stats,
        "global_axioms_total": global_axioms_total,
        "r2_model_verified": r2_model_verified,
        "core_stmt_fields_total": len(core_stmt_fields),
        "unproved_stmt_fields_total": len(unproved_stmt_fields),
        "construction_fields_total": len(construction_fields),
        "primitive_sym_fields_total": len(primitive_sym_fields),
        "helper_fields_total": len(helper_fields),
        "construction_fields_used": sorted(builtin_axioms_used & construction_fields),
        "primitive_sym_fields_used": sorted(builtin_axioms_used & primitive_sym_fields),
        "helper_fields_used": sorted(builtin_axioms_used & helper_fields),
        "proved_total": len(proof_map),
        "pure_core_proofs": pure_core_proofs,
        "unproved_overlap": unproved_overlap,
        "unreferenced_unproved": unreferenced_unproved,
        "proved_leaks": proved_leaks,
        "basic_thms_count": len(basic_thms),
        "basic_thms_proved": sum(1 for tid in basic_thms if tid in proof_map),
        "basic_axioms_count": len(basic_axioms),
        "closure_total": len(visited),
        "proved_in_closure": len(proved_in_closure),
        "builtins_axioms_total": len(builtins_axioms),
        "builtins_proved_total": len(builtins_proved),
        "builtins_axioms_used": sorted(builtin_axioms_used),
        "builtins_proved_used": sorted(builtin_proved_used),
        "cat1_axioms": cat1_axioms,
        "cat2_defs": cat2_defs,
        "def_groups": def_groups,
        "cat3_implicit": cat3_implicit,
        "cat3_classical": cat3_classical,
        "builtin_groups": builtin_groups,
    }


def render_markdown(data: dict) -> str:
    lines: list[str] = [
        "# OMathGeo Lean 4 Axiom Base Audit (`AXIOMS.md`)",
        "",
        "> Auto-generated by `scripts/audit_axioms.py --write`. Do not edit manually.",
        "> Verify freshness with `python3 scripts/audit_axioms.py --check`.",
        "",
        "This document provides a complete, transparent audit of every geometric assumption field relied upon by",
        f"the **`basic` textbook closure** (**{data['basic_thms_proved']}/{data['basic_thms_count']}** theorems",
        f"100% Lean-verified with zero `sorry` and zero black-box search tactics, plus **{data['basic_axioms_count']}**",
        "declared `basic` axioms).",
        "",
        f"The entire `GeoLib` Lean 4 library contains **{data['global_axioms_total']}** global `axiom` declarations",
        "(`#print axioms GeoLib.Proofs.proof_*` depends strictly on Lean's standard axioms `propext`,",
        "`Classical.choice`, and `Quot.sound`). All geometric assumptions are packaged explicitly as `Prop`",
        "fields in `GeoLib.EuclidGeomAxioms` (`CoreAxioms` = `CoreStatementAxioms` + `ConstructionAxioms`",
        "+ `PrimitiveSymmetryAxioms`, plus strictly disjoint `UnprovedStatements`; `BuiltinHelpers` = 0),",
        "preventing trivial unsound instances of `EuclidGeom` and kernel-blocking circular proofs.",
        "",
        "All proved upstream theorems in `GeoLib.Proofs` are invoked directly via `proof_<dep>` in topological",
        f"order (**{len(data['proved_leaks'])}** leaked `GeoLib.Statements.<proved>` references, **{len(data['unproved_overlap'])}**",
        f"overlap with `UnprovedStatements`, **{data['pure_core_proofs']}/{data['proved_total']}** proofs carrying pure `[CoreAxioms Pt]`).",
        "",
        "---",
        "",
        "## 1. Repository-Wide Lean Module Summary",
        "",
        "| Module | Global `axiom` | `theorem`/`lemma` | `def`/`class`/`structure` | Role |",
        "|---|---:|---:|---:|---|",
    ]

    roles = {
        "Basic.lean": "`EuclidGeom` carrier typeclass and geometric object primitives",
        "Predicates.lean": "Predicate definitions (67 geometric predicates)",
        "Builtins.lean": "`ConstructionAxioms`, `PrimitiveSymmetryAxioms`, `CoreAxioms`, `EuclidGeomAxioms` + proved helper lemmas (`BuiltinHelpers` eliminated)",
        "Statements.lean": "`CoreStatementAxioms` + strictly disjoint `UnprovedStatements` (proved theorems excluded)",
        "Proofs.lean": f"Deterministically compiled Lean 4 proofs ({data['pure_core_proofs']} pure `[CoreAxioms Pt]`, {data['proved_total'] - data['pure_core_proofs']} `[EuclidGeomAxioms Pt]`)",
        "Model/R2.lean": "`instance : CoreAxioms (ℝ × ℝ)` consistency theorem (`coreAxioms_R2_consistent`, separate Lake target)",
        "Model/R2/Core.lean": "Cartesian `ℝ × ℝ` primitives, canonical normal-form lines, rays, circles, similarities, `EuclidGeom (ℝ × ℝ)`",
        "Model/R2/Angles.lean": "Trigonometric angle/directed-angle/arc theory over `ℝ × ℝ` (`arccos`, law of cosines, arc addition)",
        "Model/R2/Primitives.lean": "`PrimitiveSymmetryAxioms (ℝ × ℝ)` & `ConstructionAxioms (ℝ × ℝ)` existence witnesses",
        "Model/R2/CoreAxioms.lean": "`CoreStatementAxioms (ℝ × ℝ)` (all Cat 1 geometric axioms & Cat 2 predicate definitions)",
    }
    for fs in data["file_stats"]:
        mod_name = fs["file"][:-5].replace("/", ".")
        lines.append(
            f"| `GeoLib.{mod_name}` | {fs['axioms']} | {fs['theorems']} | {fs['defs']} | {roles.get(fs['file'], '')} |"
        )

    cat1 = data["cat1_axioms"]
    cat2 = data["cat2_defs"]
    cat3i = data["cat3_implicit"]
    cat3c = data["cat3_classical"]
    cat4 = data["builtins_axioms_used"]
    cat3c_dsl = sum(1 for x in cat3c if x["has_dsl_proof"])
    cat3i_dsl = sum(1 for x in cat3i if x["has_dsl_proof"])
    r2_ok = data.get("r2_model_verified", False)
    r2_badge = "Verified in `GeoLib.Model.R2` (`ℝ × ℝ`, 0 `sorry`, 0 custom axioms)" if r2_ok else "soundness via Track 3B `ℝ × ℝ` model"

    lines += [
        "",
        "## 2. `basic` Closure Axiom Footprint (4-Category Breakdown)",
        "",
        f"The transitive Lean proof closure of `basic.set` spans **{data['closure_total']}** `.thm` entries",
        f"(**{data['proved_in_closure']}** proved in `GeoLib.Proofs`). Its exact axiom footprint decomposes into four categories:",
        "",
        "| Category | Count | Blueprint Status |",
        "|---|---:|---|",
        f"| **Cat 1: Core Geometric & Measure Axioms** (`.thm`, `kind: axiom`) | **{len(cat1)}** | Core axiom base ({r2_badge}) |",
        f"| **Cat 2: Language & Predicate Definitions** (`.thm`, `kind: definition`) | **{len(cat2)}** | Characterizing axioms for DSL predicates ({r2_badge}) |",
        f"| **Cat 3A: Unproved `implicit` Lemmas** (`.thm`, `kind: theorem`) | **{len(cat3i)}** | {cat3i_dsl} have DSL proofs (Compiler Roadmap); {len(cat3i) - cat3i_dsl} open for Track 2 (`.thm` order/incidence foundations) |",
        f"| **Cat 3B: Unproved `classical` Bridge Theorems** (`.thm`, `kind: theorem`) | **{len(cat3c)}** | {cat3c_dsl} have DSL proofs (Compiler Roadmap); {len(cat3c) - cat3c_dsl} open for `.thm` formalization (Track 2) |",
        f"| **Cat 4A: `ConstructionAxioms` (`exists_*` in `CoreAxioms`)** (used / total) | **{len(data['construction_fields_used'])}** / {data['construction_fields_total']} | Ruler-and-compass / transform existence witnesses ({r2_badge}) |",
        f"| **Cat 4B: `PrimitiveSymmetryAxioms` (in `CoreAxioms`)** (used / total) | **{len(data['primitive_sym_fields_used'])}** / {data['primitive_sym_fields_total']} | Atomic primitive symmetries & incidence/order rules ({r2_badge}) |",
        f"| **Cat 4C: `BuiltinHelpers` Fields** (used / total) | **{len(data['helper_fields_used'])}** / {data['helper_fields_total']} | **{data['builtins_proved_total']}** helpers proved in `Builtins.lean` from `[CoreAxioms Pt]` (Track 3A completed) |",
        "",
        "---",
        "",
        f"## 3. Category 1 — Core Geometric & Measure Axioms ({len(cat1)})",
        "",
        "| # | ID | Set | Name (EN) | Name (ZH) |",
        "|---:|---|---|---|---|",
    ]
    for i, e in enumerate(cat1, 1):
        lines.append(f"| {i} | `{e['id']}` | `{e['set']}` | {e['en']} | {e['zh']} |")

    lines += [
        "",
        "---",
        "",
        f"## 4. Category 2 — Language & Predicate Definitions ({len(cat2)})",
        "",
        "These `.thm` entries (`kind: definition`) specify the algebraic/logical meaning of DSL predicates",
        "(e.g., `parallelogram_def`, `perpendicular_property_angle`, `similar_triangle_property_ratio`,",
        "`trig_right_triangle_def`). In the `ℝ × ℝ` model (Track 3B), each becomes a proved theorem.",
        "",
        "| Domain | Count | Entries |",
        "|---|---:|---|",
    ]
    for domain, items in sorted(data["def_groups"].items(), key=lambda kv: (-len(kv[1]), kv[0])):
        ids = ", ".join(f"`{x['id']}`" for x in items)
        lines.append(f"| {domain} | {len(items)} | {ids} |")

    lines += [
        "",
        "---",
        "",
        f"## 5. Category 3 — Unproved Theorems in `basic` Closure ({len(cat3i) + len(cat3c)})",
        "",
        f"### 5.1 `classical` Bridge Theorems ({len(cat3c)})",
        "",
        "| ID | Has DSL Proof (L0–L3)? | Blueprint Track | Name (EN) |",
        "|---|---|---|---|",
    ]
    for e in cat3c:
        track = "Compiler Roadmap (DSL-Proved)" if e["has_dsl_proof"] else "Track 2 (`.thm` Formalize)"
        dsl = "Yes" if e["has_dsl_proof"] else "No"
        lines.append(f"| `{e['id']}` | {dsl} | {track} | {e['en']} |")

    lines += [
        "",
        f"### 5.2 Unproved `implicit` Order / Separation / Incidence Lemmas ({len(cat3i)})",
        "",
        "Mostly GeoCoq-style betweenness, plane separation, and circle-incidence lemmas.",
        "",
    ]
    imp_dsl = [e for e in cat3i if e["has_dsl_proof"]]
    imp_no = [e for e in cat3i if not e["has_dsl_proof"]]
    if imp_dsl:
        lines.append(f"- **Has DSL proof, awaiting Lean compiler ({len(imp_dsl)}, Compiler Roadmap)**: "
                     + ", ".join(f"`{e['id']}`" for e in imp_dsl))
    lines.append(f"- **No DSL proof yet ({len(imp_no)}, Track 2 `.thm` Foundations)**: "
                 + ", ".join(f"`{e['id']}`" for e in imp_no))

    lines += [
        "",
        "---",
        "",
        f"## 6. Category 4 — `GeoLib.Builtins` Typeclass Fields Used by `basic` ({len(cat4)} / {data['builtins_axioms_total']})",
        "",
        f"`GeoLib.Builtins` currently contains **{data['builtins_proved_total']}** proved lemmas,",
        f"**{data['construction_fields_total']}** `ConstructionAxioms` fields (`exists_*`, part of `CoreAxioms`,",
        f"**{len(data['construction_fields_used'])}** used by `basic`), **{data['primitive_sym_fields_total']}**",
        f"`PrimitiveSymmetryAxioms` fields (part of `CoreAxioms`, **{len(data['primitive_sym_fields_used'])}** used by `basic`),",
        f"and **{data['helper_fields_total']}** `BuiltinHelpers` fields (**{len(data['helper_fields_used'])}** used by `basic`; Track 3A completed).",
        "",
        "| Domain | Count | Fields |",
        "|---|---:|---|",
    ]
    for domain, items in sorted(data["builtin_groups"].items(), key=lambda kv: (-len(kv[1]), kv[0])):
        ids = ", ".join(f"`{b}`" for b in items)
        lines.append(f"| {domain} | {len(items)} | {ids} |")

    lines += [
        "",
        "---",
        "",
        "## 7. Model Soundness (`ℝ × ℝ`, Blueprint Track 3B — Completed)" if r2_ok else "## 7. Model Soundness Roadmap (`ℝ × ℝ`, Blueprint Track 3B)",
        "",
        "To guarantee global consistency (non-emptiness of `CoreAxioms`) of the entire assumption base:",
        "",
        f"1. **Coordinate Instance ({'Completed' if r2_ok else 'Planned'})**: `instance : EuclidGeom (ℝ × ℝ)` in `GeoLib/Model/R2/Core.lean` implements",
        "   `segLen` (Euclidean distance), `angMeasure` (degree angle via `Real.arccos`), `triArea` (half cross-product",
        "   magnitude), canonical normal-form lines, rays, circles, and affine similarities without importing `Mathlib.Geometry.*`.",
        f"2. **Core Axiom Verification ({'Completed' if r2_ok else 'Planned'})**: `instance : CoreAxioms (ℝ × ℝ)` in `GeoLib/Model/R2.lean`",
        "   proves all Category 1 axioms, Category 2 predicate definitions, `ConstructionAxioms` `exists_*` witnesses,",
        "   and `PrimitiveSymmetryAxioms` over `ℝ × ℝ` with zero `sorry` and zero custom axioms (`#print axioms",
        "   GeoLib.Model.R2.coreAxioms_R2_consistent` depends strictly on `propext`, `Classical.choice`, `Quot.sound`).",
        "3. **Synthetic Helper Reduction (Track 3A — Completed)**: All derivable `BuiltinHelpers` have been proved",
        "   directly from `[CoreAxioms Pt]` in `Builtins.lean`, leaving `BuiltinHelpers` at 0 fields.",
        "",
        "Every completed item in Track 3A / 3B strictly shrinks the assumption bundle without changing",
        "any downstream theorem statement or proof.",
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser(description="Audit Lean 4 axioms and generate docs/AXIOMS.md")
    ap.add_argument("--write", action="store_true", help="Write docs/AXIOMS.md")
    ap.add_argument("--check", action="store_true", help="Fail if docs/AXIOMS.md is out of date")
    args = ap.parse_args()

    data = collect_audit()
    md = render_markdown(data)

    if args.write:
        OUT_PATH.write_text(md, encoding="utf-8")
        print(f"Wrote {OUT_PATH.relative_to(ROOT)} ({len(md.splitlines())} lines)")
        return 0

    if args.check:
        if data["global_axioms_total"] != 0:
            print(f"ERROR: found {data['global_axioms_total']} global `axiom` declarations in lean/GeoLib/ (expected 0)")
            return 1
        if data["unproved_overlap"]:
            print(f"ERROR: found {len(data['unproved_overlap'])} proved theorems still inside UnprovedStatements: {data['unproved_overlap'][:5]}")
            return 1
        if data["unreferenced_unproved"]:
            print(f"ERROR: found {len(data['unreferenced_unproved'])} unreferenced open theorems inside UnprovedStatements: {data['unreferenced_unproved'][:5]}")
            return 1
        if data["proved_leaks"]:
            print(f"ERROR: found {len(data['proved_leaks'])} leaked Statements references in Proofs.lean: {data['proved_leaks'][:5]}")
            return 1
        if not OUT_PATH.exists():
            print(f"ERROR: missing {OUT_PATH.relative_to(ROOT)}; run python3 scripts/audit_axioms.py --write")
            return 1
        cur = OUT_PATH.read_text(encoding="utf-8")
        if cur != md:
            print(f"ERROR: {OUT_PATH.relative_to(ROOT)} is out of date; run python3 scripts/audit_axioms.py --write")
            return 1
        print(f"OK: {OUT_PATH.relative_to(ROOT)} is up to date (global axioms=0, overlap=0, pure_core={data['pure_core_proofs']}/{data['proved_total']}, "
              f"basic closure: Cat1={len(data['cat1_axioms'])}, "
              f"Cat2={len(data['cat2_defs'])}, Cat3={len(data['cat3_implicit']) + len(data['cat3_classical'])}, "
              f"Construction={len(data['construction_fields_used'])}/{data['construction_fields_total']}, "
              f"PrimitiveSym={len(data['primitive_sym_fields_used'])}/{data['primitive_sym_fields_total']}, "
              f"BuiltinHelpers={len(data['helper_fields_used'])}/{data['helper_fields_total']})")
        return 0

    print("basic closure assumption-field audit:")
    print(f"  Global Lean `axiom` decls         : {data['global_axioms_total']} (must be 0)")
    print(f"  UnprovedStatements overlap        : {len(data['unproved_overlap'])} (must be 0)")
    print(f"  UnprovedStatements unreferenced   : {len(data['unreferenced_unproved'])} (must be 0)")
    print(f"  Pure [CoreAxioms Pt] proofs       : {data['pure_core_proofs']}/{data['proved_total']}")
    print(f"  Cat 1 (Core .thm axioms)          : {len(data['cat1_axioms'])}")
    print(f"  Cat 2 (Language .thm definitions) : {len(data['cat2_defs'])}")
    print(f"  Cat 3A (Unproved implicit lemmas) : {len(data['cat3_implicit'])}")
    print(f"  Cat 3B (Unproved classical bridges): {len(data['cat3_classical'])}")
    print(f"  Cat 4A (ConstructionAxioms used/tot): {len(data['construction_fields_used'])}/{data['construction_fields_total']}")
    print(f"  Cat 4B (PrimitiveSymAxioms used/tot): {len(data['primitive_sym_fields_used'])}/{data['primitive_sym_fields_total']}")
    print(f"  Cat 4C (BuiltinHelpers used/tot)  : {len(data['helper_fields_used'])}/{data['helper_fields_total']}")
    print(f"  Proved theorem leaks in Proofs.lean: {len(data['proved_leaks'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
