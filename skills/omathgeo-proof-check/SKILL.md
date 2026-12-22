---
name: omathgeo-proof-check
description: Transcribe Euclidean geometry problems and supplied solutions/proofs into OMathGeo `.thm` DSL, submit to the hosted OMathGeo API (`diagnose_proof` or `verify_theorem`) via MCP, and interpret step-level diagnostic verdicts (`CLAIM_FALSE`, `SUBSTANTIVE_GAP`, `SCOPE_NARROWING`, `VERIFIED_MODULO_IMPLICIT`, `VERIFIED_EXPLICIT`). Works standalone without cloning the repository.
---

# OMathGeo Proof Check & Grading Skill

Use this skill with the `omathgeo` MCP server (`https://geo.omath.fun/mcp` remote HTTP, or local `python3 -m omathgeo_mcp`) to check existing geometry solutions, grade student/LLM proofs, or verify theorem PRs.

> **Zero-Clone Ready**: Every tool needed for transcription, syntax pre-checking, diagnosis, and Lean 4 elaboration is exposed directly through MCP. You do **not** need a local clone of `omath-geo` to use this workflow.

## Strict Rules

1. **Never guess predicates, constructions, or rule IDs**: always verify exact signatures with `lookup_geometry`, `search_rules`, and `lookup_rules`.
2. **Never silently fix a solution being graded/diagnosed**: if the supplied solution skips a non-trivial lemma, makes a false claim, or specializes a general figure (e.g. assuming an arbitrary triangle is isosceles), transcribe it **faithfully as written** so the engine localizes `SUBSTANTIVE_GAP`, `CLAIM_FALSE`, or `SCOPE_NARROWING`.
3. **Always run `check_dsl_syntax` before remote submission** so typos and unknown rule names are caught before consuming API quota.
4. **Pick the right API endpoint**:
   - **`diagnose_proof`** (`/api/diagnose`): grading/checking any problem + solution (no theorem-library DAG restriction; runs rule checking + SymPy multi-instance counterexample probing).
   - **`verify_theorem`** (`/api/verify`): submitting or editing a library theorem (strict topological DAG + deterministic Lean 4 elaboration).

---

## 3-Stage Workflow

### Stage 1 · Faithful Transcription (自然语言 → `.thm` DSL)

1. **Discover vocabulary & rules via MCP**:
   - Call `lookup_geometry` for predicate/construction/operator signatures (e.g. `midp`, `midpoint`, `ncoll`, `eqangle`, `cong`, `perp`, `onCircle`, `sameSide`, `between`).
   - Call `search_rules` (supports `topic:`, `kind:`, `prem:`, `concl:`) and `lookup_rules` to get exact theorem/axiom/definition IDs.
2. **Write the `.thm` (or `problem_dsl` + `proof_dsl` / `steps`)**:
   - Keep `objects   :`, `premise   :`, `conclude  :` faithful to the problem statement (include explicit non-degeneracy conditions like `ncoll(A, B, C)` or `¬same_point(A, B)` if stated or geometrically required by the problem).
   - For `.thm` syntax, always leave a space before `:` on keywords (`objects   :`, `premise   :`, `conclude  :`, `proof     :`, `prove :`, `step s1 : ...`).
   - Map each reasoning step in the supplied solution to:
     ```text
     step s1 : <claim> by <rule_id> [<premise_ids>]
     ```
   - If the solution omits an elementary diagrammatic order/position check (`between`, `ncoll`, `sameSide`, etc.), do **not** invent a fake rule—omit it or pass structured `steps` with `rule: "IMPLICIT_DIAGRAM"` so `/api/diagnose` evaluates whether it holds `N/N` as `VERIFIED_MODULO_IMPLICIT`.
3. **Pre-check syntax**:
   - Call `check_dsl_syntax` and fix any parser errors or `unknown_rules` before Stage 2.

---

### Stage 2 · Submit to Hosted API (提交校验 / 诊断)

- **Case A — Checking an existing solution / grading student or LLM work**:
  Call `diagnose_proof` with `{ "thm": "...", "n_instances": 3, "include_lean": true }` (or `{ "problem_dsl": "...", "steps": [...] }`).
- **Case B — Contributing a theorem PR to `omath-geo`**:
  Call `verify_theorem` with `{ "thm": "..." }`.

---

### Stage 3 · Interpret & Explain API Results (解读诊断结果)

#### Interpreting `diagnose_proof` (`/api/diagnose`)
Read `suggested_grade`, `summary`, `steps[]`, and `issues[]`:

- **`VERIFIED_EXPLICIT`**: Step is strictly justified by cited premises and rules.
- **`VERIFIED_MODULO_IMPLICIT`**: Step is valid modulo diagrammatic `implicit` side-conditions verified `N/N` on general configurations (pedagogically sound to elide).
- **`CLAIM_FALSE`** (`l1_pass_count < l1_total`): **Mathematical error.** The claimed statement is false on valid configurations—quote the step's `line`, `dsl_line`, `l1_pass_count/l1_total`, and explain the counterexample from `detail` / `fix_hint` (even if later steps accidentally cancel the error).
- **`SUBSTANTIVE_GAP`**: **Skipped step or missing premise.** The conclusion may hold numerically (`l1_pass_count == l1_total`), but the cited rule/algebra does not justify it. Explain what `missing_premises` or intermediate lemma (`candidate_rules` / `fix_hint`) is missing.
- **`SCOPE_NARROWING`**: **Illegal specialization.** The proof assumed extra hypotheses not present in the problem statement (e.g. treating a scalene triangle as isosceles).

Summarize clearly for the user:
1. Overall grade (`suggested_grade`: `Correct` / `Almost` / `Partial` / `Incorrect`) and step counts from `summary`.
2. Exact failing steps (`step_id`, `line`, original statement, verdict, and concrete reason/counterexample).
3. Actionable next steps to fix the proof (or attach `lean_code` if `ok: true` and `lean_code` was returned).

#### Interpreting `verify_theorem` (`/api/verify`)
- If `ok: false`: use `line`, `step_id`, `step_source`, `missing_premises`, `candidate_rules`, and `hint` to repair the `.thm` proof in 1–3 iterations and resubmit.
- If `ok: true`: present the generated `lean_code` (zero `sorry`, zero search tactics) and remind the user they can independently type-check it locally with `cd lean && lake env lean` if they have Lean 4 installed.

---

### Stage 4 · Reporting Gaps & Contributing Back (遇到转写不了 / 缺定理时)

Do **not** silently drop a missing concept or fake a rule. Whenever you hit a genuine capability gap, explicitly guide the user to report it or contribute it back to `mathedu4all/omath-geo`:

1. **Missing Theorem / Rule** (`search_rules` finds no matching theorem, or `unknown_rule` / `SUBSTANTIVE_GAP` on a standard geometry theorem):
   - Give the user the direct issue link (`report_url` or `https://github.com/mathedu4all/omath-geo/issues/new?template=claim_theorem.yml`) with a concise problem statement & proof summary;
   - **Offer to contribute it directly**: explain that they can submit the missing theorem as a `.thm` PR (zero Lean 4 barrier via `AI_CONTRIBUTE.md` — merged theorems enter Apache-2.0 `GeoLib.Mathlib.Theorems` permanently and unlock a free high-quota contributor `OMATH_GEO_API_KEY`).
2. **DSL Vocabulary Gap — Cannot Transcribe** (`unsupported_predicate` / `unsupported_construction`, `gap_type: "dsl_vocabulary_gap"`):
   - Provide the minimal failing problem snippet and link to `https://github.com/mathedu4all/omath-geo/issues/new?template=feature_request.yml` so maintainers can add the predicate/construction.
3. **Compiler Gap** (`gap_type: "compiler_gap"`, e.g. high-degree nonlinear algebra or nested cases):
   - Provide the minimal `.thm` reproducer and link to `https://github.com/mathedu4all/omath-geo/issues/new?template=compiler_gap.yml`.

