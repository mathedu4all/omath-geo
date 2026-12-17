# OMathGeo — AI Agent Playbook (`AGENTS.md` / `CLAUDE.md`)

This guide is written for AI coding agents (**WorkBuddy**, **Claude Code**, **Cursor**, **Codex**, **Antigravity**, etc.) so that **anyone—even with zero Lean 4 background—can open this repository in an AI agent and contribute a machine-verified Euclidean geometry theorem**.

---

## 1. Repository Map (Read First)

| Path | What it is |
|---|---|
| `docs/DSL.md` | **Canonical `.thm` grammar**, 60 geometric predicates, 43 auxiliary constructions, 23 built-in rules, and 23 topic slugs. |
| `blueprint/tasks.yaml` | Open tasks across **Track 0** (6 beginner-friendly core textbook starter theorems), **Track 1** (classical/olympiad theorems), **Track 2** (optional `implicit .thm` synthetic proofs), and **Track 3** (completed Lean 4 foundations & Mathlib4 bridge). |
| `benchmark/catalog.jsonl` | One-line formal signatures of all 315 closure axioms, definitions, and theorems (fast lookup before citing a rule). |
| `lib/theorems/<id>.thm` | Theorem statements & synthetic proofs (`objects:`, `premise:`, `conclude:`, `topic:`, `kind:`, `proof:`). |
| `lib/theorems/i18n/{en,zh}/<id>.yaml` | Paired English & Chinese theorem titles and statement templates. |
| `lean/GeoLib/` | Pre-compiled Lean 4 artifacts (`Basic`, `Predicates`, `Builtins`, `Statements`, `Proofs`) — independently verifiable with `cd lean && lake build`. |
| `scripts/check_thm.py` | **One-command checker**: local DSL/i18n/DAG check + optional `--remote` Verify API compile + `--lean` local Lean 4 kernel check. |

---

## 2. Architecture Boundary (Important!)

- **Local repository** contains the complete DSL parser, 326-entry closure (**183** Lean-verified & Mathlib4-exported theorems; 0 global `axiom`s), bilingual renderers, Blueprint web app, and Lean 4 `GeoLib` + `GeoLibMathlib` (`lake build` verifies all existing proofs with zero `sorry`).
- **DSL → Lean 4 compilation** runs via the **Hosted Verify API** (`POST https://geo.omath.fun/api/verify`, free API keys available for individual contributors and sponsors) and maintainer CI.
- **Trustless verification**: Once the Verify API compiles your `.thm` into Lean 4 code, `scripts/check_thm.py <id> --remote --lean` runs **`lake env lean` on your own machine**, so you independently verify the proof in the Lean 4 kernel before opening a PR!

---

## 3. Step-by-Step Agent Workflow (Track 0 & Track 1: Formalize a Theorem)

When a user says *"Help me prove `<theorem_id>`"* or *"Pick an easy starter theorem and prove it"*:

### Step 0 — Authenticate GitHub CLI (`gh`) & Claim the Theorem
1. Check `gh auth status`. If `gh` is missing, install it; if not logged in, guide the user through `gh auth login`.
2. Check existing open issues (`gh issue list --repo mathedu4all/omath-geo --search "<id>"`) to avoid duplicate work.
3. Open a claim issue before editing:
   ```bash
   gh issue create --repo mathedu4all/omath-geo --title "[Theorem] <id>" --body "Claiming `<id>`."
   ```

### Step 1 — Pick a Task & Read the Spec
1. Inspect `blueprint/tasks.yaml` under `track0_starter` (recommended for first-time contributors: 6 short core textbook trapezoid theorems) or `track1_theorems` (filter `status: ready`, `difficulty: good_first`).
2. Read `docs/DSL.md` to confirm exact predicate names, construction operators, and syntax.
3. Search `benchmark/catalog.jsonl` to see which upstream theorems already exist (avoid reinventing lemmas!).

### Step 2 — Write `.thm` and Bilingual `i18n`
Create/update these 3 files:
1. `lib/theorems/<id>.thm`
   - Declare every parameter sort in `objects:` (`point`, `line`, `ray`, `circle`, `transform`, `length`).
   - Write `premise:`, `conclude:`, `topic:` (use canonical English slugs from `docs/DSL.md`), `kind: theorem`.
   - Write `proof:` starting with `prove : <goal>`, auxiliary constructions (`point D : foot(...)`), explicit steps (`step s1 : <prop> by <rule_id> [p1, p2]`), and closing `derive <goal>`.
   - **Never copy textbook prose** — write original statements and cite only canonical numbers in PR descriptions.
2. `lib/theorems/i18n/en/<id>.yaml` (`schema: 1`, `name:`, `template:`, `status: draft`)
3. `lib/theorems/i18n/zh/<id>.yaml` (`schema: 1`, `name:`, `template:`, `status: draft`)

### Step 3 — Local Syntax, DAG, i18n & Proof Metrics Check (Fast, Offline)
```bash
python3 scripts/check_thm.py <id> --metrics
python3 scripts/check_i18n.py
# When optimizing an existing proof (single-DAG Pareto check against HEAD):
python3 scripts/check_thm.py <id> --diff-metrics
```
Fix any parse errors, unknown rule IDs, cycles, or missing i18n keys immediately. When refactoring an existing proof, aim for `Verdict: STRICTLY_BETTER` (never add a second proof to the canonical DAG).

### Step 4 — Remote Compile + Local Lean 4 Kernel Verification Loop
**Quota & Rate-Limit Guard (Important!):**
- The free tier of the Hosted Verify API (`https://geo.omath.fun/api/verify`) allows **50 compilations/day per IP** and **10 requests/minute**.
- **Always pass Step 3 (`check_thm.py <id>` and `check_i18n.py`) locally first** before calling `--remote`, so you do not waste quota on syntax or missing-i18n errors.
- Check remaining quota anytime via `curl -s https://geo.omath.fun/api/quota` (or set `export OMATH_GEO_API_KEY=...` for higher/commercial limits).
- Never run batch `--remote` loops across dozens of theorems on the free tier; use `--limit 5 --concurrency 1` for small tests.

Once Step 3 passes cleanly:
```bash
python3 scripts/check_thm.py <id> --remote --lean
```
- If the API returns `category=export:missing_rule_premise`, `export:wrong_rule_binding`, `export:algebra_failed` (or `missing_premise_match`, `wfd_gap`, etc.), read the exact step & missing premise in `detail`, add the missing intermediate step in `<id>.thm`, re-run Step 3 locally, and then re-run `--remote --lean` until `[LEAN OK]`!
- If the API returns `rate_limited` (`daily_limit_exceeded` / `burst_limit_exceeded`), stop calling `--remote`, ensure Step 3 passes locally, and either wait for the reset / configure `OMATH_GEO_API_KEY` or open a PR directly (maintainers' CI will compile & post step-level feedback on the PR).

### Step 5 — Open Pull Request
Before pushing, run:
```bash
python3 scripts/check_i18n.py
python3 scripts/gen_dsl_doc.py --check
python3 scripts/audit_axioms.py --check
```

---

## 3.5. Allowed Axioms, Built-in Rules & Upstream Theorems

Before writing any `by <rule_id> [...]` step, verify that the cited rule is permitted for your track:

| Track | Allowed to Cite | Strictly Forbidden |
|---|---|---|
| **Track 0 & Track 1** (`track0_starter`, `track1_theorems`) | • Core axioms (`kind: axiom` in `benchmark/catalog.jsonl`)<br>• 23 built-in rules in `docs/DSL.md`<br>• Definitions & `verified` theorems strictly upstream in the DAG | • `ready`, `planned`, or `compiler_gap` theorems<br>• The target theorem itself or any downstream theorem (no cycles)<br>• Parallel-postulate theorems if the target is **Neutral Geometry** |
| **Track 2** (`track2_implicit`) | • Core axioms, definitions, built-in rules, and `verified` theorems that do **not** depend on the target lemma | • **Any other unproved `implicit` lemma** (never shift axiom debt)<br>• Any theorem that directly or transitively cites the target lemma |

How to check what exists:
1. Search `benchmark/catalog.jsonl` for the exact `rule_id` and its required parameter/premise order.
2. Check `docs/DSL.md` for the 60 predicates, 43 constructions, and 23 built-in rules.

---

## 3.6. Track 2 Agent Workflow (`track2_implicit` Foundations)

1. Pick an unclaimed item from `blueprint/tasks.yaml` under `track2_implicit` (sorted by `unlocksCount` descending).
2. Claim it via `gh issue create --repo mathedu4all/omath-geo --title "[Implicit] <id>" --body "Claiming Track 2 implicit lemma \`<id>\`."`.
3. Write the synthetic proof in `lib/theorems/<id>.thm` (plus `en`/`zh` YAML in `lib/theorems/i18n/`) using **only** lower-level core axioms, built-in rules, and `verified` theorems that do not depend on `<id>`.
4. Run `python3 scripts/check_thm.py <id>` (and `--remote --lean` if `OMATH_GEO_API_KEY` is set) and `python3 scripts/check_i18n.py` before opening the PR.

---

## 4. Textual Proof Rigor Checklist (Pre-PR Self-Audit)

Because the DSL → Lean 4 compiler runs via the hosted Verify API / maintainer CI, **always run this textual checklist before opening a PR** (especially when working without `OMATH_GEO_API_KEY`):

- [ ] **1. Declarations & Structure**: Every variable in `premise:` / `conclude:` / `proof:` is declared in `objects:`; `proof:` starts with `prove : <goal>` and ends with `derive <goal>`.
- [ ] **2. Well-Definedness (`wfd`) — No Degenerate Arguments**:
  - Whenever `line(A, B)` or segment ratios are used, `A != B` (or `ncoll(...)` / `between(...)` that implies it) is already established.
  - Whenever `angle(A, B, C)` is used, arm distinctness (`A != B`, `C != B`) or `ncoll(A, B, C)` is already established.
  - Before `intersection(l1, l2) select: ...`, `foot(P, l)`, or `circumcenter(A, B, C)`, the preconditions (non-parallelism, non-collinearity, distinct points) are explicitly proved.
- [ ] **3. Explicit Premises — Zero Visual Guessing**:
  - Every `step sK : <prop> by <rule_id> [p1, p2, ...]` lists **all** required premises in `[...]` matching `benchmark/catalog.jsonl` (never omit `ncoll`, `between`, or `!=` side conditions).
  - Contradictions use `step sK : contradiction by contradicts [h1, s4]` (never `⊥` or `False`).
- [ ] **4. Algebraic vs. Geometric Step Boundary**:
  - Use `by algebra [p1, p2, ...]` only for linear/polynomial/inequality combinations of equations already present in `[p1, p2, ...]`.
  - Geometric facts (segment addition `segment_sum_split`, angle addition `angle_sum`, triangle angle sum `triangle_angle_sum`) must be invoked explicitly as separate steps before `by algebra`.
- [ ] **5. Anti-Vacuity & Non-Redundancy**:
  - Every hypothesis in `premise:` (`h1, h2, ...`) is actually used in `proof:` (no unused givens, no redundant premises).
  - No unused intermediate steps (`unused_steps` is empty in `check_thm.py`).
- [ ] **6. Bilingual i18n & Originality**:
  - Both `lib/theorems/i18n/en/<id>.yaml` and `lib/theorems/i18n/zh/<id>.yaml` exist and pass `python3 scripts/check_i18n.py`.
  - No verbatim textbook prose copied into `.thm` or YAML files.

---

## 4.5. Blocked by Missing Predicates or Algebraic Tools? (File a Feature Request!)

Some theorems (`status: planned` or `status: compiler_gap` in `blueprint/tasks.yaml`, or certain `ready` theorems you discover mid-proof) **cannot be proved yet** because `docs/DSL.md` lacks a required geometric predicate/construction or the algebraic engine lacks a tool (e.g. nonlinear polynomial certificates `unsupported_algebra_nonlinear`, radical/square-root reasoning, or 4+ branch case splits).

**Never invent undocumented `rule_id`s or fake steps.** Instead:
1. Verify in `docs/DSL.md` and `benchmark/catalog.jsonl` that the predicate, construction, or algebraic rule truly does not exist.
2. Check for an existing issue: `gh issue list --repo mathedu4all/omath-geo --search "<theorem_id>"`.
3. Guide the user (or run directly with `gh`) to open a **Feature Request** issue with a minimal `.thm` reproducer:
   ```bash
   gh issue create --repo mathedu4all/omath-geo \
     --title "[Feature Request] Missing predicate/algebra tool for <theorem_id>" \
     --label "feature-request" \
     --body "Blocked theorem: \`<theorem_id>\`\nMissing capability: <predicate / construction / algebra>\n\nMinimal .thm reproducer:\n\`\`\`\n...\n\`\`\`"
   ```

---

## 5. Track 3 Workflow (Lean 4 Axiom Architecture, ℝ × ℝ Model & Mathlib4 Bridge — Completed)

Track 3A (`BuiltinHelpers` eliminated: 178 → 0, with **180** helpers proved in `lean/GeoLib/Builtins.lean`), Track 3B (`instance : CoreAxioms (ℝ × ℝ)` in `lean/GeoLib/Model/R2.lean`, zero `sorry`, zero custom axioms, zero `Mathlib.Geometry.*`), and Track 3C (`GeoLib.Mathlib` discharging all 41 `UnprovedStatements` and exporting **183** native Mathlib4 theorems into `GeoLib.Mathlib.Theorems`) are all **completed and Lean-kernel verified**.

When adding or tightening any core axiom or predicate definition:
1. Keep `GeoLib.lean` (theorem layer) strictly isolated from `GeoLib.Model.*` and `Mathlib.Geometry.*`.
2. Update `lean/GeoLib/Model/R2/CoreAxioms.lean` (or `Primitives.lean`) so `instance : CoreAxioms (ℝ × ℝ)` continues to compile with zero `sorry`.
3. Verify 100% locally:
  ```bash
  cd lean && lake build
  cd .. && python3 scripts/audit_axioms.py --write
  python3 scripts/audit_axioms.py --check
  ```
