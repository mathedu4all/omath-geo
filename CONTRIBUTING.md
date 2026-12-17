# Contributing to OMathGeo

Thank you for helping grow **OMathGeo**! You can browse open tasks visually on the Blueprint at <https://geo.omath.fun> (China mirror: <https://geo.mathcrowd.cn>) or pick an issue directly from this repository.

> **Using an AI Coding Agent (WorkBuddy / Claude Code / Cursor / Codex)?**
> Read [`AGENTS.md`](AGENTS.md) (also mirrored at `CLAUDE.md`) — it gives your agent the complete step-by-step playbook so even complete beginners can write a `.thm` proof, compile it via the Hosted Verify API, and independently verify the returned Lean 4 proof in your local Lean 4 kernel!

---

## 5-Minute Local Setup

```bash
# 1. Python environment (for DSL parsing, i18n, and CLI checker)
python3 -m venv .venv && source .venv/bin/activate
pip install pyyaml sympy

# 2. Verify existing theorem library & bilingual i18n locally
python3 scripts/check_thm.py pythagorean_theorem
python3 scripts/check_i18n.py

# 3. (Optional) Install Lean 4 via elan to independently verify Lean proofs locally
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y
cd lean && lake exe cache get && lake build
```

---

## Contribution Tracks

### Track 0: Beginner Starter — Core Textbook Trapezoids (6 Theorems, Good First PR)
- Reserved specifically for newcomers making their **first OMathGeo / Lean 4 contribution** (zero Lean experience needed).
- All 6 remaining theorems from the Core Textbook (`basic`) set are short, familiar middle-school trapezoid theorems (`isosceles_trapezoid_*` and `trapezoid_midsegment`) with 2–3 premises and locked formal statements in `blueprint/tasks.yaml` (`track0_starter`).
- Follow the exact same `.thm` + `i18n` workflow as Track 1 below!

### Track 1: Formalize a Geometry Theorem (`.thm` + `i18n`) — *No Lean experience needed*
1. Read [`docs/DSL.md`](docs/DSL.md) (complete `.thm` grammar, 60 predicates, 43 constructions, 23 built-in rules) and check [`benchmark/catalog.jsonl`](benchmark/catalog.jsonl) for existing upstream theorems.
2. Pick an unclaimed **Ready** theorem on <https://geo.omath.fun/tracks> (or open a **Claim Theorem** issue).
3. Add `lib/theorems/<theorem_id>.thm` with `objects:`, `premise:`, `conclude:`, `topic:`, `kind: theorem`, and `proof:` (using only strictly upstream theorems, no cycles).
4. Add bilingual metadata in `lib/theorems/i18n/en/<theorem_id>.yaml` and `lib/theorems/i18n/zh/<theorem_id>.yaml`.
5. Run local checks + Verify API + local Lean 4 kernel verification:
   ```bash
   # Fast offline check (DSL syntax, DAG acyclicity, EN/ZH i18n & two-column/tree rendering)
   python3 scripts/check_thm.py <theorem_id>

   # Compile .thm -> Lean 4 via Hosted Verify API & independently verify in your local Lean 4 kernel
   export OMATH_GEO_API_KEY="omgeo_..."   # Free for individual contributors & sponsors!
   python3 scripts/check_thm.py <theorem_id> --remote --lean
   ```
6. Open a PR!

> **Hosted Verify API (`POST https://geo.omath.fun/api/verify`, rolling out)**
> To keep the benchmark and anti-cheating compiler sound while keeping contributions zero-friction, the DSL → Lean 4 compiler is exposed as a hosted Verify API. It compiles your `.thm` and returns both step-level diagnostics (for rapid human/AI-agent iteration) and the generated Lean 4 proof so you can run `lake env lean` **locally** with zero trust required.
> **Free API keys** are provided to individual open-source contributors, academic researchers, and sponsors (open an issue or contact MathCrowd to request one). Even without an API key, you can open a PR after passing local `check_thm.py` and maintainers' CI will run full Lean 4 verification and post feedback on your PR.

### Proof Optimization: Improve an Existing Proof (`--diff-metrics`) — *Single-DAG Policy*
- Besides proving open theorems, you can optimize any existing proof in `lib/theorems/<id>.thm` (see the **Proof Optimization** leaderboard on <https://geo.omath.fun/tracks>).
- **Single-DAG invariant**: To keep the dependency DAG well-defined and acyclic, every theorem maintains **one canonical proof**.
- Proof quality is evaluated objectively via 6 Wolfram-inspired metamathematical metrics (from *The Empirical Metamathematics of Euclid and Beyond*, arXiv:2107.07337):
  1. **Geometry / Axiom Footprint** (eliminating Parallel Postulate P5 → Neutral Geometry, or shrinking the transitive `CoreAxioms` set);
  2. **Implicit Deps** (reducing reliance on unproved diagrammatic `implicit` primitives);
  3. **Causal Depth** (shortest longest-path from axioms);
  4. **Past Light Cone** (fewer transitive upstream prerequisite theorems);
  5. **DAG Total Steps** (memoized total proof steps across ancestors — prevents gaming local length with heavy theorems);
  6. **Local Conciseness** (fewer auxiliary constructions and DSL steps).
- Run `python3 scripts/check_thm.py <theorem_id> --diff-metrics` before opening your PR; `STRICTLY_BETTER` (Pareto improvement with zero cycles + Lean 4 pass) replaces the canonical proof directly.

### Track 2: Optional Synthetic Proofs for Implicit Primitives (`implicit .thm` + `i18n`) — *Already Mathlib4-Backed*
- All 41 `implicit` diagram-order primitives are already proved with zero custom axioms in `lean/GeoLib/Mathlib/` on Mathlib4 `E2`; writing pure synthetic `.thm` proofs for them is an optional community challenge (zero Lean experience needed).
- Pick an item on <https://geo.omath.fun/tracks> (sorted by downstream *Unlock Count*) and prove it purely in `.thm` using strictly lower-level core axioms, definitions, built-in rules, and `verified` theorems that do **not** transitively depend on the target lemma (**never cite another unproved `implicit` lemma**).
- If you hit a missing predicate/construction or an unsupported algebraic step (such as `unsupported_algebra_nonlinear`), **do not invent fake rules** — open a **Feature Request** or **Compiler Gap** issue with your minimal `.thm` reproducer.

### Track 3: Lean 4 Axiom Discharge, `ℝ × ℝ` Model & Mathlib4 Bridge (`lean/GeoLib/`) — *Completed (100% Local Verification)*
- **Track 3A (Completed)**: `class BuiltinHelpers` has been eliminated (178 → 0); all **180** helper lemmas are proved in `lean/GeoLib/Builtins.lean` directly from `[CoreAxioms Pt]` with zero `sorry` and zero global `axiom`s.
- **Track 3B (Completed)**: `lean/GeoLib/Model/R2.lean` instantiates `EuclidGeom (ℝ × ℝ)` and `CoreAxioms (ℝ × ℝ)` (proving relative consistency of all Cat 1 axioms, Cat 2 definitions, `ConstructionAxioms`, and `PrimitiveSymmetryAxioms` without importing `Mathlib.Geometry.*`).
- **Track 3C (Completed)**: `lean/GeoLib/Mathlib/` discharges all 41 `UnprovedStatements` on Mathlib4 `EuclideanSpace ℝ (Fin 2)` and exports all **183** proved theorems into `GeoLib.Mathlib.Theorems` with zero `GeoLib.*` wrappers and strictly Lean's 3 standard axioms.
- Any PR modifying core axioms or predicate definitions must keep `cd lean && lake build` (both `GeoLib` and `GeoLibModel`) green and update [`docs/AXIOMS.md`](docs/AXIOMS.md):
  ```bash
  cd lean && lake build
  cd .. && python3 scripts/audit_axioms.py --write
  ```

---

## Allowed Dependencies & Textual Proof Checklist

When contributing to **Track 1** or **Track 2** without running the Lean 4 compiler locally, check every proof against these rules before opening a PR:

1. **Allowed Citations**:
   - **Track 1**: You may cite core axioms (`kind: axiom` in `benchmark/catalog.jsonl`), the 23 built-in rules in `docs/DSL.md`, definitions, and strictly upstream `verified` theorems. Never cite `ready` / `planned` theorems, the theorem itself, or parallel-postulate theorems if the target is Neutral Geometry.
   - **Track 2 (`implicit` lemmas)**: You may only cite lower-level core axioms, built-in rules, definitions, and `verified` theorems that do **not** depend on the target lemma. **Never cite another unproved `implicit` lemma.**
2. **Well-Definedness (`wfd`)**: Explicitly prove `A != B` before using `line(A, B)` or segment denominators, `ncoll(A, B, C)` before `angle(A, B, C)`, and non-parallelism / non-collinearity before `intersection`, `foot`, or `circumcenter`.
3. **No Skipped Side Conditions**: Every `step` must list all required premises (`ncoll`, `between`, `!=`) in `[p1, p2, ...]`; geometric splits (`segment_sum_split`, `angle_sum`, `triangle_angle_sum`) must appear explicitly before `by algebra`.
4. **No Redundant Premises**: Every `premise:` hypothesis must be used in `proof:`.

---

## Local Verification Checklist

Before opening a PR, please run:

```bash
python3 scripts/check_thm.py <your_theorem_id>
python3 scripts/check_i18n.py
python3 scripts/gen_dsl_doc.py --check
python3 scripts/audit_axioms.py --check
cd lean && lake build
```

---

## Review & Semantic Integrity Policy

Public CI strictly verifies **DSL syntax**, **bilingual i18n**, **DAG acyclicity**, and **Lean 4 kernel typechecking** (`lake build`).
Before merging any new theorem PR, maintainers also run an automated semantic audit (checking non-vacuousness of premises, necessity of each premise via numerical counterexample deletion, and alignment with the theorem's mathematical name and textbook reference) and post feedback directly on your PR.

---

## Copyright, Citation & Contributor License Agreement (CLA)

- Do **not** copy verbatim theorem statements or proof paragraphs from copyrighted textbooks.
- Cite textbooks strictly by canonical reference numbers (e.g., `Larson Theorem 9.6`, `Leonard Theorem 3.4.1`, `Euclid I.47`), and write all formal statements, proofs, and `en`/`zh` descriptions in your own words.
- **Outbound Open-Source Licenses**: Public distributions of code contributions are licensed under **GNU AGPL-3.0** and theorem/i18n/benchmark data contributions under **CC BY-NC-SA 4.0** (see `LICENSE` and `LICENSE-DATA`).
- **Inbound Contributor License Grant (Dual-Licensing CLA)**: By submitting a Pull Request, Issue patch, or `.thm` contribution (including via the Hosted Verify API), you confirm that the contribution is your original work and you grant **MathCrowd** a perpetual, worldwide, non-exclusive, royalty-free, irrevocable, sublicensable license to use, reproduce, modify, distribute, and relicense your contribution under both OMathGeo's open-source licenses and MathCrowd's proprietary or commercial licenses (including hosted verification and educational diagnostic SaaS services).
