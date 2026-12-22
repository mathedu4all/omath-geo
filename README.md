# OMathGeo

**A Step-Level Geometry Proof Diagnostics Engine, Mathematically Endorsed by Lean 4**

English | [简体中文](README.zh-CN.md)

[![Lean 4: Apache-2.0](https://img.shields.io/badge/Lean_4-Apache_2.0-22c55e.svg)](LICENSE-APACHE)
[![Code: AGPL v3](https://img.shields.io/badge/Code-AGPL_3.0-blue.svg)](LICENSE)
[![Benchmark: CC BY 4.0](https://img.shields.io/badge/Benchmark-CC_BY_4.0-0ea5e9.svg)](LICENSE-BENCHMARK)
[![Theorems: CC BY-NC-SA 4.0](https://img.shields.io/badge/Theorems-CC_BY--NC--SA_4.0-orange.svg)](LICENSE-DATA)
[![Blueprint](https://img.shields.io/badge/Blueprint-geo.omath.fun-16a34a.svg)](https://geo.omath.fun)
[![Paper](https://img.shields.io/badge/Paper-PDF-b91c1c.svg)](docs/paper/omathgeo_arxiv.pdf)

OMathGeo is a **step-level Euclidean geometry proof diagnostics engine** backed by a consistent, textbook-scale formal theorem library. We transcribe human textbook proofs (Larson, Leonard, Euclid) into a controlled `.thm` proof DSL and derive bilingual (`en`/`zh`) two-column proofs, proof trees, and an interactive axiom-dependency DAG, while compiling verified proofs 1-to-1 to Lean 4 (`GeoLib.Proofs` — zero `sorry`, zero search tactics, and zero SMT solvers) and native Mathlib4 (`GeoLib.Mathlib.Theorems`) as the **mathematical trust anchor** certifying that every proof passing our diagnostics is genuinely sound. Across the online Blueprint at <https://geo.omath.fun> (**430 nodes**, **381 kernel-verified with zero custom axioms**: **183** proved synthetic theorems including **137/143 (96%)** core Larson *Geometry* Ch. 1–11 theorems, **21** axioms, **136** predicate definitions, and **41** Mathlib4 zero-axiom diagrammatic/order primitives), **49** open theorems (**6** Track 0 trapezoid starters + **43** Track 1) await community formalization.

## Quick Navigation by Role

| Who you are | What you get | Start here |
|---|---|---|
| **🤖 AI / Agent Builders** | Verify & diagnose LLM geometry proofs with line-level missing-premise diagnostics (no SMT gap-filling) | [Verify API Quickstart](#verify-api-quickstart) · [Live Playground](https://geo.omath.fun/playground) |
| **🌱 Open-Source Contributors (Zero Lean)** | Co-author a high-school `.thm` proof with your AI agent in 15 min & ship a Lean-verified Apache-2.0 PR | [AI Quickstart Guide](AI_CONTRIBUTE.md) · [Track 0 Starters](https://geo.omath.fun/tracks) |
| **📐 Lean 4 / Mathlib4 Users** | `import` 183 zero-`sorry`, zero-custom-axiom native Mathlib4 Euclidean geometry theorems | [Use in Your Lean 4 Project](#use-omathgeo-in-your-lean-4-project) |
| **📊 LLM Researchers / Evaluators** | Zero-SMT geometric reasoning & faithful step-level autoformalization benchmark (`CC BY 4.0`) | [Autoformalization Benchmark](#omathgeo-autoformalization-benchmark) |

<a id="verify-api-quickstart"></a>
## 1-Minute Verify API Quickstart (Diagnosing LLM Proofs)

Submit a `.thm` proof to the Hosted Verify API (`POST https://geo.omath.fun/api/verify`) to get **line-level missing-premise diagnostics** and **deterministic Lean 4 code** (100% locally re-verifiable via `cd lean && lake build`):

```bash
curl -s -X POST https://geo.omath.fun/api/verify \
  -H "Content-Type: application/json" \
  -d '{
    "thm": "theorem demo(A, B, C)\n  objects   :\n    point A, B, C\n  premise   : eqangle(∠A:B:C, ∠A:C:B)\n  conclude  : cong(A-B, A-C)\n  topic     : isosceles_triangle\n  kind      : theorem\n  proof     :\n    prove : cong(A-B, A-C)\n    step s1 : cong(A-B, A-C) by isosceles_triangle_judgment_angle_equal [h1]\n    derive cong(A-B, A-C)"
  }'
```

```json
{
  "ok": false,
  "category": "missing_rule_premise",
  "line": 10,
  "detail": "step s1 cites isosceles_triangle_judgment_angle_equal, missing premise ncoll(A, B, C)",
  "hint": "Add ncoll(A, B, C) to premise or prove it from upstream steps."
}
```

> **Privacy**: Both `/api/verify` and `/api/diagnose` run **strictly in memory** — payloads are never stored, never used for training, and explicitly excluded from the CLA. Free high-quota `OMATH_GEO_API_KEY` grants are available for contributors and researchers (`omathfun@gmail.com`).

### Connect Skill + MCP to Your Own AI Agent (Zero-Clone or Local)

**Option 1: Zero-Clone Remote HTTP MCP + Skill (Recommended)**

1. Install the Skill (or point your agent to [`skills/omathgeo-proof-check/SKILL.md`](skills/omathgeo-proof-check/SKILL.md)):
   ```bash
   npx skills add mathedu4all/omath-geo --skill omathgeo-proof-check
   ```
2. Add the remote MCP endpoint to Claude Code, Cursor, Codex, or Antigravity:
   ```json
   {
     "mcpServers": {
       "omathgeo": {
         "type": "http",
         "url": "https://geo.omath.fun/mcp"
       }
     }
   }
   ```
   *(Or clone this repo and run offline-capable stdio mode: `"command": "python3", "args": ["-m", "omathgeo_mcp"], "cwd": "/path/to/omath-geo"`)*

**Option 2: Copy & Paste This Prompt to Your AI Agent**

```text
Set up OMathGeo for geometry proof diagnostics and check my proof:
1. Configure the remote HTTP MCP server `omathgeo` at `https://geo.omath.fun/mcp` and follow the `omathgeo-proof-check` skill workflow.
2. Faithfully transcribe my problem and proof into .thm DSL without fixing mistakes or filling skipped steps; use `lookup_geometry` / `search_rules` / `check_dsl_syntax` first, then call `diagnose_proof` (or `verify_theorem` for Lean 4).
3. Report step-by-step verdicts, missing preconditions, counterexamples, and how to fix them.

[Paste your geometry problem & proof here]
```

> **Hit a missing theorem, predicate, or transcription gap?**
> - **Missing predicate / construction**: open a [Feature Request](https://github.com/mathedu4all/omath-geo/issues/new?template=feature_request.yml) with the minimal snippet;
> - **Missing textbook/classical theorem**: open a [Theorem Issue](https://github.com/mathedu4all/omath-geo/issues/new?template=claim_theorem.yml) or let your AI agent co-author a `.thm` PR via [`AI_CONTRIBUTE.md`](AI_CONTRIBUTE.md) (**zero Lean barrier — merged proofs enter Apache-2.0 Mathlib4 permanently and unlock a free high-quota contributor API Key**).

---

## Highlights

- **Textbook-Scale Verified Core**: **381/430** Blueprint nodes are kernel-verified with zero custom axioms and zero `sorry` (**183** `.thm`-proved theorems including **137/143 (96%)** core Larson textbook theorems, plus **21** axioms, **136** predicate definitions, and **41** Mathlib4-proved diagrammatic/order primitives).
- **Topological Direct Proofs**: Every proved upstream theorem is invoked directly via `proof_<dep>` in topological order (`0` leaked theorem axioms in `#print axioms`).
- **Zero Global `axiom`s — Explicit Pedagogical Typeclass Base**: The entire `GeoLib` Lean 4 library declares **0 global `axiom`s**; all geometric postulates, predicate characterizations, ruler-and-compass existence witnesses, and transitional order lemmas are packaged inside `[EuclidGeomAxioms Pt]` and audited automatically in [`docs/AXIOMS.md`](docs/AXIOMS.md).
- **Bilingual Human-Readable Proofs**: Deterministic rendering of formal `.thm` proofs into English & Chinese two-column proofs and proof trees (`lib/viz/text.py`, `lib/viz/flow_tree.py`); interactive geometry figures and algebraic-derivation visualizations are served via MathCrowd's private visualization service.
- **Interactive Blueprint**: Explore the dependency DAG, proof trees, Lean 4 code, interactive geometry figures, and open community tasks at <https://geo.omath.fun>.

---

## Project Positioning & Use Cases

OMathGeo is **not** an attempt to make opaque machine-discovered proofs look readable, nor is Lean 4 used as a raw grading UI for students. Instead, OMathGeo is a **step-level geometry proof diagnostics engine** where **Lean 4 serves as the mathematical endorsement (trust anchor)**:

```text
Human Textbook & Contest Proofs (Larson / Leonard / Euclid / Student Solutions)
   │  Formalize into controlled .thm DSL (explicit rules & non-degeneracy preconditions)
   ▼
Diagnostic & Verification Engine (Rule Checking + Multi-Instance Counterexample Probing)
   │  ├── Pinpoints skipped steps, missing preconditions, false claims & scope narrowing
   │  └── Lean 4 / Mathlib4 Trust Anchor: certifies library consistency & approved proofs
   ▼
Bilingual Two-Column Proofs · Proof Trees · Axiom DAG · Grading / Solving / Learning
```

1. **Diagnosing & Grading Human (and LLM) Proofs**: Our diagnostic pipeline checks each step against explicit rules, well-definedness guards (`wfd`), and non-degeneracy preconditions—distinguishing valid proofs, omitted diagram-order steps, missing lemmas, false intermediate claims, and illegal scope narrowing without black-box SMT gap-filling.
2. **Lean 4 as Endorsement, Not the Diagnostic UI**: Lean 4 (`GeoLib.Model.R2`, `GeoLib.Mathlib`, `GeoLib.Proofs`, `GeoLib.Mathlib.Theorems`) proves that the underlying theorem library contains zero custom axioms or contradictions, and certifies 1-to-1 that **any proof passing our diagnostics is mathematically sound**.
3. **Assisting Problem-Setting, Solving & Axiomatic Learning**: The controlled predicate/construction vocabulary, explicit `wfd` constraints, and full causal light cone support problem authoring, guided solving, and classroom exploration of Neutral vs. Euclidean geometry and `implicit` diagram primitives.
4. **Open DSL & Benchmark for Researchers and Peers**: Researchers and commercial peers are welcome to use our `.thm` DSL and `CC BY 4.0` Benchmark to study and build their own diagnostic or scoring workflows—backed in production by MathCrowd's commercial APIs (see [License](#license)).
5. **Complementary to Mathlib4**: Mathlib4 proves classical results in general inner-product spaces; OMathGeo preserves textbook-granularity synthetic proofs for diagnostics and education while exporting them cleanly into native Mathlib4 (`GeoLib.Mathlib.Theorems`, Apache-2.0).

> **Note on Tactics Across Layers:** "Zero search tactics" (`no simp / linarith / nlinarith / omega`) applies strictly to the compiled synthetic proofs in `GeoLib.Proofs`. The consistency model (`GeoLib.Model.R2`), Mathlib4 bridge (`GeoLib.Mathlib`), and export wrapper (`GeoLib.Mathlib.Theorems`) freely use standard Lean tactics (`simp`, `linarith`, `nlinarith`), and every proof term across all layers is checked by the Lean 4 kernel.

---

## Why Zero-SMT Deterministic Compilation (vs. `cvc5` & Search Tactics)?

At first glance, compiling a high-level `.thm` DSL to Lean 4 might sound similar to calling an SMT tactic (`euclid_finish` / `cvc5`) or proof search (`aesop` / `nlinarith`). The fundamental difference is **who performs the geometric reasoning** and **whether black-box deductive gap-filling is allowed**:

1. **No Silent Gap-Filling — Essential for Homework Grading & Pure LLM Evaluation**
   - In SMT- or search-backed systems (such as LeanEuclid or LeanGeo), a student or LLM can skip three intermediate geometric steps, omit triangle congruence justifications, or forget non-collinearity/betweenness preconditions, and `cvc5` / `aesop` will silently brute-force the missing reasoning in the background and return ✅.
   - Consequently, such benchmarks measure **joint `LLM + cvc5` capability** rather than the model's genuine deductive reasoning, and cannot pinpoint *which step* in a student's proof jumped.
   - OMathGeo's compiler performs **zero inter-step deductive search**: every `.thm` step translates 1-to-1 into its cited `proof_<dep>` call (allowing only intra-step finite predicate symmetries and rational linear combinations). Missing a single premise or domain guard immediately triggers a localized diagnostic naming the exact step and missing obligation.
2. **Minimal Trusted Computing Base (TCB), Fast & 100% Reproducible (`lake build`)**
   - Relying on external SMT solvers pulls hundreds of thousands of lines of C++ solver code into the verification dependency chain and introduces machine-, version-, and timeout-dependent flakiness (*"passed yesterday, timed out today"*).
   - OMathGeo outputs **solver-free, certificate-driven Lean 4 proofs**: contributors simply run `cd lean && lake build` without installing `cvc5`, achieving deterministic verification in the Lean 4 kernel with zero flaky timeouts.
3. **De Bruijn Principle — Untrusted Compiler, Step-for-Step Kernel Fidelity**
   - The DSL-to-Lean compiler acts strictly as an **untrusted elaborator**, while deductive soundness rests solely on the Lean 4 kernel: even a compiler bug can never sneak a false theorem past Lean. Conversely, because no SMT black box sits between steps, Lean 4 acceptance guarantees strict 1-to-1 correspondence between every human-readable two-column proof step and the verified kernel proof.

---

## Pedagogical Axiom Architecture (Zero Global `axiom`s)

Unlike bottom-up Tarskian developments that require thousands of point-order lemmas before reaching triangle congruence, OMathGeo adopts a **top-down pedagogical curriculum architecture** aligned with secondary and undergraduate synthetic geometry (Birkhoff metric postulates + Hilbert incidence/order postulates + curriculum congruence/parallel postulates):

- **0 Global `axiom` Declarations**: `#print axioms` on every theorem in `GeoLib.Mathlib.Theorems` and `GeoLib.Proofs` (enforced in CI via [`scripts/check_lean_axioms.py`](scripts/check_lean_axioms.py)) depends strictly on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). All geometric assumptions live explicitly as `Prop` fields inside the `[EuclidGeomAxioms Pt]` typeclass (`lean/GeoLib/`).
- **Machine-Audited Axiom Footprint & Zero-Axiom Mathlib4 Bridge ([`docs/AXIOMS.md`](docs/AXIOMS.md))**: Across the 430-node graph, all **198** foundational `Statements.lean` entries without `.thm` proofs are formally verified without custom axioms—**21** axioms and **136** predicate definitions in `GeoLib.Model.R2` / `CoreAxioms`, plus **41** diagrammatic/order primitives proved directly on Mathlib4 `E2` in `GeoLib.Mathlib` (no synthetic `.thm` proofs needed).
- **Zero-Axiom Native Mathlib4 Theorem Package (`GeoLib.Mathlib.Theorems`)**: `instance : EuclidGeomAxioms (EuclideanSpace ℝ (Fin 2))` is fully proved without `sorry` or custom axioms using Mathlib4's convex-analysis and sphere libraries (`#print axioms GeoLib.Mathlib.euclidGeomAxioms_E2_consistent` uses only Lean's three standard axioms), and all **183** proved synthetic theorems are exported with **zero `GeoLib.*` wrappers** into `GeoLib.Mathlib.Theorems`.

---

## Open-Source vs. Private API Scope

OMathGeo follows a clear open-core boundary so that **every mathematical claim is 100% open and locally kernel-verifiable**, while MathCrowd's compilation and interactive rendering engines remain proprietary services:

| Component | Availability | Details |
|---|---|---|
| DSL spec & parser (`lib/dsl/`), theorem library & i18n (`lib/theorems/`), text/proof-tree renderers (`lib/viz/text.py`, `lib/viz/flow_tree.py`) | **Open-Source** | Included in this repository under AGPL-3.0 (tooling) / CC BY-NC-SA 4.0 (theorem corpora & i18n) |
| Lean 4 library (`lean/GeoLib/**`), Blueprint frontend (`blueprint/web/`), public benchmark (`benchmark/**`) | **Open-Source** | `lean/` is **Apache-2.0** (Mathlib4-compatible, locally verifiable via `cd lean && lake build`), `benchmark/` is **CC BY 4.0**, `blueprint/web/` is **AGPL-3.0** |
| **DSL → Lean 4 compiler & Mathlib4 exporter** (`lib/lean_export/`, `scripts/export_mathlib_theorems.py`) | **Closed-Source (Private API)** | Not published in this repo; accessed via the Hosted Verify API (`POST https://geo.omath.fun/api/verify`). Acts strictly as an untrusted elaborator — every generated Lean proof is verified independently by the open-source Lean 4 kernel |
| **Interactive geometry visualization engine** (dynamic figure generation, interactive Math DSL canvas & algebraic-derivation visualization) | **Closed-Source (Private API / Service)** | Not published in this repo; served via MathCrowd's private hosted visualization service/API (`omath.fun` / `mathcrowd.cn`) and embedded by the open-source Blueprint frontend |

---

## Repository Structure

```text
OMathGeo/
├── lib/
│   ├── dsl/              # Controlled Euclidean geometry proof DSL & parser
│   ├── theorems/         # 429 active .thm entries (183 proved, 21 axioms, 136 defs, 41 Mathlib4 primitives, 48 open; +1 archived in deferred/ = 430 nodes) + i18n/{en,zh}
│   └── viz/              # Two-column proof & proof-tree renderers (text.py, flow_tree.py; interactive figure viz via private API)
├── lean/
│   └── GeoLib/           # Synthetic proofs (GeoLib.Proofs) & native Mathlib4 theorem package (GeoLib.Mathlib.Theorems)
├── benchmark/            # Public Track A/B Autoformalization Benchmark & upstream signature catalog
├── blueprint/            # Open-source Blueprint web app (geo.omath.fun) & 3-track tasks.yaml (49 open theorems)
├── omathgeo_mcp/         # Lightweight public stdio MCP server (offline DSL/rule lookup + hosted API bridge)
├── skills/               # Public Agent Skills (omathgeo-proof-check: transcribe -> submit API -> interpret)
├── scripts/              # i18n check, DSL doc gen, axiom audit, Blueprint data & LLM runner
├── docs/
│   ├── DSL.md            # Complete .thm syntax, 60 predicates, 43 constructions & 23 built-in rules
│   └── AXIOMS.md         # Auto-generated Lean 4 EuclidGeomAxioms footprint audit
└── CONTRIBUTING.md       # Guide for Blueprint Track 0, Track 1 & Proof Optimization
```

---

## Use OMathGeo in Your Lean 4 Project

All **183** proved theorems are exported as a standalone, zero-custom-axiom Mathlib4 package (`GeoLib.Mathlib.Theorems` on `EuclideanSpace ℝ (Fin 2)` — strictly Lean's 3 standard axioms, zero `sorry`). Match your project's `lean-toolchain` to [`lean/lean-toolchain`](lean/lean-toolchain) (`v4.19.0`) and add `GeoLib` as a Lake dependency:

**Option A — `lakefile.lean`:**
```lean
require GeoLib from git
  "https://github.com/mathedu4all/omath-geo.git" @ "main" / "lean"
```

**Option B — `lakefile.toml`:**
```toml
[[require]]
name = "GeoLib"
git = "https://github.com/mathedu4all/omath-geo.git"
rev = "main"
subDir = "lean"
```

Then fetch dependencies and import theorems directly:
```bash
lake update GeoLib && lake exe cache get && lake build
```

```lean
import GeoLib.Mathlib.Theorems

open GeoLib.Mathlib.Theorems

#check @pythagorean_theorem
#print axioms pythagorean_theorem
-- 'GeoLib.Mathlib.Theorems.pythagorean_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

> Want abstract synthetic proofs parameterized by `[EuclidGeomAxioms Pt]` instead of `EuclideanSpace ℝ (Fin 2)`? Import `GeoLib.Proofs` directly.

---

## Quick Verification (< 5 minutes)

### Prerequisites
- Python 3.12+ (`pip install pyyaml sympy`)
- Lean 4 via [`elan`](https://github.com/leanprover/elan) (toolchain pinned in `lean/lean-toolchain`)

### Run Full Local Check

```bash
# 1. Verify bilingual i18n coverage
python3 scripts/check_i18n.py

# 2. Render two-column & proof-tree structures for all proved theorems (EN & ZH)
python3 -c "from lib.theorems import load; from lib.viz.flow_tree import build_flow; lib = load(); proved = [t.id for t in lib.values() if t.proof]; assert all(build_flow(tid, lib, locale='en') and build_flow(tid, lib, locale='zh') for tid in proved); print(f'OK: {len(proved)} bilingual proofs')"

# 3. Verify docs/DSL.md and docs/AXIOMS.md freshness
python3 scripts/gen_dsl_doc.py --check
python3 scripts/audit_axioms.py --check

# 4. Independently verify all Lean 4 proofs (including OpenProblems.lean) & run `#print axioms` on every exported theorem
cd lean && lake exe cache get && lake build
cd .. && python3 scripts/check_lean_axioms.py
```

---

## OMathGeo Autoformalization Benchmark

The public benchmark in [`benchmark/public.jsonl`](benchmark/public.jsonl) evaluates step-level autoformalization (**132 Lean-verified theorems**: 43 Easy, 29 Medium, 60 Hard) across **Track A** (bilingual EN/ZH proof-outline formalization with folded `implicit` steps) and **Track B** (outline-free end-to-end proving), paired with the full 315-entry upstream catalog ([`benchmark/catalog.jsonl`](benchmark/catalog.jsonl)).

| Setting (`DeepSeek-V4.1-Flash`, 132 items) | Turn-1 | Turn-2 | Turn-3 | Easy | Medium | Hard |
|---|---:|---:|---:|---:|---:|---:|
| Track A (EN) — Proof-Outline Formalization | 19.7% | 24.2% | **28.0%** | 53.5% | 27.6% | 10.0% |
| Track A (ZH) — Proof-Outline Formalization | 16.7% | 24.2% | **29.5%** | 53.5% | 31.0% | 11.7% |
| Track B (EN) — End-to-End Proving | 9.8% | 12.9% | **16.7%** | 39.5% | 10.3% | 3.3% |

```bash
# Preview prompt format and token budget without calling any API
python3 scripts/run_benchmark_llm.py --dataset benchmark/public.jsonl --track A --locale en --dry-run

# Generate single-shot predictions with any OpenAI-compatible API endpoint (works 100% in this public repo)
export OPENAI_API_KEY=...
python3 scripts/run_benchmark_llm.py \
  --dataset benchmark/public.jsonl --split test_public \
  --track A --locale en --model deepseek-chat \
  --base-url https://api.deepseek.com/v1 --temperature 0.0 --max-turns 1 \
  --out results/preds.jsonl
```

> **Note on Scoring & Multi-Turn Feedback:** `run_benchmark_llm.py --max-turns 1` generates candidate `.thm` predictions locally without `lib/lean_export/`. Passing `--remote` (or `--max-turns > 1`) calls the Hosted Verify API (`https://geo.omath.fun/api/verify`) with local `allowed_rules` DAG checks. Note that the free tier is limited to **50 compilations/day per IP (10/min burst)** — use `--limit 10 --concurrency 1` for free-tier smoke tests, or set `OMATH_GEO_API_KEY` / contact `omathfun@gmail.com` for full 132-theorem multi-turn evaluations.

---

## Contributing (Blueprint Tracks & AI-Agent Quickstart)

> **Beginner / AI-Agent Friendly (WorkBuddy, Claude Code, Cursor, Codex):**
> Clone this repo, open your AI coding agent, and point it to [`AGENTS.md`](AGENTS.md) (`CLAUDE.md`). Start with **Track 0** (6 beginner-friendly core textbook trapezoid theorems) or pick a Track 1 theorem, write `.thm` + `i18n/{en,zh}`, validate syntax locally via `scripts/check_thm.py`, compile via the Hosted Verify API (**free for individual contributors & sponsors**), and independently type-check the returned Lean 4 proof in your local `lake env lean` kernel!

We welcome contributions across three open tracks on <https://geo.omath.fun/tracks>:

0. **Track 0 — Beginner Starter: Core Textbook Trapezoids (6 theorems, Good First PR)**: Short, familiar middle-school trapezoid theorems with locked formal statements — ideal for your very first `.thm` + Lean 4 PR.
1. **Track 1 — Formalize Classical & Olympiad Theorems (`.thm` + `i18n`, Zero Lean Barrier)**: Pick an open theorem, write a readable synthetic proof in `.thm`, run `python3 scripts/check_thm.py <id> [--remote --lean]`, and open a PR.
2. **Proof Optimization — Improve an Existing Proof (`--diff-metrics`, Single-DAG Policy)**: Every theorem keeps one canonical proof in the DAG. Optimize any proved `.thm` against 6 Wolfram-inspired metamathematical metrics (Axiom Footprint / Neutral Geometry, Implicit Deps, Causal Depth, Past Light Cone, DAG Total Steps, and Aux/Step Count) and verify Pareto dominance locally with `python3 scripts/check_thm.py <id> --diff-metrics`.

> **Completed Zero-Axiom Foundations (100% Local `lake build`):** `BuiltinHelpers` has been eliminated (**180** helpers proved from `[CoreAxioms Pt]` in `lean/GeoLib/Builtins.lean`), `CoreAxioms (ℝ × ℝ)` is kernel-verified in `lean/GeoLib/Model/R2.lean`, and all **41** diagrammatic/order `implicit` primitives + **183** theorems are proved with zero custom axioms on Mathlib4 `EuclideanSpace ℝ (Fin 2)` (`GeoLib.Mathlib.Theorems`).

See [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`AGENTS.md`](AGENTS.md) for step-by-step instructions.

---

## References

- **Euclid**, *Elements* (Books I–VI) — canonical synthetic theorem lineage (`euclid=*` in `ref:`).
- **Robin Hartshorne**, *Geometry: Euclid and Beyond* (Springer, 2000) — Hilbert-style incidence, order, and plane-separation foundations (`hartshorne=*` in `ref:`).
- **Ron Larson & Laurie Boswell**, *Geometry* (Chapters 1–11) — high-school plane geometry curriculum scope (`basic.set`).
- **I. E. Leonard, J. E. Lewis, A. C. F. Liu & G. W. Tokarsky**, *Classical Geometry: Euclidean, Transformational, Inversive, and Projective* (Wiley, 2014) — rigorous synthetic proofs and classical extensions (`classical.set`).

---

## Technical Report & Citation

- **Paper (PDF)**: [`docs/paper/omathgeo_arxiv.pdf`](docs/paper/omathgeo_arxiv.pdf) *(arXiv `cs.AI` / `cs.LO` preprint pending endorsement — if you are an eligible arXiv author and find this work useful, reaching out at `omathfun@gmail.com` is warmly appreciated!)*

```bibtex
@misc{bao2026omathgeo,
  title  = {OMathGeo: Formalizing Textbook Euclidean Geometry in Lean 4 for Axiom-DAG Exploration, Step-Level Proof Diagnostics, and Autoformalization},
  author = {Charles Bao and {MathCrowd Team}},
  year   = {2026},
  url    = {https://github.com/mathedu4all/omath-geo}
}
```

---

## Sponsorship & Compute Grants

OMathGeo is open-source and permanently free for academic research, teaching, and individual contributors. We welcome **research compute / LLM API grants**, **institutional funding**, and **corporate sponsorships** to help sustain:
- Free Hosted Verify API & Lean 4 sandbox access for individual contributors;
- Multi-model evaluations on the public and held-out OMathGeo Autoformalization Benchmark;
- Expanding classical and Olympiad Euclidean geometry theorem coverage.

To sponsor OMathGeo or discuss compute/research partnerships, please reach out to **omathfun@gmail.com**.

---

## License

- **Lean 4 Formalization Library** (`lean/**`, including `GeoLib.Proofs`, `GeoLib.Model.R2`, `GeoLib.Mathlib`, `GeoLib.Mathlib.Theorems`, `GeoLib.OpenProblems`): [Apache-2.0](LICENSE-APACHE) (also in [`lean/LICENSE`](lean/LICENSE)) — fully compatible with Lean 4 and Mathlib4 for unrestricted downstream `import` and upstreaming.
- **Python Tooling & Blueprint Web App** (`lib/`, `scripts/`, `blueprint/web/`): [GNU AGPL-3.0](LICENSE)
- **Autoformalization Benchmark Datasets** (`benchmark/**`): [CC BY 4.0](LICENSE-BENCHMARK) — permits academic and commercial AI-lab evaluation with attribution.
- **Theorem Library, Bilingual i18n & Blueprint Tasks** (`lib/theorems/`, `blueprint/tasks.yaml`): [CC BY-NC-SA 4.0](LICENSE-DATA)
- **Closed-Source Hosted Services**: The DSL → Lean 4 compiler (including Mathlib4 export tooling) and the interactive geometry visualization / figure rendering engine are proprietary to MathCrowd, are not included in this repository, and are accessed via private hosted APIs/services.
- **CLA & Hosted Verify API Boundary**: Active repository contributions (Pull Requests and Issue patches) are governed by the dual-licensing CLA in [`CONTRIBUTING.md`](CONTRIBUTING.md). Calling the Hosted Verify API (`POST /api/verify`) for local debugging or Benchmark scoring of LLM outputs is **explicitly excluded from the CLA** — payloads are compiled in memory and are not stored for training or redistribution.
- **Commercial API & Peer Integration**: Academic research and benchmark evaluation are free. Commercial peers wishing to build their own diagnostic or scoring systems on top of the `.thm` DSL and theorem catalog in production can **purchase a commercial MathCrowd API plan** (which includes runtime commercial permission to use the `.thm` DSL and theorem catalog via our hosted APIs; offline redistribution of `lib/theorems/` or commercial hosting of `AGPL-3.0` components requires a separate commercial source license). Contact `omathfun@gmail.com` for details.

Textbook references (Euclid's *Elements*, Hartshorne *Geometry: Euclid and Beyond*, Larson *Geometry*, Leonard et al. *Classical Geometry*) are cited by canonical theorem number only; all formal statements, proofs, and translations in this repository are original works.
