---
name: omathgeo-proof-check
description: Transcribe natural-language Euclidean geometry problems and proofs into OMathGeo `.thm` DSL and run step-level diagnostics (`diagnose_proof`) or theorem-library Lean 4 elaboration (`verify_theorem`) via `omathgeo-mcp`. Use when grading student/LLM geometry proofs, checking whether a proof has skipped steps or false claims, or contributing a `.thm` theorem PR.
---

# OMathGeo Proof Check & Autoformalization Skill

Use this skill together with the `omathgeo-mcp` server to faithfully transcribe Euclidean geometry problems and proofs into `.thm` DSL, diagnose reasoning errors, or compile theorem PRs to Lean 4.

## Core Principles (Do Not Violate)

1. **Never guess predicate or rule names**: always look them up via `lookup_geometry`, `search_rules`, and `lookup_rules`.
2. **Never silently fix a student or LLM proof when diagnosing**: if the source proof skips a non-trivial lemma, makes a false claim, or assumes a special case (e.g., assuming a general triangle is isosceles), transcribe the source claim **as written** so `diagnose_proof` catches `SUBSTANTIVE_GAP`, `CLAIM_FALSE`, or `SCOPE_NARROWING`.
3. **Never confuse the two remote endpoints**:
   - Use **`diagnose_proof`** (`/api/diagnose`) for checking arbitrary exam/contest/student/LLM proofs (no theorem-library DAG restriction).
   - Use **`verify_theorem`** (`/api/verify`) for theorem-library contributions (strict topological DAG + deterministic Lean 4 elaboration).

## 4-Step Workflow

### Step 1: Transcribe the Problem Statement Faithfully
- Read `docs/DSL.md` or call `lookup_geometry` to verify predicate and construction signatures (e.g., `midp(M, A, B)`, `point M : midpoint(A, B)`, `ncoll(A, B, C)`, `eqangle(∠A:B:C, ∠A:C:B)`).
- Preserve all givens, non-degeneracy conditions, and exact conclusion (`prove:` / `conclude:`).
- Do **not** invent unstated assumptions or turn free objects into degenerate special cases.

### Step 2: Transcribe the Proof Step-by-Step
- Call `search_rules` (supports `topic:`, `kind:`, `prem:`, `concl:`) or `lookup_rules` to find exact theorem/axiom/definition IDs.
- Map each reasoning step to:
  ```text
  step s1 : <claim> by <rule_id> [<premise_ids>]
  ```
- If the source omits an elementary diagrammatic order/position check (`between`, `ncoll`, `sameSide`, etc.), do **not** invent a fake rule—either omit it (let `diagnose_proof` check whether it is `VERIFIED_MODULO_IMPLICIT`) or mark it clearly.
- If the source makes a mathematical jump or false statement, preserve it faithfully rather than repairing it.

### Step 3: Offline Pre-Check + Remote Diagnosis / Verification
1. Run `check_dsl_syntax` locally to catch typos, unregistered predicates, or unknown rule IDs in milliseconds.
2. Choose the appropriate remote tool:
   - **Grading / Checking an arbitrary proof**: call `diagnose_proof` (`thm` or `problem_dsl + proof_dsl` or structured `problem_dsl + steps`). Inspect per-step verdicts:
     - `VERIFIED_EXPLICIT`: valid and explicitly justified.
     - `VERIFIED_MODULO_IMPLICIT`: valid modulo verified diagrammatic `implicit` side-conditions.
     - `SUBSTANTIVE_GAP`: missing lemma, missing rule premise, or invalid algebraic jump.
     - `CLAIM_FALSE`: counterexample found by multi-instance probing (`l1_pass_count < l1_total`).
     - `SCOPE_NARROWING`: illegally specialized a general configuration.
   - **Contributing a Theorem PR (Track 0 / Track 1 / Proof Golf)**: call `verify_theorem`.
     - If `ok: false`, read `line`, `step_id`, `missing_premises`, `candidate_rules`, and `hint` to repair in 1–3 turns.
     - If `ok: true`, save the returned `lean_code` and run `lake env lean` locally inside `lean/` to independently verify it in the Lean 4 kernel.

### Step 4: Report Clearly
- For proof diagnosis: summarize `suggested_grade` (`Correct` / `Almost` / `Partial` / `Incorrect`), cite the exact failing `step_id` and `line`, and explain the concrete counterexample or missing premise from `detail` / `fix_hint`.
- For theorem PRs: report `steps_exported`, `lake env lean` pass status, and `python3 scripts/check_thm.py <id>` status.
