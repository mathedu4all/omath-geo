## Summary
<!-- Briefly describe the theorem formalization, proof optimization, or documentation improvement in this PR. -->

## Track
- [ ] Track 0: Beginner Starter Theorem (`.thm` + `i18n/en` + `i18n/zh`)
- [ ] Track 1: New Classical / Olympiad Theorem (`.thm` + `i18n/en` + `i18n/zh`)
- [ ] Proof Optimization: Pareto Improvement (`--diff-metrics`)
- [ ] Other (docs / benchmark / blueprint / Lean)

## Related Issue
Closes #

## Verification Checklist
- [ ] `python3 scripts/check_thm.py <theorem_id>` passes locally (DSL syntax, DAG, EN/ZH i18n & flow_tree)
- [ ] (If using Hosted Verify API) `python3 scripts/check_thm.py <theorem_id> --remote --lean` passes local Lean 4 kernel check
- [ ] `python3 scripts/check_i18n.py` passes with 0 errors
- [ ] `python3 scripts/audit_axioms.py --check` passes (run `--write` if `lean/` axioms changed)
- [ ] `cd lean && lake build` succeeds with 0 errors and zero `sorry`
- [ ] No verbatim copyrighted textbook text was copied (reference numbers only)
