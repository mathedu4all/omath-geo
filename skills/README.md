# OMathGeo Agent Skills

Official Agent Skills for OMathGeo, discoverable via the `skills` CLI (`npx skills add mathedu4all/omath-geo`).

| Skill | Purpose | Zero-Clone? |
|---|---|---|
| [`omathgeo-proof-check`](omathgeo-proof-check/SKILL.md) | Transcribe geometry problems & proofs into `.thm` DSL, call `diagnose_proof` / `verify_theorem` via `omathgeo` MCP, and interpret step-level diagnostic verdicts. | ✅ Yes (with `https://geo.omath.fun/mcp`) |

## Quick Install

```bash
npx skills add mathedu4all/omath-geo --skill omathgeo-proof-check
```
