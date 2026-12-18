#!/usr/bin/env python3
"""Verify Lean 4 `#print axioms` on every exported theorem in GeoLib.

Unlike regex/text-matching scans, this script asks the Lean 4 kernel directly via
`#print axioms` for:
  1. Every theorem in `GeoLib.Mathlib.Theorems` (native Mathlib4 exports)
  2. Every theorem in `GeoLib.Proofs` (compiled synthetic proofs)
  3. `GeoLib.Mathlib.euclidGeomAxioms_E2_consistent` (coordinate/Mathlib4 model consistency)

Exits 0 iff every declaration is confirmed by Lean to depend solely on Lean's three
standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`
and zero custom `axiom` declarations.

Usage:
    python3 scripts/check_lean_axioms.py
    python3 scripts/check_lean_axioms.py --lean-dir path/to/lean
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

_DEPENDS_RE = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")
_NONE_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms\b")


def collect_target_decls(lean_dir: Path) -> tuple[list[str], list[str], list[str]]:
    """Return `(mathlib_theorems, synthetic_proofs, consistency_decls)` fully qualified names."""
    mathlib_file = lean_dir / "GeoLib" / "Mathlib" / "Theorems.lean"
    proofs_file = lean_dir / "GeoLib" / "Proofs.lean"

    if not mathlib_file.exists():
        raise FileNotFoundError(f"Missing {mathlib_file}")
    if not proofs_file.exists():
        raise FileNotFoundError(f"Missing {proofs_file}")

    mathlib_names = re.findall(r"^theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b", mathlib_file.read_text(encoding="utf-8"), re.M)
    proof_names = re.findall(r"^theorem\s+(proof_[A-Za-z0-9_']+)\b", proofs_file.read_text(encoding="utf-8"), re.M)

    mathlib_decls = [f"GeoLib.Mathlib.Theorems.{n}" for n in mathlib_names]
    proof_decls = [f"GeoLib.Proofs.{n}" for n in proof_names]
    consistency_decls = ["GeoLib.Mathlib.euclidGeomAxioms_E2_consistent"]
    return mathlib_decls, proof_decls, consistency_decls


def parse_print_axioms_output(output: str) -> dict[str, set[str]]:
    """Parse Lean 4 `#print axioms` output (including multi-line wrapped lists) into `{decl: axioms}`."""
    found: dict[str, set[str]] = {}
    for m_dep in _DEPENDS_RE.finditer(output):
        decl = m_dep.group(1)
        axioms = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
        found[decl] = axioms
    for m_none in _NONE_RE.finditer(output):
        found[m_none.group(1)] = set()
    return found


def verify_lean_axioms(lean_dir: Path, *, timeout: int = 300) -> tuple[bool, str]:
    """Run `#print axioms` via `lake env lean` across all exported GeoLib theorems."""
    mathlib_decls, proof_decls, consistency_decls = collect_target_decls(lean_dir)
    if not mathlib_decls:
        return False, "No theorems found in GeoLib/Mathlib/Theorems.lean"
    if not proof_decls:
        return False, "No theorems found in GeoLib/Proofs.lean"

    all_decls = consistency_decls + mathlib_decls + proof_decls
    lines = [
        "import GeoLib.Proofs",
        "import GeoLib.Mathlib",
        "import GeoLib.Mathlib.Theorems",
        "",
    ] + [f"#print axioms {d}" for d in all_decls]

    env = dict(os.environ)
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=lean_dir, prefix="_check_axioms_", delete=False, encoding="utf-8"
    ) as tmp:
        tmp.write("\n".join(lines) + "\n")
        tmp_path = Path(tmp.name)

    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except FileNotFoundError:
        return False, "`lake` not found on PATH. Install Lean 4 via elan."
    finally:
        tmp_path.unlink(missing_ok=True)

    combined = f"{proc.stdout}\n{proc.stderr}"
    if proc.returncode != 0:
        return False, f"`lake env lean` failed (exit {proc.returncode}):\n{combined.strip()[:2000]}"

    found = parse_print_axioms_output(combined)
    missing = [d for d in all_decls if d not in found]
    if missing:
        return False, f"Missing `#print axioms` output for {len(missing)} declaration(s): {missing[:10]}"

    violations: list[str] = []
    all_used: set[str] = set()
    for decl in all_decls:
        used = found[decl]
        all_used |= used
        disallowed = sorted(used - ALLOWED_AXIOMS)
        if disallowed:
            violations.append(f"{decl}: {disallowed}")

    if violations:
        preview = "\n  ".join(violations[:15])
        return False, f"Disallowed Lean axioms detected in {len(violations)} declaration(s):\n  {preview}"

    used_str = ", ".join(sorted(all_used)) if all_used else "none"
    summary = (
        f"OK: `#print axioms` verified {len(mathlib_decls)} GeoLib.Mathlib.Theorems, "
        f"{len(proof_decls)} GeoLib.Proofs, and {len(consistency_decls)} consistency theorem "
        f"(total {len(all_decls)}) — strictly standard axioms [{used_str}], 0 custom axioms, 0 sorryAx."
    )
    return True, summary


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify Lean 4 `#print axioms` on all exported GeoLib theorems")
    ap.add_argument("--lean-dir", type=Path, default=ROOT / "lean", help="Path to Lean project directory")
    ap.add_argument("--timeout", type=int, default=300, help="Subprocess timeout in seconds")
    args = ap.parse_args()

    ok, msg = verify_lean_axioms(args.lean_dir, timeout=args.timeout)
    print(msg, file=sys.stdout if ok else sys.stderr)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
