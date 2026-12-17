/-
  GeoLib/Model/R2.lean — Standard Cartesian Plane `ℝ × ℝ` Soundness Model.

  Proves relative consistency of the entire `GeoLib.CoreAxioms` assumption bundle
  (`EuclidGeom`, `CoreStatementAxioms`, `ConstructionAxioms`, `PrimitiveSymmetryAxioms`)
  by constructing an explicit, zero-`sorry`, zero-custom-`axiom` instance on `ℝ × ℝ`,
  using only real analysis (`Real.sqrt`, `Real.arccos`, `Real.sin`, `Real.cos`) and
  never importing `Mathlib.Geometry.*`.

  Isolation guarantee: `GeoLib.lean` (the theorem library layer) NEVER imports
  `GeoLib.Model.*`, so synthetic theorem proofs in `GeoLib.Proofs` remain completely
  independent of coordinates and Mathlib geometry.
-/
import GeoLib.Model.R2.Core
import GeoLib.Model.R2.Angles
import GeoLib.Model.R2.Primitives
import GeoLib.Model.R2.CoreAxioms

namespace GeoLib.Model.R2

/-- Complete `CoreAxioms` instance on the Cartesian plane `ℝ × ℝ`. -/
noncomputable instance instCoreAxiomsR2 : GeoLib.CoreAxioms (ℝ × ℝ) := {}

/-- Consistency witness: `EuclidGeom (ℝ × ℝ)` is inhabited with zero custom axioms. -/
theorem euclidGeom_R2_consistent : Nonempty (GeoLib.EuclidGeom (ℝ × ℝ)) :=
  ⟨inferInstance⟩

/-- Relative consistency of the full `CoreAxioms` bundle (Cat 1 axioms + Cat 2 predicate
    definitions + `ConstructionAxioms` + `PrimitiveSymmetryAxioms`) over `ℝ × ℝ`.
    Because `CoreAxioms (ℝ × ℝ)` is inhabited, no contradiction (`False`) can ever be
    derived from `[EuclidGeom Pt] [CoreAxioms Pt]`. -/
theorem coreAxioms_R2_consistent : Nonempty (GeoLib.CoreAxioms (ℝ × ℝ)) :=
  ⟨inferInstance⟩

end GeoLib.Model.R2
