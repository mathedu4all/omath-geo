import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# GeoLib.Basic — Abstract Euclidean Geometry Axiom Class

Trusted base:
- Imports only real numbers and trigonometry; **never imports `Mathlib.Geometry.*`**,
  ensuring the synthetic textbook dependency DAG cannot be bypassed.
- Declares 5 geometric object sorts (points `P`, `Line`, `Ray`, `Circle`, `Transform`),
  total metric functions, and primitive predicates; non-degeneracy domains are supplied
  explicitly by the exporter from `Theorem.wfd` and theorem premises.
- A coordinate model `instance : CoreAxioms (ℝ × ℝ)` is proved in `GeoLib/Model/R2.lean`,
  and a zero-custom-axiom Mathlib4 bridge `instance : EuclidGeomAxioms (EuclideanSpace ℝ (Fin 2))`
  is proved in `GeoLib/Mathlib/`.
-/

namespace GeoLib

/-- Convert degrees (`[0, 180]`) to radians. DSL `sin/cos/tan` take degree arguments. -/
noncomputable def degToRad (d : ℝ) : ℝ := d * Real.pi / 180

/-- Sine of an angle in degrees. -/
noncomputable def sinDeg (d : ℝ) : ℝ := Real.sin (degToRad d)

/-- Cosine of an angle in degrees. -/
noncomputable def cosDeg (d : ℝ) : ℝ := Real.cos (degToRad d)

/-- Tangent of an angle in degrees. -/
noncomputable def tanDeg (d : ℝ) : ℝ := Real.tan (degToRad d)

/-- Abstract plane Euclidean geometry structure. -/
class EuclidGeom (P : Type) where
  -- Remaining 4 geometric object sorts (points are the parameter `P`)
  Line : Type
  Ray : Type
  Circle : Type
  Transform : Type

  -- Carriers and inline constructors
  -- In the `ℝ²` model, `Line := Option AffineLine`: `lineOf A B` is valid (`some`) iff `A ≠ B`
  -- and degenerate (`none`) when `A = B`. All line predicates are `False` on invalid lines
  -- except `sameSide_inclusive _ _ none = True` (so `¬ sameSide_inclusive _ _ (lineOf P P)` is `False`).
  lineOf : P → P → Line
  rayOf : P → P → Ray
  rayToLine : Ray → Line
  validLineP : Line → Prop

  -- Total metric functions (`angMeasure` takes values in `[0, 180]` when `A ≠ B ∧ B ≠ C`,
  -- and `-1` on degenerate triples `A = B ∨ B = C` in the `ℝ²` model; other degenerate values
  -- are excluded by `eqangle` domain guards / theorem premises / `wfd`)
  segLen : P → P → ℝ
  angMeasure : P → P → P → ℝ
  dangMeasure : P → P → P → ℝ
  arcMeasure : Circle → P → P → ℝ
  triArea : P → P → P → ℝ
  quadArea : P → P → P → P → ℝ
  ptLineDist : P → Line → ℝ
  dlen : P → P → P → P → ℝ
  segRatio : P → P → P → P → ℝ
  circleArea : Circle → ℝ
  circumference : Circle → ℝ

  -- Primitive geometric relations
  betweenP : P → P → P → Prop
  ccwP : P → P → P → Prop
  collP : P → P → P → Prop
  outP : P → P → P → Prop
  onLineP : P → Line → Prop
  onRayP : P → Ray → Prop
  onCircleP : P → Circle → Prop
  inCircleP : P → Circle → Prop
  outCircleP : P → Circle → Prop
  isCentreP : P → Circle → Prop
  sameCircleP : Circle → Circle → Prop
  congCircleP : Circle → Circle → Prop
  simCircleP : Circle → Circle → Prop
  paraP : Line → Line → Prop
  paraStrictP : Line → Line → Prop
  perpP : Line → Line → Prop
  sameSideP : P → P → Line → Prop
  sameSideInclusiveP : P → P → Line → Prop
  osP : P → P → P → P → Prop
  tsP : P → P → P → P → Prop
  tangentP : Line → Circle → P → Prop
  interiorP : P → P → P → P → Prop
  exteriorP : P → P → P → P → Prop
  exteriorInclusiveP : P → P → P → P → Prop
  cyclicOrderedP : P → P → P → P → Prop
  midpP : P → P → P → Prop
  congtriP : P → P → P → P → P → P → Prop
  simtriP : P → P → P → P → P → P → Prop
  isPerpBisectorP : Line → P → P → Prop
  isAngleBisectorP : Line → P → P → P → Prop
  isAngleBisectorRayP : Ray → P → P → P → Prop
  reflectionP : P → P → Line → Prop
  alternateInteriorP : P → P → P → P → P → P → Line → Prop
  correspondingP : P → P → P → P → P → P → Line → Prop
  sameSideInteriorP : P → P → P → P → P → P → Line → Prop
  adjacentSupplementaryP : P → P → P → P → P → P → Prop
  simpleQuadP : P → P → P → P → Prop
  convexQuadP : P → P → P → P → Prop
  parallelogramP : P → P → P → P → Prop
  rectangleP : P → P → P → P → Prop
  rhombusP : P → P → P → P → Prop
  squareP : P → P → P → P → Prop
  trapezoidP : P → P → P → P → Prop

  -- Geometric transformation primitives
  isometryP : Transform → Prop
  orientationPreservingP : Transform → Prop
  orientationReversingP : Transform → Prop
  pointImageP : P → Transform → P → Prop
  lineImageP : Line → Transform → Line → Prop
  circleImageP : Circle → Transform → Circle → Prop
  reflectionTransformP : Transform → Line → Prop
  rotationAboutP : Transform → P → Prop
  translationTransformP : Transform → Prop
  radiusHomothetyP : Transform → P → P → P → Prop
  compositionOfP : Transform → Transform → Transform → Prop
  inverseOfP : Transform → Transform → Prop

end GeoLib
