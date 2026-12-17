import GeoLib.Basic

/-!
# GeoLib.Predicates — Lean 4 Encoding of All 60 DSL Predicates

One-to-one correspondence with `PREDICATES` in `lib/dsl/predicates.py`.
Together with `lib/lean_export/statement.py`, this file forms the trusted statement base.
-/

namespace GeoLib

section Predicates

variable {P : Type} [EuclidGeom P]

-- ── 1. Points, Position & Order (13) ─────────────────────────────────────────

/-- 1. `same_point(A, B)`: two points coincide. -/
def same_point (A B : P) : Prop := A = B

/-- 2. `coll(A, B, C)`: three points are collinear (default `duplicates=allow`). -/
def coll (A B C : P) : Prop := EuclidGeom.collP A B C

/-- `coll[duplicates=exclude]`: three pairwise-distinct collinear points. -/
def coll_strict (A B C : P) : Prop :=
  EuclidGeom.collP A B C ∧ A ≠ B ∧ B ≠ C ∧ A ≠ C

/-- 3. `ncoll(A, B, C)`: three points are non-collinear. -/
def ncoll (A B C : P) : Prop := ¬ EuclidGeom.collP A B C

/-- 4. `between(A, B, C)`: point `B` lies strictly between `A` and `C` (default `endpoints=exclude`). -/
def between (A B C : P) : Prop := EuclidGeom.betweenP A B C

/-- `between[endpoints=allow]`: non-strict betweenness (`B = A` or `B = C` allowed). -/
def between_inclusive (A B C : P) : Prop :=
  EuclidGeom.betweenP A B C ∨ B = A ∨ B = C

/-- 5. `out(A, B, C)`: points `B` and `C` lie on the same ray from `A`. -/
def out (A B C : P) : Prop := EuclidGeom.outP A B C

/-- 6. `ccw(A, B, C)`: oriented triple `(A, B, C)` is counterclockwise. -/
def ccw (A B C : P) : Prop := EuclidGeom.ccwP A B C

/-- 7. `onLine(A, L)`: point `A` lies on line `L`. -/
def onLine (A : P) (L : EuclidGeom.Line P) : Prop := EuclidGeom.onLineP A L

/-- Non-degeneracy predicate for lines (`validLine (lineOf A B) ↔ A ≠ B` in the `ℝ²` model). -/
def validLine (L : EuclidGeom.Line P) : Prop := EuclidGeom.validLineP L

/-- 8. `onRay(A, R)`: point `A` lies on ray `R`. -/
def onRay (A : P) (R : EuclidGeom.Ray P) : Prop := EuclidGeom.onRayP A R

/-- 9. `sameSide(A, B, L)`: `A` and `B` lie strictly on the same side of line `L` (default `boundary=exclude`). -/
def sameSide (A B : P) (L : EuclidGeom.Line P) : Prop := EuclidGeom.sameSideP A B L

/-- `sameSide[boundary=include]`: closed half-plane same side (points may lie on `L`). -/
def sameSide_inclusive (A B : P) (L : EuclidGeom.Line P) : Prop :=
  EuclidGeom.sameSideInclusiveP A B L

/-- 10. `os(A, B, C, D)`: `C` and `D` lie on the same side of line `AB` (GeoCoq `OS` convention). -/
def os (A B C D : P) : Prop := EuclidGeom.osP A B C D

/-- 11. `ts(A, B, C, D)`: `C` and `D` lie on opposite sides of line `AB` (GeoCoq `TS` convention). -/
def ts (A B C D : P) : Prop := EuclidGeom.tsP A B C D

/-- 12. `interior(P, ∠A:B:C)`: point lies in the interior of angle `∠ABC`. -/
def interior (X A B C : P) : Prop := EuclidGeom.interiorP X A B C

/-- 13. `exterior(P, ∠A:B:C)`: point lies strictly outside angle `∠ABC` (default `boundary=exclude`). -/
def exterior (X A B C : P) : Prop := EuclidGeom.exteriorP X A B C

/-- `exterior[boundary=include]`: closed exterior of angle `∠ABC` (sides included). -/
def exterior_inclusive (X A B C : P) : Prop := EuclidGeom.exteriorInclusiveP X A B C

-- ── 2. Segments, Angles, Ratios & Comparisons (7) ────────────────────────────

/-- 14. `midp(M, A, B)`: `M` is the midpoint of segment `AB` (default `degenerate=allow`). -/
def midp (M A B : P) : Prop := EuclidGeom.midpP M A B

/-- `midp[degenerate=exclude]`: non-degenerate midpoint (`A ≠ B`). -/
def midp_strict (M A B : P) : Prop := EuclidGeom.midpP M A B ∧ A ≠ B

/-- 15. `cong(A-B, C-D)`: segments `AB` and `CD` have equal length. -/
def cong (A B C D : P) : Prop := EuclidGeom.segLen A B = EuclidGeom.segLen C D

/-- 16. `eqangle(∠A:B:C, ∠D:E:F)`: both angles are well-defined (non-zero arms) and have equal measure. -/
def eqangle (A B C D E F : P) : Prop :=
  A ≠ B ∧ B ≠ C ∧ D ≠ E ∧ E ≠ F ∧
    EuclidGeom.angMeasure A B C = EuclidGeom.angMeasure D E F

theorem eqangle.symm {A B C D E F : P} (h : eqangle A B C D E F) : eqangle D E F A B C :=
  ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩

theorem eqangle.trans {A B C D E F G H I : P}
    (h1 : eqangle A B C D E F) (h2 : eqangle D E F G H I) : eqangle A B C G H I :=
  ⟨h1.1, h1.2.1, h2.2.2.1, h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩

/-- 17. `eqratio(A-B, C-D, E-F, G-H)`: proportional segments `|AB|·|GH| = |CD|·|EF|`. -/
def eqratio (A B C D E F G H : P) : Prop :=
  EuclidGeom.segLen A B * EuclidGeom.segLen G H =
    EuclidGeom.segLen C D * EuclidGeom.segLen E F

/-- 18. `gt(x, y)`: strictly greater than. -/
def gt (x y : ℝ) : Prop := x > y

/-- 19. `ge(x, y)`: greater than or equal to. -/
def ge (x y : ℝ) : Prop := x ≥ y

/-- 20. `reflection(A, B, L)`: `A` and `B` are reflections across line `L`. -/
def reflection (A B : P) (L : EuclidGeom.Line P) : Prop := EuclidGeom.reflectionP A B L

-- ── 3. Line Relations & Special Lines (8) ────────────────────────────────────

/-- 21. `para(L1, L2)`: generalized parallel (parallel or coincident, default `mode=general`). -/
def para (L1 L2 : EuclidGeom.Line P) : Prop := EuclidGeom.paraP L1 L2

/-- `para[mode=strict]`: strictly parallel (parallel and non-coincident). -/
def para_strict (L1 L2 : EuclidGeom.Line P) : Prop := EuclidGeom.paraStrictP L1 L2

/-- 22. `perp(L1, L2)`: two lines are perpendicular. -/
def perp (L1 L2 : EuclidGeom.Line P) : Prop := EuclidGeom.perpP L1 L2

/-- 23. `isPerpBisector(L, A, B)`: `L` is the perpendicular bisector of segment `AB`. -/
def isPerpBisector (L : EuclidGeom.Line P) (A B : P) : Prop :=
  EuclidGeom.isPerpBisectorP L A B

/-- 24. `isAngleBisector(L, ∠A:B:C)`: `L` is the internal angle bisector line of `∠ABC`. -/
def isAngleBisector (L : EuclidGeom.Line P) (A B C : P) : Prop :=
  EuclidGeom.isAngleBisectorP L A B C

/-- Directed internal angle bisector ray of `∠ABC` (originating at `B` into the interior of `∠ABC`). -/
def isAngleBisectorRay (R : EuclidGeom.Ray P) (A B C : P) : Prop :=
  EuclidGeom.isAngleBisectorRayP R A B C

/-- 25. `alternate_interior(∠1, ∠2, L)`: alternate interior angles. -/
def alternate_interior (A1 B1 C1 A2 B2 C2 : P) (L : EuclidGeom.Line P) : Prop :=
  EuclidGeom.alternateInteriorP A1 B1 C1 A2 B2 C2 L

/-- 26. `corresponding(∠1, ∠2, L)`: corresponding angles. -/
def corresponding (A1 B1 C1 A2 B2 C2 : P) (L : EuclidGeom.Line P) : Prop :=
  EuclidGeom.correspondingP A1 B1 C1 A2 B2 C2 L

/-- 27. `same_side_interior(∠1, ∠2, L)`: same-side (consecutive) interior angles. -/
def same_side_interior (A1 B1 C1 A2 B2 C2 : P) (L : EuclidGeom.Line P) : Prop :=
  EuclidGeom.sameSideInteriorP A1 B1 C1 A2 B2 C2 L

/-- 28. `adjacent_supplementary(∠1, ∠2)`: adjacent supplementary angles (linear pair). -/
def adjacent_supplementary (A1 B1 C1 A2 B2 C2 : P) : Prop :=
  EuclidGeom.adjacentSupplementaryP A1 B1 C1 A2 B2 C2

-- ── 4. Triangles & Quadrilaterals (9) ────────────────────────────────────────

/-- 29. `congtri(A:B:C, D:E:F)`: congruent triangles. -/
def congtri (A B C D E F : P) : Prop := EuclidGeom.congtriP A B C D E F

/-- 30. `simtri(A:B:C, D:E:F)`: similar triangles. -/
def simtri (A B C D E F : P) : Prop := EuclidGeom.simtriP A B C D E F

/-- 31. `simple_quad(A, B, C, D)`: simple quadrilateral. -/
def simple_quad (A B C D : P) : Prop := EuclidGeom.simpleQuadP A B C D

/-- 32. `convex_quad(A, B, C, D)`: convex quadrilateral. -/
def convex_quad (A B C D : P) : Prop := EuclidGeom.convexQuadP A B C D

/-- 33. `parallelogram(A, B, C, D)`: parallelogram. -/
def parallelogram (A B C D : P) : Prop := EuclidGeom.parallelogramP A B C D

/-- 34. `rectangle(A, B, C, D)`: rectangle. -/
def rectangle (A B C D : P) : Prop := EuclidGeom.rectangleP A B C D

/-- 35. `rhombus(A, B, C, D)`: rhombus. -/
def rhombus (A B C D : P) : Prop := EuclidGeom.rhombusP A B C D

/-- 36. `square(A, B, C, D)`: square. -/
def square (A B C D : P) : Prop := EuclidGeom.squareP A B C D

/-- 37. `trapezoid(A, B, C, D)`: trapezoid. -/
def trapezoid (A B C D : P) : Prop := EuclidGeom.trapezoidP A B C D

-- ── 5. Circles (11) ──────────────────────────────────────────────────────────

/-- 38. `onCircle(A, W)`: point lies on circle `W`. -/
def onCircle (A : P) (W : EuclidGeom.Circle P) : Prop := EuclidGeom.onCircleP A W

/-- 39. `inCircle(A, W)`: point lies strictly inside circle `W`. -/
def inCircle (A : P) (W : EuclidGeom.Circle P) : Prop := EuclidGeom.inCircleP A W

/-- 40. `outCircle(A, W)`: point lies strictly outside circle `W`. -/
def outCircle (A : P) (W : EuclidGeom.Circle P) : Prop := EuclidGeom.outCircleP A W

/-- 41. `isCentre(O, W)`: `O` is the center of circle `W`. -/
def isCentre (O : P) (W : EuclidGeom.Circle P) : Prop := EuclidGeom.isCentreP O W

/-- 42. `sameCircle(W1, W2)`: two circles coincide. -/
def sameCircle (W1 W2 : EuclidGeom.Circle P) : Prop := EuclidGeom.sameCircleP W1 W2

/-- 43. `congCircle(W1, W2)`: congruent circles. -/
def congCircle (W1 W2 : EuclidGeom.Circle P) : Prop := EuclidGeom.congCircleP W1 W2

/-- 44. `simCircle(W1, W2)`: similar circles. -/
def simCircle (W1 W2 : EuclidGeom.Circle P) : Prop := EuclidGeom.simCircleP W1 W2

/-- 45. `tangent(L, W, T)`: line `L` is tangent to circle `W` at point `T`. -/
def tangent (L : EuclidGeom.Line P) (W : EuclidGeom.Circle P) (T : P) : Prop :=
  EuclidGeom.tangentP L W T

/-- 46. `circumcircleOf(W, A, B, C)`: `W` is the circumcircle of `△ABC`. -/
def circumcircleOf (W : EuclidGeom.Circle P) (A B C : P) : Prop :=
  ncoll A B C ∧ onCircle A W ∧ onCircle B W ∧ onCircle C W

/-- 47. `isCircumcenter(O, A, B, C)`: `O` is the circumcenter of `△ABC`. -/
def isCircumcenter (O A B C : P) : Prop :=
  ncoll A B C ∧
    EuclidGeom.segLen O A = EuclidGeom.segLen O B ∧
    EuclidGeom.segLen O B = EuclidGeom.segLen O C

/-- 48. `cyclic(A, B, C, D)`: four concyclic points (unordered, default `order=set`). -/
def cyclic (A B C D : P) : Prop :=
  ∃ W : EuclidGeom.Circle P,
    onCircle A W ∧ onCircle B W ∧ onCircle C W ∧ onCircle D W

/-- `cyclic[order=boundary]`: four concyclic points in cyclic boundary order. -/
def cyclic_ordered (A B C D : P) : Prop := EuclidGeom.cyclicOrderedP A B C D

-- ── 6. Geometric Transformations (12) ────────────────────────────────────────

/-- 49. `isometry(T)`: `T` is an isometry (rigid motion). -/
def isometry (T : EuclidGeom.Transform P) : Prop := EuclidGeom.isometryP T

/-- 50. `orientationPreserving(T)`: `T` preserves orientation. -/
def orientationPreserving (T : EuclidGeom.Transform P) : Prop :=
  EuclidGeom.orientationPreservingP T

/-- 51. `orientationReversing(T)`: `T` reverses orientation. -/
def orientationReversing (T : EuclidGeom.Transform P) : Prop :=
  EuclidGeom.orientationReversingP T

/-- 52. `pointImage(Q, T, P)`: `Q = T(P)`. -/
def pointImage (Q : P) (T : EuclidGeom.Transform P) (X : P) : Prop :=
  EuclidGeom.pointImageP Q T X

/-- 53. `lineImage(L', T, L)`: `L' = T(L)`. -/
def lineImage (L' : EuclidGeom.Line P) (T : EuclidGeom.Transform P) (L : EuclidGeom.Line P) : Prop :=
  EuclidGeom.lineImageP L' T L

/-- 54. `circleImage(W', T, W)`: `W' = T(W)`. -/
def circleImage (W' : EuclidGeom.Circle P) (T : EuclidGeom.Transform P) (W : EuclidGeom.Circle P) : Prop :=
  EuclidGeom.circleImageP W' T W

/-- 55. `reflectionTransform(T, L)`: `T` is the reflection across line `L`. -/
def reflectionTransform (T : EuclidGeom.Transform P) (L : EuclidGeom.Line P) : Prop :=
  EuclidGeom.reflectionTransformP T L

/-- 56. `rotationAbout(T, O)`: `T` is a rotation about point `O`. -/
def rotationAbout (T : EuclidGeom.Transform P) (O : P) : Prop :=
  EuclidGeom.rotationAboutP T O

/-- 57. `translationTransform(T)`: `T` is a translation. -/
def translationTransform (T : EuclidGeom.Transform P) : Prop :=
  EuclidGeom.translationTransformP T

/-- 58. `radiusHomothety(T, O, A, B)`: `T` is the homothety centered at `O` mapping `A` to `B`. -/
def radiusHomothety (T : EuclidGeom.Transform P) (O A B : P) : Prop :=
  EuclidGeom.radiusHomothetyP T O A B

/-- 59. `compositionOf(T, T2, T1)`: `T = T2 ∘ T1`. -/
def compositionOf (T T2 T1 : EuclidGeom.Transform P) : Prop :=
  EuclidGeom.compositionOfP T T2 T1

/-- 60. `inverseOf(T', T)`: `T' = T⁻¹`. -/
def inverseOf (T' T : EuclidGeom.Transform P) : Prop :=
  EuclidGeom.inverseOfP T' T

end Predicates

end GeoLib
