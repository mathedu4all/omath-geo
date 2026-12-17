import Mathlib.Tactic.LinearCombination
import GeoLib.Predicates
import GeoLib.Statements

/-!
# GeoLib.Builtins — Axiom Typeclasses, Primitive Symmetries, and Derived Rules

Theorem-library layer: imports only `Mathlib.Tactic.LinearCombination` (pure algebraic ring tactic),
`GeoLib.Predicates`, and `GeoLib.Statements`; **never imports `Mathlib.Geometry.*`**.

Zero global `axiom` declarations and zero `BuiltinHelpers` bucket:
- `GeoLib.ConstructionAxioms`: 25 ruler-and-compass / transformation existence witnesses (`exists_*`).
- `GeoLib.PrimitiveSymmetryAxioms`: atomic primitive symmetries, carrier/domain, and order/line
  incidence axioms not stated in `.thm` (`CoreStatementAxioms`), each trivially provable in
  `GeoLib/Model/R2.lean` (#138).
- `GeoLib.CoreAxioms`: `CoreStatementAxioms` + `ConstructionAxioms` + `PrimitiveSymmetryAxioms`.
  Target for Track 3B (`GeoLib/Model/R2.lean`): `instance : CoreAxioms (ℝ × ℝ)`.
- `GeoLib.EuclidGeomAxioms`: `CoreAxioms` + `UnprovedStatements` (truly unproved theorems only).
- All ~100 remaining helper lemmas in `GeoLib.Builtins` are **genuinely proved in Lean 4** from
  `[CoreAxioms Pt]`.
-/

namespace GeoLib

set_option linter.unusedVariables false in
/-- Ruler-and-compass and geometric transformation existence axioms (`exists_*`). -/
class ConstructionAxioms (Pt : Type) [EuclidGeom Pt] : Prop where
  exists_circle_centre (W : EuclidGeom.Circle Pt) : ∃ O : Pt, GeoLib.isCentre O W
  exists_midpoint (A B : Pt) : ∃ M : Pt, GeoLib.midp M A B
  exists_foot (P A B : Pt) (h : GeoLib.ncoll P A B) : ∃ F : Pt, GeoLib.coll A B F ∧ GeoLib.perp (EuclidGeom.lineOf P F) (EuclidGeom.lineOf A B)
  exists_foot_line (P : Pt) (L : EuclidGeom.Line Pt) (hv : GeoLib.validLine L) (hn : ¬ GeoLib.onLine P L) : ∃ F : Pt, GeoLib.onLine F L ∧ GeoLib.perp (EuclidGeom.lineOf P F) L
  exists_perp_bisector (A B : Pt) (h : A ≠ B) : ∃ L : EuclidGeom.Line Pt, GeoLib.isPerpBisector L A B
  exists_parallel_through (P : Pt) (L : EuclidGeom.Line Pt) (hv : GeoLib.validLine L) : ∃ K : EuclidGeom.Line Pt, GeoLib.onLine P K ∧ GeoLib.para K L
  exists_point_on_line (L : EuclidGeom.Line Pt) (hv : GeoLib.validLine L) : ∃ P : Pt, GeoLib.onLine P L
  exists_point_on_line_ne (L : EuclidGeom.Line Pt) (Q : Pt) (hv : GeoLib.validLine L) : ∃ P : Pt, GeoLib.onLine P L ∧ P ≠ Q
  exists_extend (A B : Pt) (h : A ≠ B) : ∃ C : Pt, GeoLib.between A B C
  exists_perp_through (P : Pt) (L : EuclidGeom.Line Pt) (hv : GeoLib.validLine L) : ∃ K : EuclidGeom.Line Pt, GeoLib.onLine P K ∧ GeoLib.perp K L
  exists_circle_center_point (O A : Pt) (h : O ≠ A) : ∃ W : EuclidGeom.Circle Pt, GeoLib.isCentre O W ∧ GeoLib.onCircle A W
  exists_reflect_point (P A : Pt) : ∃ Q : Pt, GeoLib.midp A P Q
  exists_intersection_lines (L1 L2 : EuclidGeom.Line Pt) (hv1 : GeoLib.validLine L1) (hv2 : GeoLib.validLine L2) (h : ¬ GeoLib.para L1 L2) : ∃ X : Pt, GeoLib.onLine X L1 ∧ GeoLib.onLine X L2
  exists_intersection_line_circle (L : EuclidGeom.Line Pt) (W : EuclidGeom.Circle Pt) (P : Pt)
    (hL : GeoLib.onLine P L) (hW : GeoLib.inCircle P W) : ∃ X : Pt, GeoLib.onLine X L ∧ GeoLib.onCircle X W
  exists_intersection_ray_circle (A B : Pt) (W : EuclidGeom.Circle Pt)
    (hW : GeoLib.inCircle A W) (hne : A ≠ B) : ∃ X : Pt, GeoLib.onRay X (EuclidGeom.rayOf A B) ∧ GeoLib.onCircle X W
  exists_point_on_segment_len (A B C D : Pt)
    (hgt : GeoLib.gt (EuclidGeom.segLen A B) (EuclidGeom.segLen C D)) (hne : C ≠ D) : ∃ G : Pt, GeoLib.between A G B ∧ GeoLib.cong A G C D
  exists_point_on_ray_len (A B C D : Pt) (h1 : A ≠ B) (h2 : C ≠ D) : ∃ G : Pt, GeoLib.onRay G (EuclidGeom.rayOf A B) ∧ GeoLib.cong A G C D ∧ G ≠ A
  exists_point_on_line_sameSide (L : EuclidGeom.Line Pt) (A B C : Pt)
    (hA : GeoLib.onLine A L) (hnB : ¬ GeoLib.onLine B L) (hnc : GeoLib.ncoll A B C) : ∃ Y : Pt, GeoLib.onLine Y L ∧ GeoLib.sameSide Y C (EuclidGeom.lineOf A B) ∧ GeoLib.ncoll Y A B
  exists_point_on_line_ccw (L : EuclidGeom.Line Pt) (O A : Pt)
    (hA : GeoLib.onLine A L) (hnO : ¬ GeoLib.onLine O L) : ∃ T : Pt, GeoLib.onLine T L ∧ GeoLib.ccw O A T ∧ T ≠ A
  exists_translation (O1 O2 : Pt) : ∃ T : EuclidGeom.Transform Pt, GeoLib.translationTransform T ∧ GeoLib.isometry T ∧ GeoLib.pointImage O2 T O1
  exists_image_point (T : EuclidGeom.Transform Pt) (P : Pt) : ∃ P1 : Pt, GeoLib.pointImage P1 T P
  exists_image_circle (T : EuclidGeom.Transform Pt) (W : EuclidGeom.Circle Pt) : ∃ W1 : EuclidGeom.Circle Pt, GeoLib.circleImage W1 T W
  exists_positive_homothety (O A B : Pt) (h1 : O ≠ A) (h2 : O ≠ B) : ∃ H : EuclidGeom.Transform Pt, GeoLib.radiusHomothety H O A B
  exists_compose_transform (T1 T2 : EuclidGeom.Transform Pt) : ∃ U : EuclidGeom.Transform Pt, GeoLib.compositionOf U T1 T2
  exists_point_at_angle_same_side (V U P Q R S : Pt)
    (h1 : GeoLib.ncoll V U S) (h2 : GeoLib.ncoll P Q R) : ∃ X : Pt, GeoLib.eqangle X V U P Q R ∧ GeoLib.sameSide X S (EuclidGeom.lineOf V U) ∧ X ≠ V

set_option linter.unusedVariables false in
/-- Atomic primitive symmetry, carrier-domain, and order/line-incidence axioms not stated in `.thm`
    (`CoreStatementAxioms`). Every field is an elementary 1–5 line fact in `GeoLib/Model/R2.lean` (#138). -/
class PrimitiveSymmetryAxioms (Pt : Type) [EuclidGeom Pt] : Prop where
  -- Metric & carrier symmetries
  segLen_comm (A B : Pt) : EuclidGeom.segLen A B = EuclidGeom.segLen B A
  segLen_nonneg (A B : Pt) : (0 : ℝ) ≤ EuclidGeom.segLen A B
  ptLineDist_nonneg (P : Pt) (L : EuclidGeom.Line Pt) : (0 : ℝ) ≤ EuclidGeom.ptLineDist P L
  angMeasure_comm (A B C : Pt) : EuclidGeom.angMeasure A B C = EuclidGeom.angMeasure C B A
  lineOf_comm (A B : Pt) : EuclidGeom.lineOf A B = EuclidGeom.lineOf B A
  triArea_swap_12 (A B C : Pt) : EuclidGeom.triArea A B C = EuclidGeom.triArea B A C
  triArea_swap_23 (A B C : Pt) : EuclidGeom.triArea A B C = EuclidGeom.triArea A C B
  ang_ray_between_left (X : Pt) {A B C : Pt} (h : GeoLib.between A B C) : EuclidGeom.angMeasure X A B = EuclidGeom.angMeasure X A C
  -- Primitive predicate symmetries & weakenings
  coll_swap_12 {A B C : Pt} (h : GeoLib.coll A B C) : GeoLib.coll B A C
  coll_swap_23 {A B C : Pt} (h : GeoLib.coll A B C) : GeoLib.coll A C B
  between_symm {A B C : Pt} (h : GeoLib.between A B C) : GeoLib.between C B A
  midp_symm {M A B : Pt} (h : GeoLib.midp M A B) : GeoLib.midp M B A
  out_symm {A B C : Pt} (h : GeoLib.out A B C) : GeoLib.out A C B
  para_symm {L1 L2 : EuclidGeom.Line Pt} (h : GeoLib.para L1 L2) : GeoLib.para L2 L1
  para_strict_symm {L1 L2 : EuclidGeom.Line Pt} (h : GeoLib.para_strict L1 L2) : GeoLib.para_strict L2 L1
  perp_symm {L1 L2 : EuclidGeom.Line Pt} (h : GeoLib.perp L1 L2) : GeoLib.perp L2 L1
  sameSide_symm {A B : Pt} {L : EuclidGeom.Line Pt} (h : GeoLib.sameSide A B L) : GeoLib.sameSide B A L
  sameSide_inclusive_symm {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.sameSide_inclusive A B L) : GeoLib.sameSide_inclusive B A L
  os_swap_ab {A B C D : Pt} (h : GeoLib.os A B C D) : GeoLib.os B A C D
  os_swap_cd {A B C D : Pt} (h : GeoLib.os A B C D) : GeoLib.os A B D C
  ts_swap_ab {A B C D : Pt} (h : GeoLib.ts A B C D) : GeoLib.ts B A C D
  ts_swap_cd {A B C D : Pt} (h : GeoLib.ts A B C D) : GeoLib.ts A B D C
  interior_symm {X A B C : Pt} (h : GeoLib.interior X A B C) : GeoLib.interior X C B A
  isPerpBisector_symm {L : EuclidGeom.Line Pt} {A B : Pt}
    (h : GeoLib.isPerpBisector L A B) : GeoLib.isPerpBisector L B A
  isAngleBisector_symm {L : EuclidGeom.Line Pt} {A B C : Pt}
    (h : GeoLib.isAngleBisector L A B C) : GeoLib.isAngleBisector L C B A
  isAngleBisectorRay_symm {R : EuclidGeom.Ray Pt} {A B C : Pt}
    (h : GeoLib.isAngleBisectorRay R A B C) : GeoLib.isAngleBisectorRay R C B A
  isAngleBisectorRay_to_line {R : EuclidGeom.Ray Pt} {A B C : Pt}
    (h : GeoLib.isAngleBisectorRay R A B C) : GeoLib.isAngleBisector (EuclidGeom.rayToLine R) A B C
  congtri_symm {A B C D E F : Pt} (h : GeoLib.congtri A B C D E F) : GeoLib.congtri D E F A B C
  congtri_swap_12 {A B C D E F : Pt} (h : GeoLib.congtri A B C D E F) : GeoLib.congtri B A C E D F
  congtri_swap_23 {A B C D E F : Pt} (h : GeoLib.congtri A B C D E F) : GeoLib.congtri A C B D F E
  simtri_symm {A B C D E F : Pt} (h : GeoLib.simtri A B C D E F) : GeoLib.simtri D E F A B C
  simtri_swap_12 {A B C D E F : Pt} (h : GeoLib.simtri A B C D E F) : GeoLib.simtri B A C E D F
  simtri_swap_23 {A B C D E F : Pt} (h : GeoLib.simtri A B C D E F) : GeoLib.simtri A C B D F E
  congCircle_symm {W1 W2 : EuclidGeom.Circle Pt} (h : GeoLib.congCircle W1 W2) : GeoLib.congCircle W2 W1
  simCircle_symm {W1 W2 : EuclidGeom.Circle Pt} (h : GeoLib.simCircle W1 W2) : GeoLib.simCircle W2 W1
  sameCircle_symm {W1 W2 : EuclidGeom.Circle Pt} (h : GeoLib.sameCircle W1 W2) : GeoLib.sameCircle W2 W1
  ccw_cycle {A B C : Pt} (h : GeoLib.ccw A B C) : GeoLib.ccw B C A
  para_strict_to_general {L1 L2 : EuclidGeom.Line Pt} (h : GeoLib.para_strict L1 L2) : GeoLib.para L1 L2
  sameSide_to_inclusive {A B : Pt} {L : EuclidGeom.Line Pt} (h : GeoLib.sameSide A B L) : GeoLib.sameSide_inclusive A B L
  alternate_interior_symm {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.alternate_interior A1 B1 C1 A2 B2 C2 L) : GeoLib.alternate_interior A2 B2 C2 A1 B1 C1 L
  alternate_interior_swap_1 {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.alternate_interior A1 B1 C1 A2 B2 C2 L) : GeoLib.alternate_interior C1 B1 A1 A2 B2 C2 L
  alternate_interior_swap_2 {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.alternate_interior A1 B1 C1 A2 B2 C2 L) : GeoLib.alternate_interior A1 B1 C1 C2 B2 A2 L
  corresponding_symm {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.corresponding A1 B1 C1 A2 B2 C2 L) : GeoLib.corresponding A2 B2 C2 A1 B1 C1 L
  corresponding_swap_1 {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.corresponding A1 B1 C1 A2 B2 C2 L) : GeoLib.corresponding C1 B1 A1 A2 B2 C2 L
  corresponding_swap_2 {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.corresponding A1 B1 C1 A2 B2 C2 L) : GeoLib.corresponding A1 B1 C1 C2 B2 A2 L
  same_side_interior_symm {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.same_side_interior A1 B1 C1 A2 B2 C2 L) : GeoLib.same_side_interior A2 B2 C2 A1 B1 C1 L
  same_side_interior_swap_1 {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.same_side_interior A1 B1 C1 A2 B2 C2 L) : GeoLib.same_side_interior C1 B1 A1 A2 B2 C2 L
  same_side_interior_swap_2 {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.same_side_interior A1 B1 C1 A2 B2 C2 L) : GeoLib.same_side_interior A1 B1 C1 C2 B2 A2 L
  parallelogram_cycle {A B C D : Pt} (h : GeoLib.parallelogram A B C D) : GeoLib.parallelogram B C D A
  parallelogram_rev {A B C D : Pt} (h : GeoLib.parallelogram A B C D) : GeoLib.parallelogram A D C B
  rectangle_cycle {A B C D : Pt} (h : GeoLib.rectangle A B C D) : GeoLib.rectangle B C D A
  rectangle_rev {A B C D : Pt} (h : GeoLib.rectangle A B C D) : GeoLib.rectangle A D C B
  rhombus_cycle {A B C D : Pt} (h : GeoLib.rhombus A B C D) : GeoLib.rhombus B C D A
  rhombus_rev {A B C D : Pt} (h : GeoLib.rhombus A B C D) : GeoLib.rhombus A D C B
  square_cycle {A B C D : Pt} (h : GeoLib.square A B C D) : GeoLib.square B C D A
  square_rev {A B C D : Pt} (h : GeoLib.square A B C D) : GeoLib.square A D C B
  convex_quad_cycle {A B C D : Pt} (h : GeoLib.convex_quad A B C D) : GeoLib.convex_quad B C D A
  convex_quad_rev {A B C D : Pt} (h : GeoLib.convex_quad A B C D) : GeoLib.convex_quad A D C B
  -- Primitive incidence, line-equality, and order axioms
  onLine_lineOf_left {A B : Pt} (h : A ≠ B) : GeoLib.onLine A (EuclidGeom.lineOf A B)
  onLine_lineOf_right {A B : Pt} (h : A ≠ B) : GeoLib.onLine B (EuclidGeom.lineOf A B)
  line_eq_of_onLine {L : EuclidGeom.Line Pt} {A B : Pt}
    (hA : GeoLib.onLine A L) (hB : GeoLib.onLine B L) (hne : A ≠ B) : L = EuclidGeom.lineOf A B
  validLine_of_onLine {P : Pt} {L : EuclidGeom.Line Pt} (h : GeoLib.onLine P L) : GeoLib.validLine L
  ne_of_validLine_lineOf {A B : Pt} (h : GeoLib.validLine (EuclidGeom.lineOf A B)) : A ≠ B
  validLine_of_perp_left {L1 L2 : EuclidGeom.Line Pt} (h : GeoLib.perp L1 L2) : GeoLib.validLine L1
  validLine_of_para_left {L1 L2 : EuclidGeom.Line Pt} (h : GeoLib.para L1 L2) : GeoLib.validLine L1
  para_trans {L1 L2 L3 : EuclidGeom.Line Pt} (h1 : GeoLib.para L1 L2) (h2 : GeoLib.para L2 L3) : GeoLib.para L1 L3
  para_eq_of_common_point {L1 L2 : EuclidGeom.Line Pt} {P : Pt}
    (hpara : GeoLib.para L1 L2) (h1 : GeoLib.onLine P L1) (h2 : GeoLib.onLine P L2) : L1 = L2
  para_strict_iff {L1 L2 : EuclidGeom.Line Pt} :
    GeoLib.para_strict L1 L2 ↔ GeoLib.para L1 L2 ∧ ¬ ∃ P : Pt, GeoLib.onLine P L1 ∧ GeoLib.onLine P L2
  between_ne_12 {A B C : Pt} (h : GeoLib.between A B C) : A ≠ B
  between_ne_23 {A B C : Pt} (h : GeoLib.between A B C) : B ≠ C
  between_ne_13 {A B C : Pt} (h : GeoLib.between A B C) : A ≠ C
  between_coll {A B C : Pt} (h : GeoLib.between A B C) : GeoLib.coll A B C
  midp_between_of_ne {M A B : Pt} (h : GeoLib.midp M A B) (hne : A ≠ B) : GeoLib.between A M B
  coll_three_between {A B C : Pt} (h : GeoLib.coll A B C) :
    GeoLib.between_inclusive A B C ∨ GeoLib.between_inclusive B A C ∨ GeoLib.between_inclusive A C B
  coll_five_positions {A B M : Pt} (h : GeoLib.coll A B M) (hne : A ≠ B) :
    GeoLib.between B A M ∨ GeoLib.same_point A M ∨ GeoLib.between A M B ∨
      GeoLib.same_point B M ∨ GeoLib.between A B M
  sameSide_trans {X A D : Pt} {L : EuclidGeom.Line Pt}
    (h1 : GeoLib.sameSide X A L) (h2 : GeoLib.sameSide A D L) : GeoLib.sameSide X D L
  sameSide_of_onRay {V B A D : Pt}
    (hnc : GeoLib.ncoll V B A) (hray : GeoLib.onRay D (EuclidGeom.rayOf V A)) (hne : D ≠ V) :
    GeoLib.sameSide A D (EuclidGeom.lineOf V B)
  sameSide_of_between_endpoint {V B A D : Pt}
    (hnc : GeoLib.ncoll V B A) (hbet : GeoLib.between A D B) :
    GeoLib.sameSide A D (EuclidGeom.lineOf V B)
  not_sameSide_of_between {V B A D : Pt}
    (hbet : GeoLib.between A V D) (hnc : GeoLib.ncoll V B A) :
    ¬ GeoLib.sameSide A D (EuclidGeom.lineOf V B)
  not_between_of_between_both {A V B D : Pt}
    (h1 : GeoLib.between A V B) (h2 : GeoLib.between A V D) : ¬ GeoLib.between B V D
  -- Primitive predicate definition / non-degeneracy rules not stated in `.thm`
  rectangle_def_intro_builtin {A B C D : Pt}
    (h1 : GeoLib.parallelogram A B C D)
    (h2 : GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) : GeoLib.rectangle A B C D
  rhombus_def_intro_builtin {A B C D : Pt}
    (h1 : GeoLib.parallelogram A B C D)
    (h2 : GeoLib.cong A B B C) : GeoLib.rhombus A B C D
  simtri_intro {A B C D E F : Pt}
    (hnc1 : GeoLib.ncoll A B C) (hnc2 : GeoLib.ncoll D E F)
    (heq1 : GeoLib.eqangle B A C E D F) (heq2 : GeoLib.eqangle A B C D E F)
    (heq3 : GeoLib.eqangle B C A E F D)
    (hr1 : GeoLib.eqratio A B D E B C E F) (hr2 : GeoLib.eqratio B C E F C A F D) : GeoLib.simtri A B C D E F
  congtri_ncoll_left {A B C D E F : Pt} (h : GeoLib.congtri A B C D E F) : GeoLib.ncoll A B C
  parallelogram_ncoll_123 {A B C D : Pt} (h : GeoLib.parallelogram A B C D) : GeoLib.ncoll A B C
  ccw_ncoll {A B C : Pt} (h : GeoLib.ccw A B C) : GeoLib.ncoll A B C
  isPerpBisector_ne {L : EuclidGeom.Line Pt} {A B : Pt} (h : GeoLib.isPerpBisector L A B) : A ≠ B
  alternate_interior_ne_12 {A B C D E F : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.alternate_interior A B C D E F L) : A ≠ B
  convexQuad_ncoll_123 {A B C D : Pt} (h : GeoLib.convex_quad A B C D) : GeoLib.ncoll A B C
  convexQuad_not_sameSide_24_13 {A B C D : Pt} (h : GeoLib.convex_quad A B C D) :
    ¬ GeoLib.sameSide B D (EuclidGeom.lineOf A C)
  quad_ne_12_trapezoid {A B C D : Pt} (h : GeoLib.trapezoid A B C D) : A ≠ B
  quad_ne_23_trapezoid {A B C D : Pt} (h : GeoLib.trapezoid A B C D) : B ≠ C
  quad_ne_34_trapezoid {A B C D : Pt} (h : GeoLib.trapezoid A B C D) : C ≠ D
  quad_ne_41_trapezoid {A B C D : Pt} (h : GeoLib.trapezoid A B C D) : D ≠ A
  quad_ne_13_trapezoid {A B C D : Pt} (h : GeoLib.trapezoid A B C D) : A ≠ C
  quad_ne_24_trapezoid {A B C D : Pt} (h : GeoLib.trapezoid A B C D) : B ≠ D

/-- Core Euclidean geometry axioms: `.thm` axioms & definitions, `exists_*` constructions, and atomic primitive symmetries. -/
class CoreAxioms (Pt : Type) [EuclidGeom Pt] : Prop
    extends CoreStatementAxioms Pt, ConstructionAxioms Pt, PrimitiveSymmetryAxioms Pt

/-- Full assumption bundle for proofs in `GeoLib.Proofs` that still depend on truly unproved `.thm` lemmas. -/
class EuclidGeomAxioms (Pt : Type) [EuclidGeom Pt] : Prop
    extends CoreAxioms Pt, UnprovedStatements Pt

end GeoLib

namespace GeoLib.Builtins

variable {Pt : Type} [EuclidGeom Pt]

-- ── 1. Metric and carrier primitives & algebraic helpers ──────────────────────

theorem segLen_comm [PrimitiveSymmetryAxioms Pt] (A B : Pt) :
    EuclidGeom.segLen A B = EuclidGeom.segLen B A :=
  @PrimitiveSymmetryAxioms.segLen_comm Pt _ _ A B

theorem segLen_self [CoreStatementAxioms Pt] (A : Pt) :
    EuclidGeom.segLen A A = (0 : ℝ) :=
  CoreStatementAxioms.same_point_zero_length A A rfl

theorem segLen_nonneg [PrimitiveSymmetryAxioms Pt] (A B : Pt) :
    (0 : ℝ) ≤ EuclidGeom.segLen A B :=
  @PrimitiveSymmetryAxioms.segLen_nonneg Pt _ _ A B

theorem segLen_gt_of_sq_gt [PrimitiveSymmetryAxioms Pt] {A B C D : Pt}
    (h : GeoLib.gt ((EuclidGeom.segLen A B) ^ 2) ((EuclidGeom.segLen C D) ^ 2)) :
    GeoLib.gt (EuclidGeom.segLen A B) (EuclidGeom.segLen C D) := by
  unfold GeoLib.gt at h ⊢
  exact lt_of_pow_lt_pow_left₀ 2 (segLen_nonneg A B) h

theorem ptLineDist_nonneg [PrimitiveSymmetryAxioms Pt] (P : Pt) (L : EuclidGeom.Line Pt) :
    (0 : ℝ) ≤ EuclidGeom.ptLineDist P L :=
  @PrimitiveSymmetryAxioms.ptLineDist_nonneg Pt _ _ P L

theorem sq_eq_of_eq {x y : ℝ} (h : x = y) : x ^ 2 = y ^ 2 := by
  rw [h]

theorem eq_of_sq_eq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y :=
  (sq_eq_sq₀ hx hy).mp h

theorem angMeasure_comm [PrimitiveSymmetryAxioms Pt] (A B C : Pt) :
    EuclidGeom.angMeasure A B C = EuclidGeom.angMeasure C B A :=
  @PrimitiveSymmetryAxioms.angMeasure_comm Pt _ _ A B C

theorem lineOf_comm [PrimitiveSymmetryAxioms Pt] (A B : Pt) :
    EuclidGeom.lineOf A B = EuclidGeom.lineOf B A :=
  @PrimitiveSymmetryAxioms.lineOf_comm Pt _ _ A B

theorem ptLineDist_lineOf_comm [PrimitiveSymmetryAxioms Pt] (P A B : Pt) :
    EuclidGeom.ptLineDist P (EuclidGeom.lineOf A B) =
      EuclidGeom.ptLineDist P (EuclidGeom.lineOf B A) := by
  rw [lineOf_comm A B]

theorem triArea_swap_12 [PrimitiveSymmetryAxioms Pt] (A B C : Pt) :
    EuclidGeom.triArea A B C = EuclidGeom.triArea B A C :=
  @PrimitiveSymmetryAxioms.triArea_swap_12 Pt _ _ A B C

theorem triArea_swap_23 [PrimitiveSymmetryAxioms Pt] (A B C : Pt) :
    EuclidGeom.triArea A B C = EuclidGeom.triArea A C B :=
  @PrimitiveSymmetryAxioms.triArea_swap_23 Pt _ _ A B C

theorem ang_ray_between_left [PrimitiveSymmetryAxioms Pt] (X : Pt) {A B C : Pt} (h : GeoLib.between A B C) :
    EuclidGeom.angMeasure X A B = EuclidGeom.angMeasure X A C :=
  @PrimitiveSymmetryAxioms.ang_ray_between_left Pt _ _ X A B C h

theorem between_symm [PrimitiveSymmetryAxioms Pt] {A B C : Pt} (h : GeoLib.between A B C) :
    GeoLib.between C B A :=
  @PrimitiveSymmetryAxioms.between_symm Pt _ _ A B C h

theorem ang_ray_between_right [PrimitiveSymmetryAxioms Pt] (X : Pt) {A B C : Pt} (h : GeoLib.between A B C) :
    EuclidGeom.angMeasure X C B = EuclidGeom.angMeasure X C A :=
  ang_ray_between_left X (between_symm h)

-- Deterministic linear inequality closers (pure proof terms, no search)
theorem gt_of_linear_pos {x y d : ℝ} (h1 : x - y = d) (h2 : d > 0) :
    GeoLib.gt x y := sub_pos.mp (h1.symm ▸ h2)

theorem gt_sub_pos {a b : ℝ} (h : GeoLib.gt a b) : a - b > 0 := sub_pos.mpr h

theorem same_point_segLen_zero [CoreStatementAxioms Pt] {A B : Pt} (h : GeoLib.same_point A B) :
    EuclidGeom.segLen A B = (0 : ℝ) :=
  CoreStatementAxioms.same_point_zero_length A B h

theorem gt_eq_false {a b : ℝ} (h1 : GeoLib.gt a b) (h2 : a = b) : False :=
  lt_irrefl a (h2 ▸ h1)

theorem gt_asym_false {a b : ℝ} (h1 : GeoLib.gt a b) (h2 : GeoLib.gt b a) : False :=
  lt_asymm h1 h2

omit [EuclidGeom Pt] in
theorem same_point_symm {A B : Pt} (h : GeoLib.same_point A B) : GeoLib.same_point B A := h.symm

theorem gt_lhs_segLen_comm [PrimitiveSymmetryAxioms Pt] {A B : Pt} {y : ℝ}
    (h : GeoLib.gt (EuclidGeom.segLen A B) y) :
    GeoLib.gt (EuclidGeom.segLen B A) y := by
  rw [segLen_comm B A]; exact h

theorem gt_rhs_segLen_comm [PrimitiveSymmetryAxioms Pt] {x : ℝ} {A B : Pt}
    (h : GeoLib.gt x (EuclidGeom.segLen A B)) :
    GeoLib.gt x (EuclidGeom.segLen B A) := by
  rw [segLen_comm B A]; exact h

theorem pos_eq_zero_false {x : ℝ} (hpos : x > 0) (hz : x = 0) : False :=
  lt_irrefl (0 : ℝ) (hz ▸ hpos)

theorem ne_zero_of_gt_zero {x : ℝ} (h : GeoLib.gt x (0 : ℝ)) : x ≠ (0 : ℝ) :=
  _root_.ne_of_gt h

theorem pos_add_pos_eq_zero_false {x y : ℝ} (hx : x > 0) (hy : y > 0) (hz : x + y = 0) : False :=
  lt_irrefl (0 : ℝ) (hz ▸ add_pos hx hy)

theorem pos_add_nonneg_eq_zero_false {x y : ℝ} (hx : x > 0) (hy : y ≥ 0) (hz : x + y = 0) : False :=
  lt_irrefl (0 : ℝ) (hz ▸ add_pos_of_pos_of_nonneg hx hy)

theorem ge_sub_nonneg {a b : ℝ} (h : GeoLib.ge a b) : a - b ≥ 0 := sub_nonneg.mpr h

-- ── 2. Directly proved built-in rules and metric orbits ──────────────────────

theorem segment_reflexive (A B : Pt) : GeoLib.cong A B A B := rfl

theorem angle_reflexive {A B C : Pt} (h1 : A ≠ B) (h2 : B ≠ C) : GeoLib.eqangle A B C A B C :=
  ⟨h1, h2, h1, h2, rfl⟩

theorem eqangle_eq {A B C D E F : Pt} (h : GeoLib.eqangle A B C D E F) :
    EuclidGeom.angMeasure A B C = EuclidGeom.angMeasure D E F := h.2.2.2.2

theorem eqangle_mk {A B C D E F : Pt}
    (h1 : A ≠ B) (h2 : B ≠ C) (h3 : D ≠ E) (h4 : E ≠ F)
    (heq : EuclidGeom.angMeasure A B C = EuclidGeom.angMeasure D E F) :
    GeoLib.eqangle A B C D E F := ⟨h1, h2, h3, h4, heq⟩

theorem cong_symm {A B C D : Pt} (h : GeoLib.cong A B C D) :
    GeoLib.cong C D A B := h.symm

theorem cong_trans {A B C D E F : Pt}
    (h1 : GeoLib.cong A B C D) (h2 : GeoLib.cong C D E F) :
    GeoLib.cong A B E F := h1.trans h2

theorem cong_swap_lhs [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.cong A B C D) :
    GeoLib.cong B A C D := (segLen_comm B A).trans h

theorem cong_swap_rhs [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.cong A B C D) :
    GeoLib.cong A B D C := h.trans (segLen_comm C D)

theorem eqangle_symm {A B C D E F : Pt} (h : GeoLib.eqangle A B C D E F) :
    GeoLib.eqangle D E F A B C := h.symm

theorem eqangle_trans {A B C D E F G H I : Pt}
    (h1 : GeoLib.eqangle A B C D E F) (h2 : GeoLib.eqangle D E F G H I) :
    GeoLib.eqangle A B C G H I := h1.trans h2

theorem eqangle_swap_lhs [PrimitiveSymmetryAxioms Pt] {A B C D E F : Pt} (h : GeoLib.eqangle A B C D E F) :
    GeoLib.eqangle C B A D E F :=
  ⟨h.2.1.symm, h.1.symm, h.2.2.1, h.2.2.2.1, (angMeasure_comm C B A).trans h.2.2.2.2⟩

theorem eqangle_swap_rhs [PrimitiveSymmetryAxioms Pt] {A B C D E F : Pt} (h : GeoLib.eqangle A B C D E F) :
    GeoLib.eqangle A B C F E D :=
  ⟨h.1, h.2.1, h.2.2.2.1.symm, h.2.2.1.symm, h.2.2.2.2.trans (angMeasure_comm D E F)⟩

theorem eqratio_symm {A B C D E F G H : Pt}
    (h : GeoLib.eqratio A B C D E F G H) :
    GeoLib.eqratio E F G H A B C D := by
  unfold GeoLib.eqratio at h ⊢
  linear_combination -h

theorem eqratio_swap_1 [PrimitiveSymmetryAxioms Pt] {A B C D E F G H : Pt}
    (h : GeoLib.eqratio A B C D E F G H) :
    GeoLib.eqratio B A C D E F G H := by
  unfold GeoLib.eqratio at h ⊢
  rw [segLen_comm B A]; exact h

theorem eqratio_swap_2 [PrimitiveSymmetryAxioms Pt] {A B C D E F G H : Pt}
    (h : GeoLib.eqratio A B C D E F G H) :
    GeoLib.eqratio A B D C E F G H := by
  unfold GeoLib.eqratio at h ⊢
  rw [segLen_comm D C]; exact h

theorem eqratio_swap_3 [PrimitiveSymmetryAxioms Pt] {A B C D E F G H : Pt}
    (h : GeoLib.eqratio A B C D E F G H) :
    GeoLib.eqratio A B C D F E G H := by
  unfold GeoLib.eqratio at h ⊢
  rw [segLen_comm F E]; exact h

theorem eqratio_swap_4 [PrimitiveSymmetryAxioms Pt] {A B C D E F G H : Pt}
    (h : GeoLib.eqratio A B C D E F G H) :
    GeoLib.eqratio A B C D E F H G := by
  unfold GeoLib.eqratio at h ⊢
  rw [segLen_comm H G]; exact h

theorem eqratio_flip {A B C D E F G H : Pt}
    (h : GeoLib.eqratio A B C D E F G H) :
    GeoLib.eqratio C D A B G H E F := by
  unfold GeoLib.eqratio at h ⊢
  linear_combination -h

theorem eqratio_alt {A B C D E F G H : Pt}
    (h : GeoLib.eqratio A B C D E F G H) :
    GeoLib.eqratio A B E F C D G H := by
  unfold GeoLib.eqratio at h ⊢
  linear_combination h

-- ── 3. Primitive predicate symmetry orbits & qualifier implications ──────────

theorem coll_swap_12 [PrimitiveSymmetryAxioms Pt] {A B C : Pt} (h : GeoLib.coll A B C) :
    GeoLib.coll B A C :=
  @PrimitiveSymmetryAxioms.coll_swap_12 Pt _ _ A B C h
theorem coll_swap_23 [PrimitiveSymmetryAxioms Pt] {A B C : Pt} (h : GeoLib.coll A B C) :
    GeoLib.coll A C B :=
  @PrimitiveSymmetryAxioms.coll_swap_23 Pt _ _ A B C h

theorem ncoll_swap_12 [PrimitiveSymmetryAxioms Pt] {A B C : Pt} (h : GeoLib.ncoll A B C) : GeoLib.ncoll B A C :=
  fun hc => h (coll_swap_12 hc)

theorem ncoll_swap_23 [PrimitiveSymmetryAxioms Pt] {A B C : Pt} (h : GeoLib.ncoll A B C) : GeoLib.ncoll A C B :=
  fun hc => h (coll_swap_23 hc)

theorem midp_symm [PrimitiveSymmetryAxioms Pt] {M A B : Pt} (h : GeoLib.midp M A B) :
    GeoLib.midp M B A :=
  @PrimitiveSymmetryAxioms.midp_symm Pt _ _ M A B h
theorem out_symm [PrimitiveSymmetryAxioms Pt] {A B C : Pt} (h : GeoLib.out A B C) :
    GeoLib.out A C B :=
  @PrimitiveSymmetryAxioms.out_symm Pt _ _ A B C h
theorem para_symm [PrimitiveSymmetryAxioms Pt] {L1 L2 : EuclidGeom.Line Pt} (h : GeoLib.para L1 L2) :
    GeoLib.para L2 L1 :=
  @PrimitiveSymmetryAxioms.para_symm Pt _ _ L1 L2 h
theorem para_strict_symm [PrimitiveSymmetryAxioms Pt] {L1 L2 : EuclidGeom.Line Pt} (h : GeoLib.para_strict L1 L2) :
    GeoLib.para_strict L2 L1 :=
  @PrimitiveSymmetryAxioms.para_strict_symm Pt _ _ L1 L2 h
theorem perp_symm [PrimitiveSymmetryAxioms Pt] {L1 L2 : EuclidGeom.Line Pt} (h : GeoLib.perp L1 L2) :
    GeoLib.perp L2 L1 :=
  @PrimitiveSymmetryAxioms.perp_symm Pt _ _ L1 L2 h
theorem sameSide_symm [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt} (h : GeoLib.sameSide A B L) :
    GeoLib.sameSide B A L :=
  @PrimitiveSymmetryAxioms.sameSide_symm Pt _ _ A B L h
theorem sameSide_inclusive_symm [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.sameSide_inclusive A B L) :
    GeoLib.sameSide_inclusive B A L :=
  @PrimitiveSymmetryAxioms.sameSide_inclusive_symm Pt _ _ A B L h
theorem os_swap_ab [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.os A B C D) :
    GeoLib.os B A C D :=
  @PrimitiveSymmetryAxioms.os_swap_ab Pt _ _ A B C D h
theorem os_swap_cd [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.os A B C D) :
    GeoLib.os A B D C :=
  @PrimitiveSymmetryAxioms.os_swap_cd Pt _ _ A B C D h
theorem ts_swap_ab [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.ts A B C D) :
    GeoLib.ts B A C D :=
  @PrimitiveSymmetryAxioms.ts_swap_ab Pt _ _ A B C D h
theorem ts_swap_cd [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.ts A B C D) :
    GeoLib.ts A B D C :=
  @PrimitiveSymmetryAxioms.ts_swap_cd Pt _ _ A B C D h
theorem interior_symm [PrimitiveSymmetryAxioms Pt] {X A B C : Pt} (h : GeoLib.interior X A B C) :
    GeoLib.interior X C B A :=
  @PrimitiveSymmetryAxioms.interior_symm Pt _ _ X A B C h
theorem isPerpBisector_symm [PrimitiveSymmetryAxioms Pt] {L : EuclidGeom.Line Pt} {A B : Pt}
    (h : GeoLib.isPerpBisector L A B) :
    GeoLib.isPerpBisector L B A :=
  @PrimitiveSymmetryAxioms.isPerpBisector_symm Pt _ _ L A B h
theorem isAngleBisector_symm [PrimitiveSymmetryAxioms Pt] {L : EuclidGeom.Line Pt} {A B C : Pt}
    (h : GeoLib.isAngleBisector L A B C) :
    GeoLib.isAngleBisector L C B A :=
  @PrimitiveSymmetryAxioms.isAngleBisector_symm Pt _ _ L A B C h
theorem isAngleBisectorRay_symm [PrimitiveSymmetryAxioms Pt] {R : EuclidGeom.Ray Pt} {A B C : Pt}
    (h : GeoLib.isAngleBisectorRay R A B C) :
    GeoLib.isAngleBisectorRay R C B A :=
  @PrimitiveSymmetryAxioms.isAngleBisectorRay_symm Pt _ _ R A B C h
theorem isAngleBisectorRay_to_line [PrimitiveSymmetryAxioms Pt] {R : EuclidGeom.Ray Pt} {A B C : Pt}
    (h : GeoLib.isAngleBisectorRay R A B C) :
    GeoLib.isAngleBisector (EuclidGeom.rayToLine R) A B C :=
  @PrimitiveSymmetryAxioms.isAngleBisectorRay_to_line Pt _ _ R A B C h
theorem congtri_symm [PrimitiveSymmetryAxioms Pt] {A B C D E F : Pt} (h : GeoLib.congtri A B C D E F) :
    GeoLib.congtri D E F A B C :=
  @PrimitiveSymmetryAxioms.congtri_symm Pt _ _ A B C D E F h
theorem congtri_swap_12 [PrimitiveSymmetryAxioms Pt] {A B C D E F : Pt} (h : GeoLib.congtri A B C D E F) :
    GeoLib.congtri B A C E D F :=
  @PrimitiveSymmetryAxioms.congtri_swap_12 Pt _ _ A B C D E F h
theorem congtri_swap_23 [PrimitiveSymmetryAxioms Pt] {A B C D E F : Pt} (h : GeoLib.congtri A B C D E F) :
    GeoLib.congtri A C B D F E :=
  @PrimitiveSymmetryAxioms.congtri_swap_23 Pt _ _ A B C D E F h
theorem simtri_symm [PrimitiveSymmetryAxioms Pt] {A B C D E F : Pt} (h : GeoLib.simtri A B C D E F) :
    GeoLib.simtri D E F A B C :=
  @PrimitiveSymmetryAxioms.simtri_symm Pt _ _ A B C D E F h
theorem simtri_swap_12 [PrimitiveSymmetryAxioms Pt] {A B C D E F : Pt} (h : GeoLib.simtri A B C D E F) :
    GeoLib.simtri B A C E D F :=
  @PrimitiveSymmetryAxioms.simtri_swap_12 Pt _ _ A B C D E F h
theorem simtri_swap_23 [PrimitiveSymmetryAxioms Pt] {A B C D E F : Pt} (h : GeoLib.simtri A B C D E F) :
    GeoLib.simtri A C B D F E :=
  @PrimitiveSymmetryAxioms.simtri_swap_23 Pt _ _ A B C D E F h
theorem congCircle_symm [PrimitiveSymmetryAxioms Pt] {W1 W2 : EuclidGeom.Circle Pt} (h : GeoLib.congCircle W1 W2) :
    GeoLib.congCircle W2 W1 :=
  @PrimitiveSymmetryAxioms.congCircle_symm Pt _ _ W1 W2 h
theorem simCircle_symm [PrimitiveSymmetryAxioms Pt] {W1 W2 : EuclidGeom.Circle Pt} (h : GeoLib.simCircle W1 W2) :
    GeoLib.simCircle W2 W1 :=
  @PrimitiveSymmetryAxioms.simCircle_symm Pt _ _ W1 W2 h
theorem sameCircle_symm [PrimitiveSymmetryAxioms Pt] {W1 W2 : EuclidGeom.Circle Pt} (h : GeoLib.sameCircle W1 W2) :
    GeoLib.sameCircle W2 W1 :=
  @PrimitiveSymmetryAxioms.sameCircle_symm Pt _ _ W1 W2 h
theorem ccw_cycle [PrimitiveSymmetryAxioms Pt] {A B C : Pt} (h : GeoLib.ccw A B C) :
    GeoLib.ccw B C A :=
  @PrimitiveSymmetryAxioms.ccw_cycle Pt _ _ A B C h
theorem para_strict_to_general [PrimitiveSymmetryAxioms Pt] {L1 L2 : EuclidGeom.Line Pt}
    (h : GeoLib.para_strict L1 L2) :
    GeoLib.para L1 L2 :=
  @PrimitiveSymmetryAxioms.para_strict_to_general Pt _ _ L1 L2 h
theorem sameSide_to_inclusive [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.sameSide A B L) :
    GeoLib.sameSide_inclusive A B L :=
  @PrimitiveSymmetryAxioms.sameSide_to_inclusive Pt _ _ A B L h
theorem not_sameSide_of_not_inclusive [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : ¬ GeoLib.sameSide_inclusive A B L) : ¬ GeoLib.sameSide A B L :=
  fun hs => h (sameSide_to_inclusive hs)
theorem not_sameSide_inclusive_symm [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : ¬ GeoLib.sameSide_inclusive A B L) : ¬ GeoLib.sameSide_inclusive B A L :=
  fun hs => h (sameSide_inclusive_symm hs)
theorem not_sameSide_inclusive_lineOf_comm [PrimitiveSymmetryAxioms Pt] {A B C D : Pt}
    (h : ¬ GeoLib.sameSide_inclusive A B (EuclidGeom.lineOf C D)) :
    ¬ GeoLib.sameSide_inclusive A B (EuclidGeom.lineOf D C) := by
  rw [lineOf_comm D C]; exact h
theorem between_to_inclusive {A B C : Pt} (h : GeoLib.between A B C) :
    GeoLib.between_inclusive A B C := Or.inl h

theorem between_inclusive_symm [PrimitiveSymmetryAxioms Pt] {A B C : Pt} (h : GeoLib.between_inclusive A B C) :
    GeoLib.between_inclusive C B A := by
  rcases h with hb | rfl | rfl
  · exact Or.inl (between_symm hb)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

theorem not_between_symm [PrimitiveSymmetryAxioms Pt] {A B C : Pt} (h : ¬ GeoLib.between A B C) :
    ¬ GeoLib.between C B A := fun hb => h (between_symm hb)

theorem not_sameSide_symm [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : ¬ GeoLib.sameSide A B L) : ¬ GeoLib.sameSide B A L :=
  fun hs => h (sameSide_symm hs)

theorem sameSide_line_comm [PrimitiveSymmetryAxioms Pt] {A B C D : Pt}
    (h : GeoLib.sameSide A B (EuclidGeom.lineOf C D)) :
    GeoLib.sameSide A B (EuclidGeom.lineOf D C) := by
  rw [lineOf_comm D C]; exact h

theorem not_sameSide_line_comm [PrimitiveSymmetryAxioms Pt] {A B C D : Pt}
    (h : ¬ GeoLib.sameSide A B (EuclidGeom.lineOf C D)) :
    ¬ GeoLib.sameSide A B (EuclidGeom.lineOf D C) := by
  rw [lineOf_comm D C]; exact h

theorem perp_line_comm_left [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.perp (EuclidGeom.lineOf A B) L) :
    GeoLib.perp (EuclidGeom.lineOf B A) L := by
  rw [lineOf_comm B A]; exact h

theorem perp_line_comm_right [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.perp L (EuclidGeom.lineOf A B)) :
    GeoLib.perp L (EuclidGeom.lineOf B A) := by
  rw [lineOf_comm B A]; exact h

theorem para_line_comm_left [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.para (EuclidGeom.lineOf A B) L) :
    GeoLib.para (EuclidGeom.lineOf B A) L := by
  rw [lineOf_comm B A]; exact h

theorem para_line_comm_right [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.para L (EuclidGeom.lineOf A B)) :
    GeoLib.para L (EuclidGeom.lineOf B A) := by
  rw [lineOf_comm B A]; exact h

theorem para_strict_line_comm_left [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.para_strict (EuclidGeom.lineOf A B) L) :
    GeoLib.para_strict (EuclidGeom.lineOf B A) L := by
  rw [lineOf_comm B A]; exact h

theorem para_strict_line_comm_right [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.para_strict L (EuclidGeom.lineOf A B)) :
    GeoLib.para_strict L (EuclidGeom.lineOf B A) := by
  rw [lineOf_comm B A]; exact h

theorem not_para_symm [PrimitiveSymmetryAxioms Pt] {L1 L2 : EuclidGeom.Line Pt} (h : ¬ GeoLib.para L1 L2) :
    ¬ GeoLib.para L2 L1 := fun hp => h (para_symm hp)

theorem not_para_line_comm_left [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : ¬ GeoLib.para (EuclidGeom.lineOf A B) L) :
    ¬ GeoLib.para (EuclidGeom.lineOf B A) L := by
  rw [lineOf_comm B A]; exact h

theorem not_para_line_comm_right [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : ¬ GeoLib.para L (EuclidGeom.lineOf A B)) :
    ¬ GeoLib.para L (EuclidGeom.lineOf B A) := by
  rw [lineOf_comm B A]; exact h

theorem not_para_strict_symm [PrimitiveSymmetryAxioms Pt] {L1 L2 : EuclidGeom.Line Pt} (h : ¬ GeoLib.para_strict L1 L2) :
    ¬ GeoLib.para_strict L2 L1 := fun hp => h (para_strict_symm hp)

theorem not_para_strict_line_comm_left [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : ¬ GeoLib.para_strict (EuclidGeom.lineOf A B) L) :
    ¬ GeoLib.para_strict (EuclidGeom.lineOf B A) L := by
  rw [lineOf_comm B A]; exact h

theorem not_para_strict_line_comm_right [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : ¬ GeoLib.para_strict L (EuclidGeom.lineOf A B)) :
    ¬ GeoLib.para_strict L (EuclidGeom.lineOf B A) := by
  rw [lineOf_comm B A]; exact h

-- Transversal angle-pair symmetries (alternate interior / corresponding / same-side interior)
theorem alternate_interior_symm [PrimitiveSymmetryAxioms Pt] {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.alternate_interior A1 B1 C1 A2 B2 C2 L) :
    GeoLib.alternate_interior A2 B2 C2 A1 B1 C1 L :=
  @PrimitiveSymmetryAxioms.alternate_interior_symm Pt _ _ A1 B1 C1 A2 B2 C2 L h
theorem alternate_interior_swap_1 [PrimitiveSymmetryAxioms Pt] {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.alternate_interior A1 B1 C1 A2 B2 C2 L) :
    GeoLib.alternate_interior C1 B1 A1 A2 B2 C2 L :=
  @PrimitiveSymmetryAxioms.alternate_interior_swap_1 Pt _ _ A1 B1 C1 A2 B2 C2 L h
theorem alternate_interior_swap_2 [PrimitiveSymmetryAxioms Pt] {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.alternate_interior A1 B1 C1 A2 B2 C2 L) :
    GeoLib.alternate_interior A1 B1 C1 C2 B2 A2 L :=
  @PrimitiveSymmetryAxioms.alternate_interior_swap_2 Pt _ _ A1 B1 C1 A2 B2 C2 L h
theorem alternate_interior_line_comm [PrimitiveSymmetryAxioms Pt] {A1 B1 C1 A2 B2 C2 P Q : Pt}
    (h : GeoLib.alternate_interior A1 B1 C1 A2 B2 C2 (EuclidGeom.lineOf P Q)) :
    GeoLib.alternate_interior A1 B1 C1 A2 B2 C2 (EuclidGeom.lineOf Q P) := by
  rw [lineOf_comm Q P]; exact h

theorem corresponding_symm [PrimitiveSymmetryAxioms Pt] {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.corresponding A1 B1 C1 A2 B2 C2 L) :
    GeoLib.corresponding A2 B2 C2 A1 B1 C1 L :=
  @PrimitiveSymmetryAxioms.corresponding_symm Pt _ _ A1 B1 C1 A2 B2 C2 L h
theorem corresponding_swap_1 [PrimitiveSymmetryAxioms Pt] {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.corresponding A1 B1 C1 A2 B2 C2 L) :
    GeoLib.corresponding C1 B1 A1 A2 B2 C2 L :=
  @PrimitiveSymmetryAxioms.corresponding_swap_1 Pt _ _ A1 B1 C1 A2 B2 C2 L h
theorem corresponding_swap_2 [PrimitiveSymmetryAxioms Pt] {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.corresponding A1 B1 C1 A2 B2 C2 L) :
    GeoLib.corresponding A1 B1 C1 C2 B2 A2 L :=
  @PrimitiveSymmetryAxioms.corresponding_swap_2 Pt _ _ A1 B1 C1 A2 B2 C2 L h
theorem corresponding_line_comm [PrimitiveSymmetryAxioms Pt] {A1 B1 C1 A2 B2 C2 P Q : Pt}
    (h : GeoLib.corresponding A1 B1 C1 A2 B2 C2 (EuclidGeom.lineOf P Q)) :
    GeoLib.corresponding A1 B1 C1 A2 B2 C2 (EuclidGeom.lineOf Q P) := by
  rw [lineOf_comm Q P]; exact h

theorem same_side_interior_symm [PrimitiveSymmetryAxioms Pt] {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.same_side_interior A1 B1 C1 A2 B2 C2 L) :
    GeoLib.same_side_interior A2 B2 C2 A1 B1 C1 L :=
  @PrimitiveSymmetryAxioms.same_side_interior_symm Pt _ _ A1 B1 C1 A2 B2 C2 L h
theorem same_side_interior_swap_1 [PrimitiveSymmetryAxioms Pt] {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.same_side_interior A1 B1 C1 A2 B2 C2 L) :
    GeoLib.same_side_interior C1 B1 A1 A2 B2 C2 L :=
  @PrimitiveSymmetryAxioms.same_side_interior_swap_1 Pt _ _ A1 B1 C1 A2 B2 C2 L h
theorem same_side_interior_swap_2 [PrimitiveSymmetryAxioms Pt] {A1 B1 C1 A2 B2 C2 : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.same_side_interior A1 B1 C1 A2 B2 C2 L) :
    GeoLib.same_side_interior A1 B1 C1 C2 B2 A2 L :=
  @PrimitiveSymmetryAxioms.same_side_interior_swap_2 Pt _ _ A1 B1 C1 A2 B2 C2 L h
theorem same_side_interior_line_comm [PrimitiveSymmetryAxioms Pt] {A1 B1 C1 A2 B2 C2 P Q : Pt}
    (h : GeoLib.same_side_interior A1 B1 C1 A2 B2 C2 (EuclidGeom.lineOf P Q)) :
    GeoLib.same_side_interior A1 B1 C1 A2 B2 C2 (EuclidGeom.lineOf Q P) := by
  rw [lineOf_comm Q P]; exact h

-- Quadrilateral cyclic and reversal symmetries (D4 dihedral group)
theorem parallelogram_cycle [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.parallelogram A B C D) :
    GeoLib.parallelogram B C D A :=
  @PrimitiveSymmetryAxioms.parallelogram_cycle Pt _ _ A B C D h
theorem parallelogram_rev [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.parallelogram A B C D) :
    GeoLib.parallelogram A D C B :=
  @PrimitiveSymmetryAxioms.parallelogram_rev Pt _ _ A B C D h
theorem rectangle_cycle [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.rectangle A B C D) :
    GeoLib.rectangle B C D A :=
  @PrimitiveSymmetryAxioms.rectangle_cycle Pt _ _ A B C D h
theorem rectangle_rev [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.rectangle A B C D) :
    GeoLib.rectangle A D C B :=
  @PrimitiveSymmetryAxioms.rectangle_rev Pt _ _ A B C D h
theorem rhombus_cycle [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.rhombus A B C D) :
    GeoLib.rhombus B C D A :=
  @PrimitiveSymmetryAxioms.rhombus_cycle Pt _ _ A B C D h
theorem rhombus_rev [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.rhombus A B C D) :
    GeoLib.rhombus A D C B :=
  @PrimitiveSymmetryAxioms.rhombus_rev Pt _ _ A B C D h
theorem square_cycle [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.square A B C D) :
    GeoLib.square B C D A :=
  @PrimitiveSymmetryAxioms.square_cycle Pt _ _ A B C D h
theorem square_rev [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.square A B C D) :
    GeoLib.square A D C B :=
  @PrimitiveSymmetryAxioms.square_rev Pt _ _ A B C D h
theorem convex_quad_cycle [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.convex_quad A B C D) :
    GeoLib.convex_quad B C D A :=
  @PrimitiveSymmetryAxioms.convex_quad_cycle Pt _ _ A B C D h
theorem convex_quad_rev [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.convex_quad A B C D) :
    GeoLib.convex_quad A D C B :=
  @PrimitiveSymmetryAxioms.convex_quad_rev Pt _ _ A B C D h

-- ── 4. Auxiliary construction existence wrappers ─────────────────────────────

theorem exists_circle_centre [ConstructionAxioms Pt] (W : EuclidGeom.Circle Pt) :
    ∃ O : Pt, GeoLib.isCentre O W :=
  @ConstructionAxioms.exists_circle_centre Pt _ _ W
theorem exists_midpoint [ConstructionAxioms Pt] (A B : Pt) :
    ∃ M : Pt, GeoLib.midp M A B :=
  @ConstructionAxioms.exists_midpoint Pt _ _ A B
theorem exists_foot [ConstructionAxioms Pt] (P A B : Pt) (h : GeoLib.ncoll P A B) :
    ∃ F : Pt, GeoLib.coll A B F ∧ GeoLib.perp (EuclidGeom.lineOf P F) (EuclidGeom.lineOf A B) :=
  @ConstructionAxioms.exists_foot Pt _ _ P A B h
theorem exists_foot_line [ConstructionAxioms Pt] (P : Pt) (L : EuclidGeom.Line Pt)
    (hv : GeoLib.validLine L) (hn : ¬ GeoLib.onLine P L) :
    ∃ F : Pt, GeoLib.onLine F L ∧ GeoLib.perp (EuclidGeom.lineOf P F) L :=
  @ConstructionAxioms.exists_foot_line Pt _ _ P L hv hn
theorem exists_perp_bisector [ConstructionAxioms Pt] (A B : Pt) (h : A ≠ B) :
    ∃ L : EuclidGeom.Line Pt, GeoLib.isPerpBisector L A B :=
  @ConstructionAxioms.exists_perp_bisector Pt _ _ A B h
theorem exists_parallel_through [ConstructionAxioms Pt] (P : Pt) (L : EuclidGeom.Line Pt) (hv : GeoLib.validLine L) :
    ∃ K : EuclidGeom.Line Pt, GeoLib.onLine P K ∧ GeoLib.para K L :=
  @ConstructionAxioms.exists_parallel_through Pt _ _ P L hv
theorem exists_point_on_line [ConstructionAxioms Pt] (L : EuclidGeom.Line Pt) (hv : GeoLib.validLine L) :
    ∃ P : Pt, GeoLib.onLine P L :=
  @ConstructionAxioms.exists_point_on_line Pt _ _ L hv
theorem exists_point_on_line_ne [ConstructionAxioms Pt] (L : EuclidGeom.Line Pt) (Q : Pt) (hv : GeoLib.validLine L) :
    ∃ P : Pt, GeoLib.onLine P L ∧ P ≠ Q :=
  @ConstructionAxioms.exists_point_on_line_ne Pt _ _ L Q hv
theorem exists_extend [ConstructionAxioms Pt] (A B : Pt) (h : A ≠ B) :
    ∃ C : Pt, GeoLib.between A B C :=
  @ConstructionAxioms.exists_extend Pt _ _ A B h
theorem exists_perp_through [ConstructionAxioms Pt] (P : Pt) (L : EuclidGeom.Line Pt) (hv : GeoLib.validLine L) :
    ∃ K : EuclidGeom.Line Pt, GeoLib.onLine P K ∧ GeoLib.perp K L :=
  @ConstructionAxioms.exists_perp_through Pt _ _ P L hv
theorem exists_circle_center_point [ConstructionAxioms Pt] (O A : Pt) (h : O ≠ A) :
    ∃ W : EuclidGeom.Circle Pt, GeoLib.isCentre O W ∧ GeoLib.onCircle A W :=
  @ConstructionAxioms.exists_circle_center_point Pt _ _ O A h
theorem exists_reflect_point [ConstructionAxioms Pt] (P A : Pt) :
    ∃ Q : Pt, GeoLib.midp A P Q :=
  @ConstructionAxioms.exists_reflect_point Pt _ _ P A
theorem exists_intersection_lines [ConstructionAxioms Pt] (L1 L2 : EuclidGeom.Line Pt)
    (hv1 : GeoLib.validLine L1) (hv2 : GeoLib.validLine L2) (h : ¬ GeoLib.para L1 L2) :
    ∃ X : Pt, GeoLib.onLine X L1 ∧ GeoLib.onLine X L2 :=
  @ConstructionAxioms.exists_intersection_lines Pt _ _ L1 L2 hv1 hv2 h
theorem exists_intersection_line_circle [ConstructionAxioms Pt] (L : EuclidGeom.Line Pt) (W : EuclidGeom.Circle Pt) (P : Pt)
    (hL : GeoLib.onLine P L) (hW : GeoLib.inCircle P W) :
    ∃ X : Pt, GeoLib.onLine X L ∧ GeoLib.onCircle X W :=
  @ConstructionAxioms.exists_intersection_line_circle Pt _ _ L W P hL hW
theorem exists_intersection_ray_circle [ConstructionAxioms Pt] (A B : Pt) (W : EuclidGeom.Circle Pt)
    (hW : GeoLib.inCircle A W) (hne : A ≠ B) :
    ∃ X : Pt, GeoLib.onRay X (EuclidGeom.rayOf A B) ∧ GeoLib.onCircle X W :=
  @ConstructionAxioms.exists_intersection_ray_circle Pt _ _ A B W hW hne
theorem exists_point_on_segment_len [ConstructionAxioms Pt] (A B C D : Pt)
    (hgt : GeoLib.gt (EuclidGeom.segLen A B) (EuclidGeom.segLen C D)) (hne : C ≠ D) :
    ∃ G : Pt, GeoLib.between A G B ∧ GeoLib.cong A G C D :=
  @ConstructionAxioms.exists_point_on_segment_len Pt _ _ A B C D hgt hne
theorem exists_point_on_ray_len [ConstructionAxioms Pt] (A B C D : Pt) (h1 : A ≠ B) (h2 : C ≠ D) :
    ∃ G : Pt, GeoLib.onRay G (EuclidGeom.rayOf A B) ∧ GeoLib.cong A G C D ∧ G ≠ A :=
  @ConstructionAxioms.exists_point_on_ray_len Pt _ _ A B C D h1 h2
theorem exists_point_on_line_sameSide [ConstructionAxioms Pt] (L : EuclidGeom.Line Pt) (A B C : Pt)
    (hA : GeoLib.onLine A L) (hnB : ¬ GeoLib.onLine B L) (hnc : GeoLib.ncoll A B C) :
    ∃ Y : Pt, GeoLib.onLine Y L ∧ GeoLib.sameSide Y C (EuclidGeom.lineOf A B) ∧ GeoLib.ncoll Y A B :=
  @ConstructionAxioms.exists_point_on_line_sameSide Pt _ _ L A B C hA hnB hnc
theorem exists_point_on_line_ccw [ConstructionAxioms Pt] (L : EuclidGeom.Line Pt) (O A : Pt)
    (hA : GeoLib.onLine A L) (hnO : ¬ GeoLib.onLine O L) :
    ∃ T : Pt, GeoLib.onLine T L ∧ GeoLib.ccw O A T ∧ T ≠ A :=
  @ConstructionAxioms.exists_point_on_line_ccw Pt _ _ L O A hA hnO
theorem exists_translation [ConstructionAxioms Pt] (O1 O2 : Pt) :
    ∃ T : EuclidGeom.Transform Pt, GeoLib.translationTransform T ∧ GeoLib.isometry T ∧ GeoLib.pointImage O2 T O1 :=
  @ConstructionAxioms.exists_translation Pt _ _ O1 O2
theorem exists_image_point [ConstructionAxioms Pt] (T : EuclidGeom.Transform Pt) (P : Pt) :
    ∃ P1 : Pt, GeoLib.pointImage P1 T P :=
  @ConstructionAxioms.exists_image_point Pt _ _ T P
theorem exists_image_circle [ConstructionAxioms Pt] (T : EuclidGeom.Transform Pt) (W : EuclidGeom.Circle Pt) :
    ∃ W1 : EuclidGeom.Circle Pt, GeoLib.circleImage W1 T W :=
  @ConstructionAxioms.exists_image_circle Pt _ _ T W
theorem exists_positive_homothety [ConstructionAxioms Pt] (O A B : Pt) (h1 : O ≠ A) (h2 : O ≠ B) :
    ∃ H : EuclidGeom.Transform Pt, GeoLib.radiusHomothety H O A B :=
  @ConstructionAxioms.exists_positive_homothety Pt _ _ O A B h1 h2
theorem exists_compose_transform [ConstructionAxioms Pt] (T1 T2 : EuclidGeom.Transform Pt) :
    ∃ U : EuclidGeom.Transform Pt, GeoLib.compositionOf U T1 T2 :=
  @ConstructionAxioms.exists_compose_transform Pt _ _ T1 T2
theorem exists_point_at_angle_same_side [ConstructionAxioms Pt] (V U P Q R S : Pt)
    (h1 : GeoLib.ncoll V U S) (h2 : GeoLib.ncoll P Q R) :
    ∃ X : Pt, GeoLib.eqangle X V U P Q R ∧ GeoLib.sameSide X S (EuclidGeom.lineOf V U) ∧ X ≠ V :=
  @ConstructionAxioms.exists_point_at_angle_same_side Pt _ _ V U P Q R S h1 h2

-- ── 5. Primitive incidence/order projections & exhaustive case splits ────────

theorem onLine_lineOf_left [PrimitiveSymmetryAxioms Pt] {A B : Pt} (h : A ≠ B) :
    GeoLib.onLine A (EuclidGeom.lineOf A B) :=
  @PrimitiveSymmetryAxioms.onLine_lineOf_left Pt _ _ A B h
theorem onLine_lineOf_right [PrimitiveSymmetryAxioms Pt] {A B : Pt} (h : A ≠ B) :
    GeoLib.onLine B (EuclidGeom.lineOf A B) :=
  @PrimitiveSymmetryAxioms.onLine_lineOf_right Pt _ _ A B h
theorem validLine_of_onLine [PrimitiveSymmetryAxioms Pt] {P : Pt} {L : EuclidGeom.Line Pt} (h : GeoLib.onLine P L) :
    GeoLib.validLine L :=
  @PrimitiveSymmetryAxioms.validLine_of_onLine Pt _ _ P L h
theorem validLine_of_perp_left [PrimitiveSymmetryAxioms Pt] {L1 L2 : EuclidGeom.Line Pt} (h : GeoLib.perp L1 L2) :
    GeoLib.validLine L1 :=
  @PrimitiveSymmetryAxioms.validLine_of_perp_left Pt _ _ L1 L2 h
theorem validLine_of_para_left [PrimitiveSymmetryAxioms Pt] {L1 L2 : EuclidGeom.Line Pt} (h : GeoLib.para L1 L2) :
    GeoLib.validLine L1 :=
  @PrimitiveSymmetryAxioms.validLine_of_para_left Pt _ _ L1 L2 h
theorem between_ne_12 [PrimitiveSymmetryAxioms Pt] {A B C : Pt} (h : GeoLib.between A B C) :
    A ≠ B :=
  @PrimitiveSymmetryAxioms.between_ne_12 Pt _ _ A B C h
theorem between_ne_23 [PrimitiveSymmetryAxioms Pt] {A B C : Pt} (h : GeoLib.between A B C) :
    B ≠ C :=
  @PrimitiveSymmetryAxioms.between_ne_23 Pt _ _ A B C h
theorem between_ne_13 [PrimitiveSymmetryAxioms Pt] {A B C : Pt} (h : GeoLib.between A B C) :
    A ≠ C :=
  @PrimitiveSymmetryAxioms.between_ne_13 Pt _ _ A B C h
theorem between_coll [PrimitiveSymmetryAxioms Pt] {A B C : Pt} (h : GeoLib.between A B C) :
    GeoLib.coll A B C :=
  @PrimitiveSymmetryAxioms.between_coll Pt _ _ A B C h
theorem midp_between_of_ne [PrimitiveSymmetryAxioms Pt] {M A B : Pt} (h : GeoLib.midp M A B) (hne : A ≠ B) :
    GeoLib.between A M B :=
  @PrimitiveSymmetryAxioms.midp_between_of_ne Pt _ _ M A B h hne
theorem coll_three_between [PrimitiveSymmetryAxioms Pt] {A B C : Pt} (h : GeoLib.coll A B C) :
    GeoLib.between_inclusive A B C ∨ GeoLib.between_inclusive B A C ∨ GeoLib.between_inclusive A C B :=
  @PrimitiveSymmetryAxioms.coll_three_between Pt _ _ A B C h
theorem coll_five_positions [PrimitiveSymmetryAxioms Pt] {A B M : Pt} (h : GeoLib.coll A B M) (hne : A ≠ B) :
    GeoLib.between B A M ∨ GeoLib.same_point A M ∨ GeoLib.between A M B ∨
      GeoLib.same_point B M ∨ GeoLib.between A B M :=
  @PrimitiveSymmetryAxioms.coll_five_positions Pt _ _ A B M h hne
theorem rectangle_def_intro_builtin [PrimitiveSymmetryAxioms Pt] {A B C D : Pt}
    (h1 : GeoLib.parallelogram A B C D)
    (h2 : GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) :
    GeoLib.rectangle A B C D :=
  @PrimitiveSymmetryAxioms.rectangle_def_intro_builtin Pt _ _ A B C D h1 h2
theorem rhombus_def_intro_builtin [PrimitiveSymmetryAxioms Pt] {A B C D : Pt}
    (h1 : GeoLib.parallelogram A B C D)
    (h2 : GeoLib.cong A B B C) :
    GeoLib.rhombus A B C D :=
  @PrimitiveSymmetryAxioms.rhombus_def_intro_builtin Pt _ _ A B C D h1 h2
theorem simtri_intro [PrimitiveSymmetryAxioms Pt] {A B C D E F : Pt}
    (hnc1 : GeoLib.ncoll A B C) (hnc2 : GeoLib.ncoll D E F)
    (heq1 : GeoLib.eqangle B A C E D F) (heq2 : GeoLib.eqangle A B C D E F)
    (heq3 : GeoLib.eqangle B C A E F D)
    (hr1 : GeoLib.eqratio A B D E B C E F) (hr2 : GeoLib.eqratio B C E F C A F D) :
    GeoLib.simtri A B C D E F :=
  @PrimitiveSymmetryAxioms.simtri_intro Pt _ _ A B C D E F hnc1 hnc2 heq1 heq2 heq3 hr1 hr2
theorem congtri_ncoll_left [PrimitiveSymmetryAxioms Pt] {A B C D E F : Pt} (h : GeoLib.congtri A B C D E F) :
    GeoLib.ncoll A B C :=
  @PrimitiveSymmetryAxioms.congtri_ncoll_left Pt _ _ A B C D E F h
theorem parallelogram_ncoll_123 [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.parallelogram A B C D) :
    GeoLib.ncoll A B C :=
  @PrimitiveSymmetryAxioms.parallelogram_ncoll_123 Pt _ _ A B C D h
theorem ccw_ncoll [PrimitiveSymmetryAxioms Pt] {A B C : Pt} (h : GeoLib.ccw A B C) :
    GeoLib.ncoll A B C :=
  @PrimitiveSymmetryAxioms.ccw_ncoll Pt _ _ A B C h
theorem isPerpBisector_ne [PrimitiveSymmetryAxioms Pt] {L : EuclidGeom.Line Pt} {A B : Pt}
    (h : GeoLib.isPerpBisector L A B) : A ≠ B :=
  @PrimitiveSymmetryAxioms.isPerpBisector_ne Pt _ _ L A B h
theorem alternate_interior_ne_12 [PrimitiveSymmetryAxioms Pt] {A B C D E F : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.alternate_interior A B C D E F L) : A ≠ B :=
  @PrimitiveSymmetryAxioms.alternate_interior_ne_12 Pt _ _ A B C D E F L h
theorem convexQuad_ncoll_123 [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.convex_quad A B C D) :
    GeoLib.ncoll A B C :=
  @PrimitiveSymmetryAxioms.convexQuad_ncoll_123 Pt _ _ A B C D h
theorem convexQuad_not_sameSide_24_13 [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.convex_quad A B C D) :
    ¬ GeoLib.sameSide B D (EuclidGeom.lineOf A C) :=
  @PrimitiveSymmetryAxioms.convexQuad_not_sameSide_24_13 Pt _ _ A B C D h
theorem quad_ne_12_trapezoid [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.trapezoid A B C D) : A ≠ B :=
  @PrimitiveSymmetryAxioms.quad_ne_12_trapezoid Pt _ _ A B C D h
theorem quad_ne_23_trapezoid [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.trapezoid A B C D) : B ≠ C :=
  @PrimitiveSymmetryAxioms.quad_ne_23_trapezoid Pt _ _ A B C D h
theorem quad_ne_34_trapezoid [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.trapezoid A B C D) : C ≠ D :=
  @PrimitiveSymmetryAxioms.quad_ne_34_trapezoid Pt _ _ A B C D h
theorem quad_ne_41_trapezoid [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.trapezoid A B C D) : D ≠ A :=
  @PrimitiveSymmetryAxioms.quad_ne_41_trapezoid Pt _ _ A B C D h
theorem quad_ne_13_trapezoid [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.trapezoid A B C D) : A ≠ C :=
  @PrimitiveSymmetryAxioms.quad_ne_13_trapezoid Pt _ _ A B C D h
theorem quad_ne_24_trapezoid [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.trapezoid A B C D) : B ≠ D :=
  @PrimitiveSymmetryAxioms.quad_ne_24_trapezoid Pt _ _ A B C D h

theorem real_trichotomy (x y : ℝ) : x = y ∨ GeoLib.gt x y ∨ GeoLib.gt y x := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact Or.inr (Or.inr hlt)
  · exact Or.inl heq
  · exact Or.inr (Or.inl hgt)

theorem segLen_trichotomy (A B C D : Pt) :
    GeoLib.cong A B C D ∨
      GeoLib.gt (EuclidGeom.segLen A B) (EuclidGeom.segLen C D) ∨
      GeoLib.gt (EuclidGeom.segLen C D) (EuclidGeom.segLen A B) :=
  real_trichotomy (EuclidGeom.segLen A B) (EuclidGeom.segLen C D)

theorem angle_trichotomy {A B C D E F : Pt}
    (h1 : A ≠ B) (h2 : B ≠ C) (h3 : D ≠ E) (h4 : E ≠ F) :
    GeoLib.eqangle A B C D E F ∨
      GeoLib.gt (EuclidGeom.angMeasure A B C) (EuclidGeom.angMeasure D E F) ∨
      GeoLib.gt (EuclidGeom.angMeasure D E F) (EuclidGeom.angMeasure A B C) := by
  rcases real_trichotomy (EuclidGeom.angMeasure A B C) (EuclidGeom.angMeasure D E F) with heq | hgt | hlt
  · exact Or.inl ⟨h1, h2, h3, h4, heq⟩
  · exact Or.inr (Or.inl hgt)
  · exact Or.inr (Or.inr hlt)

-- ── 6. Synthetically PROVED non-degeneracy, incidence & geometry helpers ─────
--    (Track 3A: derived directly from `[CoreAxioms Pt]`, zero extra axioms!)

theorem coll_refl_12 [CoreStatementAxioms Pt] (A B : Pt) : GeoLib.coll A A B :=
  CoreStatementAxioms.same_point_collinear A A B rfl

theorem coll_refl_13 [CoreAxioms Pt] (A B : Pt) : GeoLib.coll A B A :=
  coll_swap_23 (coll_refl_12 A B)

theorem coll_refl_23 [CoreAxioms Pt] (A B : Pt) : GeoLib.coll A B B :=
  coll_swap_12 (coll_refl_13 B A)

theorem not_between_self [PrimitiveSymmetryAxioms Pt] (A B : Pt) : ¬ GeoLib.between A B A :=
  fun h => between_ne_13 h rfl

theorem ncoll_ne_12 [CoreStatementAxioms Pt] {A B C : Pt} (h : GeoLib.ncoll A B C) : A ≠ B :=
  (CoreStatementAxioms.ncoll_distinct A B C h).1

theorem ncoll_ne_23 [CoreStatementAxioms Pt] {A B C : Pt} (h : GeoLib.ncoll A B C) : B ≠ C :=
  (CoreStatementAxioms.ncoll_distinct A B C h).2.1

theorem ncoll_ne_13 [CoreStatementAxioms Pt] {A B C : Pt} (h : GeoLib.ncoll A B C) : A ≠ C :=
  Ne.symm (CoreStatementAxioms.ncoll_distinct A B C h).2.2

theorem gt_segLen_zero_ne [CoreStatementAxioms Pt] {A B : Pt}
    (h : GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)) : A ≠ B :=
  CoreStatementAxioms.positive_length_distinct A B h

theorem ne_gt_segLen_zero [CoreStatementAxioms Pt] {A B : Pt} (h : A ≠ B) :
    GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ) :=
  CoreStatementAxioms.distinct_points_positive_length A B h

theorem cong_ne_right [CoreStatementAxioms Pt] {A B C D : Pt}
    (h : GeoLib.cong A B C D) (hne : A ≠ B) : C ≠ D := by
  have hpos := ne_gt_segLen_zero hne
  unfold GeoLib.cong at h
  rw [h] at hpos
  exact gt_segLen_zero_ne hpos

theorem cong_ne_left [CoreStatementAxioms Pt] {A B C D : Pt}
    (h : GeoLib.cong A B C D) (hne : C ≠ D) : A ≠ B :=
  cong_ne_right h.symm hne

theorem midp_coll [CoreStatementAxioms Pt] {M A B : Pt} (h : GeoLib.midp M A B) :
    GeoLib.coll A M B :=
  (CoreStatementAxioms.midpoint_def M A B h).2.1

theorem midp_cong [CoreAxioms Pt] {M A B : Pt} (h : GeoLib.midp M A B) :
    GeoLib.cong A M M B :=
  cong_swap_rhs (CoreStatementAxioms.midpoint_def M A B h).1

theorem midp_ne_of_ne_left [CoreStatementAxioms Pt] {M A B : Pt}
    (h : GeoLib.midp M A B) (hne : A ≠ M) : A ≠ B := by
  intro hAB
  have h2 : EuclidGeom.segLen A B = EuclidGeom.segLen A M * 2 :=
    (CoreStatementAxioms.midpoint_def M A B h).2.2
  have hz : EuclidGeom.segLen A B = 0 := same_point_segLen_zero hAB
  have hpos : EuclidGeom.segLen A M > 0 := ne_gt_segLen_zero hne
  have ham0 : EuclidGeom.segLen A M = 0 := by
    linear_combination (1 / 2 : ℝ) * hz - (1 / 2 : ℝ) * h2
  exact pos_eq_zero_false hpos ham0

theorem simtri_ncoll_left [CoreStatementAxioms Pt] {A B C D E F : Pt}
    (h : GeoLib.simtri A B C D E F) : GeoLib.ncoll A B C :=
  (CoreStatementAxioms.simtri_noncollinear A B C D E F h).1

theorem simtri_ncoll_right [CoreStatementAxioms Pt] {A B C D E F : Pt}
    (h : GeoLib.simtri A B C D E F) : GeoLib.ncoll D E F :=
  (CoreStatementAxioms.simtri_noncollinear A B C D E F h).2

theorem congtri_ncoll_right [PrimitiveSymmetryAxioms Pt] {A B C D E F : Pt}
    (h : GeoLib.congtri A B C D E F) : GeoLib.ncoll D E F :=
  congtri_ncoll_left (congtri_symm h)

theorem rectangle_ncoll_123 [CoreAxioms Pt] {A B C D : Pt} (h : GeoLib.rectangle A B C D) :
    GeoLib.ncoll A B C :=
  parallelogram_ncoll_123 (CoreStatementAxioms.rectangle_def_c1 A B C D h)

theorem rhombus_ncoll_123 [CoreAxioms Pt] {A B C D : Pt} (h : GeoLib.rhombus A B C D) :
    GeoLib.ncoll A B C :=
  parallelogram_ncoll_123 (CoreStatementAxioms.rhombus_def A B C D h).1

theorem square_ncoll_123 [CoreAxioms Pt] {A B C D : Pt} (h : GeoLib.square A B C D) :
    GeoLib.ncoll A B C :=
  parallelogram_ncoll_123 (CoreStatementAxioms.square_def_c1 A B C D h)

theorem quad_ne_12_parallelogram [CoreAxioms Pt] {A B C D : Pt} (h : GeoLib.parallelogram A B C D) : A ≠ B :=
  ncoll_ne_12 (parallelogram_ncoll_123 h)
theorem quad_ne_13_parallelogram [CoreAxioms Pt] {A B C D : Pt} (h : GeoLib.parallelogram A B C D) : A ≠ C :=
  ncoll_ne_13 (parallelogram_ncoll_123 h)
theorem quad_ne_12_rectangle [CoreAxioms Pt] {A B C D : Pt} (h : GeoLib.rectangle A B C D) : A ≠ B :=
  ncoll_ne_12 (rectangle_ncoll_123 h)
theorem quad_ne_13_rectangle [CoreAxioms Pt] {A B C D : Pt} (h : GeoLib.rectangle A B C D) : A ≠ C :=
  ncoll_ne_13 (rectangle_ncoll_123 h)
theorem quad_ne_12_rhombus [CoreAxioms Pt] {A B C D : Pt} (h : GeoLib.rhombus A B C D) : A ≠ B :=
  ncoll_ne_12 (rhombus_ncoll_123 h)
theorem quad_ne_13_rhombus [CoreAxioms Pt] {A B C D : Pt} (h : GeoLib.rhombus A B C D) : A ≠ C :=
  ncoll_ne_13 (rhombus_ncoll_123 h)
theorem quad_ne_12_square [CoreAxioms Pt] {A B C D : Pt} (h : GeoLib.square A B C D) : A ≠ B :=
  ncoll_ne_12 (square_ncoll_123 h)
theorem quad_ne_13_square [CoreAxioms Pt] {A B C D : Pt} (h : GeoLib.square A B C D) : A ≠ C :=
  ncoll_ne_13 (square_ncoll_123 h)

omit [EuclidGeom Pt] in
theorem ne_of_same_point_ne {A B C : Pt} (h1 : GeoLib.same_point A B) (h2 : B ≠ C) : A ≠ C := by
  unfold GeoLib.same_point at h1
  rw [h1]
  exact h2

theorem validLine_lineOf [PrimitiveSymmetryAxioms Pt] {A B : Pt} (h : A ≠ B) :
    GeoLib.validLine (EuclidGeom.lineOf A B) :=
  validLine_of_onLine (onLine_lineOf_left h)

theorem validLine_of_perp_right [PrimitiveSymmetryAxioms Pt] {L1 L2 : EuclidGeom.Line Pt}
    (h : GeoLib.perp L1 L2) : GeoLib.validLine L2 :=
  validLine_of_perp_left (perp_symm h)

theorem validLine_of_para_right [PrimitiveSymmetryAxioms Pt] {L1 L2 : EuclidGeom.Line Pt}
    (h : GeoLib.para L1 L2) : GeoLib.validLine L2 :=
  validLine_of_para_left (para_symm h)

theorem validLine_of_para_strict_left [PrimitiveSymmetryAxioms Pt] {L1 L2 : EuclidGeom.Line Pt}
    (h : GeoLib.para_strict L1 L2) : GeoLib.validLine L1 :=
  validLine_of_para_left (para_strict_to_general h)

theorem validLine_of_para_strict_right [PrimitiveSymmetryAxioms Pt] {L1 L2 : EuclidGeom.Line Pt}
    (h : GeoLib.para_strict L1 L2) : GeoLib.validLine L2 :=
  validLine_of_para_right (para_strict_to_general h)

theorem validLine_of_isAngleBisector [CoreAxioms Pt] {L : EuclidGeom.Line Pt} {A B C : Pt}
    (h : GeoLib.isAngleBisector L A B C) : GeoLib.validLine L :=
  validLine_of_onLine (CoreStatementAxioms.angle_bisector_def L A B C h)

theorem validLine_of_isPerpBisector [CoreAxioms Pt] {L : EuclidGeom.Line Pt} {A B : Pt}
    (h : GeoLib.isPerpBisector L A B) : GeoLib.validLine L := by
  obtain ⟨M, hM⟩ := exists_midpoint A B
  exact validLine_of_onLine (CoreStatementAxioms.perp_bisector_def L A B M h hM)

theorem onCircle_ne_centre [CoreStatementAxioms Pt] {A O : Pt} {W : EuclidGeom.Circle Pt}
    (h1 : GeoLib.onCircle A W) (h2 : GeoLib.isCentre O W) : A ≠ O :=
  Ne.symm (CoreStatementAxioms.circle_interior_boundary_distinct W O A
    (CoreStatementAxioms.circle_center_inside O W h2) h1)

theorem validLine_of_tangent [CoreAxioms Pt] {L : EuclidGeom.Line Pt} {W : EuclidGeom.Circle Pt} {T : Pt}
    (h : GeoLib.tangent L W T) : GeoLib.validLine L := by
  obtain ⟨O, hO⟩ := exists_circle_centre W
  have hT : GeoLib.onCircle T W := CoreStatementAxioms.tangent_def L W T h
  have hOT : O ≠ T := Ne.symm (onCircle_ne_centre hT hO)
  exact validLine_of_perp_left (CoreStatementAxioms.tangent_property_perp_radius L W T O hOT h hO)

theorem isAngleBisector_ncoll [CoreStatementAxioms Pt] {L : EuclidGeom.Line Pt} {A B C : Pt}
    (h : GeoLib.isAngleBisector L A B C) : GeoLib.ncoll A B C :=
  CoreStatementAxioms.angle_bisector_ncoll L A B C h

theorem right_angle_ncoll [CoreStatementAxioms Pt] {A B C : Pt}
    (h : EuclidGeom.angMeasure A B C = (90 : ℝ)) : GeoLib.ncoll A B C :=
  CoreStatementAxioms.angle_range_noncollinear A B C
    (by unfold GeoLib.gt; rw [h]; exact (by norm_num : (90 : ℝ) > 0))
    (by unfold GeoLib.gt; rw [h]; exact (by norm_num : (180 : ℝ) > 90))

theorem not_sameSide_inclusive_ncoll_1 [CoreStatementAxioms Pt] {A C B D : Pt}
    (h : ¬ GeoLib.sameSide_inclusive A C (EuclidGeom.lineOf B D)) : GeoLib.ncoll A B D :=
  (CoreStatementAxioms.opposite_side_strict_noncollinear A C B D h).1

theorem not_sameSide_inclusive_ncoll_2 [CoreStatementAxioms Pt] {A C B D : Pt}
    (h : ¬ GeoLib.sameSide_inclusive A C (EuclidGeom.lineOf B D)) : GeoLib.ncoll C B D :=
  (CoreStatementAxioms.opposite_side_strict_noncollinear A C B D h).2

theorem para_strict_ne_left [CoreStatementAxioms Pt] {A B C D : Pt}
    (h : GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) : A ≠ B :=
  ncoll_ne_12 (CoreStatementAxioms.para_strict_noncollinear A B C D h).1

theorem para_strict_ne_right [CoreAxioms Pt] {A B C D : Pt}
    (h : GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) : C ≠ D :=
  para_strict_ne_left (para_strict_symm h)

theorem perp_line_ne_left [CoreAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.perp (EuclidGeom.lineOf A B) L) : A ≠ B := by
  have hv : GeoLib.validLine L := validLine_of_perp_right h
  obtain ⟨P, hP⟩ := exists_point_on_line L hv
  obtain ⟨Q, hQ, hQP⟩ := exists_point_on_line_ne L P hv
  have hPQ : GeoLib.perp (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf A B) :=
    CoreStatementAxioms.perpendicular_line_segment L (EuclidGeom.lineOf A B) P Q (Ne.symm hQP) hP hQ (perp_symm h)
  exact (CoreStatementAxioms.perp_endpoints_distinct P Q A B hPQ).2

theorem perp_line_ne_right [CoreAxioms Pt] {L : EuclidGeom.Line Pt} {A B : Pt}
    (h : GeoLib.perp L (EuclidGeom.lineOf A B)) : A ≠ B :=
  perp_line_ne_left (perp_symm h)

theorem tangent_ne [CoreAxioms Pt] {P T : Pt} {W : EuclidGeom.Circle Pt}
    (h : GeoLib.tangent (EuclidGeom.lineOf P T) W T) : P ≠ T := by
  obtain ⟨O, hO⟩ := exists_circle_centre W
  have hT : GeoLib.onCircle T W := CoreStatementAxioms.tangent_def (EuclidGeom.lineOf P T) W T h
  have hOT : O ≠ T := Ne.symm (onCircle_ne_centre hT hO)
  exact perp_line_ne_left (CoreStatementAxioms.tangent_property_perp_radius (EuclidGeom.lineOf P T) W T O hOT h hO)

theorem alternate_interior_ne_23 [PrimitiveSymmetryAxioms Pt] {A B C D E F : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.alternate_interior A B C D E F L) : B ≠ C :=
  Ne.symm (alternate_interior_ne_12 (alternate_interior_swap_1 h))

theorem alternate_interior_ne_45 [PrimitiveSymmetryAxioms Pt] {A B C D E F : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.alternate_interior A B C D E F L) : D ≠ E :=
  alternate_interior_ne_12 (alternate_interior_symm h)

theorem alternate_interior_ne_56 [PrimitiveSymmetryAxioms Pt] {A B C D E F : Pt} {L : EuclidGeom.Line Pt}
    (h : GeoLib.alternate_interior A B C D E F L) : E ≠ F :=
  alternate_interior_ne_23 (alternate_interior_symm h)

theorem eqangle_ne_12 {A B C D E F : Pt} (h : GeoLib.eqangle A B C D E F) : A ≠ B := h.1
theorem eqangle_ne_23 {A B C D E F : Pt} (h : GeoLib.eqangle A B C D E F) : B ≠ C := h.2.1
theorem eqangle_ne_45 {A B C D E F : Pt} (h : GeoLib.eqangle A B C D E F) : D ≠ E := h.2.2.1
theorem eqangle_ne_56 {A B C D E F : Pt} (h : GeoLib.eqangle A B C D E F) : E ≠ F := h.2.2.2.1

theorem eqangle_of_both_90 [CoreStatementAxioms Pt] {A B C D E F : Pt}
    (h1 : EuclidGeom.angMeasure A B C = (90 : ℝ))
    (h2 : EuclidGeom.angMeasure D E F = (90 : ℝ)) :
    GeoLib.eqangle A B C D E F :=
  have hnc1 := right_angle_ncoll h1
  have hnc2 := right_angle_ncoll h2
  ⟨ncoll_ne_12 hnc1, ncoll_ne_23 hnc1, ncoll_ne_12 hnc2, ncoll_ne_23 hnc2, h1.trans h2.symm⟩

theorem convexQuad_ncoll_234 [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.convex_quad A B C D) :
    GeoLib.ncoll B C D :=
  convexQuad_ncoll_123 (convex_quad_cycle h)

theorem convexQuad_ncoll_341 [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.convex_quad A B C D) :
    GeoLib.ncoll C D A :=
  convexQuad_ncoll_123 (convex_quad_cycle (convex_quad_cycle h))

theorem convexQuad_ncoll_412 [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.convex_quad A B C D) :
    GeoLib.ncoll D A B :=
  convexQuad_ncoll_123 (convex_quad_cycle (convex_quad_cycle (convex_quad_cycle h)))

theorem convexQuad_not_sameSide_13_24 [PrimitiveSymmetryAxioms Pt] {A B C D : Pt} (h : GeoLib.convex_quad A B C D) :
    ¬ GeoLib.sameSide A C (EuclidGeom.lineOf B D) :=
  not_sameSide_symm (convexQuad_not_sameSide_24_13 (convex_quad_cycle h))

theorem coll_trans_ne [CoreAxioms Pt] {A B C D : Pt}
    (h1 : GeoLib.coll A B C) (h2 : GeoLib.coll B C D) (hne : B ≠ C) :
    GeoLib.coll A B D :=
  coll_swap_12 (CoreStatementAxioms.collinear_transitive B C A D (coll_swap_23 (coll_swap_12 h1)) h2 (ne_gt_segLen_zero hne))

theorem ncoll_coll_ne [CoreAxioms Pt] {A B C H : Pt}
    (h1 : GeoLib.ncoll A B C) (h2 : GeoLib.coll B H C) : A ≠ H := by
  intro hAH
  subst hAH
  exact h1 (coll_swap_12 h2)

theorem ncoll_transfer_coll_ne [CoreAxioms Pt] {A B C D : Pt}
    (h1 : GeoLib.ncoll A B C) (h2 : GeoLib.coll B C D) (hne : B ≠ D) :
    GeoLib.ncoll A B D := by
  intro hc
  have h1' : GeoLib.coll B D A := coll_swap_23 (coll_swap_12 hc)
  have h2' : GeoLib.coll B D C := coll_swap_23 h2
  have hBC : GeoLib.coll B A C := CoreStatementAxioms.collinear_transitive B D A C h1' h2' (ne_gt_segLen_zero hne)
  exact h1 (coll_swap_12 hBC)

theorem ncoll_transfer_between_left [CoreAxioms Pt] {A B C D : Pt}
    (h1 : GeoLib.ncoll A B C) (h2 : GeoLib.between B D C) : GeoLib.ncoll A B D :=
  ncoll_transfer_coll_ne h1 (coll_swap_23 (between_coll h2)) (between_ne_12 h2)

theorem ncoll_transfer_between_right [CoreAxioms Pt] {A B C D : Pt}
    (h1 : GeoLib.ncoll A B C) (h2 : GeoLib.between B D C) : GeoLib.ncoll A D C :=
  ncoll_swap_23 (ncoll_transfer_between_left (ncoll_swap_23 h1) (between_symm h2))

theorem coll_of_onLine_lineOf [CoreAxioms Pt] {P A B : Pt}
    (h : GeoLib.onLine P (EuclidGeom.lineOf A B)) : GeoLib.coll A B P := by
  by_cases hAB : A = B
  · subst hAB; exact coll_refl_12 A P
  · exact CoreStatementAxioms.line_membership_collinear (EuclidGeom.lineOf A B) A B P
      (onLine_lineOf_left hAB) (onLine_lineOf_right hAB) h hAB

theorem not_onLine_lineOf_of_ncoll [CoreAxioms Pt] {P A B : Pt}
    (h : GeoLib.ncoll P A B) : ¬ GeoLib.onLine P (EuclidGeom.lineOf A B) :=
  fun hon => h (coll_swap_12 (coll_swap_23 (coll_of_onLine_lineOf hon)))

theorem not_between_of_onRay [CoreStatementAxioms Pt] {A B G : Pt}
    (h : GeoLib.onRay G (EuclidGeom.rayOf A B)) : ¬ GeoLib.between G A B :=
  (CoreStatementAxioms.onRay_collinear_forward A B G h).2

-- Helper: line equality from collinear points on a non-degenerate line
private theorem lineOf_eq_of_coll [CoreAxioms Pt] {A B C D : Pt}
    (hAB : A ≠ B) (hC : GeoLib.coll A B C) (hD : GeoLib.coll A B D) (hCD : C ≠ D) :
    EuclidGeom.lineOf A B = EuclidGeom.lineOf C D := by
  have h1 : GeoLib.onLine C (EuclidGeom.lineOf A B) :=
    CoreStatementAxioms.line_membership_from_collinear (EuclidGeom.lineOf A B) A B C
      (onLine_lineOf_left hAB) (onLine_lineOf_right hAB) hC hAB
  have h2 : GeoLib.onLine D (EuclidGeom.lineOf A B) :=
    CoreStatementAxioms.line_membership_from_collinear (EuclidGeom.lineOf A B) A B D
      (onLine_lineOf_left hAB) (onLine_lineOf_right hAB) hD hAB
  exact PrimitiveSymmetryAxioms.line_eq_of_onLine h1 h2 hCD

theorem perp_coll_replace_right [CoreAxioms Pt] {L : EuclidGeom.Line Pt} {A B C D : Pt}
    (h1 : GeoLib.perp L (EuclidGeom.lineOf A B))
    (h2 : GeoLib.coll A B C) (h3 : GeoLib.coll A B D) (hne : C ≠ D) :
    GeoLib.perp L (EuclidGeom.lineOf C D) := by
  have hAB : A ≠ B := perp_line_ne_right h1
  rwa [← lineOf_eq_of_coll hAB h2 h3 hne]

theorem perp_coll_replace_left [CoreAxioms Pt] {L : EuclidGeom.Line Pt} {A B C D : Pt}
    (h1 : GeoLib.perp (EuclidGeom.lineOf A B) L)
    (h2 : GeoLib.coll A B C) (h3 : GeoLib.coll A B D) (hne : C ≠ D) :
    GeoLib.perp (EuclidGeom.lineOf C D) L :=
  perp_symm (perp_coll_replace_right (perp_symm h1) h2 h3 hne)

theorem para_strict_coll_replace_right [CoreAxioms Pt] {L : EuclidGeom.Line Pt} {A B C D : Pt}
    (h1 : GeoLib.para_strict L (EuclidGeom.lineOf A B))
    (h2 : GeoLib.coll A B C) (h3 : GeoLib.coll A B D) (hne : C ≠ D) :
    GeoLib.para_strict L (EuclidGeom.lineOf C D) := by
  have hvL : GeoLib.validLine L := validLine_of_para_strict_left h1
  obtain ⟨P, hP⟩ := exists_point_on_line L hvL
  obtain ⟨Q, hQ, hQP⟩ := exists_point_on_line_ne L P hvL
  have hLeq : L = EuclidGeom.lineOf P Q := PrimitiveSymmetryAxioms.line_eq_of_onLine hP hQ (Ne.symm hQP)
  have h1' : GeoLib.para_strict (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf A B) := hLeq ▸ h1
  have hAB : A ≠ B := para_strict_ne_right h1'
  rwa [← lineOf_eq_of_coll hAB h2 h3 hne]

theorem para_strict_coll_replace_left [CoreAxioms Pt] {L : EuclidGeom.Line Pt} {A B C D : Pt}
    (h1 : GeoLib.para_strict (EuclidGeom.lineOf A B) L)
    (h2 : GeoLib.coll A B C) (h3 : GeoLib.coll A B D) (hne : C ≠ D) :
    GeoLib.para_strict (EuclidGeom.lineOf C D) L :=
  para_strict_symm (para_strict_coll_replace_right (para_strict_symm h1) h2 h3 hne)

theorem sameSide_coll_replace [CoreAxioms Pt] {P Q A B C D : Pt}
    (hss : GeoLib.sameSide P Q (EuclidGeom.lineOf A B))
    (hc1 : GeoLib.coll A B C) (hc2 : GeoLib.coll A B D) (hne : C ≠ D) :
    GeoLib.sameSide P Q (EuclidGeom.lineOf C D) := by
  have hAB : A ≠ B := ncoll_ne_12 (CoreStatementAxioms.same_side_noncollinear A B P Q hss).1
  rwa [← lineOf_eq_of_coll hAB hc1 hc2 hne]

theorem isPerpBisector_perp [CoreAxioms Pt] {L : EuclidGeom.Line Pt} {A B : Pt}
    (h : GeoLib.isPerpBisector L A B) : GeoLib.perp L (EuclidGeom.lineOf A B) := by
  have hAB : A ≠ B := isPerpBisector_ne h
  obtain ⟨M, hM⟩ := exists_midpoint A B
  have hML : GeoLib.onLine M L := CoreStatementAxioms.perp_bisector_def L A B M h hM
  obtain ⟨P, hPL, hPM⟩ := exists_point_on_line_ne L M (validLine_of_onLine hML)
  have hperp : GeoLib.perp (EuclidGeom.lineOf M P) (EuclidGeom.lineOf A B) :=
    CoreStatementAxioms.perp_bisector_property L A B M P hAB (Ne.symm hPM) h hM hPL
  have hLeq : L = EuclidGeom.lineOf M P := PrimitiveSymmetryAxioms.line_eq_of_onLine hML hPL (Ne.symm hPM)
  rwa [hLeq]

theorem not_onLine_of_para_ncoll [CoreAxioms Pt] {L : EuclidGeom.Line Pt} {A B C : Pt}
    (hA : GeoLib.onLine A L) (hpara : GeoLib.para L (EuclidGeom.lineOf B C)) (hnc : GeoLib.ncoll A B C) :
    ¬ GeoLib.onLine B L := by
  intro hB
  have hBC : B ≠ C := ncoll_ne_23 hnc
  have hLeq : L = EuclidGeom.lineOf B C :=
    PrimitiveSymmetryAxioms.para_eq_of_common_point hpara hB (onLine_lineOf_left hBC)
  have hA' : GeoLib.onLine A (EuclidGeom.lineOf B C) := hLeq ▸ hA
  exact hnc (coll_swap_12 (coll_swap_23 (coll_of_onLine_lineOf hA')))

theorem not_onLine_of_para_onLines_ncoll [CoreAxioms Pt] {L K : EuclidGeom.Line Pt} {A B C : Pt}
    (hA : GeoLib.onLine A L) (hB : GeoLib.onLine B K) (hC : GeoLib.onLine C K)
    (hpara : GeoLib.para L K) (hnc : GeoLib.ncoll A B C) :
    ¬ GeoLib.onLine B L := by
  have hKeq : K = EuclidGeom.lineOf B C := PrimitiveSymmetryAxioms.line_eq_of_onLine hB hC (ncoll_ne_23 hnc)
  exact not_onLine_of_para_ncoll hA (hKeq ▸ hpara) hnc

theorem para_strict_of_para_lineOf_ncoll [CoreAxioms Pt] {L : EuclidGeom.Line Pt} {A Y B C : Pt}
    (hA : GeoLib.onLine A L) (hY : GeoLib.onLine Y L) (hAY : A ≠ Y)
    (hpara : GeoLib.para L (EuclidGeom.lineOf B C)) (hnc : GeoLib.ncoll A B C) :
    GeoLib.para_strict (EuclidGeom.lineOf A Y) (EuclidGeom.lineOf B C) := by
  have hLeq : L = EuclidGeom.lineOf A Y := PrimitiveSymmetryAxioms.line_eq_of_onLine hA hY hAY
  have hp : GeoLib.para (EuclidGeom.lineOf A Y) (EuclidGeom.lineOf B C) := hLeq ▸ hpara
  rw [PrimitiveSymmetryAxioms.para_strict_iff]
  refine ⟨hp, ?_⟩
  rintro ⟨X, hX1, hX2⟩
  have heq : EuclidGeom.lineOf A Y = EuclidGeom.lineOf B C :=
    PrimitiveSymmetryAxioms.para_eq_of_common_point hp hX1 hX2
  have hA' : GeoLib.onLine A (EuclidGeom.lineOf B C) := heq ▸ (onLine_lineOf_left hAY)
  exact hnc (coll_swap_12 (coll_swap_23 (coll_of_onLine_lineOf hA')))

theorem para_strict_of_para_onLines_ncoll [CoreAxioms Pt] {L K : EuclidGeom.Line Pt} {A Y B C : Pt}
    (hA : GeoLib.onLine A L) (hY : GeoLib.onLine Y L) (hAY : A ≠ Y)
    (hB : GeoLib.onLine B K) (hC : GeoLib.onLine C K)
    (hpara : GeoLib.para L K) (hnc : GeoLib.ncoll A B C) :
    GeoLib.para_strict (EuclidGeom.lineOf A Y) (EuclidGeom.lineOf B C) := by
  have hKeq : K = EuclidGeom.lineOf B C := PrimitiveSymmetryAxioms.line_eq_of_onLine hB hC (ncoll_ne_23 hnc)
  exact para_strict_of_para_lineOf_ncoll hA hY hAY (hKeq ▸ hpara) hnc

theorem not_para_of_not_para_strict_ncoll [CoreAxioms Pt] {A B C D : Pt}
    (h1 : ¬ GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D))
    (h2 : GeoLib.ncoll A B C) :
    ¬ GeoLib.para (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D) := by
  intro hp
  apply h1
  rw [PrimitiveSymmetryAxioms.para_strict_iff]
  refine ⟨hp, ?_⟩
  rintro ⟨X, hX1, hX2⟩
  have heq : EuclidGeom.lineOf A B = EuclidGeom.lineOf C D :=
    PrimitiveSymmetryAxioms.para_eq_of_common_point hp hX1 hX2
  have hCD : C ≠ D := PrimitiveSymmetryAxioms.ne_of_validLine_lineOf (validLine_of_para_right hp)
  have hC : GeoLib.onLine C (EuclidGeom.lineOf A B) := heq ▸ onLine_lineOf_left hCD
  exact h2 (coll_of_onLine_lineOf hC)

theorem not_para_of_not_para_strict_ncoll_right [CoreAxioms Pt] {A B C D : Pt}
    (h1 : ¬ GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D))
    (h2 : GeoLib.ncoll C D A) :
    ¬ GeoLib.para (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D) :=
  not_para_symm (not_para_of_not_para_strict_ncoll (not_para_strict_symm h1) h2)

theorem not_para_of_para_ncoll [CoreAxioms Pt] {L : EuclidGeom.Line Pt} {A B C : Pt}
    (hpara : GeoLib.para L (EuclidGeom.lineOf A B)) (hnc : GeoLib.ncoll A B C) :
    ¬ GeoLib.para (EuclidGeom.lineOf B C) L := by
  intro hp
  have hBC_AB : GeoLib.para (EuclidGeom.lineOf B C) (EuclidGeom.lineOf A B) :=
    PrimitiveSymmetryAxioms.para_trans hp hpara
  have heq : EuclidGeom.lineOf B C = EuclidGeom.lineOf A B :=
    PrimitiveSymmetryAxioms.para_eq_of_common_point hBC_AB
      (onLine_lineOf_left (ncoll_ne_23 hnc)) (onLine_lineOf_right (ncoll_ne_12 hnc))
  have hC : GeoLib.onLine C (EuclidGeom.lineOf A B) := heq ▸ onLine_lineOf_right (ncoll_ne_23 hnc)
  exact hnc (coll_of_onLine_lineOf hC)

theorem not_para_of_para_onLines_ncoll [CoreAxioms Pt] {L K : EuclidGeom.Line Pt} {A B C : Pt}
    (hpara : GeoLib.para L K) (hA : GeoLib.onLine A K) (hB : GeoLib.onLine B K)
    (hnc : GeoLib.ncoll A B C) :
    ¬ GeoLib.para (EuclidGeom.lineOf B C) L := by
  have hKeq : K = EuclidGeom.lineOf A B := PrimitiveSymmetryAxioms.line_eq_of_onLine hA hB (ncoll_ne_12 hnc)
  exact not_para_of_para_ncoll (hKeq ▸ hpara) hnc

theorem not_para_of_para_coll_ncoll [CoreAxioms Pt] {L : EuclidGeom.Line Pt} {D E F C : Pt}
    (hpara : GeoLib.para L (EuclidGeom.lineOf D E))
    (hcoll : GeoLib.coll D E F) (hne : D ≠ E) (hnc : GeoLib.ncoll C F E) :
    ¬ GeoLib.para L (EuclidGeom.lineOf C F) := by
  have hEF : E ≠ F := Ne.symm (ncoll_ne_23 hnc)
  have hEq : EuclidGeom.lineOf D E = EuclidGeom.lineOf E F :=
    lineOf_eq_of_coll hne (coll_refl_23 D E) hcoll hEF
  have hp' : GeoLib.para L (EuclidGeom.lineOf E F) := hEq ▸ hpara
  have hnc' : GeoLib.ncoll E F C := ncoll_swap_23 (ncoll_swap_12 (ncoll_swap_23 hnc))
  exact not_para_symm (not_para_line_comm_left (not_para_of_para_ncoll hp' hnc'))

theorem not_para_of_perps_ncoll [CoreAxioms Pt] {L1 L2 : EuclidGeom.Line Pt} {A B C : Pt}
    (h1 : GeoLib.perp L1 (EuclidGeom.lineOf A B))
    (h2 : GeoLib.perp L2 (EuclidGeom.lineOf B C))
    (hnc : GeoLib.ncoll A B C) :
    ¬ GeoLib.para L1 L2 := by
  intro hp
  obtain ⟨P1, hP1⟩ := exists_point_on_line L1 (validLine_of_perp_left h1)
  obtain ⟨Q1, hQ1, hQ1P1⟩ := exists_point_on_line_ne L1 P1 (validLine_of_perp_left h1)
  have hL1 : L1 = EuclidGeom.lineOf P1 Q1 := PrimitiveSymmetryAxioms.line_eq_of_onLine hP1 hQ1 (Ne.symm hQ1P1)
  obtain ⟨P2, hP2⟩ := exists_point_on_line L2 (validLine_of_perp_left h2)
  obtain ⟨Q2, hQ2, hQ2P2⟩ := exists_point_on_line_ne L2 P2 (validLine_of_perp_left h2)
  have hL2 : L2 = EuclidGeom.lineOf P2 Q2 := PrimitiveSymmetryAxioms.line_eq_of_onLine hP2 hQ2 (Ne.symm hQ2P2)
  have hp' : GeoLib.para (EuclidGeom.lineOf P1 Q1) (EuclidGeom.lineOf P2 Q2) := hL1 ▸ hL2 ▸ hp
  have h1' : GeoLib.perp (EuclidGeom.lineOf P1 Q1) (EuclidGeom.lineOf A B) := hL1 ▸ h1
  have h2' : GeoLib.perp (EuclidGeom.lineOf P2 Q2) (EuclidGeom.lineOf B C) := hL2 ▸ h2
  have hAB_BC : GeoLib.para (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C) :=
    CoreStatementAxioms.perp_parallel_perp_postulate P1 Q1 P2 Q2 A B B C hp' h1' h2'
  have heq : EuclidGeom.lineOf A B = EuclidGeom.lineOf B C :=
    PrimitiveSymmetryAxioms.para_eq_of_common_point hAB_BC
      (onLine_lineOf_right (ncoll_ne_12 hnc)) (onLine_lineOf_left (ncoll_ne_23 hnc))
  have hC : GeoLib.onLine C (EuclidGeom.lineOf A B) := heq ▸ onLine_lineOf_right (ncoll_ne_23 hnc)
  exact hnc (coll_of_onLine_lineOf hC)

theorem not_onLine_of_perp_ne [CoreAxioms Pt] {L : EuclidGeom.Line Pt} {A O : Pt}
    (hA : GeoLib.onLine A L) (hperp : GeoLib.perp L (EuclidGeom.lineOf A O)) (hne : A ≠ O) :
    ¬ GeoLib.onLine O L := by
  intro hO
  have hLeq : L = EuclidGeom.lineOf A O := PrimitiveSymmetryAxioms.line_eq_of_onLine hA hO hne
  have hself : GeoLib.perp (EuclidGeom.lineOf A O) (EuclidGeom.lineOf A O) := hLeq ▸ hperp
  have h90 : EuclidGeom.angMeasure O A O = 90 :=
    CoreStatementAxioms.perpendicular_property_angle_c2 O A A O hne hself (coll_refl_12 A O)
  exact right_angle_ncoll h90 (coll_refl_13 O A)

theorem parallel_line_off_point_ne [CoreAxioms Pt] {A B C E F : Pt} {L : EuclidGeom.Line Pt}
    (hpara : GeoLib.para L (EuclidGeom.lineOf A B))
    (hE : GeoLib.onLine E L) (hF : GeoLib.onLine F L)
    (hcoll : GeoLib.coll A E C) (hnc : GeoLib.ncoll A B C) (hne : E ≠ C) :
    F ≠ C := by
  intro hFC; subst hFC
  have hLeq : L = EuclidGeom.lineOf E F := PrimitiveSymmetryAxioms.line_eq_of_onLine hE hF hne
  have hp' : GeoLib.para (EuclidGeom.lineOf E F) (EuclidGeom.lineOf A B) := hLeq ▸ hpara
  have hAEF : EuclidGeom.lineOf E F = EuclidGeom.lineOf A F :=
    lineOf_eq_of_coll hne (coll_swap_23 (coll_swap_12 hcoll)) (coll_refl_23 E F) (ncoll_ne_13 hnc)
  have hpAF : GeoLib.para (EuclidGeom.lineOf A F) (EuclidGeom.lineOf A B) := hAEF ▸ hp'
  have heq : EuclidGeom.lineOf A F = EuclidGeom.lineOf A B :=
    PrimitiveSymmetryAxioms.para_eq_of_common_point hpAF
      (onLine_lineOf_left (ncoll_ne_13 hnc)) (onLine_lineOf_left (ncoll_ne_12 hnc))
  have hF_on : GeoLib.onLine F (EuclidGeom.lineOf A B) := heq ▸ onLine_lineOf_right (ncoll_ne_13 hnc)
  exact hnc (coll_of_onLine_lineOf hF_on)

theorem ne_of_para_strict_coll_intersect [CoreAxioms Pt] {A C B Q R M : Pt}
    (hp : GeoLib.para_strict (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B R))
    (hc1 : GeoLib.coll A M C) (hc2 : GeoLib.coll B M Q) :
    Q ≠ R := by
  intro hQR; subst hQR
  have hAC : A ≠ C := para_strict_ne_left hp
  have hBQ : B ≠ Q := para_strict_ne_right hp
  have hM1 : GeoLib.onLine M (EuclidGeom.lineOf A C) :=
    CoreStatementAxioms.line_membership_from_collinear (EuclidGeom.lineOf A C) A C M
      (onLine_lineOf_left hAC) (onLine_lineOf_right hAC) (coll_swap_23 hc1) hAC
  have hM2 : GeoLib.onLine M (EuclidGeom.lineOf B Q) :=
    CoreStatementAxioms.line_membership_from_collinear (EuclidGeom.lineOf B Q) B Q M
      (onLine_lineOf_left hBQ) (onLine_lineOf_right hBQ) (coll_swap_23 hc2) hBQ
  exact ((PrimitiveSymmetryAxioms.para_strict_iff.mp hp).2) ⟨M, hM1, hM2⟩

theorem eq_of_eqratio_cong_left [CoreAxioms Pt] {A B C D E F G H : Pt}
    (hr : GeoLib.eqratio A B C D E F G H)
    (hc : GeoLib.cong A B C D) (hne : C ≠ D) :
    GeoLib.cong E F G H := by
  unfold GeoLib.eqratio at hr
  unfold GeoLib.cong at hc ⊢
  have hpos : EuclidGeom.segLen C D ≠ 0 := _root_.ne_of_gt (ne_gt_segLen_zero hne)
  rw [hc] at hr
  exact (mul_left_cancel₀ hpos hr).symm

theorem eqratio_of_cong_pairs {A B C D E F G H : Pt}
    (h1 : GeoLib.cong A B E F) (h2 : GeoLib.cong C D G H) :
    GeoLib.eqratio A B C D E F G H := by
  unfold GeoLib.eqratio
  unfold GeoLib.cong at h1 h2
  rw [h1, h2, mul_comm]

theorem eqratio_sq_eq_mul {A B C D E F : Pt}
    (h : GeoLib.eqratio A B C D E F A B) :
    (EuclidGeom.segLen A B) ^ (2 : ℕ) = EuclidGeom.segLen E F * EuclidGeom.segLen C D := by
  unfold GeoLib.eqratio at h
  linear_combination h

theorem congtri_simtri [CoreAxioms Pt] {A B C D E F : Pt}
    (h : GeoLib.congtri A B C D E F) : GeoLib.simtri A B C D E F := by
  have hnc1 : GeoLib.ncoll A B C := congtri_ncoll_left h
  have hnc2 : GeoLib.ncoll D E F := congtri_ncoll_right h
  have hAB : A ≠ B := ncoll_ne_12 hnc1
  have hBC : B ≠ C := ncoll_ne_23 hnc1
  have hAC : A ≠ C := ncoll_ne_13 hnc1
  have hDE : D ≠ E := ncoll_ne_12 hnc2
  have hEF : E ≠ F := ncoll_ne_23 hnc2
  have hDF : D ≠ F := ncoll_ne_13 hnc2
  have hang := CoreStatementAxioms.congruent_triangle_property_angle_equal A B C D E F hAB hAC hBC hDE hDF hEF h
  have hside := CoreStatementAxioms.congruent_triangle_property_line_equal A B C D E F h
  exact simtri_intro hnc1 hnc2 hang.1 hang.2.1
    (eqangle_swap_rhs (eqangle_swap_lhs hang.2.2))
    (eqratio_alt (eqratio_of_cong_pairs hside.1 hside.2.1))
    (eqratio_alt (eqratio_of_cong_pairs hside.2.1 (cong_swap_rhs (cong_swap_lhs hside.2.2))))

theorem simtri_trans [CoreAxioms Pt] {A B C D E F G H I : Pt}
    (h1 : GeoLib.simtri A B C D E F) (h2 : GeoLib.simtri D E F G H I) :
    GeoLib.simtri A B C G H I := by
  have hnc1 := simtri_ncoll_left h1
  have hnc2 := simtri_ncoll_right h1
  have hnc3 := simtri_ncoll_right h2
  have ha1 := CoreStatementAxioms.similar_triangle_property_angle_equal A B C D E F
    (ncoll_ne_12 hnc1) (ncoll_ne_13 hnc1) (ncoll_ne_23 hnc1)
    (ncoll_ne_12 hnc2) (ncoll_ne_13 hnc2) (ncoll_ne_23 hnc2) h1
  have ha2 := CoreStatementAxioms.similar_triangle_property_angle_equal D E F G H I
    (ncoll_ne_12 hnc2) (ncoll_ne_13 hnc2) (ncoll_ne_23 hnc2)
    (ncoll_ne_12 hnc3) (ncoll_ne_13 hnc3) (ncoll_ne_23 hnc3) h2
  have hr1 := CoreStatementAxioms.similar_triangle_property_ratio A B C D E F h1
  have hr2 := CoreStatementAxioms.similar_triangle_property_ratio D E F G H I h2
  have hDE0 : EuclidGeom.segLen D E ≠ 0 := _root_.ne_of_gt (ne_gt_segLen_zero (ncoll_ne_12 hnc2))
  have hEF0 : EuclidGeom.segLen E F ≠ 0 := _root_.ne_of_gt (ne_gt_segLen_zero (ncoll_ne_23 hnc2))
  have hDF0 : EuclidGeom.segLen D F ≠ 0 := _root_.ne_of_gt (ne_gt_segLen_zero (ncoll_ne_13 hnc2))
  have hratio1 : GeoLib.eqratio A B G H B C H I := by
    have p1 : EuclidGeom.segLen A B * EuclidGeom.segLen E F = EuclidGeom.segLen D E * EuclidGeom.segLen B C := hr1.1
    have p2 : EuclidGeom.segLen D E * EuclidGeom.segLen H I = EuclidGeom.segLen G H * EuclidGeom.segLen E F := hr2.1
    unfold GeoLib.eqratio
    have hmul : (EuclidGeom.segLen D E * EuclidGeom.segLen E F) *
        (EuclidGeom.segLen A B * EuclidGeom.segLen H I) =
        (EuclidGeom.segLen D E * EuclidGeom.segLen E F) *
        (EuclidGeom.segLen G H * EuclidGeom.segLen B C) := by
      linear_combination (EuclidGeom.segLen D E * EuclidGeom.segLen H I) * p1 +
        (EuclidGeom.segLen D E * EuclidGeom.segLen B C) * p2
    exact mul_left_cancel₀ (mul_ne_zero hDE0 hEF0) hmul
  have hratio2 : GeoLib.eqratio B C H I C A I G := by
    have p1 : EuclidGeom.segLen B C * EuclidGeom.segLen D F = EuclidGeom.segLen E F * EuclidGeom.segLen A C := hr1.2.1
    have p2 : EuclidGeom.segLen E F * EuclidGeom.segLen G I = EuclidGeom.segLen H I * EuclidGeom.segLen D F := hr2.2.1
    unfold GeoLib.eqratio
    rw [segLen_comm C A, segLen_comm I G]
    have hmul : (EuclidGeom.segLen E F * EuclidGeom.segLen D F) *
        (EuclidGeom.segLen B C * EuclidGeom.segLen G I) =
        (EuclidGeom.segLen E F * EuclidGeom.segLen D F) *
        (EuclidGeom.segLen H I * EuclidGeom.segLen A C) := by
      linear_combination (EuclidGeom.segLen E F * EuclidGeom.segLen G I) * p1 +
        (EuclidGeom.segLen E F * EuclidGeom.segLen A C) * p2
    exact mul_left_cancel₀ (mul_ne_zero hEF0 hDF0) hmul
  exact simtri_intro hnc1 hnc3
    (ha1.1.trans ha2.1)
    (ha1.2.1.trans ha2.2.1)
    (eqangle_swap_rhs (eqangle_swap_lhs (ha1.2.2.trans ha2.2.2)))
    hratio1 hratio2

theorem tangent_lineOf_comm [PrimitiveSymmetryAxioms Pt] {A B T : Pt} {W : EuclidGeom.Circle Pt}
    (h : GeoLib.tangent (EuclidGeom.lineOf A B) W T) :
    GeoLib.tangent (EuclidGeom.lineOf B A) W T := by
  rw [lineOf_comm B A]; exact h

theorem gt_rhs_ang_comm [PrimitiveSymmetryAxioms Pt] {x : ℝ} {A B C : Pt}
    (h : GeoLib.gt x (EuclidGeom.angMeasure A B C)) :
    GeoLib.gt x (EuclidGeom.angMeasure C B A) := by
  rw [angMeasure_comm C B A]; exact h

theorem gt_lhs_ang_comm [PrimitiveSymmetryAxioms Pt] {y : ℝ} {A B C : Pt}
    (h : GeoLib.gt (EuclidGeom.angMeasure A B C) y) :
    GeoLib.gt (EuclidGeom.angMeasure C B A) y := by
  rw [angMeasure_comm C B A]; exact h

theorem para_lineOf_comm_right [PrimitiveSymmetryAxioms Pt] {L : EuclidGeom.Line Pt} {A B : Pt}
    (h : GeoLib.para L (EuclidGeom.lineOf A B)) :
    GeoLib.para L (EuclidGeom.lineOf B A) := by
  rw [lineOf_comm B A]; exact h

theorem not_para_lineOf_comm_left [PrimitiveSymmetryAxioms Pt] {A B : Pt} {L : EuclidGeom.Line Pt}
    (h : ¬ GeoLib.para (EuclidGeom.lineOf A B) L) :
    ¬ GeoLib.para (EuclidGeom.lineOf B A) L := by
  rw [lineOf_comm B A]; exact h

-- Ray & collinear angle transfer (proved from `coll_five_positions` + `ang_ray_between_left` + `straight_angle`)
theorem eqangle_onRay_left [CoreAxioms Pt] {V A A' B : Pt}
    (h : GeoLib.onRay A' (EuclidGeom.rayOf V A)) (hne : A' ≠ V)
    (hva : A ≠ V) (hvb : B ≠ V) :
    GeoLib.eqangle A' V B A V B := by
  have hfwd := CoreStatementAxioms.onRay_collinear_forward V A A' h
  have hcoll : GeoLib.coll V A A' := coll_swap_23 (coll_swap_12 hfwd.1)
  have hnbet : ¬ GeoLib.between A' V A := hfwd.2
  have hmeas : EuclidGeom.angMeasure A' V B = EuclidGeom.angMeasure A V B := by
    rcases coll_five_positions hcoll (Ne.symm hva) with hb1 | heq1 | hb2 | heq2 | hb3
    · exact False.elim (hnbet (between_symm hb1))
    · exact False.elim (hne heq1.symm)
    · rw [angMeasure_comm A' V B, angMeasure_comm A V B]
      exact ang_ray_between_left B hb2
    · rw [heq2]
    · rw [angMeasure_comm A' V B, angMeasure_comm A V B]
      exact (ang_ray_between_left B hb3).symm
  exact ⟨hne, Ne.symm hvb, hva, Ne.symm hvb, hmeas⟩

theorem eqangle_onRay_right [CoreAxioms Pt] {V A B B' : Pt}
    (h : GeoLib.onRay B' (EuclidGeom.rayOf V B)) (hne : B' ≠ V)
    (hva : A ≠ V) (hvb : B ≠ V) :
    GeoLib.eqangle A V B' A V B :=
  eqangle_swap_rhs (eqangle_swap_lhs (eqangle_onRay_left h hne hvb hva))

theorem eqangle_onRay_both [CoreAxioms Pt] {V A A' B B' : Pt}
    (h1 : GeoLib.onRay A' (EuclidGeom.rayOf V A)) (hne1 : A' ≠ V)
    (h2 : GeoLib.onRay B' (EuclidGeom.rayOf V B)) (hne2 : B' ≠ V)
    (hva : A ≠ V) (hvb : B ≠ V) :
    GeoLib.eqangle A' V B' A V B :=
  (eqangle_onRay_right h2 hne2 hne1 hvb).trans (eqangle_onRay_left h1 hne1 hva hvb)

-- Helper: opposite rays from V give supplementary angles with any third ray V B (including collinear cases)
private theorem angMeasure_supp_of_between [CoreAxioms Pt] {A V D B : Pt}
    (hb1 : GeoLib.between A V D) (hVB : B ≠ V) :
    EuclidGeom.angMeasure B V D + EuclidGeom.angMeasure B V A = 180 := by
  have hVA : A ≠ V := between_ne_12 hb1
  have hVD : D ≠ V := Ne.symm (between_ne_23 hb1)
  by_cases hnc : GeoLib.ncoll A V B
  · have hst := CoreStatementAxioms.straight_angle A V D B hb1 hnc
    rw [angMeasure_comm A V B] at hst
    linear_combination hst
  · have hcoll_AVB : GeoLib.coll A V B := Classical.not_not.mp hnc
    rcases coll_five_positions (coll_swap_12 hcoll_AVB) (Ne.symm hVA) with hba | hbv | hbb | hbe | hbd
    · have hcoll_BVD : GeoLib.coll B V D :=
        coll_trans_ne (coll_swap_12 (coll_swap_23 (coll_swap_12 hcoll_AVB))) (coll_swap_12 (between_coll hb1)) (Ne.symm hVA)
      have hnb : ¬ GeoLib.between B V D := PrimitiveSymmetryAxioms.not_between_of_between_both hba hb1
      have h0 : EuclidGeom.angMeasure B V D = 0 :=
        CoreStatementAxioms.zero_angle_collinear B V D hcoll_BVD hnb
          (ne_gt_segLen_zero hVB) (ne_gt_segLen_zero (Ne.symm hVD))
      have h180 : EuclidGeom.angMeasure B V A = 180 := by
        rw [angMeasure_comm B V A]
        exact CoreStatementAxioms.straight_angle_between A V B hba
      rw [h0, h180]; ring
    · exact False.elim (hVB hbv.symm)
    · have h0 : EuclidGeom.angMeasure B V A = 0 :=
        CoreStatementAxioms.zero_angle_collinear B V A (coll_swap_12 (between_coll hbb))
          (CoreStatementAxioms.between_unique_middle V B A hbb).1
          (ne_gt_segLen_zero hVB) (ne_gt_segLen_zero (Ne.symm hVA))
      have h180 : EuclidGeom.angMeasure B V D = 180 := by
        rw [angMeasure_comm B V D, ang_ray_between_left D hbb, angMeasure_comm D V A]
        exact CoreStatementAxioms.straight_angle_between A V D hb1
      rw [h0, h180]; ring
    · unfold GeoLib.same_point at hbe
      rw [← hbe]
      have h0 : EuclidGeom.angMeasure A V A = 0 :=
        CoreStatementAxioms.zero_angle_collinear A V A (coll_refl_13 A V) (not_between_self A V)
          (ne_gt_segLen_zero hVA) (ne_gt_segLen_zero (Ne.symm hVA))
      have h180 : EuclidGeom.angMeasure A V D = 180 := CoreStatementAxioms.straight_angle_between A V D hb1
      rw [h0, h180]; ring
    · have h0 : EuclidGeom.angMeasure B V A = 0 :=
        CoreStatementAxioms.zero_angle_collinear B V A (coll_swap_12 (coll_swap_23 (between_coll hbd)))
          (not_between_symm (CoreStatementAxioms.between_unique_middle V A B hbd).1)
          (ne_gt_segLen_zero hVB) (ne_gt_segLen_zero (Ne.symm hVA))
      have h180 : EuclidGeom.angMeasure B V D = 180 := by
        rw [angMeasure_comm B V D, ← ang_ray_between_left D hbd, angMeasure_comm D V A]
        exact CoreStatementAxioms.straight_angle_between A V D hb1
      rw [h0, h180]; ring

theorem eqangle_coll_ray_both [CoreAxioms Pt] {A B C D H : Pt}
    (h1 : GeoLib.eqangle B A H H A C) (h2 : GeoLib.coll A D H) (h3 : A ≠ D) (h4 : A ≠ H) :
    GeoLib.eqangle B A D D A C := by
  have hBA : B ≠ A := h1.1
  have hCA : C ≠ A := Ne.symm h1.2.2.2.1
  have hcoll : GeoLib.coll A H D := coll_swap_23 h2
  rcases coll_five_positions hcoll h4 with hb1 | heq1 | hb2 | heq2 | hb3
  · -- between H A D
    have hB : EuclidGeom.angMeasure B A D + EuclidGeom.angMeasure B A H = 180 :=
      angMeasure_supp_of_between hb1 hBA
    have hC : EuclidGeom.angMeasure C A D + EuclidGeom.angMeasure C A H = 180 :=
      angMeasure_supp_of_between hb1 hCA
    have heq : EuclidGeom.angMeasure B A D = EuclidGeom.angMeasure D A C := by
      have hm := h1.2.2.2.2
      rw [angMeasure_comm H A C] at hm
      rw [angMeasure_comm D A C]
      linear_combination hB - hC - hm
    exact ⟨hBA, h3, Ne.symm h3, Ne.symm hCA, heq⟩
  · exact False.elim (h3 heq1)
  · have m1 := ang_ray_between_left B hb2
    have m2 := ang_ray_between_left C hb2
    have heq : EuclidGeom.angMeasure B A D = EuclidGeom.angMeasure D A C := by
      have hm := h1.2.2.2.2
      rw [angMeasure_comm H A C] at hm
      rw [angMeasure_comm D A C]
      linear_combination m1 - m2 + hm
    exact ⟨hBA, h3, Ne.symm h3, Ne.symm hCA, heq⟩
  · rw [← heq2]; exact h1
  · have m1 := (ang_ray_between_left B hb3).symm
    have m2 := (ang_ray_between_left C hb3).symm
    have heq : EuclidGeom.angMeasure B A D = EuclidGeom.angMeasure D A C := by
      have hm := h1.2.2.2.2
      rw [angMeasure_comm H A C] at hm
      rw [angMeasure_comm D A C]
      linear_combination m1 - m2 + hm
    exact ⟨hBA, h3, Ne.symm h3, Ne.symm hCA, heq⟩

theorem eqangle_coll_both_sides [CoreAxioms Pt] {A B C D H : Pt}
    (h1 : GeoLib.eqangle B A H C A H) (h2 : GeoLib.coll A D H) (h3 : A ≠ D) (h4 : A ≠ H) :
    GeoLib.eqangle B A D C A D :=
  eqangle_swap_rhs (eqangle_coll_ray_both (eqangle_swap_rhs h1) h2 h3 h4)

theorem eqangle_coll_sameSide_arm [CoreAxioms Pt] {V A B D : Pt}
    (hcoll : GeoLib.coll V A D) (hss : GeoLib.sameSide A D (EuclidGeom.lineOf V B)) :
    GeoLib.eqangle D V B A V B := by
  have hnc := CoreStatementAxioms.same_side_noncollinear V B A D hss
  have hAV : A ≠ V := Ne.symm (ncoll_ne_13 hnc.1)
  have hDV : D ≠ V := Ne.symm (ncoll_ne_13 hnc.2)
  have hBV : B ≠ V := Ne.symm (ncoll_ne_12 hnc.1)
  have hnbet : ¬ GeoLib.between D V A := fun hb =>
    PrimitiveSymmetryAxioms.not_sameSide_of_between (between_symm hb) hnc.1 hss
  have hray : GeoLib.onRay D (EuclidGeom.rayOf V A) :=
    CoreStatementAxioms.onRay_from_collinear_forward D V A hAV (coll_swap_12 (coll_swap_23 hcoll)) hnbet
  exact eqangle_onRay_left hray hDV hAV hBV

theorem sameSide_between_trans [CoreAxioms Pt] {X A D V B : Pt}
    (hss : GeoLib.sameSide X A (EuclidGeom.lineOf V B))
    (hbet : GeoLib.between A D B) :
    GeoLib.sameSide X D (EuclidGeom.lineOf V B) := by
  have hnc : GeoLib.ncoll V B A := (CoreStatementAxioms.same_side_noncollinear V B X A hss).2
  exact PrimitiveSymmetryAxioms.sameSide_trans hss
    (PrimitiveSymmetryAxioms.sameSide_of_between_endpoint hnc hbet)

theorem corresponding_of_ray_between [CoreAxioms Pt] {A B C G H : Pt}
    (hnc : GeoLib.ncoll A B C)
    (hbet : GeoLib.between A G B)
    (hray : GeoLib.onRay H (EuclidGeom.rayOf A C)) (hne : H ≠ A) :
    GeoLib.corresponding C B A H G A (EuclidGeom.lineOf B G) := by
  have hBG : B ≠ G := Ne.symm (between_ne_23 hbet)
  have hAG : A ≠ G := between_ne_12 hbet
  have hAB : A ≠ B := between_ne_13 hbet
  have hss_AB : GeoLib.sameSide C H (EuclidGeom.lineOf A B) :=
    PrimitiveSymmetryAxioms.sameSide_of_onRay hnc hray hne
  have hss_BG : GeoLib.sameSide C H (EuclidGeom.lineOf B G) :=
    sameSide_coll_replace hss_AB (coll_refl_23 A B) (coll_swap_23 (between_coll hbet)) hBG
  have hnc_CBG : GeoLib.ncoll C B G :=
    ncoll_swap_23 (ncoll_transfer_between_right (ncoll_swap_23 (ncoll_swap_12 (ncoll_swap_23 (ncoll_swap_12 hnc)))) hbet)
  have hnc_HBG : GeoLib.ncoll H B G :=
    ncoll_swap_12 (ncoll_swap_23 (CoreStatementAxioms.same_side_noncollinear B G C H hss_BG).2)
  exact CoreStatementAxioms.corresponding_from_position C B A H G A
    (coll_swap_12 (coll_swap_23 (coll_swap_12 (between_coll hbet))))
    (coll_swap_12 (coll_swap_23 (coll_swap_12 (between_coll hbet))))
    hss_BG hnc_CBG hnc_HBG
    (CoreStatementAxioms.between_unique_middle A G B hbet).2
    (ne_gt_segLen_zero (Ne.symm hAB))
    (between_symm hbet)

theorem corresponding_of_ray_between_outer [CoreAxioms Pt] {A B C P Q : Pt}
    (hnc : GeoLib.ncoll A B C)
    (hbet : GeoLib.between A B P)
    (hray : GeoLib.onRay Q (EuclidGeom.rayOf A C)) (hne : Q ≠ A) :
    GeoLib.corresponding C B A Q P A (EuclidGeom.lineOf B P) := by
  have hBP : B ≠ P := between_ne_23 hbet
  have hAB : A ≠ B := between_ne_12 hbet
  have hss_AB : GeoLib.sameSide C Q (EuclidGeom.lineOf A B) :=
    PrimitiveSymmetryAxioms.sameSide_of_onRay hnc hray hne
  have hss_BP : GeoLib.sameSide C Q (EuclidGeom.lineOf B P) :=
    sameSide_coll_replace hss_AB (coll_refl_23 A B) (between_coll hbet) hBP
  have hnc_CBP : GeoLib.ncoll C B P :=
    ncoll_transfer_coll_ne (ncoll_swap_12 (ncoll_swap_23 (ncoll_swap_12 hnc)))
      (coll_swap_12 (between_coll hbet)) hBP
  have hnc_QBP : GeoLib.ncoll Q B P :=
    ncoll_swap_12 (ncoll_swap_23 (CoreStatementAxioms.same_side_noncollinear B P C Q hss_BP).2)
  have hcorr_swap : GeoLib.corresponding Q P A C B A (EuclidGeom.lineOf P B) :=
    CoreStatementAxioms.corresponding_from_position Q P A C B A
      (between_coll (between_symm hbet))
      (between_coll (between_symm hbet))
      (sameSide_line_comm (sameSide_symm hss_BP))
      (ncoll_swap_23 hnc_QBP) (ncoll_swap_23 hnc_CBP)
      (CoreStatementAxioms.between_unique_middle A B P hbet).2
      (ne_gt_segLen_zero (Ne.symm (between_ne_13 hbet)))
      (between_symm hbet)
  exact corresponding_symm (corresponding_line_comm hcorr_swap)

theorem angle_bisector_foot_ne [CoreAxioms Pt] {L : EuclidGeom.Line Pt} {A B C P Q : Pt}
    (h1 : GeoLib.isAngleBisector L A B C) (h2 : GeoLib.onLine P L) (h3 : P ≠ B)
    (h4 : GeoLib.perp (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf B A))
    (h5 : GeoLib.coll B A Q) : Q ≠ B := by
  intro hQB; subst hQB
  have hnc : GeoLib.ncoll A Q C := isAngleBisector_ncoll h1
  have hBA : Q ≠ A := Ne.symm (ncoll_ne_12 hnc)
  have hBC : Q ≠ C := ncoll_ne_23 hnc
  have heq : GeoLib.eqangle A Q P C Q P :=
    CoreStatementAxioms.angle_bisector_property_angle_equal P A Q C L (Ne.symm h3) h1 h2
  have h90A : EuclidGeom.angMeasure P Q A = 90 :=
    CoreStatementAxioms.perpendicular_property_angle_c2 P Q Q A hBA (perp_line_comm_left h4) (coll_refl_12 Q A)
  have h90C : EuclidGeom.angMeasure P Q C = 90 := by
    have hm := heq.2.2.2.2
    rw [angMeasure_comm A Q P, angMeasure_comm C Q P] at hm
    exact hm.symm.trans h90A
  have hpC : GeoLib.perp (EuclidGeom.lineOf Q P) (EuclidGeom.lineOf C Q) :=
    CoreStatementAxioms.perpendicular_judgment_angle P Q C Q (Ne.symm hBC) h90C (coll_refl_23 C Q)
  have hcoll : GeoLib.coll Q A C :=
    CoreStatementAxioms.perpendicular_unique Q A C (EuclidGeom.lineOf P Q)
      (perp_symm h4) (perp_line_comm_left (perp_line_comm_right (perp_symm hpC)))
  exact hnc (coll_swap_12 hcoll)

theorem equidistant_interior_foot_ne [CoreAxioms Pt] {A B C P Q : Pt}
    (h1 : GeoLib.interior P A B C)
    (h2 : EuclidGeom.ptLineDist P (EuclidGeom.lineOf B A) = EuclidGeom.ptLineDist P (EuclidGeom.lineOf B C))
    (h3 : GeoLib.perp (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf B A))
    (h4 : GeoLib.coll B A Q) : Q ≠ B := by
  intro hQB; subst hQB
  have hs := CoreStatementAxioms.interior_sides A Q C P h1
  have hnc_AB : GeoLib.ncoll A Q P := (CoreStatementAxioms.same_side_noncollinear A Q P C hs.1).1
  have hnc_ABC : GeoLib.ncoll A Q C := (CoreStatementAxioms.same_side_noncollinear A Q P C hs.1).2
  have hnc_BC : GeoLib.ncoll Q C P := (CoreStatementAxioms.same_side_noncollinear Q C P A hs.2).1
  have hd1 : EuclidGeom.ptLineDist P (EuclidGeom.lineOf Q A) = EuclidGeom.segLen P Q :=
    CoreStatementAxioms.point_line_distance_def P Q A Q (coll_refl_13 Q A) h3
  obtain ⟨R, hRcoll, hRperp⟩ := exists_foot P Q C (ncoll_swap_12 (ncoll_swap_23 hnc_BC))
  have hd2 : EuclidGeom.ptLineDist P (EuclidGeom.lineOf Q C) = EuclidGeom.segLen P R :=
    CoreStatementAxioms.point_line_distance_def P Q C R hRcoll hRperp
  have hPR_PQ : EuclidGeom.segLen P R = EuclidGeom.segLen P Q := by
    linear_combination hd1 - hd2 - h2
  by_cases hRQ : R = Q
  · subst hRQ
    have hcoll : GeoLib.coll R A C :=
      CoreStatementAxioms.perpendicular_unique R A C (EuclidGeom.lineOf P R) (perp_symm h3) (perp_symm hRperp)
    exact hnc_ABC (coll_swap_12 hcoll)
  · have hperp_QR : GeoLib.perp (EuclidGeom.lineOf P R) (EuclidGeom.lineOf R Q) :=
      perp_coll_replace_right hRperp hRcoll (coll_refl_13 Q C) hRQ
    have hPQ_ne : P ≠ Q := Ne.symm (ncoll_ne_23 hnc_AB)
    have htrig := CoreStatementAxioms.trig_right_triangle_def P R Q hPQ_ne hperp_QR
    have hPQ_pos : EuclidGeom.segLen P Q > 0 := ne_gt_segLen_zero hPQ_ne
    have hPQ_nz : EuclidGeom.segLen P Q ≠ 0 := _root_.ne_of_gt hPQ_pos
    have hcos1 : GeoLib.cosDeg (EuclidGeom.angMeasure R P Q) = 1 := by
      have hc : GeoLib.cosDeg (EuclidGeom.angMeasure R P Q) * EuclidGeom.segLen P Q = 1 * EuclidGeom.segLen P Q := by
        rw [one_mul]; exact htrig.1.trans hPR_PQ
      exact mul_right_cancel₀ hPQ_nz hc
    have hsin_sq : (GeoLib.sinDeg (EuclidGeom.angMeasure R P Q)) ^ 2 = 0 := by
      have hpy : (GeoLib.sinDeg (EuclidGeom.angMeasure R P Q)) ^ 2 + (GeoLib.cosDeg (EuclidGeom.angMeasure R P Q)) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (GeoLib.degToRad (EuclidGeom.angMeasure R P Q))
      rw [hcos1] at hpy
      linear_combination hpy
    have hsin0 : GeoLib.sinDeg (EuclidGeom.angMeasure R P Q) = 0 := pow_eq_zero hsin_sq
    have hRQ0 : EuclidGeom.segLen R Q = 0 := by
      rw [← htrig.2, hsin0, mul_zero]
    exact pos_eq_zero_false (ne_gt_segLen_zero hRQ) hRQ0

-- Helper: positive cosine in a right triangle with foot Q on side line B A
private theorem cos_foot_pos [CoreAxioms Pt] {P B A Q : Pt}
    (hPB : P ≠ B) (hQB : Q ≠ B) (hcoll : GeoLib.coll B A Q)
    (hperp : GeoLib.perp (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf B A)) :
    GeoLib.cosDeg (EuclidGeom.angMeasure Q B P) > 0 := by
  have hp : GeoLib.perp (EuclidGeom.lineOf B Q) (EuclidGeom.lineOf Q P) :=
    perp_symm (perp_line_comm_left (perp_coll_replace_right hperp (coll_refl_13 B A) hcoll (Ne.symm hQB)))
  have hc := CoreStatementAxioms.trig_right_triangle_def_c1 B Q P (Ne.symm hPB) hp
  have hBQ_pos : EuclidGeom.segLen B Q > 0 := ne_gt_segLen_zero (Ne.symm hQB)
  have hBP_pos : EuclidGeom.segLen B P > 0 := ne_gt_segLen_zero (Ne.symm hPB)
  refine lt_of_not_ge fun hle => ?_
  have hprod : GeoLib.cosDeg (EuclidGeom.angMeasure Q B P) * EuclidGeom.segLen B P ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hBP_pos)
  rw [hc] at hprod
  exact not_lt.mpr hprod hBQ_pos

theorem eqangle_foot_transfer [CoreAxioms Pt] {P B A C Q R : Pt}
    (h_nc : GeoLib.ncoll A B C)
    (h_eq : GeoLib.eqangle P B A P B C)
    (h_onQ : GeoLib.coll B A Q)
    (h_perpQ : GeoLib.perp (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf B A))
    (h_onR : GeoLib.coll B C R)
    (h_perpR : GeoLib.perp (EuclidGeom.lineOf P R) (EuclidGeom.lineOf B C))
    (h_ba : B ≠ A) (h_bc : B ≠ C) :
    GeoLib.eqangle Q B P R B P := by
  have hPB : P ≠ B := h_eq.1
  have hQB : Q ≠ B := by
    intro h; subst h
    have h90A : EuclidGeom.angMeasure P Q A = 90 :=
      CoreStatementAxioms.perpendicular_property_angle_c2 P Q Q A h_ba (perp_line_comm_left h_perpQ) (coll_refl_12 Q A)
    have h90C : EuclidGeom.angMeasure P Q C = 90 := h_eq.2.2.2.2.symm.trans h90A
    have hpC : GeoLib.perp (EuclidGeom.lineOf Q P) (EuclidGeom.lineOf C Q) :=
      CoreStatementAxioms.perpendicular_judgment_angle P Q C Q (Ne.symm h_bc) h90C (coll_refl_23 C Q)
    have hcoll := CoreStatementAxioms.perpendicular_unique Q A C (EuclidGeom.lineOf P Q)
      (perp_symm h_perpQ) (perp_line_comm_left (perp_line_comm_right (perp_symm hpC)))
    exact h_nc (coll_swap_12 hcoll)
  have hRB : R ≠ B := by
    intro h; subst h
    have h90C : EuclidGeom.angMeasure P R C = 90 :=
      CoreStatementAxioms.perpendicular_property_angle_c2 P R R C h_bc (perp_line_comm_left h_perpR) (coll_refl_12 R C)
    have h90A : EuclidGeom.angMeasure P R A = 90 := h_eq.2.2.2.2.trans h90C
    have hpA : GeoLib.perp (EuclidGeom.lineOf R P) (EuclidGeom.lineOf A R) :=
      CoreStatementAxioms.perpendicular_judgment_angle P R A R (Ne.symm h_ba) h90A (coll_refl_23 A R)
    have hcoll := CoreStatementAxioms.perpendicular_unique R A C (EuclidGeom.lineOf P R)
      (perp_line_comm_left (perp_line_comm_right (perp_symm hpA))) (perp_symm h_perpR)
    exact h_nc (coll_swap_12 hcoll)
  have hcosQ : GeoLib.cosDeg (EuclidGeom.angMeasure Q B P) > 0 := cos_foot_pos hPB hQB h_onQ h_perpQ
  have hcosR : GeoLib.cosDeg (EuclidGeom.angMeasure R B P) > 0 := cos_foot_pos hPB hRB h_onR h_perpR
  have hnc_PBA : GeoLib.ncoll P B A := by
    intro hcoll_PBA
    have h90 : EuclidGeom.angMeasure P Q B = 90 :=
      CoreStatementAxioms.perpendicular_property_angle_c1 P Q B A hQB (perp_line_comm_left h_perpQ) (coll_swap_23 h_onQ)
    exact right_angle_ncoll h90 (coll_swap_23 (coll_trans_ne hcoll_PBA h_onQ h_ba))
  have hnc_PBC : GeoLib.ncoll P B C := by
    intro hcoll_PBC
    have h90 : EuclidGeom.angMeasure P R B = 90 :=
      CoreStatementAxioms.perpendicular_property_angle_c1 P R B C hRB (perp_line_comm_left h_perpR) (coll_swap_23 h_onR)
    exact right_angle_ncoll h90 (coll_swap_23 (coll_trans_ne hcoll_PBC h_onR h_bc))
  have hQ_case :
      (EuclidGeom.angMeasure Q B P = EuclidGeom.angMeasure P B A) ∨
      (EuclidGeom.angMeasure Q B P + EuclidGeom.angMeasure P B A = 180 ∧
        GeoLib.cosDeg (EuclidGeom.angMeasure Q B P) = - GeoLib.cosDeg (EuclidGeom.angMeasure P B A)) := by
    rcases coll_five_positions h_onQ h_ba with hb1 | heq1 | hb2 | heq2 | hb3
    · right
      have hst := CoreStatementAxioms.straight_angle Q B A P (between_symm hb1)
        (ncoll_swap_12 (ncoll_swap_23 (ncoll_swap_12 (ncoll_transfer_coll_ne hnc_PBA h_onQ (Ne.symm hQB)))))
      have hcs := CoreStatementAxioms.trig_supplementary_def_c2 P B Q A hPB (between_symm hb1)
      rw [angMeasure_comm P B Q] at hcs
      exact ⟨hst, hcs⟩
    · exact False.elim (hQB heq1.symm)
    · left; rw [angMeasure_comm Q B P]; exact ang_ray_between_left P hb2
    · left; rw [← heq2, angMeasure_comm A B P]
    · left; rw [angMeasure_comm Q B P]; exact (ang_ray_between_left P hb3).symm
  have hR_case :
      (EuclidGeom.angMeasure R B P = EuclidGeom.angMeasure P B C) ∨
      (EuclidGeom.angMeasure R B P + EuclidGeom.angMeasure P B C = 180 ∧
        GeoLib.cosDeg (EuclidGeom.angMeasure R B P) = - GeoLib.cosDeg (EuclidGeom.angMeasure P B C)) := by
    rcases coll_five_positions h_onR h_bc with hb1 | heq1 | hb2 | heq2 | hb3
    · right
      have hst := CoreStatementAxioms.straight_angle R B C P (between_symm hb1)
        (ncoll_swap_12 (ncoll_swap_23 (ncoll_swap_12 (ncoll_transfer_coll_ne hnc_PBC h_onR (Ne.symm hRB)))))
      have hcs := CoreStatementAxioms.trig_supplementary_def_c2 P B R C hPB (between_symm hb1)
      rw [angMeasure_comm P B R] at hcs
      exact ⟨hst, hcs⟩
    · exact False.elim (hRB heq1.symm)
    · left; rw [angMeasure_comm R B P]; exact ang_ray_between_left P hb2
    · left; rw [← heq2, angMeasure_comm C B P]
    · left; rw [angMeasure_comm R B P]; exact (ang_ray_between_left P hb3).symm
  have hmeq : EuclidGeom.angMeasure P B A = EuclidGeom.angMeasure P B C := h_eq.2.2.2.2
  have hmeas : EuclidGeom.angMeasure Q B P = EuclidGeom.angMeasure R B P := by
    rcases hQ_case with hQ1 | ⟨hQsum, hQcos⟩
    · rcases hR_case with hR1 | ⟨_, hRcos⟩
      · linear_combination hQ1 + hmeq - hR1
      · have hzero : GeoLib.cosDeg (EuclidGeom.angMeasure Q B P) + GeoLib.cosDeg (EuclidGeom.angMeasure R B P) = 0 := by
          rw [hQ1, hmeq, hRcos]; ring
        exact False.elim (pos_add_pos_eq_zero_false hcosQ hcosR hzero)
    · rcases hR_case with hR1 | ⟨hRsum, _⟩
      · have hzero : GeoLib.cosDeg (EuclidGeom.angMeasure Q B P) + GeoLib.cosDeg (EuclidGeom.angMeasure R B P) = 0 := by
          rw [hR1, ← hmeq, hQcos]; ring
        exact False.elim (pos_add_pos_eq_zero_false hcosQ hcosR hzero)
      · linear_combination hQsum - hRsum - hmeq
  exact ⟨hQB, Ne.symm hPB, hRB, Ne.symm hPB, hmeas⟩

theorem eqangle_of_foot_eqangle_interior [CoreAxioms Pt] {P A B C Q R : Pt}
    (hint : GeoLib.interior P A B C)
    (heq : GeoLib.eqangle P B Q P B R)
    (hQ : GeoLib.coll B A Q) (hpQ : GeoLib.perp (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf B A))
    (hR : GeoLib.coll B C R) (hpR : GeoLib.perp (EuclidGeom.lineOf P R) (EuclidGeom.lineOf B C)) :
    GeoLib.eqangle A B P P B C := by
  let _ := hpR
  have hPB : P ≠ B := heq.1
  have hQB : Q ≠ B := Ne.symm heq.2.1
  have hRB : R ≠ B := Ne.symm heq.2.2.2.1
  have hs := CoreStatementAxioms.interior_sides A B C P hint
  have hnc_AB : GeoLib.ncoll A B P := (CoreStatementAxioms.same_side_noncollinear A B P C hs.1).1
  have hnc_ABC : GeoLib.ncoll A B C := (CoreStatementAxioms.same_side_noncollinear A B P C hs.1).2
  have hnc_BC : GeoLib.ncoll B C P := (CoreStatementAxioms.same_side_noncollinear B C P A hs.2).1
  have hba : B ≠ A := Ne.symm (ncoll_ne_12 hnc_ABC)
  have hbc : B ≠ C := ncoll_ne_23 hnc_ABC
  have hsum_ABC : EuclidGeom.angMeasure A B C = EuclidGeom.angMeasure A B P + EuclidGeom.angMeasure P B C :=
    CoreStatementAxioms.angle_sum_split A B C P hint
  have hlt180 : EuclidGeom.angMeasure A B C < 180 :=
    (CoreStatementAxioms.noncollinear_angle_range A B C hnc_ABC).2
  have hcosQ : GeoLib.cosDeg (EuclidGeom.angMeasure Q B P) > 0 := cos_foot_pos hPB hQB hQ hpQ
  have h90_PQB : EuclidGeom.angMeasure P Q B = 90 :=
    CoreStatementAxioms.perpendicular_property_angle_c1 P Q B A hQB (perp_line_comm_left hpQ) (coll_swap_23 hQ)
  have hnc_QBP : GeoLib.ncoll Q B P := ncoll_swap_23 (ncoll_swap_12 (right_angle_ncoll h90_PQB))
  have hQBP_lt180 : EuclidGeom.angMeasure Q B P < 180 :=
    (CoreStatementAxioms.noncollinear_angle_range Q B P hnc_QBP).2
  -- cosDeg θ > 0 and θ < 180 implies θ < 90
  have hQBP_lt90 : EuclidGeom.angMeasure Q B P < 90 := by
    refine lt_of_not_ge fun hge => ?_
    have hpi : Real.pi > 0 := Real.pi_pos
    have hrad_lo : Real.pi / 2 ≤ GeoLib.degToRad (EuclidGeom.angMeasure Q B P) := by
      unfold GeoLib.degToRad
      have h1 : (90 : ℝ) * Real.pi / 180 ≤ EuclidGeom.angMeasure Q B P * Real.pi / 180 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hge (le_of_lt hpi)) (by norm_num)
      linarith
    have hrad_hi : GeoLib.degToRad (EuclidGeom.angMeasure Q B P) ≤ Real.pi + Real.pi / 2 := by
      unfold GeoLib.degToRad
      have h1 : EuclidGeom.angMeasure Q B P * Real.pi / 180 ≤ (180 : ℝ) * Real.pi / 180 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_lt hQBP_lt180) (le_of_lt hpi)) (by norm_num)
      linarith
    have hnonpos : Real.cos (GeoLib.degToRad (EuclidGeom.angMeasure Q B P)) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hrad_lo hrad_hi
    exact not_lt.mpr hnonpos hcosQ
  have hQ_case :
      EuclidGeom.angMeasure A B P = EuclidGeom.angMeasure Q B P ∨
      EuclidGeom.angMeasure A B P + EuclidGeom.angMeasure Q B P = 180 := by
    rcases coll_five_positions hQ hba with hb1 | heq1 | hb2 | heq2 | hb3
    · right
      have hst := CoreStatementAxioms.straight_angle Q B A P (between_symm hb1) hnc_QBP
      rw [angMeasure_comm P B A] at hst
      linear_combination hst
    · exact False.elim (hQB heq1.symm)
    · left; rw [angMeasure_comm A B P, angMeasure_comm Q B P]; exact (ang_ray_between_left P hb2).symm
    · left; rw [← heq2]
    · left; rw [angMeasure_comm A B P, angMeasure_comm Q B P]; exact ang_ray_between_left P hb3
  have hR_case :
      EuclidGeom.angMeasure P B C = EuclidGeom.angMeasure R B P ∨
      EuclidGeom.angMeasure P B C + EuclidGeom.angMeasure R B P = 180 := by
    rcases coll_five_positions hR hbc with hb1 | heq1 | hb2 | heq2 | hb3
    · right
      have hst := CoreStatementAxioms.straight_angle R B C P (between_symm hb1)
        (ncoll_swap_12 (ncoll_swap_23 (ncoll_swap_12 (ncoll_transfer_coll_ne (ncoll_swap_12 (ncoll_swap_23 hnc_BC)) hR (Ne.symm hRB)))))
      linear_combination hst
    · exact False.elim (hRB heq1.symm)
    · left; rw [angMeasure_comm R B P]; exact (ang_ray_between_left P hb2).symm
    · left; rw [← heq2, angMeasure_comm C B P]
    · left; rw [angMeasure_comm R B P]; exact ang_ray_between_left P hb3
  have hQR_eq : EuclidGeom.angMeasure Q B P = EuclidGeom.angMeasure R B P := by
    have hm := heq.2.2.2.2
    rw [angMeasure_comm P B Q, angMeasure_comm P B R] at hm
    exact hm
  have hmeas : EuclidGeom.angMeasure A B P = EuclidGeom.angMeasure P B C := by
    rcases hQ_case with hQ1 | hQ2
    · rcases hR_case with hR1 | hR2
      · linear_combination hQ1 + hQR_eq - hR1
      · have h180 : EuclidGeom.angMeasure A B C = 180 := by
          linear_combination hsum_ABC + hQ1 + hR2 + hQR_eq
        exact False.elim (lt_irrefl (180 : ℝ) (h180 ▸ hlt180))
    · rcases hR_case with hR1 | hR2
      · have h180 : EuclidGeom.angMeasure A B C = 180 := by
          linear_combination hsum_ABC + hQ2 + hR1 - hQR_eq
        exact False.elim (lt_irrefl (180 : ℝ) (h180 ▸ hlt180))
      · have hgt180 : EuclidGeom.angMeasure A B C > 180 := by
          have h1 : EuclidGeom.angMeasure A B C - 180 = 2 * (90 - EuclidGeom.angMeasure Q B P) := by
            linear_combination hsum_ABC + hQ2 + hR2 + hQR_eq
          have h2 : 2 * (90 - EuclidGeom.angMeasure Q B P) > 0 := by
            have := sub_pos.mpr hQBP_lt90
            exact mul_pos (by norm_num : (2 : ℝ) > 0) this
          exact sub_pos.mp (h1.symm ▸ h2)
        exact False.elim (lt_asymm hlt180 hgt180)
  exact ⟨Ne.symm hba, Ne.symm hPB, hPB, hbc, hmeas⟩

theorem eqangle_of_foot_eqangle_sum_lt
    [CoreAxioms Pt]
    {P A B C Q R : Pt}
    (heq : GeoLib.eqangle P B Q P B R)
    (hQ : GeoLib.coll A B Q) (hR : GeoLib.coll C B R)
    (hQB : Q ≠ B) (hRB : R ≠ B)
    (hnc_BA : GeoLib.ncoll P B A) (hnc_BC : GeoLib.ncoll P B C)
    (hsum_lt : EuclidGeom.angMeasure A B P + EuclidGeom.angMeasure P B C < 180) :
    GeoLib.eqangle A B P P B C := by
  have hPB : P ≠ B := fun h => hnc_BA (by rw [h]; exact coll_refl_12 B A)
  have hba : A ≠ B := fun h => hnc_BA (by rw [h]; exact coll_refl_23 P B)
  have hbc : C ≠ B := fun h => hnc_BC (by rw [h]; exact coll_refl_23 P B)
  have hQ_case :
      EuclidGeom.angMeasure A B P = EuclidGeom.angMeasure Q B P ∨
      EuclidGeom.angMeasure A B P + EuclidGeom.angMeasure Q B P = 180 := by
    rcases coll_five_positions (coll_swap_12 hQ) (Ne.symm hba) with hb1 | heq1 | hb2 | heq2 | hb3
    · right
      have hst := CoreStatementAxioms.straight_angle Q B A P (between_symm hb1)
        (ncoll_swap_12 (ncoll_swap_23 (ncoll_swap_12 (ncoll_transfer_coll_ne hnc_BA (coll_swap_12 hQ) (Ne.symm hQB)))))
      rw [angMeasure_comm P B A] at hst
      linear_combination hst
    · exact False.elim (hQB heq1.symm)
    · left; rw [angMeasure_comm A B P, angMeasure_comm Q B P]; exact (ang_ray_between_left P hb2).symm
    · left; rw [← heq2]
    · left; rw [angMeasure_comm A B P, angMeasure_comm Q B P]; exact ang_ray_between_left P hb3
  have hR_case :
      EuclidGeom.angMeasure P B C = EuclidGeom.angMeasure R B P ∨
      EuclidGeom.angMeasure P B C + EuclidGeom.angMeasure R B P = 180 := by
    rcases coll_five_positions (coll_swap_12 hR) (Ne.symm hbc) with hb1 | heq1 | hb2 | heq2 | hb3
    · right
      have hst := CoreStatementAxioms.straight_angle R B C P (between_symm hb1)
        (ncoll_swap_12 (ncoll_swap_23 (ncoll_swap_12 (ncoll_transfer_coll_ne hnc_BC (coll_swap_12 hR) (Ne.symm hRB)))))
      linear_combination hst
    · exact False.elim (hRB heq1.symm)
    · left; rw [angMeasure_comm R B P]; exact (ang_ray_between_left P hb2).symm
    · left; rw [← heq2, angMeasure_comm C B P]
    · left; rw [angMeasure_comm R B P]; exact ang_ray_between_left P hb3
  have hQR_eq : EuclidGeom.angMeasure Q B P = EuclidGeom.angMeasure R B P := by
    have hm := heq.2.2.2.2
    rw [angMeasure_comm P B Q, angMeasure_comm P B R] at hm
    exact hm
  have hmeas : EuclidGeom.angMeasure A B P = EuclidGeom.angMeasure P B C := by
    rcases hQ_case with hQ1 | hQ2
    · rcases hR_case with hR1 | hR2
      · linear_combination hQ1 + hQR_eq - hR1
      · have h180 : EuclidGeom.angMeasure A B P + EuclidGeom.angMeasure P B C = 180 := by
          linear_combination hQ1 + hR2 + hQR_eq
        exact False.elim (lt_irrefl (180 : ℝ) (h180 ▸ hsum_lt))
    · rcases hR_case with hR1 | hR2
      · have h180 : EuclidGeom.angMeasure A B P + EuclidGeom.angMeasure P B C = 180 := by
          linear_combination hQ2 + hR1 - hQR_eq
        exact False.elim (lt_irrefl (180 : ℝ) (h180 ▸ hsum_lt))
      · linear_combination hQ2 - hR2 - hQR_eq
  exact ⟨hba, Ne.symm hPB, hPB, Ne.symm hbc, hmeas⟩

end GeoLib.Builtins
