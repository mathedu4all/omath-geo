import GeoLib.Predicates

/-!
# GeoLib.Statements — 198/429 `.thm` Statements (219 Lean Declarations, Auto-Generated)

Generated from `lib/theorems/*.thm` by `scripts/export_lean.py`. Do not edit manually.
Order: axioms -> definitions -> referenced unproved lemmas in topological proof-dependency order.

Zero global `axiom` declarations: all statements are packaged as `Prop` fields in
`GeoLib.CoreStatementAxioms` (axioms & predicate definitions) and `GeoLib.UnprovedStatements`
(strictly limited to unproved lemmas actually referenced by `GeoLib.Proofs` / `GeoLib.Builtins`;
proved theorems in `GeoLib.Proofs` and unreferenced open conjectures in `GeoLib.OpenProblems`
are excluded so neither circular proofs nor unproved leaf conjectures can pollute `EuclidGeomAxioms`).
-/

namespace GeoLib

/-- Core `.thm` axioms (`kind: axiom`) and predicate definitions (`kind: definition`). -/
class CoreStatementAxioms (Pt : Type) [EuclidGeom Pt] : Prop where
  arc_addition : ∀ (P : Pt) (Q : Pt) (R : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.onCircle P W) →
      (GeoLib.onCircle Q W) →
      (GeoLib.onCircle R W) →
      (GeoLib.ccw P Q R) →
      ((EuclidGeom.arcMeasure W P R) = ((EuclidGeom.arcMeasure W P Q) + (EuclidGeom.arcMeasure W Q R)))
  area_additivity_cevian : ∀ (A : Pt) (B : Pt) (C : Pt) (H : Pt),
      (GeoLib.between B H C) →
      ((EuclidGeom.triArea A B C) = ((EuclidGeom.triArea A B H) + (EuclidGeom.triArea A H C)))
  area_additivity_diagonal : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (A ≠ C) →
      (¬ (GeoLib.sameSide B D (EuclidGeom.lineOf A C))) →
      ((EuclidGeom.quadArea A B C D) = ((EuclidGeom.triArea A B C) + (EuclidGeom.triArea A C D)))
  area_invariance : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (GeoLib.congtri A B C D E F) →
      ((EuclidGeom.triArea A B C) = (EuclidGeom.triArea D E F))
  area_rectangle : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (GeoLib.rectangle A B C D) →
      ((EuclidGeom.quadArea A B C D) = ((EuclidGeom.segLen A B) * (EuclidGeom.segLen B C)))
  between_exchange : ∀ (A : Pt) (P : Pt) (G : Pt) (D : Pt),
      (GeoLib.between A P G) →
      (GeoLib.between A G D) →
      ((GeoLib.between P G D) ∧ (GeoLib.between A P D))
  between_unique_middle : ∀ (A : Pt) (B : Pt) (C : Pt),
      (GeoLib.between A B C) →
      ((¬ (GeoLib.between B A C)) ∧ (¬ (GeoLib.between A C B)))
  circle_area_formula : ∀ (O : Pt) (A : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.isCentre O W) →
      (GeoLib.onCircle A W) →
      ((EuclidGeom.circleArea W) = (((EuclidGeom.circumference W) * (EuclidGeom.segLen O A)) / (2 : ℝ)))
  collinear_transitive : ∀ (A : Pt) (M : Pt) (O : Pt) (C : Pt),
      (GeoLib.coll A M O) →
      (GeoLib.coll A M C) →
      (GeoLib.gt (EuclidGeom.segLen A M) (0 : ℝ)) →
      (GeoLib.coll A O C)
  congruent_triangle_judgment_sas : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (GeoLib.ncoll A B C) →
      (GeoLib.cong A B D E) →
      (GeoLib.eqangle B A C E D F) →
      (GeoLib.cong A C D F) →
      (GeoLib.congtri A B C D E F)
  line_membership_collinear : ∀ (L : EuclidGeom.Line Pt) (A : Pt) (B : Pt) (P : Pt),
      (GeoLib.onLine A L) →
      (GeoLib.onLine B L) →
      (GeoLib.onLine P L) →
      (¬ (GeoLib.same_point A B)) →
      (GeoLib.coll A B P)
  parallel_judgment_corresponding_angle : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (GeoLib.corresponding A B C D E F (EuclidGeom.lineOf B E)) →
      (GeoLib.eqangle A B C D E F) →
      (GeoLib.ncoll A B E) →
      (GeoLib.ncoll D B E) →
      (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf D E))
  parallel_unique : ∀ (A : Pt) (B : Pt) (C : Pt) (m : EuclidGeom.Line Pt),
      (GeoLib.para_strict (EuclidGeom.lineOf A B) m) →
      (GeoLib.para_strict (EuclidGeom.lineOf A C) m) →
      (GeoLib.coll A B C)
  pasch_crosses_other_side : ∀ (A : Pt) (B : Pt) (C : Pt) (P : Pt) (Q : Pt),
      (GeoLib.ncoll A B C) →
      (GeoLib.sameSide A C (EuclidGeom.lineOf P Q)) →
      (¬ (GeoLib.sameSide A B (EuclidGeom.lineOf P Q))) →
      (¬ (GeoLib.sameSide B C (EuclidGeom.lineOf P Q)))
  pasch_not_both : ∀ (A : Pt) (B : Pt) (C : Pt) (P : Pt) (Q : Pt),
      (GeoLib.ncoll A B C) →
      (GeoLib.ncoll A P Q) →
      (GeoLib.ncoll B P Q) →
      (GeoLib.ncoll C P Q) →
      (¬ (GeoLib.sameSide A B (EuclidGeom.lineOf P Q))) →
      (¬ (GeoLib.sameSide A C (EuclidGeom.lineOf P Q))) →
      (GeoLib.sameSide B C (EuclidGeom.lineOf P Q))
  perp_parallel_perp_postulate : ∀ (A1 : Pt) (A2 : Pt) (B1 : Pt) (B2 : Pt) (C1 : Pt) (C2 : Pt) (D1 : Pt) (D2 : Pt),
      (GeoLib.para (EuclidGeom.lineOf A1 A2) (EuclidGeom.lineOf B1 B2)) →
      (GeoLib.perp (EuclidGeom.lineOf A1 A2) (EuclidGeom.lineOf C1 C2)) →
      (GeoLib.perp (EuclidGeom.lineOf B1 B2) (EuclidGeom.lineOf D1 D2)) →
      (GeoLib.para (EuclidGeom.lineOf C1 C2) (EuclidGeom.lineOf D1 D2))
  perp_parallel_transfer : ∀ (A1 : Pt) (A2 : Pt) (B1 : Pt) (B2 : Pt) (C1 : Pt) (C2 : Pt),
      (GeoLib.para (EuclidGeom.lineOf A1 A2) (EuclidGeom.lineOf B1 B2)) →
      (GeoLib.perp (EuclidGeom.lineOf C1 C2) (EuclidGeom.lineOf A1 A2)) →
      (GeoLib.perp (EuclidGeom.lineOf C1 C2) (EuclidGeom.lineOf B1 B2))
  reflection_isometry : ∀ (A : Pt) (B : Pt) (C : Pt) (A2 : Pt) (B2 : Pt) (C2 : Pt) (P : Pt) (Q : Pt),
      (A ≠ B) →
      (A2 ≠ B2) →
      (B ≠ C) →
      (B2 ≠ C2) →
      (GeoLib.reflection A A2 (EuclidGeom.lineOf P Q)) →
      (GeoLib.reflection B B2 (EuclidGeom.lineOf P Q)) →
      (GeoLib.reflection C C2 (EuclidGeom.lineOf P Q)) →
      ((GeoLib.cong A B A2 B2) ∧ (GeoLib.eqangle A B C A2 B2 C2))
  reflection_isometry_c1 : ∀ (A : Pt) (B : Pt) (C : Pt) (A2 : Pt) (B2 : Pt) (C2 : Pt) (P : Pt) (Q : Pt),
      (GeoLib.reflection A A2 (EuclidGeom.lineOf P Q)) →
      (GeoLib.reflection B B2 (EuclidGeom.lineOf P Q)) →
      (GeoLib.reflection C C2 (EuclidGeom.lineOf P Q)) →
      (GeoLib.cong A B A2 B2)
  reflection_isometry_c2 : ∀ (A : Pt) (B : Pt) (C : Pt) (A2 : Pt) (B2 : Pt) (C2 : Pt) (P : Pt) (Q : Pt),
      (A ≠ B) →
      (A2 ≠ B2) →
      (B ≠ C) →
      (B2 ≠ C2) →
      (GeoLib.reflection A A2 (EuclidGeom.lineOf P Q)) →
      (GeoLib.reflection B B2 (EuclidGeom.lineOf P Q)) →
      (GeoLib.reflection C C2 (EuclidGeom.lineOf P Q)) →
      (GeoLib.eqangle A B C A2 B2 C2)
  straight_angle : ∀ (A : Pt) (M : Pt) (B : Pt) (P : Pt),
      (GeoLib.between A M B) →
      (GeoLib.ncoll A M P) →
      (((EuclidGeom.angMeasure A M P) + (EuclidGeom.angMeasure P M B)) = (180 : ℝ))
  triangle_inequality : ∀ (A : Pt) (B : Pt) (C : Pt),
      (GeoLib.ncoll A B C) →
      (GeoLib.gt ((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) (EuclidGeom.segLen A C))
  two_lines_common_point_unique : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (P : Pt) (Q : Pt),
      (GeoLib.ncoll A B C) →
      (¬ (GeoLib.same_point C D)) →
      (GeoLib.coll A B P) →
      (GeoLib.coll A B Q) →
      (GeoLib.coll C D P) →
      (GeoLib.coll C D Q) →
      (GeoLib.same_point P Q)
  alternate_interior_def : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (GeoLib.alternate_interior A B C D E F (EuclidGeom.lineOf B E)) →
      (GeoLib.ncoll A B E) →
      (GeoLib.ncoll D B E) →
      ((GeoLib.coll B E C) ∧ (GeoLib.coll B E F) ∧ (¬ (GeoLib.sameSide A D (EuclidGeom.lineOf B E))) ∧ (¬ (GeoLib.between C B E)) ∧ (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) ∧ (¬ (GeoLib.between F E B)) ∧ (GeoLib.gt (EuclidGeom.segLen E F) (0 : ℝ)))
  alternate_interior_from_position : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (GeoLib.coll B E C) →
      (GeoLib.coll B E F) →
      (¬ (GeoLib.sameSide A D (EuclidGeom.lineOf B E))) →
      (GeoLib.ncoll A B E) →
      (GeoLib.ncoll D B E) →
      (¬ (GeoLib.between C B E)) →
      (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) →
      (¬ (GeoLib.between F E B)) →
      (GeoLib.gt (EuclidGeom.segLen E F) (0 : ℝ)) →
      (GeoLib.alternate_interior A B C D E F (EuclidGeom.lineOf B E))
  alternate_interior_on_segment : ∀ (P : Pt) (A : Pt) (B : Pt) (Q : Pt),
      (¬ (GeoLib.sameSide P Q (EuclidGeom.lineOf A B))) →
      (GeoLib.ncoll P A B) →
      (GeoLib.ncoll Q A B) →
      (GeoLib.alternate_interior B A P A B Q (EuclidGeom.lineOf A B))
  angle_bisector_def : ∀ (L : EuclidGeom.Line Pt) (A : Pt) (B : Pt) (C : Pt),
      (GeoLib.isAngleBisector L A B C) →
      (GeoLib.onLine B L)
  angle_bisector_ncoll : ∀ (L : EuclidGeom.Line Pt) (A : Pt) (B : Pt) (C : Pt),
      (GeoLib.isAngleBisector L A B C) →
      (GeoLib.ncoll A B C)
  angle_bisector_property_angle_equal : ∀ (P : Pt) (A : Pt) (B : Pt) (C : Pt) (L : EuclidGeom.Line Pt),
      (B ≠ P) →
      (GeoLib.isAngleBisector L A B C) →
      (GeoLib.onLine P L) →
      (GeoLib.eqangle A B P C B P)
  angle_bisector_ray_interior : ∀ (P : Pt) (A : Pt) (B : Pt) (C : Pt) (L : EuclidGeom.Ray Pt),
      (GeoLib.isAngleBisectorRay L A B C) →
      (GeoLib.onRay P L) →
      (GeoLib.onLine P (EuclidGeom.rayToLine L)) →
      (¬ (GeoLib.same_point P B)) →
      (GeoLib.interior P A B C)
  angle_bisector_ray_unique : ∀ (A : Pt) (B : Pt) (C : Pt) (P : Pt) (Q : Pt),
      (GeoLib.eqangle A B P C B P) →
      (GeoLib.eqangle A B Q C B Q) →
      (GeoLib.ncoll A B C) →
      (GeoLib.coll B P Q)
  angle_range_noncollinear : ∀ (A : Pt) (B : Pt) (C : Pt),
      (GeoLib.gt (EuclidGeom.angMeasure A B C) (0 : ℝ)) →
      (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure A B C)) →
      (GeoLib.ncoll A B C)
  angle_same_point_extend : ∀ (X : Pt) (Y : Pt) (B : Pt) (A : Pt),
      (A ≠ B) →
      (B ≠ X) →
      (B ≠ Y) →
      (GeoLib.same_point X Y) →
      (GeoLib.eqangle A B X A B Y)
  angle_sum_split : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (GeoLib.interior D A B C) →
      ((EuclidGeom.angMeasure A B C) = ((EuclidGeom.angMeasure A B D) + (EuclidGeom.angMeasure D B C)))
  arc_complement : ∀ (P : Pt) (Q : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.onCircle P W) →
      (GeoLib.onCircle Q W) →
      (¬ (GeoLib.same_point P Q)) →
      (((EuclidGeom.arcMeasure W P Q) + (EuclidGeom.arcMeasure W Q P)) = (360 : ℝ))
  ccw_flip : ∀ (A : Pt) (B : Pt) (C : Pt),
      (¬ (GeoLib.ccw A B C)) →
      (GeoLib.ncoll A B C) →
      (GeoLib.ccw A C B)
  ccw_same_side : ∀ (X : Pt) (Y : Pt) (Z : Pt) (W : Pt),
      (X ≠ Y) →
      (GeoLib.ccw X Y Z) →
      (GeoLib.ccw X Y W) →
      (GeoLib.sameSide Z W (EuclidGeom.lineOf X Y))
  central_angle_def : ∀ (O : Pt) (B : Pt) (C : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.isCentre O W) →
      (GeoLib.onCircle B W) →
      (GeoLib.onCircle C W) →
      ((EuclidGeom.arcMeasure W B C) = (EuclidGeom.dangMeasure B O C))
  circle_center_inside : ∀ (O : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.isCentre O W) →
      (GeoLib.inCircle O W)
  circle_image_compose : ∀ (U : EuclidGeom.Transform Pt) (T1 : EuclidGeom.Transform Pt) (T2 : EuclidGeom.Transform Pt) (W0 : EuclidGeom.Circle Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt),
      (GeoLib.compositionOf U T1 T2) →
      (GeoLib.circleImage W1 T2 W0) →
      (GeoLib.circleImage W2 T1 W1) →
      (GeoLib.circleImage W2 U W0)
  circle_image_sameCircle_transfer : ∀ (U : EuclidGeom.Transform Pt) (W1 : EuclidGeom.Circle Pt) (D : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt),
      (GeoLib.circleImage D U W1) →
      (GeoLib.sameCircle D W2) →
      (GeoLib.circleImage W2 U W1)
  circle_interior_boundary_distinct : ∀ (W : EuclidGeom.Circle Pt) (M : Pt) (X : Pt),
      (GeoLib.inCircle M W) →
      (GeoLib.onCircle X W) →
      (¬ (GeoLib.same_point M X))
  circle_radius_cong : ∀ (A : Pt) (B : Pt) (O : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.onCircle A W) →
      (GeoLib.onCircle B W) →
      (GeoLib.isCentre O W) →
      (GeoLib.cong A O B O)
  circle_radius_onCircle : ∀ (O : Pt) (A : Pt) (X : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.isCentre O W) →
      (GeoLib.onCircle A W) →
      (GeoLib.cong A O O X) →
      (GeoLib.onCircle X W)
  circumcenter_def : ∀ (O : Pt) (A : Pt) (B : Pt) (C : Pt),
      (GeoLib.isCircumcenter O A B C) →
      ((GeoLib.ncoll A B C) ∧ (GeoLib.cong A O B O) ∧ (GeoLib.cong A O C O))
  circumcenter_intro : ∀ (O : Pt) (A : Pt) (B : Pt) (C : Pt),
      (GeoLib.ncoll A B C) →
      (GeoLib.cong A O B O) →
      (GeoLib.cong A O C O) →
      (GeoLib.isCircumcenter O A B C)
  circumcircle_center : ∀ (A : Pt) (B : Pt) (C : Pt) (O : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.isCircumcenter O A B C) →
      (GeoLib.circumcircleOf W A B C) →
      (GeoLib.isCentre O W)
  circumcircle_def : ∀ (A : Pt) (B : Pt) (C : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.circumcircleOf W A B C) →
      ((GeoLib.ncoll A B C) ∧ (GeoLib.onCircle A W) ∧ (GeoLib.onCircle B W) ∧ (GeoLib.onCircle C W))
  circumcircle_intro : ∀ (A : Pt) (B : Pt) (C : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.ncoll A B C) →
      (GeoLib.onCircle A W) →
      (GeoLib.onCircle B W) →
      (GeoLib.onCircle C W) →
      (GeoLib.circumcircleOf W A B C)
  coll_same_point_extend : ∀ (A : Pt) (B : Pt) (X : Pt) (Y : Pt),
      (GeoLib.coll A B Y) →
      (GeoLib.same_point X Y) →
      (GeoLib.coll A B X)
  collinear_triangle_area_zero : ∀ (A : Pt) (B : Pt) (C : Pt),
      (GeoLib.coll A B C) →
      ((EuclidGeom.triArea A B C) = (0 : ℝ))
  congCircle_from_equal_radius : ∀ (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (O1 : Pt) (O2 : Pt) (A : Pt) (B : Pt),
      (GeoLib.isCentre O1 W1) →
      (GeoLib.isCentre O2 W2) →
      (GeoLib.onCircle A W1) →
      (GeoLib.onCircle B W2) →
      (GeoLib.cong A O1 B O2) →
      (GeoLib.congCircle W1 W2)
  congruent_triangle_property_angle_equal : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (A ≠ B) →
      (A ≠ C) →
      (B ≠ C) →
      (D ≠ E) →
      (D ≠ F) →
      (E ≠ F) →
      (GeoLib.congtri A B C D E F) →
      ((GeoLib.eqangle B A C E D F) ∧ (GeoLib.eqangle A B C D E F) ∧ (GeoLib.eqangle A C B D F E))
  congruent_triangle_property_angle_equal_c1 : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (A ≠ B) →
      (A ≠ C) →
      (D ≠ E) →
      (D ≠ F) →
      (GeoLib.congtri A B C D E F) →
      (GeoLib.eqangle B A C E D F)
  congruent_triangle_property_angle_equal_c2 : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (A ≠ B) →
      (B ≠ C) →
      (D ≠ E) →
      (E ≠ F) →
      (GeoLib.congtri A B C D E F) →
      (GeoLib.eqangle A B C D E F)
  congruent_triangle_property_angle_equal_c3 : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (A ≠ C) →
      (B ≠ C) →
      (D ≠ F) →
      (E ≠ F) →
      (GeoLib.congtri A B C D E F) →
      (GeoLib.eqangle A C B D F E)
  congruent_triangle_property_line_equal : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (GeoLib.congtri A B C D E F) →
      ((GeoLib.cong A B D E) ∧ (GeoLib.cong B C E F) ∧ (GeoLib.cong A C D F))
  corresponding_def : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (GeoLib.corresponding A B C D E F (EuclidGeom.lineOf B E)) →
      (GeoLib.ncoll A B E) →
      (GeoLib.ncoll D B E) →
      ((GeoLib.coll B E C) ∧ (GeoLib.coll B E F) ∧ (GeoLib.sameSide A D (EuclidGeom.lineOf B E)) ∧ (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) ∧ (GeoLib.gt (EuclidGeom.segLen E F) (0 : ℝ)) ∧ ((GeoLib.between C B E) ∨ (GeoLib.between B E F)) ∧ ((¬ (GeoLib.between C B E)) ∨ (¬ (GeoLib.between B E F))))
  corresponding_from_position : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (GeoLib.coll B E C) →
      (GeoLib.coll B E F) →
      (GeoLib.sameSide A D (EuclidGeom.lineOf B E)) →
      (GeoLib.ncoll A B E) →
      (GeoLib.ncoll D B E) →
      (¬ (GeoLib.between C B E)) →
      (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) →
      (GeoLib.between B E F) →
      (GeoLib.corresponding A B C D E F (EuclidGeom.lineOf B E))
  directed_angle_projection : ∀ (A : Pt) (V : Pt) (C : Pt),
      (A ≠ V) →
      (C ≠ V) →
      (GeoLib.ccw V A C) →
      ((EuclidGeom.dangMeasure A V C) = (EuclidGeom.angMeasure A V C))
  directed_angle_projection_reflex : ∀ (A : Pt) (V : Pt) (C : Pt),
      (A ≠ V) →
      (C ≠ V) →
      (GeoLib.ccw V C A) →
      ((EuclidGeom.dangMeasure A V C) = ((-(EuclidGeom.angMeasure A V C)) + (360 : ℝ)))
  directed_straight_angle : ∀ (A : Pt) (O : Pt) (D : Pt),
      (GeoLib.between A O D) →
      ((EuclidGeom.dangMeasure A O D) = (180 : ℝ))
  distinct_points_positive_length : ∀ (X : Pt) (Y : Pt),
      (¬ (GeoLib.same_point X Y)) →
      (GeoLib.gt (EuclidGeom.segLen X Y) (0 : ℝ))
  eqratio_gt_transfer : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt) (G : Pt) (H : Pt),
      (GeoLib.eqratio A B C D E F G H) →
      (GeoLib.gt (EuclidGeom.segLen A B) (EuclidGeom.segLen C D)) →
      (GeoLib.gt (EuclidGeom.segLen G H) (0 : ℝ)) →
      (GeoLib.gt (EuclidGeom.segLen E F) (EuclidGeom.segLen G H))
  equal_radius_from_congCircle : ∀ (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (O1 : Pt) (O2 : Pt) (A : Pt) (B : Pt),
      (GeoLib.congCircle W1 W2) →
      (GeoLib.isCentre O1 W1) →
      (GeoLib.isCentre O2 W2) →
      (GeoLib.onCircle A W1) →
      (GeoLib.onCircle B W2) →
      (GeoLib.cong A O1 B O2)
  image_circle_center : ∀ (T : EuclidGeom.Transform Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (O1 : Pt) (O2 : Pt),
      (GeoLib.circleImage W2 T W1) →
      (GeoLib.pointImage O2 T O1) →
      (GeoLib.isCentre O1 W1) →
      (GeoLib.isCentre O2 W2)
  image_circle_is_similar : ∀ (T : EuclidGeom.Transform Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt),
      (GeoLib.circleImage W2 T W1) →
      (GeoLib.simCircle W1 W2)
  image_circle_onCircle_transfer : ∀ (T : EuclidGeom.Transform Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (X1 : Pt) (X2 : Pt),
      (GeoLib.circleImage W2 T W1) →
      (GeoLib.pointImage X2 T X1) →
      (GeoLib.onCircle X1 W1) →
      (GeoLib.onCircle X2 W2)
  image_circle_tangent_transfer : ∀ (T : EuclidGeom.Transform Pt) (L : EuclidGeom.Line Pt) (L1 : EuclidGeom.Line Pt) (W : EuclidGeom.Circle Pt) (W1 : EuclidGeom.Circle Pt) (P : Pt) (P1 : Pt),
      (GeoLib.tangent L W P) →
      (GeoLib.lineImage L1 T L) →
      (GeoLib.circleImage W1 T W) →
      (GeoLib.pointImage P1 T P) →
      (GeoLib.tangent L1 W1 P1)
  interior_from_two_sides : ∀ (A : Pt) (B : Pt) (C : Pt) (P : Pt),
      (GeoLib.sameSide P C (EuclidGeom.lineOf A B)) →
      (GeoLib.sameSide P A (EuclidGeom.lineOf B C)) →
      (GeoLib.interior P A B C)
  interior_sides : ∀ (A : Pt) (B : Pt) (C : Pt) (P : Pt),
      (GeoLib.interior P A B C) →
      ((GeoLib.sameSide P C (EuclidGeom.lineOf A B)) ∧ (GeoLib.sameSide P A (EuclidGeom.lineOf B C)))
  isometry_compose : ∀ (U : EuclidGeom.Transform Pt) (T1 : EuclidGeom.Transform Pt) (T2 : EuclidGeom.Transform Pt),
      (GeoLib.compositionOf U T1 T2) →
      (GeoLib.isometry T1) →
      (GeoLib.isometry T2) →
      (GeoLib.isometry U)
  isometry_inverse : ∀ (U : EuclidGeom.Transform Pt) (T : EuclidGeom.Transform Pt),
      (GeoLib.inverseOf U T) →
      (GeoLib.isometry T) →
      (GeoLib.isometry U)
  isometry_preserves_congruence : ∀ (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt) (D1 : Pt),
      (GeoLib.isometry T) →
      (GeoLib.pointImage A1 T A) →
      (GeoLib.pointImage B1 T B) →
      (GeoLib.pointImage C1 T C) →
      (GeoLib.pointImage D1 T D) →
      (GeoLib.cong A B C D) →
      (GeoLib.cong A1 B1 C1 D1)
  length_same_point_extend : ∀ (X : Pt) (Y : Pt) (Z : Pt),
      (GeoLib.same_point X Y) →
      (GeoLib.cong X Z Y Z)
  line_image_compose : ∀ (U : EuclidGeom.Transform Pt) (T1 : EuclidGeom.Transform Pt) (T2 : EuclidGeom.Transform Pt) (L0 : EuclidGeom.Line Pt) (L1 : EuclidGeom.Line Pt) (L2 : EuclidGeom.Line Pt),
      (GeoLib.compositionOf U T1 T2) →
      (GeoLib.lineImage L1 T2 L0) →
      (GeoLib.lineImage L2 T1 L1) →
      (GeoLib.lineImage L2 U L0)
  line_image_onLine_transfer : ∀ (T : EuclidGeom.Transform Pt) (P : Pt) (P1 : Pt) (L : EuclidGeom.Line Pt) (L1 : EuclidGeom.Line Pt),
      (GeoLib.onLine P L) →
      (GeoLib.pointImage P1 T P) →
      (GeoLib.lineImage L1 T L) →
      (GeoLib.onLine P1 L1)
  line_image_oppositeSide_transfer : ∀ (T : EuclidGeom.Transform Pt) (P : Pt) (Q : Pt) (P1 : Pt) (Q1 : Pt) (L : EuclidGeom.Line Pt) (L1 : EuclidGeom.Line Pt),
      (¬ (GeoLib.sameSide_inclusive P Q L)) →
      (GeoLib.pointImage P1 T P) →
      (GeoLib.pointImage Q1 T Q) →
      (GeoLib.lineImage L1 T L) →
      (¬ (GeoLib.sameSide_inclusive P1 Q1 L1))
  line_image_para_transfer : ∀ (T : EuclidGeom.Transform Pt) (L : EuclidGeom.Line Pt) (M : EuclidGeom.Line Pt) (L1 : EuclidGeom.Line Pt) (M1 : EuclidGeom.Line Pt),
      (GeoLib.lineImage L1 T L) →
      (GeoLib.lineImage M1 T M) →
      (GeoLib.para_strict L M) →
      (GeoLib.para_strict L1 M1)
  line_image_perp_transfer : ∀ (T : EuclidGeom.Transform Pt) (L : EuclidGeom.Line Pt) (M : EuclidGeom.Line Pt) (L1 : EuclidGeom.Line Pt) (M1 : EuclidGeom.Line Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt),
      (GeoLib.circleImage W2 T W1) →
      (GeoLib.lineImage L1 T L) →
      (GeoLib.lineImage M1 T M) →
      (GeoLib.perp L M) →
      (GeoLib.perp L1 M1)
  line_image_sameSide_transfer : ∀ (T : EuclidGeom.Transform Pt) (P : Pt) (Q : Pt) (P1 : Pt) (Q1 : Pt) (L : EuclidGeom.Line Pt) (L1 : EuclidGeom.Line Pt),
      (GeoLib.sameSide P Q L) →
      (GeoLib.pointImage P1 T P) →
      (GeoLib.pointImage Q1 T Q) →
      (GeoLib.lineImage L1 T L) →
      (GeoLib.sameSide P1 Q1 L1)
  line_membership_from_collinear : ∀ (L : EuclidGeom.Line Pt) (X : Pt) (Y : Pt) (P : Pt),
      (GeoLib.onLine X L) →
      (GeoLib.onLine Y L) →
      (GeoLib.coll X Y P) →
      (¬ (GeoLib.same_point X Y)) →
      (GeoLib.onLine P L)
  major_arc_distinct : ∀ (A : Pt) (B : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.gt (EuclidGeom.arcMeasure W A B) (180 : ℝ)) →
      (¬ (GeoLib.same_point A B))
  midpoint_def : ∀ (M : Pt) (A : Pt) (B : Pt),
      (GeoLib.midp M A B) →
      ((GeoLib.cong A M B M) ∧ (GeoLib.coll A M B) ∧ ((EuclidGeom.segLen A B) = ((EuclidGeom.segLen A M) * (2 : ℝ))))
  midpoint_judgment_cong : ∀ (M : Pt) (A : Pt) (B : Pt),
      (GeoLib.cong A M B M) →
      (GeoLib.between A M B) →
      (GeoLib.midp M A B)
  midpoint_unique : ∀ (M : Pt) (N : Pt) (A : Pt) (B : Pt),
      (GeoLib.midp M A B) →
      (GeoLib.midp N A B) →
      (GeoLib.same_point M N)
  minor_arc_central_angle : ∀ (A : Pt) (B : Pt) (O : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.isCentre O W) →
      (GeoLib.onCircle A W) →
      (GeoLib.onCircle B W) →
      (GeoLib.gt (180 : ℝ) (EuclidGeom.arcMeasure W A B)) →
      ((EuclidGeom.arcMeasure W A B) = (EuclidGeom.angMeasure A O B))
  ncoll_distinct : ∀ (A : Pt) (B : Pt) (C : Pt),
      (GeoLib.ncoll A B C) →
      ((¬ (GeoLib.same_point A B)) ∧ (¬ (GeoLib.same_point B C)) ∧ (¬ (GeoLib.same_point C A)))
  noncollinear_angle_range : ∀ (A : Pt) (B : Pt) (C : Pt),
      (GeoLib.ncoll A B C) →
      ((GeoLib.gt (EuclidGeom.angMeasure A B C) (0 : ℝ)) ∧ (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure A B C)))
  onRay_collinear_forward : ∀ (M : Pt) (C : Pt) (X : Pt),
      (GeoLib.onRay X (EuclidGeom.rayOf M C)) →
      ((GeoLib.coll X M C) ∧ (¬ (GeoLib.between X M C)))
  onRay_from_collinear_forward : ∀ (X : Pt) (M : Pt) (C : Pt),
      (C ≠ M) →
      (GeoLib.coll X M C) →
      (¬ (GeoLib.between X M C)) →
      (GeoLib.onRay X (EuclidGeom.rayOf M C))
  opposite_side_ccw : ∀ (X : Pt) (Y : Pt) (Z : Pt) (W : Pt),
      (¬ (GeoLib.sameSide_inclusive Z W (EuclidGeom.lineOf X Y))) →
      (GeoLib.ccw X Y Z) →
      (GeoLib.ccw Y X W)
  opposite_side_line_extend : ∀ (X : Pt) (Y : Pt) (P : Pt) (Q : Pt) (R : Pt),
      (P ≠ Q) →
      (¬ (GeoLib.sameSide X Y (EuclidGeom.lineOf P Q))) →
      (GeoLib.coll P Q R) →
      (GeoLib.gt (EuclidGeom.segLen P R) (0 : ℝ)) →
      (¬ (GeoLib.sameSide X Y (EuclidGeom.lineOf P R)))
  opposite_side_strict : ∀ (A : Pt) (B : Pt) (P : Pt) (Q : Pt),
      (¬ (GeoLib.sameSide A B (EuclidGeom.lineOf P Q))) →
      (GeoLib.ncoll A P Q) →
      (GeoLib.ncoll B P Q) →
      (¬ (GeoLib.sameSide_inclusive A B (EuclidGeom.lineOf P Q)))
  opposite_side_strict_noncollinear : ∀ (A : Pt) (B : Pt) (P : Pt) (Q : Pt),
      (¬ (GeoLib.sameSide_inclusive A B (EuclidGeom.lineOf P Q))) →
      ((GeoLib.ncoll A P Q) ∧ (GeoLib.ncoll B P Q))
  orientation_preserving_ccw : ∀ (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt),
      (GeoLib.orientationPreserving T) →
      (GeoLib.pointImage A1 T A) →
      (GeoLib.pointImage B1 T B) →
      (GeoLib.pointImage C1 T C) →
      (GeoLib.ccw A B C) →
      (GeoLib.ccw A1 B1 C1)
  orientation_preserving_compose : ∀ (U : EuclidGeom.Transform Pt) (T1 : EuclidGeom.Transform Pt) (T2 : EuclidGeom.Transform Pt),
      (GeoLib.compositionOf U T1 T2) →
      (GeoLib.orientationPreserving T1) →
      (GeoLib.orientationPreserving T2) →
      (GeoLib.orientationPreserving U)
  orientation_preserving_compose_reversing : ∀ (U : EuclidGeom.Transform Pt) (T1 : EuclidGeom.Transform Pt) (T2 : EuclidGeom.Transform Pt),
      (GeoLib.compositionOf U T1 T2) →
      (GeoLib.orientationReversing T1) →
      (GeoLib.orientationReversing T2) →
      (GeoLib.orientationPreserving U)
  orientation_preserving_inverse : ∀ (U : EuclidGeom.Transform Pt) (T : EuclidGeom.Transform Pt),
      (GeoLib.inverseOf U T) →
      (GeoLib.orientationPreserving T) →
      (GeoLib.orientationPreserving U)
  orientation_reversing_ccw : ∀ (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt),
      (GeoLib.orientationReversing T) →
      (GeoLib.pointImage A1 T A) →
      (GeoLib.pointImage B1 T B) →
      (GeoLib.pointImage C1 T C) →
      (GeoLib.ccw A B C) →
      (GeoLib.ccw A1 C1 B1)
  orientation_reversing_compose : ∀ (U : EuclidGeom.Transform Pt) (T1 : EuclidGeom.Transform Pt) (T2 : EuclidGeom.Transform Pt),
      (GeoLib.compositionOf U T1 T2) →
      (GeoLib.orientationReversing T1) →
      (GeoLib.orientationPreserving T2) →
      (GeoLib.orientationReversing U)
  orientation_reversing_compose_reverse : ∀ (U : EuclidGeom.Transform Pt) (T1 : EuclidGeom.Transform Pt) (T2 : EuclidGeom.Transform Pt),
      (GeoLib.compositionOf U T1 T2) →
      (GeoLib.orientationPreserving T1) →
      (GeoLib.orientationReversing T2) →
      (GeoLib.orientationReversing U)
  orientation_reversing_inverse : ∀ (U : EuclidGeom.Transform Pt) (T : EuclidGeom.Transform Pt),
      (GeoLib.inverseOf U T) →
      (GeoLib.orientationReversing T) →
      (GeoLib.orientationReversing U)
  outCircle_def : ∀ (X : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.outCircle X W) →
      ((¬ (GeoLib.inCircle X W)) ∧ (¬ (GeoLib.onCircle X W)))
  outCircle_intro : ∀ (X : Pt) (W : EuclidGeom.Circle Pt),
      (¬ (GeoLib.inCircle X W)) →
      (¬ (GeoLib.onCircle X W)) →
      (GeoLib.outCircle X W)
  para_line_extend : ∀ (X : Pt) (Y : Pt) (Z : Pt) (W : Pt) (W2 : Pt),
      (W2 ≠ Z) →
      (GeoLib.para_strict (EuclidGeom.lineOf X Y) (EuclidGeom.lineOf W Z)) →
      (GeoLib.coll Z W W2) →
      (GeoLib.para_strict (EuclidGeom.lineOf X Y) (EuclidGeom.lineOf W2 Z))
  para_strict_noncollinear : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) →
      ((GeoLib.ncoll A B C) ∧ (GeoLib.ncoll A B D))
  parallelogram_def : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (A ≠ B) →
      (A ≠ D) →
      (B ≠ C) →
      (C ≠ D) →
      (GeoLib.parallelogram A B C D) →
      ((GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) ∧ (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf A D)))
  parallelogram_def_c1 : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (A ≠ B) →
      (C ≠ D) →
      (GeoLib.parallelogram A B C D) →
      (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D))
  parallelogram_def_c2 : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (A ≠ D) →
      (B ≠ C) →
      (GeoLib.parallelogram A B C D) →
      (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf A D))
  parallelogram_def_intro : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) →
      (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf A D)) →
      (GeoLib.ncoll A B C) →
      (GeoLib.parallelogram A B C D)
  perp_bisector_def : ∀ (L : EuclidGeom.Line Pt) (A : Pt) (B : Pt) (M : Pt),
      (GeoLib.isPerpBisector L A B) →
      (GeoLib.midp M A B) →
      (GeoLib.onLine M L)
  perp_bisector_property : ∀ (L : EuclidGeom.Line Pt) (A : Pt) (B : Pt) (M : Pt) (P : Pt),
      (A ≠ B) →
      (M ≠ P) →
      (GeoLib.isPerpBisector L A B) →
      (GeoLib.midp M A B) →
      (GeoLib.onLine P L) →
      (GeoLib.perp (EuclidGeom.lineOf M P) (EuclidGeom.lineOf A B))
  perp_endpoints_distinct : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) →
      ((¬ (GeoLib.same_point A B)) ∧ (¬ (GeoLib.same_point C D)))
  perp_line_extend : ∀ (X : Pt) (Y : Pt) (Y2 : Pt) (Z : Pt) (W : Pt),
      (X ≠ Y2) →
      (GeoLib.perp (EuclidGeom.lineOf X Y) (EuclidGeom.lineOf W Z)) →
      (GeoLib.coll X Y Y2) →
      (GeoLib.perp (EuclidGeom.lineOf X Y2) (EuclidGeom.lineOf W Z))
  perp_same_point_extend : ∀ (L : EuclidGeom.Line Pt) (A : Pt) (X : Pt) (Y : Pt),
      (A ≠ Y) →
      (GeoLib.same_point X Y) →
      (GeoLib.perp L (EuclidGeom.lineOf A X)) →
      (GeoLib.perp L (EuclidGeom.lineOf A Y))
  perpendicular_judgment_angle : ∀ (P : Pt) (F : Pt) (X : Pt) (Y : Pt),
      (X ≠ Y) →
      ((EuclidGeom.angMeasure P F X) = (90 : ℝ)) →
      (GeoLib.coll X F Y) →
      (GeoLib.perp (EuclidGeom.lineOf F P) (EuclidGeom.lineOf X Y))
  perpendicular_line_segment : ∀ (L : EuclidGeom.Line Pt) (M : EuclidGeom.Line Pt) (P : Pt) (Q : Pt),
      (P ≠ Q) →
      (GeoLib.onLine P L) →
      (GeoLib.onLine Q L) →
      (GeoLib.perp L M) →
      (GeoLib.perp (EuclidGeom.lineOf P Q) M)
  perpendicular_lines_intersection_unique : ∀ (L : EuclidGeom.Line Pt) (M : EuclidGeom.Line Pt) (P : Pt) (Q : Pt),
      (GeoLib.perp L M) →
      (GeoLib.onLine P L) →
      (GeoLib.onLine P M) →
      (GeoLib.onLine Q L) →
      (GeoLib.onLine Q M) →
      (GeoLib.same_point P Q)
  perpendicular_property_angle : ∀ (P : Pt) (F : Pt) (X : Pt) (Y : Pt),
      (F ≠ X) →
      (F ≠ Y) →
      (GeoLib.perp (EuclidGeom.lineOf F P) (EuclidGeom.lineOf X Y)) →
      (GeoLib.coll X F Y) →
      (((EuclidGeom.angMeasure P F X) = (90 : ℝ)) ∧ ((EuclidGeom.angMeasure P F Y) = (90 : ℝ)))
  perpendicular_property_angle_c1 : ∀ (P : Pt) (F : Pt) (X : Pt) (Y : Pt),
      (F ≠ X) →
      (GeoLib.perp (EuclidGeom.lineOf F P) (EuclidGeom.lineOf X Y)) →
      (GeoLib.coll X F Y) →
      ((EuclidGeom.angMeasure P F X) = (90 : ℝ))
  perpendicular_property_angle_c2 : ∀ (P : Pt) (F : Pt) (X : Pt) (Y : Pt),
      (F ≠ Y) →
      (GeoLib.perp (EuclidGeom.lineOf F P) (EuclidGeom.lineOf X Y)) →
      (GeoLib.coll X F Y) →
      ((EuclidGeom.angMeasure P F Y) = (90 : ℝ))
  perpendicular_property_angle_line : ∀ (P : Pt) (F : Pt) (X : Pt) (L : EuclidGeom.Line Pt),
      (GeoLib.perp (EuclidGeom.lineOf F P) L) →
      (GeoLib.onLine F L) →
      (GeoLib.onLine X L) →
      (¬ (GeoLib.same_point X F)) →
      ((EuclidGeom.angMeasure P F X) = (90 : ℝ))
  perpendicular_unique : ∀ (A : Pt) (B : Pt) (C : Pt) (m : EuclidGeom.Line Pt),
      (GeoLib.perp (EuclidGeom.lineOf A B) m) →
      (GeoLib.perp (EuclidGeom.lineOf A C) m) →
      (GeoLib.coll A B C)
  point_image_between : ∀ (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt),
      (GeoLib.pointImage A1 T A) →
      (GeoLib.pointImage B1 T B) →
      (GeoLib.pointImage C1 T C) →
      (GeoLib.between A B C) →
      (GeoLib.between A1 B1 C1)
  point_image_collinear : ∀ (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt),
      (GeoLib.pointImage A1 T A) →
      (GeoLib.pointImage B1 T B) →
      (GeoLib.pointImage C1 T C) →
      (GeoLib.coll A B C) →
      (GeoLib.coll A1 B1 C1)
  point_image_eqangle : ∀ (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt),
      (A1 ≠ B1) →
      (B1 ≠ C1) →
      (GeoLib.circleImage W2 T W1) →
      (GeoLib.pointImage A1 T A) →
      (GeoLib.pointImage B1 T B) →
      (GeoLib.pointImage C1 T C) →
      (GeoLib.ncoll A B C) →
      (GeoLib.eqangle A B C A1 B1 C1)
  point_image_eqratio : ∀ (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt),
      (GeoLib.circleImage W2 T W1) →
      (GeoLib.pointImage A1 T A) →
      (GeoLib.pointImage B1 T B) →
      (GeoLib.pointImage C1 T C) →
      (GeoLib.ncoll A B C) →
      (GeoLib.eqratio A1 B1 A B A1 C1 A C)
  point_image_ncoll : ∀ (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt),
      (GeoLib.pointImage A1 T A) →
      (GeoLib.pointImage B1 T B) →
      (GeoLib.pointImage C1 T C) →
      (GeoLib.ncoll A B C) →
      (GeoLib.ncoll A1 B1 C1)
  point_image_para : ∀ (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt) (D1 : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt),
      (A1 ≠ B1) →
      (C1 ≠ D1) →
      (GeoLib.circleImage W2 T W1) →
      (GeoLib.pointImage A1 T A) →
      (GeoLib.pointImage B1 T B) →
      (GeoLib.pointImage C1 T C) →
      (GeoLib.pointImage D1 T D) →
      (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) →
      (GeoLib.para_strict (EuclidGeom.lineOf A1 B1) (EuclidGeom.lineOf C1 D1))
  point_image_perp : ∀ (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt) (D1 : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt),
      (A1 ≠ B1) →
      (C1 ≠ D1) →
      (GeoLib.circleImage W2 T W1) →
      (GeoLib.pointImage A1 T A) →
      (GeoLib.pointImage B1 T B) →
      (GeoLib.pointImage C1 T C) →
      (GeoLib.pointImage D1 T D) →
      (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) →
      (GeoLib.perp (EuclidGeom.lineOf A1 B1) (EuclidGeom.lineOf C1 D1))
  point_line_distance_def : ∀ (P : Pt) (A : Pt) (B : Pt) (Q : Pt),
      (GeoLib.coll A B Q) →
      (GeoLib.perp (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf A B)) →
      ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf A B)) = (EuclidGeom.segLen P Q))
  positive_length_distinct : ∀ (X : Pt) (Y : Pt),
      (GeoLib.gt (EuclidGeom.segLen X Y) (0 : ℝ)) →
      (¬ (GeoLib.same_point X Y))
  radius_homothety_center_fixed : ∀ (H : EuclidGeom.Transform Pt) (O : Pt) (A : Pt) (B : Pt) (O2 : Pt),
      (GeoLib.radiusHomothety H O A B) →
      (GeoLib.pointImage O2 H O) →
      (GeoLib.same_point O2 O)
  radius_homothety_preserves_radius : ∀ (H : EuclidGeom.Transform Pt) (O : Pt) (A : Pt) (B : Pt) (A2 : Pt),
      (GeoLib.radiusHomothety H O A B) →
      (GeoLib.pointImage A2 H A) →
      (GeoLib.cong A2 O B O)
  rectangle_def : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (A ≠ B) →
      (B ≠ C) →
      (GeoLib.rectangle A B C D) →
      ((GeoLib.parallelogram A B C D) ∧ (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)))
  rectangle_def_c1 : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (GeoLib.rectangle A B C D) →
      (GeoLib.parallelogram A B C D)
  rectangle_def_c2 : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (A ≠ B) →
      (B ≠ C) →
      (GeoLib.rectangle A B C D) →
      (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C))
  rhombus_def : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (GeoLib.rhombus A B C D) →
      ((GeoLib.parallelogram A B C D) ∧ (GeoLib.cong A B B C))
  sameCircle_centers_equal : ∀ (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (O1 : Pt) (O2 : Pt),
      (GeoLib.sameCircle W1 W2) →
      (GeoLib.isCentre O1 W1) →
      (GeoLib.isCentre O2 W2) →
      (GeoLib.same_point O1 O2)
  sameCircle_from_common_center_point : ∀ (O : Pt) (A : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt),
      (GeoLib.isCentre O W1) →
      (GeoLib.isCentre O W2) →
      (GeoLib.onCircle A W1) →
      (GeoLib.onCircle A W2) →
      (GeoLib.sameCircle W1 W2)
  sameCircle_from_equal_center_radii : ∀ (O : Pt) (A : Pt) (B : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt),
      (GeoLib.isCentre O W1) →
      (GeoLib.isCentre O W2) →
      (GeoLib.onCircle A W1) →
      (GeoLib.onCircle B W2) →
      (GeoLib.cong A O B O) →
      (GeoLib.sameCircle W1 W2)
  sameCircle_onCircle_transfer : ∀ (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (X : Pt),
      (GeoLib.sameCircle W1 W2) →
      (GeoLib.onCircle X W1) →
      (GeoLib.onCircle X W2)
  same_point_collinear : ∀ (O : Pt) (P : Pt) (M : Pt),
      (GeoLib.same_point O P) →
      (GeoLib.coll O P M)
  same_point_zero_length : ∀ (X : Pt) (Y : Pt),
      (GeoLib.same_point X Y) →
      ((EuclidGeom.segLen X Y) = (0 : ℝ))
  same_side_ccw : ∀ (X : Pt) (Y : Pt) (Z : Pt) (W : Pt),
      (GeoLib.sameSide Z W (EuclidGeom.lineOf X Y)) →
      (GeoLib.ccw X Y Z) →
      (GeoLib.ccw X Y W)
  same_side_interior_def : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (GeoLib.same_side_interior A B C D E F (EuclidGeom.lineOf B E)) →
      (GeoLib.ncoll A B E) →
      (GeoLib.ncoll D B E) →
      ((GeoLib.coll B E C) ∧ (GeoLib.coll B E F) ∧ (GeoLib.sameSide A D (EuclidGeom.lineOf B E)) ∧ (¬ (GeoLib.between C B E)) ∧ (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) ∧ (¬ (GeoLib.between F E B)) ∧ (GeoLib.gt (EuclidGeom.segLen E F) (0 : ℝ)))
  same_side_interior_from_position : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (A ≠ B) →
      (D ≠ E) →
      (GeoLib.coll B E C) →
      (GeoLib.coll B E F) →
      (GeoLib.sameSide A D (EuclidGeom.lineOf B E)) →
      (¬ (GeoLib.between C B E)) →
      (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) →
      (¬ (GeoLib.between F E B)) →
      (GeoLib.gt (EuclidGeom.segLen E F) (0 : ℝ)) →
      (GeoLib.same_side_interior A B C D E F (EuclidGeom.lineOf B E))
  same_side_line_extend : ∀ (X : Pt) (Y : Pt) (P : Pt) (Q : Pt) (R : Pt),
      (GeoLib.sameSide X Y (EuclidGeom.lineOf P Q)) →
      (GeoLib.coll P Q R) →
      (GeoLib.gt (EuclidGeom.segLen P R) (0 : ℝ)) →
      (GeoLib.sameSide X Y (EuclidGeom.lineOf P R))
  same_side_noncollinear : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (GeoLib.sameSide C D (EuclidGeom.lineOf A B)) →
      ((GeoLib.ncoll A B C) ∧ (GeoLib.ncoll A B D))
  segment_ratio_point_unique : ∀ (A : Pt) (C : Pt) (X : Pt) (Y : Pt),
      (GeoLib.between A X C) →
      (GeoLib.between A Y C) →
      (GeoLib.eqratio A X C X A Y C Y) →
      (GeoLib.same_point X Y)
  segment_sum_split : ∀ (A : Pt) (D : Pt) (B : Pt),
      (GeoLib.between_inclusive A D B) →
      (((EuclidGeom.segLen A D) + (EuclidGeom.segLen D B)) = (EuclidGeom.segLen A B))
  similar_circle_compose : ∀ (W1 : EuclidGeom.Circle Pt) (T : EuclidGeom.Circle Pt) (D : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt),
      (GeoLib.simCircle W1 T) →
      (GeoLib.simCircle T D) →
      (GeoLib.sameCircle D W2) →
      (GeoLib.simCircle W1 W2)
  similar_triangle_property_angle_equal : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (A ≠ B) →
      (A ≠ C) →
      (B ≠ C) →
      (D ≠ E) →
      (D ≠ F) →
      (E ≠ F) →
      (GeoLib.simtri A B C D E F) →
      ((GeoLib.eqangle B A C E D F) ∧ (GeoLib.eqangle A B C D E F) ∧ (GeoLib.eqangle A C B D F E))
  similar_triangle_property_angle_equal_c1 : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (A ≠ B) →
      (A ≠ C) →
      (D ≠ E) →
      (D ≠ F) →
      (GeoLib.simtri A B C D E F) →
      (GeoLib.eqangle B A C E D F)
  similar_triangle_property_angle_equal_c2 : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (A ≠ B) →
      (B ≠ C) →
      (D ≠ E) →
      (E ≠ F) →
      (GeoLib.simtri A B C D E F) →
      (GeoLib.eqangle A B C D E F)
  similar_triangle_property_angle_equal_c3 : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (A ≠ C) →
      (B ≠ C) →
      (D ≠ F) →
      (E ≠ F) →
      (GeoLib.simtri A B C D E F) →
      (GeoLib.eqangle A C B D F E)
  similar_triangle_property_ratio : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (GeoLib.simtri A B C D E F) →
      ((GeoLib.eqratio A B D E B C E F) ∧ (GeoLib.eqratio B C E F A C D F) ∧ (GeoLib.eqratio A C D F A B D E))
  simtri_noncollinear : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (GeoLib.simtri A B C D E F) →
      ((GeoLib.ncoll A B C) ∧ (GeoLib.ncoll D E F))
  square_def : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (A ≠ B) →
      (B ≠ C) →
      (GeoLib.square A B C D) →
      ((GeoLib.parallelogram A B C D) ∧ (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) ∧ (GeoLib.cong A B B C))
  square_def_c1 : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (GeoLib.square A B C D) →
      (GeoLib.parallelogram A B C D)
  square_def_c2 : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (A ≠ B) →
      (B ≠ C) →
      (GeoLib.square A B C D) →
      (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C))
  square_def_c3 : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (GeoLib.square A B C D) →
      (GeoLib.cong A B B C)
  square_property_side_cong : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (GeoLib.square A B C D) →
      ((GeoLib.cong A B B C) ∧ (GeoLib.cong B C C D) ∧ (GeoLib.cong C D A D) ∧ (GeoLib.cong A D A B))
  straight_angle_between : ∀ (A : Pt) (M : Pt) (B : Pt),
      (GeoLib.between A M B) →
      ((EuclidGeom.angMeasure A M B) = (180 : ℝ))
  tangent_def : ∀ (L : EuclidGeom.Line Pt) (W : EuclidGeom.Circle Pt) (T : Pt),
      (GeoLib.tangent L W T) →
      (GeoLib.onCircle T W)
  tangent_judgment_perp_radius : ∀ (L : EuclidGeom.Line Pt) (W : EuclidGeom.Circle Pt) (T : Pt) (O : Pt),
      (GeoLib.onCircle T W) →
      (GeoLib.isCentre O W) →
      (GeoLib.onLine T L) →
      (GeoLib.perp L (EuclidGeom.lineOf O T)) →
      (GeoLib.tangent L W T)
  tangent_property_perp_radius : ∀ (L : EuclidGeom.Line Pt) (W : EuclidGeom.Circle Pt) (T : Pt) (O : Pt),
      (O ≠ T) →
      (GeoLib.tangent L W T) →
      (GeoLib.isCentre O W) →
      (GeoLib.perp L (EuclidGeom.lineOf O T))
  trig_eqangle_def : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt),
      (GeoLib.eqangle A B C D E F) →
      (((GeoLib.sinDeg (EuclidGeom.angMeasure A B C)) = (GeoLib.sinDeg (EuclidGeom.angMeasure D E F))) ∧ ((GeoLib.cosDeg (EuclidGeom.angMeasure A B C)) = (GeoLib.cosDeg (EuclidGeom.angMeasure D E F))))
  trig_right_angle_def : ∀ (A : Pt) (B : Pt) (C : Pt),
      (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) →
      (((GeoLib.cosDeg (EuclidGeom.angMeasure A B C)) = (0 : ℝ)) ∧ ((GeoLib.sinDeg (EuclidGeom.angMeasure A B C)) = (1 : ℝ)))
  trig_right_triangle_def : ∀ (A : Pt) (B : Pt) (C : Pt),
      (A ≠ C) →
      (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) →
      ((((GeoLib.cosDeg (EuclidGeom.angMeasure B A C)) * (EuclidGeom.segLen A C)) = (EuclidGeom.segLen A B)) ∧ (((EuclidGeom.segLen A C) * (GeoLib.sinDeg (EuclidGeom.angMeasure B A C))) = (EuclidGeom.segLen B C)))
  trig_right_triangle_def_c1 : ∀ (A : Pt) (B : Pt) (C : Pt),
      (A ≠ C) →
      (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) →
      (((GeoLib.cosDeg (EuclidGeom.angMeasure B A C)) * (EuclidGeom.segLen A C)) = (EuclidGeom.segLen A B))
  trig_right_triangle_def_c2 : ∀ (A : Pt) (B : Pt) (C : Pt),
      (A ≠ C) →
      (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) →
      (((EuclidGeom.segLen A C) * (GeoLib.sinDeg (EuclidGeom.angMeasure B A C))) = (EuclidGeom.segLen B C))
  trig_sin_nonzero_def : ∀ (A : Pt) (B : Pt) (C : Pt),
      (GeoLib.ncoll A B C) →
      (¬ ((GeoLib.sinDeg (EuclidGeom.angMeasure A B C)) = (0 : ℝ)))
  trig_supplementary_def : ∀ (A : Pt) (D : Pt) (B : Pt) (C : Pt),
      (A ≠ D) →
      (GeoLib.between B D C) →
      (((GeoLib.sinDeg (EuclidGeom.angMeasure A D B)) = (GeoLib.sinDeg (EuclidGeom.angMeasure A D C))) ∧ ((GeoLib.cosDeg (EuclidGeom.angMeasure A D B)) = (-(GeoLib.cosDeg (EuclidGeom.angMeasure A D C)))))
  trig_supplementary_def_c1 : ∀ (A : Pt) (D : Pt) (B : Pt) (C : Pt),
      (A ≠ D) →
      (GeoLib.between B D C) →
      ((GeoLib.sinDeg (EuclidGeom.angMeasure A D B)) = (GeoLib.sinDeg (EuclidGeom.angMeasure A D C)))
  trig_supplementary_def_c2 : ∀ (A : Pt) (D : Pt) (B : Pt) (C : Pt),
      (A ≠ D) →
      (GeoLib.between B D C) →
      ((GeoLib.cosDeg (EuclidGeom.angMeasure A D B)) = (-(GeoLib.cosDeg (EuclidGeom.angMeasure A D C))))
  zero_angle_collinear : ∀ (A : Pt) (B : Pt) (C : Pt),
      (GeoLib.coll A B C) →
      (¬ (GeoLib.between A B C)) →
      (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)) →
      (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) →
      ((EuclidGeom.angMeasure A B C) = (0 : ℝ))

/-- Minimal unproved `.thm` lemmas actually referenced by `GeoLib.Proofs` / `GeoLib.Builtins`. -/
class UnprovedStatements (Pt : Type) [EuclidGeom Pt] : Prop where
  between_endpoints_distinct : ∀ (A : Pt) (M : Pt) (B : Pt),
      (GeoLib.between A M B) →
      (¬ (GeoLib.same_point A B))
  between_left_distinct : ∀ (A : Pt) (M : Pt) (B : Pt),
      (GeoLib.between A M B) →
      (¬ (GeoLib.same_point A M))
  between_right_distinct : ∀ (A : Pt) (M : Pt) (B : Pt),
      (GeoLib.between A M B) →
      (¬ (GeoLib.same_point M B))
  chord_between_incircle : ∀ (W : EuclidGeom.Circle Pt) (U : Pt) (V : Pt) (X : Pt),
      (GeoLib.onCircle U W) →
      (GeoLib.onCircle V W) →
      (GeoLib.between U X V) →
      (GeoLib.inCircle X W)
  col_inc_onc2_between : ∀ (W : EuclidGeom.Circle Pt) (U : Pt) (V : Pt) (P : Pt),
      (¬ (GeoLib.same_point U V)) →
      (GeoLib.onCircle U W) →
      (GeoLib.onCircle V W) →
      (GeoLib.coll U V P) →
      (GeoLib.inCircle P W) →
      (GeoLib.between U P V)
  crossbar : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (X : Pt),
      (GeoLib.interior D B A C) →
      (GeoLib.coll A D X) →
      (GeoLib.coll B C X) →
      (GeoLib.between B X C)
  cyclic_quad_orientation_negative : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.onCircle A W) →
      (GeoLib.onCircle B W) →
      (GeoLib.onCircle C W) →
      (GeoLib.onCircle D W) →
      (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))) →
      (¬ (GeoLib.ccw A B C)) →
      (GeoLib.ccw A D B)
  cyclic_quad_orientation_negative_other : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.onCircle A W) →
      (GeoLib.onCircle B W) →
      (GeoLib.onCircle C W) →
      (GeoLib.onCircle D W) →
      (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))) →
      (¬ (GeoLib.ccw A B C)) →
      (GeoLib.ccw C B D)
  cyclic_quad_orientation_positive : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.onCircle A W) →
      (GeoLib.onCircle B W) →
      (GeoLib.onCircle C W) →
      (GeoLib.onCircle D W) →
      (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))) →
      (GeoLib.ccw A B C) →
      (GeoLib.ccw A B D)
  cyclic_quad_orientation_positive_other : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.onCircle A W) →
      (GeoLib.onCircle B W) →
      (GeoLib.onCircle C W) →
      (GeoLib.onCircle D W) →
      (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))) →
      (GeoLib.ccw A B C) →
      (GeoLib.ccw C D B)
  farthest_point_through_center : ∀ (D : Pt) (F : Pt) (G : Pt) (H : Pt),
      (GeoLib.between D H F) →
      (GeoLib.cong D H G H) →
      (GeoLib.gt (EuclidGeom.segLen D G) (0 : ℝ)) →
      (GeoLib.gt (EuclidGeom.segLen D F) (EuclidGeom.segLen F G))
  foot_between_when_angles_acute : ∀ (A : Pt) (B : Pt) (C : Pt) (H : Pt),
      (GeoLib.ncoll A B C) →
      (GeoLib.coll A H B) →
      (GeoLib.perp (EuclidGeom.lineOf C H) (EuclidGeom.lineOf A B)) →
      (GeoLib.gt (90 : ℝ) (EuclidGeom.angMeasure B A C)) →
      (GeoLib.gt (90 : ℝ) (EuclidGeom.angMeasure A B C)) →
      (GeoLib.between A H B)
  interior_from_segment_point : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (GeoLib.ncoll A B C) →
      (GeoLib.between B D C) →
      (GeoLib.interior D B A C)
  interior_from_smaller_angle : ∀ (A : Pt) (B : Pt) (C : Pt) (P : Pt),
      (GeoLib.sameSide C P (EuclidGeom.lineOf A B)) →
      (GeoLib.gt (EuclidGeom.angMeasure A B C) (EuclidGeom.angMeasure A B P)) →
      (GeoLib.interior P A B C)
  interior_opposite_sides : ∀ (A : Pt) (B : Pt) (C : Pt) (P : Pt),
      (GeoLib.interior P A B C) →
      (¬ (GeoLib.sameSide_inclusive A C (EuclidGeom.lineOf B P)))
  interior_point_angle_greater : ∀ (A : Pt) (B : Pt) (C : Pt) (P : Pt),
      (B ≠ P) →
      (C ≠ P) →
      (GeoLib.sameSide C P (EuclidGeom.lineOf A B)) →
      (GeoLib.sameSide A P (EuclidGeom.lineOf B C)) →
      (GeoLib.sameSide B P (EuclidGeom.lineOf A C)) →
      (GeoLib.gt (EuclidGeom.angMeasure B P C) (EuclidGeom.angMeasure B A C))
  interior_trans : ∀ (A : Pt) (B : Pt) (C : Pt) (P : Pt) (Q : Pt),
      (GeoLib.interior P A B Q) →
      (GeoLib.interior Q A B C) →
      (GeoLib.interior P A B C)
  line_circle_two_points : ∀ (W : EuclidGeom.Circle Pt) (U : Pt) (V : Pt) (X : Pt),
      (¬ (GeoLib.same_point U V)) →
      (GeoLib.coll U V X) →
      (GeoLib.onCircle U W) →
      (GeoLib.onCircle V W) →
      (GeoLib.onCircle X W) →
      ((GeoLib.same_point U X) ∨ (GeoLib.same_point V X))
  line_separation_opposite_ray : ∀ (B : Pt) (C : Pt) (E : Pt) (G : Pt),
      (GeoLib.between E B G) →
      (GeoLib.coll B E C) →
      (¬ (GeoLib.between C B E)) →
      (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) →
      (GeoLib.between G B C)
  midpoint_between : ∀ (M : Pt) (A : Pt) (B : Pt),
      (GeoLib.midp M A B) →
      (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)) →
      (GeoLib.between A M B)
  midpoint_same_endpoint : ∀ (M : Pt) (A : Pt),
      (GeoLib.midp M A A) →
      (GeoLib.same_point M A)
  onc2_mid_incircle : ∀ (O : Pt) (W : EuclidGeom.Circle Pt) (U : Pt) (V : Pt) (M : Pt),
      (GeoLib.isCentre O W) →
      (¬ (GeoLib.same_point U V)) →
      (GeoLib.onCircle U W) →
      (GeoLib.onCircle V W) →
      (GeoLib.midp M U V) →
      (GeoLib.inCircle M W)
  opposite_side_crossing_between : ∀ (E : Pt) (G : Pt) (P : Pt) (Q : Pt) (X : Pt),
      (¬ (GeoLib.sameSide_inclusive E G (EuclidGeom.lineOf P Q))) →
      (GeoLib.coll P Q X) →
      (GeoLib.coll E G X) →
      (GeoLib.between E X G)
  out_same_side : ∀ (V : Pt) (W : Pt) (X : Pt) (Y : Pt),
      (GeoLib.coll X V Y) →
      (¬ (GeoLib.between X V Y)) →
      (GeoLib.gt (EuclidGeom.segLen V Y) (0 : ℝ)) →
      (GeoLib.ncoll V W X) →
      (GeoLib.sameSide X Y (EuclidGeom.lineOf V W))
  para_strict_same_side : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) →
      (GeoLib.sameSide C D (EuclidGeom.lineOf A B))
  parallelogram_diagonal_opposite_side : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (A ≠ C) →
      (GeoLib.parallelogram A B C D) →
      (¬ (GeoLib.sameSide B D (EuclidGeom.lineOf A C)))
  parallelogram_vertex_interior_opposite_angle : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt),
      (A ≠ B) →
      (A ≠ D) →
      (GeoLib.parallelogram A B C D) →
      (GeoLib.interior C B A D)
  perpendicular_crossing_strict_opposite : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (M : Pt),
      (GeoLib.between A M B) →
      (GeoLib.between C M D) →
      (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) →
      ((¬ (GeoLib.sameSide_inclusive A B (EuclidGeom.lineOf C D))) ∧ (¬ (GeoLib.sameSide_inclusive C D (EuclidGeom.lineOf A B))))
  plane_separation_two_classes : ∀ (A : Pt) (B : Pt) (C : Pt) (P : Pt) (Q : Pt),
      (GeoLib.ncoll A P Q) →
      (GeoLib.ncoll B P Q) →
      (GeoLib.ncoll C P Q) →
      (¬ (GeoLib.sameSide A B (EuclidGeom.lineOf P Q))) →
      (¬ (GeoLib.sameSide A C (EuclidGeom.lineOf P Q))) →
      (GeoLib.sameSide B C (EuclidGeom.lineOf P Q))
  ray_shorter_between : ∀ (A : Pt) (X : Pt) (Y : Pt),
      (GeoLib.coll A X Y) →
      (¬ (GeoLib.between X A Y)) →
      (GeoLib.gt (EuclidGeom.segLen A Y) (EuclidGeom.segLen A X)) →
      (GeoLib.gt (EuclidGeom.segLen A X) (0 : ℝ)) →
      (GeoLib.between A X Y)
  same_side_opposite_side : ∀ (A : Pt) (B : Pt) (C : Pt) (L : EuclidGeom.Line Pt),
      (GeoLib.sameSide A B L) →
      (¬ (GeoLib.sameSide A C L)) →
      (¬ (GeoLib.sameSide B C L))
  same_side_transitive : ∀ (A : Pt) (P : Pt) (Q : Pt) (L : EuclidGeom.Line Pt),
      (GeoLib.sameSide A P L) →
      (GeoLib.sameSide A Q L) →
      (GeoLib.sameSide P Q L)
  segment_crosses_line_opposite_side : ∀ (A : Pt) (B : Pt) (C : Pt) (E : Pt),
      (GeoLib.between A B C) →
      (GeoLib.ncoll A B E) →
      (¬ (GeoLib.sameSide A C (EuclidGeom.lineOf B E)))
  strict_opposite_to_ts : ∀ (A : Pt) (B : Pt) (P : Pt) (Q : Pt),
      (¬ (GeoLib.sameSide_inclusive P Q (EuclidGeom.lineOf A B))) →
      (GeoLib.ncoll P A B) →
      (GeoLib.ncoll Q A B) →
      (GeoLib.ts A B P Q)
  tangent_secant_noncollinear : ∀ (P : Pt) (A : Pt) (B : Pt) (T : Pt) (O : Pt) (W : EuclidGeom.Circle Pt),
      (GeoLib.isCentre O W) →
      (GeoLib.tangent (EuclidGeom.lineOf P T) W T) →
      (GeoLib.onCircle A W) →
      (GeoLib.onCircle B W) →
      (GeoLib.between P A B) →
      (GeoLib.ncoll P T A)
  ts2_interior : ∀ (A : Pt) (B : Pt) (C : Pt) (P : Pt),
      (GeoLib.ts A C B P) →
      (GeoLib.ts B P A C) →
      (GeoLib.interior P A B C)
  ts_line_swap : ∀ (A : Pt) (B : Pt) (P : Pt) (Q : Pt),
      (GeoLib.ts A B P Q) →
      (GeoLib.ts B A P Q)
  ts_points_distinct : ∀ (A : Pt) (B : Pt) (P : Pt) (Q : Pt),
      (GeoLib.ts A B P Q) →
      (¬ (GeoLib.same_point P Q))
  ts_points_swap : ∀ (A : Pt) (B : Pt) (P : Pt) (Q : Pt),
      (GeoLib.ts A B P Q) →
      (GeoLib.ts A B Q P)
  ts_to_strict_opposite : ∀ (A : Pt) (B : Pt) (P : Pt) (Q : Pt),
      (GeoLib.ts A B P Q) →
      (¬ (GeoLib.sameSide_inclusive P Q (EuclidGeom.lineOf A B)))
  two_interior_cevians_not_parallel : ∀ (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt),
      (GeoLib.ncoll A B C) →
      (GeoLib.between B D C) →
      (GeoLib.between C E A) →
      (¬ (GeoLib.para_strict (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B E)))

end GeoLib

namespace GeoLib.Statements

/-- `arc_addition` (axiom · unproven) -/
theorem arc_addition {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (P : Pt) (Q : Pt) (R : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.onCircle P W))
    (h2 : (GeoLib.onCircle Q W))
    (h3 : (GeoLib.onCircle R W))
    (h4 : (GeoLib.ccw P Q R))
    : ((EuclidGeom.arcMeasure W P R) = ((EuclidGeom.arcMeasure W P Q) + (EuclidGeom.arcMeasure W Q R))) :=
  CoreStatementAxioms.arc_addition P Q R W h1 h2 h3 h4

/-- `area_additivity_cevian` (axiom · unproven) -/
theorem area_additivity_cevian {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (H : Pt)
    (h1 : (GeoLib.between B H C))
    : ((EuclidGeom.triArea A B C) = ((EuclidGeom.triArea A B H) + (EuclidGeom.triArea A H C))) :=
  CoreStatementAxioms.area_additivity_cevian A B C H h1

/-- `area_additivity_diagonal` (axiom · unproven) -/
theorem area_additivity_diagonal {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ C))
    (h1 : (¬ (GeoLib.sameSide B D (EuclidGeom.lineOf A C))))
    : ((EuclidGeom.quadArea A B C D) = ((EuclidGeom.triArea A B C) + (EuclidGeom.triArea A C D))) :=
  CoreStatementAxioms.area_additivity_diagonal A B C D hwfd1 h1

/-- `area_invariance` (axiom · unproven) -/
theorem area_invariance {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.congtri A B C D E F))
    : ((EuclidGeom.triArea A B C) = (EuclidGeom.triArea D E F)) :=
  CoreStatementAxioms.area_invariance A B C D E F h1

/-- `area_rectangle` (axiom · unproven) -/
theorem area_rectangle {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.rectangle A B C D))
    : ((EuclidGeom.quadArea A B C D) = ((EuclidGeom.segLen A B) * (EuclidGeom.segLen B C))) :=
  CoreStatementAxioms.area_rectangle A B C D h1

/-- `between_exchange` (axiom · unproven) -/
theorem between_exchange {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (P : Pt) (G : Pt) (D : Pt)
    (h1 : (GeoLib.between A P G))
    (h2 : (GeoLib.between A G D))
    : ((GeoLib.between P G D) ∧ (GeoLib.between A P D)) :=
  CoreStatementAxioms.between_exchange A P G D h1 h2

/-- `between_unique_middle` (axiom · unproven) -/
theorem between_unique_middle {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.between A B C))
    : ((¬ (GeoLib.between B A C)) ∧ (¬ (GeoLib.between A C B))) :=
  CoreStatementAxioms.between_unique_middle A B C h1

/-- `circle_area_formula` (axiom · unproven) -/
theorem circle_area_formula {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (O : Pt) (A : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    : ((EuclidGeom.circleArea W) = (((EuclidGeom.circumference W) * (EuclidGeom.segLen O A)) / (2 : ℝ))) :=
  CoreStatementAxioms.circle_area_formula O A W h1 h2

/-- `collinear_transitive` (axiom · unproven) -/
theorem collinear_transitive {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (M : Pt) (O : Pt) (C : Pt)
    (h1 : (GeoLib.coll A M O))
    (h2 : (GeoLib.coll A M C))
    (h3 : (GeoLib.gt (EuclidGeom.segLen A M) (0 : ℝ)))
    : (GeoLib.coll A O C) :=
  CoreStatementAxioms.collinear_transitive A M O C h1 h2 h3

/-- `congruent_triangle_judgment_sas` (axiom · unproven) -/
theorem congruent_triangle_judgment_sas {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.cong A B D E))
    (h3 : (GeoLib.eqangle B A C E D F))
    (h4 : (GeoLib.cong A C D F))
    : (GeoLib.congtri A B C D E F) :=
  CoreStatementAxioms.congruent_triangle_judgment_sas A B C D E F h1 h2 h3 h4

/-- `line_membership_collinear` (axiom · unproven) -/
theorem line_membership_collinear {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (L : EuclidGeom.Line Pt) (A : Pt) (B : Pt) (P : Pt)
    (h1 : (GeoLib.onLine A L))
    (h2 : (GeoLib.onLine B L))
    (h3 : (GeoLib.onLine P L))
    (h4 : (¬ (GeoLib.same_point A B)))
    : (GeoLib.coll A B P) :=
  CoreStatementAxioms.line_membership_collinear L A B P h1 h2 h3 h4

/-- `parallel_judgment_corresponding_angle` (axiom · unproven) -/
theorem parallel_judgment_corresponding_angle {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.corresponding A B C D E F (EuclidGeom.lineOf B E)))
    (h2 : (GeoLib.eqangle A B C D E F))
    (h3 : (GeoLib.ncoll A B E))
    (h4 : (GeoLib.ncoll D B E))
    : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf D E)) :=
  CoreStatementAxioms.parallel_judgment_corresponding_angle A B C D E F h1 h2 h3 h4

/-- `parallel_unique` (axiom · unproven) -/
theorem parallel_unique {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (m : EuclidGeom.Line Pt)
    (h1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) m))
    (h2 : (GeoLib.para_strict (EuclidGeom.lineOf A C) m))
    : (GeoLib.coll A B C) :=
  CoreStatementAxioms.parallel_unique A B C m h1 h2

/-- `pasch_crosses_other_side` (axiom · unproven) -/
theorem pasch_crosses_other_side {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt) (Q : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.sameSide A C (EuclidGeom.lineOf P Q)))
    (h3 : (¬ (GeoLib.sameSide A B (EuclidGeom.lineOf P Q))))
    : (¬ (GeoLib.sameSide B C (EuclidGeom.lineOf P Q))) :=
  CoreStatementAxioms.pasch_crosses_other_side A B C P Q h1 h2 h3

/-- `pasch_not_both` (axiom · unproven) -/
theorem pasch_not_both {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt) (Q : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.ncoll A P Q))
    (h3 : (GeoLib.ncoll B P Q))
    (h4 : (GeoLib.ncoll C P Q))
    (h5 : (¬ (GeoLib.sameSide A B (EuclidGeom.lineOf P Q))))
    (h6 : (¬ (GeoLib.sameSide A C (EuclidGeom.lineOf P Q))))
    : (GeoLib.sameSide B C (EuclidGeom.lineOf P Q)) :=
  CoreStatementAxioms.pasch_not_both A B C P Q h1 h2 h3 h4 h5 h6

/-- `perp_parallel_perp_postulate` (axiom · unproven) -/
theorem perp_parallel_perp_postulate {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A1 : Pt) (A2 : Pt) (B1 : Pt) (B2 : Pt) (C1 : Pt) (C2 : Pt) (D1 : Pt) (D2 : Pt)
    (h1 : (GeoLib.para (EuclidGeom.lineOf A1 A2) (EuclidGeom.lineOf B1 B2)))
    (h2 : (GeoLib.perp (EuclidGeom.lineOf A1 A2) (EuclidGeom.lineOf C1 C2)))
    (h3 : (GeoLib.perp (EuclidGeom.lineOf B1 B2) (EuclidGeom.lineOf D1 D2)))
    : (GeoLib.para (EuclidGeom.lineOf C1 C2) (EuclidGeom.lineOf D1 D2)) :=
  CoreStatementAxioms.perp_parallel_perp_postulate A1 A2 B1 B2 C1 C2 D1 D2 h1 h2 h3

/-- `perp_parallel_transfer` (axiom · unproven) -/
theorem perp_parallel_transfer {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A1 : Pt) (A2 : Pt) (B1 : Pt) (B2 : Pt) (C1 : Pt) (C2 : Pt)
    (h1 : (GeoLib.para (EuclidGeom.lineOf A1 A2) (EuclidGeom.lineOf B1 B2)))
    (h2 : (GeoLib.perp (EuclidGeom.lineOf C1 C2) (EuclidGeom.lineOf A1 A2)))
    : (GeoLib.perp (EuclidGeom.lineOf C1 C2) (EuclidGeom.lineOf B1 B2)) :=
  CoreStatementAxioms.perp_parallel_transfer A1 A2 B1 B2 C1 C2 h1 h2

/-- `reflection_isometry` (axiom · unproven) -/
theorem reflection_isometry {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (A2 : Pt) (B2 : Pt) (C2 : Pt) (P : Pt) (Q : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (A2 ≠ B2))
    (hwfd3 : (B ≠ C))
    (hwfd4 : (B2 ≠ C2))
    (h1 : (GeoLib.reflection A A2 (EuclidGeom.lineOf P Q)))
    (h2 : (GeoLib.reflection B B2 (EuclidGeom.lineOf P Q)))
    (h3 : (GeoLib.reflection C C2 (EuclidGeom.lineOf P Q)))
    : ((GeoLib.cong A B A2 B2) ∧ (GeoLib.eqangle A B C A2 B2 C2)) :=
  CoreStatementAxioms.reflection_isometry A B C A2 B2 C2 P Q hwfd1 hwfd2 hwfd3 hwfd4 h1 h2 h3

theorem reflection_isometry_c1 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (A2 : Pt) (B2 : Pt) (C2 : Pt) (P : Pt) (Q : Pt)
    (h1 : (GeoLib.reflection A A2 (EuclidGeom.lineOf P Q)))
    (h2 : (GeoLib.reflection B B2 (EuclidGeom.lineOf P Q)))
    (h3 : (GeoLib.reflection C C2 (EuclidGeom.lineOf P Q)))
    : (GeoLib.cong A B A2 B2) :=
  CoreStatementAxioms.reflection_isometry_c1 A B C A2 B2 C2 P Q h1 h2 h3

theorem reflection_isometry_c2 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (A2 : Pt) (B2 : Pt) (C2 : Pt) (P : Pt) (Q : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (A2 ≠ B2))
    (hwfd3 : (B ≠ C))
    (hwfd4 : (B2 ≠ C2))
    (h1 : (GeoLib.reflection A A2 (EuclidGeom.lineOf P Q)))
    (h2 : (GeoLib.reflection B B2 (EuclidGeom.lineOf P Q)))
    (h3 : (GeoLib.reflection C C2 (EuclidGeom.lineOf P Q)))
    : (GeoLib.eqangle A B C A2 B2 C2) :=
  CoreStatementAxioms.reflection_isometry_c2 A B C A2 B2 C2 P Q hwfd1 hwfd2 hwfd3 hwfd4 h1 h2 h3

/-- `straight_angle` (axiom · unproven) -/
theorem straight_angle {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (M : Pt) (B : Pt) (P : Pt)
    (h1 : (GeoLib.between A M B))
    (h2 : (GeoLib.ncoll A M P))
    : (((EuclidGeom.angMeasure A M P) + (EuclidGeom.angMeasure P M B)) = (180 : ℝ)) :=
  CoreStatementAxioms.straight_angle A M B P h1 h2

/-- `triangle_inequality` (axiom · unproven) -/
theorem triangle_inequality {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    : (GeoLib.gt ((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) (EuclidGeom.segLen A C)) :=
  CoreStatementAxioms.triangle_inequality A B C h1

/-- `two_lines_common_point_unique` (axiom · unproven) -/
theorem two_lines_common_point_unique {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (P : Pt) (Q : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (¬ (GeoLib.same_point C D)))
    (h3 : (GeoLib.coll A B P))
    (h4 : (GeoLib.coll A B Q))
    (h5 : (GeoLib.coll C D P))
    (h6 : (GeoLib.coll C D Q))
    : (GeoLib.same_point P Q) :=
  CoreStatementAxioms.two_lines_common_point_unique A B C D P Q h1 h2 h3 h4 h5 h6

/-- `alternate_interior_def` (definition · unproven) -/
theorem alternate_interior_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.alternate_interior A B C D E F (EuclidGeom.lineOf B E)))
    (h2 : (GeoLib.ncoll A B E))
    (h3 : (GeoLib.ncoll D B E))
    : ((GeoLib.coll B E C) ∧ (GeoLib.coll B E F) ∧ (¬ (GeoLib.sameSide A D (EuclidGeom.lineOf B E))) ∧ (¬ (GeoLib.between C B E)) ∧ (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) ∧ (¬ (GeoLib.between F E B)) ∧ (GeoLib.gt (EuclidGeom.segLen E F) (0 : ℝ))) :=
  CoreStatementAxioms.alternate_interior_def A B C D E F h1 h2 h3

/-- `alternate_interior_from_position` (definition · unproven) -/
theorem alternate_interior_from_position {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.coll B E C))
    (h2 : (GeoLib.coll B E F))
    (h3 : (¬ (GeoLib.sameSide A D (EuclidGeom.lineOf B E))))
    (h4 : (GeoLib.ncoll A B E))
    (h5 : (GeoLib.ncoll D B E))
    (h6 : (¬ (GeoLib.between C B E)))
    (h7 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)))
    (h8 : (¬ (GeoLib.between F E B)))
    (h9 : (GeoLib.gt (EuclidGeom.segLen E F) (0 : ℝ)))
    : (GeoLib.alternate_interior A B C D E F (EuclidGeom.lineOf B E)) :=
  CoreStatementAxioms.alternate_interior_from_position A B C D E F h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- `alternate_interior_on_segment` (definition · unproven) -/
theorem alternate_interior_on_segment {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (Q : Pt)
    (h1 : (¬ (GeoLib.sameSide P Q (EuclidGeom.lineOf A B))))
    (h2 : (GeoLib.ncoll P A B))
    (h3 : (GeoLib.ncoll Q A B))
    : (GeoLib.alternate_interior B A P A B Q (EuclidGeom.lineOf A B)) :=
  CoreStatementAxioms.alternate_interior_on_segment P A B Q h1 h2 h3

/-- `angle_bisector_def` (definition · unproven) -/
theorem angle_bisector_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (L : EuclidGeom.Line Pt) (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.isAngleBisector L A B C))
    : (GeoLib.onLine B L) :=
  CoreStatementAxioms.angle_bisector_def L A B C h1

/-- `angle_bisector_ncoll` (definition · unproven) -/
theorem angle_bisector_ncoll {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (L : EuclidGeom.Line Pt) (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.isAngleBisector L A B C))
    : (GeoLib.ncoll A B C) :=
  CoreStatementAxioms.angle_bisector_ncoll L A B C h1

/-- `angle_bisector_property_angle_equal` (definition · unproven) -/
theorem angle_bisector_property_angle_equal {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (C : Pt) (L : EuclidGeom.Line Pt)
    (hwfd1 : (B ≠ P))
    (h1 : (GeoLib.isAngleBisector L A B C))
    (h2 : (GeoLib.onLine P L))
    : (GeoLib.eqangle A B P C B P) :=
  CoreStatementAxioms.angle_bisector_property_angle_equal P A B C L hwfd1 h1 h2

/-- `angle_bisector_ray_interior` (definition · unproven) -/
theorem angle_bisector_ray_interior {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (C : Pt) (L : EuclidGeom.Ray Pt)
    (h1 : (GeoLib.isAngleBisectorRay L A B C))
    (h2 : (GeoLib.onRay P L))
    (h3 : (GeoLib.onLine P (EuclidGeom.rayToLine L)))
    (h4 : (¬ (GeoLib.same_point P B)))
    : (GeoLib.interior P A B C) :=
  CoreStatementAxioms.angle_bisector_ray_interior P A B C L h1 h2 h3 h4

/-- `angle_bisector_ray_unique` (definition · unproven) -/
theorem angle_bisector_ray_unique {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt) (Q : Pt)
    (h1 : (GeoLib.eqangle A B P C B P))
    (h2 : (GeoLib.eqangle A B Q C B Q))
    (h3 : (GeoLib.ncoll A B C))
    : (GeoLib.coll B P Q) :=
  CoreStatementAxioms.angle_bisector_ray_unique A B C P Q h1 h2 h3

/-- `angle_range_noncollinear` (definition · unproven) -/
theorem angle_range_noncollinear {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.gt (EuclidGeom.angMeasure A B C) (0 : ℝ)))
    (h2 : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure A B C)))
    : (GeoLib.ncoll A B C) :=
  CoreStatementAxioms.angle_range_noncollinear A B C h1 h2

/-- `angle_same_point_extend` (definition · unproven) -/
theorem angle_same_point_extend {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (X : Pt) (Y : Pt) (B : Pt) (A : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (B ≠ X))
    (hwfd3 : (B ≠ Y))
    (h1 : (GeoLib.same_point X Y))
    : (GeoLib.eqangle A B X A B Y) :=
  CoreStatementAxioms.angle_same_point_extend X Y B A hwfd1 hwfd2 hwfd3 h1

/-- `angle_sum_split` (definition · unproven) -/
theorem angle_sum_split {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.interior D A B C))
    : ((EuclidGeom.angMeasure A B C) = ((EuclidGeom.angMeasure A B D) + (EuclidGeom.angMeasure D B C))) :=
  CoreStatementAxioms.angle_sum_split A B C D h1

/-- `arc_complement` (definition · unproven) -/
theorem arc_complement {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (P : Pt) (Q : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.onCircle P W))
    (h2 : (GeoLib.onCircle Q W))
    (h3 : (¬ (GeoLib.same_point P Q)))
    : (((EuclidGeom.arcMeasure W P Q) + (EuclidGeom.arcMeasure W Q P)) = (360 : ℝ)) :=
  CoreStatementAxioms.arc_complement P Q W h1 h2 h3

/-- `ccw_flip` (definition · unproven) -/
theorem ccw_flip {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (¬ (GeoLib.ccw A B C)))
    (h2 : (GeoLib.ncoll A B C))
    : (GeoLib.ccw A C B) :=
  CoreStatementAxioms.ccw_flip A B C h1 h2

/-- `ccw_same_side` (definition · unproven) -/
theorem ccw_same_side {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (X : Pt) (Y : Pt) (Z : Pt) (W : Pt)
    (hwfd1 : (X ≠ Y))
    (h1 : (GeoLib.ccw X Y Z))
    (h2 : (GeoLib.ccw X Y W))
    : (GeoLib.sameSide Z W (EuclidGeom.lineOf X Y)) :=
  CoreStatementAxioms.ccw_same_side X Y Z W hwfd1 h1 h2

/-- `central_angle_def` (definition · unproven) -/
theorem central_angle_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (O : Pt) (B : Pt) (C : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle B W))
    (h3 : (GeoLib.onCircle C W))
    : ((EuclidGeom.arcMeasure W B C) = (EuclidGeom.dangMeasure B O C)) :=
  CoreStatementAxioms.central_angle_def O B C W h1 h2 h3

/-- `circle_center_inside` (definition · unproven) -/
theorem circle_center_inside {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (O : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W))
    : (GeoLib.inCircle O W) :=
  CoreStatementAxioms.circle_center_inside O W h1

/-- `circle_image_compose` (definition · unproven) -/
theorem circle_image_compose {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (U : EuclidGeom.Transform Pt) (T1 : EuclidGeom.Transform Pt) (T2 : EuclidGeom.Transform Pt) (W0 : EuclidGeom.Circle Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.compositionOf U T1 T2))
    (h2 : (GeoLib.circleImage W1 T2 W0))
    (h3 : (GeoLib.circleImage W2 T1 W1))
    : (GeoLib.circleImage W2 U W0) :=
  CoreStatementAxioms.circle_image_compose U T1 T2 W0 W1 W2 h1 h2 h3

/-- `circle_image_sameCircle_transfer` (definition · unproven) -/
theorem circle_image_sameCircle_transfer {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (U : EuclidGeom.Transform Pt) (W1 : EuclidGeom.Circle Pt) (D : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.circleImage D U W1))
    (h2 : (GeoLib.sameCircle D W2))
    : (GeoLib.circleImage W2 U W1) :=
  CoreStatementAxioms.circle_image_sameCircle_transfer U W1 D W2 h1 h2

/-- `circle_interior_boundary_distinct` (definition · unproven) -/
theorem circle_interior_boundary_distinct {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (W : EuclidGeom.Circle Pt) (M : Pt) (X : Pt)
    (h1 : (GeoLib.inCircle M W))
    (h2 : (GeoLib.onCircle X W))
    : (¬ (GeoLib.same_point M X)) :=
  CoreStatementAxioms.circle_interior_boundary_distinct W M X h1 h2

/-- `circle_radius_cong` (definition · unproven) -/
theorem circle_radius_cong {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (O : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.onCircle A W))
    (h2 : (GeoLib.onCircle B W))
    (h3 : (GeoLib.isCentre O W))
    : (GeoLib.cong A O B O) :=
  CoreStatementAxioms.circle_radius_cong A B O W h1 h2 h3

/-- `circle_radius_onCircle` (definition · unproven) -/
theorem circle_radius_onCircle {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (O : Pt) (A : Pt) (X : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.cong A O O X))
    : (GeoLib.onCircle X W) :=
  CoreStatementAxioms.circle_radius_onCircle O A X W h1 h2 h3

/-- `circumcenter_def` (definition · unproven) -/
theorem circumcenter_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (O : Pt) (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.isCircumcenter O A B C))
    : ((GeoLib.ncoll A B C) ∧ (GeoLib.cong A O B O) ∧ (GeoLib.cong A O C O)) :=
  CoreStatementAxioms.circumcenter_def O A B C h1

/-- `circumcenter_intro` (definition · unproven) -/
theorem circumcenter_intro {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (O : Pt) (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.cong A O B O))
    (h3 : (GeoLib.cong A O C O))
    : (GeoLib.isCircumcenter O A B C) :=
  CoreStatementAxioms.circumcenter_intro O A B C h1 h2 h3

/-- `circumcircle_center` (definition · unproven) -/
theorem circumcircle_center {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (O : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCircumcenter O A B C))
    (h2 : (GeoLib.circumcircleOf W A B C))
    : (GeoLib.isCentre O W) :=
  CoreStatementAxioms.circumcircle_center A B C O W h1 h2

/-- `circumcircle_def` (definition · unproven) -/
theorem circumcircle_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.circumcircleOf W A B C))
    : ((GeoLib.ncoll A B C) ∧ (GeoLib.onCircle A W) ∧ (GeoLib.onCircle B W) ∧ (GeoLib.onCircle C W)) :=
  CoreStatementAxioms.circumcircle_def A B C W h1

/-- `circumcircle_intro` (definition · unproven) -/
theorem circumcircle_intro {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle B W))
    (h4 : (GeoLib.onCircle C W))
    : (GeoLib.circumcircleOf W A B C) :=
  CoreStatementAxioms.circumcircle_intro A B C W h1 h2 h3 h4

/-- `coll_same_point_extend` (definition · unproven) -/
theorem coll_same_point_extend {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (X : Pt) (Y : Pt)
    (h1 : (GeoLib.coll A B Y))
    (h2 : (GeoLib.same_point X Y))
    : (GeoLib.coll A B X) :=
  CoreStatementAxioms.coll_same_point_extend A B X Y h1 h2

/-- `collinear_triangle_area_zero` (definition · unproven) -/
theorem collinear_triangle_area_zero {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.coll A B C))
    : ((EuclidGeom.triArea A B C) = (0 : ℝ)) :=
  CoreStatementAxioms.collinear_triangle_area_zero A B C h1

/-- `congCircle_from_equal_radius` (definition · unproven) -/
theorem congCircle_from_equal_radius {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (O1 : Pt) (O2 : Pt) (A : Pt) (B : Pt)
    (h1 : (GeoLib.isCentre O1 W1))
    (h2 : (GeoLib.isCentre O2 W2))
    (h3 : (GeoLib.onCircle A W1))
    (h4 : (GeoLib.onCircle B W2))
    (h5 : (GeoLib.cong A O1 B O2))
    : (GeoLib.congCircle W1 W2) :=
  CoreStatementAxioms.congCircle_from_equal_radius W1 W2 O1 O2 A B h1 h2 h3 h4 h5

/-- `congruent_triangle_property_angle_equal` (definition · unproven) -/
theorem congruent_triangle_property_angle_equal {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (A ≠ C))
    (hwfd3 : (B ≠ C))
    (hwfd4 : (D ≠ E))
    (hwfd5 : (D ≠ F))
    (hwfd6 : (E ≠ F))
    (h1 : (GeoLib.congtri A B C D E F))
    : ((GeoLib.eqangle B A C E D F) ∧ (GeoLib.eqangle A B C D E F) ∧ (GeoLib.eqangle A C B D F E)) :=
  CoreStatementAxioms.congruent_triangle_property_angle_equal A B C D E F hwfd1 hwfd2 hwfd3 hwfd4 hwfd5 hwfd6 h1

theorem congruent_triangle_property_angle_equal_c1 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (A ≠ C))
    (hwfd3 : (D ≠ E))
    (hwfd4 : (D ≠ F))
    (h1 : (GeoLib.congtri A B C D E F))
    : (GeoLib.eqangle B A C E D F) :=
  CoreStatementAxioms.congruent_triangle_property_angle_equal_c1 A B C D E F hwfd1 hwfd2 hwfd3 hwfd4 h1

theorem congruent_triangle_property_angle_equal_c2 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (B ≠ C))
    (hwfd3 : (D ≠ E))
    (hwfd4 : (E ≠ F))
    (h1 : (GeoLib.congtri A B C D E F))
    : (GeoLib.eqangle A B C D E F) :=
  CoreStatementAxioms.congruent_triangle_property_angle_equal_c2 A B C D E F hwfd1 hwfd2 hwfd3 hwfd4 h1

theorem congruent_triangle_property_angle_equal_c3 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (hwfd1 : (A ≠ C))
    (hwfd2 : (B ≠ C))
    (hwfd3 : (D ≠ F))
    (hwfd4 : (E ≠ F))
    (h1 : (GeoLib.congtri A B C D E F))
    : (GeoLib.eqangle A C B D F E) :=
  CoreStatementAxioms.congruent_triangle_property_angle_equal_c3 A B C D E F hwfd1 hwfd2 hwfd3 hwfd4 h1

/-- `congruent_triangle_property_line_equal` (definition · unproven) -/
theorem congruent_triangle_property_line_equal {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.congtri A B C D E F))
    : ((GeoLib.cong A B D E) ∧ (GeoLib.cong B C E F) ∧ (GeoLib.cong A C D F)) :=
  CoreStatementAxioms.congruent_triangle_property_line_equal A B C D E F h1

/-- `corresponding_def` (definition · unproven) -/
theorem corresponding_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.corresponding A B C D E F (EuclidGeom.lineOf B E)))
    (h2 : (GeoLib.ncoll A B E))
    (h3 : (GeoLib.ncoll D B E))
    : ((GeoLib.coll B E C) ∧ (GeoLib.coll B E F) ∧ (GeoLib.sameSide A D (EuclidGeom.lineOf B E)) ∧ (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) ∧ (GeoLib.gt (EuclidGeom.segLen E F) (0 : ℝ)) ∧ ((GeoLib.between C B E) ∨ (GeoLib.between B E F)) ∧ ((¬ (GeoLib.between C B E)) ∨ (¬ (GeoLib.between B E F)))) :=
  CoreStatementAxioms.corresponding_def A B C D E F h1 h2 h3

/-- `corresponding_from_position` (definition · unproven) -/
theorem corresponding_from_position {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.coll B E C))
    (h2 : (GeoLib.coll B E F))
    (h3 : (GeoLib.sameSide A D (EuclidGeom.lineOf B E)))
    (h4 : (GeoLib.ncoll A B E))
    (h5 : (GeoLib.ncoll D B E))
    (h6 : (¬ (GeoLib.between C B E)))
    (h7 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)))
    (h8 : (GeoLib.between B E F))
    : (GeoLib.corresponding A B C D E F (EuclidGeom.lineOf B E)) :=
  CoreStatementAxioms.corresponding_from_position A B C D E F h1 h2 h3 h4 h5 h6 h7 h8

/-- `directed_angle_projection` (definition · unproven) -/
theorem directed_angle_projection {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (V : Pt) (C : Pt)
    (hwfd1 : (A ≠ V))
    (hwfd2 : (C ≠ V))
    (h1 : (GeoLib.ccw V A C))
    : ((EuclidGeom.dangMeasure A V C) = (EuclidGeom.angMeasure A V C)) :=
  CoreStatementAxioms.directed_angle_projection A V C hwfd1 hwfd2 h1

/-- `directed_angle_projection_reflex` (definition · unproven) -/
theorem directed_angle_projection_reflex {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (V : Pt) (C : Pt)
    (hwfd1 : (A ≠ V))
    (hwfd2 : (C ≠ V))
    (h1 : (GeoLib.ccw V C A))
    : ((EuclidGeom.dangMeasure A V C) = ((-(EuclidGeom.angMeasure A V C)) + (360 : ℝ))) :=
  CoreStatementAxioms.directed_angle_projection_reflex A V C hwfd1 hwfd2 h1

/-- `directed_straight_angle` (definition · unproven) -/
theorem directed_straight_angle {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (O : Pt) (D : Pt)
    (h1 : (GeoLib.between A O D))
    : ((EuclidGeom.dangMeasure A O D) = (180 : ℝ)) :=
  CoreStatementAxioms.directed_straight_angle A O D h1

/-- `distinct_points_positive_length` (definition · unproven) -/
theorem distinct_points_positive_length {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (X : Pt) (Y : Pt)
    (h1 : (¬ (GeoLib.same_point X Y)))
    : (GeoLib.gt (EuclidGeom.segLen X Y) (0 : ℝ)) :=
  CoreStatementAxioms.distinct_points_positive_length X Y h1

/-- `eqratio_gt_transfer` (definition · unproven) -/
theorem eqratio_gt_transfer {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt) (G : Pt) (H : Pt)
    (h1 : (GeoLib.eqratio A B C D E F G H))
    (h2 : (GeoLib.gt (EuclidGeom.segLen A B) (EuclidGeom.segLen C D)))
    (h3 : (GeoLib.gt (EuclidGeom.segLen G H) (0 : ℝ)))
    : (GeoLib.gt (EuclidGeom.segLen E F) (EuclidGeom.segLen G H)) :=
  CoreStatementAxioms.eqratio_gt_transfer A B C D E F G H h1 h2 h3

/-- `equal_radius_from_congCircle` (definition · unproven) -/
theorem equal_radius_from_congCircle {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (O1 : Pt) (O2 : Pt) (A : Pt) (B : Pt)
    (h1 : (GeoLib.congCircle W1 W2))
    (h2 : (GeoLib.isCentre O1 W1))
    (h3 : (GeoLib.isCentre O2 W2))
    (h4 : (GeoLib.onCircle A W1))
    (h5 : (GeoLib.onCircle B W2))
    : (GeoLib.cong A O1 B O2) :=
  CoreStatementAxioms.equal_radius_from_congCircle W1 W2 O1 O2 A B h1 h2 h3 h4 h5

/-- `image_circle_center` (definition · unproven) -/
theorem image_circle_center {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (O1 : Pt) (O2 : Pt)
    (h1 : (GeoLib.circleImage W2 T W1))
    (h2 : (GeoLib.pointImage O2 T O1))
    (h3 : (GeoLib.isCentre O1 W1))
    : (GeoLib.isCentre O2 W2) :=
  CoreStatementAxioms.image_circle_center T W1 W2 O1 O2 h1 h2 h3

/-- `image_circle_is_similar` (definition · unproven) -/
theorem image_circle_is_similar {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.circleImage W2 T W1))
    : (GeoLib.simCircle W1 W2) :=
  CoreStatementAxioms.image_circle_is_similar T W1 W2 h1

/-- `image_circle_onCircle_transfer` (definition · unproven) -/
theorem image_circle_onCircle_transfer {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (X1 : Pt) (X2 : Pt)
    (h1 : (GeoLib.circleImage W2 T W1))
    (h2 : (GeoLib.pointImage X2 T X1))
    (h3 : (GeoLib.onCircle X1 W1))
    : (GeoLib.onCircle X2 W2) :=
  CoreStatementAxioms.image_circle_onCircle_transfer T W1 W2 X1 X2 h1 h2 h3

/-- `image_circle_tangent_transfer` (definition · unproven) -/
theorem image_circle_tangent_transfer {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (L : EuclidGeom.Line Pt) (L1 : EuclidGeom.Line Pt) (W : EuclidGeom.Circle Pt) (W1 : EuclidGeom.Circle Pt) (P : Pt) (P1 : Pt)
    (h1 : (GeoLib.tangent L W P))
    (h2 : (GeoLib.lineImage L1 T L))
    (h3 : (GeoLib.circleImage W1 T W))
    (h4 : (GeoLib.pointImage P1 T P))
    : (GeoLib.tangent L1 W1 P1) :=
  CoreStatementAxioms.image_circle_tangent_transfer T L L1 W W1 P P1 h1 h2 h3 h4

/-- `interior_from_two_sides` (definition · unproven) -/
theorem interior_from_two_sides {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt)
    (h1 : (GeoLib.sameSide P C (EuclidGeom.lineOf A B)))
    (h2 : (GeoLib.sameSide P A (EuclidGeom.lineOf B C)))
    : (GeoLib.interior P A B C) :=
  CoreStatementAxioms.interior_from_two_sides A B C P h1 h2

/-- `interior_sides` (definition · unproven) -/
theorem interior_sides {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt)
    (h1 : (GeoLib.interior P A B C))
    : ((GeoLib.sameSide P C (EuclidGeom.lineOf A B)) ∧ (GeoLib.sameSide P A (EuclidGeom.lineOf B C))) :=
  CoreStatementAxioms.interior_sides A B C P h1

/-- `isometry_compose` (definition · unproven) -/
theorem isometry_compose {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (U : EuclidGeom.Transform Pt) (T1 : EuclidGeom.Transform Pt) (T2 : EuclidGeom.Transform Pt)
    (h1 : (GeoLib.compositionOf U T1 T2))
    (h2 : (GeoLib.isometry T1))
    (h3 : (GeoLib.isometry T2))
    : (GeoLib.isometry U) :=
  CoreStatementAxioms.isometry_compose U T1 T2 h1 h2 h3

/-- `isometry_inverse` (definition · unproven) -/
theorem isometry_inverse {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (U : EuclidGeom.Transform Pt) (T : EuclidGeom.Transform Pt)
    (h1 : (GeoLib.inverseOf U T))
    (h2 : (GeoLib.isometry T))
    : (GeoLib.isometry U) :=
  CoreStatementAxioms.isometry_inverse U T h1 h2

/-- `isometry_preserves_congruence` (definition · unproven) -/
theorem isometry_preserves_congruence {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt) (D1 : Pt)
    (h1 : (GeoLib.isometry T))
    (h2 : (GeoLib.pointImage A1 T A))
    (h3 : (GeoLib.pointImage B1 T B))
    (h4 : (GeoLib.pointImage C1 T C))
    (h5 : (GeoLib.pointImage D1 T D))
    (h6 : (GeoLib.cong A B C D))
    : (GeoLib.cong A1 B1 C1 D1) :=
  CoreStatementAxioms.isometry_preserves_congruence T A B C D A1 B1 C1 D1 h1 h2 h3 h4 h5 h6

/-- `length_same_point_extend` (definition · unproven) -/
theorem length_same_point_extend {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (X : Pt) (Y : Pt) (Z : Pt)
    (h1 : (GeoLib.same_point X Y))
    : (GeoLib.cong X Z Y Z) :=
  CoreStatementAxioms.length_same_point_extend X Y Z h1

/-- `line_image_compose` (definition · unproven) -/
theorem line_image_compose {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (U : EuclidGeom.Transform Pt) (T1 : EuclidGeom.Transform Pt) (T2 : EuclidGeom.Transform Pt) (L0 : EuclidGeom.Line Pt) (L1 : EuclidGeom.Line Pt) (L2 : EuclidGeom.Line Pt)
    (h1 : (GeoLib.compositionOf U T1 T2))
    (h2 : (GeoLib.lineImage L1 T2 L0))
    (h3 : (GeoLib.lineImage L2 T1 L1))
    : (GeoLib.lineImage L2 U L0) :=
  CoreStatementAxioms.line_image_compose U T1 T2 L0 L1 L2 h1 h2 h3

/-- `line_image_onLine_transfer` (definition · unproven) -/
theorem line_image_onLine_transfer {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (P : Pt) (P1 : Pt) (L : EuclidGeom.Line Pt) (L1 : EuclidGeom.Line Pt)
    (h1 : (GeoLib.onLine P L))
    (h2 : (GeoLib.pointImage P1 T P))
    (h3 : (GeoLib.lineImage L1 T L))
    : (GeoLib.onLine P1 L1) :=
  CoreStatementAxioms.line_image_onLine_transfer T P P1 L L1 h1 h2 h3

/-- `line_image_oppositeSide_transfer` (definition · unproven) -/
theorem line_image_oppositeSide_transfer {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (P : Pt) (Q : Pt) (P1 : Pt) (Q1 : Pt) (L : EuclidGeom.Line Pt) (L1 : EuclidGeom.Line Pt)
    (h1 : (¬ (GeoLib.sameSide_inclusive P Q L)))
    (h2 : (GeoLib.pointImage P1 T P))
    (h3 : (GeoLib.pointImage Q1 T Q))
    (h4 : (GeoLib.lineImage L1 T L))
    : (¬ (GeoLib.sameSide_inclusive P1 Q1 L1)) :=
  CoreStatementAxioms.line_image_oppositeSide_transfer T P Q P1 Q1 L L1 h1 h2 h3 h4

/-- `line_image_para_transfer` (definition · unproven) -/
theorem line_image_para_transfer {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (L : EuclidGeom.Line Pt) (M : EuclidGeom.Line Pt) (L1 : EuclidGeom.Line Pt) (M1 : EuclidGeom.Line Pt)
    (h1 : (GeoLib.lineImage L1 T L))
    (h2 : (GeoLib.lineImage M1 T M))
    (h3 : (GeoLib.para_strict L M))
    : (GeoLib.para_strict L1 M1) :=
  CoreStatementAxioms.line_image_para_transfer T L M L1 M1 h1 h2 h3

/-- `line_image_perp_transfer` (definition · unproven) -/
theorem line_image_perp_transfer {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (L : EuclidGeom.Line Pt) (M : EuclidGeom.Line Pt) (L1 : EuclidGeom.Line Pt) (M1 : EuclidGeom.Line Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.circleImage W2 T W1))
    (h2 : (GeoLib.lineImage L1 T L))
    (h3 : (GeoLib.lineImage M1 T M))
    (h4 : (GeoLib.perp L M))
    : (GeoLib.perp L1 M1) :=
  CoreStatementAxioms.line_image_perp_transfer T L M L1 M1 W1 W2 h1 h2 h3 h4

/-- `line_image_sameSide_transfer` (definition · unproven) -/
theorem line_image_sameSide_transfer {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (P : Pt) (Q : Pt) (P1 : Pt) (Q1 : Pt) (L : EuclidGeom.Line Pt) (L1 : EuclidGeom.Line Pt)
    (h1 : (GeoLib.sameSide P Q L))
    (h2 : (GeoLib.pointImage P1 T P))
    (h3 : (GeoLib.pointImage Q1 T Q))
    (h4 : (GeoLib.lineImage L1 T L))
    : (GeoLib.sameSide P1 Q1 L1) :=
  CoreStatementAxioms.line_image_sameSide_transfer T P Q P1 Q1 L L1 h1 h2 h3 h4

/-- `line_membership_from_collinear` (definition · unproven) -/
theorem line_membership_from_collinear {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (L : EuclidGeom.Line Pt) (X : Pt) (Y : Pt) (P : Pt)
    (h1 : (GeoLib.onLine X L))
    (h2 : (GeoLib.onLine Y L))
    (h3 : (GeoLib.coll X Y P))
    (h4 : (¬ (GeoLib.same_point X Y)))
    : (GeoLib.onLine P L) :=
  CoreStatementAxioms.line_membership_from_collinear L X Y P h1 h2 h3 h4

/-- `major_arc_distinct` (definition · unproven) -/
theorem major_arc_distinct {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.gt (EuclidGeom.arcMeasure W A B) (180 : ℝ)))
    : (¬ (GeoLib.same_point A B)) :=
  CoreStatementAxioms.major_arc_distinct A B W h1

/-- `midpoint_def` (definition · unproven) -/
theorem midpoint_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (M : Pt) (A : Pt) (B : Pt)
    (h1 : (GeoLib.midp M A B))
    : ((GeoLib.cong A M B M) ∧ (GeoLib.coll A M B) ∧ ((EuclidGeom.segLen A B) = ((EuclidGeom.segLen A M) * (2 : ℝ)))) :=
  CoreStatementAxioms.midpoint_def M A B h1

/-- `midpoint_judgment_cong` (definition · unproven) -/
theorem midpoint_judgment_cong {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (M : Pt) (A : Pt) (B : Pt)
    (h1 : (GeoLib.cong A M B M))
    (h2 : (GeoLib.between A M B))
    : (GeoLib.midp M A B) :=
  CoreStatementAxioms.midpoint_judgment_cong M A B h1 h2

/-- `midpoint_unique` (definition · unproven) -/
theorem midpoint_unique {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (M : Pt) (N : Pt) (A : Pt) (B : Pt)
    (h1 : (GeoLib.midp M A B))
    (h2 : (GeoLib.midp N A B))
    : (GeoLib.same_point M N) :=
  CoreStatementAxioms.midpoint_unique M N A B h1 h2

/-- `minor_arc_central_angle` (definition · unproven) -/
theorem minor_arc_central_angle {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (O : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle B W))
    (h4 : (GeoLib.gt (180 : ℝ) (EuclidGeom.arcMeasure W A B)))
    : ((EuclidGeom.arcMeasure W A B) = (EuclidGeom.angMeasure A O B)) :=
  CoreStatementAxioms.minor_arc_central_angle A B O W h1 h2 h3 h4

/-- `ncoll_distinct` (definition · unproven) -/
theorem ncoll_distinct {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    : ((¬ (GeoLib.same_point A B)) ∧ (¬ (GeoLib.same_point B C)) ∧ (¬ (GeoLib.same_point C A))) :=
  CoreStatementAxioms.ncoll_distinct A B C h1

/-- `noncollinear_angle_range` (definition · unproven) -/
theorem noncollinear_angle_range {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    : ((GeoLib.gt (EuclidGeom.angMeasure A B C) (0 : ℝ)) ∧ (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure A B C))) :=
  CoreStatementAxioms.noncollinear_angle_range A B C h1

/-- `onRay_collinear_forward` (definition · unproven) -/
theorem onRay_collinear_forward {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (M : Pt) (C : Pt) (X : Pt)
    (h1 : (GeoLib.onRay X (EuclidGeom.rayOf M C)))
    : ((GeoLib.coll X M C) ∧ (¬ (GeoLib.between X M C))) :=
  CoreStatementAxioms.onRay_collinear_forward M C X h1

/-- `onRay_from_collinear_forward` (definition · unproven) -/
theorem onRay_from_collinear_forward {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (X : Pt) (M : Pt) (C : Pt)
    (hwfd1 : (C ≠ M))
    (h1 : (GeoLib.coll X M C))
    (h2 : (¬ (GeoLib.between X M C)))
    : (GeoLib.onRay X (EuclidGeom.rayOf M C)) :=
  CoreStatementAxioms.onRay_from_collinear_forward X M C hwfd1 h1 h2

/-- `opposite_side_ccw` (definition · unproven) -/
theorem opposite_side_ccw {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (X : Pt) (Y : Pt) (Z : Pt) (W : Pt)
    (h1 : (¬ (GeoLib.sameSide_inclusive Z W (EuclidGeom.lineOf X Y))))
    (h2 : (GeoLib.ccw X Y Z))
    : (GeoLib.ccw Y X W) :=
  CoreStatementAxioms.opposite_side_ccw X Y Z W h1 h2

/-- `opposite_side_line_extend` (definition · unproven) -/
theorem opposite_side_line_extend {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (X : Pt) (Y : Pt) (P : Pt) (Q : Pt) (R : Pt)
    (hwfd1 : (P ≠ Q))
    (h1 : (¬ (GeoLib.sameSide X Y (EuclidGeom.lineOf P Q))))
    (h2 : (GeoLib.coll P Q R))
    (h3 : (GeoLib.gt (EuclidGeom.segLen P R) (0 : ℝ)))
    : (¬ (GeoLib.sameSide X Y (EuclidGeom.lineOf P R))) :=
  CoreStatementAxioms.opposite_side_line_extend X Y P Q R hwfd1 h1 h2 h3

/-- `opposite_side_strict` (definition · unproven) -/
theorem opposite_side_strict {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (P : Pt) (Q : Pt)
    (h1 : (¬ (GeoLib.sameSide A B (EuclidGeom.lineOf P Q))))
    (h2 : (GeoLib.ncoll A P Q))
    (h3 : (GeoLib.ncoll B P Q))
    : (¬ (GeoLib.sameSide_inclusive A B (EuclidGeom.lineOf P Q))) :=
  CoreStatementAxioms.opposite_side_strict A B P Q h1 h2 h3

/-- `opposite_side_strict_noncollinear` (definition · unproven) -/
theorem opposite_side_strict_noncollinear {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (P : Pt) (Q : Pt)
    (h1 : (¬ (GeoLib.sameSide_inclusive A B (EuclidGeom.lineOf P Q))))
    : ((GeoLib.ncoll A P Q) ∧ (GeoLib.ncoll B P Q)) :=
  CoreStatementAxioms.opposite_side_strict_noncollinear A B P Q h1

/-- `orientation_preserving_ccw` (definition · unproven) -/
theorem orientation_preserving_ccw {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt)
    (h1 : (GeoLib.orientationPreserving T))
    (h2 : (GeoLib.pointImage A1 T A))
    (h3 : (GeoLib.pointImage B1 T B))
    (h4 : (GeoLib.pointImage C1 T C))
    (h5 : (GeoLib.ccw A B C))
    : (GeoLib.ccw A1 B1 C1) :=
  CoreStatementAxioms.orientation_preserving_ccw T A B C A1 B1 C1 h1 h2 h3 h4 h5

/-- `orientation_preserving_compose` (definition · unproven) -/
theorem orientation_preserving_compose {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (U : EuclidGeom.Transform Pt) (T1 : EuclidGeom.Transform Pt) (T2 : EuclidGeom.Transform Pt)
    (h1 : (GeoLib.compositionOf U T1 T2))
    (h2 : (GeoLib.orientationPreserving T1))
    (h3 : (GeoLib.orientationPreserving T2))
    : (GeoLib.orientationPreserving U) :=
  CoreStatementAxioms.orientation_preserving_compose U T1 T2 h1 h2 h3

/-- `orientation_preserving_compose_reversing` (definition · unproven) -/
theorem orientation_preserving_compose_reversing {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (U : EuclidGeom.Transform Pt) (T1 : EuclidGeom.Transform Pt) (T2 : EuclidGeom.Transform Pt)
    (h1 : (GeoLib.compositionOf U T1 T2))
    (h2 : (GeoLib.orientationReversing T1))
    (h3 : (GeoLib.orientationReversing T2))
    : (GeoLib.orientationPreserving U) :=
  CoreStatementAxioms.orientation_preserving_compose_reversing U T1 T2 h1 h2 h3

/-- `orientation_preserving_inverse` (definition · unproven) -/
theorem orientation_preserving_inverse {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (U : EuclidGeom.Transform Pt) (T : EuclidGeom.Transform Pt)
    (h1 : (GeoLib.inverseOf U T))
    (h2 : (GeoLib.orientationPreserving T))
    : (GeoLib.orientationPreserving U) :=
  CoreStatementAxioms.orientation_preserving_inverse U T h1 h2

/-- `orientation_reversing_ccw` (definition · unproven) -/
theorem orientation_reversing_ccw {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt)
    (h1 : (GeoLib.orientationReversing T))
    (h2 : (GeoLib.pointImage A1 T A))
    (h3 : (GeoLib.pointImage B1 T B))
    (h4 : (GeoLib.pointImage C1 T C))
    (h5 : (GeoLib.ccw A B C))
    : (GeoLib.ccw A1 C1 B1) :=
  CoreStatementAxioms.orientation_reversing_ccw T A B C A1 B1 C1 h1 h2 h3 h4 h5

/-- `orientation_reversing_compose` (definition · unproven) -/
theorem orientation_reversing_compose {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (U : EuclidGeom.Transform Pt) (T1 : EuclidGeom.Transform Pt) (T2 : EuclidGeom.Transform Pt)
    (h1 : (GeoLib.compositionOf U T1 T2))
    (h2 : (GeoLib.orientationReversing T1))
    (h3 : (GeoLib.orientationPreserving T2))
    : (GeoLib.orientationReversing U) :=
  CoreStatementAxioms.orientation_reversing_compose U T1 T2 h1 h2 h3

/-- `orientation_reversing_compose_reverse` (definition · unproven) -/
theorem orientation_reversing_compose_reverse {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (U : EuclidGeom.Transform Pt) (T1 : EuclidGeom.Transform Pt) (T2 : EuclidGeom.Transform Pt)
    (h1 : (GeoLib.compositionOf U T1 T2))
    (h2 : (GeoLib.orientationPreserving T1))
    (h3 : (GeoLib.orientationReversing T2))
    : (GeoLib.orientationReversing U) :=
  CoreStatementAxioms.orientation_reversing_compose_reverse U T1 T2 h1 h2 h3

/-- `orientation_reversing_inverse` (definition · unproven) -/
theorem orientation_reversing_inverse {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (U : EuclidGeom.Transform Pt) (T : EuclidGeom.Transform Pt)
    (h1 : (GeoLib.inverseOf U T))
    (h2 : (GeoLib.orientationReversing T))
    : (GeoLib.orientationReversing U) :=
  CoreStatementAxioms.orientation_reversing_inverse U T h1 h2

/-- `outCircle_def` (definition · unproven) -/
theorem outCircle_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (X : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.outCircle X W))
    : ((¬ (GeoLib.inCircle X W)) ∧ (¬ (GeoLib.onCircle X W))) :=
  CoreStatementAxioms.outCircle_def X W h1

/-- `outCircle_intro` (definition · unproven) -/
theorem outCircle_intro {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (X : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (¬ (GeoLib.inCircle X W)))
    (h2 : (¬ (GeoLib.onCircle X W)))
    : (GeoLib.outCircle X W) :=
  CoreStatementAxioms.outCircle_intro X W h1 h2

/-- `para_line_extend` (definition · unproven) -/
theorem para_line_extend {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (X : Pt) (Y : Pt) (Z : Pt) (W : Pt) (W2 : Pt)
    (hwfd1 : (W2 ≠ Z))
    (h1 : (GeoLib.para_strict (EuclidGeom.lineOf X Y) (EuclidGeom.lineOf W Z)))
    (h2 : (GeoLib.coll Z W W2))
    : (GeoLib.para_strict (EuclidGeom.lineOf X Y) (EuclidGeom.lineOf W2 Z)) :=
  CoreStatementAxioms.para_line_extend X Y Z W W2 hwfd1 h1 h2

/-- `para_strict_noncollinear` (definition · unproven) -/
theorem para_strict_noncollinear {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)))
    : ((GeoLib.ncoll A B C) ∧ (GeoLib.ncoll A B D)) :=
  CoreStatementAxioms.para_strict_noncollinear A B C D h1

/-- `parallelogram_def` (definition · unproven) -/
theorem parallelogram_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (A ≠ D))
    (hwfd3 : (B ≠ C))
    (hwfd4 : (C ≠ D))
    (h1 : (GeoLib.parallelogram A B C D))
    : ((GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) ∧ (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf A D))) :=
  CoreStatementAxioms.parallelogram_def A B C D hwfd1 hwfd2 hwfd3 hwfd4 h1

theorem parallelogram_def_c1 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (C ≠ D))
    (h1 : (GeoLib.parallelogram A B C D))
    : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) :=
  CoreStatementAxioms.parallelogram_def_c1 A B C D hwfd1 hwfd2 h1

theorem parallelogram_def_c2 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ D))
    (hwfd2 : (B ≠ C))
    (h1 : (GeoLib.parallelogram A B C D))
    : (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf A D)) :=
  CoreStatementAxioms.parallelogram_def_c2 A B C D hwfd1 hwfd2 h1

/-- `parallelogram_def_intro` (definition · unproven) -/
theorem parallelogram_def_intro {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)))
    (h2 : (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf A D)))
    (h3 : (GeoLib.ncoll A B C))
    : (GeoLib.parallelogram A B C D) :=
  CoreStatementAxioms.parallelogram_def_intro A B C D h1 h2 h3

/-- `perp_bisector_def` (definition · unproven) -/
theorem perp_bisector_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (L : EuclidGeom.Line Pt) (A : Pt) (B : Pt) (M : Pt)
    (h1 : (GeoLib.isPerpBisector L A B))
    (h2 : (GeoLib.midp M A B))
    : (GeoLib.onLine M L) :=
  CoreStatementAxioms.perp_bisector_def L A B M h1 h2

/-- `perp_bisector_property` (definition · unproven) -/
theorem perp_bisector_property {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (L : EuclidGeom.Line Pt) (A : Pt) (B : Pt) (M : Pt) (P : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (M ≠ P))
    (h1 : (GeoLib.isPerpBisector L A B))
    (h2 : (GeoLib.midp M A B))
    (h3 : (GeoLib.onLine P L))
    : (GeoLib.perp (EuclidGeom.lineOf M P) (EuclidGeom.lineOf A B)) :=
  CoreStatementAxioms.perp_bisector_property L A B M P hwfd1 hwfd2 h1 h2 h3

/-- `perp_endpoints_distinct` (definition · unproven) -/
theorem perp_endpoints_distinct {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)))
    : ((¬ (GeoLib.same_point A B)) ∧ (¬ (GeoLib.same_point C D))) :=
  CoreStatementAxioms.perp_endpoints_distinct A B C D h1

/-- `perp_line_extend` (definition · unproven) -/
theorem perp_line_extend {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (X : Pt) (Y : Pt) (Y2 : Pt) (Z : Pt) (W : Pt)
    (hwfd1 : (X ≠ Y2))
    (h1 : (GeoLib.perp (EuclidGeom.lineOf X Y) (EuclidGeom.lineOf W Z)))
    (h2 : (GeoLib.coll X Y Y2))
    : (GeoLib.perp (EuclidGeom.lineOf X Y2) (EuclidGeom.lineOf W Z)) :=
  CoreStatementAxioms.perp_line_extend X Y Y2 Z W hwfd1 h1 h2

/-- `perp_same_point_extend` (definition · unproven) -/
theorem perp_same_point_extend {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (L : EuclidGeom.Line Pt) (A : Pt) (X : Pt) (Y : Pt)
    (hwfd1 : (A ≠ Y))
    (h1 : (GeoLib.same_point X Y))
    (h2 : (GeoLib.perp L (EuclidGeom.lineOf A X)))
    : (GeoLib.perp L (EuclidGeom.lineOf A Y)) :=
  CoreStatementAxioms.perp_same_point_extend L A X Y hwfd1 h1 h2

/-- `perpendicular_judgment_angle` (definition · unproven) -/
theorem perpendicular_judgment_angle {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (P : Pt) (F : Pt) (X : Pt) (Y : Pt)
    (hwfd1 : (X ≠ Y))
    (h1 : ((EuclidGeom.angMeasure P F X) = (90 : ℝ)))
    (h2 : (GeoLib.coll X F Y))
    : (GeoLib.perp (EuclidGeom.lineOf F P) (EuclidGeom.lineOf X Y)) :=
  CoreStatementAxioms.perpendicular_judgment_angle P F X Y hwfd1 h1 h2

/-- `perpendicular_line_segment` (definition · unproven) -/
theorem perpendicular_line_segment {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (L : EuclidGeom.Line Pt) (M : EuclidGeom.Line Pt) (P : Pt) (Q : Pt)
    (hwfd1 : (P ≠ Q))
    (h1 : (GeoLib.onLine P L))
    (h2 : (GeoLib.onLine Q L))
    (h3 : (GeoLib.perp L M))
    : (GeoLib.perp (EuclidGeom.lineOf P Q) M) :=
  CoreStatementAxioms.perpendicular_line_segment L M P Q hwfd1 h1 h2 h3

/-- `perpendicular_lines_intersection_unique` (definition · unproven) -/
theorem perpendicular_lines_intersection_unique {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (L : EuclidGeom.Line Pt) (M : EuclidGeom.Line Pt) (P : Pt) (Q : Pt)
    (h1 : (GeoLib.perp L M))
    (h2 : (GeoLib.onLine P L))
    (h3 : (GeoLib.onLine P M))
    (h4 : (GeoLib.onLine Q L))
    (h5 : (GeoLib.onLine Q M))
    : (GeoLib.same_point P Q) :=
  CoreStatementAxioms.perpendicular_lines_intersection_unique L M P Q h1 h2 h3 h4 h5

/-- `perpendicular_property_angle` (definition · unproven) -/
theorem perpendicular_property_angle {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (P : Pt) (F : Pt) (X : Pt) (Y : Pt)
    (hwfd1 : (F ≠ X))
    (hwfd2 : (F ≠ Y))
    (h1 : (GeoLib.perp (EuclidGeom.lineOf F P) (EuclidGeom.lineOf X Y)))
    (h2 : (GeoLib.coll X F Y))
    : (((EuclidGeom.angMeasure P F X) = (90 : ℝ)) ∧ ((EuclidGeom.angMeasure P F Y) = (90 : ℝ))) :=
  CoreStatementAxioms.perpendicular_property_angle P F X Y hwfd1 hwfd2 h1 h2

theorem perpendicular_property_angle_c1 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (P : Pt) (F : Pt) (X : Pt) (Y : Pt)
    (hwfd1 : (F ≠ X))
    (h1 : (GeoLib.perp (EuclidGeom.lineOf F P) (EuclidGeom.lineOf X Y)))
    (h2 : (GeoLib.coll X F Y))
    : ((EuclidGeom.angMeasure P F X) = (90 : ℝ)) :=
  CoreStatementAxioms.perpendicular_property_angle_c1 P F X Y hwfd1 h1 h2

theorem perpendicular_property_angle_c2 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (P : Pt) (F : Pt) (X : Pt) (Y : Pt)
    (hwfd1 : (F ≠ Y))
    (h1 : (GeoLib.perp (EuclidGeom.lineOf F P) (EuclidGeom.lineOf X Y)))
    (h2 : (GeoLib.coll X F Y))
    : ((EuclidGeom.angMeasure P F Y) = (90 : ℝ)) :=
  CoreStatementAxioms.perpendicular_property_angle_c2 P F X Y hwfd1 h1 h2

/-- `perpendicular_property_angle_line` (definition · unproven) -/
theorem perpendicular_property_angle_line {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (P : Pt) (F : Pt) (X : Pt) (L : EuclidGeom.Line Pt)
    (h1 : (GeoLib.perp (EuclidGeom.lineOf F P) L))
    (h2 : (GeoLib.onLine F L))
    (h3 : (GeoLib.onLine X L))
    (h4 : (¬ (GeoLib.same_point X F)))
    : ((EuclidGeom.angMeasure P F X) = (90 : ℝ)) :=
  CoreStatementAxioms.perpendicular_property_angle_line P F X L h1 h2 h3 h4

/-- `perpendicular_unique` (definition · unproven) -/
theorem perpendicular_unique {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (m : EuclidGeom.Line Pt)
    (h1 : (GeoLib.perp (EuclidGeom.lineOf A B) m))
    (h2 : (GeoLib.perp (EuclidGeom.lineOf A C) m))
    : (GeoLib.coll A B C) :=
  CoreStatementAxioms.perpendicular_unique A B C m h1 h2

/-- `point_image_between` (definition · unproven) -/
theorem point_image_between {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt)
    (h1 : (GeoLib.pointImage A1 T A))
    (h2 : (GeoLib.pointImage B1 T B))
    (h3 : (GeoLib.pointImage C1 T C))
    (h4 : (GeoLib.between A B C))
    : (GeoLib.between A1 B1 C1) :=
  CoreStatementAxioms.point_image_between T A B C A1 B1 C1 h1 h2 h3 h4

/-- `point_image_collinear` (definition · unproven) -/
theorem point_image_collinear {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt)
    (h1 : (GeoLib.pointImage A1 T A))
    (h2 : (GeoLib.pointImage B1 T B))
    (h3 : (GeoLib.pointImage C1 T C))
    (h4 : (GeoLib.coll A B C))
    : (GeoLib.coll A1 B1 C1) :=
  CoreStatementAxioms.point_image_collinear T A B C A1 B1 C1 h1 h2 h3 h4

/-- `point_image_eqangle` (definition · unproven) -/
theorem point_image_eqangle {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt)
    (hwfd1 : (A1 ≠ B1))
    (hwfd2 : (B1 ≠ C1))
    (h1 : (GeoLib.circleImage W2 T W1))
    (h2 : (GeoLib.pointImage A1 T A))
    (h3 : (GeoLib.pointImage B1 T B))
    (h4 : (GeoLib.pointImage C1 T C))
    (h5 : (GeoLib.ncoll A B C))
    : (GeoLib.eqangle A B C A1 B1 C1) :=
  CoreStatementAxioms.point_image_eqangle T A B C A1 B1 C1 W1 W2 hwfd1 hwfd2 h1 h2 h3 h4 h5

/-- `point_image_eqratio` (definition · unproven) -/
theorem point_image_eqratio {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.circleImage W2 T W1))
    (h2 : (GeoLib.pointImage A1 T A))
    (h3 : (GeoLib.pointImage B1 T B))
    (h4 : (GeoLib.pointImage C1 T C))
    (h5 : (GeoLib.ncoll A B C))
    : (GeoLib.eqratio A1 B1 A B A1 C1 A C) :=
  CoreStatementAxioms.point_image_eqratio T A B C A1 B1 C1 W1 W2 h1 h2 h3 h4 h5

/-- `point_image_ncoll` (definition · unproven) -/
theorem point_image_ncoll {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt)
    (h1 : (GeoLib.pointImage A1 T A))
    (h2 : (GeoLib.pointImage B1 T B))
    (h3 : (GeoLib.pointImage C1 T C))
    (h4 : (GeoLib.ncoll A B C))
    : (GeoLib.ncoll A1 B1 C1) :=
  CoreStatementAxioms.point_image_ncoll T A B C A1 B1 C1 h1 h2 h3 h4

/-- `point_image_para` (definition · unproven) -/
theorem point_image_para {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt) (D1 : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt)
    (hwfd1 : (A1 ≠ B1))
    (hwfd2 : (C1 ≠ D1))
    (h1 : (GeoLib.circleImage W2 T W1))
    (h2 : (GeoLib.pointImage A1 T A))
    (h3 : (GeoLib.pointImage B1 T B))
    (h4 : (GeoLib.pointImage C1 T C))
    (h5 : (GeoLib.pointImage D1 T D))
    (h6 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)))
    : (GeoLib.para_strict (EuclidGeom.lineOf A1 B1) (EuclidGeom.lineOf C1 D1)) :=
  CoreStatementAxioms.point_image_para T A B C D A1 B1 C1 D1 W1 W2 hwfd1 hwfd2 h1 h2 h3 h4 h5 h6

/-- `point_image_perp` (definition · unproven) -/
theorem point_image_perp {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (T : EuclidGeom.Transform Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt) (D1 : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt)
    (hwfd1 : (A1 ≠ B1))
    (hwfd2 : (C1 ≠ D1))
    (h1 : (GeoLib.circleImage W2 T W1))
    (h2 : (GeoLib.pointImage A1 T A))
    (h3 : (GeoLib.pointImage B1 T B))
    (h4 : (GeoLib.pointImage C1 T C))
    (h5 : (GeoLib.pointImage D1 T D))
    (h6 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)))
    : (GeoLib.perp (EuclidGeom.lineOf A1 B1) (EuclidGeom.lineOf C1 D1)) :=
  CoreStatementAxioms.point_image_perp T A B C D A1 B1 C1 D1 W1 W2 hwfd1 hwfd2 h1 h2 h3 h4 h5 h6

/-- `point_line_distance_def` (definition · unproven) -/
theorem point_line_distance_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (Q : Pt)
    (h1 : (GeoLib.coll A B Q))
    (h2 : (GeoLib.perp (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf A B)))
    : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf A B)) = (EuclidGeom.segLen P Q)) :=
  CoreStatementAxioms.point_line_distance_def P A B Q h1 h2

/-- `positive_length_distinct` (definition · unproven) -/
theorem positive_length_distinct {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (X : Pt) (Y : Pt)
    (h1 : (GeoLib.gt (EuclidGeom.segLen X Y) (0 : ℝ)))
    : (¬ (GeoLib.same_point X Y)) :=
  CoreStatementAxioms.positive_length_distinct X Y h1

/-- `radius_homothety_center_fixed` (definition · unproven) -/
theorem radius_homothety_center_fixed {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (H : EuclidGeom.Transform Pt) (O : Pt) (A : Pt) (B : Pt) (O2 : Pt)
    (h1 : (GeoLib.radiusHomothety H O A B))
    (h2 : (GeoLib.pointImage O2 H O))
    : (GeoLib.same_point O2 O) :=
  CoreStatementAxioms.radius_homothety_center_fixed H O A B O2 h1 h2

/-- `radius_homothety_preserves_radius` (definition · unproven) -/
theorem radius_homothety_preserves_radius {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (H : EuclidGeom.Transform Pt) (O : Pt) (A : Pt) (B : Pt) (A2 : Pt)
    (h1 : (GeoLib.radiusHomothety H O A B))
    (h2 : (GeoLib.pointImage A2 H A))
    : (GeoLib.cong A2 O B O) :=
  CoreStatementAxioms.radius_homothety_preserves_radius H O A B A2 h1 h2

/-- `rectangle_def` (definition · unproven) -/
theorem rectangle_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (B ≠ C))
    (h1 : (GeoLib.rectangle A B C D))
    : ((GeoLib.parallelogram A B C D) ∧ (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C))) :=
  CoreStatementAxioms.rectangle_def A B C D hwfd1 hwfd2 h1

theorem rectangle_def_c1 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.rectangle A B C D))
    : (GeoLib.parallelogram A B C D) :=
  CoreStatementAxioms.rectangle_def_c1 A B C D h1

theorem rectangle_def_c2 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (B ≠ C))
    (h1 : (GeoLib.rectangle A B C D))
    : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) :=
  CoreStatementAxioms.rectangle_def_c2 A B C D hwfd1 hwfd2 h1

/-- `rhombus_def` (definition · unproven) -/
theorem rhombus_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.rhombus A B C D))
    : ((GeoLib.parallelogram A B C D) ∧ (GeoLib.cong A B B C)) :=
  CoreStatementAxioms.rhombus_def A B C D h1

/-- `sameCircle_centers_equal` (definition · unproven) -/
theorem sameCircle_centers_equal {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (O1 : Pt) (O2 : Pt)
    (h1 : (GeoLib.sameCircle W1 W2))
    (h2 : (GeoLib.isCentre O1 W1))
    (h3 : (GeoLib.isCentre O2 W2))
    : (GeoLib.same_point O1 O2) :=
  CoreStatementAxioms.sameCircle_centers_equal W1 W2 O1 O2 h1 h2 h3

/-- `sameCircle_from_common_center_point` (definition · unproven) -/
theorem sameCircle_from_common_center_point {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (O : Pt) (A : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W1))
    (h2 : (GeoLib.isCentre O W2))
    (h3 : (GeoLib.onCircle A W1))
    (h4 : (GeoLib.onCircle A W2))
    : (GeoLib.sameCircle W1 W2) :=
  CoreStatementAxioms.sameCircle_from_common_center_point O A W1 W2 h1 h2 h3 h4

/-- `sameCircle_from_equal_center_radii` (definition · unproven) -/
theorem sameCircle_from_equal_center_radii {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (O : Pt) (A : Pt) (B : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W1))
    (h2 : (GeoLib.isCentre O W2))
    (h3 : (GeoLib.onCircle A W1))
    (h4 : (GeoLib.onCircle B W2))
    (h5 : (GeoLib.cong A O B O))
    : (GeoLib.sameCircle W1 W2) :=
  CoreStatementAxioms.sameCircle_from_equal_center_radii O A B W1 W2 h1 h2 h3 h4 h5

/-- `sameCircle_onCircle_transfer` (definition · unproven) -/
theorem sameCircle_onCircle_transfer {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (X : Pt)
    (h1 : (GeoLib.sameCircle W1 W2))
    (h2 : (GeoLib.onCircle X W1))
    : (GeoLib.onCircle X W2) :=
  CoreStatementAxioms.sameCircle_onCircle_transfer W1 W2 X h1 h2

/-- `same_point_collinear` (definition · unproven) -/
theorem same_point_collinear {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (O : Pt) (P : Pt) (M : Pt)
    (h1 : (GeoLib.same_point O P))
    : (GeoLib.coll O P M) :=
  CoreStatementAxioms.same_point_collinear O P M h1

/-- `same_point_zero_length` (definition · unproven) -/
theorem same_point_zero_length {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (X : Pt) (Y : Pt)
    (h1 : (GeoLib.same_point X Y))
    : ((EuclidGeom.segLen X Y) = (0 : ℝ)) :=
  CoreStatementAxioms.same_point_zero_length X Y h1

/-- `same_side_ccw` (definition · unproven) -/
theorem same_side_ccw {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (X : Pt) (Y : Pt) (Z : Pt) (W : Pt)
    (h1 : (GeoLib.sameSide Z W (EuclidGeom.lineOf X Y)))
    (h2 : (GeoLib.ccw X Y Z))
    : (GeoLib.ccw X Y W) :=
  CoreStatementAxioms.same_side_ccw X Y Z W h1 h2

/-- `same_side_interior_def` (definition · unproven) -/
theorem same_side_interior_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.same_side_interior A B C D E F (EuclidGeom.lineOf B E)))
    (h2 : (GeoLib.ncoll A B E))
    (h3 : (GeoLib.ncoll D B E))
    : ((GeoLib.coll B E C) ∧ (GeoLib.coll B E F) ∧ (GeoLib.sameSide A D (EuclidGeom.lineOf B E)) ∧ (¬ (GeoLib.between C B E)) ∧ (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) ∧ (¬ (GeoLib.between F E B)) ∧ (GeoLib.gt (EuclidGeom.segLen E F) (0 : ℝ))) :=
  CoreStatementAxioms.same_side_interior_def A B C D E F h1 h2 h3

/-- `same_side_interior_from_position` (definition · unproven) -/
theorem same_side_interior_from_position {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (D ≠ E))
    (h1 : (GeoLib.coll B E C))
    (h2 : (GeoLib.coll B E F))
    (h3 : (GeoLib.sameSide A D (EuclidGeom.lineOf B E)))
    (h4 : (¬ (GeoLib.between C B E)))
    (h5 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)))
    (h6 : (¬ (GeoLib.between F E B)))
    (h7 : (GeoLib.gt (EuclidGeom.segLen E F) (0 : ℝ)))
    : (GeoLib.same_side_interior A B C D E F (EuclidGeom.lineOf B E)) :=
  CoreStatementAxioms.same_side_interior_from_position A B C D E F hwfd1 hwfd2 h1 h2 h3 h4 h5 h6 h7

/-- `same_side_line_extend` (definition · unproven) -/
theorem same_side_line_extend {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (X : Pt) (Y : Pt) (P : Pt) (Q : Pt) (R : Pt)
    (h1 : (GeoLib.sameSide X Y (EuclidGeom.lineOf P Q)))
    (h2 : (GeoLib.coll P Q R))
    (h3 : (GeoLib.gt (EuclidGeom.segLen P R) (0 : ℝ)))
    : (GeoLib.sameSide X Y (EuclidGeom.lineOf P R)) :=
  CoreStatementAxioms.same_side_line_extend X Y P Q R h1 h2 h3

/-- `same_side_noncollinear` (definition · unproven) -/
theorem same_side_noncollinear {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.sameSide C D (EuclidGeom.lineOf A B)))
    : ((GeoLib.ncoll A B C) ∧ (GeoLib.ncoll A B D)) :=
  CoreStatementAxioms.same_side_noncollinear A B C D h1

/-- `segment_ratio_point_unique` (definition · unproven) -/
theorem segment_ratio_point_unique {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (C : Pt) (X : Pt) (Y : Pt)
    (h1 : (GeoLib.between A X C))
    (h2 : (GeoLib.between A Y C))
    (h3 : (GeoLib.eqratio A X C X A Y C Y))
    : (GeoLib.same_point X Y) :=
  CoreStatementAxioms.segment_ratio_point_unique A C X Y h1 h2 h3

/-- `segment_sum_split` (definition · unproven) -/
theorem segment_sum_split {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (D : Pt) (B : Pt)
    (h1 : (GeoLib.between_inclusive A D B))
    : (((EuclidGeom.segLen A D) + (EuclidGeom.segLen D B)) = (EuclidGeom.segLen A B)) :=
  CoreStatementAxioms.segment_sum_split A D B h1

/-- `similar_circle_compose` (definition · unproven) -/
theorem similar_circle_compose {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (W1 : EuclidGeom.Circle Pt) (T : EuclidGeom.Circle Pt) (D : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.simCircle W1 T))
    (h2 : (GeoLib.simCircle T D))
    (h3 : (GeoLib.sameCircle D W2))
    : (GeoLib.simCircle W1 W2) :=
  CoreStatementAxioms.similar_circle_compose W1 T D W2 h1 h2 h3

/-- `similar_triangle_property_angle_equal` (definition · unproven) -/
theorem similar_triangle_property_angle_equal {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (A ≠ C))
    (hwfd3 : (B ≠ C))
    (hwfd4 : (D ≠ E))
    (hwfd5 : (D ≠ F))
    (hwfd6 : (E ≠ F))
    (h1 : (GeoLib.simtri A B C D E F))
    : ((GeoLib.eqangle B A C E D F) ∧ (GeoLib.eqangle A B C D E F) ∧ (GeoLib.eqangle A C B D F E)) :=
  CoreStatementAxioms.similar_triangle_property_angle_equal A B C D E F hwfd1 hwfd2 hwfd3 hwfd4 hwfd5 hwfd6 h1

theorem similar_triangle_property_angle_equal_c1 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (A ≠ C))
    (hwfd3 : (D ≠ E))
    (hwfd4 : (D ≠ F))
    (h1 : (GeoLib.simtri A B C D E F))
    : (GeoLib.eqangle B A C E D F) :=
  CoreStatementAxioms.similar_triangle_property_angle_equal_c1 A B C D E F hwfd1 hwfd2 hwfd3 hwfd4 h1

theorem similar_triangle_property_angle_equal_c2 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (B ≠ C))
    (hwfd3 : (D ≠ E))
    (hwfd4 : (E ≠ F))
    (h1 : (GeoLib.simtri A B C D E F))
    : (GeoLib.eqangle A B C D E F) :=
  CoreStatementAxioms.similar_triangle_property_angle_equal_c2 A B C D E F hwfd1 hwfd2 hwfd3 hwfd4 h1

theorem similar_triangle_property_angle_equal_c3 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (hwfd1 : (A ≠ C))
    (hwfd2 : (B ≠ C))
    (hwfd3 : (D ≠ F))
    (hwfd4 : (E ≠ F))
    (h1 : (GeoLib.simtri A B C D E F))
    : (GeoLib.eqangle A C B D F E) :=
  CoreStatementAxioms.similar_triangle_property_angle_equal_c3 A B C D E F hwfd1 hwfd2 hwfd3 hwfd4 h1

/-- `similar_triangle_property_ratio` (definition · unproven) -/
theorem similar_triangle_property_ratio {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.simtri A B C D E F))
    : ((GeoLib.eqratio A B D E B C E F) ∧ (GeoLib.eqratio B C E F A C D F) ∧ (GeoLib.eqratio A C D F A B D E)) :=
  CoreStatementAxioms.similar_triangle_property_ratio A B C D E F h1

/-- `simtri_noncollinear` (definition · unproven) -/
theorem simtri_noncollinear {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.simtri A B C D E F))
    : ((GeoLib.ncoll A B C) ∧ (GeoLib.ncoll D E F)) :=
  CoreStatementAxioms.simtri_noncollinear A B C D E F h1

/-- `square_def` (definition · unproven) -/
theorem square_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (B ≠ C))
    (h1 : (GeoLib.square A B C D))
    : ((GeoLib.parallelogram A B C D) ∧ (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) ∧ (GeoLib.cong A B B C)) :=
  CoreStatementAxioms.square_def A B C D hwfd1 hwfd2 h1

theorem square_def_c1 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.square A B C D))
    : (GeoLib.parallelogram A B C D) :=
  CoreStatementAxioms.square_def_c1 A B C D h1

theorem square_def_c2 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (B ≠ C))
    (h1 : (GeoLib.square A B C D))
    : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) :=
  CoreStatementAxioms.square_def_c2 A B C D hwfd1 hwfd2 h1

theorem square_def_c3 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.square A B C D))
    : (GeoLib.cong A B B C) :=
  CoreStatementAxioms.square_def_c3 A B C D h1

/-- `square_property_side_cong` (definition · unproven) -/
theorem square_property_side_cong {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.square A B C D))
    : ((GeoLib.cong A B B C) ∧ (GeoLib.cong B C C D) ∧ (GeoLib.cong C D A D) ∧ (GeoLib.cong A D A B)) :=
  CoreStatementAxioms.square_property_side_cong A B C D h1

/-- `straight_angle_between` (definition · unproven) -/
theorem straight_angle_between {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (M : Pt) (B : Pt)
    (h1 : (GeoLib.between A M B))
    : ((EuclidGeom.angMeasure A M B) = (180 : ℝ)) :=
  CoreStatementAxioms.straight_angle_between A M B h1

/-- `tangent_def` (definition · unproven) -/
theorem tangent_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (L : EuclidGeom.Line Pt) (W : EuclidGeom.Circle Pt) (T : Pt)
    (h1 : (GeoLib.tangent L W T))
    : (GeoLib.onCircle T W) :=
  CoreStatementAxioms.tangent_def L W T h1

/-- `tangent_judgment_perp_radius` (definition · unproven) -/
theorem tangent_judgment_perp_radius {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (L : EuclidGeom.Line Pt) (W : EuclidGeom.Circle Pt) (T : Pt) (O : Pt)
    (h1 : (GeoLib.onCircle T W))
    (h2 : (GeoLib.isCentre O W))
    (h3 : (GeoLib.onLine T L))
    (h4 : (GeoLib.perp L (EuclidGeom.lineOf O T)))
    : (GeoLib.tangent L W T) :=
  CoreStatementAxioms.tangent_judgment_perp_radius L W T O h1 h2 h3 h4

/-- `tangent_property_perp_radius` (definition · unproven) -/
theorem tangent_property_perp_radius {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (L : EuclidGeom.Line Pt) (W : EuclidGeom.Circle Pt) (T : Pt) (O : Pt)
    (hwfd1 : (O ≠ T))
    (h1 : (GeoLib.tangent L W T))
    (h2 : (GeoLib.isCentre O W))
    : (GeoLib.perp L (EuclidGeom.lineOf O T)) :=
  CoreStatementAxioms.tangent_property_perp_radius L W T O hwfd1 h1 h2

/-- `trig_eqangle_def` (definition · unproven) -/
theorem trig_eqangle_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.eqangle A B C D E F))
    : (((GeoLib.sinDeg (EuclidGeom.angMeasure A B C)) = (GeoLib.sinDeg (EuclidGeom.angMeasure D E F))) ∧ ((GeoLib.cosDeg (EuclidGeom.angMeasure A B C)) = (GeoLib.cosDeg (EuclidGeom.angMeasure D E F)))) :=
  CoreStatementAxioms.trig_eqangle_def A B C D E F h1

/-- `trig_right_angle_def` (definition · unproven) -/
theorem trig_right_angle_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)))
    : (((GeoLib.cosDeg (EuclidGeom.angMeasure A B C)) = (0 : ℝ)) ∧ ((GeoLib.sinDeg (EuclidGeom.angMeasure A B C)) = (1 : ℝ))) :=
  CoreStatementAxioms.trig_right_angle_def A B C h1

/-- `trig_right_triangle_def` (definition · unproven) -/
theorem trig_right_triangle_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (hwfd1 : (A ≠ C))
    (h1 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)))
    : ((((GeoLib.cosDeg (EuclidGeom.angMeasure B A C)) * (EuclidGeom.segLen A C)) = (EuclidGeom.segLen A B)) ∧ (((EuclidGeom.segLen A C) * (GeoLib.sinDeg (EuclidGeom.angMeasure B A C))) = (EuclidGeom.segLen B C))) :=
  CoreStatementAxioms.trig_right_triangle_def A B C hwfd1 h1

theorem trig_right_triangle_def_c1 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (hwfd1 : (A ≠ C))
    (h1 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)))
    : (((GeoLib.cosDeg (EuclidGeom.angMeasure B A C)) * (EuclidGeom.segLen A C)) = (EuclidGeom.segLen A B)) :=
  CoreStatementAxioms.trig_right_triangle_def_c1 A B C hwfd1 h1

theorem trig_right_triangle_def_c2 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (hwfd1 : (A ≠ C))
    (h1 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)))
    : (((EuclidGeom.segLen A C) * (GeoLib.sinDeg (EuclidGeom.angMeasure B A C))) = (EuclidGeom.segLen B C)) :=
  CoreStatementAxioms.trig_right_triangle_def_c2 A B C hwfd1 h1

/-- `trig_sin_nonzero_def` (definition · unproven) -/
theorem trig_sin_nonzero_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    : (¬ ((GeoLib.sinDeg (EuclidGeom.angMeasure A B C)) = (0 : ℝ))) :=
  CoreStatementAxioms.trig_sin_nonzero_def A B C h1

/-- `trig_supplementary_def` (definition · unproven) -/
theorem trig_supplementary_def {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (D : Pt) (B : Pt) (C : Pt)
    (hwfd1 : (A ≠ D))
    (h1 : (GeoLib.between B D C))
    : (((GeoLib.sinDeg (EuclidGeom.angMeasure A D B)) = (GeoLib.sinDeg (EuclidGeom.angMeasure A D C))) ∧ ((GeoLib.cosDeg (EuclidGeom.angMeasure A D B)) = (-(GeoLib.cosDeg (EuclidGeom.angMeasure A D C))))) :=
  CoreStatementAxioms.trig_supplementary_def A D B C hwfd1 h1

theorem trig_supplementary_def_c1 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (D : Pt) (B : Pt) (C : Pt)
    (hwfd1 : (A ≠ D))
    (h1 : (GeoLib.between B D C))
    : ((GeoLib.sinDeg (EuclidGeom.angMeasure A D B)) = (GeoLib.sinDeg (EuclidGeom.angMeasure A D C))) :=
  CoreStatementAxioms.trig_supplementary_def_c1 A D B C hwfd1 h1

theorem trig_supplementary_def_c2 {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (D : Pt) (B : Pt) (C : Pt)
    (hwfd1 : (A ≠ D))
    (h1 : (GeoLib.between B D C))
    : ((GeoLib.cosDeg (EuclidGeom.angMeasure A D B)) = (-(GeoLib.cosDeg (EuclidGeom.angMeasure A D C)))) :=
  CoreStatementAxioms.trig_supplementary_def_c2 A D B C hwfd1 h1

/-- `zero_angle_collinear` (definition · unproven) -/
theorem zero_angle_collinear {Pt : Type} [EuclidGeom Pt] [CoreStatementAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.coll A B C))
    (h2 : (¬ (GeoLib.between A B C)))
    (h3 : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)))
    (h4 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)))
    : ((EuclidGeom.angMeasure A B C) = (0 : ℝ)) :=
  CoreStatementAxioms.zero_angle_collinear A B C h1 h2 h3 h4

/-- `between_endpoints_distinct` (theorem · unproven) -/
theorem between_endpoints_distinct {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (M : Pt) (B : Pt)
    (h1 : (GeoLib.between A M B))
    : (¬ (GeoLib.same_point A B)) :=
  UnprovedStatements.between_endpoints_distinct A M B h1

/-- `between_left_distinct` (theorem · unproven) -/
theorem between_left_distinct {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (M : Pt) (B : Pt)
    (h1 : (GeoLib.between A M B))
    : (¬ (GeoLib.same_point A M)) :=
  UnprovedStatements.between_left_distinct A M B h1

/-- `between_right_distinct` (theorem · unproven) -/
theorem between_right_distinct {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (M : Pt) (B : Pt)
    (h1 : (GeoLib.between A M B))
    : (¬ (GeoLib.same_point M B)) :=
  UnprovedStatements.between_right_distinct A M B h1

/-- `chord_between_incircle` (theorem · unproven) -/
theorem chord_between_incircle {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (W : EuclidGeom.Circle Pt) (U : Pt) (V : Pt) (X : Pt)
    (h1 : (GeoLib.onCircle U W))
    (h2 : (GeoLib.onCircle V W))
    (h3 : (GeoLib.between U X V))
    : (GeoLib.inCircle X W) :=
  UnprovedStatements.chord_between_incircle W U V X h1 h2 h3

/-- `col_inc_onc2_between` (theorem · unproven) -/
theorem col_inc_onc2_between {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (W : EuclidGeom.Circle Pt) (U : Pt) (V : Pt) (P : Pt)
    (h1 : (¬ (GeoLib.same_point U V)))
    (h2 : (GeoLib.onCircle U W))
    (h3 : (GeoLib.onCircle V W))
    (h4 : (GeoLib.coll U V P))
    (h5 : (GeoLib.inCircle P W))
    : (GeoLib.between U P V) :=
  UnprovedStatements.col_inc_onc2_between W U V P h1 h2 h3 h4 h5

/-- `crossbar` (theorem · unproven) -/
theorem crossbar {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (X : Pt)
    (h1 : (GeoLib.interior D B A C))
    (h2 : (GeoLib.coll A D X))
    (h3 : (GeoLib.coll B C X))
    : (GeoLib.between B X C) :=
  UnprovedStatements.crossbar A B C D X h1 h2 h3

/-- `cyclic_quad_orientation_negative` (theorem · unproven) -/
theorem cyclic_quad_orientation_negative {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.onCircle A W))
    (h2 : (GeoLib.onCircle B W))
    (h3 : (GeoLib.onCircle C W))
    (h4 : (GeoLib.onCircle D W))
    (h5 : (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))))
    (h6 : (¬ (GeoLib.ccw A B C)))
    : (GeoLib.ccw A D B) :=
  UnprovedStatements.cyclic_quad_orientation_negative A B C D W h1 h2 h3 h4 h5 h6

/-- `cyclic_quad_orientation_negative_other` (theorem · unproven) -/
theorem cyclic_quad_orientation_negative_other {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.onCircle A W))
    (h2 : (GeoLib.onCircle B W))
    (h3 : (GeoLib.onCircle C W))
    (h4 : (GeoLib.onCircle D W))
    (h5 : (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))))
    (h6 : (¬ (GeoLib.ccw A B C)))
    : (GeoLib.ccw C B D) :=
  UnprovedStatements.cyclic_quad_orientation_negative_other A B C D W h1 h2 h3 h4 h5 h6

/-- `cyclic_quad_orientation_positive` (theorem · unproven) -/
theorem cyclic_quad_orientation_positive {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.onCircle A W))
    (h2 : (GeoLib.onCircle B W))
    (h3 : (GeoLib.onCircle C W))
    (h4 : (GeoLib.onCircle D W))
    (h5 : (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))))
    (h6 : (GeoLib.ccw A B C))
    : (GeoLib.ccw A B D) :=
  UnprovedStatements.cyclic_quad_orientation_positive A B C D W h1 h2 h3 h4 h5 h6

/-- `cyclic_quad_orientation_positive_other` (theorem · unproven) -/
theorem cyclic_quad_orientation_positive_other {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.onCircle A W))
    (h2 : (GeoLib.onCircle B W))
    (h3 : (GeoLib.onCircle C W))
    (h4 : (GeoLib.onCircle D W))
    (h5 : (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))))
    (h6 : (GeoLib.ccw A B C))
    : (GeoLib.ccw C D B) :=
  UnprovedStatements.cyclic_quad_orientation_positive_other A B C D W h1 h2 h3 h4 h5 h6

/-- `farthest_point_through_center` (theorem · unproven) -/
theorem farthest_point_through_center {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (D : Pt) (F : Pt) (G : Pt) (H : Pt)
    (h1 : (GeoLib.between D H F))
    (h2 : (GeoLib.cong D H G H))
    (h3 : (GeoLib.gt (EuclidGeom.segLen D G) (0 : ℝ)))
    : (GeoLib.gt (EuclidGeom.segLen D F) (EuclidGeom.segLen F G)) :=
  UnprovedStatements.farthest_point_through_center D F G H h1 h2 h3

/-- `foot_between_when_angles_acute` (theorem · unproven) -/
theorem foot_between_when_angles_acute {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (H : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.coll A H B))
    (h3 : (GeoLib.perp (EuclidGeom.lineOf C H) (EuclidGeom.lineOf A B)))
    (h4 : (GeoLib.gt (90 : ℝ) (EuclidGeom.angMeasure B A C)))
    (h5 : (GeoLib.gt (90 : ℝ) (EuclidGeom.angMeasure A B C)))
    : (GeoLib.between A H B) :=
  UnprovedStatements.foot_between_when_angles_acute A B C H h1 h2 h3 h4 h5

/-- `interior_from_segment_point` (theorem · unproven) -/
theorem interior_from_segment_point {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.between B D C))
    : (GeoLib.interior D B A C) :=
  UnprovedStatements.interior_from_segment_point A B C D h1 h2

/-- `interior_from_smaller_angle` (theorem · unproven) -/
theorem interior_from_smaller_angle {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt)
    (h1 : (GeoLib.sameSide C P (EuclidGeom.lineOf A B)))
    (h2 : (GeoLib.gt (EuclidGeom.angMeasure A B C) (EuclidGeom.angMeasure A B P)))
    : (GeoLib.interior P A B C) :=
  UnprovedStatements.interior_from_smaller_angle A B C P h1 h2

/-- `interior_opposite_sides` (theorem · unproven) -/
theorem interior_opposite_sides {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt)
    (h1 : (GeoLib.interior P A B C))
    : (¬ (GeoLib.sameSide_inclusive A C (EuclidGeom.lineOf B P))) :=
  UnprovedStatements.interior_opposite_sides A B C P h1

/-- `interior_point_angle_greater` (theorem · unproven) -/
theorem interior_point_angle_greater {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt)
    (hwfd1 : (B ≠ P))
    (hwfd2 : (C ≠ P))
    (h1 : (GeoLib.sameSide C P (EuclidGeom.lineOf A B)))
    (h2 : (GeoLib.sameSide A P (EuclidGeom.lineOf B C)))
    (h3 : (GeoLib.sameSide B P (EuclidGeom.lineOf A C)))
    : (GeoLib.gt (EuclidGeom.angMeasure B P C) (EuclidGeom.angMeasure B A C)) :=
  UnprovedStatements.interior_point_angle_greater A B C P hwfd1 hwfd2 h1 h2 h3

/-- `interior_trans` (theorem · unproven) -/
theorem interior_trans {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt) (Q : Pt)
    (h1 : (GeoLib.interior P A B Q))
    (h2 : (GeoLib.interior Q A B C))
    : (GeoLib.interior P A B C) :=
  UnprovedStatements.interior_trans A B C P Q h1 h2

/-- `line_circle_two_points` (theorem · unproven) -/
theorem line_circle_two_points {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (W : EuclidGeom.Circle Pt) (U : Pt) (V : Pt) (X : Pt)
    (h1 : (¬ (GeoLib.same_point U V)))
    (h2 : (GeoLib.coll U V X))
    (h3 : (GeoLib.onCircle U W))
    (h4 : (GeoLib.onCircle V W))
    (h5 : (GeoLib.onCircle X W))
    : ((GeoLib.same_point U X) ∨ (GeoLib.same_point V X)) :=
  UnprovedStatements.line_circle_two_points W U V X h1 h2 h3 h4 h5

/-- `line_separation_opposite_ray` (theorem · unproven) -/
theorem line_separation_opposite_ray {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (B : Pt) (C : Pt) (E : Pt) (G : Pt)
    (h1 : (GeoLib.between E B G))
    (h2 : (GeoLib.coll B E C))
    (h3 : (¬ (GeoLib.between C B E)))
    (h4 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)))
    : (GeoLib.between G B C) :=
  UnprovedStatements.line_separation_opposite_ray B C E G h1 h2 h3 h4

/-- `midpoint_between` (theorem · unproven) -/
theorem midpoint_between {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (M : Pt) (A : Pt) (B : Pt)
    (h1 : (GeoLib.midp M A B))
    (h2 : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)))
    : (GeoLib.between A M B) :=
  UnprovedStatements.midpoint_between M A B h1 h2

/-- `midpoint_same_endpoint` (theorem · unproven) -/
theorem midpoint_same_endpoint {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (M : Pt) (A : Pt)
    (h1 : (GeoLib.midp M A A))
    : (GeoLib.same_point M A) :=
  UnprovedStatements.midpoint_same_endpoint M A h1

/-- `onc2_mid_incircle` (theorem · unproven) -/
theorem onc2_mid_incircle {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (O : Pt) (W : EuclidGeom.Circle Pt) (U : Pt) (V : Pt) (M : Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (¬ (GeoLib.same_point U V)))
    (h3 : (GeoLib.onCircle U W))
    (h4 : (GeoLib.onCircle V W))
    (h5 : (GeoLib.midp M U V))
    : (GeoLib.inCircle M W) :=
  UnprovedStatements.onc2_mid_incircle O W U V M h1 h2 h3 h4 h5

/-- `opposite_side_crossing_between` (theorem · unproven) -/
theorem opposite_side_crossing_between {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (E : Pt) (G : Pt) (P : Pt) (Q : Pt) (X : Pt)
    (h1 : (¬ (GeoLib.sameSide_inclusive E G (EuclidGeom.lineOf P Q))))
    (h2 : (GeoLib.coll P Q X))
    (h3 : (GeoLib.coll E G X))
    : (GeoLib.between E X G) :=
  UnprovedStatements.opposite_side_crossing_between E G P Q X h1 h2 h3

/-- `out_same_side` (theorem · unproven) -/
theorem out_same_side {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (V : Pt) (W : Pt) (X : Pt) (Y : Pt)
    (h1 : (GeoLib.coll X V Y))
    (h2 : (¬ (GeoLib.between X V Y)))
    (h3 : (GeoLib.gt (EuclidGeom.segLen V Y) (0 : ℝ)))
    (h4 : (GeoLib.ncoll V W X))
    : (GeoLib.sameSide X Y (EuclidGeom.lineOf V W)) :=
  UnprovedStatements.out_same_side V W X Y h1 h2 h3 h4

/-- `para_strict_same_side` (theorem · unproven) -/
theorem para_strict_same_side {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)))
    : (GeoLib.sameSide C D (EuclidGeom.lineOf A B)) :=
  UnprovedStatements.para_strict_same_side A B C D h1

/-- `parallelogram_diagonal_opposite_side` (theorem · unproven) -/
theorem parallelogram_diagonal_opposite_side {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ C))
    (h1 : (GeoLib.parallelogram A B C D))
    : (¬ (GeoLib.sameSide B D (EuclidGeom.lineOf A C))) :=
  UnprovedStatements.parallelogram_diagonal_opposite_side A B C D hwfd1 h1

/-- `parallelogram_vertex_interior_opposite_angle` (theorem · unproven) -/
theorem parallelogram_vertex_interior_opposite_angle {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (A ≠ D))
    (h1 : (GeoLib.parallelogram A B C D))
    : (GeoLib.interior C B A D) :=
  UnprovedStatements.parallelogram_vertex_interior_opposite_angle A B C D hwfd1 hwfd2 h1

/-- `perpendicular_crossing_strict_opposite` (theorem · unproven) -/
theorem perpendicular_crossing_strict_opposite {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (M : Pt)
    (h1 : (GeoLib.between A M B))
    (h2 : (GeoLib.between C M D))
    (h3 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)))
    : ((¬ (GeoLib.sameSide_inclusive A B (EuclidGeom.lineOf C D))) ∧ (¬ (GeoLib.sameSide_inclusive C D (EuclidGeom.lineOf A B)))) :=
  UnprovedStatements.perpendicular_crossing_strict_opposite A B C D M h1 h2 h3

/-- `plane_separation_two_classes` (theorem · unproven) -/
theorem plane_separation_two_classes {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt) (Q : Pt)
    (h1 : (GeoLib.ncoll A P Q))
    (h2 : (GeoLib.ncoll B P Q))
    (h3 : (GeoLib.ncoll C P Q))
    (h4 : (¬ (GeoLib.sameSide A B (EuclidGeom.lineOf P Q))))
    (h5 : (¬ (GeoLib.sameSide A C (EuclidGeom.lineOf P Q))))
    : (GeoLib.sameSide B C (EuclidGeom.lineOf P Q)) :=
  UnprovedStatements.plane_separation_two_classes A B C P Q h1 h2 h3 h4 h5

/-- `ray_shorter_between` (theorem · unproven) -/
theorem ray_shorter_between {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (X : Pt) (Y : Pt)
    (h1 : (GeoLib.coll A X Y))
    (h2 : (¬ (GeoLib.between X A Y)))
    (h3 : (GeoLib.gt (EuclidGeom.segLen A Y) (EuclidGeom.segLen A X)))
    (h4 : (GeoLib.gt (EuclidGeom.segLen A X) (0 : ℝ)))
    : (GeoLib.between A X Y) :=
  UnprovedStatements.ray_shorter_between A X Y h1 h2 h3 h4

/-- `same_side_opposite_side` (theorem · unproven) -/
theorem same_side_opposite_side {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (L : EuclidGeom.Line Pt)
    (h1 : (GeoLib.sameSide A B L))
    (h2 : (¬ (GeoLib.sameSide A C L)))
    : (¬ (GeoLib.sameSide B C L)) :=
  UnprovedStatements.same_side_opposite_side A B C L h1 h2

/-- `same_side_transitive` (theorem · unproven) -/
theorem same_side_transitive {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (P : Pt) (Q : Pt) (L : EuclidGeom.Line Pt)
    (h1 : (GeoLib.sameSide A P L))
    (h2 : (GeoLib.sameSide A Q L))
    : (GeoLib.sameSide P Q L) :=
  UnprovedStatements.same_side_transitive A P Q L h1 h2

/-- `segment_crosses_line_opposite_side` (theorem · unproven) -/
theorem segment_crosses_line_opposite_side {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (E : Pt)
    (h1 : (GeoLib.between A B C))
    (h2 : (GeoLib.ncoll A B E))
    : (¬ (GeoLib.sameSide A C (EuclidGeom.lineOf B E))) :=
  UnprovedStatements.segment_crosses_line_opposite_side A B C E h1 h2

/-- `strict_opposite_to_ts` (theorem · unproven) -/
theorem strict_opposite_to_ts {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (P : Pt) (Q : Pt)
    (h1 : (¬ (GeoLib.sameSide_inclusive P Q (EuclidGeom.lineOf A B))))
    (h2 : (GeoLib.ncoll P A B))
    (h3 : (GeoLib.ncoll Q A B))
    : (GeoLib.ts A B P Q) :=
  UnprovedStatements.strict_opposite_to_ts A B P Q h1 h2 h3

/-- `tangent_secant_noncollinear` (theorem · unproven) -/
theorem tangent_secant_noncollinear {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (P : Pt) (A : Pt) (B : Pt) (T : Pt) (O : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.tangent (EuclidGeom.lineOf P T) W T))
    (h3 : (GeoLib.onCircle A W))
    (h4 : (GeoLib.onCircle B W))
    (h5 : (GeoLib.between P A B))
    : (GeoLib.ncoll P T A) :=
  UnprovedStatements.tangent_secant_noncollinear P A B T O W h1 h2 h3 h4 h5

/-- `ts2_interior` (theorem · unproven) -/
theorem ts2_interior {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt)
    (h1 : (GeoLib.ts A C B P))
    (h2 : (GeoLib.ts B P A C))
    : (GeoLib.interior P A B C) :=
  UnprovedStatements.ts2_interior A B C P h1 h2

/-- `ts_line_swap` (theorem · unproven) -/
theorem ts_line_swap {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (P : Pt) (Q : Pt)
    (h1 : (GeoLib.ts A B P Q))
    : (GeoLib.ts B A P Q) :=
  UnprovedStatements.ts_line_swap A B P Q h1

/-- `ts_points_distinct` (theorem · unproven) -/
theorem ts_points_distinct {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (P : Pt) (Q : Pt)
    (h1 : (GeoLib.ts A B P Q))
    : (¬ (GeoLib.same_point P Q)) :=
  UnprovedStatements.ts_points_distinct A B P Q h1

/-- `ts_points_swap` (theorem · unproven) -/
theorem ts_points_swap {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (P : Pt) (Q : Pt)
    (h1 : (GeoLib.ts A B P Q))
    : (GeoLib.ts A B Q P) :=
  UnprovedStatements.ts_points_swap A B P Q h1

/-- `ts_to_strict_opposite` (theorem · unproven) -/
theorem ts_to_strict_opposite {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (P : Pt) (Q : Pt)
    (h1 : (GeoLib.ts A B P Q))
    : (¬ (GeoLib.sameSide_inclusive P Q (EuclidGeom.lineOf A B))) :=
  UnprovedStatements.ts_to_strict_opposite A B P Q h1

/-- `two_interior_cevians_not_parallel` (theorem · unproven) -/
theorem two_interior_cevians_not_parallel {Pt : Type} [EuclidGeom Pt] [UnprovedStatements Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.between B D C))
    (h3 : (GeoLib.between C E A))
    : (¬ (GeoLib.para_strict (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B E))) :=
  UnprovedStatements.two_interior_cevians_not_parallel A B C D E h1 h2 h3

end GeoLib.Statements
