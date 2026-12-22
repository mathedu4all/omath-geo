import GeoLib.Predicates

/-!
# GeoLib.OpenProblems — 53 Unreferenced Open Theorem Statements (Auto-Generated)

Standalone `Prop` definitions for unproved `.thm` theorems not referenced by `GeoLib.Proofs`.
Never imported by `GeoLib.Builtins` or `GeoLib.Proofs`, so they cannot pollute `EuclidGeomAxioms`.
-/

namespace GeoLib.OpenProblems

/-- `altitudes_concurrent_exists` (open theorem statement) -/
def altitudes_concurrent_exists_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  (∃ (lA : EuclidGeom.Line Pt) (lB : EuclidGeom.Line Pt) (lC : EuclidGeom.Line Pt) (H : Pt), ((GeoLib.perp lA (EuclidGeom.lineOf B C)) ∧ (GeoLib.onLine A lA) ∧ (GeoLib.perp lB (EuclidGeom.lineOf A C)) ∧ (GeoLib.onLine B lB) ∧ (GeoLib.perp lC (EuclidGeom.lineOf A B)) ∧ (GeoLib.onLine C lC) ∧ (GeoLib.onLine H lA) ∧ (GeoLib.onLine H lB) ∧ (GeoLib.onLine H lC)))

/-- `angle_bisector_directed_external_iff` (open theorem statement) -/
def angle_bisector_directed_external_iff_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) : Prop :=
  (GeoLib.coll B C D) →
  (GeoLib.ncoll A B C) →
  (¬ (D = C)) →
  ((((EuclidGeom.segLen A B) / (EuclidGeom.segLen A C)) = (-(EuclidGeom.segRatio B D D C))) ↔ (((EuclidGeom.angMeasure B A D) + (EuclidGeom.angMeasure D A C)) = (180 : ℝ)))

/-- `angle_bisector_directed_internal_iff` (open theorem statement) -/
def angle_bisector_directed_internal_iff_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) : Prop :=
  (GeoLib.coll B C D) →
  (GeoLib.ncoll A B C) →
  (¬ (D = C)) →
  ((((EuclidGeom.segLen A B) / (EuclidGeom.segLen A C)) = ((EuclidGeom.dlen B D B C) / (EuclidGeom.dlen D C B C))) ↔ (GeoLib.isAngleBisector (EuclidGeom.lineOf A D) B A C))

/-- `angle_bisector_length_formula` (open theorem statement) -/
def angle_bisector_length_formula_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (L : EuclidGeom.Line Pt) : Prop :=
  (GeoLib.isAngleBisector L B A C) →
  (GeoLib.onLine D L) →
  (GeoLib.coll B C D) →
  (((EuclidGeom.segLen A D) ^ (2 : ℕ)) = ((((-(((EuclidGeom.segLen B C) / ((EuclidGeom.segLen A B) + (EuclidGeom.segLen A C))) ^ (2 : ℕ))) + (1 : ℝ)) * (EuclidGeom.segLen A B)) * (EuclidGeom.segLen A C)))

/-- `apollonius_circle` (open theorem statement) -/
def apollonius_circle_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (O : Pt) (W : EuclidGeom.Circle Pt) (P : Pt) : Prop :=
  (B ≠ P) →
  (¬ (A = B)) →
  (GeoLib.between A C B) →
  ((¬ (GeoLib.between A D B)) ∧ (GeoLib.coll A B D) ∧ (¬ (D = A)) ∧ (¬ (D = B))) →
  (((EuclidGeom.segLen C A) / (EuclidGeom.segLen C B)) = ((EuclidGeom.segLen D A) / (EuclidGeom.segLen D B))) →
  (¬ (GeoLib.cong A C B C)) →
  (GeoLib.midp O C D) →
  ((GeoLib.isCentre O W) ∧ (GeoLib.onCircle C W)) →
  (¬ (P = B)) →
  ((((EuclidGeom.segLen P A) / (EuclidGeom.segLen P B)) = ((EuclidGeom.segLen C A) / (EuclidGeom.segLen C B))) ↔ (GeoLib.onCircle P W))

/-- `area_ratio_cevian` (open theorem statement) -/
def area_ratio_cevian_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) : Prop :=
  (C ≠ D) →
  (GeoLib.coll B C D) →
  (GeoLib.ncoll B C A) →
  (GeoLib.coll A D E) →
  (¬ (D = C)) →
  (¬ (E = A)) →
  (((EuclidGeom.triArea A B E) / (EuclidGeom.triArea A C E)) = ((EuclidGeom.segLen B D) / (EuclidGeom.segLen C D)))

/-- `between_inner_transitivity` (open theorem statement) -/
def between_inner_transitivity_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) : Prop :=
  (GeoLib.between A B D) →
  (GeoLib.between B C D) →
  (GeoLib.between A B C)

/-- `brahmagupta_theorem` (open theorem statement) -/
def brahmagupta_theorem_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (P : Pt) (M : Pt) (W : EuclidGeom.Circle Pt) : Prop :=
  (GeoLib.onCircle A W) →
  (GeoLib.onCircle B W) →
  (GeoLib.onCircle C W) →
  (GeoLib.onCircle D W) →
  (GeoLib.coll P A C) →
  (GeoLib.coll P B D) →
  (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B D)) →
  (GeoLib.midp M B C) →
  (¬ (GeoLib.same_point P M)) →
  (¬ (GeoLib.same_point A D)) →
  (GeoLib.perp (EuclidGeom.lineOf M P) (EuclidGeom.lineOf A D))

/-- `butterfly_theorem` (open theorem statement) -/
def butterfly_theorem_stmt {Pt : Type} [EuclidGeom Pt] (W : EuclidGeom.Circle Pt) (M : Pt) (P : Pt) (Q : Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (X : Pt) (Y : Pt) : Prop :=
  (GeoLib.onCircle P W) →
  (GeoLib.onCircle Q W) →
  (GeoLib.midp M P Q) →
  (¬ (GeoLib.same_point P Q)) →
  (GeoLib.onCircle A W) →
  (GeoLib.onCircle B W) →
  (GeoLib.onCircle C W) →
  (GeoLib.onCircle D W) →
  (GeoLib.coll M A B) →
  (GeoLib.coll M C D) →
  (¬ (GeoLib.same_point A B)) →
  (¬ (GeoLib.same_point C D)) →
  (¬ (GeoLib.same_point A D)) →
  (¬ (GeoLib.same_point B C)) →
  (GeoLib.coll X A D) →
  (GeoLib.coll X P Q) →
  (GeoLib.coll Y B C) →
  (GeoLib.coll Y P Q) →
  (¬ (GeoLib.sameSide_inclusive A D (EuclidGeom.lineOf P Q))) →
  (¬ (GeoLib.sameSide_inclusive B C (EuclidGeom.lineOf P Q))) →
  (GeoLib.midp M X Y)

/-- `ceva_necessity` (open theorem statement) -/
def ceva_necessity_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  (GeoLib.coll B C D) →
  (GeoLib.coll C A E) →
  (GeoLib.coll A B F) →
  (¬ (GeoLib.same_point D B)) →
  (¬ (GeoLib.same_point D C)) →
  (¬ (GeoLib.same_point E C)) →
  (¬ (GeoLib.same_point E A)) →
  (¬ (GeoLib.same_point F A)) →
  (¬ (GeoLib.same_point F B)) →
  (((GeoLib.para (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B E)) ∧ (GeoLib.para (EuclidGeom.lineOf A D) (EuclidGeom.lineOf C F))) ∨ (∃ (P : Pt), ((GeoLib.coll A D P) ∧ (GeoLib.coll B E P) ∧ (GeoLib.coll C F P)))) →
  (((((EuclidGeom.dlen A F A B) / (EuclidGeom.dlen F B A B)) * ((EuclidGeom.dlen B D B C) / (EuclidGeom.dlen D C B C))) * ((EuclidGeom.dlen C E C A) / (EuclidGeom.dlen E A C A))) = (1 : ℝ))

/-- `ceva_sufficiency` (open theorem statement) -/
def ceva_sufficiency_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  (GeoLib.coll B C D) →
  (GeoLib.coll C A E) →
  (GeoLib.coll A B F) →
  (¬ (GeoLib.same_point D B)) →
  (¬ (GeoLib.same_point D C)) →
  (¬ (GeoLib.same_point E C)) →
  (¬ (GeoLib.same_point E A)) →
  (¬ (GeoLib.same_point F A)) →
  (¬ (GeoLib.same_point F B)) →
  (((((EuclidGeom.dlen A F A B) / (EuclidGeom.dlen F B A B)) * ((EuclidGeom.dlen B D B C) / (EuclidGeom.dlen D C B C))) * ((EuclidGeom.dlen C E C A) / (EuclidGeom.dlen E A C A))) = (1 : ℝ)) →
  (((GeoLib.para (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B E)) ∧ (GeoLib.para (EuclidGeom.lineOf A D) (EuclidGeom.lineOf C F))) ∨ (∃ (P : Pt), ((GeoLib.coll A D P) ∧ (GeoLib.coll B E P) ∧ (GeoLib.coll C F P))))

/-- `chord_collinear_exterior_order` (open theorem statement) -/
def chord_collinear_exterior_order_stmt {Pt : Type} [EuclidGeom Pt] (W : EuclidGeom.Circle Pt) (U : Pt) (V : Pt) (X : Pt) : Prop :=
  (GeoLib.onCircle U W) →
  (GeoLib.onCircle V W) →
  (¬ (GeoLib.same_point U V)) →
  (GeoLib.coll U V X) →
  (GeoLib.outCircle X W) →
  ((GeoLib.between X U V) ∨ (GeoLib.between X V U))

/-- `chord_extension_outside_circle` (open theorem statement) -/
def chord_extension_outside_circle_stmt {Pt : Type} [EuclidGeom Pt] (W : EuclidGeom.Circle Pt) (U : Pt) (V : Pt) (X : Pt) : Prop :=
  (GeoLib.onCircle U W) →
  (GeoLib.onCircle V W) →
  (GeoLib.between U V X) →
  (GeoLib.outCircle X W)

/-- `conga_cop_or_out_ts` (open theorem statement) -/
def conga_cop_or_out_ts_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  (GeoLib.ncoll A B D) →
  (GeoLib.eqangle A B C A B D) →
  ((GeoLib.out B C D) ∨ (GeoLib.ts A B C D))

/-- `conga_os_out` (open theorem statement) -/
def conga_os_out_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  (GeoLib.ncoll A B D) →
  (GeoLib.eqangle A B C A B D) →
  (GeoLib.os A B C D) →
  (GeoLib.out B C D)

/-- `desargues_coaxial_implies_copolar` (open theorem statement) -/
def desargues_coaxial_implies_copolar_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (A1 : Pt) (B1 : Pt) (C1 : Pt) (O : Pt) (P : Pt) (Q : Pt) (R : Pt) : Prop :=
  (A ≠ A1) →
  (B ≠ B1) →
  (GeoLib.ncoll A B C) →
  (GeoLib.ncoll A1 B1 C1) →
  (¬ (GeoLib.same_point A A1)) →
  (¬ (GeoLib.same_point B B1)) →
  (¬ (GeoLib.same_point C C1)) →
  (¬ (GeoLib.para (EuclidGeom.lineOf A A1) (EuclidGeom.lineOf B B1))) →
  (¬ (GeoLib.para (EuclidGeom.lineOf B C) (EuclidGeom.lineOf B1 C1))) →
  (¬ (GeoLib.para (EuclidGeom.lineOf A B) (EuclidGeom.lineOf A1 B1))) →
  (¬ (GeoLib.para (EuclidGeom.lineOf A C) (EuclidGeom.lineOf A1 C1))) →
  (GeoLib.coll A A1 O) →
  (GeoLib.coll B B1 O) →
  (GeoLib.coll B C P) →
  (GeoLib.coll B1 C1 P) →
  (GeoLib.coll A B Q) →
  (GeoLib.coll A1 B1 Q) →
  (GeoLib.coll A C R) →
  (GeoLib.coll A1 C1 R) →
  (GeoLib.coll P Q R) →
  (GeoLib.coll C C1 O)

/-- `equal_altitudes_isosceles` (open theorem statement) -/
def equal_altitudes_isosceles_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  (GeoLib.coll B C D) →
  (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B C)) →
  (GeoLib.coll A C E) →
  (GeoLib.perp (EuclidGeom.lineOf B E) (EuclidGeom.lineOf A C)) →
  (GeoLib.cong A D B E) →
  (GeoLib.cong A C B C)

/-- `equal_medians_isosceles` (open theorem statement) -/
def equal_medians_isosceles_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  (GeoLib.midp D B C) →
  (GeoLib.midp E A C) →
  (GeoLib.cong A D B E) →
  (GeoLib.cong A C B C)

/-- `euler_line` (open theorem statement) -/
def euler_line_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (O : Pt) (G : Pt) (H : Pt) (MA : Pt) (MB : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  (GeoLib.isCircumcenter O A B C) →
  (GeoLib.midp MA B C) →
  (GeoLib.midp MB C A) →
  ((GeoLib.coll A MA G) ∧ (GeoLib.coll B MB G)) →
  ((GeoLib.perp (EuclidGeom.lineOf A H) (EuclidGeom.lineOf B C)) ∧ (GeoLib.perp (EuclidGeom.lineOf B H) (EuclidGeom.lineOf A C))) →
  ((GeoLib.coll O G H) ∧ ((EuclidGeom.segLen G H) = ((EuclidGeom.segLen O G) * (2 : ℝ))))

/-- `incenter_bisector_subtended_angle` (open theorem statement) -/
def incenter_bisector_subtended_angle_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (I : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  ((GeoLib.interior I A B C) ∧ (GeoLib.interior I A C B)) →
  (GeoLib.isAngleBisector (EuclidGeom.lineOf A I) B A C) →
  (((EuclidGeom.angMeasure B I C) * (2 : ℝ)) = ((EuclidGeom.angMeasure B A C) + (180 : ℝ))) →
  ((GeoLib.isAngleBisector (EuclidGeom.lineOf B I) A B C) ∧ (GeoLib.isAngleBisector (EuclidGeom.lineOf C I) A C B))

/-- `isosceles_trapezoid_base_angle_equal` (open theorem statement) -/
def isosceles_trapezoid_base_angle_equal_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) : Prop :=
  (A ≠ B) →
  (A ≠ D) →
  (GeoLib.trapezoid A B C D) →
  (GeoLib.cong A B C D) →
  (GeoLib.eqangle B A D A D C)

/-- `isosceles_trapezoid_diagonals_judgment` (open theorem statement) -/
def isosceles_trapezoid_diagonals_judgment_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) : Prop :=
  (GeoLib.trapezoid A B C D) →
  (GeoLib.cong A C B D) →
  (GeoLib.cong A B C D)

/-- `isosceles_trapezoid_diagonals_property` (open theorem statement) -/
def isosceles_trapezoid_diagonals_property_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) : Prop :=
  (GeoLib.trapezoid A B C D) →
  (GeoLib.cong A B C D) →
  (GeoLib.cong A C B D)

/-- `isosceles_trapezoid_judgment_base_angle` (open theorem statement) -/
def isosceles_trapezoid_judgment_base_angle_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) : Prop :=
  (GeoLib.trapezoid A B C D) →
  (GeoLib.eqangle B A D A D C) →
  (GeoLib.cong A B C D)

/-- `isosceles_trapezoid_other_base_angle_equal` (open theorem statement) -/
def isosceles_trapezoid_other_base_angle_equal_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) : Prop :=
  (A ≠ B) →
  (B ≠ C) →
  (GeoLib.trapezoid A B C D) →
  (GeoLib.cong A B C D) →
  (GeoLib.eqangle A B C B C D)

/-- `law_of_sines_circumradius` (open theorem statement) -/
def law_of_sines_circumradius_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (O : Pt) (W : EuclidGeom.Circle Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  (GeoLib.isCentre O W) →
  (GeoLib.onCircle A W) →
  (GeoLib.onCircle B W) →
  (GeoLib.onCircle C W) →
  ((EuclidGeom.segLen B C) = (((EuclidGeom.segLen O A) * (2 : ℝ)) * (GeoLib.sinDeg (EuclidGeom.angMeasure B A C))))

/-- `menelaus_necessity` (open theorem statement) -/
def menelaus_necessity_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  (GeoLib.coll B C D) →
  (GeoLib.coll C A E) →
  (GeoLib.coll A B F) →
  (¬ (GeoLib.same_point D B)) →
  (¬ (GeoLib.same_point D C)) →
  (¬ (GeoLib.same_point E C)) →
  (¬ (GeoLib.same_point E A)) →
  (¬ (GeoLib.same_point F A)) →
  (¬ (GeoLib.same_point F B)) →
  (GeoLib.coll D E F) →
  (((((EuclidGeom.dlen A F A B) / (EuclidGeom.dlen F B A B)) * ((EuclidGeom.dlen B D B C) / (EuclidGeom.dlen D C B C))) * ((EuclidGeom.dlen C E C A) / (EuclidGeom.dlen E A C A))) = (-(1 : ℝ)))

/-- `menelaus_sufficiency` (open theorem statement) -/
def menelaus_sufficiency_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  (GeoLib.coll B C D) →
  (GeoLib.coll C A E) →
  (GeoLib.coll A B F) →
  (¬ (GeoLib.same_point D B)) →
  (¬ (GeoLib.same_point D C)) →
  (¬ (GeoLib.same_point E C)) →
  (¬ (GeoLib.same_point E A)) →
  (¬ (GeoLib.same_point F A)) →
  (¬ (GeoLib.same_point F B)) →
  (((((EuclidGeom.dlen A F A B) / (EuclidGeom.dlen F B A B)) * ((EuclidGeom.dlen B D B C) / (EuclidGeom.dlen D C B C))) * ((EuclidGeom.dlen C E C A) / (EuclidGeom.dlen E A C A))) = (-(1 : ℝ))) →
  (GeoLib.coll D E F)

/-- `miquel_circumcircle_collinear` (open theorem statement) -/
def miquel_circumcircle_collinear_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (X : Pt) (Y : Pt) (Z : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (W3 : EuclidGeom.Circle Pt) (W : EuclidGeom.Circle Pt) (M : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  (GeoLib.coll B C X) →
  (GeoLib.coll C A Y) →
  (GeoLib.coll A B Z) →
  ((GeoLib.ncoll A Y Z) ∧ (GeoLib.ncoll B Z X) ∧ (GeoLib.ncoll C X Y)) →
  (GeoLib.circumcircleOf W1 A Y Z) →
  (GeoLib.circumcircleOf W2 B Z X) →
  (GeoLib.circumcircleOf W3 C X Y) →
  (GeoLib.circumcircleOf W A B C) →
  ((GeoLib.onCircle M W1) ∧ (GeoLib.onCircle M W2) ∧ (GeoLib.onCircle M W3) ∧ (¬ (GeoLib.same_point M Z))) →
  (GeoLib.onCircle M W) →
  (GeoLib.coll X Y Z)

/-- `miquel_collinear_circumcircle` (open theorem statement) -/
def miquel_collinear_circumcircle_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (X : Pt) (Y : Pt) (Z : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (W3 : EuclidGeom.Circle Pt) (W : EuclidGeom.Circle Pt) (M : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  (GeoLib.coll B C X) →
  (GeoLib.coll C A Y) →
  (GeoLib.coll A B Z) →
  ((GeoLib.ncoll A Y Z) ∧ (GeoLib.ncoll B Z X) ∧ (GeoLib.ncoll C X Y)) →
  (GeoLib.circumcircleOf W1 A Y Z) →
  (GeoLib.circumcircleOf W2 B Z X) →
  (GeoLib.circumcircleOf W3 C X Y) →
  (GeoLib.circumcircleOf W A B C) →
  ((GeoLib.onCircle M W1) ∧ (GeoLib.onCircle M W2) ∧ (GeoLib.onCircle M W3) ∧ (¬ (GeoLib.same_point M Z))) →
  (GeoLib.coll X Y Z) →
  (GeoLib.onCircle M W)

/-- `miquel_theorem` (open theorem statement) -/
def miquel_theorem_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (X : Pt) (Y : Pt) (Z : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (W3 : EuclidGeom.Circle Pt) (M : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  (GeoLib.coll B C X) →
  (GeoLib.coll C A Y) →
  (GeoLib.coll A B Z) →
  ((GeoLib.ncoll A Y Z) ∧ (GeoLib.ncoll B Z X) ∧ (GeoLib.ncoll C X Y)) →
  (GeoLib.circumcircleOf W1 A Y Z) →
  (GeoLib.circumcircleOf W2 B Z X) →
  (GeoLib.circumcircleOf W3 C X Y) →
  ((GeoLib.onCircle M W1) ∧ (GeoLib.onCircle M W2) ∧ (¬ (GeoLib.same_point M Z))) →
  (GeoLib.onCircle M W3)

/-- `nine_point_bisects_orthocenter_chord` (open theorem statement) -/
def nine_point_bisects_orthocenter_chord_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (MA : Pt) (MB : Pt) (MC : Pt) (H : Pt) (P : Pt) (Q : Pt) (W : EuclidGeom.Circle Pt) (WN : EuclidGeom.Circle Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  ((GeoLib.midp MA B C) ∧ (GeoLib.midp MB C A) ∧ (GeoLib.midp MC A B)) →
  ((GeoLib.perp (EuclidGeom.lineOf A H) (EuclidGeom.lineOf B C)) ∧ (GeoLib.perp (EuclidGeom.lineOf B H) (EuclidGeom.lineOf A C))) →
  (GeoLib.circumcircleOf W A B C) →
  (GeoLib.circumcircleOf WN MA MB MC) →
  (GeoLib.onCircle P W) →
  (GeoLib.midp Q H P) →
  (GeoLib.onCircle Q WN)

/-- `nine_point_center_midpoint` (open theorem statement) -/
def nine_point_center_midpoint_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (MA : Pt) (MB : Pt) (MC : Pt) (O : Pt) (H : Pt) (N : Pt) (W : EuclidGeom.Circle Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  ((GeoLib.midp MA B C) ∧ (GeoLib.midp MB C A) ∧ (GeoLib.midp MC A B)) →
  (GeoLib.isCircumcenter O A B C) →
  ((GeoLib.perp (EuclidGeom.lineOf A H) (EuclidGeom.lineOf B C)) ∧ (GeoLib.perp (EuclidGeom.lineOf B H) (EuclidGeom.lineOf A C))) →
  (GeoLib.circumcircleOf W MA MB MC) →
  (GeoLib.isCentre N W) →
  (GeoLib.midp N O H)

/-- `nine_point_circle` (open theorem statement) -/
def nine_point_circle_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (MA : Pt) (MB : Pt) (MC : Pt) (HA : Pt) (HB : Pt) (HC : Pt) (H : Pt) (EA : Pt) (EB : Pt) (EC : Pt) (W : EuclidGeom.Circle Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  ((GeoLib.midp MA B C) ∧ (GeoLib.midp MB C A) ∧ (GeoLib.midp MC A B)) →
  ((GeoLib.coll B C HA) ∧ (GeoLib.perp (EuclidGeom.lineOf A HA) (EuclidGeom.lineOf B C))) →
  ((GeoLib.coll C A HB) ∧ (GeoLib.perp (EuclidGeom.lineOf B HB) (EuclidGeom.lineOf A C))) →
  ((GeoLib.coll A B HC) ∧ (GeoLib.perp (EuclidGeom.lineOf C HC) (EuclidGeom.lineOf A B))) →
  ((GeoLib.coll A HA H) ∧ (GeoLib.coll B HB H)) →
  ((GeoLib.midp EA A H) ∧ (GeoLib.midp EB B H) ∧ (GeoLib.midp EC C H)) →
  (GeoLib.circumcircleOf W MA MB MC) →
  ((GeoLib.onCircle HA W) ∧ (GeoLib.onCircle HB W) ∧ (GeoLib.onCircle HC W) ∧ (GeoLib.onCircle EA W) ∧ (GeoLib.onCircle EB W) ∧ (GeoLib.onCircle EC W))

/-- `nine_point_radius_half` (open theorem statement) -/
def nine_point_radius_half_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (MA : Pt) (MB : Pt) (MC : Pt) (O : Pt) (N : Pt) (W : EuclidGeom.Circle Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  ((GeoLib.midp MA B C) ∧ (GeoLib.midp MB C A) ∧ (GeoLib.midp MC A B)) →
  (GeoLib.isCircumcenter O A B C) →
  (GeoLib.circumcircleOf W MA MB MC) →
  (GeoLib.isCentre N W) →
  (((EuclidGeom.segLen N MA) * (2 : ℝ)) = (EuclidGeom.segLen O A))

/-- `pappus_theorem` (open theorem statement) -/
def pappus_theorem_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (A' : Pt) (B' : Pt) (C' : Pt) (l : EuclidGeom.Line Pt) (l' : EuclidGeom.Line Pt) (P : Pt) (Q : Pt) (R : Pt) : Prop :=
  ((GeoLib.onLine A l) ∧ (GeoLib.onLine B l) ∧ (GeoLib.onLine C l)) →
  ((GeoLib.onLine A' l') ∧ (GeoLib.onLine B' l') ∧ (GeoLib.onLine C' l')) →
  ((¬ (GeoLib.same_point A B')) ∨ (¬ (GeoLib.same_point A' B)) ∨ (¬ (GeoLib.same_point A C')) ∨ (¬ (GeoLib.same_point A' C)) ∨ (¬ (GeoLib.same_point B C')) ∨ (¬ (GeoLib.same_point B' C))) →
  ((GeoLib.coll A B' P) ∧ (GeoLib.coll A' B P)) →
  ((GeoLib.coll A C' Q) ∧ (GeoLib.coll A' C Q)) →
  ((GeoLib.coll B C' R) ∧ (GeoLib.coll B' C R)) →
  (GeoLib.coll P Q R)

/-- `parallel_bases_triangle_area_ratio` (open theorem statement) -/
def parallel_bases_triangle_area_ratio_stmt {Pt : Type} [EuclidGeom Pt] (P : Pt) (Q : Pt) (R : Pt) (S : Pt) (T : Pt) (U : Pt) : Prop :=
  (S ≠ T) →
  (GeoLib.coll P Q S) →
  (GeoLib.coll P Q T) →
  (GeoLib.para_strict (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf R U)) →
  (((EuclidGeom.triArea P Q R) / (EuclidGeom.triArea S T U)) = ((EuclidGeom.segLen P Q) / (EuclidGeom.segLen S T)))

/-- `parallel_parallelogram_area_ratio` (open theorem statement) -/
def parallel_parallelogram_area_ratio_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt) (G : Pt) (H : Pt) : Prop :=
  (E ≠ F) →
  (GeoLib.parallelogram A B C D) →
  (GeoLib.parallelogram E F G H) →
  (GeoLib.coll A B E) →
  (GeoLib.coll A B F) →
  (GeoLib.coll C D G) →
  (((EuclidGeom.quadArea A B C D) / (EuclidGeom.quadArea E F G H)) = ((EuclidGeom.segLen A B) / (EuclidGeom.segLen E F)))

/-- `pascal_mystic_hexagon` (open theorem statement) -/
def pascal_mystic_hexagon_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt) (P : Pt) (Q : Pt) (R : Pt) (W : EuclidGeom.Circle Pt) : Prop :=
  (GeoLib.onCircle A W) →
  (GeoLib.onCircle B W) →
  (GeoLib.onCircle C W) →
  (GeoLib.onCircle D W) →
  (GeoLib.onCircle E W) →
  (GeoLib.onCircle F W) →
  (¬ (GeoLib.same_point A B)) →
  (¬ (GeoLib.same_point B C)) →
  (¬ (GeoLib.same_point C D)) →
  (¬ (GeoLib.same_point D E)) →
  (¬ (GeoLib.same_point E F)) →
  (¬ (GeoLib.same_point F A)) →
  ((¬ (GeoLib.same_point A D)) ∨ (¬ (GeoLib.same_point B E)) ∨ (¬ (GeoLib.same_point C F))) →
  (GeoLib.coll P A B) →
  (GeoLib.coll P D E) →
  (GeoLib.coll Q B C) →
  (GeoLib.coll Q E F) →
  (GeoLib.coll R C D) →
  (GeoLib.coll R F A) →
  (GeoLib.coll P Q R)

/-- `power_of_point_directed_secants` (open theorem statement) -/
def power_of_point_directed_secants_stmt {Pt : Type} [EuclidGeom Pt] (P : Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (O : Pt) (W : EuclidGeom.Circle Pt) : Prop :=
  (GeoLib.isCentre O W) →
  (GeoLib.onCircle A W) →
  (GeoLib.onCircle B W) →
  (GeoLib.onCircle C W) →
  (GeoLib.onCircle D W) →
  (GeoLib.coll P A B) →
  (GeoLib.coll P C D) →
  (((EuclidGeom.dlen P A A B) * (EuclidGeom.dlen P B A B)) = ((EuclidGeom.dlen P C C D) * (EuclidGeom.dlen P D C D)))

/-- `power_of_point_directed_sign_inside` (open theorem statement) -/
def power_of_point_directed_sign_inside_stmt {Pt : Type} [EuclidGeom Pt] (P : Pt) (A : Pt) (B : Pt) (O : Pt) (W : EuclidGeom.Circle Pt) : Prop :=
  (GeoLib.isCentre O W) →
  (GeoLib.inCircle P W) →
  (GeoLib.onCircle A W) →
  (GeoLib.onCircle B W) →
  (GeoLib.coll P A B) →
  (GeoLib.gt (0 : ℝ) ((EuclidGeom.dlen P A A B) * (EuclidGeom.dlen P B A B)))

/-- `power_of_point_directed_sign_on` (open theorem statement) -/
def power_of_point_directed_sign_on_stmt {Pt : Type} [EuclidGeom Pt] (P : Pt) (A : Pt) (B : Pt) (O : Pt) (W : EuclidGeom.Circle Pt) : Prop :=
  (GeoLib.isCentre O W) →
  (GeoLib.onCircle P W) →
  (GeoLib.onCircle A W) →
  (GeoLib.onCircle B W) →
  (GeoLib.coll P A B) →
  (((EuclidGeom.dlen P A A B) * (EuclidGeom.dlen P B A B)) = (0 : ℝ))

/-- `power_of_point_directed_sign_outside` (open theorem statement) -/
def power_of_point_directed_sign_outside_stmt {Pt : Type} [EuclidGeom Pt] (P : Pt) (A : Pt) (B : Pt) (O : Pt) (W : EuclidGeom.Circle Pt) : Prop :=
  (GeoLib.isCentre O W) →
  (GeoLib.outCircle P W) →
  (GeoLib.onCircle A W) →
  (GeoLib.onCircle B W) →
  (GeoLib.coll P A B) →
  (GeoLib.gt ((EuclidGeom.dlen P A A B) * (EuclidGeom.dlen P B A B)) (0 : ℝ))

/-- `power_of_point_secants_unsigned` (open theorem statement) -/
def power_of_point_secants_unsigned_stmt {Pt : Type} [EuclidGeom Pt] (P : Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (O : Pt) (W : EuclidGeom.Circle Pt) : Prop :=
  (GeoLib.isCentre O W) →
  (GeoLib.onCircle A W) →
  (GeoLib.onCircle B W) →
  (GeoLib.onCircle C W) →
  (GeoLib.onCircle D W) →
  (¬ (GeoLib.same_point A B)) →
  (¬ (GeoLib.same_point C D)) →
  (GeoLib.coll P A B) →
  (GeoLib.coll P C D) →
  (((EuclidGeom.segLen P A) * (EuclidGeom.segLen P B)) = ((EuclidGeom.segLen P C) * (EuclidGeom.segLen P D)))

/-- `ptolemy_theorem` (open theorem statement) -/
def ptolemy_theorem_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (W : EuclidGeom.Circle Pt) : Prop :=
  (GeoLib.onCircle A W) →
  (GeoLib.onCircle B W) →
  (GeoLib.onCircle C W) →
  (GeoLib.onCircle D W) →
  (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))) →
  (((EuclidGeom.segLen A C) * (EuclidGeom.segLen B D)) = (((EuclidGeom.segLen A B) * (EuclidGeom.segLen C D)) + ((EuclidGeom.segLen B C) * (EuclidGeom.segLen D A))))

/-- `reflections_in_intersecting_lines` (open theorem statement) -/
def reflections_in_intersecting_lines_stmt {Pt : Type} [EuclidGeom Pt] (P : Pt) (A : Pt) (B : Pt) (K : EuclidGeom.Line Pt) (M : EuclidGeom.Line Pt) (FK : EuclidGeom.Transform Pt) (FM : EuclidGeom.Transform Pt) (U : EuclidGeom.Transform Pt) (A2 : Pt) : Prop :=
  (A2 ≠ P) →
  (GeoLib.ncoll A P B) →
  (GeoLib.onLine P K) →
  (GeoLib.onLine A K) →
  (GeoLib.onLine P M) →
  (GeoLib.onLine B M) →
  (GeoLib.reflectionTransform FK K) →
  (GeoLib.reflectionTransform FM M) →
  (GeoLib.compositionOf U FM FK) →
  (GeoLib.pointImage A2 U A) →
  (GeoLib.ge (90 : ℝ) (EuclidGeom.angMeasure A P B)) →
  ((GeoLib.rotationAbout U P) ∧ ((EuclidGeom.angMeasure A P A2) = ((EuclidGeom.angMeasure A P B) * (2 : ℝ))))

/-- `reflections_in_parallel_lines` (open theorem statement) -/
def reflections_in_parallel_lines_stmt {Pt : Type} [EuclidGeom Pt] (K : EuclidGeom.Line Pt) (M : EuclidGeom.Line Pt) (FK : EuclidGeom.Transform Pt) (FM : EuclidGeom.Transform Pt) (U : EuclidGeom.Transform Pt) (P : Pt) (A : Pt) (A2 : Pt) : Prop :=
  (A ≠ A2) →
  (GeoLib.para_strict K M) →
  (GeoLib.reflectionTransform FK K) →
  (GeoLib.reflectionTransform FM M) →
  (GeoLib.compositionOf U FM FK) →
  (GeoLib.onLine P K) →
  (GeoLib.pointImage A2 U A) →
  ((GeoLib.translationTransform U) ∧ (GeoLib.perp (EuclidGeom.lineOf A A2) K) ∧ (GeoLib.perp (EuclidGeom.lineOf A A2) M) ∧ ((EuclidGeom.segLen A A2) = ((EuclidGeom.ptLineDist P M) * (2 : ℝ))))

/-- `simson_line` (open theorem statement) -/
def simson_line_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt) (D : Pt) (E : Pt) (F : Pt) (W : EuclidGeom.Circle Pt) : Prop :=
  (GeoLib.onCircle A W) →
  (GeoLib.onCircle B W) →
  (GeoLib.onCircle C W) →
  (GeoLib.onCircle P W) →
  (¬ (GeoLib.same_point A B)) →
  (¬ (GeoLib.same_point B C)) →
  (¬ (GeoLib.same_point C A)) →
  (¬ (GeoLib.same_point P A)) →
  (¬ (GeoLib.same_point P B)) →
  (¬ (GeoLib.same_point P C)) →
  (GeoLib.coll D B C) →
  (GeoLib.perp (EuclidGeom.lineOf D P) (EuclidGeom.lineOf B C)) →
  (GeoLib.coll E C A) →
  (GeoLib.perp (EuclidGeom.lineOf E P) (EuclidGeom.lineOf A C)) →
  (GeoLib.coll F A B) →
  (GeoLib.perp (EuclidGeom.lineOf F P) (EuclidGeom.lineOf A B)) →
  (GeoLib.coll D E F)

/-- `steiner_lehmus_theorem` (open theorem statement) -/
def steiner_lehmus_theorem_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  (GeoLib.between B D C) →
  (GeoLib.isAngleBisector (EuclidGeom.lineOf A D) B A C) →
  (GeoLib.between A E C) →
  (GeoLib.isAngleBisector (EuclidGeom.lineOf B E) A B C) →
  (GeoLib.cong A D B E) →
  (GeoLib.cong A C B C)

/-- `trapezoid_midsegment` (open theorem statement) -/
def trapezoid_midsegment_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (M : Pt) (N : Pt) : Prop :=
  (A ≠ D) →
  (B ≠ C) →
  (M ≠ N) →
  (GeoLib.trapezoid A B C D) →
  (GeoLib.midp M A B) →
  (GeoLib.midp N C D) →
  ((GeoLib.para_strict (EuclidGeom.lineOf M N) (EuclidGeom.lineOf B C)) ∧ (GeoLib.para_strict (EuclidGeom.lineOf M N) (EuclidGeom.lineOf A D)) ∧ ((EuclidGeom.segLen M N) = (((EuclidGeom.segLen A D) + (EuclidGeom.segLen B C)) / (2 : ℝ))))

/-- `triangle_area_inradius` (open theorem statement) -/
def triangle_area_inradius_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (I : Pt) (D : Pt) : Prop :=
  (GeoLib.ncoll A B C) →
  ((EuclidGeom.ptLineDist I (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist I (EuclidGeom.lineOf B C))) →
  ((EuclidGeom.ptLineDist I (EuclidGeom.lineOf B C)) = (EuclidGeom.ptLineDist I (EuclidGeom.lineOf C A))) →
  (GeoLib.interior I B A C) →
  (GeoLib.interior I A B C) →
  (GeoLib.coll B C D) →
  (GeoLib.perp (EuclidGeom.lineOf D I) (EuclidGeom.lineOf B C)) →
  (((EuclidGeom.triArea A B C) * (2 : ℝ)) = ((((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) + (EuclidGeom.segLen C A)) * (EuclidGeom.segLen I D)))

/-- `ts_conga_parallel` (open theorem statement) -/
def ts_conga_parallel_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) : Prop :=
  (GeoLib.ts A C B D) →
  (GeoLib.eqangle B A C A C D) →
  (GeoLib.para (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D))

/-- `van_schooten_theorem` (open theorem statement) -/
def van_schooten_theorem_stmt {Pt : Type} [EuclidGeom Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt) (W : EuclidGeom.Circle Pt) : Prop :=
  (GeoLib.onCircle A W) →
  (GeoLib.onCircle B W) →
  (GeoLib.onCircle C W) →
  (GeoLib.onCircle P W) →
  (GeoLib.cong A B B C) →
  (GeoLib.cong B C A C) →
  (GeoLib.ncoll A B C) →
  (¬ (GeoLib.sameSide_inclusive A P (EuclidGeom.lineOf B C))) →
  ((EuclidGeom.segLen P A) = ((EuclidGeom.segLen P B) + (EuclidGeom.segLen P C)))

end GeoLib.OpenProblems
