import GeoLib.Mathlib.Bridge
import GeoLib.Mathlib.OrderUnproved
import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.Convex.Side

/-!
# GeoLib.Mathlib.PredicateBridge — Pure Native Mathlib4 Predicate & Carrier Equivalences

Provides deterministic `iff` / `eq` rewrite lemmas translating `GeoLib.*` predicates and
`EuclidGeom.*` functions specialized to `E2 := EuclideanSpace ℝ (Fin 2)` into
100% pure native Mathlib4 expressions (containing zero `GeoLib.*` or `GeoLib.Model.R2.*`
identifiers).
-/

namespace GeoLib.Mathlib

open GeoLib GeoLib.Model.R2
open scoped RealInnerProductSpace

-- ── 1. Carrier Conversions (`Sphere ↔ CircleR2`, `AffineSubspace ↔ LineR2`) ────

noncomputable def sphereToCircleR2 (W : EuclideanGeometry.Sphere E2) (hW : 0 < W.radius) :
    CircleR2 :=
  ⟨eucToR2 W.center, W.radius, hW⟩

lemma sphereToCircleR2_center (W : EuclideanGeometry.Sphere E2) (hW : 0 < W.radius) :
    (sphereToCircleR2 W hW).center = eucToR2 W.center := rfl

lemma sphereToCircleR2_radius (W : EuclideanGeometry.Sphere E2) (hW : 0 < W.radius) :
    (sphereToCircleR2 W hW).radius = W.radius := rfl

-- ── 2. Point, Order, Metric & Circle Predicates ──────────────────────────────

lemma same_point_iff_eq (A B : E2) :
    GeoLib.same_point A B ↔ A = B := Iff.rfl

lemma ncoll_iff_not_collinear (A B C : E2) :
    GeoLib.ncoll A B C ↔ ¬ Collinear ℝ ({A, B, C} : Set E2) :=
  not_congr (coll_iff_collinear A B C)

lemma gt_iff_gt (x y : ℝ) : GeoLib.gt x y ↔ x > y := Iff.rfl
lemma ge_iff_ge (x y : ℝ) : GeoLib.ge x y ↔ x ≥ y := Iff.rfl

lemma cong_iff_dist (A B C D : E2) :
    GeoLib.cong A B C D ↔ dist A B = dist C D := by
  simp only [GeoLib.cong, segLen_eq_dist]

lemma eqratio_iff_dist (A B C D E F G H : E2) :
    GeoLib.eqratio A B C D E F G H ↔
      dist A B * dist G H = dist C D * dist E F := by
  simp only [GeoLib.eqratio, segLen_eq_dist]

lemma onCircle_sphere_iff (A : E2) (W : EuclideanGeometry.Sphere E2) (hW : 0 < W.radius) :
    GeoLib.onCircle A (sphereToCircleR2 W hW : GeoLib.EuclidGeom.Circle E2) ↔ A ∈ W := by
  change onCircleR2 (eucToR2 A) (sphereToCircleR2 W hW) ↔ dist A W.center = W.radius
  rw [onCircleR2, sphereToCircleR2_center, sphereToCircleR2_radius, dist_eq_distR2]

lemma inCircle_sphere_iff (A : E2) (W : EuclideanGeometry.Sphere E2) (hW : 0 < W.radius) :
    GeoLib.inCircle A (sphereToCircleR2 W hW : GeoLib.EuclidGeom.Circle E2) ↔
      dist A W.center < W.radius := by
  change inCircleR2 (eucToR2 A) (sphereToCircleR2 W hW) ↔ dist A W.center < W.radius
  rw [inCircleR2, sphereToCircleR2_center, sphereToCircleR2_radius, dist_eq_distR2]

lemma outCircle_sphere_iff (A : E2) (W : EuclideanGeometry.Sphere E2) (hW : 0 < W.radius) :
    GeoLib.outCircle A (sphereToCircleR2 W hW : GeoLib.EuclidGeom.Circle E2) ↔
      W.radius < dist A W.center := by
  change outCircleR2 (eucToR2 A) (sphereToCircleR2 W hW) ↔ W.radius < dist A W.center
  rw [outCircleR2, sphereToCircleR2_center, sphereToCircleR2_radius, dist_eq_distR2]

lemma isCentre_sphere_iff (O : E2) (W : EuclideanGeometry.Sphere E2) (hW : 0 < W.radius) :
    GeoLib.isCentre O (sphereToCircleR2 W hW : GeoLib.EuclidGeom.Circle E2) ↔ O = W.center := by
  change eucToR2 O = (sphereToCircleR2 W hW).center ↔ O = W.center
  rw [sphereToCircleR2_center, eucToR2_eq_iff]

lemma sameCircle_sphere_iff (W1 W2 : EuclideanGeometry.Sphere E2)
    (hW1 : 0 < W1.radius) (hW2 : 0 < W2.radius) :
    @GeoLib.sameCircle E2 _ (sphereToCircleR2 W1 hW1) (sphereToCircleR2 W2 hW2) ↔ W1 = W2 := by
  change sphereToCircleR2 W1 hW1 = sphereToCircleR2 W2 hW2 ↔ W1 = W2
  constructor
  · intro h
    ext1
    · exact eucToR2_injective (congrArg CircleR2.center h)
    · exact congrArg CircleR2.radius h
  · rintro rfl; rfl

lemma congCircle_sphere_iff (W1 W2 : EuclideanGeometry.Sphere E2)
    (hW1 : 0 < W1.radius) (hW2 : 0 < W2.radius) :
    @GeoLib.congCircle E2 _ (sphereToCircleR2 W1 hW1) (sphereToCircleR2 W2 hW2) ↔
      W1.radius = W2.radius :=
  Iff.rfl

lemma midp_iff_midpoint (M A B : E2) :
    GeoLib.midp M A B ↔ M = midpoint ℝ A B := by
  change midpR2 (eucToR2 M) (eucToR2 A) (eucToR2 B) ↔ M = midpoint ℝ A B
  rw [midpR2, midpt]
  constructor
  · intro h
    ext i; fin_cases i
    · have := congrArg Prod.fst h
      simp [eucToR2, midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply] at this ⊢
      linarith
    · have := congrArg Prod.snd h
      simp [eucToR2, midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply] at this ⊢
      linarith
  · rintro rfl
    ext <;> simp [eucToR2, midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply] <;> ring

lemma out_iff_sameRay (A B C : E2) :
    GeoLib.out A B C ↔ B ≠ A ∧ C ≠ A ∧ SameRay ℝ (B -ᵥ A) (C -ᵥ A) := by
  change outR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) ↔
    B ≠ A ∧ C ≠ A ∧ SameRay ℝ (B -ᵥ A) (C -ᵥ A)
  unfold outR2
  have hne1 : eucToR2 A ≠ eucToR2 B ↔ B ≠ A := eucToR2_eq_iff.not.trans ne_comm
  have hne2 : eucToR2 A ≠ eucToR2 C ↔ C ≠ A := eucToR2_eq_iff.not.trans ne_comm
  rw [hne1, hne2]
  constructor
  · rintro ⟨hBA, hCA, t, ht, hvec⟩
    refine ⟨hBA, hCA, ?_⟩
    have heq : C -ᵥ A = t • (B -ᵥ A) := by
      ext i; fin_cases i
      · have h0 := congrArg Prod.fst hvec
        simp only [vsub, vsmul, eucToR2] at h0
        simpa [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using h0
      · have h1 := congrArg Prod.snd hvec
        simp only [vsub, vsmul, eucToR2] at h1
        simpa [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using h1
    rw [heq]
    exact SameRay.sameRay_pos_smul_right (B -ᵥ A) ht
  · rintro ⟨hBA, hCA, hsr⟩
    refine ⟨hBA, hCA, ?_⟩
    have hB0 : B -ᵥ A ≠ 0 := vsub_ne_zero.mpr hBA
    have hnorm := sameRay_iff_norm_smul_eq.mp hsr
    have hnB : 0 < ‖B -ᵥ A‖ := norm_pos_iff.mpr hB0
    have hnC : 0 < ‖C -ᵥ A‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hCA)
    refine ⟨‖C -ᵥ A‖ / ‖B -ᵥ A‖, div_pos hnC hnB, ?_⟩
    have heq : C -ᵥ A = (‖C -ᵥ A‖ / ‖B -ᵥ A‖) • (B -ᵥ A) := by
      have h1 := congrArg (fun v : E2 => ‖B -ᵥ A‖⁻¹ • v) hnorm
      simp only [smul_smul, inv_mul_cancel₀ hnB.ne', one_smul] at h1
      simpa [div_eq_inv_mul, mul_comm] using h1
    ext
    · have h0 := congrArg (fun v : E2 => v 0) heq
      simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0
      simp only [vsub, vsmul, eucToR2]
      exact h0
    · have h1 := congrArg (fun v : E2 => v 1) heq
      simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h1
      simp only [vsub, vsmul, eucToR2]
      exact h1

lemma ccw_iff_det (A B C : E2) :
    GeoLib.ccw A B C ↔
      0 < (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) :=
  Iff.rfl

lemma triArea_eq_det (A B C : E2) :
    GeoLib.EuclidGeom.triArea A B C =
      |(B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)| / 2 :=
  rfl

lemma quadArea_eq_det (A B C D : E2) :
    GeoLib.EuclidGeom.quadArea A B C D =
      |((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) +
       ((C 0 - A 0) * (D 1 - A 1) - (C 1 - A 1) * (D 0 - A 0))| / 2 :=
  rfl

lemma eqangle_iff_angle (A B C D E F : E2) :
    GeoLib.eqangle A B C D E F ↔
      A ≠ B ∧ B ≠ C ∧ D ≠ E ∧ E ≠ F ∧
        EuclideanGeometry.angle A B C = EuclideanGeometry.angle D E F := by
  unfold GeoLib.eqangle
  constructor
  · rintro ⟨hAB, hBC, hDE, hEF, h⟩
    refine ⟨hAB, hBC, hDE, hEF, ?_⟩
    rw [angMeasure_eq_angle_deg hAB hBC.symm, angMeasure_eq_angle_deg hDE hEF.symm] at h
    have h180 : (180 : ℝ) / Real.pi ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
    have h' : EuclideanGeometry.angle A B C * (180 / Real.pi) =
        EuclideanGeometry.angle D E F * (180 / Real.pi) := by
      linarith
    exact mul_right_cancel₀ h180 h'
  · rintro ⟨hAB, hBC, hDE, hEF, h⟩
    refine ⟨hAB, hBC, hDE, hEF, ?_⟩
    rw [angMeasure_eq_angle_deg hAB hBC.symm, angMeasure_eq_angle_deg hDE hEF.symm, h]

lemma sinDeg_eq_sin (d : ℝ) :
    GeoLib.sinDeg d = Real.sin (d * Real.pi / 180) := rfl

lemma cosDeg_eq_cos (d : ℝ) :
    GeoLib.cosDeg d = Real.cos (d * Real.pi / 180) := rfl

lemma sinDeg_angMeasure_eq {A B C : E2} (hAB : A ≠ B) (hCB : C ≠ B) :
    GeoLib.sinDeg (GeoLib.EuclidGeom.angMeasure A B C) =
      Real.sin (EuclideanGeometry.angle A B C) := by
  rw [angMeasure_eq_angle_deg hAB hCB, sinDeg_eq_sin]
  congr 1
  field_simp [Real.pi_ne_zero]

lemma cosDeg_angMeasure_eq {A B C : E2} (hAB : A ≠ B) (hCB : C ≠ B) :
    GeoLib.cosDeg (GeoLib.EuclidGeom.angMeasure A B C) =
      Real.cos (EuclideanGeometry.angle A B C) := by
  rw [angMeasure_eq_angle_deg hAB hCB, cosDeg_eq_cos]
  congr 1
  field_simp [Real.pi_ne_zero]

lemma sinDeg_mul_180_div_pi (x : ℝ) :
    GeoLib.sinDeg (x * (180 / Real.pi)) = Real.sin x := by
  rw [sinDeg_eq_sin]; congr 1; field_simp [Real.pi_ne_zero]

lemma cosDeg_mul_180_div_pi (x : ℝ) :
    GeoLib.cosDeg (x * (180 / Real.pi)) = Real.cos x := by
  rw [cosDeg_eq_cos]; congr 1; field_simp [Real.pi_ne_zero]

lemma collinear_12 (A B : EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ ({A, B} : Set (EuclideanSpace ℝ (Fin 2))) :=
  collinear_pair ℝ A B

lemma collinear_112 (A B : EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ ({A, A, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
  simpa using collinear_pair ℝ A B

lemma collinear_121 (A B : EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ ({A, B, A} : Set (EuclideanSpace ℝ (Fin 2))) := by
  simpa [Set.insert_comm] using collinear_pair ℝ B A

lemma collinear_122 (A B : EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ ({A, B, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
  simpa [Set.insert_comm] using collinear_pair ℝ A B

lemma not_sbtw_self_left (A B : EuclideanSpace ℝ (Fin 2)) : ¬ Sbtw ℝ A A B :=
  fun h => h.left_ne rfl

lemma not_sbtw_self_right (A B : EuclideanSpace ℝ (Fin 2)) : ¬ Sbtw ℝ A B B :=
  fun h => h.right_ne rfl

lemma not_sbtw_self_ends (A B : EuclideanSpace ℝ (Fin 2)) : ¬ Sbtw ℝ A B A :=
  fun h => h.left_ne_right rfl

lemma onRay_rayOf_iff (X A P : E2) :
    GeoLib.onRay X (GeoLib.EuclidGeom.rayOf A P) ↔
      A ≠ P ∧ SameRay ℝ (X -ᵥ A) (P -ᵥ A) := by
  change onRayR2 (eucToR2 X) (rayOfR2 (eucToR2 A) (eucToR2 P)) ↔
    A ≠ P ∧ SameRay ℝ (X -ᵥ A) (P -ᵥ A)
  by_cases hAP : A = P
  · subst hAP; simp [rayOfR2, onRayR2]
  · have hAP' : eucToR2 A ≠ eucToR2 P := eucToR2_eq_iff.not.mpr hAP
    unfold onRayR2 rayOfR2
    rw [dif_neg hAP']
    dsimp only
    constructor
    · rintro ⟨t, ht, hX⟩
      refine ⟨hAP, ?_⟩
      have heq : X -ᵥ A = (t / dist A P) • (P -ᵥ A) := by
        rw [dist_eq_distR2]
        ext i
        fin_cases i
        · have h0 := congrArg Prod.fst hX
          simp only [eucToR2] at h0 ⊢
          change X 0 - A 0 = t / distR2 (A 0, A 1) (P 0, P 1) * (P 0 - A 0)
          rw [h0]; ring
        · have h1 := congrArg Prod.snd hX
          simp only [eucToR2] at h1 ⊢
          change X 1 - A 1 = t / distR2 (A 0, A 1) (P 0, P 1) * (P 1 - A 1)
          rw [h1]; ring
      rw [heq]
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp
      · exact SameRay.sameRay_pos_smul_left (P -ᵥ A) (div_pos ht_pos (dist_pos.mpr hAP))
    · rintro ⟨_, hsr⟩
      by_cases hXA : X = A
      · subst hXA; refine ⟨0, le_rfl, by ext <;> simp [eucToR2]⟩
      · have hX0 : X -ᵥ A ≠ 0 := _root_.vsub_ne_zero.mpr hXA
        have hP0 : P -ᵥ A ≠ 0 := _root_.vsub_ne_zero.mpr (Ne.symm hAP)
        have hnorm := sameRay_iff_norm_smul_eq.mp hsr
        have hnX : 0 < ‖X -ᵥ A‖ := norm_pos_iff.mpr hX0
        have hnP : 0 < ‖P -ᵥ A‖ := norm_pos_iff.mpr hP0
        refine ⟨‖X -ᵥ A‖, hnX.le, ?_⟩
        have heq : X -ᵥ A = (‖X -ᵥ A‖ / dist A P) • (P -ᵥ A) := by
          have h1 := congrArg (fun v : E2 => ‖P -ᵥ A‖⁻¹ • v) hnorm
          simp only [smul_smul, inv_mul_cancel₀ hnP.ne', one_smul] at h1
          rw [dist_comm, dist_eq_norm, vsub_eq_sub] at *
          simpa [div_eq_inv_mul, mul_comm] using h1.symm
        rw [dist_eq_distR2] at heq
        ext
        · have h0 := congrArg (fun v : E2 => v 0) heq
          simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0
          simp only [eucToR2] at h0 ⊢
          linarith [show ‖X -ᵥ A‖ * ((P 0 - A 0) / distR2 (A 0, A 1) (P 0, P 1)) =
            ‖X - A‖ / distR2 (A 0, A 1) (P 0, P 1) * (P 0 - A 0) by rw [vsub_eq_sub]; ring]
        · have h1 := congrArg (fun v : E2 => v 1) heq
          simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h1
          simp only [eucToR2] at h1 ⊢
          linarith [show ‖X -ᵥ A‖ * ((P 1 - A 1) / distR2 (A 0, A 1) (P 0, P 1)) =
            ‖X - A‖ / distR2 (A 0, A 1) (P 0, P 1) * (P 1 - A 1) by rw [vsub_eq_sub]; ring]

lemma arcMeasure_sphere_eq (W : EuclideanGeometry.Sphere E2) (hW : 0 < W.radius) (P Q : E2) :
    GeoLib.EuclidGeom.arcMeasure (sphereToCircleR2 W hW : GeoLib.EuclidGeom.Circle E2) P Q =
      if P = W.center ∨ Q = W.center then 0
      else if 0 ≤ (P 0 - W.center 0) * (Q 1 - W.center 1) - (P 1 - W.center 1) * (Q 0 - W.center 0)
        then EuclideanGeometry.angle P W.center Q * (180 / Real.pi)
        else 360 - EuclideanGeometry.angle P W.center Q * (180 / Real.pi) := by
  change dangMeasureR2 (eucToR2 P) (sphereToCircleR2 W hW).center (eucToR2 Q) = _
  rw [sphereToCircleR2_center]
  unfold dangMeasureR2
  by_cases h1 : P = W.center ∨ Q = W.center
  · have h1' : eucToR2 P = eucToR2 W.center ∨ eucToR2 Q = eucToR2 W.center := by
      rcases h1 with rfl | rfl <;> simp
    rw [if_pos h1, if_pos h1']
  · have h1' : ¬(eucToR2 P = eucToR2 W.center ∨ eucToR2 Q = eucToR2 W.center) := by
      simpa [eucToR2_eq_iff] using h1
    rw [if_neg h1, if_neg h1']
    push_neg at h1
    have hang := angMeasure_eq_angle_deg h1.1 h1.2
    change angMeasureR2 (eucToR2 P) (eucToR2 W.center) (eucToR2 Q) = _ at hang
    have hvc : vcross (vsub (eucToR2 P) (eucToR2 W.center)) (vsub (eucToR2 Q) (eucToR2 W.center)) =
        (P 0 - W.center 0) * (Q 1 - W.center 1) - (P 1 - W.center 1) * (Q 0 - W.center 0) := rfl
    rw [hvc]
    split_ifs <;> simp only [hang, mul_div_assoc]

lemma isCircumcenter_iff_dist (O A B C : E2) :
    GeoLib.isCircumcenter O A B C ↔
      ¬ Collinear ℝ ({A, B, C} : Set E2) ∧ dist O A = dist O B ∧ dist O B = dist O C := by
  unfold GeoLib.isCircumcenter
  simp only [ncoll_iff_not_collinear, segLen_eq_dist]

lemma circumcircleOf_sphere_iff (W : EuclideanGeometry.Sphere E2) (hW : 0 < W.radius)
    (A B C : E2) :
    GeoLib.circumcircleOf (sphereToCircleR2 W hW : GeoLib.EuclidGeom.Circle E2) A B C ↔
      ¬ Collinear ℝ ({A, B, C} : Set E2) ∧ A ∈ W ∧ B ∈ W ∧ C ∈ W := by
  unfold GeoLib.circumcircleOf
  simp only [ncoll_iff_not_collinear, onCircle_sphere_iff]

lemma congtri_iff_dist (A B C D E F : E2) :
    GeoLib.congtri A B C D E F ↔
      ¬ Collinear ℝ ({A, B, C} : Set E2) ∧ ¬ Collinear ℝ ({D, E, F} : Set E2) ∧
        dist A B = dist D E ∧ dist B C = dist E F ∧ dist A C = dist D F := by
  change congtriR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) (eucToR2 E) (eucToR2 F) ↔ _
  unfold congtriR2
  simp only [← dist_eq_distR2]
  rw [← ncoll_iff_not_collinear A B C, ← ncoll_iff_not_collinear D E F]
  rfl

lemma simtri_iff_dist (A B C D E F : E2) :
    GeoLib.simtri A B C D E F ↔
      ¬ Collinear ℝ ({A, B, C} : Set E2) ∧ ¬ Collinear ℝ ({D, E, F} : Set E2) ∧
        ∃ k : ℝ, 0 < k ∧ dist D E = k * dist A B ∧ dist E F = k * dist B C ∧ dist D F = k * dist A C := by
  change simtriR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) (eucToR2 E) (eucToR2 F) ↔ _
  unfold simtriR2
  simp only [← dist_eq_distR2]
  rw [← ncoll_iff_not_collinear A B C, ← ncoll_iff_not_collinear D E F]
  rfl

lemma parallelogram_iff_vsub (A B C D : E2) :
    GeoLib.parallelogram A B C D ↔
      ¬ Collinear ℝ ({A, B, C} : Set E2) ∧ B -ᵥ A = C -ᵥ D := by
  change parallelogramR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) ↔ _
  unfold parallelogramR2
  rw [← ncoll_iff_not_collinear A B C]
  have hvec : ((eucToR2 B).1 - (eucToR2 A).1 = (eucToR2 C).1 - (eucToR2 D).1 ∧
      (eucToR2 B).2 - (eucToR2 A).2 = (eucToR2 C).2 - (eucToR2 D).2) ↔ B -ᵥ A = C -ᵥ D := by
    simp only [eucToR2, vsub_eq_sub]
    constructor
    · rintro ⟨h0, h1'⟩
      ext i; fin_cases i <;> simp [h0, h1']
    · intro h
      exact ⟨congrArg (fun p : E2 => p 0) h, congrArg (fun p : E2 => p 1) h⟩
  exact and_congr_right (fun _ => hvec)

lemma rhombus_iff_vsub_dist (A B C D : E2) :
    GeoLib.rhombus A B C D ↔
      ¬ Collinear ℝ ({A, B, C} : Set E2) ∧ B -ᵥ A = C -ᵥ D ∧ dist A B = dist B C := by
  change rhombusR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) ↔ _
  unfold rhombusR2
  have hp : parallelogramR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) ↔
      ¬ Collinear ℝ ({A, B, C} : Set E2) ∧ B -ᵥ A = C -ᵥ D :=
    parallelogram_iff_vsub A B C D
  rw [hp, ← dist_eq_distR2 A B, ← dist_eq_distR2 B C, and_assoc]

-- ── 3. `lineOf` & Line-Based Predicates ───────────────────────────────────────

lemma onLine_lineOf_iff (P A B : E2) :
    GeoLib.onLine P (GeoLib.EuclidGeom.lineOf A B) ↔
      A ≠ B ∧ Collinear ℝ ({A, B, P} : Set E2) := by
  change onLineR2 (eucToR2 P) (lineOfR2 (eucToR2 A) (eucToR2 B)) ↔
    A ≠ B ∧ Collinear ℝ ({A, B, P} : Set E2)
  rw [← coll_iff_collinear]
  change onLineR2 (eucToR2 P) (lineOfR2 (eucToR2 A) (eucToR2 B)) ↔
    A ≠ B ∧ collR2 (eucToR2 A) (eucToR2 B) (eucToR2 P)
  by_cases hAB : A = B
  · subst hAB; simp [lineOfR2, onLineR2]
  · have hAB' : eucToR2 A ≠ eucToR2 B := eucToR2_eq_iff.not.mpr hAB
    unfold onLineR2 lineOfR2
    rw [dif_neg hAB']
    dsimp only
    rw [evalLine_canonLineOf_eq_zero_iff hAB']
    simp only [hAB, ne_eq, not_false_eq_true, true_and]
    rfl

lemma para_lineOf_iff (A B C D : E2) :
    GeoLib.para (GeoLib.EuclidGeom.lineOf A B) (GeoLib.EuclidGeom.lineOf C D) ↔
      A ≠ B ∧ C ≠ D ∧ (B 0 - A 0) * (D 1 - C 1) = (B 1 - A 1) * (D 0 - C 0) := by
  change paraR2 (lineOfR2 (eucToR2 A) (eucToR2 B)) (lineOfR2 (eucToR2 C) (eucToR2 D)) ↔ _
  by_cases hAB : A = B
  · subst hAB; simp [paraR2, lineOfR2]
  by_cases hCD : C = D
  · subst hCD; simp [paraR2, lineOfR2]
  have hAB' : eucToR2 A ≠ eucToR2 B := eucToR2_eq_iff.not.mpr hAB
  have hCD' : eucToR2 C ≠ eucToR2 D := eucToR2_eq_iff.not.mpr hCD
  rw [paraR2_lineOf_iff hAB' hCD']
  simp only [eucToR2, vcross, vsub, hAB, hCD, ne_eq, not_false_eq_true, true_and]
  constructor <;> intro h <;> linarith

lemma perp_lineOf_iff (A B C D : E2) :
    GeoLib.perp (GeoLib.EuclidGeom.lineOf A B) (GeoLib.EuclidGeom.lineOf C D) ↔
      A ≠ B ∧ C ≠ D ∧ inner (B -ᵥ A) (D -ᵥ C) = (0 : ℝ) := by
  change perpR2 (lineOfR2 (eucToR2 A) (eucToR2 B)) (lineOfR2 (eucToR2 C) (eucToR2 D)) ↔ _
  by_cases hAB : A = B
  · subst hAB; simp [perpR2, lineOfR2]
  by_cases hCD : C = D
  · subst hCD; simp [perpR2, lineOfR2]
  have hAB' : eucToR2 A ≠ eucToR2 B := eucToR2_eq_iff.not.mpr hAB
  have hCD' : eucToR2 C ≠ eucToR2 D := eucToR2_eq_iff.not.mpr hCD
  rw [perpR2_lineOf_iff hAB' hCD', eucToR2_vsub B A, eucToR2_vsub D C, ← inner_eq_vdot]
  simp only [vsub_eq_sub]
  exact ⟨fun h => ⟨hAB, hCD, h⟩, fun ⟨_, _, h⟩ => h⟩

lemma rectangle_iff_vsub_inner (A B C D : E2) :
    GeoLib.rectangle A B C D ↔
      ¬ Collinear ℝ ({A, B, C} : Set E2) ∧ B -ᵥ A = C -ᵥ D ∧ inner (B -ᵥ A) (C -ᵥ B) = (0 : ℝ) := by
  change rectangleR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) ↔ _
  unfold rectangleR2
  have hp : parallelogramR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) ↔
      ¬ Collinear ℝ ({A, B, C} : Set E2) ∧ B -ᵥ A = C -ᵥ D :=
    parallelogram_iff_vsub A B C D
  have hperp : perpR2 (lineOfR2 (eucToR2 A) (eucToR2 B)) (lineOfR2 (eucToR2 B) (eucToR2 C)) ↔
      A ≠ B ∧ B ≠ C ∧ inner (B -ᵥ A) (C -ᵥ B) = (0 : ℝ) :=
    perp_lineOf_iff A B B C
  rw [hp, hperp]
  constructor
  · rintro ⟨⟨hnc, hvec⟩, ⟨_, _, hin⟩⟩; exact ⟨hnc, hvec, hin⟩
  · rintro ⟨hnc, hvec, hin⟩
    have hAB : A ≠ B := fun h => hnc (by subst h; simpa using collinear_pair ℝ A C)
    have hBC : B ≠ C := fun h => hnc (by subst h; simpa using collinear_pair ℝ A B)
    exact ⟨⟨hnc, hvec⟩, ⟨hAB, hBC, hin⟩⟩

lemma square_iff_vsub_inner_dist (A B C D : E2) :
    GeoLib.square A B C D ↔
      ¬ Collinear ℝ ({A, B, C} : Set E2) ∧ B -ᵥ A = C -ᵥ D ∧
        inner (B -ᵥ A) (C -ᵥ B) = (0 : ℝ) ∧ dist A B = dist B C := by
  change squareR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) ↔ _
  unfold squareR2
  have hr : rectangleR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) ↔
      ¬ Collinear ℝ ({A, B, C} : Set E2) ∧ B -ᵥ A = C -ᵥ D ∧ inner (B -ᵥ A) (C -ᵥ B) = (0 : ℝ) :=
    rectangle_iff_vsub_inner A B C D
  rw [hr, ← dist_eq_distR2 A B, ← dist_eq_distR2 B C, and_assoc, and_assoc]

lemma para_strict_lineOf_iff (A B C D : E2) :
    GeoLib.para_strict (GeoLib.EuclidGeom.lineOf A B) (GeoLib.EuclidGeom.lineOf C D) ↔
      A ≠ B ∧ C ≠ D ∧
        (B 0 - A 0) * (D 1 - C 1) = (B 1 - A 1) * (D 0 - C 0) ∧
        ¬ Collinear ℝ ({A, B, C} : Set E2) := by
  change paraStrictR2 (lineOfR2 (eucToR2 A) (eucToR2 B)) (lineOfR2 (eucToR2 C) (eucToR2 D)) ↔ _
  by_cases hAB : A = B
  · subst hAB; simp [paraStrictR2, lineOfR2]
  by_cases hCD : C = D
  · subst hCD; simp [paraStrictR2, lineOfR2]
  have hAB' : eucToR2 A ≠ eucToR2 B := eucToR2_eq_iff.not.mpr hAB
  have hCD' : eucToR2 C ≠ eucToR2 D := eucToR2_eq_iff.not.mpr hCD
  rw [paraStrictR2_lineOf_iff hAB' hCD', ← ncoll_iff_not_collinear A B C]
  change (vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 D) (eucToR2 C)) = 0 ∧
      ncollR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)) ↔ _
  simp only [eucToR2, vcross, vsub, hAB, hCD, ne_eq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨hvc, hnc⟩; exact ⟨by linarith, hnc⟩
  · rintro ⟨hvc, hnc⟩; exact ⟨by linarith, hnc⟩

lemma sameSide_lineOf_iff_det (P Q A B : E2) :
    GeoLib.sameSide P Q (GeoLib.EuclidGeom.lineOf A B) ↔
      A ≠ B ∧
        0 < ((B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)) *
            ((B 0 - A 0) * (Q 1 - A 1) - (B 1 - A 1) * (Q 0 - A 0)) := by
  change sameSideR2 (eucToR2 P) (eucToR2 Q) (lineOfR2 (eucToR2 A) (eucToR2 B)) ↔ _
  by_cases hAB : A = B
  · subst hAB; simp [sameSideR2, lineOfR2]
  · have hAB' : eucToR2 A ≠ eucToR2 B := eucToR2_eq_iff.not.mpr hAB
    rw [sameSideR2_lineOf_iff hAB']
    simp only [eucToR2, vcross, vsub, hAB, ne_eq, not_false_eq_true, true_and]

lemma sameSide_inclusive_lineOf_iff_det (P Q A B : E2) :
    GeoLib.sameSide_inclusive P Q (GeoLib.EuclidGeom.lineOf A B) ↔
      A = B ∨
        0 ≤ ((B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)) *
            ((B 0 - A 0) * (Q 1 - A 1) - (B 1 - A 1) * (Q 0 - A 0)) := by
  change sameSideInclusiveR2 (eucToR2 P) (eucToR2 Q) (lineOfR2 (eucToR2 A) (eucToR2 B)) ↔ _
  by_cases hAB : A = B
  · subst hAB; simp [sameSideInclusiveR2, lineOfR2]
  · have hAB' : eucToR2 A ≠ eucToR2 B := eucToR2_eq_iff.not.mpr hAB
    unfold sameSideInclusiveR2 lineOfR2
    rw [dif_neg hAB']
    dsimp only
    rw [evalLine_canonLineOf_formula hAB', evalLine_canonLineOf_formula hAB']
    have hd : 0 < (distR2 (eucToR2 A) (eucToR2 B)) ^ 2 :=
      sq_pos_of_pos (distR2_pos_of_ne hAB')
    simp only [hAB, false_or]
    split_ifs
    · have heq : 1 * (vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) /
          distR2 (eucToR2 A) (eucToR2 B)) *
          (1 * (vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 Q) (eucToR2 A)) /
          distR2 (eucToR2 A) (eucToR2 B))) =
          (vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) *
           vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 Q) (eucToR2 A))) /
          (distR2 (eucToR2 A) (eucToR2 B)) ^ 2 := by ring
      rw [heq, div_nonneg_iff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, h2⟩); exact h1; linarith
      · intro h1; exact Or.inl ⟨h1, hd.le⟩
    · have heq : -1 * (vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) /
          distR2 (eucToR2 A) (eucToR2 B)) *
          (-1 * (vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 Q) (eucToR2 A)) /
          distR2 (eucToR2 A) (eucToR2 B))) =
          (vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) *
           vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 Q) (eucToR2 A))) /
          (distR2 (eucToR2 A) (eucToR2 B)) ^ 2 := by ring
      rw [heq, div_nonneg_iff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, h2⟩); exact h1; linarith
      · intro h1; exact Or.inl ⟨h1, hd.le⟩

lemma ts_iff_det (A B C D : E2) :
    GeoLib.ts A B C D ↔
      A ≠ B ∧
        ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) *
        ((B 0 - A 0) * (D 1 - A 1) - (B 1 - A 1) * (D 0 - A 0)) < 0 := by
  change ¬ sameSideInclusiveR2 (eucToR2 C) (eucToR2 D) (lineOfR2 (eucToR2 A) (eucToR2 B)) ↔ _
  have h := sameSide_inclusive_lineOf_iff_det C D A B
  change sameSideInclusiveR2 (eucToR2 C) (eucToR2 D) (lineOfR2 (eucToR2 A) (eucToR2 B)) ↔ _ at h
  rw [h]
  push_neg
  rfl

lemma interior_iff_det (X A B C : E2) :
    GeoLib.interior X A B C ↔
      A ≠ B ∧ B ≠ C ∧
        0 < ((B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0)) *
            ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) ∧
        0 < ((C 0 - B 0) * (X 1 - B 1) - (C 1 - B 1) * (X 0 - B 0)) *
            ((C 0 - B 0) * (A 1 - B 1) - (C 1 - B 1) * (A 0 - B 0)) := by
  change interiorR2 (eucToR2 X) (eucToR2 A) (eucToR2 B) (eucToR2 C) ↔ _
  unfold interiorR2
  have h1 := sameSide_lineOf_iff_det X C A B
  have h2 := sameSide_lineOf_iff_det X A B C
  change sameSideR2 (eucToR2 X) (eucToR2 C) (lineOfR2 (eucToR2 A) (eucToR2 B)) ↔ _ at h1
  change sameSideR2 (eucToR2 X) (eucToR2 A) (lineOfR2 (eucToR2 B) (eucToR2 C)) ↔ _ at h2
  rw [h1, h2]
  tauto

lemma convex_quad_iff_det (A B C D : E2) :
    GeoLib.convex_quad A B C D ↔
      ¬ Collinear ℝ ({A, B, C} : Set E2) ∧
      ¬ Collinear ℝ ({B, C, D} : Set E2) ∧
      ¬ Collinear ℝ ({C, D, A} : Set E2) ∧
      ¬ Collinear ℝ ({D, A, B} : Set E2) ∧
      ((C 0 - A 0) * (B 1 - A 1) - (C 1 - A 1) * (B 0 - A 0)) *
        ((C 0 - A 0) * (D 1 - A 1) - (C 1 - A 1) * (D 0 - A 0)) ≤ 0 ∧
      ((D 0 - B 0) * (A 1 - B 1) - (D 1 - B 1) * (A 0 - B 0)) *
        ((D 0 - B 0) * (C 1 - B 1) - (D 1 - B 1) * (C 0 - B 0)) ≤ 0 := by
  change convexQuadR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) ↔ _
  unfold convexQuadR2
  rw [← ncoll_iff_not_collinear A B C, ← ncoll_iff_not_collinear B C D,
      ← ncoll_iff_not_collinear C D A, ← ncoll_iff_not_collinear D A B]
  have hs1 := sameSide_lineOf_iff_det B D A C
  have hs2 := sameSide_lineOf_iff_det A C B D
  change sameSideR2 (eucToR2 B) (eucToR2 D) (lineOfR2 (eucToR2 A) (eucToR2 C)) ↔ _ at hs1
  change sameSideR2 (eucToR2 A) (eucToR2 C) (lineOfR2 (eucToR2 B) (eucToR2 D)) ↔ _ at hs2
  rw [hs1, hs2]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hAC : A ≠ C := fun h => h1 (by subst h; unfold collR2 vcross vsub; dsimp; ring)
    have hBD : B ≠ D := fun h => h2 (by subst h; unfold collR2 vcross vsub; dsimp; ring)
    push_neg at h5 h6
    exact ⟨h1, h2, h3, h4, h5 hAC, h6 hBD⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, fun ⟨_, hc⟩ => not_lt_of_ge h5 hc, fun ⟨_, hc⟩ => not_lt_of_ge h6 hc⟩

lemma tangent_lineOf_sphere_iff (A B : E2) (W : EuclideanGeometry.Sphere E2) (hW : 0 < W.radius)
    (T : E2) :
    GeoLib.tangent (GeoLib.EuclidGeom.lineOf A B)
        (sphereToCircleR2 W hW : GeoLib.EuclidGeom.Circle E2) T ↔
      A ≠ B ∧ T ∈ W ∧ Collinear ℝ ({A, B, T} : Set E2) ∧
        W.center ≠ T ∧ inner (B -ᵥ A) (T -ᵥ W.center) = (0 : ℝ) := by
  change tangentR2 (lineOfR2 (eucToR2 A) (eucToR2 B)) (sphereToCircleR2 W hW) (eucToR2 T) ↔ _
  unfold tangentR2
  have honC := onCircle_sphere_iff T W hW
  have honL := onLine_lineOf_iff T A B
  have hperp := perp_lineOf_iff A B W.center T
  change onCircleR2 (eucToR2 T) (sphereToCircleR2 W hW) ↔ T ∈ W at honC
  change onLineR2 (eucToR2 T) (lineOfR2 (eucToR2 A) (eucToR2 B)) ↔
    A ≠ B ∧ Collinear ℝ ({A, B, T} : Set E2) at honL
  change perpR2 (lineOfR2 (eucToR2 A) (eucToR2 B))
      (lineOfR2 (eucToR2 W.center) (eucToR2 T)) ↔
    A ≠ B ∧ W.center ≠ T ∧ inner (B -ᵥ A) (T -ᵥ W.center) = (0 : ℝ) at hperp
  rw [sphereToCircleR2_center, honC, honL, hperp]
  tauto

lemma ptLineDist_lineOf_eq (P A B : E2) :
    GeoLib.EuclidGeom.ptLineDist P (GeoLib.EuclidGeom.lineOf A B) =
      if A = B then 0
      else |(B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)| / dist A B := by
  change ptLineDistR2 (eucToR2 P) (lineOfR2 (eucToR2 A) (eucToR2 B)) = _
  by_cases hAB : A = B
  · subst hAB; simp [ptLineDistR2, lineOfR2]
  · have hAB' : eucToR2 A ≠ eucToR2 B := eucToR2_eq_iff.not.mpr hAB
    unfold ptLineDistR2 lineOfR2
    rw [dif_neg hAB', if_neg hAB]
    dsimp only
    rw [evalLine_canonLineOf_formula hAB', ← dist_eq_distR2 A B]
    have hvc : vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) =
        (B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0) := rfl
    rw [hvc]
    split_ifs <;> simp [abs_div, abs_of_pos (dist_pos.mpr hAB)]

-- ── 4. 1D `AffineSubspace ℝ E2` Carrier & Line Predicates ──────────────────────

private lemma span_singleton_neg_eq (v : E2) :
    Submodule.span ℝ ({-v} : Set E2) = Submodule.span ℝ ({v} : Set E2) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · simp only [Set.singleton_subset_iff, SetLike.mem_coe]
    exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton v))
  · simp only [Set.singleton_subset_iff, SetLike.mem_coe]
    have h : -v ∈ Submodule.span ℝ ({-v} : Set E2) := Submodule.subset_span rfl
    simpa using Submodule.neg_mem _ h

lemma exists_pair_of_finrank_one (L : AffineSubspace ℝ E2)
    (hL : Module.finrank ℝ L.direction = 1) :
    ∃ A B : E2, A ≠ B ∧ A ∈ L ∧ B ∈ L ∧ L = line[ℝ, A, B] := by
  have hL_ne_bot : L ≠ ⊥ := by
    intro h
    rw [h, AffineSubspace.direction_bot, finrank_bot] at hL
    omega
  obtain ⟨A, hA⟩ := (AffineSubspace.nonempty_iff_ne_bot L).mpr hL_ne_bot
  have hdir_ne : L.direction ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hL
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne
  refine ⟨A, v +ᵥ A, ?_, hA, AffineSubspace.vadd_mem_of_mem_direction hv_mem hA, ?_⟩
  · intro h
    exact hv_ne (vadd_left_cancel A (by simpa using h.symm))
  · have hle : line[ℝ, A, v +ᵥ A] ≤ L := by
      rw [affineSpan_le, Set.pair_subset_iff]
      exact ⟨hA, AffineSubspace.vadd_mem_of_mem_direction hv_mem hA⟩
    have hdir_span : (line[ℝ, A, v +ᵥ A]).direction = Submodule.span ℝ {v} := by
      rw [direction_affineSpan, vectorSpan_pair, vsub_vadd_eq_vsub_sub, vsub_self, zero_sub,
        span_singleton_neg_eq]
    have hfin1 : Module.finrank ℝ (line[ℝ, A, v +ᵥ A]).direction = 1 := by
      rw [hdir_span, finrank_span_singleton hv_ne]
    have hdir_eq : (line[ℝ, A, v +ᵥ A]).direction = L.direction :=
      Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (by rw [hfin1, hL])
    exact (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir_eq
      ⟨A, mem_affineSpan ℝ (Set.mem_insert A _)⟩ hle).symm

noncomputable def affineLinePtA (L : AffineSubspace ℝ E2)
    (hL : Module.finrank ℝ L.direction = 1) : E2 :=
  (exists_pair_of_finrank_one L hL).choose

noncomputable def affineLinePtB (L : AffineSubspace ℝ E2)
    (hL : Module.finrank ℝ L.direction = 1) : E2 :=
  (exists_pair_of_finrank_one L hL).choose_spec.choose

lemma affineLine_spec (L : AffineSubspace ℝ E2) (hL : Module.finrank ℝ L.direction = 1) :
    affineLinePtA L hL ≠ affineLinePtB L hL ∧
    affineLinePtA L hL ∈ L ∧
    affineLinePtB L hL ∈ L ∧
    L = line[ℝ, affineLinePtA L hL, affineLinePtB L hL] :=
  (exists_pair_of_finrank_one L hL).choose_spec.choose_spec

noncomputable def affineLineToLineR2 (L : AffineSubspace ℝ E2)
    (hL : Module.finrank ℝ L.direction = 1) : GeoLib.EuclidGeom.Line E2 :=
  lineOfR2 (eucToR2 (affineLinePtA L hL)) (eucToR2 (affineLinePtB L hL))

lemma onLine_affineLine_iff (P : E2) (L : AffineSubspace ℝ E2)
    (hL : Module.finrank ℝ L.direction = 1) :
    GeoLib.onLine P (affineLineToLineR2 L hL) ↔ P ∈ L := by
  have ⟨hAB, _, _, hLeq⟩ := affineLine_spec L hL
  have h1 := onLine_lineOf_iff P (affineLinePtA L hL) (affineLinePtB L hL)
  change onLineR2 (eucToR2 P) (affineLineToLineR2 L hL) ↔ _ at h1
  change onLineR2 (eucToR2 P) (affineLineToLineR2 L hL) ↔ P ∈ L
  rw [h1]
  have hmem_col : P ∈ line[ℝ, affineLinePtA L hL, affineLinePtB L hL] ↔
      Collinear ℝ ({affineLinePtA L hL, affineLinePtB L hL, P} : Set E2) := by
    have hA_mem : affineLinePtA L hL ∈ line[ℝ, affineLinePtA L hL, affineLinePtB L hL] :=
      mem_affineSpan ℝ (Set.mem_insert _ _)
    have hdir_eq : affineLinePtB L hL -ᵥ affineLinePtA L hL =
        -(affineLinePtA L hL -ᵥ affineLinePtB L hL) := (neg_vsub_eq_vsub_rev _ _).symm
    have hmem_dir : P ∈ line[ℝ, affineLinePtA L hL, affineLinePtB L hL] ↔
        ∃ t : ℝ, t • (affineLinePtA L hL -ᵥ affineLinePtB L hL) = P -ᵥ affineLinePtA L hL := by
      rw [← Submodule.mem_span_singleton (R := ℝ)]
      have hdir_eq' : (line[ℝ, affineLinePtA L hL, affineLinePtB L hL]).direction =
          Submodule.span ℝ {affineLinePtA L hL -ᵥ affineLinePtB L hL} := by
        rw [direction_affineSpan, vectorSpan_pair, ← neg_vsub_eq_vsub_rev,
          span_singleton_neg_eq]
      rw [← hdir_eq']
      exact ⟨fun hP => AffineSubspace.vsub_mem_direction hP hA_mem,
        fun hdir => by simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir hA_mem⟩
    rw [hmem_dir]
    constructor
    · rintro ⟨t, ht⟩
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨affineLinePtA L hL, affineLinePtB L hL -ᵥ affineLinePtA L hL, fun x hx => ?_⟩
      rcases hx with hxa | hxb | hxc
      · rw [hxa]; exact ⟨0, by simp⟩
      · rw [hxb]; exact ⟨1, by simp⟩
      · rw [Set.mem_singleton_iff] at hxc; rw [hxc]
        refine ⟨-t, ?_⟩
        rw [neg_smul, ← smul_neg, hdir_eq, neg_neg, ht, vsub_vadd]
    · intro hcol
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
      obtain ⟨p0, v, hv⟩ := hcol
      obtain ⟨tA, htA⟩ := hv (affineLinePtA L hL) (by simp)
      obtain ⟨tB, htB⟩ := hv (affineLinePtB L hL) (by simp)
      obtain ⟨tP, htP⟩ := hv P (by simp)
      have ht_ne : tB - tA ≠ 0 := by
        intro h0; apply hAB; rw [htA, htB, sub_eq_zero.mp h0]
      refine ⟨-((tP - tA) / (tB - tA)), ?_⟩
      rw [htA, htB, htP]
      have hsub1 : (tA • v +ᵥ p0) -ᵥ (tB • v +ᵥ p0) = (tA - tB) • v := by
        simp [vadd_eq_add, vsub_eq_sub, sub_smul]
      have hsub2 : (tP • v +ᵥ p0) -ᵥ (tA • v +ᵥ p0) = (tP - tA) • v := by
        simp [vadd_eq_add, vsub_eq_sub, sub_smul]
      rw [hsub1, hsub2, neg_smul, smul_smul, ← neg_smul]
      congr 1
      field_simp [ht_ne]
      ring
  constructor
  · rintro ⟨_, hcoll⟩
    rw [hLeq]; exact hmem_col.mpr hcoll
  · intro hP
    refine ⟨hAB, ?_⟩
    rw [hLeq] at hP; exact hmem_col.mp hP

lemma perp_affineLine_lineOf_iff (L : AffineSubspace ℝ E2)
    (hL : Module.finrank ℝ L.direction = 1) (C D : E2) :
    GeoLib.perp (affineLineToLineR2 L hL) (GeoLib.EuclidGeom.lineOf C D) ↔
      C ≠ D ∧ ∀ u ∈ L.direction, inner u (D -ᵥ C) = (0 : ℝ) := by
  have ⟨hAB, hA, hB, _⟩ := affineLine_spec L hL
  have h1 := perp_lineOf_iff (affineLinePtA L hL) (affineLinePtB L hL) C D
  change perpR2 (affineLineToLineR2 L hL) (lineOfR2 (eucToR2 C) (eucToR2 D)) ↔ _ at h1
  change perpR2 (affineLineToLineR2 L hL) (lineOfR2 (eucToR2 C) (eucToR2 D)) ↔ _
  rw [h1]
  have hBA_mem : affineLinePtB L hL -ᵥ affineLinePtA L hL ∈ L.direction :=
    AffineSubspace.vsub_mem_direction hB hA
  have hBA_ne : affineLinePtB L hL -ᵥ affineLinePtA L hL ≠ 0 := vsub_ne_zero.mpr hAB.symm
  constructor
  · rintro ⟨_, hCD, hin⟩
    refine ⟨hCD, fun u hu => ?_⟩
    have hle : Submodule.span ℝ {affineLinePtB L hL -ᵥ affineLinePtA L hL} ≤ L.direction :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hBA_mem
    have hfin_span : Module.finrank ℝ (Submodule.span ℝ {affineLinePtB L hL -ᵥ affineLinePtA L hL}) = 1 :=
      finrank_span_singleton hBA_ne
    have hsub := Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_span, hL])
    rw [← hsub, Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    rw [inner_smul_left, hin, mul_zero]
  · rintro ⟨hCD, hall⟩
    exact ⟨hAB, hCD, hall _ hBA_mem⟩

lemma isPerpBisector_affineLine_iff (L : AffineSubspace ℝ E2)
    (hL : Module.finrank ℝ L.direction = 1) (A B : E2) :
    GeoLib.isPerpBisector (affineLineToLineR2 L hL) A B ↔
      A ≠ B ∧ midpoint ℝ A B ∈ L ∧ ∀ u ∈ L.direction, inner u (B -ᵥ A) = (0 : ℝ) := by
  change isPerpBisectorR2 (affineLineToLineR2 L hL) (eucToR2 A) (eucToR2 B) ↔ _
  unfold isPerpBisectorR2
  have hon := onLine_affineLine_iff (midpoint ℝ A B) L hL
  have hmid : eucToR2 (midpoint ℝ A B) = midpt (eucToR2 A) (eucToR2 B) := by
    have := (midp_iff_midpoint (midpoint ℝ A B) A B).mpr rfl
    change midpR2 (eucToR2 (midpoint ℝ A B)) (eucToR2 A) (eucToR2 B) at this
    exact this
  have hperp := perp_affineLine_lineOf_iff L hL A B
  change perpR2 (affineLineToLineR2 L hL) (lineOfR2 (eucToR2 A) (eucToR2 B)) ↔ _ at hperp
  rw [← hmid]
  change (eucToR2 A ≠ eucToR2 B ∧
      onLineR2 (eucToR2 (midpoint ℝ A B)) (affineLineToLineR2 L hL) ∧
      perpR2 (affineLineToLineR2 L hL) (lineOfR2 (eucToR2 A) (eucToR2 B))) ↔ _
  simp only [ne_eq, eucToR2_eq_iff, hon, hperp]
  tauto

lemma isAngleBisector_affineLine_iff (L : AffineSubspace ℝ E2)
    (hL : Module.finrank ℝ L.direction = 1) (A B C : E2) :
    GeoLib.isAngleBisector (affineLineToLineR2 L hL) A B C ↔
      ¬ Collinear ℝ ({A, B, C} : Set E2) ∧ B ∈ L ∧
        ((dist A B)⁻¹ • (A -ᵥ B) + (dist C B)⁻¹ • (C -ᵥ B)) ∈ L.direction := by
  change isAngleBisectorR2 (affineLineToLineR2 L hL) (eucToR2 A) (eucToR2 B) (eucToR2 C) ↔ _
  unfold isAngleBisectorR2
  rw [← ncoll_iff_not_collinear A B C]
  have ⟨hPQ, _, _, _⟩ := affineLine_spec L hL
  let tip : E2 := ((dist A B)⁻¹ • (A -ᵥ B) + (dist C B)⁻¹ • (C -ᵥ B)) +ᵥ B
  have htip : bisectorTip (eucToR2 A) (eucToR2 B) (eucToR2 C) = eucToR2 tip := by
    unfold bisectorTip
    rw [← dist_eq_distR2 A B, ← dist_eq_distR2 C B]
    simp only [tip, vadd_eq_add, vsub_eq_sub, eucToR2, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, div_eq_inv_mul]
    ext <;> ring
  rw [htip]
  have htip_ne_of_ncoll : ¬ Collinear ℝ ({A, B, C} : Set E2) → B ≠ tip := by
    intro hnc' h
    have hAB : A ≠ B := fun h => hnc' (by subst h; simpa using collinear_pair ℝ A C)
    have hvec : (dist A B)⁻¹ • (A -ᵥ B) + (dist C B)⁻¹ • (C -ᵥ B) = 0 := by
      simpa [tip] using (vadd_left_cancel B (by simpa [tip] using h.symm))
    have heq : (dist A B)⁻¹ • (A -ᵥ B) = -((dist C B)⁻¹ • (C -ᵥ B)) := eq_neg_of_add_eq_zero_left hvec
    have hcol : Collinear ℝ ({A, B, C} : Set E2) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨B, C -ᵥ B, fun x hx => ?_⟩
      rcases hx with hxa | hxb | hxc
      · rw [hxa]
        refine ⟨-(dist A B / dist C B), ?_⟩
        have hdAB : dist A B ≠ 0 := dist_ne_zero.mpr hAB
        have := congrArg (fun v : E2 => dist A B • v) heq
        simp only [smul_smul, mul_inv_cancel₀ hdAB, one_smul, smul_neg] at this
        have hA : A = -((dist A B * (dist C B)⁻¹) • (C -ᵥ B)) + B := by
          rw [← this]; simp [sub_add_cancel]
        simpa [vadd_eq_add, vsub_eq_sub, div_eq_mul_inv, mul_smul, neg_smul] using hA
      · rw [hxb]; exact ⟨0, by simp⟩
      · rw [Set.mem_singleton_iff] at hxc; rw [hxc]; exact ⟨1, by simp⟩
    exact hnc' hcol
  constructor
  · rintro ⟨hnc, hline⟩
    have hnc' : ¬ Collinear ℝ ({A, B, C} : Set E2) := (ncoll_iff_not_collinear A B C).mp hnc
    have hB_ne_tip : B ≠ tip := htip_ne_of_ncoll hnc'
    have honB : onLineR2 (eucToR2 B) (affineLineToLineR2 L hL) := by
      rw [hline]; unfold onLineR2 lineOfR2; rw [dif_neg (eucToR2_eq_iff.not.mpr hB_ne_tip)]
      exact evalLine_canonLineOf_left _
    have honTip : onLineR2 (eucToR2 tip) (affineLineToLineR2 L hL) := by
      rw [hline]; unfold onLineR2 lineOfR2; rw [dif_neg (eucToR2_eq_iff.not.mpr hB_ne_tip)]
      exact evalLine_canonLineOf_right _
    have hBL : B ∈ L := (onLine_affineLine_iff B L hL).mp honB
    have htipL : tip ∈ L := (onLine_affineLine_iff tip L hL).mp honTip
    refine ⟨hnc, hBL, ?_⟩
    simpa [tip] using AffineSubspace.vsub_mem_direction htipL hBL
  · rintro ⟨hnc, hBL, hdir⟩
    refine ⟨hnc, ?_⟩
    have hnc' : ¬ Collinear ℝ ({A, B, C} : Set E2) := (ncoll_iff_not_collinear A B C).mp hnc
    have hB_ne_tip : B ≠ tip := htip_ne_of_ncoll hnc'
    have htipL : tip ∈ L := AffineSubspace.vadd_mem_of_mem_direction hdir hBL
    have honB : onLineR2 (eucToR2 B) (affineLineToLineR2 L hL) :=
      (onLine_affineLine_iff B L hL).mpr hBL
    have honTip : onLineR2 (eucToR2 tip) (affineLineToLineR2 L hL) :=
      (onLine_affineLine_iff tip L hL).mpr htipL
    unfold affineLineToLineR2 lineOfR2 at honB honTip ⊢
    have hPQ' : eucToR2 (affineLinePtA L hL) ≠ eucToR2 (affineLinePtB L hL) :=
      eucToR2_eq_iff.not.mpr hPQ
    have hBT' : eucToR2 B ≠ eucToR2 tip := eucToR2_eq_iff.not.mpr hB_ne_tip
    rw [dif_neg hPQ'] at honB honTip ⊢
    rw [dif_neg hBT']
    exact congrArg some (canonLine_eq_of_onLine honB honTip hBT')

end GeoLib.Mathlib
