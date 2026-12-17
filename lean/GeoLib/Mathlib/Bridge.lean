import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Side
import GeoLib.Model.R2

/-!
# GeoLib.Mathlib.Bridge — Semantic Bridge from `GeoLib` to Mathlib4 `EuclideanSpace ℝ (Fin 2)`

Establishes the standard Mathlib4 Euclidean plane model `E2 := EuclideanSpace ℝ (Fin 2)`
with:
1. Point equivalence `eucToR2 : E2 ≃ R2` (`r2ToEuc : R2 ≃ E2`) preserving distances and inner products;
2. `instance instEuclidGeomE2 : GeoLib.EuclidGeom E2` (transported from `GeoLib.Model.R2`);
3. Bidirectional equivalence lemmas (`iff` / `=`) mapping `GeoLib` predicates/metrics to native
   Mathlib4 Euclidean geometry (`dist`, `Collinear ℝ`, `Sbtw ℝ`, `Wbtw ℝ`, `Metric.sphere`,
   `EuclideanGeometry.angle`).

Strictly isolated from `GeoLib` (`Basic` / `Predicates` / `Builtins` / `Statements` / `Proofs`):
only `GeoLibMathlib` imports `GeoLib` + `Mathlib.Geometry.*`, never vice versa (#166).
-/

namespace GeoLib.Mathlib

open GeoLib.Model.R2
open scoped RealInnerProductSpace

/-- Standard 2D Euclidean space in Mathlib4. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Map `EuclideanSpace ℝ (Fin 2)` to `R2 := ℝ × ℝ`. -/
def eucToR2 (p : E2) : R2 := (p 0, p 1)

/-- Map `R2 := ℝ × ℝ` to `EuclideanSpace ℝ (Fin 2)`. -/
def r2ToEuc (p : R2) : E2 := !₂[p.1, p.2]

@[simp]
lemma eucToR2_r2ToEuc (p : R2) : eucToR2 (r2ToEuc p) = p := by
  ext <;> simp [eucToR2, r2ToEuc]

@[simp]
lemma r2ToEuc_eucToR2 (p : E2) : r2ToEuc (eucToR2 p) = p := by
  ext i
  fin_cases i <;> simp [eucToR2, r2ToEuc]

lemma eucToR2_injective : Function.Injective eucToR2 := by
  intro a b h
  have := congrArg r2ToEuc h
  simpa using this

lemma r2ToEuc_injective : Function.Injective r2ToEuc := by
  intro a b h
  have := congrArg eucToR2 h
  simpa using this

@[simp]
lemma eucToR2_eq_iff {a b : E2} : eucToR2 a = eucToR2 b ↔ a = b :=
  eucToR2_injective.eq_iff

@[simp]
lemma r2ToEuc_eq_iff {a b : R2} : r2ToEuc a = r2ToEuc b ↔ a = b :=
  r2ToEuc_injective.eq_iff

lemma r2ToEuc_eq_euc_iff {a : R2} {b : E2} : r2ToEuc a = b ↔ a = eucToR2 b := by
  constructor <;> rintro rfl <;> simp

lemma eucToR2_vsub (A B : E2) :
    vsub (eucToR2 A) (eucToR2 B) = eucToR2 (A - B) := by
  ext <;> simp [vsub, eucToR2]

lemma dist_eq_distR2 (A B : E2) :
    dist A B = distR2 (eucToR2 A) (eucToR2 B) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [distR2, vnorm, normSq, vsub, eucToR2, Real.dist_eq, sq_abs]

lemma inner_eq_vdot (u v : E2) :
    @inner ℝ E2 _ u v = vdot (eucToR2 u) (eucToR2 v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  simp [vdot, eucToR2, mul_comm]

-- ── 1. `EuclidGeom E2` Instance ───────────────────────────────────────────────

noncomputable instance instEuclidGeomE2 : GeoLib.EuclidGeom E2 where
  Line := LineR2
  Ray := RayR2
  Circle := CircleR2
  Transform := Similarity2D

  lineOf A B := lineOfR2 (eucToR2 A) (eucToR2 B)
  rayOf A B := rayOfR2 (eucToR2 A) (eucToR2 B)
  rayToLine := rayToLineR2
  validLineP L := L.isSome

  segLen A B := distR2 (eucToR2 A) (eucToR2 B)
  angMeasure A B C := angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)
  dangMeasure A B C := dangMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)
  arcMeasure W P Q := arcMeasureR2 W (eucToR2 P) (eucToR2 Q)
  triArea A B C := triAreaR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)
  quadArea A B C D := quadAreaR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D)
  ptLineDist P L := ptLineDistR2 (eucToR2 P) L
  dlen A B C D := dlenR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D)
  segRatio A B C D := segRatioR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D)
  circleArea := circleAreaR2
  circumference := circumferenceR2

  betweenP A B C := betweenR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)
  ccwP A B C := ccwR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)
  collP A B C := collR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)
  outP A B C := outR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)
  onLineP P L := onLineR2 (eucToR2 P) L
  onRayP P R := onRayR2 (eucToR2 P) R
  onCircleP P W := onCircleR2 (eucToR2 P) W
  inCircleP P W := inCircleR2 (eucToR2 P) W
  outCircleP P W := outCircleR2 (eucToR2 P) W
  isCentreP O W := eucToR2 O = W.center
  sameCircleP W1 W2 := W1 = W2
  congCircleP W1 W2 := W1.radius = W2.radius
  simCircleP _ _ := True
  paraP := paraR2
  paraStrictP := paraStrictR2
  perpP := perpR2
  sameSideP A B L := sameSideR2 (eucToR2 A) (eucToR2 B) L
  sameSideInclusiveP A B L := sameSideInclusiveR2 (eucToR2 A) (eucToR2 B) L
  osP A B C D := osR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D)
  tsP A B C D := tsR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D)
  tangentP L W P := tangentR2 L W (eucToR2 P)
  interiorP X A B C := interiorR2 (eucToR2 X) (eucToR2 A) (eucToR2 B) (eucToR2 C)
  exteriorP X A B C := exteriorR2 (eucToR2 X) (eucToR2 A) (eucToR2 B) (eucToR2 C)
  exteriorInclusiveP X A B C := exteriorInclusiveR2 (eucToR2 X) (eucToR2 A) (eucToR2 B) (eucToR2 C)
  cyclicOrderedP A B C D := cyclicOrderedR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D)
  midpP M A B := midpR2 (eucToR2 M) (eucToR2 A) (eucToR2 B)
  congtriP A B C D E F := congtriR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) (eucToR2 E) (eucToR2 F)
  simtriP A B C D E F := simtriR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) (eucToR2 E) (eucToR2 F)
  isPerpBisectorP L A B := isPerpBisectorR2 L (eucToR2 A) (eucToR2 B)
  isAngleBisectorP L A B C := isAngleBisectorR2 L (eucToR2 A) (eucToR2 B) (eucToR2 C)
  isAngleBisectorRayP R A B C := isAngleBisectorRayR2 R (eucToR2 A) (eucToR2 B) (eucToR2 C)
  reflectionP Q P L := reflectionR2 (eucToR2 Q) (eucToR2 P) L
  alternateInteriorP A B C D E F L := alternateInteriorR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) (eucToR2 E) (eucToR2 F) L
  correspondingP A B C D E F L := correspondingR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) (eucToR2 E) (eucToR2 F) L
  sameSideInteriorP A B C D E F L := sameSideInteriorR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) (eucToR2 E) (eucToR2 F) L
  adjacentSupplementaryP A B C D E F := adjacentSupplementaryR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D) (eucToR2 E) (eucToR2 F)
  simpleQuadP A B C D := convexQuadR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D)
  convexQuadP A B C D := convexQuadR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D)
  parallelogramP A B C D := parallelogramR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D)
  rectangleP A B C D := rectangleR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D)
  rhombusP A B C D := rhombusR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D)
  squareP A B C D := squareR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D)
  trapezoidP A B C D := trapezoidR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) (eucToR2 D)

  isometryP T := T.scale = 1
  orientationPreservingP T := T.refl = false
  orientationReversingP T := T.refl = true
  pointImageP Q T P := eucToR2 Q = T.apply (eucToR2 P)
  lineImageP L' T L := L' = T.applyLine L
  circleImageP W' T W := W' = T.applyCircle W
  reflectionTransformP T L := T.scale = 1 ∧ T.refl = true ∧ ∀ P, onLineR2 P L → T.apply P = P
  rotationAboutP T O := T.scale = 1 ∧ T.refl = false ∧ T.apply (eucToR2 O) = eucToR2 O
  translationTransformP T := T.scale = 1 ∧ T.rc = 1 ∧ T.rs = 0 ∧ T.refl = false
  radiusHomothetyP T O A B := T.rc = 1 ∧ T.rs = 0 ∧ T.refl = false ∧ T.apply (eucToR2 O) = eucToR2 O ∧ distR2 (T.apply (eucToR2 A)) (eucToR2 O) = distR2 (eucToR2 B) (eucToR2 O)
  compositionOfP U T1 T2 := U = T1.comp T2
  inverseOfP U T := U = T.inv

-- ── 2. Native Mathlib4 Predicate & Metric Bridge Lemmas ───────────────────────

lemma segLen_eq_dist (A B : E2) : GeoLib.EuclidGeom.segLen A B = dist A B :=
  (dist_eq_distR2 A B).symm

lemma onCircle_iff_mem_sphere (A : E2) (W : GeoLib.EuclidGeom.Circle E2) :
    GeoLib.onCircle A W ↔ A ∈ Metric.sphere (r2ToEuc W.center) W.radius := by
  change onCircleR2 (eucToR2 A) W ↔ dist A (r2ToEuc W.center) = W.radius
  rw [dist_eq_distR2, eucToR2_r2ToEuc]
  rfl

lemma angMeasure_eq_angle_deg {A B C : E2} (hAB : A ≠ B) (hCB : C ≠ B) :
    GeoLib.EuclidGeom.angMeasure A B C = EuclideanGeometry.angle A B C * (180 / Real.pi) := by
  have hAB' : eucToR2 A ≠ eucToR2 B := fun h => hAB (eucToR2_injective h)
  have hCB' : eucToR2 C ≠ eucToR2 B := fun h => hCB (eucToR2_injective h)
  change angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) = _
  unfold angMeasureR2
  rw [if_neg (by push_neg; exact ⟨hAB', hCB'.symm⟩)]
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  simp only [vsub_eq_sub, ← dist_eq_distR2, dist_eq_norm, inner_eq_vdot, eucToR2_vsub]

lemma coll_iff_collinear (A B C : E2) :
    GeoLib.coll A B C ↔ Collinear ℝ ({A, B, C} : Set E2) := by
  change collR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) ↔ Collinear ℝ ({A, B, C} : Set E2)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · intro h
    by_cases hAB : A = B
    · refine ⟨A, C - A, ?_⟩
      intro p hp
      rcases hp with rfl | rfl | hp
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hAB]⟩
      · rw [Set.mem_singleton_iff] at hp; rw [hp]; exact ⟨1, by simp⟩
    · refine ⟨A, B - A, ?_⟩
      intro p hp
      rcases hp with rfl | rfl | hp
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · rw [Set.mem_singleton_iff] at hp; rw [hp]
        have hvc : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) = 0 := by
          simpa [collR2, vcross, vsub, eucToR2] using h
        have hne : B 0 - A 0 ≠ 0 ∨ B 1 - A 1 ≠ 0 := by
          by_contra h0; push_neg at h0
          apply hAB; ext i; fin_cases i
          · exact sub_eq_zero.mp h0.1 |>.symm
          · exact sub_eq_zero.mp h0.2 |>.symm
        rcases hne with hx | hy
        · refine ⟨(C 0 - A 0) / (B 0 - A 0), ?_⟩
          ext i; fin_cases i
          · simp [smul_eq_mul, vadd_eq_add]; field_simp
          · simp [smul_eq_mul, vadd_eq_add]; field_simp; linear_combination hvc
        · refine ⟨(C 1 - A 1) / (B 1 - A 1), ?_⟩
          ext i; fin_cases i
          · simp [smul_eq_mul, vadd_eq_add]; field_simp; linear_combination -hvc
          · simp [smul_eq_mul, vadd_eq_add]; field_simp
  · rintro ⟨p0, v, hv⟩
    obtain ⟨tA, rfl⟩ := hv A (by simp)
    obtain ⟨tB, rfl⟩ := hv B (by simp)
    obtain ⟨tC, rfl⟩ := hv C (by simp)
    unfold collR2 vcross vsub eucToR2
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

lemma between_iff_sbtw (A M B : E2) :
    GeoLib.between A M B ↔ Sbtw ℝ A M B := by
  change betweenR2 (eucToR2 A) (eucToR2 M) (eucToR2 B) ↔ Sbtw ℝ A M B
  unfold betweenR2 Sbtw Wbtw affineSegment
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ht0, ht1, hM, hAB⟩
    have hAB' : A ≠ B := fun h => hAB (congrArg eucToR2 h)
    have hM' : AffineMap.lineMap A B t = M := by
      ext i; fin_cases i
      · have h0 := congrArg Prod.fst hM
        simp only [eucToR2] at h0
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        show (1 - t) * A 0 + t * B 0 = M 0; linarith
      · have h1 := congrArg Prod.snd hM
        simp only [eucToR2] at h1
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        show (1 - t) * A 1 + t * B 1 = M 1; linarith
    refine ⟨⟨t, ⟨ht0.le, ht1.le⟩, hM'⟩, ?_, ?_⟩
    · intro hMA
      rw [hMA] at hM'
      apply hAB'
      ext i; fin_cases i
      · have := congrArg (fun p : E2 => p 0) hM'
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
        have hmul : t * (B 0 - A 0) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ht0.ne') |>.symm
      · have := congrArg (fun p : E2 => p 1) hM'
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
        have hmul : t * (B 1 - A 1) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ht0.ne') |>.symm
    · intro hMB
      rw [hMB] at hM'
      apply hAB'
      ext i; fin_cases i
      · have := congrArg (fun p : E2 => p 0) hM'
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
        have hmul : (1 - t) * (B 0 - A 0) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_pos.mpr ht1).ne') |>.symm
      · have := congrArg (fun p : E2 => p 1) hM'
        simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
        have hmul : (1 - t) * (B 1 - A 1) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_pos.mpr ht1).ne') |>.symm
  · rintro ⟨⟨t, ⟨ht0, ht1⟩, hM⟩, hMA, hMB⟩
    have ht0' : 0 < t := lt_of_le_of_ne ht0 (by
      rintro rfl; apply hMA; simp at hM; exact hM.symm)
    have ht1' : t < 1 := lt_of_le_of_ne ht1 (by
      rintro rfl; apply hMB; simp at hM; exact hM.symm)
    have hAB : eucToR2 A ≠ eucToR2 B := by
      intro h; have h' := eucToR2_injective h; subst h'
      apply hMA; simp [AffineMap.lineMap_apply_module] at hM; exact hM.symm
    refine ⟨t, ht0', ht1', ?_, hAB⟩
    ext
    · have := congrArg (fun p : E2 => p 0) hM
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
      simp only [eucToR2]; linarith
    · have := congrArg (fun p : E2 => p 1) hM
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
      simp only [eucToR2]; linarith

end GeoLib.Mathlib
