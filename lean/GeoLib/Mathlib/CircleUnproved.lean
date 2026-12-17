import GeoLib.Mathlib.OrderUnproved

/-!
# GeoLib.Mathlib.CircleUnproved — Circle & Cyclic-Quad Orientation `UnprovedStatements` on `E2`

Proves the 10 circle / tangent / cyclic-quad orientation fields of
`GeoLib.UnprovedStatements E2` for Issue #168.
-/

namespace GeoLib.Mathlib

open GeoLib.Model.R2

-- ── Helpers ───────────────────────────────────────────────────────────────────

private lemma normSq_eq_sq_distR2 (P Q : R2) :
    normSq (vsub P Q) = distR2 P Q ^ 2 := by
  dsimp only [distR2, vnorm]
  exact (Real.sq_sqrt (normSq_nonneg _)).symm

private lemma lt_of_normSq_lt {P O : R2} {r : ℝ} (hr : 0 ≤ r)
    (h : normSq (vsub P O) < r ^ 2) : distR2 P O < r := by
  have h1 : distR2 P O ^ 2 < r ^ 2 := by rw [← normSq_eq_sq_distR2]; exact h
  nlinarith [distR2_nonneg P O]

private lemma line_circle_normSq_formula (U V P O : R2) {t : ℝ}
    (hU : normSq (vsub U O) = normSq (vsub V O))
    (hPx : P.1 = U.1 + t * (V.1 - U.1)) (hPy : P.2 = U.2 + t * (V.2 - U.2)) :
    normSq (vsub P O) = normSq (vsub U O) + t * (t - 1) * normSq (vsub V U) := by
  rw [show P = (P.1, P.2) from rfl, hPx, hPy]
  unfold normSq vsub at hU ⊢; dsimp only at hU ⊢
  linear_combination -t * hU

-- ── 10 Circle & Cyclic Orientation Lemmas ─────────────────────────────────────

lemma u_chord_between_incircle (U V X : E2) (W : GeoLib.EuclidGeom.Circle E2)
    (h1 : GeoLib.onCircle U W) (h2 : GeoLib.onCircle V W) (h3 : GeoLib.between U X V) :
    GeoLib.inCircle X W := by
  obtain ⟨t, ht0, ht1, hX, hUV⟩ := h3
  have hXx : (eucToR2 X).1 = (eucToR2 U).1 + t * ((eucToR2 V).1 - (eucToR2 U).1) := congrArg Prod.fst hX
  have hXy : (eucToR2 X).2 = (eucToR2 U).2 + t * ((eucToR2 V).2 - (eucToR2 U).2) := congrArg Prod.snd hX
  have hU_sq : normSq (vsub (eucToR2 U) W.center) = W.radius ^ 2 := by
    rw [normSq_eq_sq_distR2]; exact congrArg (· ^ 2) h1
  have hV_sq : normSq (vsub (eucToR2 V) W.center) = W.radius ^ 2 := by
    rw [normSq_eq_sq_distR2]; exact congrArg (· ^ 2) h2
  have hform := line_circle_normSq_formula (eucToR2 U) (eucToR2 V) (eucToR2 X) W.center
    (hU_sq.trans hV_sq.symm) hXx hXy
  have hVU_pos : 0 < normSq (vsub (eucToR2 V) (eucToR2 U)) := normSq_pos_of_ne (vsub_ne_zero hUV.symm)
  have ht_neg : t * (t - 1) < 0 := mul_neg_of_pos_of_neg ht0 (by linarith)
  have hX_lt : normSq (vsub (eucToR2 X) W.center) < W.radius ^ 2 := by
    rw [hform, hU_sq]
    nlinarith [mul_neg_of_neg_of_pos ht_neg hVU_pos]
  have hR_nonneg : 0 ≤ W.radius := by
    have : distR2 (eucToR2 U) W.center = W.radius := h1
    linarith [distR2_nonneg (eucToR2 U) W.center]
  exact lt_of_normSq_lt hR_nonneg hX_lt

lemma u_col_inc_onc2_between (U V P : E2) (W : GeoLib.EuclidGeom.Circle E2)
    (h1 : ¬GeoLib.same_point U V) (h2 : GeoLib.onCircle U W) (h3 : GeoLib.onCircle V W)
    (h4 : GeoLib.coll U V P) (h5 : GeoLib.inCircle P W) :
    GeoLib.between U P V := by
  have hUV' : eucToR2 U ≠ eucToR2 V := fun h => h1 (eucToR2_injective h)
  have hcoll : collR2 (eucToR2 V) (eucToR2 U) (eucToR2 P) := by
    change vcross (vsub (eucToR2 V) (eucToR2 U)) (vsub (eucToR2 P) (eucToR2 U)) = 0 at h4
    change vcross (vsub (eucToR2 U) (eucToR2 V)) (vsub (eucToR2 P) (eucToR2 V)) = 0
    unfold vcross vsub at h4 ⊢; dsimp only at h4 ⊢; linarith
  obtain ⟨t, ht⟩ := coll_exists_scalar hcoll hUV'.symm
  have hPx : (eucToR2 P).1 = (eucToR2 U).1 + t * ((eucToR2 V).1 - (eucToR2 U).1) := by
    have h := congrArg Prod.fst ht; unfold vsub vsmul at h; dsimp only at h; linarith
  have hPy : (eucToR2 P).2 = (eucToR2 U).2 + t * ((eucToR2 V).2 - (eucToR2 U).2) := by
    have h := congrArg Prod.snd ht; unfold vsub vsmul at h; dsimp only at h; linarith
  have hU_sq : normSq (vsub (eucToR2 U) W.center) = W.radius ^ 2 := by
    rw [normSq_eq_sq_distR2]; exact congrArg (· ^ 2) h2
  have hV_sq : normSq (vsub (eucToR2 V) W.center) = W.radius ^ 2 := by
    rw [normSq_eq_sq_distR2]; exact congrArg (· ^ 2) h3
  have hP_lt : normSq (vsub (eucToR2 P) W.center) < W.radius ^ 2 := by
    rw [normSq_eq_sq_distR2]
    have hP_nonneg : 0 ≤ distR2 (eucToR2 P) W.center := distR2_nonneg _ _
    have hlt : distR2 (eucToR2 P) W.center < W.radius := h5
    nlinarith
  have hform := line_circle_normSq_formula (eucToR2 U) (eucToR2 V) (eucToR2 P) W.center
    (hU_sq.trans hV_sq.symm) hPx hPy
  have hVU_pos : 0 < normSq (vsub (eucToR2 V) (eucToR2 U)) := normSq_pos_of_ne (vsub_ne_zero hUV'.symm)
  have ht_neg : t * (t - 1) < 0 := by nlinarith
  have ht0 : 0 < t := by nlinarith
  have ht1 : t < 1 := by nlinarith
  change betweenR2 (eucToR2 U) (eucToR2 P) (eucToR2 V)
  refine ⟨t, ht0, ht1, ?_, hUV'⟩
  ext <;> dsimp only <;> [exact hPx; exact hPy]

lemma u_line_circle_two_points (U V X : E2) (W : GeoLib.EuclidGeom.Circle E2)
    (h1 : ¬GeoLib.same_point U V) (h2 : GeoLib.coll U V X)
    (h3 : GeoLib.onCircle U W) (h4 : GeoLib.onCircle V W) (h5 : GeoLib.onCircle X W) :
    GeoLib.same_point U X ∨ GeoLib.same_point V X := by
  have hUV' : eucToR2 U ≠ eucToR2 V := fun h => h1 (eucToR2_injective h)
  have hcoll : collR2 (eucToR2 V) (eucToR2 U) (eucToR2 X) := by
    change vcross (vsub (eucToR2 V) (eucToR2 U)) (vsub (eucToR2 X) (eucToR2 U)) = 0 at h2
    change vcross (vsub (eucToR2 U) (eucToR2 V)) (vsub (eucToR2 X) (eucToR2 V)) = 0
    unfold vcross vsub at h2 ⊢; dsimp only at h2 ⊢; linarith
  obtain ⟨t, ht⟩ := coll_exists_scalar hcoll hUV'.symm
  have hXx : (eucToR2 X).1 = (eucToR2 U).1 + t * ((eucToR2 V).1 - (eucToR2 U).1) := by
    have h := congrArg Prod.fst ht; unfold vsub vsmul at h; dsimp only at h; linarith
  have hXy : (eucToR2 X).2 = (eucToR2 U).2 + t * ((eucToR2 V).2 - (eucToR2 U).2) := by
    have h := congrArg Prod.snd ht; unfold vsub vsmul at h; dsimp only at h; linarith
  have hU_sq : normSq (vsub (eucToR2 U) W.center) = W.radius ^ 2 := by
    rw [normSq_eq_sq_distR2]; exact congrArg (· ^ 2) h3
  have hV_sq : normSq (vsub (eucToR2 V) W.center) = W.radius ^ 2 := by
    rw [normSq_eq_sq_distR2]; exact congrArg (· ^ 2) h4
  have hX_sq : normSq (vsub (eucToR2 X) W.center) = W.radius ^ 2 := by
    rw [normSq_eq_sq_distR2]; exact congrArg (· ^ 2) h5
  have hform := line_circle_normSq_formula (eucToR2 U) (eucToR2 V) (eucToR2 X) W.center
    (hU_sq.trans hV_sq.symm) hXx hXy
  have hVU_pos : 0 < normSq (vsub (eucToR2 V) (eucToR2 U)) := normSq_pos_of_ne (vsub_ne_zero hUV'.symm)
  have ht01 : t * (t - 1) = 0 := by
    have hprod : t * (t - 1) * normSq (vsub (eucToR2 V) (eucToR2 U)) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right hVU_pos.ne'
  rcases mul_eq_zero.mp ht01 with rfl | ht1
  · rw [zero_mul, add_zero] at hXx hXy
    left; apply eucToR2_injective; ext <;> [exact hXx.symm; exact hXy.symm]
  · have ht_one : t = 1 := sub_eq_zero.mp ht1
    rw [ht_one, one_mul] at hXx hXy
    right; apply eucToR2_injective; ext <;> [linarith; linarith]

lemma u_onc2_mid_incircle (O U V M : E2) (W : GeoLib.EuclidGeom.Circle E2)
    (_h1 : GeoLib.isCentre O W) (h2 : ¬GeoLib.same_point U V)
    (h3 : GeoLib.onCircle U W) (h4 : GeoLib.onCircle V W) (h5 : GeoLib.midp M U V) :
    GeoLib.inCircle M W := by
  have hb : GeoLib.between U M V := by
    change midpR2 (eucToR2 M) (eucToR2 U) (eucToR2 V) at h5
    unfold midpR2 midpt at h5
    have hUV' : eucToR2 U ≠ eucToR2 V := fun h => h2 (eucToR2_injective h)
    refine ⟨1 / 2, by norm_num, by norm_num, ?_, hUV'⟩
    rw [h5]; ext <;> dsimp only <;> ring
  exact u_chord_between_incircle U V M W h3 h4 hb

lemma u_farthest_point_through_center (D H F G : E2)
    (h1 : GeoLib.between D H F) (h2 : GeoLib.cong D H G H)
    (h3 : GeoLib.gt (GeoLib.EuclidGeom.segLen D G) 0) :
    GeoLib.gt (GeoLib.EuclidGeom.segLen D F) (GeoLib.EuclidGeom.segLen F G) := by
  obtain ⟨t, ht0, ht1, hH, hDF⟩ := h1
  have hHx : (eucToR2 H).1 = (eucToR2 D).1 + t * ((eucToR2 F).1 - (eucToR2 D).1) := congrArg Prod.fst hH
  have hHy : (eucToR2 H).2 = (eucToR2 D).2 + t * ((eucToR2 F).2 - (eucToR2 D).2) := congrArg Prod.snd hH
  have hk : ∃ k : ℝ, 0 < k ∧ vsub (eucToR2 F) (eucToR2 H) = vsmul k (vsub (eucToR2 H) (eucToR2 D)) := by
    refine ⟨(1 - t) / t, div_pos (by linarith) ht0, ?_⟩
    ext <;> unfold vsub vsmul <;> dsimp only <;> field_simp <;> linarith
  obtain ⟨k, hk_pos, hFH⟩ := hk
  have hDF_eq : distR2 (eucToR2 D) (eucToR2 F) = (1 + k) * distR2 (eucToR2 H) (eucToR2 D) := by
    have hDF_v : vsub (eucToR2 F) (eucToR2 D) = vsmul (1 + k) (vsub (eucToR2 H) (eucToR2 D)) := by
      have hFx := congrArg Prod.fst hFH
      have hFy := congrArg Prod.snd hFH
      unfold vsub vsmul at hFx hFy; dsimp only at hFx hFy
      ext <;> unfold vsub vsmul <;> dsimp only <;> linarith
    rw [distR2_comm (eucToR2 D) (eucToR2 F)]
    dsimp only [distR2]; rw [hDF_v, vnorm_smul, abs_of_pos (by linarith)]
  have hDH_eq : distR2 (eucToR2 D) (eucToR2 H) = distR2 (eucToR2 G) (eucToR2 H) := h2
  have hDH_sq : normSq (vsub (eucToR2 H) (eucToR2 D)) = normSq (vsub (eucToR2 H) (eucToR2 G)) := by
    rw [normSq_eq_sq_distR2, normSq_eq_sq_distR2, distR2_comm (eucToR2 H) (eucToR2 D),
      distR2_comm (eucToR2 H) (eucToR2 G), hDH_eq]
  have hFG_sq : normSq (vsub (eucToR2 F) (eucToR2 G)) =
      (1 + k) ^ 2 * normSq (vsub (eucToR2 H) (eucToR2 D)) - k * normSq (vsub (eucToR2 D) (eucToR2 G)) := by
    have hFx := congrArg Prod.fst hFH
    have hFy := congrArg Prod.snd hFH
    unfold vsub vsmul at hFx hFy; dsimp only at hFx hFy
    unfold normSq vsub at hDH_sq ⊢; dsimp only at hDH_sq ⊢
    rw [show (eucToR2 F).1 = (eucToR2 H).1 + k * ((eucToR2 H).1 - (eucToR2 D).1) from by linarith,
        show (eucToR2 F).2 = (eucToR2 H).2 + k * ((eucToR2 H).2 - (eucToR2 D).2) from by linarith]
    linear_combination -(k + 1) * hDH_sq
  have hDG_pos : 0 < normSq (vsub (eucToR2 D) (eucToR2 G)) := by
    rw [normSq_eq_sq_distR2]; exact sq_pos_of_pos h3
  have hDF2 : normSq (vsub (eucToR2 D) (eucToR2 F)) =
      (1 + k) ^ 2 * normSq (vsub (eucToR2 H) (eucToR2 D)) := by
    rw [normSq_eq_sq_distR2, normSq_eq_sq_distR2, hDF_eq]; ring
  have h_sq_lt : distR2 (eucToR2 F) (eucToR2 G) ^ 2 < distR2 (eucToR2 D) (eucToR2 F) ^ 2 := by
    rw [← normSq_eq_sq_distR2, ← normSq_eq_sq_distR2, hFG_sq, hDF2]
    nlinarith [mul_pos hk_pos hDG_pos]
  change distR2 (eucToR2 F) (eucToR2 G) < distR2 (eucToR2 D) (eucToR2 F)
  nlinarith [distR2_nonneg (eucToR2 F) (eucToR2 G), distR2_nonneg (eucToR2 D) (eucToR2 F)]

private lemma tangent_line_eq_T {P T X : R2} {W : CircleR2}
    (hT_on : onCircleR2 T W)
    (hdot_PT : vdot (vsub T P) (vsub T W.center) = 0)
    (hPT' : P ≠ T) (hcoll : collR2 P T X) (hX_on : onCircleR2 X W) :
    X = T := by
  obtain ⟨s, hs⟩ := coll_exists_scalar hcoll hPT'
  have hXT_dot : vdot (vsub X T) (vsub T W.center) = 0 := by
    rw [hs]; unfold vdot vsmul; dsimp only
    have h0 : vdot (vsub P T) (vsub T W.center) = 0 := by
      unfold vdot vsub at hdot_PT ⊢; dsimp only at hdot_PT ⊢; linarith
    have heq : (s * (vsub P T).1) * (vsub T W.center).1 + (s * (vsub P T).2) * (vsub T W.center).2 =
        s * vdot (vsub P T) (vsub T W.center) := by unfold vdot; ring
    rw [heq, h0, mul_zero]
  have hpyth : normSq (vsub X W.center) = normSq (vsub X T) + normSq (vsub T W.center) := by
    unfold normSq; unfold vdot vsub at hXT_dot; unfold vsub; dsimp only at hXT_dot ⊢
    linear_combination 2 * hXT_dot
  have hX_sq : normSq (vsub X W.center) = W.radius ^ 2 := by
    rw [normSq_eq_sq_distR2]; exact congrArg (· ^ 2) hX_on
  have hT_sq : normSq (vsub T W.center) = W.radius ^ 2 := by
    rw [normSq_eq_sq_distR2]; exact congrArg (· ^ 2) hT_on
  have hXT_zero : normSq (vsub X T) = 0 := by linarith
  unfold normSq vsub at hXT_zero; dsimp only at hXT_zero
  exact Prod.ext (by nlinarith) (by nlinarith)

lemma u_tangent_secant_noncollinear (O P T A B : E2) (W : GeoLib.EuclidGeom.Circle E2)
    (_h1 : GeoLib.isCentre O W)
    (h2 : GeoLib.tangent (GeoLib.EuclidGeom.lineOf P T) W T)
    (h3 : GeoLib.onCircle A W) (h4 : GeoLib.onCircle B W) (h5 : GeoLib.between P A B) :
    GeoLib.ncoll P T A := by
  obtain ⟨hT_on, _, hperp⟩ := h2
  have hPT : P ≠ T := by
    intro hPT; subst hPT
    change perpR2 (lineOfR2 (eucToR2 P) (eucToR2 P)) (lineOfR2 W.center (eucToR2 P)) at hperp
    simp [lineOfR2, perpR2] at hperp
  have hPT' : eucToR2 P ≠ eucToR2 T := fun h => hPT (eucToR2_injective h)
  have hTW' : W.center ≠ eucToR2 T := by
    intro hTW
    change perpR2 (lineOfR2 (eucToR2 P) (eucToR2 T)) (lineOfR2 W.center (eucToR2 T)) at hperp
    rw [hTW] at hperp
    simp [lineOfR2, perpR2] at hperp
  have hdot_PT : vdot (vsub (eucToR2 T) (eucToR2 P)) (vsub (eucToR2 T) W.center) = 0 :=
    (perpR2_lineOf_iff hPT' hTW').mp hperp
  intro hcoll
  have hcoll_PTA : collR2 (eucToR2 P) (eucToR2 T) (eucToR2 A) := hcoll
  have hA_eq_T : eucToR2 A = eucToR2 T := tangent_line_eq_T hT_on hdot_PT hPT' hcoll_PTA h3
  obtain ⟨t, _, ht1, hA, hPB⟩ := h5
  have hcoll_PB : collR2 (eucToR2 P) (eucToR2 T) (eucToR2 B) := by
    rw [← hA_eq_T]
    change vcross (vsub (eucToR2 A) (eucToR2 P)) (vsub (eucToR2 B) (eucToR2 P)) = 0
    have hAx := congrArg Prod.fst hA
    have hAy := congrArg Prod.snd hA
    unfold vcross vsub; dsimp only
    linear_combination ((eucToR2 B).2 - (eucToR2 P).2) * hAx - ((eucToR2 B).1 - (eucToR2 P).1) * hAy
  have hB_eq_T : eucToR2 B = eucToR2 T := tangent_line_eq_T hT_on hdot_PT hPT' hcoll_PB h4
  have hAB : eucToR2 A = eucToR2 B := hA_eq_T.trans hB_eq_T.symm
  have hAx := congrArg Prod.fst hA
  have hAy := congrArg Prod.snd hA
  rw [hAB] at hAx hAy
  have h1t : 1 - t ≠ 0 := by linarith
  exact hPB (Prod.ext (mul_left_cancel₀ h1t (by linear_combination -hAx)) (mul_left_cancel₀ h1t (by linear_combination -hAy)))

-- ── Helper for cyclic quad orientation ────────────────────────────────────────

private lemma cyclic_quad_cross_relations (A B C D : E2) (W : GeoLib.EuclidGeom.Circle E2)
    (h1 : GeoLib.onCircle A W) (h2 : GeoLib.onCircle B W)
    (h3 : GeoLib.onCircle C W) (h4 : GeoLib.onCircle D W)
    (h5 : ¬GeoLib.sameSide_inclusive B D (GeoLib.EuclidGeom.lineOf A C)) :
    (∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
      t * vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 D) (eucToR2 A)) =
        s * vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) ∧
      t * vcross (vsub (eucToR2 D) (eucToR2 C)) (vsub (eucToR2 B) (eucToR2 C)) =
        (1 - s) * vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A))) ∧
    vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) ≠ 0 := by
  have hAC : A ≠ C := by
    intro hAC; apply h5
    change sameSideInclusiveR2 (eucToR2 B) (eucToR2 D) (lineOfR2 (eucToR2 A) (eucToR2 C))
    rw [congrArg eucToR2 hAC]; simp [lineOfR2, sameSideInclusiveR2]
  have hAC' : eucToR2 A ≠ eucToR2 C := fun h => hAC (eucToR2_injective h)
  change ¬ sameSideInclusiveR2 (eucToR2 B) (eucToR2 D) (lineOfR2 (eucToR2 A) (eucToR2 C)) at h5
  rw [sameSideInclusiveR2_lineOf_iff hAC'] at h5
  push_neg at h5
  set cB := vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 B) (eucToR2 A))
  set cD := vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 D) (eucToR2 A))
  have hcB_ne : cB ≠ 0 := fun hc => by rw [hc, zero_mul] at h5; exact lt_irrefl 0 h5
  have hcD_ne : cD ≠ 0 := fun hc => by rw [hc, mul_zero] at h5; exact lt_irrefl 0 h5
  have hden_ne : cB - cD ≠ 0 := by
    rcases lt_or_gt_of_ne hcB_ne with hB | hB <;> rcases lt_or_gt_of_ne hcD_ne with hD | hD <;> nlinarith
  set t := cB / (cB - cD)
  have ht0 : 0 < t := by
    dsimp only [t]
    rcases lt_or_gt_of_ne hcB_ne with hB | hB <;> rcases lt_or_gt_of_ne hcD_ne with hD | hD
    · exfalso; nlinarith
    · exact div_pos_of_neg_of_neg hB (by linarith)
    · exact div_pos hB (by linarith)
    · exfalso; nlinarith
  have ht1 : t < 1 := by
    dsimp only [t]
    rcases lt_or_gt_of_ne hcB_ne with hB | hB <;> rcases lt_or_gt_of_ne hcD_ne with hD | hD
    · exfalso; nlinarith
    · rw [div_lt_iff_of_neg (by linarith)]; linarith
    · rw [div_lt_one (by linarith)]; linarith
    · exfalso; nlinarith
  set X : R2 := ((eucToR2 B).1 + t * ((eucToR2 D).1 - (eucToR2 B).1),
                 (eucToR2 B).2 + t * ((eucToR2 D).2 - (eucToR2 B).2))
  have hBD' : eucToR2 B ≠ eucToR2 D := by
    intro hBD; dsimp only [cB, cD] at h5; rw [hBD] at h5
    exact absurd h5 (not_lt_of_ge (mul_self_nonneg _))
  have hbBXD : GeoLib.between B (r2ToEuc X) D := by
    change betweenR2 (eucToR2 B) (eucToR2 (r2ToEuc X)) (eucToR2 D)
    rw [eucToR2_r2ToEuc]
    exact ⟨t, ht0, ht1, rfl, hBD'⟩
  have hX_in : GeoLib.inCircle (r2ToEuc X) W :=
    u_chord_between_incircle B D (r2ToEuc X) W h2 h4 hbBXD
  have hX_coll : GeoLib.coll A C (r2ToEuc X) := by
    change vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 (r2ToEuc X)) (eucToR2 A)) = 0
    rw [eucToR2_r2ToEuc]
    have hden' : cB - cD ≠ 0 := hden_ne
    dsimp only [X, t, cB, cD] at hden' ⊢; unfold vcross vsub at hden' ⊢; dsimp only at hden' ⊢
    field_simp [hden']; ring
  have hbAXC : GeoLib.between A (r2ToEuc X) C :=
    u_col_inc_onc2_between A C (r2ToEuc X) W hAC h1 h3 hX_coll hX_in
  obtain ⟨s, hs0, hs1, hX_AC, _⟩ := hbAXC
  rw [eucToR2_r2ToEuc] at hX_AC
  have hXx1 : X.1 = (eucToR2 A).1 + s * ((eucToR2 C).1 - (eucToR2 A).1) := congrArg Prod.fst hX_AC
  have hXy1 : X.2 = (eucToR2 A).2 + s * ((eucToR2 C).2 - (eucToR2 A).2) := congrArg Prod.snd hX_AC
  have h1_rel : t * vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 D) (eucToR2 A)) =
      s * vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) := by
    unfold vcross vsub; dsimp only [X] at hXx1 hXy1 ⊢
    linear_combination ((eucToR2 B).1 - (eucToR2 A).1) * hXy1 - ((eucToR2 B).2 - (eucToR2 A).2) * hXx1
  have h2_rel : t * vcross (vsub (eucToR2 D) (eucToR2 C)) (vsub (eucToR2 B) (eucToR2 C)) =
      (1 - s) * vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) := by
    unfold vcross vsub; dsimp only [X] at hXx1 hXy1 ⊢
    linear_combination -((eucToR2 B).1 - (eucToR2 C).1) * hXy1 + ((eucToR2 B).2 - (eucToR2 C).2) * hXx1
  refine ⟨⟨s, t, hs0, hs1, ht0, ht1, h1_rel, h2_rel⟩, ?_⟩
  intro hc; apply hcB_ne
  dsimp only [cB]; unfold vcross vsub at hc ⊢; dsimp only at hc ⊢; linarith

lemma u_cyclic_quad_orientation_negative (A B C D : E2) (W : GeoLib.EuclidGeom.Circle E2)
    (h1 : GeoLib.onCircle A W) (h2 : GeoLib.onCircle B W)
    (h3 : GeoLib.onCircle C W) (h4 : GeoLib.onCircle D W)
    (h5 : ¬GeoLib.sameSide_inclusive B D (GeoLib.EuclidGeom.lineOf A C))
    (h6 : ¬GeoLib.ccw A B C) :
    GeoLib.ccw A D B := by
  obtain ⟨⟨s, t, hs0, _, ht0, _, hrel, _⟩, hne⟩ := cyclic_quad_cross_relations A B C D W h1 h2 h3 h4 h5
  have hneg : vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) < 0 := by
    change ¬ (0 < vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A))) at h6
    exact lt_of_le_of_ne (not_lt.mp h6) hne
  have h_adb : vcross (vsub (eucToR2 D) (eucToR2 A)) (vsub (eucToR2 B) (eucToR2 A)) =
      -vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 D) (eucToR2 A)) := by
    unfold vcross; ring
  change 0 < vcross (vsub (eucToR2 D) (eucToR2 A)) (vsub (eucToR2 B) (eucToR2 A))
  rw [h_adb]; nlinarith [mul_neg_of_pos_of_neg hs0 hneg]

lemma u_cyclic_quad_orientation_negative_other (A B C D : E2) (W : GeoLib.EuclidGeom.Circle E2)
    (h1 : GeoLib.onCircle A W) (h2 : GeoLib.onCircle B W)
    (h3 : GeoLib.onCircle C W) (h4 : GeoLib.onCircle D W)
    (h5 : ¬GeoLib.sameSide_inclusive B D (GeoLib.EuclidGeom.lineOf A C))
    (h6 : ¬GeoLib.ccw A B C) :
    GeoLib.ccw C B D := by
  obtain ⟨⟨s, t, _, hs1, ht0, _, _, hrel⟩, hne⟩ := cyclic_quad_cross_relations A B C D W h1 h2 h3 h4 h5
  have hneg : vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) < 0 := by
    change ¬ (0 < vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A))) at h6
    exact lt_of_le_of_ne (not_lt.mp h6) hne
  have h_cbd : vcross (vsub (eucToR2 B) (eucToR2 C)) (vsub (eucToR2 D) (eucToR2 C)) =
      -vcross (vsub (eucToR2 D) (eucToR2 C)) (vsub (eucToR2 B) (eucToR2 C)) := by
    unfold vcross; ring
  change 0 < vcross (vsub (eucToR2 B) (eucToR2 C)) (vsub (eucToR2 D) (eucToR2 C))
  rw [h_cbd]; nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < 1 - s) hneg]

lemma u_cyclic_quad_orientation_positive (A B C D : E2) (W : GeoLib.EuclidGeom.Circle E2)
    (h1 : GeoLib.onCircle A W) (h2 : GeoLib.onCircle B W)
    (h3 : GeoLib.onCircle C W) (h4 : GeoLib.onCircle D W)
    (h5 : ¬GeoLib.sameSide_inclusive B D (GeoLib.EuclidGeom.lineOf A C))
    (h6 : GeoLib.ccw A B C) :
    GeoLib.ccw A B D := by
  obtain ⟨⟨s, t, hs0, _, ht0, _, hrel, _⟩, _⟩ := cyclic_quad_cross_relations A B C D W h1 h2 h3 h4 h5
  have hpos : 0 < vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) := h6
  change 0 < vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 D) (eucToR2 A))
  nlinarith [mul_pos hs0 hpos]

lemma u_cyclic_quad_orientation_positive_other (A B C D : E2) (W : GeoLib.EuclidGeom.Circle E2)
    (h1 : GeoLib.onCircle A W) (h2 : GeoLib.onCircle B W)
    (h3 : GeoLib.onCircle C W) (h4 : GeoLib.onCircle D W)
    (h5 : ¬GeoLib.sameSide_inclusive B D (GeoLib.EuclidGeom.lineOf A C))
    (h6 : GeoLib.ccw A B C) :
    GeoLib.ccw C D B := by
  obtain ⟨⟨s, t, _, hs1, ht0, _, _, hrel⟩, _⟩ := cyclic_quad_cross_relations A B C D W h1 h2 h3 h4 h5
  have hpos : 0 < vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) := h6
  change 0 < vcross (vsub (eucToR2 D) (eucToR2 C)) (vsub (eucToR2 B) (eucToR2 C))
  nlinarith [mul_pos (by linarith : 0 < 1 - s) hpos]

end GeoLib.Mathlib
