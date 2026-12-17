import GeoLib.Mathlib.OrderUnproved

/-!
# GeoLib.Mathlib.AngleUnproved — Angle, Interior, Parallelogram, and Cevian `UnprovedStatements` on `E2`

Proves the 11 angle / triangle-interior / parallelogram / cevian fields of
`GeoLib.UnprovedStatements E2` for Issue #168.
-/

namespace GeoLib.Mathlib

open GeoLib.Model.R2

private lemma lineOfR2_self_none (p : R2) : lineOfR2 p p = none := by
  simp [lineOfR2]

private lemma sameSide_lineOf_ne_E2 {P Q A B : E2}
    (h : GeoLib.sameSide P Q (GeoLib.EuclidGeom.lineOf A B)) : A ≠ B := by
  intro hAB
  change sameSideR2 (eucToR2 P) (eucToR2 Q) (lineOfR2 (eucToR2 A) (eucToR2 B)) at h
  rw [congrArg eucToR2 hAB, lineOfR2_self_none] at h
  exact h

private lemma ncoll_between_ne_E2 {A B C D : E2}
    (h1 : GeoLib.ncoll A B C) (h2 : GeoLib.between B D C) : A ≠ D := by
  intro hAD; apply h1
  have hb : GeoLib.coll B A C := GeoLib.Builtins.between_coll (hAD ▸ h2)
  change vcross (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 C) (eucToR2 B)) = 0 at hb
  change vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) = 0
  unfold vcross vsub at hb ⊢; dsimp only at hb ⊢; linarith

-- ── Helper: strict monotonicity of `Real.cos` on `[0, π]` via `angMeasureR2` ──

private lemma cosDeg_angMeasureR2_lt_of_gt {A B C D E F : R2}
    (hAB : A ≠ B) (hCB : C ≠ B) (hDE : D ≠ E) (hFE : F ≠ E)
    (hgt : angMeasureR2 A B C > angMeasureR2 D E F) :
    GeoLib.cosDeg (angMeasureR2 A B C) < GeoLib.cosDeg (angMeasureR2 D E F) := by
  have h1_lo := angMeasureR2_nonneg hAB hCB
  have h1_hi := angMeasureR2_le_180 hAB hCB
  have h2_lo := angMeasureR2_nonneg hDE hFE
  have h2_hi := angMeasureR2_le_180 hDE hFE
  have hpi := Real.pi_pos
  have hr1 : GeoLib.degToRad (angMeasureR2 A B C) ∈ Set.Icc 0 Real.pi := by
    unfold GeoLib.degToRad
    exact ⟨div_nonneg (mul_nonneg h1_lo (le_of_lt hpi)) (by norm_num),
      by rw [div_le_iff₀ (by norm_num)]; nlinarith⟩
  have hr2 : GeoLib.degToRad (angMeasureR2 D E F) ∈ Set.Icc 0 Real.pi := by
    unfold GeoLib.degToRad
    exact ⟨div_nonneg (mul_nonneg h2_lo (le_of_lt hpi)) (by norm_num),
      by rw [div_le_iff₀ (by norm_num)]; nlinarith⟩
  have hrlt : GeoLib.degToRad (angMeasureR2 D E F) < GeoLib.degToRad (angMeasureR2 A B C) := by
    unfold GeoLib.degToRad
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hgt hpi) (by norm_num)
  exact Real.strictAntiOn_cos hr2 hr1 hrlt

private lemma exterior_angle_gt_R2 {A B P X : R2}
    (hnc : ncollR2 A B P) (hb : betweenR2 A P X) :
    angMeasureR2 B A P < angMeasureR2 B P X := by
  have hAB : A ≠ B := fun h => hnc (by unfold collR2 vcross vsub; rw [h]; simp)
  have hAP : A ≠ P := fun h => hnc (by unfold collR2 vcross vsub; rw [h]; simp)
  have hBP : B ≠ P := fun h => hnc (by unfold collR2 vcross vsub; rw [h]; simp; ring)
  obtain ⟨k, hk, hPX⟩ : ∃ k : ℝ, 0 < k ∧ vsub X P = vsmul k (vsub P A) := by
    obtain ⟨t, ht0, ht1, hP, _⟩ := hb
    refine ⟨(1 - t) / t, div_pos (by linarith) ht0, ?_⟩
    have hPx : P.1 = A.1 + t * (X.1 - A.1) := congrArg Prod.fst hP
    have hPy : P.2 = A.2 + t * (X.2 - A.2) := congrArg Prod.snd hP
    ext <;> unfold vsub vsmul <;> dsimp only <;> field_simp <;> linarith
  have hPX_ne : X ≠ P := by
    intro h; rw [h] at hPX
    have h0 : vsub P P = (0, 0) := by ext <;> simp [vsub]
    rw [h0] at hPX
    have hPA_ne : vsub P A ≠ (0, 0) := vsub_ne_zero hAP.symm
    apply hPA_ne
    have hx := congrArg Prod.fst hPX
    have hy := congrArg Prod.snd hPX
    unfold vsmul at hx hy; dsimp only at hx hy
    ext
    · exact (mul_eq_zero.mp hx.symm).resolve_left hk.ne'
    · exact (mul_eq_zero.mp hy.symm).resolve_left hk.ne'
  by_contra! hle
  have hcos_le : GeoLib.cosDeg (angMeasureR2 B A P) ≤ GeoLib.cosDeg (angMeasureR2 B P X) := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact le_of_lt (cosDeg_angMeasureR2_lt_of_gt hAB.symm hAP.symm hBP hPX_ne hlt)
  rw [cosDeg_angMeasureR2 hAB.symm hAP.symm, cosDeg_angMeasureR2 hBP hPX_ne] at hcos_le
  unfold cosAngleVal at hcos_le
  set u := vsub P A
  set v := vsub B P
  have hBA : vsub B A = vadd v u := by
    ext <;> simp [vsub, vadd, u, v] <;> ring
  have hXP_norm : distR2 X P = k * distR2 P A := by
    dsimp only [distR2]; rw [hPX, vnorm_smul, abs_of_pos hk]
  have hvdot_XP : vdot (vsub B P) (vsub X P) = k * vdot (vsub B P) (vsub P A) := by
    rw [hPX]; unfold vdot vsmul; dsimp only; ring
  have hr : 0 < distR2 B P := distR2_pos_of_ne hBP
  have hs : 0 < distR2 P A := distR2_pos_of_ne hAP.symm
  have ht : 0 < distR2 B A := distR2_pos_of_ne hAB.symm
  rw [hXP_norm, hvdot_XP] at hcos_le
  have hcos_simp : vdot (vsub B A) u / (distR2 B A * distR2 P A) ≤ vdot v u / (distR2 B P * distR2 P A) := by
    dsimp only [u, v]
    have : k * vdot (vsub B P) (vsub P A) / (distR2 B P * (k * distR2 P A)) =
        vdot (vsub B P) (vsub P A) / (distR2 B P * distR2 P A) := by
      field_simp; ring
    linarith
  set x := vdot v u
  set r := distR2 B P
  set s := distR2 P A
  set t := distR2 B A
  have hvdot_BA : vdot (vsub B A) u = x + s ^ 2 := by
    rw [hBA]; dsimp only [x, s, distR2, vnorm, normSq, u, v]; unfold vdot vadd; dsimp only
    rw [Real.sq_sqrt (by unfold vsub; dsimp only; positivity)]; ring
  rw [hvdot_BA] at hcos_simp
  have hlt_main : x * t < (x + s ^ 2) * r := by
    have ht2 : t ^ 2 = r ^ 2 + 2 * x + s ^ 2 := by
      dsimp only [t, r, s, x, distR2, vnorm]
      rw [Real.sq_sqrt (normSq_nonneg _), Real.sq_sqrt (normSq_nonneg _), Real.sq_sqrt (normSq_nonneg _)]
      rw [hBA]; dsimp only [u, v]; unfold normSq vadd vdot at *; dsimp only at *; ring
    have hcs_strict : x ^ 2 < r ^ 2 * s ^ 2 := by
      have hlag := lagrange_id v u
      have hr2 : r ^ 2 = normSq v := by dsimp only [r, distR2, vnorm]; exact Real.sq_sqrt (normSq_nonneg _)
      have hs2 : s ^ 2 = normSq u := by dsimp only [s, distR2, vnorm]; exact Real.sq_sqrt (normSq_nonneg _)
      have hvc_ne : vcross v u ≠ 0 := by
        intro hc; apply hnc
        change vcross (vsub B A) (vsub P A) = 0
        rw [hBA]; unfold vcross at hc; unfold vcross vadd; dsimp only at hc ⊢; linarith
      have hsq_pos : 0 < (vcross v u) ^ 2 := sq_pos_of_ne_zero hvc_ne
      rw [hr2, hs2]; nlinarith
    have hpoly : x ^ 2 * t ^ 2 - (x + s ^ 2) ^ 2 * r ^ 2 = (x ^ 2 - r ^ 2 * s ^ 2) * (s ^ 2 + 2 * x) := by
      rw [ht2]; ring
    by_cases hx0 : x ≤ 0
    · by_cases hxs : x + s ^ 2 ≤ 0
      · have hs2x : s ^ 2 + 2 * x < 0 := by linarith [sq_pos_of_pos hs]
        have hdiff : 0 < x ^ 2 * t ^ 2 - (x + s ^ 2) ^ 2 * r ^ 2 := by
          rw [hpoly]; exact mul_pos_of_neg_of_neg (by linarith) hs2x
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hx0 ht.le, mul_nonpos_of_nonpos_of_nonneg hxs hr.le]
      · push_neg at hxs
        have h1 : x * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 ht.le
        have h2 : 0 < (x + s ^ 2) * r := mul_pos hxs hr
        linarith
    · push_neg at hx0
      have hs2x : 0 < s ^ 2 + 2 * x := by positivity
      have hdiff : x ^ 2 * t ^ 2 - (x + s ^ 2) ^ 2 * r ^ 2 < 0 := by
        rw [hpoly]; exact mul_neg_of_neg_of_pos (by linarith) hs2x
      nlinarith [mul_pos hx0 ht, mul_pos (by positivity : 0 < x + s ^ 2) hr]
  have h1 : (x + s ^ 2) / (t * s) ≤ x / (r * s) := hcos_simp
  rw [div_le_div_iff₀ (mul_pos ht hs) (mul_pos hr hs)] at h1
  nlinarith

-- ── 11 Angle / Interior / Parallelogram / Cevian Lemmas ─────────────────────

lemma u_interior_from_segment_point (A B C D : E2)
    (h1 : GeoLib.ncoll A B C) (h2 : GeoLib.between B D C) :
    GeoLib.interior D B A C := by
  have hBA : B ≠ A := (GeoLib.Builtins.ncoll_ne_12 h1).symm
  have hAC : A ≠ C := GeoLib.Builtins.ncoll_ne_13 h1
  have hBA' : eucToR2 B ≠ eucToR2 A := fun h => hBA (eucToR2_injective h)
  have hAC' : eucToR2 A ≠ eucToR2 C := fun h => hAC (eucToR2_injective h)
  obtain ⟨t, ht0, ht1, hD, _⟩ := h2
  have hDx : (eucToR2 D).1 = (eucToR2 B).1 + t * ((eucToR2 C).1 - (eucToR2 B).1) := congrArg Prod.fst hD
  have hDy : (eucToR2 D).2 = (eucToR2 B).2 + t * ((eucToR2 C).2 - (eucToR2 B).2) := congrArg Prod.snd hD
  have hvc_ne : vcross (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 C) (eucToR2 B)) ≠ 0 := by
    intro hc; apply h1
    change vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) = 0
    unfold vcross vsub at hc ⊢; dsimp only at hc ⊢; linarith
  change sameSideR2 (eucToR2 D) (eucToR2 C) (lineOfR2 (eucToR2 B) (eucToR2 A)) ∧
         sameSideR2 (eucToR2 D) (eucToR2 B) (lineOfR2 (eucToR2 A) (eucToR2 C))
  rw [sameSideR2_lineOf_iff hBA', sameSideR2_lineOf_iff hAC']
  refine ⟨?_, ?_⟩
  · have hvc : vcross (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 D) (eucToR2 B)) =
        t * vcross (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 C) (eucToR2 B)) := by
      unfold vcross vsub; dsimp only
      linear_combination ((eucToR2 A).1 - (eucToR2 B).1) * hDy - ((eucToR2 A).2 - (eucToR2 B).2) * hDx
    rw [hvc]
    nlinarith [sq_pos_of_ne_zero hvc_ne]
  · have hvc : vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 D) (eucToR2 A)) =
        (1 - t) * vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 B) (eucToR2 A)) := by
      unfold vcross vsub; dsimp only
      linear_combination ((eucToR2 C).1 - (eucToR2 A).1) * hDy - ((eucToR2 C).2 - (eucToR2 A).2) * hDx
    have hvc2_ne : vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 B) (eucToR2 A)) ≠ 0 := by
      intro hc; apply hvc_ne
      unfold vcross vsub at hc ⊢; dsimp only at hc ⊢; linarith
    rw [hvc]
    nlinarith [sq_pos_of_ne_zero hvc2_ne]

lemma u_interior_from_smaller_angle (A B C P : E2)
    (h1 : GeoLib.sameSide C P (GeoLib.EuclidGeom.lineOf A B))
    (h2 : GeoLib.gt (GeoLib.EuclidGeom.angMeasure A B C) (GeoLib.EuclidGeom.angMeasure A B P)) :
    GeoLib.interior P A B C := by
  have hAB : A ≠ B := sameSide_lineOf_ne_E2 h1
  have hAB' : eucToR2 A ≠ eucToR2 B := fun h => hAB (eucToR2_injective h)
  change sameSideR2 (eucToR2 C) (eucToR2 P) (lineOfR2 (eucToR2 A) (eucToR2 B)) at h1
  rw [sameSideR2_lineOf_iff hAB'] at h1
  have h_prod_pos : 0 < vcross (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 C) (eucToR2 B)) *
      vcross (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 P) (eucToR2 B)) := by
    have heq1 : vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) =
        -vcross (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 C) (eucToR2 B)) := by
      unfold vcross vsub; ring
    have heq2 : vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) =
        -vcross (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 P) (eucToR2 B)) := by
      unfold vcross vsub; ring
    rw [heq1, heq2] at h1; linarith
  have hvcC_ne : vcross (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 C) (eucToR2 B)) ≠ 0 := by
    intro hc; rw [hc, zero_mul] at h_prod_pos; exact lt_irrefl 0 h_prod_pos
  have hvcP_ne : vcross (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 P) (eucToR2 B)) ≠ 0 := by
    intro hc; rw [hc, mul_zero] at h_prod_pos; exact lt_irrefl 0 h_prod_pos
  have hCB' : eucToR2 C ≠ eucToR2 B := fun h => hvcC_ne (by unfold vcross vsub; rw [h]; simp)
  have hPB' : eucToR2 P ≠ eucToR2 B := fun h => hvcP_ne (by unfold vcross vsub; rw [h]; simp)
  have hBC' : eucToR2 B ≠ eucToR2 C := hCB'.symm
  change sameSideR2 (eucToR2 P) (eucToR2 C) (lineOfR2 (eucToR2 A) (eucToR2 B)) ∧
         sameSideR2 (eucToR2 P) (eucToR2 A) (lineOfR2 (eucToR2 B) (eucToR2 C))
  rw [sameSideR2_lineOf_iff hAB', sameSideR2_lineOf_iff hBC']
  refine ⟨by linarith, ?_⟩
  have hcos_lt : GeoLib.cosDeg (angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)) <
      GeoLib.cosDeg (angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 P)) :=
    cosDeg_angMeasureR2_lt_of_gt hAB' hCB' hAB' hPB' h2
  rw [cosDeg_angMeasureR2 hAB' hCB', cosDeg_angMeasureR2 hAB' hPB'] at hcos_lt
  set u := vsub (eucToR2 A) (eucToR2 B)
  set v := vsub (eucToR2 C) (eucToR2 B)
  set w := vsub (eucToR2 P) (eucToR2 B)
  have hsinC : 0 < GeoLib.sinDeg (angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)) := by
    rw [sinDeg_angMeasureR2 hAB' hCB']
    exact div_pos (abs_pos.mpr hvcC_ne) (mul_pos (distR2_pos_of_ne hAB') (distR2_pos_of_ne hCB'))
  have hsinP : 0 < GeoLib.sinDeg (angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 P)) := by
    rw [sinDeg_angMeasureR2 hAB' hPB']
    exact div_pos (abs_pos.mpr hvcP_ne) (mul_pos (distR2_pos_of_ne hAB') (distR2_pos_of_ne hPB'))
  have hsin_diff : 0 < GeoLib.sinDeg (angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)) *
      (vdot u w / (distR2 (eucToR2 A) (eucToR2 B) * distR2 (eucToR2 P) (eucToR2 B))) -
      GeoLib.sinDeg (angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 P)) *
      (vdot u v / (distR2 (eucToR2 A) (eucToR2 B) * distR2 (eucToR2 C) (eucToR2 B))) := by
    have hcosP := cosDeg_angMeasureR2 hAB' hPB'
    have hcosC := cosDeg_angMeasureR2 hAB' hCB'
    unfold cosAngleVal at hcosP hcosC
    have hncC : ncollR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) := by
      intro hc; apply hvcC_ne
      change vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) = 0 at hc
      dsimp only [u, v]; unfold vcross vsub at hc ⊢; dsimp only at hc ⊢; linarith
    have hncP : ncollR2 (eucToR2 A) (eucToR2 B) (eucToR2 P) := by
      intro hc; apply hvcP_ne
      change vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) = 0 at hc
      dsimp only [u, w]; unfold vcross vsub at hc ⊢; dsimp only at hc ⊢; linarith
    have hθP_lo := (noncollinear_angle_range_R2 hncP).1
    have hθC_hi := (noncollinear_angle_range_R2 hncC).2
    have hθ_lt : angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 P) <
        angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) := h2
    have hrad_pos : 0 < GeoLib.degToRad (angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)) -
        GeoLib.degToRad (angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 P)) := by
      unfold GeoLib.degToRad; rw [← sub_div, ← sub_mul]
      exact div_pos (mul_pos (by linarith) Real.pi_pos) (by norm_num)
    have hrad_lt_pi : GeoLib.degToRad (angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)) -
        GeoLib.degToRad (angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 P)) < Real.pi := by
      unfold GeoLib.degToRad
      have hdiff_lt : angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) -
          angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 P) < 180 := by linarith
      rw [← sub_div, ← sub_mul, div_lt_iff₀ (by norm_num)]
      nlinarith [Real.pi_pos]
    have hsin_sub := Real.sin_pos_of_pos_of_lt_pi hrad_pos hrad_lt_pi
    rw [Real.sin_sub] at hsin_sub
    dsimp only [u, v, w]
    change 0 < GeoLib.sinDeg (angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)) *
        (vdot (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 P) (eucToR2 B)) /
          (distR2 (eucToR2 A) (eucToR2 B) * distR2 (eucToR2 P) (eucToR2 B))) -
        GeoLib.sinDeg (angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 P)) *
        (vdot (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 C) (eucToR2 B)) /
          (distR2 (eucToR2 A) (eucToR2 B) * distR2 (eucToR2 C) (eucToR2 B)))
    rw [← hcosP, ← hcosC]
    unfold GeoLib.sinDeg GeoLib.cosDeg
    linarith [hsin_sub]
  rw [sinDeg_angMeasureR2 hAB' hCB', sinDeg_angMeasureR2 hAB' hPB'] at hsin_diff
  have hid : vcross u w * vdot u v - vcross u v * vdot u w = normSq u * vcross v w := by
    unfold vcross vdot normSq; ring
  have hrA : 0 < distR2 (eucToR2 A) (eucToR2 B) := distR2_pos_of_ne hAB'
  have hrC : 0 < distR2 (eucToR2 C) (eucToR2 B) := distR2_pos_of_ne hCB'
  have hrP : 0 < distR2 (eucToR2 P) (eucToR2 B) := distR2_pos_of_ne hPB'
  have hnorm_pos : 0 < normSq u := normSq_pos_of_ne (vsub_ne_zero hAB')
  have h_prod_vc : 0 < vcross v w * vcross v u := by
    rcases lt_or_gt_of_ne hvcC_ne with hC | hC
    · have hP : vcross u w < 0 := by nlinarith
      rw [abs_of_neg hC, abs_of_neg hP] at hsin_diff
      have hnum : (vcross u v * vdot u w - vcross u w * vdot u v) < 0 := by
        have : (vcross u v * vdot u w - vcross u w * vdot u v) /
            (distR2 (eucToR2 A) (eucToR2 B) ^ 2 * distR2 (eucToR2 C) (eucToR2 B) * distR2 (eucToR2 P) (eucToR2 B)) < 0 := by
          have heq : (vcross u v * vdot u w - vcross u w * vdot u v) /
              (distR2 (eucToR2 A) (eucToR2 B) ^ 2 * distR2 (eucToR2 C) (eucToR2 B) * distR2 (eucToR2 P) (eucToR2 B)) =
              -( (-vcross u v / (distR2 (eucToR2 A) (eucToR2 B) * distR2 (eucToR2 C) (eucToR2 B))) *
                (vdot u w / (distR2 (eucToR2 A) (eucToR2 B) * distR2 (eucToR2 P) (eucToR2 B))) -
                (-vcross u w / (distR2 (eucToR2 A) (eucToR2 B) * distR2 (eucToR2 P) (eucToR2 B))) *
                (vdot u v / (distR2 (eucToR2 A) (eucToR2 B) * distR2 (eucToR2 C) (eucToR2 B))) ) := by
            field_simp; ring
          rw [heq]; linarith
        have hden : 0 < distR2 (eucToR2 A) (eucToR2 B) ^ 2 * distR2 (eucToR2 C) (eucToR2 B) * distR2 (eucToR2 P) (eucToR2 B) := by
          positivity
        exact (div_neg_iff.mp this).elim (fun h => absurd hden (not_lt_of_ge h.2.le)) (fun h => h.1)
      have hvw_pos : 0 < vcross v w := by
        have : 0 < normSq u * vcross v w := by linarith
        exact (mul_pos_iff.mp this).elim (fun h => h.2) (fun h => absurd hnorm_pos (not_lt_of_ge h.1.le))
      have hvu_pos : 0 < vcross v u := by
        have : vcross v u = -vcross u v := by unfold vcross; ring
        linarith
      exact mul_pos hvw_pos hvu_pos
    · have hP : 0 < vcross u w := by nlinarith
      rw [abs_of_pos hC, abs_of_pos hP] at hsin_diff
      have hnum : 0 < (vcross u v * vdot u w - vcross u w * vdot u v) := by
        have : 0 < (vcross u v * vdot u w - vcross u w * vdot u v) /
            (distR2 (eucToR2 A) (eucToR2 B) ^ 2 * distR2 (eucToR2 C) (eucToR2 B) * distR2 (eucToR2 P) (eucToR2 B)) := by
          have heq : (vcross u v * vdot u w - vcross u w * vdot u v) /
              (distR2 (eucToR2 A) (eucToR2 B) ^ 2 * distR2 (eucToR2 C) (eucToR2 B) * distR2 (eucToR2 P) (eucToR2 B)) =
              (vcross u v / (distR2 (eucToR2 A) (eucToR2 B) * distR2 (eucToR2 C) (eucToR2 B))) *
                (vdot u w / (distR2 (eucToR2 A) (eucToR2 B) * distR2 (eucToR2 P) (eucToR2 B))) -
              (vcross u w / (distR2 (eucToR2 A) (eucToR2 B) * distR2 (eucToR2 P) (eucToR2 B))) *
                (vdot u v / (distR2 (eucToR2 A) (eucToR2 B) * distR2 (eucToR2 C) (eucToR2 B))) := by
            field_simp; ring
          rw [heq]; exact hsin_diff
        have hden : 0 < distR2 (eucToR2 A) (eucToR2 B) ^ 2 * distR2 (eucToR2 C) (eucToR2 B) * distR2 (eucToR2 P) (eucToR2 B) := by
          positivity
        exact (div_pos_iff.mp this).elim (fun h => h.1) (fun h => absurd hden (not_lt_of_ge h.2.le))
      have hvw_neg : vcross v w < 0 := by
        have : normSq u * vcross v w < 0 := by linarith
        nlinarith
      have hvu_neg : vcross v u < 0 := by
        have : vcross v u = -vcross u v := by unfold vcross; ring
        linarith
      exact mul_pos_of_neg_of_neg hvw_neg hvu_neg
  exact h_prod_vc

lemma u_interior_opposite_sides (A B C P : E2)
    (h : GeoLib.interior P A B C) :
    ¬ GeoLib.sameSide_inclusive A C (GeoLib.EuclidGeom.lineOf B P) := by
  have h1 : GeoLib.sameSide P C (GeoLib.EuclidGeom.lineOf A B) := h.1
  have h2 : GeoLib.sameSide P A (GeoLib.EuclidGeom.lineOf B C) := h.2
  have hAB : A ≠ B := sameSide_lineOf_ne_E2 h1
  have hBC : B ≠ C := sameSide_lineOf_ne_E2 h2
  have hAB' : eucToR2 A ≠ eucToR2 B := fun he => hAB (eucToR2_injective he)
  have hBC' : eucToR2 B ≠ eucToR2 C := fun he => hBC (eucToR2_injective he)
  change sameSideR2 (eucToR2 P) (eucToR2 C) (lineOfR2 (eucToR2 A) (eucToR2 B)) at h1
  change sameSideR2 (eucToR2 P) (eucToR2 A) (lineOfR2 (eucToR2 B) (eucToR2 C)) at h2
  rw [sameSideR2_lineOf_iff hAB'] at h1
  rw [sameSideR2_lineOf_iff hBC'] at h2
  have hvc1_ne : vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) ≠ 0 := by
    intro hc; rw [hc, zero_mul] at h1; exact lt_irrefl 0 h1
  have hBP' : eucToR2 B ≠ eucToR2 P := by
    intro hBP; apply hvc1_ne; unfold vcross vsub; rw [hBP]; ring
  have hBP : B ≠ P := fun he => hBP' (congrArg eucToR2 he)
  change ¬ sameSideInclusiveR2 (eucToR2 A) (eucToR2 C) (lineOfR2 (eucToR2 B) (eucToR2 P))
  rw [sameSideInclusiveR2_lineOf_iff hBP']
  push_neg
  have hmul := mul_pos h1 h2
  have hid : vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) *
      vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) *
      (vcross (vsub (eucToR2 C) (eucToR2 B)) (vsub (eucToR2 P) (eucToR2 B)) *
      vcross (vsub (eucToR2 C) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B))) =
      -(vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A))) ^ 2 *
      (vcross (vsub (eucToR2 P) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B)) *
      vcross (vsub (eucToR2 P) (eucToR2 B)) (vsub (eucToR2 C) (eucToR2 B))) := by
    unfold vcross vsub; ring
  rw [hid] at hmul
  have hsq : 0 < (vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A))) ^ 2 := by
    apply sq_pos_of_ne_zero; intro hc; rw [hc, mul_zero] at h1; exact lt_irrefl 0 h1
  nlinarith

lemma u_interior_point_angle_greater (A B C P : E2)
    (hBP : B ≠ P) (hCP : C ≠ P)
    (h1 : GeoLib.sameSide C P (GeoLib.EuclidGeom.lineOf A B))
    (h2 : GeoLib.sameSide A P (GeoLib.EuclidGeom.lineOf B C))
    (h3 : GeoLib.sameSide B P (GeoLib.EuclidGeom.lineOf A C)) :
    GeoLib.gt (GeoLib.EuclidGeom.angMeasure B P C) (GeoLib.EuclidGeom.angMeasure B A C) := by
  have hAB : A ≠ B := sameSide_lineOf_ne_E2 h1
  have hBC : B ≠ C := sameSide_lineOf_ne_E2 h2
  have hAC : A ≠ C := sameSide_lineOf_ne_E2 h3
  have hAB' : eucToR2 A ≠ eucToR2 B := fun h => hAB (eucToR2_injective h)
  have hBC' : eucToR2 B ≠ eucToR2 C := fun h => hBC (eucToR2_injective h)
  have hAC' : eucToR2 A ≠ eucToR2 C := fun h => hAC (eucToR2_injective h)
  change sameSideR2 (eucToR2 C) (eucToR2 P) (lineOfR2 (eucToR2 A) (eucToR2 B)) at h1
  change sameSideR2 (eucToR2 A) (eucToR2 P) (lineOfR2 (eucToR2 B) (eucToR2 C)) at h2
  change sameSideR2 (eucToR2 B) (eucToR2 P) (lineOfR2 (eucToR2 A) (eucToR2 C)) at h3
  rw [sameSideR2_lineOf_iff hAB'] at h1
  rw [sameSideR2_lineOf_iff hBC'] at h2
  rw [sameSideR2_lineOf_iff hAC'] at h3
  set u := vsub (eucToR2 B) (eucToR2 A)
  set v := vsub (eucToR2 C) (eucToR2 A)
  set p := vsub (eucToR2 P) (eucToR2 A)
  set D_uv := vcross u v
  have hD_ne : D_uv ≠ 0 := by
    intro hc; rw [hc, zero_mul] at h1; exact lt_irrefl 0 h1
  set α := vcross p v / D_uv
  set β := vcross u p / D_uv
  have hp_eq : p = vadd (vsmul α u) (vsmul β v) := by
    have hD' := hD_ne
    simp only [D_uv, u, v, vcross, vsub] at hD'
    change vsub (eucToR2 P) (eucToR2 A) =
      vadd (vsmul (vcross (vsub (eucToR2 P) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) /
        vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)))
        (vsub (eucToR2 B) (eucToR2 A)))
      (vsmul (vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) /
        vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)))
        (vsub (eucToR2 C) (eucToR2 A)))
    ext <;> simp only [vadd, vsmul, vcross, vsub] <;> field_simp [hD'] <;> ring
  have hβ_pos : 0 < β := by
    dsimp only [β, D_uv]
    exact div_pos_iff.mpr (by
      rcases lt_or_gt_of_ne hD_ne with hD | hD
      · exact Or.inr ⟨by nlinarith, hD⟩
      · exact Or.inl ⟨by nlinarith, hD⟩)
  have hα_pos : 0 < α := by
    dsimp only [α, D_uv]
    have hc3 : 0 < vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 B) (eucToR2 A)) *
        vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) := h3
    have hid : vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 B) (eucToR2 A)) *
        vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) = D_uv * vcross p v := by
      dsimp only [D_uv, u, v, p]; unfold vcross vsub; ring
    rw [hid] at hc3
    exact div_pos_iff.mpr (by
      rcases lt_or_gt_of_ne hD_ne with hD | hD
      · exact Or.inr ⟨by nlinarith, hD⟩
      · exact Or.inl ⟨by nlinarith, hD⟩)
  have hαβ_lt : α + β < 1 := by
    have hc2 : 0 < vcross (vsub (eucToR2 C) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B)) *
        vcross (vsub (eucToR2 C) (eucToR2 B)) (vsub (eucToR2 P) (eucToR2 B)) := h2
    have hid1 : vcross (vsub (eucToR2 C) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B)) = D_uv := by
      dsimp only [D_uv, u, v]; unfold vcross vsub; ring
    have hid2 : vcross (vsub (eucToR2 C) (eucToR2 B)) (vsub (eucToR2 P) (eucToR2 B)) =
        (1 - α - β) * D_uv := by
      have hp1 := congrArg Prod.fst hp_eq
      have hp2 := congrArg Prod.snd hp_eq
      dsimp only [p, u, v] at hp1 hp2
      dsimp only [D_uv, u, v]
      unfold vadd vsmul at hp1 hp2
      unfold vsub at hp1 hp2 ⊢
      unfold vcross
      dsimp only at hp1 hp2 ⊢
      linear_combination ((eucToR2 C).1 - (eucToR2 B).1) * hp2 - ((eucToR2 C).2 - (eucToR2 B).2) * hp1
    rw [hid1, hid2] at hc2
    have hsq : 0 < D_uv ^ 2 := sq_pos_of_ne_zero hD_ne
    nlinarith
  set s := β / (α + β)
  have hs0 : 0 < s := div_pos hβ_pos (by linarith)
  have hs1 : s < 1 := by rw [div_lt_one (by linarith)]; linarith
  set X : R2 := ((eucToR2 B).1 + s * ((eucToR2 C).1 - (eucToR2 B).1),
                 (eucToR2 B).2 + s * ((eucToR2 C).2 - (eucToR2 B).2))
  have hbBXC : betweenR2 (eucToR2 B) X (eucToR2 C) := ⟨s, hs0, hs1, rfl, hBC'⟩
  have hbAPX : betweenR2 (eucToR2 A) (eucToR2 P) X := by
    refine ⟨α + β, by linarith, hαβ_lt, ?_, ?_⟩
    · have hp1 := congrArg Prod.fst hp_eq
      have hp2 := congrArg Prod.snd hp_eq
      dsimp only [X, p, u, v, s] at hp1 hp2 ⊢; unfold vsub vadd vsmul at hp1 hp2; dsimp only at hp1 hp2
      ext <;> dsimp only <;> field_simp <;> linarith
    · intro hAX
      have hX_eq : X = eucToR2 A := hAX.symm
      have hvc : vcross (vsub (eucToR2 C) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B)) = 0 := by
        have hx1 := congrArg Prod.fst hX_eq
        have hx2 := congrArg Prod.snd hX_eq
        unfold vcross vsub; dsimp only [X] at hx1 hx2 ⊢
        linear_combination -((eucToR2 C).1 - (eucToR2 B).1) * hx2 + ((eucToR2 C).2 - (eucToR2 B).2) * hx1
      rw [hvc, zero_mul] at h2; exact lt_irrefl 0 h2
  have hnc_ABC : ncollR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) := by
    intro hc; apply hD_ne; exact hc
  have hnc_PBC : ncollR2 (eucToR2 P) (eucToR2 B) (eucToR2 C) := by
    intro hc
    have h0 : vcross (vsub (eucToR2 C) (eucToR2 B)) (vsub (eucToR2 P) (eucToR2 B)) = 0 := by
      change vcross (vsub (eucToR2 B) (eucToR2 P)) (vsub (eucToR2 C) (eucToR2 P)) = 0 at hc
      unfold vcross vsub at hc ⊢; dsimp only at hc ⊢; linarith
    rw [h0, mul_zero] at h2; exact lt_irrefl 0 h2
  have hint_A : interiorR2 X (eucToR2 B) (eucToR2 A) (eucToR2 C) := by
    simpa using u_interior_from_segment_point A B C (r2ToEuc X) hnc_ABC (by simpa using hbBXC)
  have hint_P : interiorR2 X (eucToR2 B) (eucToR2 P) (eucToR2 C) := by
    simpa using u_interior_from_segment_point P B C (r2ToEuc X) hnc_PBC (by simpa using hbBXC)
  have hsum_A : angMeasureR2 (eucToR2 B) (eucToR2 A) X + angMeasureR2 X (eucToR2 A) (eucToR2 C) =
      angMeasureR2 (eucToR2 B) (eucToR2 A) (eucToR2 C) := (angle_sum_split_R2 hint_A).symm
  have hsum_P : angMeasureR2 (eucToR2 B) (eucToR2 P) X + angMeasureR2 X (eucToR2 P) (eucToR2 C) =
      angMeasureR2 (eucToR2 B) (eucToR2 P) (eucToR2 C) := (angle_sum_split_R2 hint_P).symm
  have hnc_ABP : ncollR2 (eucToR2 A) (eucToR2 B) (eucToR2 P) := by
    intro hc
    have h0 : vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) = 0 := hc
    rw [h0, mul_zero] at h1; exact lt_irrefl 0 h1
  have hnc_ACP : ncollR2 (eucToR2 A) (eucToR2 C) (eucToR2 P) := by
    intro hc
    have h0 : vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) = 0 := hc
    rw [h0, mul_zero] at h3; exact lt_irrefl 0 h3
  have hgt_B := exterior_angle_gt_R2 hnc_ABP hbAPX
  have hgt_C := exterior_angle_gt_R2 hnc_ACP hbAPX
  have hBAX_eq : angMeasureR2 (eucToR2 B) (eucToR2 A) X = angMeasureR2 (eucToR2 B) (eucToR2 A) (eucToR2 P) :=
    (angMeasureR2_ray_between (eucToR2 B) hbAPX).symm
  have hCAX_eq : angMeasureR2 X (eucToR2 A) (eucToR2 C) = angMeasureR2 (eucToR2 P) (eucToR2 A) (eucToR2 C) := by
    rw [angMeasureR2_comm X, angMeasureR2_comm (eucToR2 P)]
    exact (angMeasureR2_ray_between (eucToR2 C) hbAPX).symm
  have hCPX_eq : angMeasureR2 X (eucToR2 P) (eucToR2 C) = angMeasureR2 (eucToR2 C) (eucToR2 P) X :=
    angMeasureR2_comm _ _ _
  have hCAP_eq : angMeasureR2 (eucToR2 P) (eucToR2 A) (eucToR2 C) = angMeasureR2 (eucToR2 C) (eucToR2 A) (eucToR2 P) :=
    angMeasureR2_comm _ _ _
  change angMeasureR2 (eucToR2 B) (eucToR2 P) (eucToR2 C) > angMeasureR2 (eucToR2 B) (eucToR2 A) (eucToR2 C)
  linarith

lemma u_interior_trans (P Q A B C : E2)
    (h1 : GeoLib.interior P A B Q) (h2 : GeoLib.interior Q A B C) :
    GeoLib.interior P A B C := by
  have h1a : GeoLib.sameSide P Q (GeoLib.EuclidGeom.lineOf A B) := h1.1
  have h1b : GeoLib.sameSide P A (GeoLib.EuclidGeom.lineOf B Q) := h1.2
  have h2a : GeoLib.sameSide Q C (GeoLib.EuclidGeom.lineOf A B) := h2.1
  have h2b : GeoLib.sameSide Q A (GeoLib.EuclidGeom.lineOf B C) := h2.2
  have hss1 : GeoLib.sameSide P C (GeoLib.EuclidGeom.lineOf A B) :=
    u_same_side_transitive Q P C (GeoLib.EuclidGeom.lineOf A B)
      (GeoLib.Builtins.sameSide_symm h1a) h2a
  have hAB : A ≠ B := sameSide_lineOf_ne_E2 h1a
  have hBQ : B ≠ Q := sameSide_lineOf_ne_E2 h1b
  have hBC : B ≠ C := sameSide_lineOf_ne_E2 h2b
  have hAB' : eucToR2 A ≠ eucToR2 B := fun h => hAB (eucToR2_injective h)
  have hBQ' : eucToR2 B ≠ eucToR2 Q := fun h => hBQ (eucToR2_injective h)
  have hBC' : eucToR2 B ≠ eucToR2 C := fun h => hBC (eucToR2_injective h)
  change sameSideR2 (eucToR2 P) (eucToR2 Q) (lineOfR2 (eucToR2 A) (eucToR2 B)) at h1a
  change sameSideR2 (eucToR2 P) (eucToR2 A) (lineOfR2 (eucToR2 B) (eucToR2 Q)) at h1b
  change sameSideR2 (eucToR2 Q) (eucToR2 C) (lineOfR2 (eucToR2 A) (eucToR2 B)) at h2a
  change sameSideR2 (eucToR2 Q) (eucToR2 A) (lineOfR2 (eucToR2 B) (eucToR2 C)) at h2b
  rw [sameSideR2_lineOf_iff hAB'] at h1a h2a
  rw [sameSideR2_lineOf_iff hBQ'] at h1b
  rw [sameSideR2_lineOf_iff hBC'] at h2b
  refine ⟨hss1, ?_⟩
  change sameSideR2 (eucToR2 P) (eucToR2 A) (lineOfR2 (eucToR2 B) (eucToR2 C))
  rw [sameSideR2_lineOf_iff hBC']
  set u := vsub (eucToR2 A) (eucToR2 B)
  set v := vsub (eucToR2 C) (eucToR2 B)
  set q := vsub (eucToR2 Q) (eucToR2 B)
  set p := vsub (eucToR2 P) (eucToR2 B)
  have hid : vcross u q * vcross v p = vcross p q * vcross v u + vcross u p * vcross v q := by
    unfold vcross u v q p vsub; ring
  have ha1 : 0 < vcross u p * vcross u q := by
    have : vcross u p * vcross u q =
        vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) *
        vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 Q) (eucToR2 A)) := by
      unfold vcross u p q vsub; ring
    linarith
  have ha2 : 0 < vcross p q * vcross u q := by
    have : vcross p q * vcross u q =
        vcross (vsub (eucToR2 Q) (eucToR2 B)) (vsub (eucToR2 P) (eucToR2 B)) *
        vcross (vsub (eucToR2 Q) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B)) := by
      unfold vcross u q p vsub; ring
    linarith
  have ha3 : 0 < vcross v q * vcross v u := h2b
  have hmul : (vcross u q) ^ 2 * (vcross v p * vcross v u) =
      (vcross p q * vcross u q) * (vcross v u) ^ 2 + (vcross u p * vcross u q) * (vcross v q * vcross v u) := by
    linear_combination (vcross u q * vcross v u) * hid
  have hpos : 0 < (vcross u q) ^ 2 * (vcross v p * vcross v u) := by
    rw [hmul]
    have hvu_ne : vcross v u ≠ 0 := by intro hc; rw [hc, mul_zero] at ha3; exact lt_irrefl 0 ha3
    exact add_pos (mul_pos ha2 (sq_pos_of_ne_zero hvu_ne)) (mul_pos ha1 ha3)
  have huq_sq_nonneg : 0 ≤ (vcross u q) ^ 2 := sq_nonneg _
  nlinarith

lemma u_crossbar (A B C D X : E2)
    (h1 : GeoLib.interior D B A C) (h2 : GeoLib.coll A D X) (h3 : GeoLib.coll B C X) :
    GeoLib.between B X C := by
  have hBA : B ≠ A := sameSide_lineOf_ne_E2 h1.1
  have hAC : A ≠ C := sameSide_lineOf_ne_E2 h1.2
  have hBA' : eucToR2 B ≠ eucToR2 A := fun h => hBA (eucToR2_injective h)
  have hAC' : eucToR2 A ≠ eucToR2 C := fun h => hAC (eucToR2_injective h)
  have h1a : sameSideR2 (eucToR2 D) (eucToR2 C) (lineOfR2 (eucToR2 B) (eucToR2 A)) := h1.1
  rw [sameSideR2_lineOf_iff hBA'] at h1a
  have hBC' : eucToR2 B ≠ eucToR2 C := by
    intro hBC; apply h1a.ne'
    unfold vcross vsub; rw [hBC]; ring
  have hcoll_CBX : collR2 (eucToR2 C) (eucToR2 B) (eucToR2 X) := by
    change vcross (vsub (eucToR2 C) (eucToR2 B)) (vsub (eucToR2 X) (eucToR2 B)) = 0 at h3
    change vcross (vsub (eucToR2 B) (eucToR2 C)) (vsub (eucToR2 X) (eucToR2 C)) = 0
    unfold vcross vsub at h3 ⊢; dsimp only at h3 ⊢; linarith
  obtain ⟨t, ht⟩ := coll_exists_scalar hcoll_CBX hBC'.symm
  have h_opp : ¬ GeoLib.sameSide_inclusive B C (GeoLib.EuclidGeom.lineOf A D) :=
    u_interior_opposite_sides B A C D h1
  have hAD : A ≠ D := by
    intro hAD; apply h_opp
    change sameSideInclusiveR2 (eucToR2 B) (eucToR2 C) (lineOfR2 (eucToR2 A) (eucToR2 D))
    rw [congrArg eucToR2 hAD, lineOfR2_self_none]; trivial
  have hAD' : eucToR2 A ≠ eucToR2 D := fun h => hAD (eucToR2_injective h)
  change ¬ sameSideInclusiveR2 (eucToR2 B) (eucToR2 C) (lineOfR2 (eucToR2 A) (eucToR2 D)) at h_opp
  rw [sameSideInclusiveR2_lineOf_iff hAD'] at h_opp
  push_neg at h_opp
  set a := vcross (vsub (eucToR2 D) (eucToR2 A)) (vsub (eucToR2 B) (eucToR2 A))
  set b := vcross (vsub (eucToR2 D) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A))
  have hX1 : (eucToR2 X).1 = (eucToR2 B).1 + t * ((eucToR2 C).1 - (eucToR2 B).1) := by
    have h := congrArg Prod.fst ht; unfold vsub vsmul at h; dsimp only at h; linarith
  have hX2 : (eucToR2 X).2 = (eucToR2 B).2 + t * ((eucToR2 C).2 - (eucToR2 B).2) := by
    have h := congrArg Prod.snd ht; unfold vsub vsmul at h; dsimp only at h; linarith
  have h_lin : (1 - t) * a + t * b = 0 := by
    have hc : vcross (vsub (eucToR2 D) (eucToR2 A)) (vsub (eucToR2 X) (eucToR2 A)) = 0 := h2
    dsimp only [a, b] at hc ⊢; unfold vcross vsub at hc ⊢; dsimp only at hc ⊢
    linear_combination hc - ((eucToR2 D).1 - (eucToR2 A).1) * hX2 + ((eucToR2 D).2 - (eucToR2 A).2) * hX1
  have ha_ne : a ≠ 0 := fun ha => by rw [ha, zero_mul] at h_opp; exact lt_irrefl 0 h_opp
  have hb_ne : b ≠ 0 := fun hb => by rw [hb, mul_zero] at h_opp; exact lt_irrefl 0 h_opp
  have ht0 : 0 < t := by
    rcases lt_or_gt_of_ne ha_ne with ha | ha <;>
    rcases lt_or_gt_of_ne hb_ne with hb | hb <;>
    nlinarith
  have ht1 : t < 1 := by
    rcases lt_or_gt_of_ne ha_ne with ha | ha <;>
    rcases lt_or_gt_of_ne hb_ne with hb | hb <;>
    nlinarith
  change betweenR2 (eucToR2 B) (eucToR2 X) (eucToR2 C)
  refine ⟨t, ht0, ht1, ?_, hBC'⟩
  ext <;> dsimp only <;> [exact hX1; exact hX2]

lemma u_ts2_interior (A B C P : E2)
    (h1 : GeoLib.ts A C B P) (h2 : GeoLib.ts B P A C) :
    GeoLib.interior P A B C := by
  have hAC : A ≠ C := by
    intro hAC; apply h1
    change sameSideInclusiveR2 (eucToR2 B) (eucToR2 P) (lineOfR2 (eucToR2 A) (eucToR2 C))
    rw [congrArg eucToR2 hAC, lineOfR2_self_none]; trivial
  have hBP : B ≠ P := by
    intro hBP; apply h2
    change sameSideInclusiveR2 (eucToR2 A) (eucToR2 C) (lineOfR2 (eucToR2 B) (eucToR2 P))
    rw [congrArg eucToR2 hBP, lineOfR2_self_none]; trivial
  have hAC' : eucToR2 A ≠ eucToR2 C := fun h => hAC (eucToR2_injective h)
  have hBP' : eucToR2 B ≠ eucToR2 P := fun h => hBP (eucToR2_injective h)
  change ¬ sameSideInclusiveR2 (eucToR2 B) (eucToR2 P) (lineOfR2 (eucToR2 A) (eucToR2 C)) at h1
  change ¬ sameSideInclusiveR2 (eucToR2 A) (eucToR2 C) (lineOfR2 (eucToR2 B) (eucToR2 P)) at h2
  rw [sameSideInclusiveR2_lineOf_iff hAC'] at h1
  rw [sameSideInclusiveR2_lineOf_iff hBP'] at h2
  push_neg at h1 h2
  set u := vsub (eucToR2 A) (eucToR2 B)
  set v := vsub (eucToR2 C) (eucToR2 B)
  set p := vsub (eucToR2 P) (eucToR2 B)
  set c := vcross u v
  set a := vcross u p
  set b := -vcross v p
  have hab : 0 < a * b := by
    have : a * b = -(vcross (vsub (eucToR2 P) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B)) *
        vcross (vsub (eucToR2 P) (eucToR2 B)) (vsub (eucToR2 C) (eucToR2 B))) := by
      unfold a b u v p vcross vsub; ring
    linarith
  have hcab : c * (c - a - b) < 0 := by
    have : c * (c - a - b) =
        vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 B) (eucToR2 A)) *
        vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) := by
      unfold c a b u v p vcross vsub; ring
    linarith
  have hc_ne : c ≠ 0 := by intro hc; rw [hc, zero_mul] at hcab; exact lt_irrefl 0 hcab
  have ha_ne : a ≠ 0 := fun ha => by rw [ha, zero_mul] at hab; exact lt_irrefl 0 hab
  have hca : 0 < c * a := by
    rcases lt_or_gt_of_ne hc_ne with hc | hc <;>
    rcases lt_or_gt_of_ne ha_ne with ha | ha <;>
    nlinarith
  have hcb : 0 < c * b := by
    rcases lt_or_gt_of_ne hc_ne with hc | hc <;>
    rcases lt_or_gt_of_ne ha_ne with ha | ha <;>
    nlinarith
  have hAB' : eucToR2 A ≠ eucToR2 B := by
    intro hAB; apply hc_ne; unfold c u vcross vsub; rw [hAB]; ring
  have hBC' : eucToR2 B ≠ eucToR2 C := by
    intro hBC; apply hc_ne; unfold c v vcross vsub; rw [hBC]; ring
  change sameSideR2 (eucToR2 P) (eucToR2 C) (lineOfR2 (eucToR2 A) (eucToR2 B)) ∧
         sameSideR2 (eucToR2 P) (eucToR2 A) (lineOfR2 (eucToR2 B) (eucToR2 C))
  rw [sameSideR2_lineOf_iff hAB', sameSideR2_lineOf_iff hBC']
  refine ⟨?_, ?_⟩
  · have : vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 P) (eucToR2 A)) *
        vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) = c * a := by
      unfold c a u v p vcross vsub; ring
    linarith
  · have : vcross (vsub (eucToR2 C) (eucToR2 B)) (vsub (eucToR2 P) (eucToR2 B)) *
        vcross (vsub (eucToR2 C) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B)) = c * b := by
      unfold c b u v p vcross vsub; ring
    linarith

lemma u_foot_between_when_angles_acute (A B C H : E2)
    (h1 : GeoLib.ncoll A B C) (h2 : GeoLib.coll A H B)
    (h3 : GeoLib.perp (GeoLib.EuclidGeom.lineOf C H) (GeoLib.EuclidGeom.lineOf A B))
    (h4 : GeoLib.gt 90 (GeoLib.EuclidGeom.angMeasure B A C))
    (h5 : GeoLib.gt 90 (GeoLib.EuclidGeom.angMeasure A B C)) :
    GeoLib.between A H B := by
  have hAB : A ≠ B := GeoLib.Builtins.ncoll_ne_12 h1
  have hAC : A ≠ C := GeoLib.Builtins.ncoll_ne_13 h1
  have hBC : B ≠ C := GeoLib.Builtins.ncoll_ne_23 h1
  have hAB' : eucToR2 A ≠ eucToR2 B := fun h => hAB (eucToR2_injective h)
  have hAC' : eucToR2 A ≠ eucToR2 C := fun h => hAC (eucToR2_injective h)
  have hBC' : eucToR2 B ≠ eucToR2 C := fun h => hBC (eucToR2_injective h)
  have hCH : C ≠ H := by
    intro hCH
    change perpR2 (lineOfR2 (eucToR2 C) (eucToR2 H)) (lineOfR2 (eucToR2 A) (eucToR2 B)) at h3
    rw [congrArg eucToR2 hCH, lineOfR2_self_none] at h3
    exact h3
  have hCH' : eucToR2 C ≠ eucToR2 H := fun h => hCH (eucToR2_injective h)
  have hcoll : collR2 (eucToR2 B) (eucToR2 A) (eucToR2 H) := by
    change vcross (vsub (eucToR2 H) (eucToR2 A)) (vsub (eucToR2 B) (eucToR2 A)) = 0 at h2
    change vcross (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 H) (eucToR2 B)) = 0
    unfold vcross vsub at h2 ⊢; dsimp only at h2 ⊢; linarith
  obtain ⟨t, ht⟩ := coll_exists_scalar hcoll hAB'.symm
  have hHx : (eucToR2 H).1 = (eucToR2 A).1 + t * ((eucToR2 B).1 - (eucToR2 A).1) := by
    have h := congrArg Prod.fst ht; unfold vsub vsmul at h; dsimp only at h; linarith
  have hHy : (eucToR2 H).2 = (eucToR2 A).2 + t * ((eucToR2 B).2 - (eucToR2 A).2) := by
    have h := congrArg Prod.snd ht; unfold vsub vsmul at h; dsimp only at h; linarith
  have hdot0 : vdot (vsub (eucToR2 H) (eucToR2 C)) (vsub (eucToR2 B) (eucToR2 A)) = 0 := by
    change perpR2 (lineOfR2 (eucToR2 C) (eucToR2 H)) (lineOfR2 (eucToR2 A) (eucToR2 B)) at h3
    have hd := (perpR2_lineOf_iff hCH' hAB').mp h3
    unfold vdot vsub at hd ⊢; dsimp only at hd ⊢; linarith
  have h_cosA : 0 < GeoLib.cosDeg (angMeasureR2 (eucToR2 B) (eucToR2 A) (eucToR2 C)) := by
    have h90 : angMeasureR2 (eucToR2 B) (eucToR2 A) (eucToR2 C) < angMeasureR2 (eucToR2 B) (eucToR2 A) (eucToR2 C) + 1 := by linarith
    have hlo := angMeasureR2_nonneg hAB'.symm hAC'.symm
    have hpi := Real.pi_pos
    have hrad_pos : 0 ≤ GeoLib.degToRad (angMeasureR2 (eucToR2 B) (eucToR2 A) (eucToR2 C)) := by
      unfold GeoLib.degToRad; exact div_nonneg (mul_nonneg hlo hpi.le) (by norm_num)
    have hrad_lt : GeoLib.degToRad (angMeasureR2 (eucToR2 B) (eucToR2 A) (eucToR2 C)) < Real.pi / 2 := by
      unfold GeoLib.degToRad
      have hlt90 : angMeasureR2 (eucToR2 B) (eucToR2 A) (eucToR2 C) < 90 := h4
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hrad_lt⟩
  have h_cosB : 0 < GeoLib.cosDeg (angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)) := by
    have hlo := angMeasureR2_nonneg hAB' hBC'.symm
    have hpi := Real.pi_pos
    have hrad_lt : GeoLib.degToRad (angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 C)) < Real.pi / 2 := by
      unfold GeoLib.degToRad
      have hlt90 : angMeasureR2 (eucToR2 A) (eucToR2 B) (eucToR2 C) < 90 := h5
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    exact Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (neg_lt_zero.mpr (div_pos Real.pi_pos (by norm_num)))
      (by unfold GeoLib.degToRad; exact div_nonneg (mul_nonneg hlo hpi.le) (by norm_num)), hrad_lt⟩
  rw [cosDeg_angMeasureR2 hAB'.symm hAC'.symm] at h_cosA
  rw [cosDeg_angMeasureR2 hAB' hBC'.symm] at h_cosB
  have hdotA : 0 < vdot (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) :=
    (div_pos_iff.mp h_cosA).elim (fun h => h.1) (fun h => absurd (mul_pos (distR2_pos_of_ne hAB'.symm) (distR2_pos_of_ne hAC'.symm)) (not_lt_of_ge h.2.le))
  have hdotB : 0 < vdot (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 C) (eucToR2 B)) :=
    (div_pos_iff.mp h_cosB).elim (fun h => h.1) (fun h => absurd (mul_pos (distR2_pos_of_ne hAB') (distR2_pos_of_ne hBC'.symm)) (not_lt_of_ge h.2.le))
  have hnorm_pos : 0 < normSq (vsub (eucToR2 B) (eucToR2 A)) := normSq_pos_of_ne (vsub_ne_zero hAB'.symm)
  have ht_eq : t * normSq (vsub (eucToR2 B) (eucToR2 A)) =
      vdot (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) := by
    unfold normSq vdot vsub at hdot0 ⊢; dsimp only at hdot0 ⊢
    linear_combination hdot0 - ((eucToR2 B).1 - (eucToR2 A).1) * hHx - ((eucToR2 B).2 - (eucToR2 A).2) * hHy
  have h1t_eq : (1 - t) * normSq (vsub (eucToR2 B) (eucToR2 A)) =
      vdot (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 C) (eucToR2 B)) := by
    unfold normSq vdot vsub at ht_eq ⊢; dsimp only at ht_eq ⊢; linarith
  have ht0 : 0 < t := by nlinarith
  have ht1 : t < 1 := by nlinarith
  change betweenR2 (eucToR2 A) (eucToR2 H) (eucToR2 B)
  refine ⟨t, ht0, ht1, ?_, hAB'⟩
  ext <;> dsimp only <;> [exact hHx; exact hHy]

lemma u_parallelogram_diagonal_opposite_side (A B C D : E2)
    (hAC : A ≠ C) (h : GeoLib.parallelogram A B C D) :
    ¬ GeoLib.sameSide B D (GeoLib.EuclidGeom.lineOf A C) := by
  have hAC' : eucToR2 A ≠ eucToR2 C := fun he => hAC (eucToR2_injective he)
  obtain ⟨hnc, hx, hy⟩ := h
  change ¬ sameSideR2 (eucToR2 B) (eucToR2 D) (lineOfR2 (eucToR2 A) (eucToR2 C))
  rw [sameSideR2_lineOf_iff hAC']
  have hvc_eq : vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 D) (eucToR2 A)) =
      -vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 B) (eucToR2 A)) := by
    unfold vcross vsub
    linear_combination ((eucToR2 C).1 - (eucToR2 A).1) * hy - ((eucToR2 C).2 - (eucToR2 A).2) * hx
  rw [hvc_eq]
  have hvc_ne : vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 B) (eucToR2 A)) ≠ 0 := by
    intro hc; apply hnc
    change vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) = 0
    unfold vcross vsub at hc ⊢; dsimp only at hc ⊢; linarith
  have hsq : 0 < (vcross (vsub (eucToR2 C) (eucToR2 A)) (vsub (eucToR2 B) (eucToR2 A))) ^ 2 :=
    sq_pos_of_ne_zero hvc_ne
  nlinarith

lemma u_parallelogram_vertex_interior_opposite_angle (A B C D : E2)
    (hAB : A ≠ B) (hAD : A ≠ D) (h : GeoLib.parallelogram A B C D) :
    GeoLib.interior C B A D := by
  have hAB' : eucToR2 A ≠ eucToR2 B := fun he => hAB (eucToR2_injective he)
  have hAD' : eucToR2 A ≠ eucToR2 D := fun he => hAD (eucToR2_injective he)
  obtain ⟨hnc, hx, hy⟩ := h
  change sameSideR2 (eucToR2 C) (eucToR2 D) (lineOfR2 (eucToR2 B) (eucToR2 A)) ∧
         sameSideR2 (eucToR2 C) (eucToR2 B) (lineOfR2 (eucToR2 A) (eucToR2 D))
  rw [sameSideR2_lineOf_iff hAB'.symm, sameSideR2_lineOf_iff hAD']
  have hvc_ne : vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) ≠ 0 := hnc
  have h1 : vcross (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 C) (eucToR2 B)) =
      -vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) := by
    unfold vcross vsub; ring
  have h2 : vcross (vsub (eucToR2 A) (eucToR2 B)) (vsub (eucToR2 D) (eucToR2 B)) =
      -vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) := by
    unfold vcross vsub; dsimp only
    linear_combination ((eucToR2 A).1 - (eucToR2 B).1) * hy - ((eucToR2 A).2 - (eucToR2 B).2) * hx
  have h3 : vcross (vsub (eucToR2 D) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) =
      -vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) := by
    unfold vcross vsub; dsimp only
    linear_combination ((eucToR2 C).2 - (eucToR2 A).2) * hx - ((eucToR2 C).1 - (eucToR2 A).1) * hy
  have h4 : vcross (vsub (eucToR2 D) (eucToR2 A)) (vsub (eucToR2 B) (eucToR2 A)) =
      -vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) := by
    unfold vcross vsub; dsimp only
    linear_combination ((eucToR2 B).2 - (eucToR2 A).2) * hx - ((eucToR2 B).1 - (eucToR2 A).1) * hy
  rw [h1, h2, h3, h4]
  exact ⟨by nlinarith [mul_self_pos.mpr hvc_ne], by nlinarith [mul_self_pos.mpr hvc_ne]⟩

lemma u_two_interior_cevians_not_parallel (A B C D E : E2)
    (h1 : GeoLib.ncoll A B C) (h2 : GeoLib.between B D C) (h3 : GeoLib.between C E A) :
    ¬ GeoLib.para_strict (GeoLib.EuclidGeom.lineOf A D) (GeoLib.EuclidGeom.lineOf B E) := by
  have hnc_BCA : GeoLib.ncoll B C A := by
    intro hc; apply h1
    change vcross (vsub (eucToR2 C) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B)) = 0 at hc
    change vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) = 0
    unfold vcross vsub at hc ⊢; dsimp only at hc ⊢; linarith
  have hAD : A ≠ D := ncoll_between_ne_E2 h1 h2
  have hBE : B ≠ E := ncoll_between_ne_E2 hnc_BCA h3
  have hAD' : eucToR2 A ≠ eucToR2 D := fun h => hAD (eucToR2_injective h)
  have hBE' : eucToR2 B ≠ eucToR2 E := fun h => hBE (eucToR2_injective h)
  obtain ⟨s, hs0, hs1, hD, _⟩ := h2
  obtain ⟨t, ht0, ht1, hE, _⟩ := h3
  have hDx : (eucToR2 D).1 = (eucToR2 B).1 + s * ((eucToR2 C).1 - (eucToR2 B).1) := congrArg Prod.fst hD
  have hDy : (eucToR2 D).2 = (eucToR2 B).2 + s * ((eucToR2 C).2 - (eucToR2 B).2) := congrArg Prod.snd hD
  have hEx : (eucToR2 E).1 = (eucToR2 C).1 + t * ((eucToR2 A).1 - (eucToR2 C).1) := congrArg Prod.fst hE
  have hEy : (eucToR2 E).2 = (eucToR2 C).2 + t * ((eucToR2 A).2 - (eucToR2 C).2) := congrArg Prod.snd hE
  change ¬ paraStrictR2 (lineOfR2 (eucToR2 A) (eucToR2 D)) (lineOfR2 (eucToR2 B) (eucToR2 E))
  rw [paraStrictR2_lineOf_iff hAD' hBE']
  rintro ⟨hvc0, _⟩
  have hvc_eq : vcross (vsub (eucToR2 D) (eucToR2 A)) (vsub (eucToR2 E) (eucToR2 B)) =
      ((1 - s) * (1 - t) + s) * vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) := by
    unfold vcross vsub
    linear_combination ((eucToR2 E).2 - (eucToR2 B).2) * hDx - ((eucToR2 E).1 - (eucToR2 B).1) * hDy +
      ((eucToR2 B).1 - (eucToR2 A).1 + s * ((eucToR2 C).1 - (eucToR2 B).1)) * hEy -
      ((eucToR2 B).2 - (eucToR2 A).2 + s * ((eucToR2 C).2 - (eucToR2 B).2)) * hEx
  rw [hvc_eq] at hvc0
  have hc_pos : 0 < (1 - s) * (1 - t) + s := by nlinarith
  have hnc_ne : vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) ≠ 0 := h1
  exact hnc_ne ((mul_eq_zero.mp hvc0).resolve_left hc_pos.ne')

end GeoLib.Mathlib
