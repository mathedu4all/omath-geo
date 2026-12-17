import GeoLib.Model.R2.Core

/-!
# GeoLib.Model.R2.Angles — Angle, Trigonometry, Directed Angle, and Arc Lemmas in `ℝ × ℝ`

Proves all degree-angle, trigonometry, directed-angle, arc-addition, and Law-of-Cosines
identities on `R2 := ℝ × ℝ` using elementary vector dot/cross algebra and `Real.arccos`.
-/

namespace GeoLib.Model.R2

-- ── 0. Pure 2D unit-vector addition identity ─────────────────────────────────

lemma unit_vec_add_id (u v w : R2) (hv : v.1 ^ 2 + v.2 ^ 2 = 1) :
    vdot u v * vdot v w - vcross u v * vcross v w = vdot u w ∧
    vcross u v * vdot v w + vdot u v * vcross v w = vcross u w := by
  unfold vdot vcross
  constructor
  · linear_combination (u.1 * w.1 + u.2 * w.2) * hv
  · linear_combination (u.1 * w.2 - u.2 * w.1) * hv

lemma sin_nonpos_on_pi_two_pi {x : ℝ} (h1 : Real.pi ≤ x) (h2 : x ≤ 2 * Real.pi) : Real.sin x ≤ 0 := by
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := x - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at h
  linarith

-- ── 1. Cosine & sine of `angMeasureR2` ───────────────────────────────────────

noncomputable def cosAngleVal (A B C : R2) : ℝ :=
  vdot (vsub A B) (vsub C B) / (distR2 A B * distR2 C B)

lemma cosAngleVal_comm (A B C : R2) : cosAngleVal A B C = cosAngleVal C B A := by
  unfold cosAngleVal
  rw [vdot_comm, mul_comm (distR2 A B)]

lemma cosAngleVal_mem_Icc {A B C : R2} (hAB : A ≠ B) (hCB : C ≠ B) :
    -1 ≤ cosAngleVal A B C ∧ cosAngleVal A B C ≤ 1 := by
  unfold cosAngleVal
  have hden : 0 < distR2 A B * distR2 C B := mul_pos (distR2_pos_of_ne hAB) (distR2_pos_of_ne hCB)
  have habs : |vdot (vsub A B) (vsub C B)| ≤ distR2 A B * distR2 C B := vdot_abs_le _ _
  rw [abs_le] at habs
  constructor
  · rw [le_div_iff₀ hden]; linarith
  · rw [div_le_iff₀ hden]; linarith

lemma degToRad_angMeasureR2 {A B C : R2} (hAB : A ≠ B) (hCB : C ≠ B) :
    GeoLib.degToRad (angMeasureR2 A B C) = Real.arccos (cosAngleVal A B C) := by
  have hcond : ¬ (A = B ∨ B = C) := by
    push_neg; exact ⟨hAB, Ne.symm hCB⟩
  unfold GeoLib.degToRad angMeasureR2 cosAngleVal
  rw [if_neg hcond]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]

lemma cosDeg_angMeasureR2 {A B C : R2} (hAB : A ≠ B) (hCB : C ≠ B) :
    GeoLib.cosDeg (angMeasureR2 A B C) = cosAngleVal A B C := by
  unfold GeoLib.cosDeg
  rw [degToRad_angMeasureR2 hAB hCB]
  obtain ⟨hlo, hhi⟩ := cosAngleVal_mem_Icc hAB hCB
  exact Real.cos_arccos hlo hhi

lemma sinDeg_angMeasureR2 {A B C : R2} (hAB : A ≠ B) (hCB : C ≠ B) :
    GeoLib.sinDeg (angMeasureR2 A B C) = |vcross (vsub A B) (vsub C B)| / (distR2 A B * distR2 C B) := by
  unfold GeoLib.sinDeg
  rw [degToRad_angMeasureR2 hAB hCB, Real.sin_arccos]
  have hden : 0 < distR2 A B * distR2 C B := mul_pos (distR2_pos_of_ne hAB) (distR2_pos_of_ne hCB)
  have hden_ne : distR2 A B * distR2 C B ≠ 0 := ne_of_gt hden
  have hsq : 1 - (cosAngleVal A B C) ^ 2 =
      (|vcross (vsub A B) (vsub C B)| / (distR2 A B * distR2 C B)) ^ 2 := by
    unfold cosAngleVal
    rw [div_pow, div_pow, sq_abs, mul_pow]
    have h1 : (distR2 A B) ^ 2 = normSq (vsub A B) := vnorm_sq _
    have h2 : (distR2 C B) ^ 2 = normSq (vsub C B) := vnorm_sq _
    have h1_ne : distR2 A B ≠ 0 := ne_of_gt (distR2_pos_of_ne hAB)
    have h2_ne : distR2 C B ≠ 0 := ne_of_gt (distR2_pos_of_ne hCB)
    have hlag := lagrange_id (vsub A B) (vsub C B)
    field_simp [h1_ne, h2_ne]
    rw [h1, h2]
    linarith
  rw [hsq, Real.sqrt_sq (div_nonneg (abs_nonneg _) (le_of_lt hden))]

lemma angMeasureR2_comm (A B C : R2) : angMeasureR2 A B C = angMeasureR2 C B A := by
  unfold angMeasureR2
  by_cases h : A = B ∨ B = C
  · have h' : C = B ∨ B = A := by rcases h with rfl | rfl; exact Or.inr rfl; exact Or.inl rfl
    rw [if_pos h, if_pos h']
  · have h' : ¬ (C = B ∨ B = A) := by
      intro hc; apply h; rcases hc with rfl | rfl; exact Or.inr rfl; exact Or.inl rfl
    rw [if_neg h, if_neg h']
    have hc := cosAngleVal_comm A B C
    unfold cosAngleVal at hc
    rw [hc]

lemma angMeasureR2_nonneg {A B C : R2} (hAB : A ≠ B) (hCB : C ≠ B) :
    0 ≤ angMeasureR2 A B C := by
  have hcond : ¬ (A = B ∨ B = C) := by push_neg; exact ⟨hAB, Ne.symm hCB⟩
  unfold angMeasureR2
  rw [if_neg hcond]
  exact mul_nonneg (Real.arccos_nonneg _) (div_nonneg (by norm_num) (le_of_lt Real.pi_pos))

lemma angMeasureR2_le_180 {A B C : R2} (hAB : A ≠ B) (hCB : C ≠ B) :
    angMeasureR2 A B C ≤ 180 := by
  have hcond : ¬ (A = B ∨ B = C) := by push_neg; exact ⟨hAB, Ne.symm hCB⟩
  unfold angMeasureR2
  rw [if_neg hcond]
  have h1 : Real.arccos (cosAngleVal A B C) ≤ Real.pi := Real.arccos_le_pi _
  have h2 : (0 : ℝ) ≤ 180 / Real.pi := div_nonneg (by norm_num) (le_of_lt Real.pi_pos)
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h4 : Real.pi * (180 / Real.pi) = 180 := by field_simp [hpi]
  unfold cosAngleVal at h3
  linarith

lemma angMeasureR2_eq_iff_cos_eq {A B C D E F : R2}
    (hAB : A ≠ B) (hCB : C ≠ B) (hDE : D ≠ E) (hFE : F ≠ E) :
    angMeasureR2 A B C = angMeasureR2 D E F ↔ cosAngleVal A B C = cosAngleVal D E F := by
  constructor
  · intro heq
    have h1 := cosDeg_angMeasureR2 hAB hCB
    have h2 := cosDeg_angMeasureR2 hDE hFE
    rw [heq] at h1
    exact h1.symm.trans h2
  · intro hcos
    have hcond1 : ¬ (A = B ∨ B = C) := by push_neg; exact ⟨hAB, Ne.symm hCB⟩
    have hcond2 : ¬ (D = E ∨ E = F) := by push_neg; exact ⟨hDE, Ne.symm hFE⟩
    unfold angMeasureR2
    rw [if_neg hcond1, if_neg hcond2]
    unfold cosAngleVal at hcos
    rw [hcos]

lemma angMeasureR2_eq_90_iff (A B C : R2) :
    angMeasureR2 A B C = 90 ↔ A ≠ B ∧ C ≠ B ∧ vdot (vsub A B) (vsub C B) = 0 := by
  constructor
  · intro h90
    have hcond : ¬ (A = B ∨ B = C) := by
      intro hc
      unfold angMeasureR2 at h90
      rw [if_pos hc] at h90
      norm_num at h90
    push_neg at hcond
    have hAB : A ≠ B := hcond.1
    have hCB : C ≠ B := Ne.symm hcond.2
    have hcos : cosAngleVal A B C = 0 := by
      rw [← cosDeg_angMeasureR2 hAB hCB, h90]
      unfold GeoLib.cosDeg GeoLib.degToRad
      have harg : (90 : ℝ) * Real.pi / 180 = Real.pi / 2 := by ring
      rw [harg, Real.cos_pi_div_two]
    unfold cosAngleVal at hcos
    have hden : distR2 A B * distR2 C B ≠ 0 := ne_of_gt (mul_pos (distR2_pos_of_ne hAB) (distR2_pos_of_ne hCB))
    exact ⟨hAB, hCB, (div_eq_zero_iff.mp hcos).resolve_right hden⟩
  · rintro ⟨hAB, hCB, hdot⟩
    have hcond : ¬ (A = B ∨ B = C) := by push_neg; exact ⟨hAB, Ne.symm hCB⟩
    unfold angMeasureR2
    rw [if_neg hcond, hdot, zero_div, Real.arccos_zero]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
    ring

-- ── 2. Collinear / betweenness angle values & noncollinear range ─────────────

lemma cosAngleVal_smul_right {A B C C' : R2} {t : ℝ} (ht : 0 < t)
    (h : vsub C' B = vsmul t (vsub C B)) :
    cosAngleVal A B C' = cosAngleVal A B C := by
  unfold cosAngleVal distR2
  rw [h, vnorm_smul, abs_of_pos ht]
  have hd : vdot (vsub A B) (vsmul t (vsub C B)) = t * vdot (vsub A B) (vsub C B) := by
    unfold vdot vsmul; ring
  rw [hd]
  have htne : t ≠ 0 := ne_of_gt ht
  have h1 : vnorm (vsub A B) * (t * vnorm (vsub C B)) = t * (vnorm (vsub A B) * vnorm (vsub C B)) := by ring
  rw [h1, mul_div_mul_left _ _ htne]

lemma angMeasureR2_ray_between (X : R2) {A B C : R2} (h : betweenR2 A B C) :
    angMeasureR2 X A B = angMeasureR2 X A C := by
  rcases h with ⟨t, ht0, _, hB, hAC⟩
  have hAB : A ≠ B := by
    intro heq
    apply hAC
    have h1 : t * (C.1 - A.1) = 0 := by have := congrArg Prod.fst (heq.trans hB); dsimp at this; linarith
    have h2 : t * (C.2 - A.2) = 0 := by have := congrArg Prod.snd (heq.trans hB); dsimp at this; linarith
    have h1' : C.1 - A.1 = 0 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt ht0)
    have h2' : C.2 - A.2 = 0 := (mul_eq_zero.mp h2).resolve_left (ne_of_gt ht0)
    exact Prod.ext (by linarith) (by linarith)
  by_cases hXA : X = A
  · subst hXA
    unfold angMeasureR2; simp
  · rw [angMeasureR2_eq_iff_cos_eq hXA (Ne.symm hAB) hXA (Ne.symm hAC)]
    have hsub : vsub B A = vsmul t (vsub C A) := by
      rw [hB]; unfold vsub vsmul; ext <;> simp
    exact cosAngleVal_smul_right ht0 hsub

lemma straight_angle_between_R2 {A M B : R2} (h : betweenR2 A M B) :
    angMeasureR2 A M B = 180 := by
  rcases h with ⟨t, ht0, ht1, hM, hAB⟩
  have htne : t ≠ 0 := ne_of_gt ht0
  have h1tne : 1 - t ≠ 0 := by linarith
  have hAM : A ≠ M := by
    intro heq; apply hAB
    have h1 : t * (B.1 - A.1) = 0 := by have := congrArg Prod.fst (heq.trans hM); dsimp at this; linarith
    have h2 : t * (B.2 - A.2) = 0 := by have := congrArg Prod.snd (heq.trans hM); dsimp at this; linarith
    exact Prod.ext (by linarith [(mul_eq_zero.mp h1).resolve_left htne])
                   (by linarith [(mul_eq_zero.mp h2).resolve_left htne])
  have hBM : B ≠ M := by
    intro heq; apply hAB
    have h1 : (1 - t) * (B.1 - A.1) = 0 := by have := congrArg Prod.fst (heq.trans hM); dsimp at this; linarith
    have h2 : (1 - t) * (B.2 - A.2) = 0 := by have := congrArg Prod.snd (heq.trans hM); dsimp at this; linarith
    exact Prod.ext (by linarith [(mul_eq_zero.mp h1).resolve_left h1tne])
                   (by linarith [(mul_eq_zero.mp h2).resolve_left h1tne])
  have hcond : ¬ (A = M ∨ M = B) := by push_neg; exact ⟨hAM, Ne.symm hBM⟩
  have hcos : cosAngleVal A M B = -1 := by
    set s := -(1 - t) / t
    have hBM_sub : vsub B M = vsmul s (vsub A M) := by
      rw [hM]; unfold vsub vsmul
      apply Prod.ext <;> simp only [s] <;> field_simp [htne] <;> ring
    have hs_neg : s < 0 := div_neg_of_neg_of_pos (by linarith) ht0
    have hs_ne : s ≠ 0 := ne_of_lt hs_neg
    unfold cosAngleVal distR2
    rw [hBM_sub, vnorm_smul, abs_of_neg hs_neg]
    have hd : vdot (vsub A M) (vsmul s (vsub A M)) = s * normSq (vsub A M) := by
      unfold vdot vsmul normSq; ring
    rw [hd, ← vnorm_sq (vsub A M)]
    have hne1 : vnorm (vsub A M) ≠ 0 := ne_of_gt (vnorm_pos_of_ne (vsub_ne_zero hAM))
    field_simp [hne1, hs_ne]
    ring
  unfold angMeasureR2
  rw [if_neg hcond]
  unfold cosAngleVal at hcos
  rw [hcos, Real.arccos_neg_one]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]

lemma coll_exists_scalar {A B C : R2} (hcoll : collR2 A B C) (hAB : A ≠ B) :
    ∃ s : ℝ, vsub C B = vsmul s (vsub A B) := by
  unfold collR2 vcross vsub at hcoll
  dsimp only at hcoll
  have hnz : A.1 - B.1 ≠ 0 ∨ A.2 - B.2 ≠ 0 := by
    by_contra hc; push_neg at hc
    exact hAB (Prod.ext (by linarith) (by linarith))
  rcases hnz with hx | hy
  · refine ⟨(C.1 - B.1) / (A.1 - B.1), ?_⟩
    unfold vsub vsmul
    apply Prod.ext <;> dsimp only
    · field_simp [hx]
    · field_simp [hx]; linarith
  · refine ⟨(C.2 - B.2) / (A.2 - B.2), ?_⟩
    unfold vsub vsmul
    apply Prod.ext <;> dsimp only
    · field_simp [hy]; linarith
    · field_simp [hy]

lemma zero_angle_collinear_R2 {A B C : R2}
    (hcoll : collR2 A B C) (hnb : ¬ betweenR2 A B C) (hAB : A ≠ B) (hCB : C ≠ B) :
    angMeasureR2 A B C = 0 := by
  obtain ⟨s, hs⟩ := coll_exists_scalar hcoll hAB
  have hs_ne : s ≠ 0 := by
    intro h0; subst h0
    apply hCB
    rw [vsub_eq_zero.symm, hs]; unfold vsmul; simp
  have hs_pos : 0 < s := by
    by_contra hle; push_neg at hle
    have hneg : s < 0 := lt_of_le_of_ne hle hs_ne
    apply hnb
    have h1 : C.1 - B.1 = s * (A.1 - B.1) := congrArg Prod.fst hs
    have h2 : C.2 - B.2 = s * (A.2 - B.2) := congrArg Prod.snd hs
    refine ⟨1 / (1 - s), div_pos one_pos (by linarith), ?_, ?_, ?_⟩
    · rw [div_lt_one (by linarith)]; linarith
    · have hden : (1 - s : ℝ) ≠ 0 := by linarith
      apply Prod.ext <;> dsimp only <;> field_simp [hden] <;> linarith
    · intro hAC; subst hAC
      have hx : (1 - s) * (A.1 - B.1) = 0 := by linarith
      have hy : (1 - s) * (A.2 - B.2) = 0 := by linarith
      exact hAB (Prod.ext (by linarith [(mul_eq_zero.mp hx).resolve_left (by linarith)])
                          (by linarith [(mul_eq_zero.mp hy).resolve_left (by linarith)]))
  have hcos : cosAngleVal A B C = 1 := by
    unfold cosAngleVal distR2
    rw [hs, vnorm_smul, abs_of_pos hs_pos]
    have hd : vdot (vsub A B) (vsmul s (vsub A B)) = s * normSq (vsub A B) := by
      unfold vdot vsmul normSq; ring
    rw [hd, ← vnorm_sq (vsub A B)]
    have hne1 : vnorm (vsub A B) ≠ 0 := ne_of_gt (vnorm_pos_of_ne (vsub_ne_zero hAB))
    field_simp [hne1, ne_of_gt hs_pos]
    ring
  have hcond : ¬ (A = B ∨ B = C) := by push_neg; exact ⟨hAB, Ne.symm hCB⟩
  unfold angMeasureR2
  rw [if_neg hcond]
  unfold cosAngleVal at hcos
  rw [hcos, Real.arccos_one, zero_mul]

lemma noncollinear_angle_range_R2 {A B C : R2} (hnc : ncollR2 A B C) :
    0 < angMeasureR2 A B C ∧ angMeasureR2 A B C < 180 := by
  have hAB : A ≠ B := by
    intro h; subst h; apply hnc; unfold collR2 vcross vsub; ring
  have hCB : C ≠ B := by
    intro h; subst h; apply hnc; unfold collR2 vcross vsub; ring
  have hsin_pos : 0 < GeoLib.sinDeg (angMeasureR2 A B C) := by
    rw [sinDeg_angMeasureR2 hAB hCB]
    apply div_pos
    · rw [abs_pos]
      intro h0
      apply hnc
      unfold collR2
      unfold vcross vsub at h0 ⊢
      dsimp only at h0 ⊢
      linarith
    · exact mul_pos (distR2_pos_of_ne hAB) (distR2_pos_of_ne hCB)
  have hlo := angMeasureR2_nonneg hAB hCB
  have hhi := angMeasureR2_le_180 hAB hCB
  constructor
  · refine lt_of_le_of_ne hlo ?_
    intro h0
    rw [← h0] at hsin_pos
    unfold GeoLib.sinDeg GeoLib.degToRad at hsin_pos
    simp at hsin_pos
  · refine lt_of_le_of_ne hhi ?_
    intro h180
    rw [h180] at hsin_pos
    unfold GeoLib.sinDeg GeoLib.degToRad at hsin_pos
    have harg : (180 : ℝ) * Real.pi / 180 = Real.pi := by ring
    rw [harg, Real.sin_pi] at hsin_pos
    linarith

lemma angle_range_noncollinear_R2 {A B C : R2}
    (hlo : 0 < angMeasureR2 A B C) (hhi : angMeasureR2 A B C < 180) :
    ncollR2 A B C := by
  have hAB : A ≠ B := by
    intro h; subst h; unfold angMeasureR2 at hlo; simp at hlo; linarith
  have hCB : C ≠ B := by
    intro h; subst h; unfold angMeasureR2 at hlo; simp at hlo; linarith
  intro hcoll
  by_cases hb : betweenR2 A B C
  · have h180 := straight_angle_between_R2 hb; linarith
  · have h0 := zero_angle_collinear_R2 hcoll hb hAB hCB; linarith

-- ── 3. Supplementary angles & trigonometry ───────────────────────────────────

lemma straight_angle_R2 {A M B P : R2} (hb : betweenR2 A M B) (hPM : P ≠ M) :
    angMeasureR2 A M P + angMeasureR2 P M B = 180 := by
  rcases hb with ⟨t, ht0, ht1, hM, hAB⟩
  have htne : t ≠ 0 := ne_of_gt ht0
  have h1tne : 1 - t ≠ 0 := by linarith
  have hAM : A ≠ M := by
    intro heq; apply hAB
    have h1 : t * (B.1 - A.1) = 0 := by have := congrArg Prod.fst (heq.trans hM); dsimp at this; linarith
    have h2 : t * (B.2 - A.2) = 0 := by have := congrArg Prod.snd (heq.trans hM); dsimp at this; linarith
    exact Prod.ext (by linarith [(mul_eq_zero.mp h1).resolve_left htne])
                   (by linarith [(mul_eq_zero.mp h2).resolve_left htne])
  have hBM : B ≠ M := by
    intro heq; apply hAB
    have h1 : (1 - t) * (B.1 - A.1) = 0 := by have := congrArg Prod.fst (heq.trans hM); dsimp at this; linarith
    have h2 : (1 - t) * (B.2 - A.2) = 0 := by have := congrArg Prod.snd (heq.trans hM); dsimp at this; linarith
    exact Prod.ext (by linarith [(mul_eq_zero.mp h1).resolve_left h1tne])
                   (by linarith [(mul_eq_zero.mp h2).resolve_left h1tne])
  set s := -(1 - t) / t
  have hBM_sub : vsub B M = vsmul s (vsub A M) := by
    rw [hM]; unfold vsub vsmul
    apply Prod.ext <;> simp only [s] <;> field_simp [htne] <;> ring
  have hneg : s < 0 := div_neg_of_neg_of_pos (by linarith) ht0
  have hcos : cosAngleVal P M B = -cosAngleVal A M P := by
    rw [cosAngleVal_comm A M P]
    unfold cosAngleVal distR2
    rw [hBM_sub, vnorm_smul, abs_of_neg hneg]
    have hd : vdot (vsub P M) (vsmul s (vsub A M)) = s * vdot (vsub P M) (vsub A M) := by
      unfold vdot vsmul; ring
    rw [hd]
    have hne : s ≠ 0 := ne_of_lt hneg
    have hne_p : vnorm (vsub P M) ≠ 0 := ne_of_gt (vnorm_pos_of_ne (vsub_ne_zero hPM))
    have hne_a : vnorm (vsub A M) ≠ 0 := ne_of_gt (vnorm_pos_of_ne (vsub_ne_zero hAM))
    field_simp [hne, hne_p, hne_a]
    ring
  have hcond1 : ¬ (A = M ∨ M = P) := by push_neg; exact ⟨hAM, Ne.symm hPM⟩
  have hcond2 : ¬ (P = M ∨ M = B) := by push_neg; exact ⟨hPM, Ne.symm hBM⟩
  unfold angMeasureR2
  rw [if_neg hcond1, if_neg hcond2]
  unfold cosAngleVal at hcos
  rw [hcos, Real.arccos_neg]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi]
  ring

lemma trig_supplementary_R2 {A D B C : R2} (hAD : A ≠ D) (hb : betweenR2 B D C) :
    GeoLib.sinDeg (angMeasureR2 A D B) = GeoLib.sinDeg (angMeasureR2 A D C) ∧
    GeoLib.cosDeg (angMeasureR2 A D B) = -GeoLib.cosDeg (angMeasureR2 A D C) := by
  have hsum : angMeasureR2 B D A + angMeasureR2 A D C = 180 := straight_angle_R2 hb hAD
  rw [angMeasureR2_comm B D A] at hsum
  have hrad : GeoLib.degToRad (angMeasureR2 A D B) = Real.pi - GeoLib.degToRad (angMeasureR2 A D C) := by
    unfold GeoLib.degToRad
    have h1 : angMeasureR2 A D B = 180 - angMeasureR2 A D C := by linarith
    rw [h1]; ring
  constructor
  · unfold GeoLib.sinDeg; rw [hrad, Real.sin_pi_sub]
  · unfold GeoLib.cosDeg; rw [hrad, Real.cos_pi_sub]

lemma trig_right_triangle_R2 {A B C : R2}
    (hAC : A ≠ C) (hAB : A ≠ B) (_hBC : B ≠ C)
    (hperp : vdot (vsub A B) (vsub C B) = 0) :
    GeoLib.cosDeg (angMeasureR2 B A C) * distR2 A C = distR2 A B ∧
    distR2 A C * GeoLib.sinDeg (angMeasureR2 B A C) = distR2 B C := by
  rw [cosDeg_angMeasureR2 (Ne.symm hAB) (Ne.symm hAC), sinDeg_angMeasureR2 (Ne.symm hAB) (Ne.symm hAC)]
  unfold cosAngleVal
  have hAB_pos : 0 < distR2 A B := distR2_pos_of_ne hAB
  have hAC_pos : 0 < distR2 A C := distR2_pos_of_ne hAC
  have hdot : vdot (vsub B A) (vsub C A) = (distR2 A B) ^ 2 := by
    rw [distR2_sq]
    unfold vdot vsub at hperp ⊢
    dsimp only at hperp ⊢
    linarith
  have hcross_sq : (vcross (vsub B A) (vsub C A)) ^ 2 = (distR2 A B * distR2 B C) ^ 2 := by
    rw [mul_pow, distR2_sq, distR2_sq]
    unfold vdot vsub at hperp
    unfold vcross vsub
    dsimp only at hperp ⊢
    linear_combination -((A.1 - B.1) * (C.1 - B.1) + (A.2 - B.2) * (C.2 - B.2)) * hperp
  have hcross_abs : |vcross (vsub B A) (vsub C A)| = distR2 A B * distR2 B C := by
    have hnn : 0 ≤ distR2 A B * distR2 B C := mul_nonneg (le_of_lt hAB_pos) (distR2_nonneg _ _)
    have : |vcross (vsub B A) (vsub C A)| ^ 2 = (distR2 A B * distR2 B C) ^ 2 := by
      rw [sq_abs]; exact hcross_sq
    nlinarith [abs_nonneg (vcross (vsub B A) (vsub C A))]
  have hAB_ne : distR2 A B ≠ 0 := ne_of_gt hAB_pos
  have hAC_ne : distR2 A C ≠ 0 := ne_of_gt hAC_pos
  rw [distR2_comm B A, distR2_comm C A]
  constructor
  · rw [hdot]; field_simp [hAB_ne, hAC_ne]; ring
  · rw [hcross_abs]; field_simp [hAB_ne, hAC_ne]; ring

lemma law_of_cosines_R2 {A B C : R2} (hAB : A ≠ B) (hCB : C ≠ B) :
    (distR2 A C) ^ 2 = (distR2 A B) ^ 2 + (distR2 C B) ^ 2 -
      2 * distR2 A B * distR2 C B * GeoLib.cosDeg (angMeasureR2 A B C) := by
  rw [cosDeg_angMeasureR2 hAB hCB]
  unfold cosAngleVal
  have hden : distR2 A B * distR2 C B ≠ 0 := ne_of_gt (mul_pos (distR2_pos_of_ne hAB) (distR2_pos_of_ne hCB))
  have h1 : 2 * distR2 A B * distR2 C B * (vdot (vsub A B) (vsub C B) / (distR2 A B * distR2 C B)) =
      2 * vdot (vsub A B) (vsub C B) := by
    field_simp [hden]; ring
  rw [h1, distR2_sq, distR2_sq, distR2_sq]
  unfold vdot vsub
  ring

-- ── 4. Angle additivity in `interior` (`angle_sum_split`) ────────────────────

lemma sameSideR2_lineOf_iff {A B P Q : R2} (hAB : A ≠ B) :
    sameSideR2 P Q (lineOfR2 A B) ↔ 0 < vcross (vsub B A) (vsub P A) * vcross (vsub B A) (vsub Q A) := by
  unfold sameSideR2 lineOfR2
  rw [dif_neg hAB]
  dsimp only
  rw [evalLine_canonLineOf_formula hAB, evalLine_canonLineOf_formula hAB]
  have hd : 0 < (distR2 A B) ^ 2 := sq_pos_of_pos (distR2_pos_of_ne hAB)
  split_ifs
  · have heq : 1 * (vcross (vsub B A) (vsub P A) / distR2 A B) *
        (1 * (vcross (vsub B A) (vsub Q A) / distR2 A B)) =
        (vcross (vsub B A) (vsub P A) * vcross (vsub B A) (vsub Q A)) / (distR2 A B) ^ 2 := by ring
    rw [heq, div_pos_iff_of_pos_right hd]
  · have heq : -1 * (vcross (vsub B A) (vsub P A) / distR2 A B) *
        (-1 * (vcross (vsub B A) (vsub Q A) / distR2 A B)) =
        (vcross (vsub B A) (vsub P A) * vcross (vsub B A) (vsub Q A)) / (distR2 A B) ^ 2 := by ring
    rw [heq, div_pos_iff_of_pos_right hd]

lemma angle_sum_split_R2 {A B C D : R2} (hint : interiorR2 D A B C) :
    angMeasureR2 A B C = angMeasureR2 A B D + angMeasureR2 D B C := by
  rcases hint with ⟨hs1, hs2⟩
  have hAB : A ≠ B := by
    intro h; subst h; unfold sameSideR2 lineOfR2 at hs1; simp at hs1
  have hBC : B ≠ C := by
    intro h; subst h; unfold sameSideR2 lineOfR2 at hs2; simp at hs2
  have hCB : C ≠ B := Ne.symm hBC
  have hcross1 : 0 < vcross (vsub B A) (vsub D A) * vcross (vsub B A) (vsub C A) :=
    (sameSideR2_lineOf_iff hAB).mp hs1
  have hcross2 : 0 < vcross (vsub C B) (vsub D B) * vcross (vsub C B) (vsub A B) :=
    (sameSideR2_lineOf_iff hBC).mp hs2
  have hDB : D ≠ B := by
    intro h; subst h
    have : vcross (vsub D A) (vsub D A) = 0 := by unfold vcross; ring
    rw [this, zero_mul] at hcross1; linarith
  have hc1_eq : vcross (vsub B A) (vsub D A) = -vcross (vsub A B) (vsub D B) := by unfold vcross vsub; ring
  have hc2_eq : vcross (vsub B A) (vsub C A) = -vcross (vsub A B) (vsub C B) := by unfold vcross vsub; ring
  have hc3_eq : vcross (vsub C B) (vsub D B) = -vcross (vsub D B) (vsub C B) := by unfold vcross vsub; ring
  have hc4_eq : vcross (vsub C B) (vsub A B) = -vcross (vsub A B) (vsub C B) := by unfold vcross vsub; ring
  rw [hc1_eq, hc2_eq] at hcross1
  rw [hc3_eq, hc4_eq] at hcross2
  have hcross1' : 0 < vcross (vsub A B) (vsub D B) * vcross (vsub A B) (vsub C B) := by linarith
  have hcross2' : 0 < vcross (vsub D B) (vsub C B) * vcross (vsub A B) (vsub C B) := by linarith
  -- Unit vectors u, v, w from B
  let rA := distR2 A B
  let rD := distR2 D B
  let rC := distR2 C B
  have hrA : 0 < rA := distR2_pos_of_ne hAB
  have hrD : 0 < rD := distR2_pos_of_ne hDB
  have hrC : 0 < rC := distR2_pos_of_ne hCB
  let u : R2 := ((A.1 - B.1) / rA, (A.2 - B.2) / rA)
  let v : R2 := ((D.1 - B.1) / rD, (D.2 - B.2) / rD)
  let w : R2 := ((C.1 - B.1) / rC, (C.2 - B.2) / rC)
  have hv_unit : v.1 ^ 2 + v.2 ^ 2 = 1 := by
    have hsq : rD ^ 2 = (D.1 - B.1) ^ 2 + (D.2 - B.2) ^ 2 := distR2_sq D B
    have hne : rD ≠ 0 := ne_of_gt hrD
    dsimp only [v]; field_simp [hne]; linarith
  have huv_dot : vdot u v = cosAngleVal A B D := by
    unfold cosAngleVal vdot vsub; dsimp only [u, v, rA, rD]; ring
  have hvw_dot : vdot v w = cosAngleVal D B C := by
    unfold cosAngleVal vdot vsub; dsimp only [v, w, rD, rC]; ring
  have huw_dot : vdot u w = cosAngleVal A B C := by
    unfold cosAngleVal vdot vsub; dsimp only [u, w, rA, rC]; ring
  have huv_cross : vcross u v = vcross (vsub A B) (vsub D B) / (rA * rD) := by
    unfold vcross vsub; dsimp only [u, v]; ring
  have hvw_cross : vcross v w = vcross (vsub D B) (vsub C B) / (rD * rC) := by
    unfold vcross vsub; dsimp only [v, w]; ring
  have huw_cross : vcross u w = vcross (vsub A B) (vsub C B) / (rA * rC) := by
    unfold vcross vsub; dsimp only [u, w]; ring
  obtain ⟨hid_cos, hid_sin⟩ := unit_vec_add_id u v w hv_unit
  set α := GeoLib.degToRad (angMeasureR2 A B D)
  set β := GeoLib.degToRad (angMeasureR2 D B C)
  set γ := GeoLib.degToRad (angMeasureR2 A B C)
  have hα_def : α = Real.arccos (vdot u v) := by rw [huv_dot]; exact degToRad_angMeasureR2 hAB hDB
  have hβ_def : β = Real.arccos (vdot v w) := by rw [hvw_dot]; exact degToRad_angMeasureR2 hDB hCB
  have hγ_def : γ = Real.arccos (vdot u w) := by rw [huw_dot]; exact degToRad_angMeasureR2 hAB hCB
  have hcosα : Real.cos α = vdot u v := by rw [huv_dot]; exact cosDeg_angMeasureR2 hAB hDB
  have hcosβ : Real.cos β = vdot v w := by rw [hvw_dot]; exact cosDeg_angMeasureR2 hDB hCB
  have hcosγ : Real.cos γ = vdot u w := by rw [huw_dot]; exact cosDeg_angMeasureR2 hAB hCB
  have hsinα : Real.sin α = |vcross u v| := by
    have hs := sinDeg_angMeasureR2 hAB hDB
    unfold GeoLib.sinDeg at hs
    rw [hs, huv_cross, abs_div, abs_of_pos (mul_pos hrA hrD)]
  have hsinβ : Real.sin β = |vcross v w| := by
    have hs := sinDeg_angMeasureR2 hDB hCB
    unfold GeoLib.sinDeg at hs
    rw [hs, hvw_cross, abs_div, abs_of_pos (mul_pos hrD hrC)]
  have hαβ_eq : Real.cos (α + β) = Real.cos γ ∧ 0 < Real.sin (α + β) := by
    have hc_ne : vcross (vsub A B) (vsub C B) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hcross1'; linarith
    have hmul_pos : 0 < vcross u v * vcross v w := by
      rw [huv_cross, hvw_cross]
      have hc_sq : 0 < (vcross (vsub A B) (vsub C B)) ^ 2 := sq_pos_of_ne_zero hc_ne
      have hprod : 0 < (vcross (vsub A B) (vsub D B) * vcross (vsub D B) (vsub C B)) *
          (vcross (vsub A B) (vsub C B)) ^ 2 := by nlinarith only [hcross1', hcross2']
      have hnum : 0 < vcross (vsub A B) (vsub D B) * vcross (vsub D B) (vsub C B) := by nlinarith only [hprod, hc_sq]
      have hden : 0 < (rA * rD) * (rD * rC) := mul_pos (mul_pos hrA hrD) (mul_pos hrD hrC)
      have heq : vcross (vsub A B) (vsub D B) / (rA * rD) * (vcross (vsub D B) (vsub C B) / (rD * rC)) =
          (vcross (vsub A B) (vsub D B) * vcross (vsub D B) (vsub C B)) / ((rA * rD) * (rD * rC)) := by ring
      rw [heq]; exact div_pos hnum hden
    have habs_mul : |vcross u v| * |vcross v w| = vcross u v * vcross v w := by
      rw [← abs_mul, abs_of_pos hmul_pos]
    constructor
    · rw [Real.cos_add, hcosα, hcosβ, hsinα, hsinβ, habs_mul, hcosγ, hid_cos]
    · rw [Real.sin_add, hcosα, hcosβ, hsinα, hsinβ]
      by_cases hpos : 0 < vcross (vsub A B) (vsub C B)
      · have h1 : 0 < vcross u v := by
          rw [huv_cross]; exact div_pos (by nlinarith only [hcross1', hpos]) (mul_pos hrA hrD)
        have h2 : 0 < vcross v w := by
          rw [hvw_cross]; exact div_pos (by nlinarith only [hcross2', hpos]) (mul_pos hrD hrC)
        have h3 : 0 < vcross u w := by
          rw [huw_cross]; exact div_pos hpos (mul_pos hrA hrC)
        rw [abs_of_pos h1, abs_of_pos h2, hid_sin]
        exact h3
      · have hneg : vcross (vsub A B) (vsub C B) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc_ne
        have h1 : vcross u v < 0 := by
          rw [huv_cross]; exact div_neg_of_neg_of_pos (by nlinarith only [hcross1', hneg]) (mul_pos hrA hrD)
        have h2 : vcross v w < 0 := by
          rw [hvw_cross]; exact div_neg_of_neg_of_pos (by nlinarith only [hcross2', hneg]) (mul_pos hrD hrC)
        have h3 : vcross u w < 0 := by
          rw [huw_cross]; exact div_neg_of_neg_of_pos hneg (mul_pos hrA hrC)
        rw [abs_of_neg h1, abs_of_neg h2]
        linarith only [hid_sin, h3]
  have hα_pos : 0 ≤ α := by rw [hα_def]; exact Real.arccos_nonneg _
  have hβ_pos : 0 ≤ β := by rw [hβ_def]; exact Real.arccos_nonneg _
  have hα_le : α ≤ Real.pi := by rw [hα_def]; exact Real.arccos_le_pi _
  have hβ_le : β ≤ Real.pi := by rw [hβ_def]; exact Real.arccos_le_pi _
  have hγ_mem : γ ∈ Set.Icc 0 Real.pi :=
    ⟨by rw [hγ_def]; exact Real.arccos_nonneg _, by rw [hγ_def]; exact Real.arccos_le_pi _⟩
  have hαβ_le_pi : α + β ≤ Real.pi := by
    by_contra hgt; push_neg at hgt
    have hsin_le : Real.sin (α + β) ≤ 0 := sin_nonpos_on_pi_two_pi (le_of_lt hgt) (by linarith only [hα_le, hβ_le])
    linarith only [hsin_le, hαβ_eq.2]
  have hαβ_mem : α + β ∈ Set.Icc 0 Real.pi := ⟨by linarith only [hα_pos, hβ_pos], hαβ_le_pi⟩
  have hrad_eq : α + β = γ := Real.injOn_cos hαβ_mem hγ_mem hαβ_eq.1
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hmul : (angMeasureR2 A B D + angMeasureR2 D B C) * Real.pi = angMeasureR2 A B C * Real.pi := by
    dsimp only [α, β, γ, GeoLib.degToRad] at hrad_eq; linarith
  exact (mul_right_cancel₀ hpi hmul).symm

-- ── 5. Directed angles & circle arcs (`dangMeasureR2`, `arcMeasureR2`) ───────

lemma cos_sin_dangMeasureR2 {A V C : R2} (hAV : A ≠ V) (hCV : C ≠ V) :
    let θ := GeoLib.degToRad (dangMeasureR2 A V C)
    Real.cos θ = cosAngleVal A V C ∧
    Real.sin θ = vcross (vsub A V) (vsub C V) / (distR2 A V * distR2 C V) := by
  dsimp only
  have hcond : ¬ (A = V ∨ C = V) := by push_neg; exact ⟨hAV, hCV⟩
  unfold dangMeasureR2
  rw [if_neg hcond]
  by_cases hcr : 0 ≤ vcross (vsub A V) (vsub C V)
  · rw [if_pos hcr]
    constructor
    · exact cosDeg_angMeasureR2 hAV hCV
    · have hs := sinDeg_angMeasureR2 hAV hCV
      unfold GeoLib.sinDeg at hs
      rw [hs, abs_of_nonneg hcr]
  · rw [if_neg hcr]
    have hlt : vcross (vsub A V) (vsub C V) < 0 := not_le.mp hcr
    have hrad : GeoLib.degToRad (360 - angMeasureR2 A V C) =
        2 * Real.pi - GeoLib.degToRad (angMeasureR2 A V C) := by
      unfold GeoLib.degToRad; ring
    rw [hrad, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
    constructor
    · exact cosDeg_angMeasureR2 hAV hCV
    · have hs := sinDeg_angMeasureR2 hAV hCV
      unfold GeoLib.sinDeg at hs
      rw [hs, abs_of_neg hlt]
      ring

lemma dangMeasureR2_range {A V C : R2} (hAV : A ≠ V) (hCV : C ≠ V) :
    0 ≤ dangMeasureR2 A V C ∧ dangMeasureR2 A V C < 360 := by
  have hcond : ¬ (A = V ∨ C = V) := by push_neg; exact ⟨hAV, hCV⟩
  unfold dangMeasureR2
  rw [if_neg hcond]
  by_cases hcr : 0 ≤ vcross (vsub A V) (vsub C V)
  · rw [if_pos hcr]
    exact ⟨angMeasureR2_nonneg hAV hCV, by linarith [angMeasureR2_le_180 hAV hCV]⟩
  · rw [if_neg hcr]
    have hnc : ncollR2 A V C := by
      intro hc; apply hcr
      unfold collR2 at hc
      unfold vcross vsub at hc ⊢
      dsimp only at hc ⊢
      linarith
    obtain ⟨h0, h180⟩ := noncollinear_angle_range_R2 hnc
    constructor <;> linarith

lemma eq_of_cos_sin_eq_Ico {x y : ℝ}
    (hx : 0 ≤ x ∧ x < 2 * Real.pi) (hy : 0 ≤ y ∧ y < 2 * Real.pi)
    (hc : Real.cos x = Real.cos y) (hs : Real.sin x = Real.sin y) : x = y := by
  by_cases hxle : x ≤ Real.pi
  · by_cases hyle : y ≤ Real.pi
    · exact Real.injOn_cos ⟨hx.1, hxle⟩ ⟨hy.1, hyle⟩ hc
    · push_neg at hyle
      have hsx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hxle
      have hsy : Real.sin y < 0 := by
        have h1 : Real.sin (y - 2 * Real.pi) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
        rw [Real.sin_sub_two_pi] at h1; exact h1
      linarith
  · push_neg at hxle
    by_cases hyle : y ≤ Real.pi
    · have hsy : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hyle
      have hsx : Real.sin x < 0 := by
        have h1 : Real.sin (x - 2 * Real.pi) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
        rw [Real.sin_sub_two_pi] at h1; exact h1
      linarith
    · push_neg at hyle
      have hc' : Real.cos (2 * Real.pi - x) = Real.cos (2 * Real.pi - y) := by
        rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hc]
      have h1 : 2 * Real.pi - x ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      have h2 : 2 * Real.pi - y ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      have heq := Real.injOn_cos h1 h2 hc'
      linarith

lemma half_angle_sin_id (θ1 θ2 : ℝ) :
    Real.sin θ1 + Real.sin θ2 - Real.sin (θ1 + θ2) =
      4 * Real.sin (θ1 / 2) * Real.sin (θ2 / 2) * Real.sin ((θ1 + θ2) / 2) := by
  have s1 : Real.sin θ1 = 2 * Real.sin (θ1 / 2) * Real.cos (θ1 / 2) := by
    have := Real.sin_two_mul (θ1 / 2); ring_nf at this ⊢; linarith
  have s2 : Real.sin θ2 = 2 * Real.sin (θ2 / 2) * Real.cos (θ2 / 2) := by
    have := Real.sin_two_mul (θ2 / 2); ring_nf at this ⊢; linarith
  have s12 : Real.sin (θ1 + θ2) = 2 * Real.sin ((θ1 + θ2) / 2) * Real.cos ((θ1 + θ2) / 2) := by
    have := Real.sin_two_mul ((θ1 + θ2) / 2); ring_nf at this ⊢; linarith
  have ha1 : (θ1 + θ2) / 2 = θ1 / 2 + θ2 / 2 := by ring
  rw [s1, s2, s12, ha1, Real.sin_add, Real.cos_add]
  have hp1 := Real.sin_sq_add_cos_sq (θ1 / 2)
  have hp2 := Real.sin_sq_add_cos_sq (θ2 / 2)
  linear_combination
    -2 * Real.sin (θ1 / 2) * Real.cos (θ1 / 2) * hp2 -
    2 * Real.sin (θ2 / 2) * Real.cos (θ2 / 2) * hp1

lemma unit_vec_from_circle {P : R2} {W : CircleR2} (hP : onCircleR2 P W) :
    ((P.1 - W.center.1) / W.radius) ^ 2 + ((P.2 - W.center.2) / W.radius) ^ 2 = 1 := by
  have hsq : W.radius ^ 2 = (P.1 - W.center.1) ^ 2 + (P.2 - W.center.2) ^ 2 := by
    unfold onCircleR2 at hP; rw [← hP]; exact distR2_sq P W.center
  have hne : W.radius ≠ 0 := ne_of_gt W.radius_pos
  field_simp [hne]; linarith

lemma arc_addition_R2 {P Q R : R2} {W : CircleR2}
    (hP : onCircleR2 P W) (hQ : onCircleR2 Q W) (hR : onCircleR2 R W)
    (hccw : ccwR2 P Q R) :
    arcMeasureR2 W P R = arcMeasureR2 W P Q + arcMeasureR2 W Q R := by
  set O := W.center
  set rad := W.radius
  have hrad : 0 < rad := W.radius_pos
  have hrad_ne : rad ≠ 0 := ne_of_gt hrad
  have hPO : P ≠ O := fun h => by subst h; unfold onCircleR2 at hP; rw [distR2_self] at hP; linarith
  have hQO : Q ≠ O := fun h => by subst h; unfold onCircleR2 at hQ; rw [distR2_self] at hQ; linarith
  have hRO : R ≠ O := fun h => by subst h; unfold onCircleR2 at hR; rw [distR2_self] at hR; linarith
  have hPQ : P ≠ Q := fun h => by subst h; unfold ccwR2 vcross vsub at hccw; dsimp at hccw; linarith
  have hQR : Q ≠ R := fun h => by subst h; unfold ccwR2 vcross vsub at hccw; dsimp at hccw; linarith
  have hp_unit : ((P.1 - O.1) / rad) ^ 2 + ((P.2 - O.2) / rad) ^ 2 = 1 := unit_vec_from_circle hP
  have hq_unit : ((Q.1 - O.1) / rad) ^ 2 + ((Q.2 - O.2) / rad) ^ 2 = 1 := unit_vec_from_circle hQ
  have hr_unit : ((R.1 - O.1) / rad) ^ 2 + ((R.2 - O.2) / rad) ^ 2 = 1 := unit_vec_from_circle hR
  let p : R2 := ((P.1 - O.1) / rad, (P.2 - O.2) / rad)
  let q : R2 := ((Q.1 - O.1) / rad, (Q.2 - O.2) / rad)
  let r : R2 := ((R.1 - O.1) / rad, (R.2 - O.2) / rad)
  obtain ⟨hid_cos, hid_sin⟩ := unit_vec_add_id p q r hq_unit
  set θ1 := GeoLib.degToRad (dangMeasureR2 P O Q)
  set θ2 := GeoLib.degToRad (dangMeasureR2 Q O R)
  set θ3 := GeoLib.degToRad (dangMeasureR2 P O R)
  have hcs1 := cos_sin_dangMeasureR2 hPO hQO
  have hcs2 := cos_sin_dangMeasureR2 hQO hRO
  have hcs3 := cos_sin_dangMeasureR2 hPO hRO
  have hcos1 : Real.cos θ1 = vdot p q := by
    rw [hcs1.1]; unfold cosAngleVal vdot vsub; unfold onCircleR2 at hP hQ; rw [hP, hQ]; dsimp only [p, q]; ring
  have hsin1 : Real.sin θ1 = vcross p q := by
    rw [hcs1.2]; unfold vcross vsub; unfold onCircleR2 at hP hQ; rw [hP, hQ]; dsimp only [p, q]; ring
  have hcos2 : Real.cos θ2 = vdot q r := by
    rw [hcs2.1]; unfold cosAngleVal vdot vsub; unfold onCircleR2 at hQ hR; rw [hQ, hR]; dsimp only [q, r]; ring
  have hsin2 : Real.sin θ2 = vcross q r := by
    rw [hcs2.2]; unfold vcross vsub; unfold onCircleR2 at hQ hR; rw [hQ, hR]; dsimp only [q, r]; ring
  have hcos3 : Real.cos θ3 = vdot p r := by
    rw [hcs3.1]; unfold cosAngleVal vdot vsub; unfold onCircleR2 at hP hR; rw [hP, hR]; dsimp only [p, r]; ring
  have hsin3 : Real.sin θ3 = vcross p r := by
    rw [hcs3.2]; unfold vcross vsub; unfold onCircleR2 at hP hR; rw [hP, hR]; dsimp only [p, r]; ring
  have hcos_add : Real.cos (θ1 + θ2) = Real.cos θ3 := by
    rw [Real.cos_add, hcos1, hcos2, hsin1, hsin2, hcos3, hid_cos]
  have hsin_add : Real.sin (θ1 + θ2) = Real.sin θ3 := by
    rw [Real.sin_add, hcos1, hcos2, hsin1, hsin2, hsin3, hid_sin]
  have hr1 := dangMeasureR2_range hPO hQO
  have hr2 := dangMeasureR2_range hQO hRO
  have hr3 := dangMeasureR2_range hPO hRO
  have hθ1_nn : 0 ≤ θ1 := div_nonneg (mul_nonneg hr1.1 (le_of_lt Real.pi_pos)) (by norm_num)
  have hθ2_nn : 0 ≤ θ2 := div_nonneg (mul_nonneg hr2.1 (le_of_lt Real.pi_pos)) (by norm_num)
  have hθ3_nn : 0 ≤ θ3 := div_nonneg (mul_nonneg hr3.1 (le_of_lt Real.pi_pos)) (by norm_num)
  have hθ1_pos : 0 < θ1 := by
    refine lt_of_le_of_ne hθ1_nn ?_
    intro h0
    have hcos_eq1 : vdot p q = 1 := by rw [← hcos1, ← h0, Real.cos_zero]
    have hsq : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 0 := by
      unfold vdot at hcos_eq1; dsimp only [p, q] at hcos_eq1 ⊢
      linear_combination hp_unit + hq_unit - 2 * hcos_eq1
    have hp1 : p.1 = q.1 := by nlinarith only [hsq, sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have hp2 : p.2 = q.2 := by nlinarith only [hsq, sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    apply hPQ
    dsimp only [p, q] at hp1 hp2
    exact Prod.ext (by field_simp [hrad_ne] at hp1; linarith only [hp1]) (by field_simp [hrad_ne] at hp2; linarith only [hp2])
  have hθ2_pos : 0 < θ2 := by
    refine lt_of_le_of_ne hθ2_nn ?_
    intro h0
    have hcos_eq1 : vdot q r = 1 := by rw [← hcos2, ← h0, Real.cos_zero]
    have hsq : (q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2 = 0 := by
      unfold vdot at hcos_eq1; dsimp only [q, r] at hcos_eq1 ⊢
      linear_combination hq_unit + hr_unit - 2 * hcos_eq1
    have hq1 : q.1 = r.1 := by nlinarith only [hsq, sq_nonneg (q.1 - r.1), sq_nonneg (q.2 - r.2)]
    have hq2 : q.2 = r.2 := by nlinarith only [hsq, sq_nonneg (q.1 - r.1), sq_nonneg (q.2 - r.2)]
    apply hQR
    dsimp only [q, r] at hq1 hq2
    exact Prod.ext (by field_simp [hrad_ne] at hq1; linarith only [hq1]) (by field_simp [hrad_ne] at hq2; linarith only [hq2])
  have hθ1_lt : θ1 < 2 * Real.pi := by unfold θ1 GeoLib.degToRad; nlinarith only [Real.pi_pos, hr1.2]
  have hθ2_lt : θ2 < 2 * Real.pi := by unfold θ2 GeoLib.degToRad; nlinarith only [Real.pi_pos, hr2.2]
  have hθ3_lt : θ3 < 2 * Real.pi := by unfold θ3 GeoLib.degToRad; nlinarith only [Real.pi_pos, hr3.2]
  have hsum_sin_pos : 0 < Real.sin θ1 + Real.sin θ2 - Real.sin (θ1 + θ2) := by
    rw [hsin1, hsin2, hsin_add, hsin3]
    have hrel : vcross p q + vcross q r - vcross p r = vcross (vsub Q P) (vsub R P) / rad ^ 2 := by
      unfold vcross vsub; dsimp only [p, q, r]; field_simp [hrad_ne]; ring
    rw [hrel]
    exact div_pos hccw (sq_pos_of_pos hrad)
  have hs1_pos : 0 < Real.sin (θ1 / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith only [hθ1_pos]) (by linarith only [hθ1_lt])
  have hs2_pos : 0 < Real.sin (θ2 / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith only [hθ2_pos]) (by linarith only [hθ2_lt])
  have hs12_pos : 0 < Real.sin ((θ1 + θ2) / 2) := by
    rw [half_angle_sin_id θ1 θ2] at hsum_sin_pos
    have h4 : 0 < 4 * Real.sin (θ1 / 2) * Real.sin (θ2 / 2) := by positivity
    nlinarith only [hsum_sin_pos, h4]
  have hθ12_lt : θ1 + θ2 < 2 * Real.pi := by
    by_contra hge; push_neg at hge
    have hnonpos : Real.sin ((θ1 + θ2) / 2) ≤ 0 :=
      sin_nonpos_on_pi_two_pi (by linarith only [hge]) (by linarith only [hθ1_lt, hθ2_lt])
    linarith only [hs12_pos, hnonpos]
  have hrad_eq : θ1 + θ2 = θ3 :=
    eq_of_cos_sin_eq_Ico ⟨by linarith only [hθ1_nn, hθ2_nn], hθ12_lt⟩ ⟨hθ3_nn, hθ3_lt⟩ hcos_add hsin_add
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  unfold arcMeasureR2
  have hmul : (dangMeasureR2 P O Q + dangMeasureR2 Q O R) * Real.pi = dangMeasureR2 P O R * Real.pi := by
    dsimp only [θ1, θ2, θ3, GeoLib.degToRad] at hrad_eq; linarith only [hrad_eq]
  exact (mul_right_cancel₀ hpi hmul).symm

end GeoLib.Model.R2
