import GeoLib.Model.R2.Primitives

/-!
# GeoLib.Model.R2.CoreAxioms — `CoreStatementAxioms (ℝ × ℝ)` Instance

Proves every single field of `GeoLib.CoreStatementAxioms (ℝ × ℝ)` (all Category 1 core geometric
& measure axioms and all Category 2 predicate definitions) in Lean 4 with zero `sorry`s and
zero global `axiom`s.
-/

namespace GeoLib.Model.R2

-- ── 1. Reusable coordinate helpers for `CoreStatementAxioms` ─────────────────

lemma sameSideInclusiveR2_lineOf_iff {A B P Q : R2} (hAB : A ≠ B) :
    sameSideInclusiveR2 P Q (lineOfR2 A B) ↔
      0 ≤ vcross (vsub B A) (vsub P A) * vcross (vsub B A) (vsub Q A) := by
  unfold sameSideInclusiveR2 lineOfR2
  rw [dif_neg hAB]
  dsimp only
  rw [evalLine_canonLineOf_formula hAB, evalLine_canonLineOf_formula hAB]
  have hd : 0 < (distR2 A B) ^ 2 := sq_pos_of_pos (distR2_pos_of_ne hAB)
  split_ifs
  · have heq : 1 * (vcross (vsub B A) (vsub P A) / distR2 A B) *
        (1 * (vcross (vsub B A) (vsub Q A) / distR2 A B)) =
        (vcross (vsub B A) (vsub P A) * vcross (vsub B A) (vsub Q A)) / (distR2 A B) ^ 2 := by ring
    rw [heq, div_nonneg_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact h1; linarith
    · intro h1; exact Or.inl ⟨h1, le_of_lt hd⟩
  · have heq : -1 * (vcross (vsub B A) (vsub P A) / distR2 A B) *
        (-1 * (vcross (vsub B A) (vsub Q A) / distR2 A B)) =
        (vcross (vsub B A) (vsub P A) * vcross (vsub B A) (vsub Q A)) / (distR2 A B) ^ 2 := by ring
    rw [heq, div_nonneg_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact h1; linarith
    · intro h1; exact Or.inl ⟨h1, le_of_lt hd⟩

lemma lineOfR2_eq_of_coll {A B C D : R2}
    (hAB : A ≠ B) (hCD : C ≠ D) (hC : collR2 A B C) (hD : collR2 A B D) :
    lineOfR2 A B = lineOfR2 C D := by
  have honC : onLineR2 C (lineOfR2 A B) := by
    unfold onLineR2 lineOfR2; rw [dif_neg hAB]; exact (evalLine_canonLineOf_eq_zero_iff hAB).mpr hC
  have honD : onLineR2 D (lineOfR2 A B) := by
    unfold onLineR2 lineOfR2; rw [dif_neg hAB]; exact (evalLine_canonLineOf_eq_zero_iff hAB).mpr hD
  exact line_eq_of_onLine_R2 honC honD hCD

lemma canonLine_two_points (l : CanonLine) :
    let P0 : R2 := (l.c * l.nx, l.c * l.ny)
    let P1 : R2 := (l.c * l.nx - l.ny, l.c * l.ny + l.nx)
    P0 ≠ P1 ∧ evalLine l P0 = 0 ∧ evalLine l P1 = 0 ∧ some l = lineOfR2 P0 P1 := by
  dsimp only
  set P0 : R2 := (l.c * l.nx, l.c * l.ny)
  set P1 : R2 := (l.c * l.nx - l.ny, l.c * l.ny + l.nx)
  have hne : P0 ≠ P1 := by
    intro heq
    have h1 : l.ny = 0 := by have := congrArg Prod.fst heq; dsimp [P0, P1] at this; linarith
    have h2 : l.nx = 0 := by have := congrArg Prod.snd heq; dsimp [P0, P1] at this; linarith
    have hu := l.unit; rw [h1, h2] at hu; norm_num at hu
  have h0 : evalLine l P0 = 0 := by unfold evalLine P0; linear_combination l.c * l.unit
  have h1 : evalLine l P1 = 0 := by unfold evalLine P1; linear_combination l.c * l.unit
  exact ⟨hne, h0, h1, line_eq_of_onLine_R2 h0 h1 hne⟩

lemma bisectorTip_ne {A B C : R2} (hnc : ncollR2 A B C) : bisectorTip A B C ≠ B := by
  have hAB : A ≠ B := ncollR2_ne_12 hnc
  have hCB : C ≠ B := Ne.symm (ncollR2_ne_23 hnc)
  have hrA : 0 < distR2 A B := distR2_pos_of_ne hAB
  have hrC : 0 < distR2 C B := distR2_pos_of_ne hCB
  intro heq
  have h1 : (A.1 - B.1) / distR2 A B + (C.1 - B.1) / distR2 C B = 0 := by
    have := congrArg Prod.fst heq; unfold bisectorTip at this; dsimp only at this; linarith
  have h2 : (A.2 - B.2) / distR2 A B + (C.2 - B.2) / distR2 C B = 0 := by
    have := congrArg Prod.snd heq; unfold bisectorTip at this; dsimp only at this; linarith
  apply hnc
  unfold collR2 vcross vsub; dsimp only
  have hneA : distR2 A B ≠ 0 := ne_of_gt hrA
  have hneC : distR2 C B ≠ 0 := ne_of_gt hrC
  have h1' : (A.1 - B.1) * distR2 C B + (C.1 - B.1) * distR2 A B = 0 := by
    field_simp [hneA, hneC] at h1; linarith
  have h2' : (A.2 - B.2) * distR2 C B + (C.2 - B.2) * distR2 A B = 0 := by
    field_simp [hneA, hneC] at h2; linarith
  have hmul : distR2 A B * ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) = 0 := by
    linear_combination (B.1 - A.1) * h2' - (B.2 - A.2) * h1'
  exact (mul_eq_zero.mp hmul).resolve_left hneA

lemma paraR2_lineOf_iff {A B C D : R2} (hAB : A ≠ B) (hCD : C ≠ D) :
    paraR2 (lineOfR2 A B) (lineOfR2 C D) ↔ vcross (vsub B A) (vsub D C) = 0 := by
  unfold paraR2 lineOfR2
  rw [dif_neg hAB, dif_neg hCD]
  dsimp only
  set l1 := canonLineOf A B hAB
  set l2 := canonLineOf C D hCD
  have h1 : l1.nx * (B.1 - A.1) + l1.ny * (B.2 - A.2) = 0 := by
    have ha := evalLine_canonLineOf_left hAB; have hb := evalLine_canonLineOf_right hAB
    unfold evalLine at ha hb; linear_combination hb - ha
  have h2 : l2.nx * (D.1 - C.1) + l2.ny * (D.2 - C.2) = 0 := by
    have hc := evalLine_canonLineOf_left hCD; have hd := evalLine_canonLineOf_right hCD
    unfold evalLine at hc hd; linear_combination hd - hc
  constructor
  · rintro ⟨hnx, hny⟩
    rw [← hnx, ← hny] at h2
    have hnz : l1.nx ≠ 0 ∨ l1.ny ≠ 0 :=
      Classical.byContradiction fun hc => by
        have ⟨h1', h2'⟩ := not_or.mp hc
        have hu := l1.unit; rw [not_not.mp h1', not_not.mp h2'] at hu; norm_num at hu
    unfold vcross vsub; dsimp only
    rcases hnz with hnx0 | hny0
    · have : l1.nx * ((B.1 - A.1) * (D.2 - C.2) - (B.2 - A.2) * (D.1 - C.1)) = 0 := by
        linear_combination (D.2 - C.2) * h1 - (B.2 - A.2) * h2
      exact (mul_eq_zero.mp this).resolve_left hnx0
    · have : l1.ny * ((B.1 - A.1) * (D.2 - C.2) - (B.2 - A.2) * (D.1 - C.1)) = 0 := by
        linear_combination (B.1 - A.1) * h2 - (D.1 - C.1) * h1
      exact (mul_eq_zero.mp this).resolve_left hny0
  · intro hcr
    unfold vcross vsub at hcr; dsimp only at hcr
    have hnz : B.1 - A.1 ≠ 0 ∨ B.2 - A.2 ≠ 0 :=
      Classical.byContradiction fun hc => by
        have ⟨hx, hy⟩ := not_or.mp hc
        exact hAB (Prod.ext (by linarith [not_not.mp hx]) (by linarith [not_not.mp hy]))
    have h2' : l2.nx * (B.1 - A.1) + l2.ny * (B.2 - A.2) = 0 := by
      have hnz2 : D.1 - C.1 ≠ 0 ∨ D.2 - C.2 ≠ 0 :=
        Classical.byContradiction fun hc => by
          have ⟨hx, hy⟩ := not_or.mp hc
          exact hCD (Prod.ext (by linarith [not_not.mp hx]) (by linarith [not_not.mp hy]))
      rcases hnz2 with hdx | hdy
      · have : (D.1 - C.1) * (l2.nx * (B.1 - A.1) + l2.ny * (B.2 - A.2)) = 0 := by
          linear_combination (B.1 - A.1) * h2 - l2.ny * hcr
        exact (mul_eq_zero.mp this).resolve_left hdx
      · have : (D.2 - C.2) * (l2.nx * (B.1 - A.1) + l2.ny * (B.2 - A.2)) = 0 := by
          linear_combination (B.2 - A.2) * h2 + l2.nx * hcr
        exact (mul_eq_zero.mp this).resolve_left hdy
    exact canonLine_normal_eq_of_perp hnz h1 h2'

lemma paraStrictR2_lineOf_iff {A B C D : R2} (hAB : A ≠ B) (hCD : C ≠ D) :
    paraStrictR2 (lineOfR2 A B) (lineOfR2 C D) ↔
      vcross (vsub B A) (vsub D C) = 0 ∧ vcross (vsub B A) (vsub C A) ≠ 0 := by
  constructor
  · intro hps
    have hp : paraR2 (lineOfR2 A B) (lineOfR2 C D) := by
      unfold paraStrictR2 lineOfR2 at hps; rw [dif_neg hAB, dif_neg hCD] at hps
      unfold paraR2 lineOfR2; rw [dif_neg hAB, dif_neg hCD]; exact ⟨hps.1, hps.2.1⟩
    refine ⟨(paraR2_lineOf_iff hAB hCD).mp hp, ?_⟩
    intro hC
    unfold paraStrictR2 lineOfR2 at hps; rw [dif_neg hAB, dif_neg hCD] at hps; dsimp only at hps
    have honC : evalLine (canonLineOf A B hAB) C = 0 := (evalLine_canonLineOf_eq_zero_iff hAB).mpr hC
    have honC2 : evalLine (canonLineOf C D hCD) C = 0 := evalLine_canonLineOf_left hCD
    unfold evalLine at honC honC2
    rw [hps.1, hps.2.1] at honC
    exact hps.2.2 (by linarith)
  · rintro ⟨hcr, hnc⟩
    have hp := (paraR2_lineOf_iff hAB hCD).mpr hcr
    unfold paraR2 lineOfR2 at hp; rw [dif_neg hAB, dif_neg hCD] at hp; dsimp only at hp
    unfold paraStrictR2 lineOfR2; rw [dif_neg hAB, dif_neg hCD]; dsimp only
    refine ⟨hp.1, hp.2, ?_⟩
    intro hc
    apply hnc
    rw [← evalLine_canonLineOf_eq_zero_iff hAB]
    have honC2 := evalLine_canonLineOf_left hCD
    unfold evalLine at honC2 ⊢
    rw [hp.1, hp.2, hc]; exact honC2

lemma same_dir_of_coll_ray {B E C : R2} (hBE : B ≠ E) (hBC : B ≠ C)
    (hc : collR2 B E C) (hnb : ¬ betweenR2 C B E) :
    ∃ t : ℝ, 0 < t ∧ vsub C B = vsmul t (vsub E B) := by
  obtain ⟨s, hs⟩ := coll_exists_scalar (collR2_swap_12 hc) (Ne.symm hBE)
  have hs_ne : s ≠ 0 := by
    intro h0; subst h0; apply hBC.symm
    rw [← vsub_eq_zero, hs]; unfold vsmul; simp
  have hs_pos : 0 < s :=
    Classical.byContradiction fun hlt => by
      have hle : s ≤ 0 := le_of_not_gt hlt
      have hneg : s < 0 := lt_of_le_of_ne hle hs_ne
      apply hnb
      have hx : C.1 - B.1 = s * (E.1 - B.1) := congrArg Prod.fst hs
      have hy : C.2 - B.2 = s * (E.2 - B.2) := congrArg Prod.snd hs
      have hden : (1 - s : ℝ) ≠ 0 := by linarith
      refine ⟨-s / (1 - s), div_pos (by linarith) (by linarith), by rw [div_lt_one (by linarith)]; linarith, ?_, ?_⟩
      · apply Prod.ext <;> dsimp only <;> field_simp [hden] <;> linarith
      · intro hCE
        rw [hCE] at hx hy
        have h1 : (1 - s) * (E.1 - B.1) = 0 := by linarith
        have h2 : (1 - s) * (E.2 - B.2) = 0 := by linarith
        exact hBE (Prod.ext (by linarith [(mul_eq_zero.mp h1).resolve_left hden])
                            (by linarith [(mul_eq_zero.mp h2).resolve_left hden]))
  exact ⟨s, hs_pos, hs⟩

lemma opp_dir_of_between {B E C : R2} (hb : betweenR2 C B E) :
    ∃ t : ℝ, 0 < t ∧ vsub C B = vsmul t (vsub B E) := by
  rcases hb with ⟨u, hu0, hu1, hB, _⟩
  have h1u : 1 - u ≠ 0 := by linarith
  refine ⟨u / (1 - u), div_pos hu0 (by linarith), ?_⟩
  have hx : B.1 = C.1 + u * (E.1 - C.1) := congrArg Prod.fst hB
  have hy : B.2 = C.2 + u * (E.2 - C.2) := congrArg Prod.snd hB
  unfold vsub vsmul; apply Prod.ext <;> dsimp only <;> field_simp [h1u] <;> linarith

private lemma eqangle_of_sss_R2 {X Y Z X' Y' Z' : R2}
    (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hX'Y' : X' ≠ Y') (hY'Z' : Y' ≠ Z')
    (s1 : distR2 X Y = distR2 X' Y') (s2 : distR2 Y Z = distR2 Y' Z') (s3 : distR2 X Z = distR2 X' Z') :
    GeoLib.eqangle X Y Z X' Y' Z' := by
  refine ⟨hXY, hYZ, hX'Y', hY'Z', ?_⟩
  change angMeasureR2 X Y Z = angMeasureR2 X' Y' Z'
  rw [angMeasureR2_eq_iff_cos_eq hXY (Ne.symm hYZ) hX'Y' (Ne.symm hY'Z')]
  have lc1 := law_of_cosines_R2 hXY (Ne.symm hYZ)
  have lc2 := law_of_cosines_R2 hX'Y' (Ne.symm hY'Z')
  rw [cosDeg_angMeasureR2 hXY (Ne.symm hYZ)] at lc1
  rw [cosDeg_angMeasureR2 hX'Y' (Ne.symm hY'Z')] at lc2
  rw [distR2_comm Z Y] at lc1; rw [distR2_comm Z' Y'] at lc2
  rw [s1, s2, s3] at lc1
  have hden : 2 * distR2 X' Y' * distR2 Y' Z' ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (by norm_num) (distR2_pos_of_ne hX'Y')) (distR2_pos_of_ne hY'Z'))
  exact mul_left_cancel₀ hden (by linarith only [lc1, lc2])

-- ── 2. `CoreStatementAxioms (ℝ × ℝ)` Instance ────────────────────────────────

set_option maxHeartbeats 1200000 in
noncomputable instance instCoreStatementAxiomsR2 : GeoLib.CoreStatementAxioms R2 where
  arc_addition _ _ _ _ h1 h2 h3 h4 := arc_addition_R2 h1 h2 h3 h4
  area_additivity_cevian A B C H hbet := by
    rcases hbet with ⟨t, ht0, ht1, hH, _⟩
    change triAreaR2 A B C = triAreaR2 A B H + triAreaR2 A H C
    unfold triAreaR2
    have h1 : vcross (vsub B A) (vsub H A) = t * vcross (vsub B A) (vsub C A) := by
      rw [hH]; unfold vcross vsub; dsimp only; ring
    have h2 : vcross (vsub H A) (vsub C A) = (1 - t) * vcross (vsub B A) (vsub C A) := by
      rw [hH]; unfold vcross vsub; dsimp only; ring
    rw [h1, h2, abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos (sub_pos.mpr ht1)]
    ring
  area_additivity_diagonal A B C D hAC hnss := by
    change quadAreaR2 A B C D = triAreaR2 A B C + triAreaR2 A C D
    change ¬ sameSideR2 B D (lineOfR2 A C) at hnss
    rw [sameSideR2_lineOf_iff hAC] at hnss
    push_neg at hnss
    have hprod : 0 ≤ vcross (vsub B A) (vsub C A) * vcross (vsub C A) (vsub D A) := by
      have h1 : vcross (vsub B A) (vsub C A) = -vcross (vsub C A) (vsub B A) := by unfold vcross; ring
      rw [h1]; linarith
    unfold quadAreaR2 triAreaR2
    have habs : |vcross (vsub B A) (vsub C A) + vcross (vsub C A) (vsub D A)| =
        |vcross (vsub B A) (vsub C A)| + |vcross (vsub C A) (vsub D A)| := by
      set x := vcross (vsub B A) (vsub C A)
      set y := vcross (vsub C A) (vsub D A)
      have hsq : |x + y| ^ 2 = (|x| + |y|) ^ 2 := by
        have hx2 := sq_abs x
        have hy2 := sq_abs y
        have hxy : |x| * |y| = x * y := by rw [← abs_mul, abs_of_nonneg hprod]
        rw [sq_abs]; nlinarith only [hx2, hy2, hxy]
      nlinarith only [hsq, abs_nonneg (x + y), abs_nonneg x, abs_nonneg y]
    rw [habs]; ring
  area_invariance A B C D E F h := by
    rcases h with ⟨hnc1, hnc2, h1, h2, h3⟩
    have hAB := ncollR2_ne_12 hnc1
    have hAC := ncollR2_ne_13 hnc1
    have hDE := ncollR2_ne_12 hnc2
    have hDF := ncollR2_ne_13 hnc2
    have hcos_eq : GeoLib.cosDeg (angMeasureR2 B A C) = GeoLib.cosDeg (angMeasureR2 E D F) := by
      have lc1 := law_of_cosines_R2 (Ne.symm hAB) (Ne.symm hAC)
      have lc2 := law_of_cosines_R2 (Ne.symm hDE) (Ne.symm hDF)
      rw [distR2_comm B A, distR2_comm C A] at lc1
      rw [distR2_comm E D, distR2_comm F D] at lc2
      rw [h1, h2, h3] at lc1
      have hden : 2 * distR2 D E * distR2 D F ≠ 0 :=
        ne_of_gt (mul_pos (mul_pos (by norm_num) (distR2_pos_of_ne hDE)) (distR2_pos_of_ne hDF))
      have hmul : (2 * distR2 D E * distR2 D F) * GeoLib.cosDeg (angMeasureR2 B A C) =
          (2 * distR2 D E * distR2 D F) * GeoLib.cosDeg (angMeasureR2 E D F) := by linarith only [lc1, lc2]
      exact mul_left_cancel₀ hden hmul
    have hsin1 := sinDeg_angMeasureR2 (Ne.symm hAB) (Ne.symm hAC)
    have hsin2 := sinDeg_angMeasureR2 (Ne.symm hDE) (Ne.symm hDF)
    have hsin_eq : GeoLib.sinDeg (angMeasureR2 B A C) = GeoLib.sinDeg (angMeasureR2 E D F) := by
      have hp1 := Real.sin_sq_add_cos_sq (GeoLib.degToRad (angMeasureR2 B A C))
      have hp2 := Real.sin_sq_add_cos_sq (GeoLib.degToRad (angMeasureR2 E D F))
      have hnn1 : 0 ≤ GeoLib.sinDeg (angMeasureR2 B A C) := by
        rw [hsin1]; exact div_nonneg (abs_nonneg _) (mul_nonneg (distR2_nonneg _ _) (distR2_nonneg _ _))
      have hnn2 : 0 ≤ GeoLib.sinDeg (angMeasureR2 E D F) := by
        rw [hsin2]; exact div_nonneg (abs_nonneg _) (mul_nonneg (distR2_nonneg _ _) (distR2_nonneg _ _))
      unfold GeoLib.cosDeg at hcos_eq; unfold GeoLib.sinDeg at hnn1 hnn2 ⊢
      rw [hcos_eq] at hp1
      nlinarith only [hp1, hp2, hnn1, hnn2]
    change triAreaR2 A B C = triAreaR2 D E F
    unfold triAreaR2
    have ha1 : |vcross (vsub B A) (vsub C A)| = distR2 A B * distR2 A C * GeoLib.sinDeg (angMeasureR2 B A C) := by
      rw [hsin1, distR2_comm B A, distR2_comm C A]
      have hden : distR2 A B * distR2 A C ≠ 0 := ne_of_gt (mul_pos (distR2_pos_of_ne hAB) (distR2_pos_of_ne hAC))
      field_simp [hden]
    have ha2 : |vcross (vsub E D) (vsub F D)| = distR2 D E * distR2 D F * GeoLib.sinDeg (angMeasureR2 E D F) := by
      rw [hsin2, distR2_comm E D, distR2_comm F D]
      have hden : distR2 D E * distR2 D F ≠ 0 := ne_of_gt (mul_pos (distR2_pos_of_ne hDE) (distR2_pos_of_ne hDF))
      field_simp [hden]
    rw [ha1, ha2, h1, h3, hsin_eq]
  area_rectangle A B C D h := by
    rcases h with ⟨⟨hnc, hx, hy⟩, hp⟩
    have hAB := ncollR2_ne_12 hnc
    have hBC := ncollR2_ne_23 hnc
    have hdot := (perpR2_lineOf_iff hAB hBC).mp hp
    have hD1 : D.1 = A.1 + C.1 - B.1 := by linarith
    have hD2 : D.2 = A.2 + C.2 - B.2 := by linarith
    change quadAreaR2 A B C D = distR2 A B * distR2 B C
    unfold quadAreaR2
    have hsum : vcross (vsub B A) (vsub C A) + vcross (vsub C A) (vsub D A) =
        2 * vcross (vsub B A) (vsub C B) := by
      unfold vcross vsub; dsimp only; rw [hD1, hD2]; ring
    rw [hsum, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq : |vcross (vsub B A) (vsub C B)| ^ 2 = (distR2 A B * distR2 B C) ^ 2 := by
      rw [sq_abs, mul_pow, distR2_sq, distR2_sq]
      unfold vdot vsub at hdot; unfold vcross vsub; dsimp only at hdot ⊢
      linear_combination -((B.1 - A.1) * (C.1 - B.1) + (B.2 - A.2) * (C.2 - B.2)) * hdot
    have heq : |vcross (vsub B A) (vsub C B)| = distR2 A B * distR2 B C := by
      nlinarith only [hsq, abs_nonneg (vcross (vsub B A) (vsub C B)), mul_nonneg (distR2_nonneg A B) (distR2_nonneg B C)]
    rw [heq]; ring
  between_exchange A P G D h1 h2 := by
    rcases h1 with ⟨t1, ht10, ht11, hP, hAG⟩
    rcases h2 with ⟨t2, ht20, ht21, hG, hAD⟩
    have h1t : 1 - t1 * t2 ≠ 0 := by nlinarith
    have hPD : P ≠ D := by
      intro heq; apply hAD
      have h1' : (1 - t1 * t2) * (D.1 - A.1) = 0 := by
        have := congrArg Prod.fst (heq.symm.trans hP); rw [hG] at this; dsimp only at this; linarith
      have h2' : (1 - t1 * t2) * (D.2 - A.2) = 0 := by
        have := congrArg Prod.snd (heq.symm.trans hP); rw [hG] at this; dsimp only at this; linarith
      exact Prod.ext (by linarith [(mul_eq_zero.mp h1').resolve_left h1t])
                     (by linarith [(mul_eq_zero.mp h2').resolve_left h1t])
    constructor
    · refine ⟨(t2 - t1 * t2) / (1 - t1 * t2), div_pos (by nlinarith) (by nlinarith),
        by rw [div_lt_one (by nlinarith)]; linarith, ?_, hPD⟩
      rw [hG, hP, hG]
      apply Prod.ext <;> dsimp only <;> field_simp [h1t] <;> ring
    · refine ⟨t1 * t2, mul_pos ht10 ht20, by nlinarith, ?_, hAD⟩
      rw [hP, hG]; apply Prod.ext <;> dsimp only <;> ring
  between_unique_middle A B C h := by
    rcases h with ⟨t, ht0, ht1, hB, hAC⟩
    constructor
    · rintro ⟨s, hs0, hs1, hA, hBC⟩
      have h1 : (t + s * (1 - t)) * (C.1 - A.1) = 0 := by
        have h1a := congrArg Prod.fst hA; have h1b := congrArg Prod.fst hB; dsimp only at h1a h1b
        rw [h1b] at h1a; linarith
      have h2 : (t + s * (1 - t)) * (C.2 - A.2) = 0 := by
        have h2a := congrArg Prod.snd hA; have h2b := congrArg Prod.snd hB; dsimp only at h2a h2b
        rw [h2b] at h2a; linarith
      have hc : (t + s * (1 - t) : ℝ) ≠ 0 := by nlinarith
      exact hAC (Prod.ext (by linarith [(mul_eq_zero.mp h1).resolve_left hc])
                          (by linarith [(mul_eq_zero.mp h2).resolve_left hc]))
    · rintro ⟨s, hs0, hs1, hC, hAB⟩
      have h1 : (1 - s * t) * (C.1 - A.1) = 0 := by
        have h1c := congrArg Prod.fst hC; have h1b := congrArg Prod.fst hB; dsimp only at h1c h1b
        rw [h1b] at h1c; linarith
      have h2 : (1 - s * t) * (C.2 - A.2) = 0 := by
        have h2c := congrArg Prod.snd hC; have h2b := congrArg Prod.snd hB; dsimp only at h2c h2b
        rw [h2b] at h2c; linarith
      have hc : (1 - s * t : ℝ) ≠ 0 := by nlinarith
      exact hAC (Prod.ext (by linarith [(mul_eq_zero.mp h1).resolve_left hc])
                          (by linarith [(mul_eq_zero.mp h2).resolve_left hc]))
  circle_area_formula O A W hO hA := by
    change O = W.center at hO
    change distR2 A W.center = W.radius at hA
    change circleAreaR2 W = circumferenceR2 W * distR2 O A / 2
    rw [hO, distR2_comm W.center A, hA]
    unfold circleAreaR2 circumferenceR2; ring
  collinear_transitive A M O C h1 h2 hgt := by
    have hAM : A ≠ M := fun heq => by subst heq; change distR2 A A > 0 at hgt; rw [distR2_self] at hgt; linarith
    obtain ⟨s1, hs1⟩ := coll_exists_scalar (collR2_swap_12 h1) (Ne.symm hAM)
    obtain ⟨s2, hs2⟩ := coll_exists_scalar (collR2_swap_12 h2) (Ne.symm hAM)
    change collR2 A O C; unfold collR2
    rw [hs1, hs2]; unfold vcross vsmul; dsimp only; ring
  congruent_triangle_judgment_sas A B C D E F hnc h1 h2 h3 := by
    rcases h2 with ⟨hBA, hAC, hED, hDF, hang⟩
    change angMeasureR2 B A C = angMeasureR2 E D F at hang
    change distR2 A B = distR2 D E at h1
    change distR2 A C = distR2 D F at h3
    have hBC_sq : (distR2 B C) ^ 2 = (distR2 E F) ^ 2 := by
      have lc1 := law_of_cosines_R2 hBA (Ne.symm hAC)
      have lc2 := law_of_cosines_R2 hED (Ne.symm hDF)
      rw [distR2_comm B A, distR2_comm C A] at lc1
      rw [distR2_comm E D, distR2_comm F D] at lc2
      rw [lc1, lc2, h1, h3, hang]
    have hBC : distR2 B C = distR2 E F := by nlinarith [distR2_nonneg B C, distR2_nonneg E F]
    have hnc2 : ncollR2 D E F := by
      have hsin1 : 0 < GeoLib.sinDeg (angMeasureR2 B A C) := by
        rw [sinDeg_angMeasureR2 hBA (Ne.symm hAC)]
        apply div_pos
        · rw [abs_pos]; intro h0; apply hnc; change collR2 A B C; unfold collR2; exact h0
        · exact mul_pos (distR2_pos_of_ne hBA) (distR2_pos_of_ne (Ne.symm hAC))
      rw [hang, sinDeg_angMeasureR2 hED (Ne.symm hDF)] at hsin1
      intro hc
      have h0 : vcross (vsub E D) (vsub F D) = 0 := hc
      rw [h0, abs_zero, zero_div] at hsin1
      linarith
    exact ⟨hnc, hnc2, h1, hBC, h3⟩
  line_membership_collinear L A B P hA hB hP hne := by
    change A ≠ B at hne
    have hLeq : L = lineOfR2 A B := line_eq_of_onLine_R2 hA hB hne
    rw [hLeq] at hP
    change onLineR2 P (lineOfR2 A B) at hP
    unfold onLineR2 lineOfR2 at hP; rw [dif_neg hne] at hP
    exact (evalLine_canonLineOf_eq_zero_iff hne).mp hP
  parallel_judgment_corresponding_angle A B C D E F hcorr heq hncA hncD := by
    -- Extract the unique surviving corrBase branch
    have hbase : corrBase A B C D E F (lineOfR2 B E) := by
      rcases hcorr with h1 | h2 | h3 | h4
      · exact h1
      · exact False.elim (hncA (collR2_swap_12 (collR2_swap_23 h2.2.2.2.1)))
      · exact False.elim (hncD (collR2_swap_12 (collR2_swap_23 h3.2.2.2.2.1)))
      · exact False.elim (hncA (collR2_swap_12 (collR2_swap_23 h4.2.2.2.1)))
    rcases hbase with ⟨_, _, _, hcC, hcF, hss, hBC, hEF, hor, hnand⟩
    have hBE : B ≠ E := ncollR2_ne_23 hncA
    have hAB : A ≠ B := ncollR2_ne_12 hncA
    have hDE : D ≠ E := ncollR2_ne_13 hncD
    -- Shared direction vector u along line BE: both C-B and F-E are positive multiples of u
    obtain ⟨u, hu_unit, ⟨t1, ht1, hCB_u⟩, ⟨t2, ht2, hFE_u⟩, ⟨k, hk_ne, hEB_u⟩⟩ :
        ∃ u : R2, u.1 ^ 2 + u.2 ^ 2 = 1 ∧
          (∃ t1 > 0, vsub C B = vsmul t1 u) ∧
          (∃ t2 > 0, vsub F E = vsmul t2 u) ∧
          (∃ k ≠ 0, vsub E B = vsmul k u) := by
      set rBE := distR2 E B
      have hrBE : 0 < rBE := distR2_pos_of_ne (Ne.symm hBE)
      set u0 : R2 := ((E.1 - B.1) / rBE, (E.2 - B.2) / rBE)
      have hu0 : u0.1 ^ 2 + u0.2 ^ 2 = 1 := by
        have hsq : rBE ^ 2 = (E.1 - B.1) ^ 2 + (E.2 - B.2) ^ 2 := distR2_sq E B
        dsimp [u0]; field_simp [ne_of_gt hrBE]; linarith
      have hEB0 : vsub E B = vsmul rBE u0 := by
        unfold vsub vsmul; dsimp [u0]; apply Prod.ext <;> field_simp [ne_of_gt hrBE]
      rcases hor with hbC | hbF
      · -- between C B E ∧ ¬ between B E F -> both point along -u0
        have hnbF : ¬ betweenR2 B E F := hnand.resolve_left (not_not.mpr hbC)
        obtain ⟨s1, hs1, hC⟩ := opp_dir_of_between hbC
        obtain ⟨s2, hs2, hF⟩ := same_dir_of_coll_ray (Ne.symm hBE) hEF (collR2_swap_12 hcF) (fun hb => hnbF (betweenR2_symm hb))
        refine ⟨(-u0.1, -u0.2), by dsimp only; linear_combination hu0, ⟨s1 * rBE, mul_pos hs1 hrBE, ?_⟩, ⟨s2 * rBE, mul_pos hs2 hrBE, ?_⟩, ⟨-rBE, by linarith, ?_⟩⟩
        · rw [hC]; unfold vsub vsmul at hEB0 ⊢
          have h1 := congrArg Prod.fst hEB0; have h2 := congrArg Prod.snd hEB0; dsimp only at h1 h2
          apply Prod.ext
          · dsimp only; linear_combination -s1 * h1
          · dsimp only; linear_combination -s1 * h2
        · rw [hF]; unfold vsub vsmul at hEB0 ⊢
          have h1 := congrArg Prod.fst hEB0; have h2 := congrArg Prod.snd hEB0; dsimp only at h1 h2
          apply Prod.ext
          · dsimp only; linear_combination -s2 * h1
          · dsimp only; linear_combination -s2 * h2
        · rw [hEB0]; unfold vsmul; apply Prod.ext <;> dsimp only <;> ring
      · -- ¬ between C B E ∧ between B E F -> both point along +u0
        have hnbC : ¬ betweenR2 C B E := hnand.resolve_right (not_not.mpr hbF)
        obtain ⟨s1, hs1, hC⟩ := same_dir_of_coll_ray hBE hBC hcC hnbC
        obtain ⟨s2, hs2, hF⟩ := opp_dir_of_between (betweenR2_symm hbF)
        refine ⟨u0, hu0, ⟨s1 * rBE, mul_pos hs1 hrBE, ?_⟩, ⟨s2 * rBE, mul_pos hs2 hrBE, ?_⟩, ⟨rBE, ne_of_gt hrBE, hEB0⟩⟩
        · rw [hC, hEB0]; unfold vsmul; apply Prod.ext <;> dsimp only <;> ring
        · rw [hF]; unfold vsub vsmul at hEB0 ⊢
          have h1 := congrArg Prod.fst hEB0; have h2 := congrArg Prod.snd hEB0; dsimp only at h1 h2
          apply Prod.ext
          · dsimp only; linear_combination s2 * h1
          · dsimp only; linear_combination s2 * h2
    -- Unit vectors eA = (A - B)/|A - B| and eD = (D - E)/|D - E|
    set rA := distR2 A B
    set rD := distR2 D E
    have hrA : 0 < rA := distR2_pos_of_ne hAB
    have hrD : 0 < rD := distR2_pos_of_ne hDE
    set eA : R2 := ((A.1 - B.1) / rA, (A.2 - B.2) / rA)
    set eD : R2 := ((D.1 - E.1) / rD, (D.2 - E.2) / rD)
    have heA_u : eA.1 ^ 2 + eA.2 ^ 2 = 1 := by
      have hsq : rA ^ 2 = (A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2 := distR2_sq A B
      dsimp [eA]; field_simp [ne_of_gt hrA]; linarith
    have heD_u : eD.1 ^ 2 + eD.2 ^ 2 = 1 := by
      have hsq : rD ^ 2 = (D.1 - E.1) ^ 2 + (D.2 - E.2) ^ 2 := distR2_sq D E
      dsimp [eD]; field_simp [ne_of_gt hrD]; linarith
    have hdot_eq : vdot eA u = vdot eD u := by
      have hcos := (angMeasureR2_eq_iff_cos_eq hAB (Ne.symm hBC) hDE (Ne.symm hEF)).mp heq.2.2.2.2
      have h1 : cosAngleVal A B C = vdot eA u := by
        unfold cosAngleVal
        have hCB_dist : distR2 C B = t1 := by
          unfold distR2; rw [hCB_u, vnorm_smul, abs_of_pos ht1]
          have hu_n : vnorm u = 1 := by unfold vnorm normSq; rw [hu_unit, Real.sqrt_one]
          rw [hu_n, mul_one]
        rw [hCB_dist, hCB_u]
        unfold vdot vsub vsmul; dsimp only [eA, rA]; field_simp [ne_of_gt hrA, ne_of_gt ht1]; ring
      have h2 : cosAngleVal D E F = vdot eD u := by
        unfold cosAngleVal
        have hFE_dist : distR2 F E = t2 := by
          unfold distR2; rw [hFE_u, vnorm_smul, abs_of_pos ht2]
          have hu_n : vnorm u = 1 := by unfold vnorm normSq; rw [hu_unit, Real.sqrt_one]
          rw [hu_n, mul_one]
        rw [hFE_dist, hFE_u]
        unfold vdot vsub vsmul; dsimp only [eD, rD]; field_simp [ne_of_gt hrD, ne_of_gt ht2]; ring
      rw [← h1, ← h2]; exact hcos
    have hcross_same : 0 < vcross u eA * vcross u eD := by
      rw [sameSideR2_lineOf_iff hBE] at hss
      have h1 : vcross (vsub E B) (vsub A B) = k * rA * vcross u eA := by
        rw [hEB_u]; unfold vcross vsub vsmul; dsimp only [eA]; field_simp [ne_of_gt hrA]; ring
      have h2 : vcross (vsub E B) (vsub D B) = k * rD * vcross u eD := by
        have hDB : vcross (vsub E B) (vsub D B) = vcross (vsub E B) (vsub D E) := by unfold vcross vsub; dsimp only; ring
        rw [hDB, hEB_u]; unfold vcross vsub vsmul; dsimp only [eD]; field_simp [ne_of_gt hrD]; ring
      rw [h1, h2] at hss
      have hpos : 0 < k ^ 2 * rA * rD := by positivity
      nlinarith only [hss, hpos]
    have hcross_eq : vcross u eA = vcross u eD := by
      have hl1 : (vdot eA u) ^ 2 + (vcross u eA) ^ 2 = 1 := by
        unfold vdot vcross; linear_combination (eA.1 ^ 2 + eA.2 ^ 2) * hu_unit + heA_u
      have hl2 : (vdot eD u) ^ 2 + (vcross u eD) ^ 2 = 1 := by
        unfold vdot vcross; linear_combination (eD.1 ^ 2 + eD.2 ^ 2) * hu_unit + heD_u
      have hsq : (vcross u eA) ^ 2 = (vcross u eD) ^ 2 := by rw [hdot_eq] at hl1; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact h
      · rw [h] at hcross_same; nlinarith [sq_nonneg (vcross u eD)]
    have heq_vec : vcross eA eD = 0 := by
      have hid : vcross eA eD = (vdot eA u * vcross u eD - vcross u eA * vdot eD u) := by
        unfold vdot vcross; linear_combination -(eA.1 * eD.2 - eA.2 * eD.1) * hu_unit
      rw [hid, hdot_eq, hcross_eq]; ring
    change paraStrictR2 (lineOfR2 A B) (lineOfR2 D E)
    rw [paraStrictR2_lineOf_iff hAB hDE]
    refine ⟨?_, ?_⟩
    · have : vcross (vsub B A) (vsub E D) = rA * rD * vcross eA eD := by
        unfold vcross vsub; dsimp only [eA, eD]; field_simp [ne_of_gt hrA, ne_of_gt hrD]; ring
      rw [this, heq_vec, mul_zero]
    · intro hc; apply hncD
      have hcr_AB_DE : vcross (vsub B A) (vsub E D) = 0 := by
        have : vcross (vsub B A) (vsub E D) = rA * rD * vcross eA eD := by
          unfold vcross vsub; dsimp only [eA, eD]; field_simp [ne_of_gt hrA, ne_of_gt hrD]; ring
        rw [this, heq_vec, mul_zero]
      -- D is on AB and DE ∥ AB -> E is on AB -> coll A B E, contradicting hncA!
      exfalso; apply hncA; change collR2 A B E
      unfold collR2 vcross vsub; unfold vcross vsub at hc hcr_AB_DE; dsimp only at hc hcr_AB_DE ⊢
      linarith
  parallel_unique A B C m h1 h2 := by
    cases m with
    | none =>
      change paraStrictR2 (lineOfR2 A B) none at h1
      unfold paraStrictR2 at h1; cases hL : lineOfR2 A B <;> rw [hL] at h1 <;> exact False.elim h1
    | some lm =>
      have hAB : A ≠ B := by
        intro h; subst h; change paraStrictR2 (lineOfR2 A A) (some lm) at h1
        unfold lineOfR2 paraStrictR2 at h1; simp at h1
      have hAC : A ≠ C := by
        intro h; subst h; change paraStrictR2 (lineOfR2 A A) (some lm) at h2
        unfold lineOfR2 paraStrictR2 at h2; simp at h2
      have hp1 : paraR2 (lineOfR2 A B) (some lm) := by
        change paraStrictR2 (lineOfR2 A B) (some lm) at h1
        unfold paraStrictR2 lineOfR2 at h1; rw [dif_neg hAB] at h1
        unfold paraR2 lineOfR2; rw [dif_neg hAB]; exact ⟨h1.1, h1.2.1⟩
      have hp2 : paraR2 (lineOfR2 A C) (some lm) := by
        change paraStrictR2 (lineOfR2 A C) (some lm) at h2
        unfold paraStrictR2 lineOfR2 at h2; rw [dif_neg hAC] at h2
        unfold paraR2 lineOfR2; rw [dif_neg hAC]; exact ⟨h2.1, h2.2.1⟩
      have hp : paraR2 (lineOfR2 A B) (lineOfR2 A C) := by
        unfold paraR2 lineOfR2 at hp1 hp2 ⊢; rw [dif_neg hAB] at hp1 ⊢; rw [dif_neg hAC] at hp2 ⊢
        exact ⟨hp1.1.trans hp2.1.symm, hp1.2.trans hp2.2.symm⟩
      exact (paraR2_lineOf_iff hAB hAC).mp hp
  pasch_crosses_other_side A B C P Q _ hAC hnAB hBC := by
    apply hnAB
    exact GeoLib.PrimitiveSymmetryAxioms.sameSide_trans hAC (sameSideR2_symm_aux hBC)
  pasch_not_both A B C P Q _ hA hB hC hnAB hnAC := by
    have hPQ : P ≠ Q := ncollR2_ne_23 hA
    change sameSideR2 B C (lineOfR2 P Q)
    change ¬ sameSideR2 A B (lineOfR2 P Q) at hnAB
    change ¬ sameSideR2 A C (lineOfR2 P Q) at hnAC
    rw [sameSideR2_lineOf_iff hPQ] at hnAB hnAC ⊢
    push_neg at hnAB hnAC
    have ha_ne : vcross (vsub Q P) (vsub A P) ≠ 0 := fun h0 => hA (by change collR2 A P Q; unfold collR2 vcross vsub; unfold vcross vsub at h0; dsimp only at h0 ⊢; linarith)
    have hb_ne : vcross (vsub Q P) (vsub B P) ≠ 0 := fun h0 => hB (by change collR2 B P Q; unfold collR2 vcross vsub; unfold vcross vsub at h0; dsimp only at h0 ⊢; linarith)
    have hc_ne : vcross (vsub Q P) (vsub C P) ≠ 0 := fun h0 => hC (by change collR2 C P Q; unfold collR2 vcross vsub; unfold vcross vsub at h0; dsimp only at h0 ⊢; linarith)
    have h1 : vcross (vsub Q P) (vsub A P) * vcross (vsub Q P) (vsub B P) < 0 :=
      lt_of_le_of_ne hnAB (mul_ne_zero ha_ne hb_ne)
    have h2 : vcross (vsub Q P) (vsub A P) * vcross (vsub Q P) (vsub C P) < 0 :=
      lt_of_le_of_ne hnAC (mul_ne_zero ha_ne hc_ne)
    have ha_sq : 0 < (vcross (vsub Q P) (vsub A P)) ^ 2 := sq_pos_of_ne_zero ha_ne
    nlinarith only [h1, h2, ha_sq]
  perp_parallel_perp_postulate A1 A2 B1 B2 C1 C2 D1 D2 hpara hp1 hp2 := by
    have hA : A1 ≠ A2 := by intro h; subst h; change paraR2 (lineOfR2 A1 A1) _ at hpara; unfold lineOfR2 paraR2 at hpara; simp at hpara
    have hB : B1 ≠ B2 := by intro h; subst h; change paraR2 _ (lineOfR2 B1 B1) at hpara; unfold lineOfR2 paraR2 at hpara; simp at hpara
    have hC : C1 ≠ C2 := by intro h; subst h; change perpR2 _ (lineOfR2 C1 C1) at hp1; unfold lineOfR2 perpR2 at hp1; simp at hp1
    have hD : D1 ≠ D2 := by intro h; subst h; change perpR2 _ (lineOfR2 D1 D1) at hp2; unfold lineOfR2 perpR2 at hp2; simp at hp2
    change paraR2 (lineOfR2 A1 A2) (lineOfR2 B1 B2) at hpara
    change perpR2 (lineOfR2 A1 A2) (lineOfR2 C1 C2) at hp1
    change perpR2 (lineOfR2 B1 B2) (lineOfR2 D1 D2) at hp2
    change paraR2 (lineOfR2 C1 C2) (lineOfR2 D1 D2)
    unfold paraR2 lineOfR2 at hpara ⊢; unfold perpR2 lineOfR2 at hp1 hp2
    rw [dif_neg hA, dif_neg hB] at hpara
    rw [dif_neg hA, dif_neg hC] at hp1
    rw [dif_neg hB, dif_neg hD] at hp2
    rw [dif_neg hC, dif_neg hD]
    dsimp only at hpara hp1 hp2 ⊢
    set lA := canonLineOf A1 A2 hA
    set lC := canonLineOf C1 C2 hC
    set lD := canonLineOf D1 D2 hD
    have hnz : lA.nx ≠ 0 ∨ lA.ny ≠ 0 :=
      Classical.byContradiction fun hc => by
        have ⟨h1, h2⟩ := not_or.mp hc
        have hu := lA.unit; rw [not_not.mp h1, not_not.mp h2] at hu; norm_num at hu
    have hp1' : lC.nx * lA.nx + lC.ny * lA.ny = 0 := by linarith
    have hp2' : lD.nx * lA.nx + lD.ny * lA.ny = 0 := by rw [← hpara.1, ← hpara.2] at hp2; linarith
    exact canonLine_normal_eq_of_perp hnz hp1' hp2'
  perp_parallel_transfer A1 A2 B1 B2 C1 C2 hpara hp := by
    cases hLA : lineOfR2 A1 A2 with
    | none => change paraR2 (lineOfR2 A1 A2) _ at hpara; rw [hLA] at hpara; exact False.elim hpara
    | some lA =>
      cases hLB : lineOfR2 B1 B2 with
      | none => change paraR2 (lineOfR2 A1 A2) (lineOfR2 B1 B2) at hpara; rw [hLA, hLB] at hpara; exact False.elim hpara
      | some lB =>
        cases hLC : lineOfR2 C1 C2 with
        | none => change perpR2 (lineOfR2 C1 C2) _ at hp; rw [hLC] at hp; exact False.elim hp
        | some lC =>
          change paraR2 (lineOfR2 A1 A2) (lineOfR2 B1 B2) at hpara; rw [hLA, hLB] at hpara
          change perpR2 (lineOfR2 C1 C2) (lineOfR2 A1 A2) at hp; rw [hLC, hLA] at hp
          change perpR2 (lineOfR2 C1 C2) (lineOfR2 B1 B2); rw [hLC, hLB]
          change lC.nx * lB.nx + lC.ny * lB.ny = 0
          change lC.nx * lA.nx + lC.ny * lA.ny = 0 at hp
          rw [← hpara.1, ← hpara.2]; exact hp
  reflection_isometry A B C A2 B2 C2 P Q hAB hA2B2 hBC hB2C2 hA hB hC := by
    cases hL : lineOfR2 P Q with
    | none => change reflectionR2 A A2 (lineOfR2 P Q) at hA; rw [hL] at hA; exact False.elim hA
    | some l =>
      change reflectionR2 A A2 (lineOfR2 P Q) at hA; rw [hL] at hA
      change reflectionR2 B B2 (lineOfR2 P Q) at hB; rw [hL] at hB
      change reflectionR2 C C2 (lineOfR2 P Q) at hC; rw [hL] at hC
      have hdist : ∀ {X Y X' Y' : R2}, reflectionR2 X X' (some l) → reflectionR2 Y Y' (some l) → distR2 X Y = distR2 X' Y' := by
        intro X Y X' Y' hX hY
        unfold reflectionR2 evalLine at hX hY
        have hsq : (distR2 X Y) ^ 2 = (distR2 X' Y') ^ 2 := by
          rw [distR2_sq, distR2_sq, hX, hY]; dsimp only
          have hu := l.unit
          linear_combination -4 * (l.nx * (X.1 - Y.1) + l.ny * (X.2 - Y.2)) ^ 2 * hu
        nlinarith [distR2_nonneg X Y, distR2_nonneg X' Y']
      have hdot : vdot (vsub A B) (vsub C B) = vdot (vsub A2 B2) (vsub C2 B2) := by
        unfold reflectionR2 evalLine at hA hB hC
        unfold vdot vsub; rw [hA, hB, hC]; dsimp only
        have hu := l.unit
        linear_combination -4 * (l.nx * (A.1 - B.1) + l.ny * (A.2 - B.2)) * (l.nx * (C.1 - B.1) + l.ny * (C.2 - B.2)) * hu
      refine ⟨hdist hA hB, hAB, hBC, hA2B2, hB2C2, ?_⟩
      change angMeasureR2 A B C = angMeasureR2 A2 B2 C2
      rw [angMeasureR2_eq_iff_cos_eq hAB (Ne.symm hBC) hA2B2 (Ne.symm hB2C2)]
      unfold cosAngleVal
      rw [hdot, hdist hA hB, hdist hC hB]
  reflection_isometry_c1 A B _ A2 B2 _ P Q hA hB _ := by
    cases hL : lineOfR2 P Q with
    | none => change reflectionR2 A A2 (lineOfR2 P Q) at hA; rw [hL] at hA; exact False.elim hA
    | some l =>
      change reflectionR2 A A2 (lineOfR2 P Q) at hA; rw [hL] at hA
      change reflectionR2 B B2 (lineOfR2 P Q) at hB; rw [hL] at hB
      unfold reflectionR2 evalLine at hA hB
      change distR2 A B = distR2 A2 B2
      have hsq : (distR2 A B) ^ 2 = (distR2 A2 B2) ^ 2 := by
        rw [distR2_sq, distR2_sq, hA, hB]; dsimp only
        have hu := l.unit
        linear_combination -4 * (l.nx * (A.1 - B.1) + l.ny * (A.2 - B.2)) ^ 2 * hu
      nlinarith [distR2_nonneg A B, distR2_nonneg A2 B2]
  reflection_isometry_c2 A B C A2 B2 C2 P Q hAB hA2B2 hBC hB2C2 hA hB hC := by
    cases hL : lineOfR2 P Q with
    | none => change reflectionR2 A A2 (lineOfR2 P Q) at hA; rw [hL] at hA; exact False.elim hA
    | some l =>
      change reflectionR2 A A2 (lineOfR2 P Q) at hA; rw [hL] at hA
      change reflectionR2 B B2 (lineOfR2 P Q) at hB; rw [hL] at hB
      change reflectionR2 C C2 (lineOfR2 P Q) at hC; rw [hL] at hC
      have hdist : ∀ {X Y X' Y' : R2}, reflectionR2 X X' (some l) → reflectionR2 Y Y' (some l) → distR2 X Y = distR2 X' Y' := by
        intro X Y X' Y' hX hY
        unfold reflectionR2 evalLine at hX hY
        have hsq : (distR2 X Y) ^ 2 = (distR2 X' Y') ^ 2 := by
          rw [distR2_sq, distR2_sq, hX, hY]; dsimp only
          have hu := l.unit
          linear_combination -4 * (l.nx * (X.1 - Y.1) + l.ny * (X.2 - Y.2)) ^ 2 * hu
        nlinarith [distR2_nonneg X Y, distR2_nonneg X' Y']
      have hdot : vdot (vsub A B) (vsub C B) = vdot (vsub A2 B2) (vsub C2 B2) := by
        unfold reflectionR2 evalLine at hA hB hC
        unfold vdot vsub; rw [hA, hB, hC]; dsimp only
        have hu := l.unit
        linear_combination -4 * (l.nx * (A.1 - B.1) + l.ny * (A.2 - B.2)) * (l.nx * (C.1 - B.1) + l.ny * (C.2 - B.2)) * hu
      refine ⟨hAB, hBC, hA2B2, hB2C2, ?_⟩
      change angMeasureR2 A B C = angMeasureR2 A2 B2 C2
      rw [angMeasureR2_eq_iff_cos_eq hAB (Ne.symm hBC) hA2B2 (Ne.symm hB2C2)]
      unfold cosAngleVal
      rw [hdot, hdist hA hB, hdist hC hB]
  straight_angle _ _ _ _ hb hnc := straight_angle_R2 hb (Ne.symm (ncollR2_ne_23 hnc))
  triangle_inequality A B C hnc := by
    change distR2 A B + distR2 B C > distR2 A C
    have hcr : vcross (vsub A B) (vsub C B) ≠ 0 := by
      intro h0; apply hnc; change collR2 A B C; unfold collR2 vcross vsub; unfold vcross vsub at h0; dsimp only at h0 ⊢; linarith
    have hlag := lagrange_id (vsub A B) (vsub C B)
    have hstrict : (vdot (vsub A B) (vsub C B)) ^ 2 < normSq (vsub A B) * normSq (vsub C B) := by
      nlinarith only [hlag, sq_pos_of_ne_zero hcr]
    have hprod_lt : -vdot (vsub A B) (vsub C B) < distR2 A B * distR2 B C := by
      rw [distR2_comm B C]
      have hsq : (-vdot (vsub A B) (vsub C B)) ^ 2 < (distR2 A B * distR2 C B) ^ 2 := by
        rw [neg_sq, mul_pow]; unfold distR2; rw [vnorm_sq, vnorm_sq]; exact hstrict
      nlinarith only [hsq, mul_nonneg (distR2_nonneg A B) (distR2_nonneg C B)]
    have hdiff : (distR2 A B + distR2 B C) ^ 2 - (distR2 A C) ^ 2 =
        2 * (distR2 A B * distR2 B C + vdot (vsub A B) (vsub C B)) := by
      have h1 := distR2_sq A B; have h2 := distR2_sq B C; have h3 := distR2_sq A C
      unfold vdot vsub; dsimp only; linarith
    have hsq_gt : (distR2 A C) ^ 2 < (distR2 A B + distR2 B C) ^ 2 := by linarith
    nlinarith only [hsq_gt, distR2_nonneg A B, distR2_nonneg B C, distR2_nonneg A C]
  two_lines_common_point_unique A B C D P Q hnc hCD hP1 hQ1 hP2 hQ2 :=
    Classical.byContradiction fun hPQ => by
      change C ≠ D at hCD
      have hAB : A ≠ B := ncollR2_ne_12 hnc
      have h1 := lineOfR2_eq_of_coll hAB hPQ hP1 hQ1
      have h2 := lineOfR2_eq_of_coll hCD hPQ hP2 hQ2
      have hEq : lineOfR2 A B = lineOfR2 C D := h1.trans h2.symm
      have honC : onLineR2 C (lineOfR2 A B) := by
        rw [hEq]; unfold onLineR2 lineOfR2; rw [dif_neg hCD]; exact evalLine_canonLineOf_left hCD
      unfold onLineR2 lineOfR2 at honC; rw [dif_neg hAB] at honC
      exact hnc ((evalLine_canonLineOf_eq_zero_iff hAB).mp honC)

  -- Category 2: Predicate definitions
  alternate_interior_def A B C D E F h hncA hncD := by
    have hb : altIntBase A B C D E F (lineOfR2 B E) := by
      rcases h with h1 | h2 | h3 | h4
      · exact h1
      · exact False.elim (hncA (collR2_swap_12 (collR2_swap_23 h2.2.2.2.1)))
      · exact False.elim (hncD (collR2_swap_12 (collR2_swap_23 h3.2.2.2.2.1)))
      · exact False.elim (hncA (collR2_swap_12 (collR2_swap_23 h4.2.2.2.1)))
    rcases hb with ⟨_, _, _, hcC, hcF, hnss, hnbC, hBC, hnbF, hEF⟩
    exact ⟨hcC, hcF, hnss, hnbC, distR2_pos_of_ne hBC, hnbF, distR2_pos_of_ne hEF⟩
  alternate_interior_from_position A B C D E F hcC hcF hnss hncA hncD hnbC hBC hnbF hEF :=
    Or.inl ⟨rfl, hncA, hncD, hcC, hcF, hnss, hnbC,
      fun h => by subst h; change distR2 B B > 0 at hBC; rw [distR2_self] at hBC; linarith,
      hnbF,
      fun h => by subst h; change distR2 E E > 0 at hEF; rw [distR2_self] at hEF; linarith⟩
  alternate_interior_on_segment P A B Q hnss hncP hncQ := by
    have hAB : A ≠ B := ncollR2_ne_23 hncP
    refine Or.inr (Or.inr (Or.inr ⟨rfl, hncP, hncQ, ?_, ?_, hnss, ?_, hAB, ?_, Ne.symm hAB⟩))
    · unfold collR2 vcross vsub; dsimp only; ring
    · unfold collR2 vcross vsub; dsimp only; ring
    · intro hb; exact betweenR2_ne_13 hb rfl
    · intro hb; exact betweenR2_ne_13 hb rfl
  angle_bisector_def L A B C h := by
    rcases h with ⟨hnc, rfl⟩
    have hne := bisectorTip_ne hnc
    change onLineR2 B (lineOfR2 B (bisectorTip A B C))
    unfold onLineR2 lineOfR2; rw [dif_neg (Ne.symm hne)]; exact evalLine_canonLineOf_left (Ne.symm hne)
  angle_bisector_ncoll _ _ _ _ h := h.1
  angle_bisector_property_angle_equal P A B C L hBP hL hP := by
    rcases hL with ⟨hnc, rfl⟩
    have hAB := ncollR2_ne_12 hnc
    have hCB := Ne.symm (ncollR2_ne_23 hnc)
    have hBT := Ne.symm (bisectorTip_ne hnc)
    change onLineR2 P (lineOfR2 B (bisectorTip A B C)) at hP
    unfold onLineR2 lineOfR2 at hP; rw [dif_neg hBT] at hP
    have hcoll : collR2 B (bisectorTip A B C) P := (evalLine_canonLineOf_eq_zero_iff hBT).mp hP
    obtain ⟨t, ht⟩ := coll_exists_scalar (collR2_swap_12 hcoll) (Ne.symm hBT)
    refine ⟨hAB, hBP, hCB, hBP, ?_⟩
    change angMeasureR2 A B P = angMeasureR2 C B P
    rw [angMeasureR2_eq_iff_cos_eq hAB (Ne.symm hBP) hCB (Ne.symm hBP)]
    unfold cosAngleVal
    set rA := distR2 A B
    set rC := distR2 C B
    have hrA : rA ≠ 0 := ne_of_gt (distR2_pos_of_ne hAB)
    have hrC : rC ≠ 0 := ne_of_gt (distR2_pos_of_ne hCB)
    have hrP : distR2 P B ≠ 0 := ne_of_gt (distR2_pos_of_ne (Ne.symm hBP))
    have h1 : vdot (vsub A B) (vsub P B) / rA = t * (1 + cosAngleVal A B C) := by
      rw [ht]; unfold cosAngleVal bisectorTip vdot vsub vsmul
      have hsqA : (A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2 = distR2 A B ^ 2 := (distR2_sq A B).symm
      dsimp only [rA, rC]
      have hsimp : ((A.1 - B.1) * (t * (B.1 + (A.1 - B.1) / distR2 A B + (C.1 - B.1) / distR2 C B - B.1)) +
          (A.2 - B.2) * (t * (B.2 + (A.2 - B.2) / distR2 A B + (C.2 - B.2) / distR2 C B - B.2))) / distR2 A B =
          t * (((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) / distR2 A B ^ 2 +
            ((A.1 - B.1) * (C.1 - B.1) + (A.2 - B.2) * (C.2 - B.2)) / (distR2 A B * distR2 C B)) := by
        field_simp [hrA, hrC]; ring
      rw [hsimp, hsqA, div_self (pow_ne_zero 2 hrA)]
    have h2 : vdot (vsub C B) (vsub P B) / rC = t * (1 + cosAngleVal A B C) := by
      rw [ht]; unfold cosAngleVal bisectorTip vdot vsub vsmul
      have hsqC : (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 = distR2 C B ^ 2 := (distR2_sq C B).symm
      dsimp only [rA, rC]
      have hsimp : ((C.1 - B.1) * (t * (B.1 + (A.1 - B.1) / distR2 A B + (C.1 - B.1) / distR2 C B - B.1)) +
          (C.2 - B.2) * (t * (B.2 + (A.2 - B.2) / distR2 A B + (C.2 - B.2) / distR2 C B - B.2))) / distR2 C B =
          t * (((C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2) / distR2 C B ^ 2 +
            ((A.1 - B.1) * (C.1 - B.1) + (A.2 - B.2) * (C.2 - B.2)) / (distR2 A B * distR2 C B)) := by
        field_simp [hrA, hrC]; ring
      rw [hsimp, hsqC, div_self (pow_ne_zero 2 hrC)]
    have hl : vdot (vsub A B) (vsub P B) / (rA * distR2 P B) = (vdot (vsub A B) (vsub P B) / rA) / distR2 P B := by ring
    have hr : vdot (vsub C B) (vsub P B) / (rC * distR2 P B) = (vdot (vsub C B) (vsub P B) / rC) / distR2 P B := by ring
    rw [hl, hr, h1, h2]
  angle_bisector_ray_interior P A B C L hL hP _ hPB := by
    rcases hL with ⟨hnc, rfl⟩
    have hAB := ncollR2_ne_12 hnc
    have hBC := ncollR2_ne_23 hnc
    have hCB := Ne.symm hBC
    have hBT := Ne.symm (bisectorTip_ne hnc)
    change onRayR2 P (rayOfR2 B (bisectorTip A B C)) at hP
    unfold rayOfR2 onRayR2 at hP; rw [dif_neg hBT] at hP
    rcases hP with ⟨s, hs0, hPeq⟩
    have hs_pos : 0 < s := by
      refine lt_of_le_of_ne hs0 ?_
      intro h0; subst h0; apply hPB
      rw [hPeq]; apply Prod.ext <;> simp
    set k := s / distR2 B (bisectorTip A B C)
    have hk : 0 < k := div_pos hs_pos (distR2_pos_of_ne hBT)
    have hsub : vsub P B = vsmul k (vsub (bisectorTip A B C) B) := by
      rw [hPeq]; unfold vsub vsmul; dsimp only [k]; apply Prod.ext <;> dsimp only <;> ring
    have hrA : 0 < distR2 A B := distR2_pos_of_ne hAB
    have hrC : 0 < distR2 C B := distR2_pos_of_ne hCB
    have hc_ne : vcross (vsub B A) (vsub C A) ≠ 0 := hnc
    have hc_sq : 0 < (vcross (vsub B A) (vsub C A)) ^ 2 := sq_pos_of_ne_zero hc_ne
    constructor
    · change sameSideR2 P C (lineOfR2 A B)
      rw [sameSideR2_lineOf_iff hAB]
      have hcr : vcross (vsub B A) (vsub P A) = (k / distR2 C B) * vcross (vsub B A) (vsub C A) := by
        have h1 : vcross (vsub B A) (vsub P A) = -vcross (vsub A B) (vsub P B) := by unfold vcross vsub; dsimp only; ring
        have h2 : vcross (vsub B A) (vsub C A) = -vcross (vsub A B) (vsub C B) := by unfold vcross vsub; dsimp only; ring
        rw [h1, h2, hsub]; unfold vcross vsub vsmul bisectorTip; dsimp only; ring
      rw [hcr]
      have hkd : 0 < k / distR2 C B := div_pos hk hrC
      nlinarith only [hc_sq, hkd]
    · change sameSideR2 P A (lineOfR2 B C)
      rw [sameSideR2_lineOf_iff hBC]
      have hcr : vcross (vsub C B) (vsub P B) = (k / distR2 A B) * vcross (vsub C B) (vsub A B) := by
        rw [hsub]; unfold vcross vsub vsmul bisectorTip; dsimp only; ring
      rw [hcr]
      have h2 : vcross (vsub C B) (vsub A B) = vcross (vsub B A) (vsub C A) := by unfold vcross vsub; dsimp only; ring
      rw [h2]
      have hkd : 0 < k / distR2 A B := div_pos hk hrA
      nlinarith only [hc_sq, hkd]
  angle_bisector_ray_unique A B C P Q hP hQ hnc := by
    have hAB := ncollR2_ne_12 hnc
    have hCB := Ne.symm (ncollR2_ne_23 hnc)
    have hPB : P ≠ B := Ne.symm hP.2.1
    have hQB : Q ≠ B := Ne.symm hQ.2.1
    have hcP := (angMeasureR2_eq_iff_cos_eq hAB hPB hCB hPB).mp hP.2.2.2.2
    have hcQ := (angMeasureR2_eq_iff_cos_eq hAB hQB hCB hQB).mp hQ.2.2.2.2
    set rA := distR2 A B
    set rC := distR2 C B
    set vx := (A.1 - B.1) / rA - (C.1 - B.1) / rC
    set vy := (A.2 - B.2) / rA - (C.2 - B.2) / rC
    have hv_nz : vx ≠ 0 ∨ vy ≠ 0 := by
      refine Classical.byContradiction fun hc => ?_
      have ⟨h1, h2⟩ := not_or.mp hc
      have h1' := not_not.mp h1; have h2' := not_not.mp h2
      apply hnc; change collR2 A B C; unfold collR2 vcross vsub; dsimp only
      have hrA : rA ≠ 0 := ne_of_gt (distR2_pos_of_ne hAB)
      have hrC : rC ≠ 0 := ne_of_gt (distR2_pos_of_ne hCB)
      have hx : (A.1 - B.1) * rC = (C.1 - B.1) * rA := by dsimp [vx] at h1'; field_simp [hrA, hrC] at h1'; linarith
      have hy : (A.2 - B.2) * rC = (C.2 - B.2) * rA := by dsimp [vy] at h2'; field_simp [hrA, hrC] at h2'; linarith
      have hmul : rC * ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) = 0 := by
        linear_combination (C.1 - B.1) * hy - (C.2 - B.2) * hx
      exact (mul_eq_zero.mp hmul).resolve_left hrC
    have hdotP : vx * (P.1 - B.1) + vy * (P.2 - B.2) = 0 := by
      unfold cosAngleVal at hcP
      have hrP : distR2 P B ≠ 0 := ne_of_gt (distR2_pos_of_ne hPB)
      have hrA : rA ≠ 0 := ne_of_gt (distR2_pos_of_ne hAB)
      have hrC : rC ≠ 0 := ne_of_gt (distR2_pos_of_ne hCB)
      have hmul : vdot (vsub A B) (vsub P B) * (rC * distR2 P B) =
          vdot (vsub C B) (vsub P B) * (rA * distR2 P B) := by
        field_simp [hrP, hrA, hrC] at hcP; linarith
      have hmul' : vdot (vsub A B) (vsub P B) * rC = vdot (vsub C B) (vsub P B) * rA :=
        mul_right_cancel₀ hrP (by linarith)
      unfold vdot vsub at hmul'; dsimp only [vx, vy] at hmul' ⊢
      field_simp [hrA, hrC]; linarith
    have hdotQ : vx * (Q.1 - B.1) + vy * (Q.2 - B.2) = 0 := by
      unfold cosAngleVal at hcQ
      have hrQ : distR2 Q B ≠ 0 := ne_of_gt (distR2_pos_of_ne hQB)
      have hrA : rA ≠ 0 := ne_of_gt (distR2_pos_of_ne hAB)
      have hrC : rC ≠ 0 := ne_of_gt (distR2_pos_of_ne hCB)
      have hmul : vdot (vsub A B) (vsub Q B) * (rC * distR2 Q B) =
          vdot (vsub C B) (vsub Q B) * (rA * distR2 Q B) := by
        field_simp [hrQ, hrA, hrC] at hcQ; linarith
      have hmul' : vdot (vsub A B) (vsub Q B) * rC = vdot (vsub C B) (vsub Q B) * rA :=
        mul_right_cancel₀ hrQ (by linarith)
      unfold vdot vsub at hmul'; dsimp only [vx, vy] at hmul' ⊢
      field_simp [hrA, hrC]; linarith
    change collR2 B P Q; unfold collR2 vcross vsub; dsimp only
    rcases hv_nz with hvx | hvy
    · have : vx * ((P.1 - B.1) * (Q.2 - B.2) - (P.2 - B.2) * (Q.1 - B.1)) = 0 := by
        linear_combination (Q.2 - B.2) * hdotP - (P.2 - B.2) * hdotQ
      exact (mul_eq_zero.mp this).resolve_left hvx
    · have : vy * ((P.1 - B.1) * (Q.2 - B.2) - (P.2 - B.2) * (Q.1 - B.1)) = 0 := by
        linear_combination (P.1 - B.1) * hdotQ - (Q.1 - B.1) * hdotP
      exact (mul_eq_zero.mp this).resolve_left hvy
  angle_range_noncollinear _ _ _ h1 h2 := angle_range_noncollinear_R2 h1 h2
  angle_same_point_extend X Y B A h1 h2 h3 heq := by subst heq; exact ⟨h1, h2, h1, h3, rfl⟩
  angle_sum_split _ _ _ _ hint := angle_sum_split_R2 hint
  arc_complement P Q W hP hQ hne := by
    set O := W.center
    have hPO : P ≠ O := fun h => by subst h; change distR2 O O = W.radius at hP; rw [distR2_self] at hP; linarith [W.radius_pos]
    have hQO : Q ≠ O := fun h => by subst h; change distR2 O O = W.radius at hQ; rw [distR2_self] at hQ; linarith [W.radius_pos]
    change arcMeasureR2 W P Q + arcMeasureR2 W Q P = 360
    unfold arcMeasureR2 dangMeasureR2
    have hc1 : ¬ (P = O ∨ Q = O) := by push_neg; exact ⟨hPO, hQO⟩
    have hc2 : ¬ (Q = O ∨ P = O) := by push_neg; exact ⟨hQO, hPO⟩
    rw [if_neg hc1, if_neg hc2]
    have hcr_neg : vcross (vsub Q O) (vsub P O) = -vcross (vsub P O) (vsub Q O) := by unfold vcross; ring
    rcases lt_trichotomy (vcross (vsub P O) (vsub Q O)) 0 with hlt | heq | hgt
    · rw [if_neg (not_le.mpr hlt), if_pos (by linarith), angMeasureR2_comm Q O P]; ring
    · rw [if_pos (le_of_eq heq.symm), if_pos (by linarith)]
      have hbet : betweenR2 P O Q := by
        obtain ⟨s, hs⟩ := coll_exists_scalar (by change collR2 P O Q; unfold collR2 vcross vsub; unfold vcross vsub at heq; dsimp only at heq ⊢; linarith) hPO
        have hs_sq : s ^ 2 = 1 := by
          have h1 : (distR2 Q O) ^ 2 = s ^ 2 * (distR2 P O) ^ 2 := by
            unfold distR2; rw [hs, vnorm_smul, mul_pow, sq_abs]
          change distR2 P O = W.radius at hP; change distR2 Q O = W.radius at hQ
          rw [hP, hQ] at h1
          have hr_sq : W.radius ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos W.radius_pos)
          nlinarith [mul_right_cancel₀ hr_sq (by linarith : s ^ 2 * W.radius ^ 2 = 1 * W.radius ^ 2)]
        have hs_m1 : s = -1 := by
          rcases sq_eq_one_iff.mp hs_sq with rfl | h
          · exfalso; apply hne
            have h1 := congrArg Prod.fst hs; have h2 := congrArg Prod.snd hs
            unfold vsub vsmul at h1 h2; dsimp only at h1 h2
            exact Prod.ext (by linarith) (by linarith)
          · exact h
        subst hs_m1
        refine ⟨1 / 2, by norm_num, by norm_num, ?_, hne⟩
        have h1 := congrArg Prod.fst hs; have h2 := congrArg Prod.snd hs
        unfold vsub vsmul at h1 h2; dsimp only at h1 h2
        apply Prod.ext <;> dsimp only <;> linarith
      rw [straight_angle_between_R2 hbet, straight_angle_between_R2 (betweenR2_symm hbet)]; norm_num
    · rw [if_pos (le_of_lt hgt), if_neg (by linarith), angMeasureR2_comm Q O P]; ring
  ccw_flip A B C hnccw hnc := by
    change ¬ (0 < vcross (vsub B A) (vsub C A)) at hnccw
    change 0 < vcross (vsub C A) (vsub B A)
    have h0 : vcross (vsub B A) (vsub C A) ≠ 0 := hnc
    have hlt : vcross (vsub B A) (vsub C A) < 0 := lt_of_le_of_ne (not_lt.mp hnccw) h0
    rw [vcross_antisymm]; linarith
  ccw_same_side X Y Z W hXY h1 h2 := by
    change sameSideR2 Z W (lineOfR2 X Y)
    rw [sameSideR2_lineOf_iff hXY]
    exact mul_pos h1 h2
  central_angle_def O B C W hO _ _ := by
    change O = W.center at hO; subst hO; rfl
  circle_center_inside O W hO := by
    change O = W.center at hO; subst hO
    change distR2 W.center W.center < W.radius
    rw [distR2_self]; exact W.radius_pos
  circle_image_compose U T1 T2 W0 W1 W2 hU h1 h2 := by
    change U = T1.comp T2 at hU; change W1 = T2.applyCircle W0 at h1; change W2 = T1.applyCircle W1 at h2
    change W2 = U.applyCircle W0
    rw [hU, h2, h1, T1.applyCircle_comp T2 W0]
  circle_image_sameCircle_transfer U W1 D W2 h1 h2 := by
    change D = U.applyCircle W1 at h1; change D = W2 at h2; exact h2.symm.trans h1
  circle_interior_boundary_distinct W M X hM hX heq := by
    subst heq; change distR2 M W.center < W.radius at hM; change distR2 M W.center = W.radius at hX; linarith
  circle_radius_cong A B O W hA hB hO := by
    change O = W.center at hO; subst hO
    change distR2 A W.center = W.radius at hA; change distR2 B W.center = W.radius at hB
    exact hA.trans hB.symm
  circle_radius_onCircle O A X W hO hA hcong := by
    change O = W.center at hO; subst hO
    change distR2 A W.center = W.radius at hA
    change distR2 A W.center = distR2 W.center X at hcong
    change distR2 X W.center = W.radius
    rw [distR2_comm X W.center, ← hcong, hA]
  circumcenter_def O A B C h := by
    rcases h with ⟨hnc, h1, h2⟩
    refine ⟨hnc, ?_, ?_⟩
    · change distR2 A O = distR2 B O; rw [distR2_comm A O, distR2_comm B O]; exact h1
    · change distR2 A O = distR2 C O; rw [distR2_comm A O, distR2_comm C O]; exact h1.trans h2
  circumcenter_intro O A B C hnc h1 h2 := by
    refine ⟨hnc, ?_, ?_⟩
    · change distR2 O A = distR2 O B; rw [distR2_comm O A, distR2_comm O B]; exact h1
    · change distR2 O B = distR2 O C; rw [distR2_comm O B, distR2_comm O C]; exact h1.symm.trans h2
  circumcircle_center A B C O W hO hW := by
    rcases hO with ⟨hnc, h1, h2⟩
    rcases hW with ⟨_, hA, hB, hC⟩
    change distR2 A W.center = W.radius at hA
    change distR2 B W.center = W.radius at hB
    change distR2 C W.center = W.radius at hC
    change distR2 O A = distR2 O B at h1
    change distR2 O B = distR2 O C at h2
    have hAB_O : (distR2 O A) ^ 2 = (distR2 O B) ^ 2 := by rw [h1]
    have hAC_O : (distR2 O A) ^ 2 = (distR2 O C) ^ 2 := by rw [h1, h2]
    have hAB_W : (distR2 A W.center) ^ 2 = (distR2 B W.center) ^ 2 := by rw [hA, hB]
    have hAC_W : (distR2 A W.center) ^ 2 = (distR2 C W.center) ^ 2 := by rw [hA, hC]
    rw [distR2_sq, distR2_sq] at hAB_O hAC_O hAB_W hAC_W
    have e1 : (B.1 - A.1) * (O.1 - W.center.1) + (B.2 - A.2) * (O.2 - W.center.2) = 0 := by linarith
    have e2 : (C.1 - A.1) * (O.1 - W.center.1) + (C.2 - A.2) * (O.2 - W.center.2) = 0 := by linarith
    have hdet : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) ≠ 0 := hnc
    have hx : ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) * (O.1 - W.center.1) = 0 := by
      linear_combination (C.2 - A.2) * e1 - (B.2 - A.2) * e2
    have hy : ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) * (O.2 - W.center.2) = 0 := by
      linear_combination (B.1 - A.1) * e2 - (C.1 - A.1) * e1
    exact Prod.ext (by linarith [(mul_eq_zero.mp hx).resolve_left hdet])
                   (by linarith [(mul_eq_zero.mp hy).resolve_left hdet])
  circumcircle_def _ _ _ _ h := h
  circumcircle_intro _ _ _ _ h1 h2 h3 h4 := ⟨h1, h2, h3, h4⟩
  coll_same_point_extend _ _ _ _ h heq := by subst heq; exact h
  collinear_triangle_area_zero A B C h := by
    change triAreaR2 A B C = 0; unfold triAreaR2
    change vcross (vsub B A) (vsub C A) = 0 at h; rw [h, abs_zero, zero_div]
  congCircle_from_equal_radius W1 W2 O1 O2 A B h1 h2 hA hB hc := by
    change O1 = W1.center at h1; change O2 = W2.center at h2; subst h1 h2
    change distR2 A W1.center = W1.radius at hA; change distR2 B W2.center = W2.radius at hB
    change distR2 A W1.center = distR2 B W2.center at hc
    change W1.radius = W2.radius; linarith
  congruent_triangle_property_angle_equal A B C D E F hAB hAC hBC hDE hDF hEF h := by
    rcases h with ⟨_, _, h1, h2, h3⟩
    exact ⟨eqangle_of_sss_R2 (Ne.symm hAB) hAC (Ne.symm hDE) hDF (by rw [distR2_comm B A, distR2_comm E D]; exact h1) h3 h2,
           eqangle_of_sss_R2 hAB hBC hDE hEF h1 h2 h3,
           eqangle_of_sss_R2 hAC (Ne.symm hBC) hDF (Ne.symm hEF) h3 (by rw [distR2_comm C B, distR2_comm F E]; exact h2) h1⟩
  congruent_triangle_property_angle_equal_c1 A B C D E F hAB hAC hDE hDF h := by
    rcases h with ⟨_, _, h1, h2, h3⟩
    exact eqangle_of_sss_R2 (Ne.symm hAB) hAC (Ne.symm hDE) hDF (by rw [distR2_comm B A, distR2_comm E D]; exact h1) h3 h2
  congruent_triangle_property_angle_equal_c2 A B C D E F hAB hBC hDE hEF h := by
    rcases h with ⟨_, _, h1, h2, h3⟩
    exact eqangle_of_sss_R2 hAB hBC hDE hEF h1 h2 h3
  congruent_triangle_property_angle_equal_c3 A B C D E F hAC hBC hDF hEF h := by
    rcases h with ⟨_, _, h1, h2, h3⟩
    exact eqangle_of_sss_R2 hAC (Ne.symm hBC) hDF (Ne.symm hEF) h3 (by rw [distR2_comm C B, distR2_comm F E]; exact h2) h1
  congruent_triangle_property_line_equal _ _ _ _ _ _ h := ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  corresponding_def A B C D E F h hncA hncD := by
    have hb : corrBase A B C D E F (lineOfR2 B E) := by
      rcases h with h1 | h2 | h3 | h4
      · exact h1
      · exact False.elim (hncA (collR2_swap_12 (collR2_swap_23 h2.2.2.2.1)))
      · exact False.elim (hncD (collR2_swap_12 (collR2_swap_23 h3.2.2.2.2.1)))
      · exact False.elim (hncA (collR2_swap_12 (collR2_swap_23 h4.2.2.2.1)))
    rcases hb with ⟨_, _, _, hcC, hcF, hss, hBC, hEF, hor, hnand⟩
    exact ⟨hcC, hcF, hss, distR2_pos_of_ne hBC, distR2_pos_of_ne hEF, hor, hnand⟩
  corresponding_from_position A B C D E F hcC hcF hss hncA hncD hnbC hBC hbF :=
    Or.inl ⟨rfl, hncA, hncD, hcC, hcF, hss,
      fun h => by subst h; change distR2 B B > 0 at hBC; rw [distR2_self] at hBC; linarith,
      betweenR2_ne_23 hbF, Or.inr hbF, Or.inl hnbC⟩
  directed_angle_projection A V C hAV hCV hccw := by
    change dangMeasureR2 A V C = angMeasureR2 A V C
    unfold dangMeasureR2
    have hc : ¬ (A = V ∨ C = V) := by push_neg; exact ⟨hAV, hCV⟩
    rw [if_neg hc, if_pos (le_of_lt hccw)]
  directed_angle_projection_reflex A V C hAV hCV hccw := by
    change dangMeasureR2 A V C = -angMeasureR2 A V C + 360
    unfold dangMeasureR2
    have hc : ¬ (A = V ∨ C = V) := by push_neg; exact ⟨hAV, hCV⟩
    have hlt : vcross (vsub A V) (vsub C V) < 0 := by
      change 0 < vcross (vsub C V) (vsub A V) at hccw
      rw [vcross_antisymm] at hccw; linarith
    rw [if_neg hc, if_neg (not_le.mpr hlt)]; ring
  directed_straight_angle A O D hb := by
    have hAO := betweenR2_ne_12 hb
    have hDO := Ne.symm (betweenR2_ne_23 hb)
    change dangMeasureR2 A O D = 180
    unfold dangMeasureR2
    have hc : ¬ (A = O ∨ D = O) := by push_neg; exact ⟨hAO, hDO⟩
    have hcr : vcross (vsub A O) (vsub D O) = 0 := by
      have hcoll := betweenR2_coll hb
      unfold collR2 vcross vsub at hcoll; unfold vcross vsub; dsimp only at hcoll ⊢; linarith
    rw [if_neg hc, if_pos (le_of_eq hcr.symm), straight_angle_between_R2 hb]
  distinct_points_positive_length _ _ h := distR2_pos_of_ne h
  eqratio_gt_transfer A B C D E F G H hr hgt hpos := by
    unfold GeoLib.eqratio at hr
    change distR2 A B * distR2 G H = distR2 C D * distR2 E F at hr
    change distR2 A B > distR2 C D at hgt
    change distR2 G H > 0 at hpos
    change distR2 E F > distR2 G H
    have hCD : 0 ≤ distR2 C D := distR2_nonneg C D
    rcases eq_or_lt_of_le hCD with h0 | hCD_pos
    · exfalso; rw [← h0, zero_mul] at hr
      have hAB_pos : 0 < distR2 A B := by linarith
      nlinarith [mul_pos hAB_pos hpos]
    · nlinarith [hr, hgt, hpos, hCD_pos]
  equal_radius_from_congCircle W1 W2 O1 O2 A B hcong h1 h2 hA hB := by
    change W1.radius = W2.radius at hcong
    change O1 = W1.center at h1; change O2 = W2.center at h2; subst h1 h2
    change distR2 A W1.center = W1.radius at hA; change distR2 B W2.center = W2.radius at hB
    change distR2 A W1.center = distR2 B W2.center; linarith
  image_circle_center T W1 W2 O1 O2 hW hO hC := by
    change W2 = T.applyCircle W1 at hW; change O2 = T.apply O1 at hO; change O1 = W1.center at hC
    change O2 = W2.center; rw [hW, hO, hC]; rfl
  image_circle_is_similar _ _ _ _ := trivial
  image_circle_onCircle_transfer T W1 W2 X1 X2 hW hX hon := by
    change W2 = T.applyCircle W1 at hW; change X2 = T.apply X1 at hX; change distR2 X1 W1.center = W1.radius at hon
    change distR2 X2 W2.center = W2.radius
    rw [hW, hX]; dsimp [Similarity2D.applyCircle]; rw [T.dist_apply, hon]
  image_circle_tangent_transfer T L L1 W W1 P P1 htan hL hW hP := by
    rcases htan with ⟨hPW, hPL, hperp⟩
    change L1 = T.applyLine L at hL; change W1 = T.applyCircle W at hW; change P1 = T.apply P at hP
    cases L with
    | none => exact False.elim hPL
    | some l =>
      obtain ⟨h01, he0, he1, hLeq⟩ := canonLine_two_points l
      set P0 : R2 := (l.c * l.nx, l.c * l.ny)
      set P1' : R2 := (l.c * l.nx - l.ny, l.c * l.ny + l.nx)
      have hPO : W.center ≠ P := fun h => by
        subst h; unfold onCircleR2 at hPW; rw [distR2_self] at hPW; linarith [W.radius_pos]
      have hL1_eq : L1 = lineOfR2 (T.apply P0) (T.apply P1') := by
        rw [hL, T.applyLine_eq_of_onLine he0 he1 h01]
      have hT01 : T.apply P0 ≠ T.apply P1' := fun h => h01 (T.apply_injective h)
      have hTPO : T.apply W.center ≠ T.apply P := fun h => hPO (T.apply_injective h)
      refine ⟨?_, ?_, ?_⟩
      · change distR2 P1 W1.center = W1.radius; rw [hW, hP]; dsimp [Similarity2D.applyCircle]; rw [T.dist_apply, hPW]
      · rw [hL1_eq, hP]
        unfold onLineR2 lineOfR2; rw [dif_neg hT01]; dsimp only
        rw [evalLine_canonLineOf_eq_zero_iff hT01, T.vcross_apply]
        have hcol : vcross (vsub P1' P0) (vsub P P0) = 0 := by
          rw [hLeq] at hPL; unfold onLineR2 lineOfR2 at hPL; rw [dif_neg h01] at hPL
          exact (evalLine_canonLineOf_eq_zero_iff h01).mp hPL
        rw [hcol, mul_zero]
      · rw [hL1_eq, hW, hP]; dsimp [Similarity2D.applyCircle]
        rw [perpR2_lineOf_iff hT01 hTPO, T.vdot_apply]
        rw [hLeq] at hperp
        rw [(perpR2_lineOf_iff h01 hPO).mp hperp, mul_zero]
  interior_from_two_sides _ _ _ _ h1 h2 := ⟨h1, h2⟩
  interior_sides _ _ _ _ h := h
  isometry_compose U T1 T2 hU h1 h2 := by
    change U = T1.comp T2 at hU; change T1.scale = 1 at h1; change T2.scale = 1 at h2
    change U.scale = 1; rw [hU]; dsimp [Similarity2D.comp]; rw [h1, h2, mul_one]
  isometry_inverse U T hU h1 := by
    change U = T.inv at hU; change T.scale = 1 at h1; change U.scale = 1
    rw [hU]; unfold Similarity2D.inv; cases T.refl <;> simp [h1]
  isometry_preserves_congruence T A B C D A1 B1 C1 D1 hiso hA hB hC hD hcong := by
    change T.scale = 1 at hiso
    change A1 = T.apply A at hA; change B1 = T.apply B at hB
    change C1 = T.apply C at hC; change D1 = T.apply D at hD
    change distR2 A B = distR2 C D at hcong
    change distR2 A1 B1 = distR2 C1 D1
    rw [hA, hB, hC, hD, T.dist_apply, T.dist_apply, hiso, one_mul, one_mul, hcong]
  length_same_point_extend _ _ _ heq := by subst heq; rfl
  line_image_compose U T1 T2 L0 L1 L2 hU h1 h2 := by
    change U = T1.comp T2 at hU; change L1 = T2.applyLine L0 at h1; change L2 = T1.applyLine L1 at h2
    change L2 = U.applyLine L0; rw [hU, h2, h1, T1.applyLine_comp T2 L0]
  line_image_onLine_transfer T P P1 L L1 hPL hP hL := by
    cases L with
    | none => exact False.elim hPL
    | some l =>
      obtain ⟨h01, he0, he1, hLeq⟩ := canonLine_two_points l
      set P0 : R2 := (l.c * l.nx, l.c * l.ny)
      set P1' : R2 := (l.c * l.nx - l.ny, l.c * l.ny + l.nx)
      have hT01 : T.apply P0 ≠ T.apply P1' := fun h => h01 (T.apply_injective h)
      change L1 = T.applyLine (some l) at hL; change P1 = T.apply P at hP
      rw [hL, T.applyLine_eq_of_onLine he0 he1 h01, hP]
      change onLineR2 (T.apply P) (lineOfR2 (T.apply P0) (T.apply P1'))
      unfold onLineR2 lineOfR2; rw [dif_neg hT01]; dsimp only
      rw [evalLine_canonLineOf_eq_zero_iff hT01, T.vcross_apply]
      have hcol : vcross (vsub P1' P0) (vsub P P0) = 0 := by
        rw [hLeq] at hPL; change onLineR2 P (lineOfR2 P0 P1') at hPL
        unfold onLineR2 lineOfR2 at hPL; rw [dif_neg h01] at hPL
        exact (evalLine_canonLineOf_eq_zero_iff h01).mp hPL
      rw [hcol, mul_zero]
  line_image_oppositeSide_transfer T P Q P1 Q1 L L1 hnss hP hQ hL := by
    cases L with
    | none => exact False.elim (hnss trivial)
    | some l =>
      obtain ⟨h01, he0, he1, hLeq⟩ := canonLine_two_points l
      set P0 : R2 := (l.c * l.nx, l.c * l.ny)
      set P1' : R2 := (l.c * l.nx - l.ny, l.c * l.ny + l.nx)
      have hT01 : T.apply P0 ≠ T.apply P1' := fun h => h01 (T.apply_injective h)
      change L1 = T.applyLine (some l) at hL; change P1 = T.apply P at hP; change Q1 = T.apply Q at hQ
      rw [hL, T.applyLine_eq_of_onLine he0 he1 h01, hP, hQ]
      change ¬ sameSideInclusiveR2 (T.apply P) (T.apply Q) (lineOfR2 (T.apply P0) (T.apply P1'))
      rw [sameSideInclusiveR2_lineOf_iff hT01]
      rw [T.vcross_apply, T.vcross_apply]
      change ¬ sameSideInclusiveR2 P Q (some l) at hnss
      rw [hLeq, sameSideInclusiveR2_lineOf_iff h01] at hnss
      have hs4 : 0 < ((if T.refl then (-1 : ℝ) else 1) * T.scale ^ 2) ^ 2 := by
        cases T.refl <;> simp [sq_pos_of_pos T.scale_pos]
      intro hge; apply hnss
      have hprod : ((if T.refl then (-1 : ℝ) else 1) * T.scale ^ 2) ^ 2 *
          (vcross (vsub P1' P0) (vsub P P0) * vcross (vsub P1' P0) (vsub Q P0)) ≥ 0 := by
        linarith
      nlinarith only [hprod, hs4]
  line_image_para_transfer T L M L1 M1 hL hM hps := by
    cases L with
    | none => exact False.elim hps
    | some l =>
      cases M with
      | none => exact False.elim hps
      | some m =>
        obtain ⟨h01, he0, he1, hLeq⟩ := canonLine_two_points l
        obtain ⟨h23, he2, he3, hMeq⟩ := canonLine_two_points m
        set P0 : R2 := (l.c * l.nx, l.c * l.ny); set P1 : R2 := (l.c * l.nx - l.ny, l.c * l.ny + l.nx)
        set Q0 : R2 := (m.c * m.nx, m.c * m.ny); set Q1 : R2 := (m.c * m.nx - m.ny, m.c * m.ny + m.nx)
        have hT01 : T.apply P0 ≠ T.apply P1 := fun h => h01 (T.apply_injective h)
        have hT23 : T.apply Q0 ≠ T.apply Q1 := fun h => h23 (T.apply_injective h)
        change L1 = T.applyLine (some l) at hL; change M1 = T.applyLine (some m) at hM
        rw [hL, hM, T.applyLine_eq_of_onLine he0 he1 h01, T.applyLine_eq_of_onLine he2 he3 h23]
        change paraStrictR2 (lineOfR2 (T.apply P0) (T.apply P1)) (lineOfR2 (T.apply Q0) (T.apply Q1))
        rw [paraStrictR2_lineOf_iff hT01 hT23, T.vcross_apply, T.vcross_apply]
        change paraStrictR2 (some l) (some m) at hps
        rw [hLeq, hMeq, paraStrictR2_lineOf_iff h01 h23] at hps
        refine ⟨by rw [hps.1, mul_zero], ?_⟩
        have hs : (if T.refl then (-1 : ℝ) else 1) * T.scale ^ 2 ≠ 0 := by
          cases T.refl <;> simp [ne_of_gt T.scale_pos]
        exact mul_ne_zero hs hps.2
  line_image_perp_transfer T L M L1 M1 _ _ _ hL hM hp := by
    cases L with
    | none => exact False.elim hp
    | some l =>
      cases M with
      | none => exact False.elim hp
      | some m =>
        obtain ⟨h01, he0, he1, hLeq⟩ := canonLine_two_points l
        obtain ⟨h23, he2, he3, hMeq⟩ := canonLine_two_points m
        set P0 : R2 := (l.c * l.nx, l.c * l.ny); set P1 : R2 := (l.c * l.nx - l.ny, l.c * l.ny + l.nx)
        set Q0 : R2 := (m.c * m.nx, m.c * m.ny); set Q1 : R2 := (m.c * m.nx - m.ny, m.c * m.ny + m.nx)
        have hT01 : T.apply P0 ≠ T.apply P1 := fun h => h01 (T.apply_injective h)
        have hT23 : T.apply Q0 ≠ T.apply Q1 := fun h => h23 (T.apply_injective h)
        change L1 = T.applyLine (some l) at hL; change M1 = T.applyLine (some m) at hM
        rw [hL, hM, T.applyLine_eq_of_onLine he0 he1 h01, T.applyLine_eq_of_onLine he2 he3 h23]
        change perpR2 (lineOfR2 (T.apply P0) (T.apply P1)) (lineOfR2 (T.apply Q0) (T.apply Q1))
        rw [perpR2_lineOf_iff hT01 hT23, T.vdot_apply]
        change perpR2 (some l) (some m) at hp
        rw [hLeq, hMeq, perpR2_lineOf_iff h01 h23] at hp
        rw [hp, mul_zero]
  line_image_sameSide_transfer T P Q P1 Q1 L L1 hss hP hQ hL := by
    cases L with
    | none => exact False.elim hss
    | some l =>
      obtain ⟨h01, he0, he1, hLeq⟩ := canonLine_two_points l
      set P0 : R2 := (l.c * l.nx, l.c * l.ny); set P1' : R2 := (l.c * l.nx - l.ny, l.c * l.ny + l.nx)
      have hT01 : T.apply P0 ≠ T.apply P1' := fun h => h01 (T.apply_injective h)
      change L1 = T.applyLine (some l) at hL; change P1 = T.apply P at hP; change Q1 = T.apply Q at hQ
      rw [hL, T.applyLine_eq_of_onLine he0 he1 h01, hP, hQ]
      change sameSideR2 (T.apply P) (T.apply Q) (lineOfR2 (T.apply P0) (T.apply P1'))
      rw [sameSideR2_lineOf_iff hT01, T.vcross_apply, T.vcross_apply]
      change sameSideR2 P Q (some l) at hss
      rw [hLeq, sameSideR2_lineOf_iff h01] at hss
      have hs4 : 0 < ((if T.refl then (-1 : ℝ) else 1) * T.scale ^ 2) ^ 2 := by
        cases T.refl <;> simp [sq_pos_of_pos T.scale_pos]
      nlinarith only [hss, hs4]
  line_membership_from_collinear L X Y P hX hY hcoll hne := by
    change X ≠ Y at hne
    have hLeq := line_eq_of_onLine_R2 hX hY hne
    rw [hLeq]
    change onLineR2 P (lineOfR2 X Y)
    unfold onLineR2 lineOfR2; rw [dif_neg hne]
    exact (evalLine_canonLineOf_eq_zero_iff hne).mpr hcoll
  major_arc_distinct A B W hgt heq := by
    subst heq
    change dangMeasureR2 A W.center A > 180 at hgt
    unfold dangMeasureR2 at hgt
    by_cases h : A = W.center
    · rw [if_pos (Or.inl h)] at hgt; linarith
    · have hc : ¬ (A = W.center ∨ A = W.center) := by push_neg; exact ⟨h, h⟩
      rw [if_neg hc] at hgt
      have hcr : vcross (vsub A W.center) (vsub A W.center) = 0 := by unfold vcross; ring
      rw [if_pos (le_of_eq hcr.symm)] at hgt
      have h0 : angMeasureR2 A W.center A = 0 :=
        zero_angle_collinear_R2 (by unfold collR2 vcross vsub; dsimp only; ring) (fun hb => betweenR2_ne_13 hb rfl) h h
      linarith
  midpoint_def M A B h := by
    change M = midpt A B at h; rw [h]
    refine ⟨?_, ?_, ?_⟩
    · change distR2 A (midpt A B) = distR2 B (midpt A B)
      unfold distR2 vnorm normSq vsub midpt; dsimp only; congr 1; ring
    · change collR2 A (midpt A B) B; unfold collR2 vcross vsub midpt; dsimp only; ring
    · change distR2 A B = distR2 A (midpt A B) * 2
      have hsq : (distR2 A B) ^ 2 = (distR2 A (midpt A B) * 2) ^ 2 := by
        rw [mul_pow, distR2_sq, distR2_sq]; unfold midpt; dsimp only; ring
      nlinarith [distR2_nonneg A B, distR2_nonneg A (midpt A B)]
  midpoint_judgment_cong M A B hcong hbet := by
    rcases hbet with ⟨t, ht0, ht1, hM, hAB⟩
    change distR2 A M = distR2 B M at hcong
    have h1 : distR2 A M = t * distR2 A B := by
      have hsub : vsub A M = vsmul t (vsub A B) := by rw [hM]; unfold vsub vsmul; apply Prod.ext <;> dsimp only <;> ring
      unfold distR2; rw [hsub, vnorm_smul, abs_of_pos ht0]
    have h2 : distR2 B M = (1 - t) * distR2 A B := by
      have hsub : vsub B M = vsmul (1 - t) (vsub B A) := by rw [hM]; unfold vsub vsmul; apply Prod.ext <;> dsimp only <;> ring
      change vnorm (vsub B M) = (1 - t) * distR2 A B
      rw [hsub, vnorm_smul, abs_of_pos (by linarith)]; change (1 - t) * distR2 B A = _; rw [distR2_comm]
    rw [h1, h2] at hcong
    have ht : t = 1 / 2 := by
      have hpos := distR2_pos_of_ne hAB
      nlinarith only [hcong, hpos]
    change M = midpt A B
    rw [hM, ht]; unfold midpt; apply Prod.ext <;> dsimp only <;> ring
  midpoint_unique M N A B h1 h2 := h1.trans h2.symm
  minor_arc_central_angle A B O W hO hA hB hlt := by
    change O = W.center at hO; subst hO
    have hAO : A ≠ W.center := fun h => by subst h; change distR2 W.center W.center = W.radius at hA; rw [distR2_self] at hA; linarith [W.radius_pos]
    have hBO : B ≠ W.center := fun h => by subst h; change distR2 W.center W.center = W.radius at hB; rw [distR2_self] at hB; linarith [W.radius_pos]
    change dangMeasureR2 A W.center B < 180 at hlt
    change dangMeasureR2 A W.center B = angMeasureR2 A W.center B
    unfold dangMeasureR2 at hlt ⊢
    have hc : ¬ (A = W.center ∨ B = W.center) := by push_neg; exact ⟨hAO, hBO⟩
    rw [if_neg hc] at hlt ⊢
    by_cases hcr : 0 ≤ vcross (vsub A W.center) (vsub B W.center)
    · rw [if_pos hcr]
    · rw [if_neg hcr] at hlt
      linarith [angMeasureR2_le_180 hAO hBO]
  ncoll_distinct _ _ _ h := ⟨ncollR2_ne_12 h, ncollR2_ne_23 h, Ne.symm (ncollR2_ne_13 h)⟩
  noncollinear_angle_range _ _ _ h := noncollinear_angle_range_R2 h
  onRay_collinear_forward M C X h := by
    change onRayR2 X (rayOfR2 M C) at h
    unfold rayOfR2 onRayR2 at h
    by_cases hMC : M = C
    · rw [dif_pos hMC] at h; exact False.elim h
    · rw [dif_neg hMC] at h
      rcases h with ⟨t, ht0, hX⟩
      refine ⟨?_, ?_⟩
      · change collR2 X M C; rw [hX]; unfold collR2 vcross vsub; dsimp only; ring
      · rintro ⟨s, hs0, hs1, hM, hXC⟩
        set r := distR2 M C
        have hr : 0 < r := distR2_pos_of_ne hMC
        have h1 : ((1 - s) * (t / r) + s) * (C.1 - M.1) = 0 := by
          have hx := congrArg Prod.fst hM; rw [hX] at hx; dsimp only at hx; dsimp only [r]; linear_combination -hx
        have h2 : ((1 - s) * (t / r) + s) * (C.2 - M.2) = 0 := by
          have hy := congrArg Prod.snd hM; rw [hX] at hy; dsimp only at hy; dsimp only [r]; linear_combination -hy
        have hc : 0 < (1 - s) * (t / r) + s := by
          have : 0 ≤ (1 - s) * (t / r) := mul_nonneg (by linarith) (div_nonneg ht0 (le_of_lt hr))
          linarith
        exact hMC (Prod.ext (by linarith [(mul_eq_zero.mp h1).resolve_left (ne_of_gt hc)])
                            (by linarith [(mul_eq_zero.mp h2).resolve_left (ne_of_gt hc)]))
  onRay_from_collinear_forward X M C hCM hcoll hnb := by
    change onRayR2 X (rayOfR2 M C)
    unfold rayOfR2 onRayR2; rw [dif_neg (Ne.symm hCM)]
    by_cases hXM : X = M
    · subst hXM; exact ⟨0, le_refl 0, by apply Prod.ext <;> simp⟩
    · obtain ⟨t, ht, hsub⟩ := same_dir_of_coll_ray (Ne.symm hCM) (Ne.symm hXM) (collR2_swap_23 (collR2_swap_12 hcoll)) hnb
      refine ⟨t * distR2 M C, le_of_lt (mul_pos ht (distR2_pos_of_ne (Ne.symm hCM))), ?_⟩
      have hx := congrArg Prod.fst hsub; have hy := congrArg Prod.snd hsub
      unfold vsub vsmul at hx hy; dsimp only at hx hy
      have hr : distR2 M C ≠ 0 := ne_of_gt (distR2_pos_of_ne (Ne.symm hCM))
      apply Prod.ext
      · dsimp only; field_simp [hr]; linear_combination distR2 M C * hx
      · dsimp only; field_simp [hr]; linear_combination distR2 M C * hy
  opposite_side_ccw X Y Z W hnss hccw := by
    change 0 < vcross (vsub Y X) (vsub Z X) at hccw
    have hXY : X ≠ Y := ncollR2_ne_12 (fun hc => by change vcross (vsub Y X) (vsub Z X) = 0 at hc; linarith)
    change ¬ sameSideInclusiveR2 Z W (lineOfR2 X Y) at hnss
    rw [sameSideInclusiveR2_lineOf_iff hXY] at hnss
    push_neg at hnss
    have hW : vcross (vsub Y X) (vsub W X) < 0 := by nlinarith only [hnss, hccw]
    change 0 < vcross (vsub X Y) (vsub W Y)
    have heq : vcross (vsub X Y) (vsub W Y) = -vcross (vsub Y X) (vsub W X) := by unfold vcross vsub; dsimp only; ring
    linarith
  opposite_side_line_extend X Y P Q R hPQ hnss hcoll hPR := by
    have hPR_ne : P ≠ R := fun h => by subst h; change distR2 P P > 0 at hPR; rw [distR2_self] at hPR; linarith
    have hEq := lineOfR2_eq_of_coll hPQ hPR_ne (by unfold collR2 vcross vsub; dsimp only; ring) hcoll
    change ¬ sameSideR2 X Y (lineOfR2 P Q) at hnss
    change ¬ sameSideR2 X Y (lineOfR2 P R)
    rwa [← hEq]
  opposite_side_strict A B P Q hnss hA hB := by
    have hPQ : P ≠ Q := ncollR2_ne_23 hA
    change ¬ sameSideR2 A B (lineOfR2 P Q) at hnss
    change ¬ sameSideInclusiveR2 A B (lineOfR2 P Q)
    rw [sameSideR2_lineOf_iff hPQ] at hnss
    rw [sameSideInclusiveR2_lineOf_iff hPQ]
    have ha : vcross (vsub Q P) (vsub A P) ≠ 0 := fun h0 => hA (by change collR2 A P Q; unfold collR2 vcross vsub; unfold vcross vsub at h0; dsimp only at h0 ⊢; linarith)
    have hb : vcross (vsub Q P) (vsub B P) ≠ 0 := fun h0 => hB (by change collR2 B P Q; unfold collR2 vcross vsub; unfold vcross vsub at h0; dsimp only at h0 ⊢; linarith)
    intro hge; apply hnss; exact lt_of_le_of_ne hge (Ne.symm (mul_ne_zero ha hb))
  opposite_side_strict_noncollinear A B P Q hnss := by
    have hPQ : P ≠ Q := by
      intro h; subst h; apply hnss; change sameSideInclusiveR2 A B (lineOfR2 P P); unfold lineOfR2 sameSideInclusiveR2; simp
    change ¬ sameSideInclusiveR2 A B (lineOfR2 P Q) at hnss
    rw [sameSideInclusiveR2_lineOf_iff hPQ] at hnss
    push_neg at hnss
    constructor
    · intro hA; apply ne_of_lt hnss
      change collR2 A P Q at hA
      have : vcross (vsub Q P) (vsub A P) = 0 := by unfold collR2 vcross vsub at hA; unfold vcross vsub; dsimp only at hA ⊢; linarith
      rw [this, zero_mul]
    · intro hB; apply ne_of_lt hnss
      change collR2 B P Q at hB
      have : vcross (vsub Q P) (vsub B P) = 0 := by unfold collR2 vcross vsub at hB; unfold vcross vsub; dsimp only at hB ⊢; linarith
      rw [this, mul_zero]
  orientation_preserving_ccw T A B C A1 B1 C1 hop hA hB hC hccw := by
    change T.refl = false at hop; change A1 = T.apply A at hA; change B1 = T.apply B at hB; change C1 = T.apply C at hC
    change 0 < vcross (vsub B1 A1) (vsub C1 A1)
    rw [hA, hB, hC, T.vcross_apply, hop]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact mul_pos (sq_pos_of_pos T.scale_pos) hccw
  orientation_preserving_compose U T1 T2 hU h1 h2 := by
    change U = T1.comp T2 at hU; change T1.refl = false at h1; change T2.refl = false at h2
    change U.refl = false; rw [hU]; dsimp [Similarity2D.comp]; rw [h1, h2]; rfl
  orientation_preserving_compose_reversing U T1 T2 hU h1 h2 := by
    change U = T1.comp T2 at hU; change T1.refl = true at h1; change T2.refl = true at h2
    change U.refl = false; rw [hU]; dsimp [Similarity2D.comp]; rw [h1, h2]; rfl
  orientation_preserving_inverse U T hU h1 := by
    change U = T.inv at hU; change T.refl = false at h1; change U.refl = false
    rw [hU]; unfold Similarity2D.inv; simp [h1]
  orientation_reversing_ccw T A B C A1 B1 C1 hor hA hB hC hccw := by
    change T.refl = true at hor; change A1 = T.apply A at hA; change B1 = T.apply B at hB; change C1 = T.apply C at hC
    change 0 < vcross (vsub C1 A1) (vsub B1 A1)
    rw [hA, hB, hC, vcross_antisymm, T.vcross_apply, hor]; simp only [↓reduceIte]
    have hpos : 0 < T.scale ^ 2 * vcross (vsub B A) (vsub C A) := mul_pos (sq_pos_of_pos T.scale_pos) hccw
    linarith
  orientation_reversing_compose U T1 T2 hU h1 h2 := by
    change U = T1.comp T2 at hU; change T1.refl = true at h1; change T2.refl = false at h2
    change U.refl = true; rw [hU]; dsimp [Similarity2D.comp]; rw [h1, h2]; rfl
  orientation_reversing_compose_reverse U T1 T2 hU h1 h2 := by
    change U = T1.comp T2 at hU; change T1.refl = false at h1; change T2.refl = true at h2
    change U.refl = true; rw [hU]; dsimp [Similarity2D.comp]; rw [h1, h2]; rfl
  orientation_reversing_inverse U T hU h1 := by
    change U = T.inv at hU; change T.refl = true at h1; change U.refl = true
    rw [hU]; unfold Similarity2D.inv; simp [h1]
  outCircle_def X W h := ⟨by change ¬ (distR2 X W.center < W.radius); change distR2 X W.center > W.radius at h; linarith,
                          by change ¬ (distR2 X W.center = W.radius); change distR2 X W.center > W.radius at h; linarith⟩
  outCircle_intro X W h1 h2 := by
    change ¬ (distR2 X W.center < W.radius) at h1; change ¬ (distR2 X W.center = W.radius) at h2
    change distR2 X W.center > W.radius
    exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
  para_line_extend X Y Z W W2 hne hps hcoll := by
    have hWZ : W ≠ Z := by
      intro h; subst h; change paraStrictR2 _ (lineOfR2 W W) at hps; unfold lineOfR2 paraStrictR2 at hps; simp at hps
    have hEq := lineOfR2_eq_of_coll (Ne.symm hWZ) (Ne.symm hne) (by unfold collR2 vcross vsub; dsimp only; ring) hcoll
    change paraStrictR2 (lineOfR2 X Y) (lineOfR2 W Z) at hps
    change paraStrictR2 (lineOfR2 X Y) (lineOfR2 W2 Z)
    rw [lineOfR2_comm W Z, hEq, lineOfR2_comm Z W2] at hps; exact hps
  para_strict_noncollinear A B C D hps := by
    have hAB : A ≠ B := by intro h; subst h; change paraStrictR2 (lineOfR2 A A) _ at hps; unfold lineOfR2 paraStrictR2 at hps; simp at hps
    have hCD : C ≠ D := by intro h; subst h; change paraStrictR2 _ (lineOfR2 C C) at hps; unfold lineOfR2 paraStrictR2 at hps; simp at hps
    have ⟨hcr, hncC⟩ := (paraStrictR2_lineOf_iff hAB hCD).mp hps
    refine ⟨hncC, ?_⟩
    intro hcD; apply hncC
    change collR2 A B D at hcD
    change collR2 A B C
    unfold collR2 vcross vsub at hcD ⊢; unfold vcross vsub at hcr; dsimp only at hcD hcr ⊢; linarith
  parallelogram_def A B C D hAB hAD hBC hCD h := by
    rcases h with ⟨hnc, hx, hy⟩
    have hD1 : D.1 = A.1 + C.1 - B.1 := by linarith
    have hD2 : D.2 = A.2 + C.2 - B.2 := by linarith
    constructor
    · change paraStrictR2 (lineOfR2 A B) (lineOfR2 C D)
      rw [paraStrictR2_lineOf_iff hAB hCD]
      refine ⟨by unfold vcross vsub; dsimp only; rw [hD1, hD2]; ring, hnc⟩
    · change paraStrictR2 (lineOfR2 B C) (lineOfR2 A D)
      rw [paraStrictR2_lineOf_iff hBC hAD]
      refine ⟨by unfold vcross vsub; dsimp only; rw [hD1, hD2]; ring, ?_⟩
      intro hc; apply hnc; unfold collR2 vcross vsub; unfold vcross vsub at hc; dsimp only at hc ⊢; linarith
  parallelogram_def_c1 A B C D hAB hCD h := by
    rcases h with ⟨hnc, hx, hy⟩
    have hD1 : D.1 = A.1 + C.1 - B.1 := by linarith
    have hD2 : D.2 = A.2 + C.2 - B.2 := by linarith
    change paraStrictR2 (lineOfR2 A B) (lineOfR2 C D)
    rw [paraStrictR2_lineOf_iff hAB hCD]
    refine ⟨by unfold vcross vsub; dsimp only; rw [hD1, hD2]; ring, hnc⟩
  parallelogram_def_c2 A B C D hAD hBC h := by
    rcases h with ⟨hnc, hx, hy⟩
    have hD1 : D.1 = A.1 + C.1 - B.1 := by linarith
    have hD2 : D.2 = A.2 + C.2 - B.2 := by linarith
    change paraStrictR2 (lineOfR2 B C) (lineOfR2 A D)
    rw [paraStrictR2_lineOf_iff hBC hAD]
    refine ⟨by unfold vcross vsub; dsimp only; rw [hD1, hD2]; ring, ?_⟩
    intro hc; apply hnc; unfold collR2 vcross vsub; unfold vcross vsub at hc; dsimp only at hc ⊢; linarith
  parallelogram_def_intro A B C D h1 h2 hnc := by
    have hAB := ncollR2_ne_12 hnc
    have hBC := ncollR2_ne_23 hnc
    have hCD : C ≠ D := by intro h; subst h; change paraStrictR2 _ (lineOfR2 C C) at h1; unfold lineOfR2 paraStrictR2 at h1; simp at h1
    have hAD : A ≠ D := by intro h; subst h; change paraStrictR2 _ (lineOfR2 A A) at h2; unfold lineOfR2 paraStrictR2 at h2; simp at h2
    have hc1 := ((paraStrictR2_lineOf_iff hAB hCD).mp h1).1
    have hc2 := ((paraStrictR2_lineOf_iff hBC hAD).mp h2).1
    unfold vcross vsub at hc1 hc2; dsimp only at hc1 hc2
    have hdet : (B.1 - A.1) * (C.2 - B.2) - (B.2 - A.2) * (C.1 - B.1) ≠ 0 := by
      intro h0; apply hnc; change collR2 A B C; unfold collR2 vcross vsub; dsimp only; linarith
    have hx : ((B.1 - A.1) * (C.2 - B.2) - (B.2 - A.2) * (C.1 - B.1)) * ((B.1 - A.1) - (C.1 - D.1)) = 0 := by
      linear_combination (C.1 - B.1) * hc1 - (B.1 - A.1) * hc2
    have hy : ((B.1 - A.1) * (C.2 - B.2) - (B.2 - A.2) * (C.1 - B.1)) * ((B.2 - A.2) - (C.2 - D.2)) = 0 := by
      linear_combination (C.2 - B.2) * hc1 - (B.2 - A.2) * hc2
    exact ⟨hnc, by linarith [(mul_eq_zero.mp hx).resolve_left hdet],
                by linarith [(mul_eq_zero.mp hy).resolve_left hdet]⟩
  perp_bisector_def L A B M h hM := by
    change M = midpt A B at hM; rw [hM]; exact h.2.1
  perp_bisector_property L A B M P hAB hMP h hM hP := by
    rcases h with ⟨_, hmid, hperp⟩
    change M = midpt A B at hM
    have hLeq := line_eq_of_onLine_R2 (hM ▸ hmid) hP hMP
    change perpR2 (lineOfR2 M P) (lineOfR2 A B)
    rwa [← hLeq]
  perp_endpoints_distinct A B C D h := by
    constructor
    · intro hAB; subst hAB; change perpR2 (lineOfR2 A A) _ at h; unfold lineOfR2 perpR2 at h; simp at h
    · intro hCD; subst hCD; change perpR2 _ (lineOfR2 C C) at h; unfold lineOfR2 perpR2 at h; simp at h
  perp_line_extend X Y Y2 Z W hne hp hcoll := by
    have hXY : X ≠ Y := by intro h; subst h; change perpR2 (lineOfR2 X X) _ at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hEq := lineOfR2_eq_of_coll hXY hne (by unfold collR2 vcross vsub; dsimp only; ring) hcoll
    change perpR2 (lineOfR2 X Y) (lineOfR2 W Z) at hp
    change perpR2 (lineOfR2 X Y2) (lineOfR2 W Z)
    rwa [← hEq]
  perp_same_point_extend _ _ _ _ _ heq hp := by subst heq; exact hp
  perpendicular_judgment_angle P F X Y hXY h90 hcoll := by
    obtain ⟨hPF, hXF, hdot⟩ := (angMeasureR2_eq_90_iff P F X).mp h90
    change perpR2 (lineOfR2 F P) (lineOfR2 X Y)
    rw [perpR2_lineOf_iff (Ne.symm hPF) hXY]
    obtain ⟨s, hs⟩ := coll_exists_scalar (collR2_swap_12 hcoll) (Ne.symm hXF)
    have hsub : vsub Y X = vsmul (-s) (vsub X F) := by
      have hx := congrArg Prod.fst hs; have hy := congrArg Prod.snd hs
      unfold vsub vsmul at hx hy ⊢; dsimp only at hx hy ⊢
      apply Prod.ext <;> dsimp only <;> linarith
    rw [hsub]; unfold vdot vsub at hdot; unfold vdot vsub vsmul; dsimp only at hdot ⊢
    linear_combination (-s) * hdot
  perpendicular_line_segment L M P Q hPQ hP hQ hp := by
    have hLeq := line_eq_of_onLine_R2 hP hQ hPQ
    change perpR2 L M at hp; change perpR2 (lineOfR2 P Q) M
    rwa [← hLeq]
  perpendicular_lines_intersection_unique L M P Q hp hPL hPM hQL hQM :=
    Classical.byContradiction fun hPQ => by
      have hL := line_eq_of_onLine_R2 hPL hQL hPQ
      have hM := line_eq_of_onLine_R2 hPM hQM hPQ
      rw [hL, hM] at hp
      have hdot := (perpR2_lineOf_iff hPQ hPQ).mp hp
      have hpos := normSq_pos_of_ne (vsub_ne_zero (Ne.symm hPQ))
      unfold vdot vsub at hdot; unfold normSq vsub at hpos; dsimp only at hdot hpos; linarith
  perpendicular_property_angle P F X Y hFX hFY hp hcoll := by
    have hFP : F ≠ P := by intro h; subst h; change perpR2 (lineOfR2 F F) _ at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hXY : X ≠ Y := by intro h; subst h; change perpR2 _ (lineOfR2 X X) at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hdot := (perpR2_lineOf_iff hFP hXY).mp hp
    obtain ⟨s, hs⟩ := coll_exists_scalar (collR2_swap_23 hcoll) hXY
    -- F - Y = s * (X - Y) -> X - F = (s - 1) * (Y - X), Y - F = s * (Y - X)
    have hXsub : vsub X F = vsmul (s - 1) (vsub Y X) := by
      have hx := congrArg Prod.fst hs; have hy := congrArg Prod.snd hs
      unfold vsub vsmul at hx hy ⊢; dsimp only at hx hy ⊢; apply Prod.ext <;> dsimp only <;> linarith
    have hYsub : vsub Y F = vsmul s (vsub Y X) := by
      have hx := congrArg Prod.fst hs; have hy := congrArg Prod.snd hs
      unfold vsub vsmul at hx hy ⊢; dsimp only at hx hy ⊢; apply Prod.ext <;> dsimp only <;> linarith
    constructor
    · change angMeasureR2 P F X = 90
      rw [angMeasureR2_eq_90_iff]
      refine ⟨Ne.symm hFP, Ne.symm hFX, ?_⟩
      rw [hXsub]; unfold vdot vsub at hdot; unfold vdot vsub vsmul; dsimp only at hdot ⊢; linear_combination (s - 1) * hdot
    · change angMeasureR2 P F Y = 90
      rw [angMeasureR2_eq_90_iff]
      refine ⟨Ne.symm hFP, Ne.symm hFY, ?_⟩
      rw [hYsub]; unfold vdot vsub at hdot; unfold vdot vsub vsmul; dsimp only at hdot ⊢; linear_combination s * hdot
  perpendicular_property_angle_c1 P F X Y hFX hp hcoll := by
    have hFP : F ≠ P := by intro h; subst h; change perpR2 (lineOfR2 F F) _ at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hXY : X ≠ Y := by intro h; subst h; change perpR2 _ (lineOfR2 X X) at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hdot := (perpR2_lineOf_iff hFP hXY).mp hp
    obtain ⟨s, hs⟩ := coll_exists_scalar (collR2_swap_23 hcoll) hXY
    have hXsub : vsub X F = vsmul (s - 1) (vsub Y X) := by
      have hx := congrArg Prod.fst hs; have hy := congrArg Prod.snd hs
      unfold vsub vsmul at hx hy ⊢; dsimp only at hx hy ⊢; apply Prod.ext <;> dsimp only <;> linarith
    change angMeasureR2 P F X = 90
    rw [angMeasureR2_eq_90_iff]
    refine ⟨Ne.symm hFP, Ne.symm hFX, ?_⟩
    rw [hXsub]; unfold vdot vsub at hdot; unfold vdot vsub vsmul; dsimp only at hdot ⊢; linear_combination (s - 1) * hdot
  perpendicular_property_angle_c2 P F X Y hFY hp hcoll := by
    have hFP : F ≠ P := by intro h; subst h; change perpR2 (lineOfR2 F F) _ at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hXY : X ≠ Y := by intro h; subst h; change perpR2 _ (lineOfR2 X X) at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hdot := (perpR2_lineOf_iff hFP hXY).mp hp
    obtain ⟨s, hs⟩ := coll_exists_scalar (collR2_swap_23 hcoll) hXY
    have hYsub : vsub Y F = vsmul s (vsub Y X) := by
      have hx := congrArg Prod.fst hs; have hy := congrArg Prod.snd hs
      unfold vsub vsmul at hx hy ⊢; dsimp only at hx hy ⊢; apply Prod.ext <;> dsimp only <;> linarith
    change angMeasureR2 P F Y = 90
    rw [angMeasureR2_eq_90_iff]
    refine ⟨Ne.symm hFP, Ne.symm hFY, ?_⟩
    rw [hYsub]; unfold vdot vsub at hdot; unfold vdot vsub vsmul; dsimp only at hdot ⊢; linear_combination s * hdot
  perpendicular_property_angle_line P F X L hp hF hX hXF := by
    have hFP : F ≠ P := by intro h; subst h; change perpR2 (lineOfR2 F F) _ at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hLeq := line_eq_of_onLine_R2 hX hF hXF
    rw [hLeq] at hp
    have hdot := (perpR2_lineOf_iff hFP hXF).mp hp
    change angMeasureR2 P F X = 90
    rw [angMeasureR2_eq_90_iff]
    refine ⟨Ne.symm hFP, hXF, ?_⟩
    unfold vdot vsub at hdot ⊢; dsimp only at hdot ⊢; linarith
  perpendicular_unique A B C m h1 h2 := by
    cases m with
    | none =>
      change perpR2 (lineOfR2 A B) none at h1
      unfold perpR2 at h1; cases hL : lineOfR2 A B <;> rw [hL] at h1 <;> exact False.elim h1
    | some lm =>
      have hAB : A ≠ B := by intro h; subst h; change perpR2 (lineOfR2 A A) _ at h1; unfold lineOfR2 perpR2 at h1; simp at h1
      have hAC : A ≠ C := by intro h; subst h; change perpR2 (lineOfR2 A A) _ at h2; unfold lineOfR2 perpR2 at h2; simp at h2
      have hc1 := (perpR2_lineOf_canon_iff hAB lm).mp h1
      have hc2 := (perpR2_lineOf_canon_iff hAC lm).mp h2
      have hnz : lm.nx ≠ 0 ∨ lm.ny ≠ 0 :=
        Classical.byContradiction fun hc => by
          have ⟨h1', h2'⟩ := not_or.mp hc
          have hu := lm.unit; rw [not_not.mp h1', not_not.mp h2'] at hu; norm_num at hu
      change collR2 A B C; unfold collR2 vcross vsub; dsimp only
      rcases hnz with hnx | hny
      · have : lm.nx * ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) = 0 := by
          linear_combination (C.1 - A.1) * hc1 - (B.1 - A.1) * hc2
        exact (mul_eq_zero.mp this).resolve_left hnx
      · have : lm.ny * ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) = 0 := by
          linear_combination (C.2 - A.2) * hc1 - (B.2 - A.2) * hc2
        exact (mul_eq_zero.mp this).resolve_left hny
  point_image_between T A B C A1 B1 C1 hA hB hC hbet := by
    change A1 = T.apply A at hA; change B1 = T.apply B at hB; change C1 = T.apply C at hC
    rcases hbet with ⟨t, ht0, ht1, hBeq, hAC⟩
    refine ⟨t, ht0, ht1, ?_, fun h => hAC (T.apply_injective (hA.symm.trans (h.trans hC)))⟩
    rw [hA, hB, hC, hBeq]
    unfold Similarity2D.apply
    cases T.refl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply Prod.ext <;> dsimp only <;> ring
  point_image_collinear T A B C A1 B1 C1 hA hB hC hcoll := by
    change A1 = T.apply A at hA; change B1 = T.apply B at hB; change C1 = T.apply C at hC
    change collR2 A1 B1 C1; unfold collR2
    rw [hA, hB, hC, T.vcross_apply]
    change vcross (vsub B A) (vsub C A) = 0 at hcoll
    rw [hcoll, mul_zero]
  point_image_eqangle T A B C A1 B1 C1 _ _ _ _ _ hA hB hC hnc := by
    change A1 = T.apply A at hA; change B1 = T.apply B at hB; change C1 = T.apply C at hC
    have hAB := ncollR2_ne_12 hnc; have hBC := ncollR2_ne_23 hnc
    have hA1B1 : A1 ≠ B1 := fun h => hAB (T.apply_injective (hA.symm.trans (h.trans hB)))
    have hB1C1 : B1 ≠ C1 := fun h => hBC (T.apply_injective (hB.symm.trans (h.trans hC)))
    refine ⟨hAB, hBC, hA1B1, hB1C1, ?_⟩
    change angMeasureR2 A B C = angMeasureR2 A1 B1 C1
    rw [angMeasureR2_eq_iff_cos_eq hAB (Ne.symm hBC) hA1B1 (Ne.symm hB1C1)]
    unfold cosAngleVal
    rw [hA, hB, hC, T.vdot_apply, T.dist_apply, T.dist_apply]
    have hs : T.scale ≠ 0 := ne_of_gt T.scale_pos
    have hr1 : distR2 A B ≠ 0 := ne_of_gt (distR2_pos_of_ne hAB)
    have hr2 : distR2 C B ≠ 0 := ne_of_gt (distR2_pos_of_ne (Ne.symm hBC))
    field_simp [hs, hr1, hr2]; ring
  point_image_eqratio T A B C A1 B1 C1 _ _ _ hA hB hC _ := by
    change A1 = T.apply A at hA; change B1 = T.apply B at hB; change C1 = T.apply C at hC
    unfold GeoLib.eqratio
    change distR2 A1 B1 * distR2 A C = distR2 A B * distR2 A1 C1
    rw [hA, hB, hC, T.dist_apply, T.dist_apply]; ring
  point_image_ncoll T A B C A1 B1 C1 hA hB hC hnc := by
    change A1 = T.apply A at hA; change B1 = T.apply B at hB; change C1 = T.apply C at hC
    intro hc; apply hnc
    change vcross (vsub B1 A1) (vsub C1 A1) = 0 at hc
    rw [hA, hB, hC, T.vcross_apply] at hc
    have hs : (if T.refl then (-1 : ℝ) else 1) * T.scale ^ 2 ≠ 0 := by
      cases T.refl <;> simp [ne_of_gt T.scale_pos]
    exact (mul_eq_zero.mp hc).resolve_left hs
  point_image_para T A B C D A1 B1 C1 D1 _ _ hA1B1 hC1D1 _ hA hB hC hD hps := by
    change A1 = T.apply A at hA; change B1 = T.apply B at hB; change C1 = T.apply C at hC; change D1 = T.apply D at hD
    have hAB : A ≠ B := fun h => hA1B1 (hA.trans (congrArg T.apply h |>.trans hB.symm))
    have hCD : C ≠ D := fun h => hC1D1 (hC.trans (congrArg T.apply h |>.trans hD.symm))
    change paraStrictR2 (lineOfR2 A1 B1) (lineOfR2 C1 D1)
    rw [paraStrictR2_lineOf_iff hA1B1 hC1D1, hA, hB, hC, hD, T.vcross_apply, T.vcross_apply]
    have ⟨hcr, hnc⟩ := (paraStrictR2_lineOf_iff hAB hCD).mp hps
    have hs : (if T.refl then (-1 : ℝ) else 1) * T.scale ^ 2 ≠ 0 := by
      cases T.refl <;> simp [ne_of_gt T.scale_pos]
    exact ⟨by rw [hcr, mul_zero], mul_ne_zero hs hnc⟩
  point_image_perp T A B C D A1 B1 C1 D1 _ _ hA1B1 hC1D1 _ hA hB hC hD hp := by
    change A1 = T.apply A at hA; change B1 = T.apply B at hB; change C1 = T.apply C at hC; change D1 = T.apply D at hD
    have hAB : A ≠ B := fun h => hA1B1 (hA.trans (congrArg T.apply h |>.trans hB.symm))
    have hCD : C ≠ D := fun h => hC1D1 (hC.trans (congrArg T.apply h |>.trans hD.symm))
    change perpR2 (lineOfR2 A1 B1) (lineOfR2 C1 D1)
    rw [perpR2_lineOf_iff hA1B1 hC1D1, hA, hB, hC, hD, T.vdot_apply]
    rw [(perpR2_lineOf_iff hAB hCD).mp hp, mul_zero]
  point_line_distance_def P A B Q hcoll hp := by
    have hPQ : P ≠ Q := by intro h; subst h; change perpR2 (lineOfR2 P P) _ at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hAB : A ≠ B := by intro h; subst h; change perpR2 _ (lineOfR2 A A) at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    change ptLineDistR2 P (lineOfR2 A B) = distR2 P Q
    unfold ptLineDistR2 lineOfR2; rw [dif_neg hAB]; dsimp only
    set l := canonLineOf A B hAB
    have hQ : evalLine l Q = 0 := (evalLine_canonLineOf_eq_zero_iff hAB).mpr hcoll
    have hperp_c : (Q.1 - P.1) * l.ny - (Q.2 - P.2) * l.nx = 0 := by
      have hp' : perpR2 (lineOfR2 P Q) (some l) := by
        change perpR2 (lineOfR2 P Q) (lineOfR2 A B) at hp
        unfold lineOfR2 at hp; rw [dif_neg hAB] at hp; exact hp
      exact (perpR2_lineOf_canon_iff hPQ l).mp hp'
    have hsq : |evalLine l P| ^ 2 = (distR2 P Q) ^ 2 := by
      rw [sq_abs, distR2_sq]
      unfold evalLine at hQ ⊢
      have hu := l.unit
      have hdiff : l.nx * P.1 + l.ny * P.2 - l.c = l.nx * (P.1 - Q.1) + l.ny * (P.2 - Q.2) := by linarith
      rw [hdiff]
      linear_combination ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) * hu - ((Q.1 - P.1) * l.ny - (Q.2 - P.2) * l.nx) * hperp_c
    nlinarith [abs_nonneg (evalLine l P), distR2_nonneg P Q]
  positive_length_distinct X Y hgt heq := by
    subst heq; change distR2 X X > 0 at hgt; rw [distR2_self] at hgt; linarith
  radius_homothety_center_fixed H O A B O2 hH hO := by
    change O2 = H.apply O at hO; change O2 = O; rw [hO, hH.2.2.2.1]
  radius_homothety_preserves_radius H O A B A2 hH hA := by
    change A2 = H.apply A at hA; change distR2 A2 O = distR2 B O; rw [hA]; exact hH.2.2.2.2
  rectangle_def _ _ _ _ _ _ h := h
  rectangle_def_c1 _ _ _ _ h := h.1
  rectangle_def_c2 _ _ _ _ _ _ h := h.2
  rhombus_def _ _ _ _ h := h
  sameCircle_centers_equal W1 W2 O1 O2 hW h1 h2 := by
    change W1 = W2 at hW; change O1 = W1.center at h1; change O2 = W2.center at h2
    change O1 = O2; rw [h1, h2, hW]
  sameCircle_from_common_center_point O A W1 W2 h1 h2 hA1 hA2 := by
    change O = W1.center at h1; change O = W2.center at h2
    change distR2 A W1.center = W1.radius at hA1; change distR2 A W2.center = W2.radius at hA2
    change W1 = W2
    exact CircleR2.ext (h1.symm.trans h2) (by rw [← hA1, ← hA2, ← h1, ← h2])
  sameCircle_from_equal_center_radii O A B W1 W2 h1 h2 hA hB hc := by
    change O = W1.center at h1; change O = W2.center at h2
    change distR2 A W1.center = W1.radius at hA; change distR2 B W2.center = W2.radius at hB
    change distR2 A O = distR2 B O at hc
    change W1 = W2
    exact CircleR2.ext (h1.symm.trans h2) (by rw [← hA, ← hB, ← h1, ← h2, hc])
  sameCircle_onCircle_transfer W1 W2 X hW hX := by
    change W1 = W2 at hW; rw [← hW]; exact hX
  same_point_collinear O P M heq := by
    subst heq; change collR2 O O M; unfold collR2 vcross vsub; dsimp only; ring
  same_point_zero_length X Y heq := by subst heq; exact distR2_self X
  same_side_ccw X Y Z W hss hccw := by
    change 0 < vcross (vsub Y X) (vsub Z X) at hccw
    have hXY : X ≠ Y := fun h => by subst h; unfold vcross vsub at hccw; dsimp only at hccw; linarith
    change sameSideR2 Z W (lineOfR2 X Y) at hss
    rw [sameSideR2_lineOf_iff hXY] at hss
    change 0 < vcross (vsub Y X) (vsub W X)
    nlinarith only [hss, hccw]
  same_side_interior_def A B C D E F h hncA hncD := by
    have hb : ssIntBase A B C D E F (lineOfR2 B E) := by
      rcases h with h1 | h2 | h3 | h4
      · exact h1
      · exact False.elim (hncA (collR2_swap_12 (collR2_swap_23 h2.2.2.2.1)))
      · exact False.elim (hncD (collR2_swap_12 (collR2_swap_23 h3.2.2.2.2.1)))
      · exact False.elim (hncA (collR2_swap_12 (collR2_swap_23 h4.2.2.2.1)))
    rcases hb with ⟨_, _, _, hcC, hcF, hss, hnbC, hBC, hnbF, hEF⟩
    exact ⟨hcC, hcF, hss, hnbC, distR2_pos_of_ne hBC, hnbF, distR2_pos_of_ne hEF⟩
  same_side_interior_from_position A B C D E F _ _ hcC hcF hss hnbC hBC hnbF hEF := by
    have hBE : B ≠ E := by
      intro h; subst h; change sameSideR2 A D (lineOfR2 B B) at hss; unfold lineOfR2 sameSideR2 at hss; simp at hss
    change sameSideR2 A D (lineOfR2 B E) at hss
    have hss' := (sameSideR2_lineOf_iff hBE).mp hss
    have hncA : ncollR2 A B E := fun hc => by
      have : vcross (vsub E B) (vsub A B) = 0 := by unfold collR2 vcross vsub at hc; unfold vcross vsub; dsimp only at hc ⊢; linarith
      rw [this, zero_mul] at hss'; linarith
    have hncD : ncollR2 D B E := fun hc => by
      have : vcross (vsub E B) (vsub D B) = 0 := by unfold collR2 vcross vsub at hc; unfold vcross vsub; dsimp only at hc ⊢; linarith
      rw [this, mul_zero] at hss'; linarith
    exact Or.inl ⟨rfl, hncA, hncD, hcC, hcF, hss, hnbC,
      fun h => by subst h; change distR2 B B > 0 at hBC; rw [distR2_self] at hBC; linarith,
      hnbF,
      fun h => by subst h; change distR2 E E > 0 at hEF; rw [distR2_self] at hEF; linarith⟩
  same_side_line_extend X Y P Q R hss hcoll hPR := by
    have hPQ : P ≠ Q := by
      intro h; subst h; change sameSideR2 X Y (lineOfR2 P P) at hss; unfold lineOfR2 sameSideR2 at hss; simp at hss
    have hPR_ne : P ≠ R := fun h => by subst h; change distR2 P P > 0 at hPR; rw [distR2_self] at hPR; linarith
    have hEq := lineOfR2_eq_of_coll hPQ hPR_ne (by unfold collR2 vcross vsub; dsimp only; ring) hcoll
    change sameSideR2 X Y (lineOfR2 P Q) at hss
    change sameSideR2 X Y (lineOfR2 P R)
    rwa [← hEq]
  same_side_noncollinear A B C D hss := by
    have hAB : A ≠ B := by
      intro h; subst h; change sameSideR2 C D (lineOfR2 A A) at hss; unfold lineOfR2 sameSideR2 at hss; simp at hss
    change sameSideR2 C D (lineOfR2 A B) at hss
    rw [sameSideR2_lineOf_iff hAB] at hss
    exact ⟨fun hc => by rw [hc, zero_mul] at hss; linarith,
           fun hc => by rw [hc, mul_zero] at hss; linarith⟩
  segment_ratio_point_unique A C X Y hX hY hr := by
    rcases hX with ⟨t1, ht10, ht11, hXeq, hAC⟩
    rcases hY with ⟨t2, ht20, ht21, hYeq, _⟩
    have hAX : distR2 A X = t1 * distR2 A C := by
      have hsub : vsub A X = vsmul t1 (vsub A C) := by rw [hXeq]; unfold vsub vsmul; apply Prod.ext <;> dsimp only <;> ring
      unfold distR2; rw [hsub, vnorm_smul, abs_of_pos ht10]
    have hCX : distR2 C X = (1 - t1) * distR2 A C := by
      have hsub : vsub C X = vsmul (1 - t1) (vsub C A) := by rw [hXeq]; unfold vsub vsmul; apply Prod.ext <;> dsimp only <;> ring
      change vnorm (vsub C X) = (1 - t1) * distR2 A C
      rw [hsub, vnorm_smul, abs_of_pos (by linarith)]; change (1 - t1) * distR2 C A = _; rw [distR2_comm]
    have hAY : distR2 A Y = t2 * distR2 A C := by
      have hsub : vsub A Y = vsmul t2 (vsub A C) := by rw [hYeq]; unfold vsub vsmul; apply Prod.ext <;> dsimp only <;> ring
      unfold distR2; rw [hsub, vnorm_smul, abs_of_pos ht20]
    have hCY : distR2 C Y = (1 - t2) * distR2 A C := by
      have hsub : vsub C Y = vsmul (1 - t2) (vsub C A) := by rw [hYeq]; unfold vsub vsmul; apply Prod.ext <;> dsimp only <;> ring
      change vnorm (vsub C Y) = (1 - t2) * distR2 A C
      rw [hsub, vnorm_smul, abs_of_pos (by linarith)]; change (1 - t2) * distR2 C A = _; rw [distR2_comm]
    unfold GeoLib.eqratio at hr
    change distR2 A X * distR2 C Y = distR2 C X * distR2 A Y at hr
    rw [hAX, hCX, hAY, hCY] at hr
    have hsq : 0 < (distR2 A C) ^ 2 := sq_pos_of_pos (distR2_pos_of_ne hAC)
    have ht : t1 = t2 := by nlinarith only [hr, hsq]
    change X = Y; rw [hXeq, hYeq, ht]
  segment_sum_split A D B h := by
    change distR2 A D + distR2 D B = distR2 A B
    rcases h with ⟨t, ht0, ht1, hD, _⟩ | rfl | rfl
    · have h1 : distR2 A D = t * distR2 A B := by
        have hsub : vsub A D = vsmul t (vsub A B) := by rw [hD]; unfold vsub vsmul; apply Prod.ext <;> dsimp only <;> ring
        unfold distR2; rw [hsub, vnorm_smul, abs_of_pos ht0]
      have h2 : distR2 D B = (1 - t) * distR2 A B := by
        have hsub : vsub D B = vsmul (1 - t) (vsub A B) := by rw [hD]; unfold vsub vsmul; apply Prod.ext <;> dsimp only <;> ring
        unfold distR2; rw [hsub, vnorm_smul, abs_of_pos (by linarith)]
      rw [h1, h2]; ring
    · rw [distR2_self, zero_add]
    · rw [distR2_self, add_zero]
  similar_circle_compose _ _ _ _ _ _ _ := trivial
  similar_triangle_property_angle_equal A B C D E F hAB hAC hBC hDE hDF hEF h := by
    rcases h with ⟨_, _, k, hk, h1, h2, h3⟩
    have hmk : ∀ {X Y Z X' Y' Z' : R2},
        X ≠ Y → Y ≠ Z → X' ≠ Y' → Y' ≠ Z' →
        distR2 X' Y' = k * distR2 X Y → distR2 Y' Z' = k * distR2 Y Z → distR2 X' Z' = k * distR2 X Z →
        GeoLib.eqangle X Y Z X' Y' Z' := by
      intro X Y Z X' Y' Z' hXY hYZ hX'Y' hY'Z' s1 s2 s3
      refine ⟨hXY, hYZ, hX'Y', hY'Z', ?_⟩
      change angMeasureR2 X Y Z = angMeasureR2 X' Y' Z'
      rw [angMeasureR2_eq_iff_cos_eq hXY (Ne.symm hYZ) hX'Y' (Ne.symm hY'Z')]
      have lc1 := law_of_cosines_R2 hXY (Ne.symm hYZ)
      have lc2 := law_of_cosines_R2 hX'Y' (Ne.symm hY'Z')
      rw [cosDeg_angMeasureR2 hXY (Ne.symm hYZ)] at lc1
      rw [cosDeg_angMeasureR2 hX'Y' (Ne.symm hY'Z')] at lc2
      rw [distR2_comm Z Y] at lc1; rw [distR2_comm Z' Y'] at lc2
      rw [s1, s2, s3] at lc2
      have hden : 2 * k ^ 2 * distR2 X Y * distR2 Y Z ≠ 0 := by
        have := distR2_pos_of_ne hXY; have := distR2_pos_of_ne hYZ; positivity
      exact mul_left_cancel₀ hden (by linear_combination k ^ 2 * lc1 - lc2)
    exact ⟨hmk (Ne.symm hAB) hAC (Ne.symm hDE) hDF (by rw [distR2_comm E D, distR2_comm B A]; exact h1) h3 h2,
           hmk hAB hBC hDE hEF h1 h2 h3,
           hmk hAC (Ne.symm hBC) hDF (Ne.symm hEF) h3 (by rw [distR2_comm F E, distR2_comm C B]; exact h2) h1⟩
  similar_triangle_property_angle_equal_c1 A B C D E F hAB hAC hDE hDF h := by
    rcases h with ⟨_, _, k, hk, h1, h2, h3⟩
    refine ⟨Ne.symm hAB, hAC, Ne.symm hDE, hDF, ?_⟩
    change angMeasureR2 B A C = angMeasureR2 E D F
    rw [angMeasureR2_eq_iff_cos_eq (Ne.symm hAB) (Ne.symm hAC) (Ne.symm hDE) (Ne.symm hDF)]
    have lc1 := law_of_cosines_R2 (Ne.symm hAB) (Ne.symm hAC)
    have lc2 := law_of_cosines_R2 (Ne.symm hDE) (Ne.symm hDF)
    rw [cosDeg_angMeasureR2 (Ne.symm hAB) (Ne.symm hAC)] at lc1
    rw [cosDeg_angMeasureR2 (Ne.symm hDE) (Ne.symm hDF)] at lc2
    rw [distR2_comm B A, distR2_comm C A] at lc1; rw [distR2_comm E D, distR2_comm F D] at lc2
    rw [h1, h2, h3] at lc2
    have hden : 2 * k ^ 2 * distR2 A B * distR2 A C ≠ 0 := by
      have := distR2_pos_of_ne hAB; have := distR2_pos_of_ne hAC; positivity
    exact mul_left_cancel₀ hden (by linear_combination k ^ 2 * lc1 - lc2)
  similar_triangle_property_angle_equal_c2 A B C D E F hAB hBC hDE hEF h := by
    rcases h with ⟨_, _, k, hk, h1, h2, h3⟩
    refine ⟨hAB, hBC, hDE, hEF, ?_⟩
    change angMeasureR2 A B C = angMeasureR2 D E F
    rw [angMeasureR2_eq_iff_cos_eq hAB (Ne.symm hBC) hDE (Ne.symm hEF)]
    have lc1 := law_of_cosines_R2 hAB (Ne.symm hBC)
    have lc2 := law_of_cosines_R2 hDE (Ne.symm hEF)
    rw [cosDeg_angMeasureR2 hAB (Ne.symm hBC)] at lc1
    rw [cosDeg_angMeasureR2 hDE (Ne.symm hEF)] at lc2
    rw [distR2_comm C B] at lc1; rw [distR2_comm F E] at lc2
    rw [h1, h2, h3] at lc2
    have hden : 2 * k ^ 2 * distR2 A B * distR2 B C ≠ 0 := by
      have := distR2_pos_of_ne hAB; have := distR2_pos_of_ne hBC; positivity
    exact mul_left_cancel₀ hden (by linear_combination k ^ 2 * lc1 - lc2)
  similar_triangle_property_angle_equal_c3 A B C D E F hAC hBC hDF hEF h := by
    rcases h with ⟨_, _, k, hk, h1, h2, h3⟩
    refine ⟨hAC, Ne.symm hBC, hDF, Ne.symm hEF, ?_⟩
    change angMeasureR2 A C B = angMeasureR2 D F E
    rw [angMeasureR2_eq_iff_cos_eq hAC hBC hDF hEF]
    have lc1 := law_of_cosines_R2 hAC hBC
    have lc2 := law_of_cosines_R2 hDF hEF
    rw [cosDeg_angMeasureR2 hAC hBC] at lc1
    rw [cosDeg_angMeasureR2 hDF hEF] at lc2
    rw [h1, h2, h3] at lc2
    have hden : 2 * k ^ 2 * distR2 A C * distR2 B C ≠ 0 := by
      have := distR2_pos_of_ne hAC; have := distR2_pos_of_ne hBC; positivity
    exact mul_left_cancel₀ hden (by linear_combination k ^ 2 * lc1 - lc2)
  similar_triangle_property_ratio A B C D E F h := by
    rcases h with ⟨_, _, k, _, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold GeoLib.eqratio; change distR2 A B * distR2 E F = distR2 D E * distR2 B C; rw [h1, h2]; ring
    · unfold GeoLib.eqratio; change distR2 B C * distR2 D F = distR2 E F * distR2 A C; rw [h2, h3]; ring
    · unfold GeoLib.eqratio; change distR2 A C * distR2 D E = distR2 D F * distR2 A B; rw [h1, h3]; ring
  simtri_noncollinear _ _ _ _ _ _ h := ⟨h.1, h.2.1⟩
  square_def _ _ _ _ _ _ h := ⟨h.1.1, h.1.2, h.2⟩
  square_def_c1 _ _ _ _ h := h.1.1
  square_def_c2 _ _ _ _ _ _ h := h.1.2
  square_def_c3 _ _ _ _ h := h.2
  square_property_side_cong A B C D h := by
    rcases h with ⟨⟨⟨_, hx, hy⟩, _⟩, hcong⟩
    have hD1 : D.1 = A.1 + C.1 - B.1 := by linarith
    have hD2 : D.2 = A.2 + C.2 - B.2 := by linarith
    have hCD : distR2 C D = distR2 A B := by
      unfold distR2 vnorm normSq vsub; dsimp only; rw [hD1, hD2]; congr 1; ring
    have hAD : distR2 A D = distR2 B C := by
      unfold distR2 vnorm normSq vsub; dsimp only; rw [hD1, hD2]; congr 1; ring
    exact ⟨hcong, hcong.symm.trans hCD.symm, hCD.trans (hcong.trans hAD.symm), hAD.trans hcong.symm⟩
  straight_angle_between _ _ _ hb := straight_angle_between_R2 hb
  tangent_def _ _ _ h := h.1
  tangent_judgment_perp_radius L W T O hT hO hTL hp := by
    change O = W.center at hO; subst hO; exact ⟨hT, hTL, hp⟩
  tangent_property_perp_radius L W T O _ htan hO := by
    change O = W.center at hO; subst hO; exact htan.2.2
  trig_eqangle_def _ _ _ _ _ _ h := ⟨congrArg GeoLib.sinDeg h.2.2.2.2, congrArg GeoLib.cosDeg h.2.2.2.2⟩
  trig_right_angle_def A B C hp := by
    have hAB : A ≠ B := by intro h; subst h; change perpR2 (lineOfR2 A A) _ at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hBC : B ≠ C := by intro h; subst h; change perpR2 _ (lineOfR2 B B) at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hdot := (perpR2_lineOf_iff hAB hBC).mp hp
    have h90 : angMeasureR2 A B C = 90 :=
      (angMeasureR2_eq_90_iff A B C).mpr ⟨hAB, Ne.symm hBC, by unfold vdot vsub at hdot ⊢; dsimp only at hdot ⊢; linarith⟩
    change GeoLib.cosDeg (angMeasureR2 A B C) = 0 ∧ GeoLib.sinDeg (angMeasureR2 A B C) = 1
    rw [h90]; unfold GeoLib.cosDeg GeoLib.sinDeg GeoLib.degToRad
    have harg : (90 : ℝ) * Real.pi / 180 = Real.pi / 2 := by ring
    rw [harg, Real.cos_pi_div_two, Real.sin_pi_div_two]; exact ⟨rfl, rfl⟩
  trig_right_triangle_def A B C hAC hp := by
    have hAB : A ≠ B := by intro h; subst h; change perpR2 (lineOfR2 A A) _ at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hBC : B ≠ C := by intro h; subst h; change perpR2 _ (lineOfR2 B B) at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hdot := (perpR2_lineOf_iff hAB hBC).mp hp
    exact trig_right_triangle_R2 hAC hAB hBC (by unfold vdot vsub at hdot ⊢; dsimp only at hdot ⊢; linarith)
  trig_right_triangle_def_c1 A B C hAC hp := by
    have hAB : A ≠ B := by intro h; subst h; change perpR2 (lineOfR2 A A) _ at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hBC : B ≠ C := by intro h; subst h; change perpR2 _ (lineOfR2 B B) at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hdot := (perpR2_lineOf_iff hAB hBC).mp hp
    exact (trig_right_triangle_R2 hAC hAB hBC (by unfold vdot vsub at hdot ⊢; dsimp only at hdot ⊢; linarith)).1
  trig_right_triangle_def_c2 A B C hAC hp := by
    have hAB : A ≠ B := by intro h; subst h; change perpR2 (lineOfR2 A A) _ at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hBC : B ≠ C := by intro h; subst h; change perpR2 _ (lineOfR2 B B) at hp; unfold lineOfR2 perpR2 at hp; simp at hp
    have hdot := (perpR2_lineOf_iff hAB hBC).mp hp
    exact (trig_right_triangle_R2 hAC hAB hBC (by unfold vdot vsub at hdot ⊢; dsimp only at hdot ⊢; linarith)).2
  trig_sin_nonzero_def A B C hnc := by
    have hAB := ncollR2_ne_12 hnc; have hCB := Ne.symm (ncollR2_ne_23 hnc)
    change GeoLib.sinDeg (angMeasureR2 A B C) ≠ 0
    rw [sinDeg_angMeasureR2 hAB hCB]
    apply ne_of_gt
    apply div_pos
    · rw [abs_pos]; intro h0; apply hnc; change collR2 A B C; unfold collR2 vcross vsub; unfold vcross vsub at h0; dsimp only at h0 ⊢; linarith
    · exact mul_pos (distR2_pos_of_ne hAB) (distR2_pos_of_ne hCB)
  trig_supplementary_def _ _ _ _ hAD hb := trig_supplementary_R2 hAD hb
  trig_supplementary_def_c1 _ _ _ _ hAD hb := (trig_supplementary_R2 hAD hb).1
  trig_supplementary_def_c2 _ _ _ _ hAD hb := (trig_supplementary_R2 hAD hb).2
  zero_angle_collinear A B C hc hnb h1 h2 :=
    zero_angle_collinear_R2 hc hnb
      (fun h => by change distR2 A B > 0 at h1; rw [h, distR2_self] at h1; linarith)
      (fun h => by change distR2 B C > 0 at h2; rw [h, distR2_self] at h2; linarith)

end GeoLib.Model.R2
