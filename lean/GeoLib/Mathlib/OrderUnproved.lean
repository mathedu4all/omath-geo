import GeoLib.Mathlib.CoreAxioms

/-!
# GeoLib.Mathlib.OrderUnproved — Order, Betweenness, `sameSide`, and `ts` Lemmas on `E2`

Proves the order, betweenness, midpoint, line-separation, and `sameSide` / `ts` fields of
`UnprovedStatements E2` with zero `sorry`s and zero custom `axiom`s.
-/

namespace GeoLib.Mathlib

open GeoLib.Model.R2

-- ── 1. Reusable `R2` helpers ──────────────────────────────────────────────────

lemma sameSideR2_lineOf_iff {A B P Q : R2} (hAB : A ≠ B) :
    sameSideR2 P Q (lineOfR2 A B) ↔
      0 < vcross (vsub B A) (vsub P A) * vcross (vsub B A) (vsub Q A) := by
  unfold sameSideR2 lineOfR2
  rw [dif_neg hAB]
  dsimp only
  rw [evalLine_canonLineOf_formula hAB, evalLine_canonLineOf_formula hAB]
  have hd : 0 < (distR2 A B) ^ 2 := sq_pos_of_pos (distR2_pos_of_ne hAB)
  split_ifs
  · have heq : 1 * (vcross (vsub B A) (vsub P A) / distR2 A B) *
        (1 * (vcross (vsub B A) (vsub Q A) / distR2 A B)) =
        (vcross (vsub B A) (vsub P A) * vcross (vsub B A) (vsub Q A)) / (distR2 A B) ^ 2 := by ring
    rw [heq, div_pos_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, h2⟩); exact h1; linarith
    · intro h1; exact Or.inl ⟨h1, hd⟩
  · have heq : -1 * (vcross (vsub B A) (vsub P A) / distR2 A B) *
        (-1 * (vcross (vsub B A) (vsub Q A) / distR2 A B)) =
        (vcross (vsub B A) (vsub P A) * vcross (vsub B A) (vsub Q A)) / (distR2 A B) ^ 2 := by ring
    rw [heq, div_pos_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, h2⟩); exact h1; linarith
    · intro h1; exact Or.inl ⟨h1, hd⟩

-- ── 2. Order & Betweenness ────────────────────────────────────────────────────

lemma u_between_endpoints_distinct (A M B : E2) (h : GeoLib.between A M B) :
    ¬ GeoLib.same_point A B :=
  GeoLib.Builtins.between_ne_13 h

lemma u_between_left_distinct (A M B : E2) (h : GeoLib.between A M B) :
    ¬ GeoLib.same_point A M :=
  GeoLib.Builtins.between_ne_12 h

lemma u_between_right_distinct (A M B : E2) (h : GeoLib.between A M B) :
    ¬ GeoLib.same_point M B :=
  GeoLib.Builtins.between_ne_23 h

lemma u_midpoint_between (M A B : E2) (h1 : GeoLib.midp M A B)
    (h2 : GeoLib.gt (GeoLib.EuclidGeom.segLen A B) 0) :
    GeoLib.between A M B := by
  have hAB : A ≠ B := GeoLib.Builtins.gt_segLen_zero_ne h2
  have hAB' : eucToR2 A ≠ eucToR2 B := fun he => hAB (eucToR2_injective he)
  change midpR2 (eucToR2 M) (eucToR2 A) (eucToR2 B) at h1
  unfold midpR2 midpt at h1
  change betweenR2 (eucToR2 A) (eucToR2 M) (eucToR2 B)
  refine ⟨(1 : ℝ) / 2, by norm_num, by norm_num, ?_, hAB'⟩
  have hx := congrArg Prod.fst h1
  have hy := congrArg Prod.snd h1
  ext <;> dsimp only <;> linarith

lemma u_midpoint_same_endpoint (M A : E2) (h : GeoLib.midp M A A) :
    GeoLib.same_point M A := by
  change midpR2 (eucToR2 M) (eucToR2 A) (eucToR2 A) at h
  unfold midpR2 midpt at h
  apply eucToR2_injective
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  ext <;> dsimp only at hx hy ⊢ <;> linarith

lemma u_line_separation_opposite_ray (B C E G : E2)
    (h1 : GeoLib.between E B G) (h2 : GeoLib.coll B E C)
    (h3 : ¬ GeoLib.between C B E) (h4 : GeoLib.gt (GeoLib.EuclidGeom.segLen B C) 0) :
    GeoLib.between G B C := by
  have hBE : B ≠ E := (GeoLib.Builtins.between_ne_12 h1).symm
  have hBC : B ≠ C := GeoLib.Builtins.gt_segLen_zero_ne h4
  have hBE' : eucToR2 B ≠ eucToR2 E := fun he => hBE (eucToR2_injective he)
  have hBC' : eucToR2 B ≠ eucToR2 C := fun he => hBC (eucToR2_injective he)
  have h_ebg : betweenR2 (eucToR2 E) (eucToR2 B) (eucToR2 G) := h1
  have h_coll : collR2 (eucToR2 B) (eucToR2 E) (eucToR2 C) := h2
  have h_nbet : ¬ betweenR2 (eucToR2 C) (eucToR2 B) (eucToR2 E) := h3
  obtain ⟨s, hs, hEC⟩ := same_dir_of_coll_ray hBE' hBC' h_coll h_nbet
  obtain ⟨t, ht0, ht1, hB, _⟩ := h_ebg
  change betweenR2 (eucToR2 G) (eucToR2 B) (eucToR2 C)
  have hGx : (eucToR2 B).1 = (eucToR2 E).1 + t * ((eucToR2 G).1 - (eucToR2 E).1) := congrArg Prod.fst hB
  have hGy : (eucToR2 B).2 = (eucToR2 E).2 + t * ((eucToR2 G).2 - (eucToR2 E).2) := congrArg Prod.snd hB
  have hCx : (eucToR2 C).1 - (eucToR2 B).1 = s * ((eucToR2 E).1 - (eucToR2 B).1) := by
    simpa [vsub, vsmul] using congrArg Prod.fst hEC
  have hCy : (eucToR2 C).2 - (eucToR2 B).2 = s * ((eucToR2 E).2 - (eucToR2 B).2) := by
    simpa [vsub, vsmul] using congrArg Prod.snd hEC
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have h_den : 0 < s * t + (1 - t) := by positivity
  refine ⟨(1 - t) / (s * t + (1 - t)), div_pos h1mt h_den, ?_, ?_, ?_⟩
  · rw [div_lt_one h_den]; nlinarith [hs, ht0]
  · ext
    · field_simp; nlinarith
    · field_simp; nlinarith
  · intro heq
    have hGCx : (eucToR2 G).1 = (eucToR2 C).1 := congrArg Prod.fst heq
    have hGCy : (eucToR2 G).2 = (eucToR2 C).2 := congrArg Prod.snd heq
    have hEx : (eucToR2 E).1 = (eucToR2 B).1 := by
      have hmul : (s * t + (1 - t)) * ((eucToR2 B).1 - (eucToR2 E).1) = 0 := by nlinarith
      linarith [(mul_eq_zero.mp hmul).resolve_left h_den.ne']
    have hEy : (eucToR2 E).2 = (eucToR2 B).2 := by
      have hmul : (s * t + (1 - t)) * ((eucToR2 B).2 - (eucToR2 E).2) = 0 := by nlinarith
      linarith [(mul_eq_zero.mp hmul).resolve_left h_den.ne']
    exact hBE' (Prod.ext hEx.symm hEy.symm)

lemma u_ray_shorter_between (A X Y : E2)
    (h1 : GeoLib.coll A X Y) (h2 : ¬ GeoLib.between X A Y)
    (h3 : GeoLib.gt (GeoLib.EuclidGeom.segLen A Y) (GeoLib.EuclidGeom.segLen A X))
    (h4 : GeoLib.gt (GeoLib.EuclidGeom.segLen A X) 0) :
    GeoLib.between A X Y := by
  have hAX : A ≠ X := GeoLib.Builtins.gt_segLen_zero_ne h4
  have hAY : A ≠ Y := by
    apply GeoLib.Builtins.gt_segLen_zero_ne
    have : (0 : ℝ) ≤ GeoLib.EuclidGeom.segLen A X := by
      change 0 ≤ distR2 (eucToR2 A) (eucToR2 X); exact distR2_nonneg _ _
    exact lt_trans h4 h3
  have hAX' : eucToR2 A ≠ eucToR2 X := fun he => hAX (eucToR2_injective he)
  have hAY' : eucToR2 A ≠ eucToR2 Y := fun he => hAY (eucToR2_injective he)
  have h1' : collR2 (eucToR2 A) (eucToR2 X) (eucToR2 Y) := h1
  obtain ⟨s, hs, hXY⟩ := same_dir_of_coll_ray hAX' hAY' h1' (fun h => h2 (GeoLib.Builtins.between_symm h))
  have hdist : distR2 (eucToR2 A) (eucToR2 X) < distR2 (eucToR2 A) (eucToR2 Y) := h3
  have hY_norm : distR2 (eucToR2 A) (eucToR2 Y) = s * distR2 (eucToR2 A) (eucToR2 X) := by
    rw [distR2_comm (eucToR2 A) (eucToR2 Y), distR2_comm (eucToR2 A) (eucToR2 X)]
    dsimp only [distR2]
    rw [hXY, vnorm_smul, abs_of_pos hs]
  have hs1 : 1 < s := by
    have hpx : 0 < distR2 (eucToR2 A) (eucToR2 X) := distR2_pos_of_ne hAX'
    nlinarith
  change betweenR2 (eucToR2 A) (eucToR2 X) (eucToR2 Y)
  refine ⟨1 / s, one_div_pos.mpr hs, (div_lt_one hs).mpr hs1, ?_, hAY'⟩
  have hXx : (eucToR2 Y).1 - (eucToR2 A).1 = s * ((eucToR2 X).1 - (eucToR2 A).1) := by
    simpa [vsub, vsmul] using congrArg Prod.fst hXY
  have hXy : (eucToR2 Y).2 - (eucToR2 A).2 = s * ((eucToR2 X).2 - (eucToR2 A).2) := by
    simpa [vsub, vsmul] using congrArg Prod.snd hXY
  ext
  · field_simp; linarith
  · field_simp; linarith

-- ── 3. `sameSide` / `ts` / Line-separation ────────────────────────────────────

lemma u_same_side_transitive (A P Q : E2) (L : GeoLib.EuclidGeom.Line E2)
    (h1 : GeoLib.sameSide A P L) (h2 : GeoLib.sameSide A Q L) :
    GeoLib.sameSide P Q L :=
  GeoLib.PrimitiveSymmetryAxioms.sameSide_trans (GeoLib.Builtins.sameSide_symm h1) h2

lemma u_same_side_opposite_side (A B C : E2) (L : GeoLib.EuclidGeom.Line E2)
    (h1 : GeoLib.sameSide A B L) (h2 : ¬ GeoLib.sameSide A C L) :
    ¬ GeoLib.sameSide B C L :=
  fun hBC => h2 (GeoLib.PrimitiveSymmetryAxioms.sameSide_trans h1 hBC)

lemma u_plane_separation_two_classes (A B C P Q : E2)
    (h1 : GeoLib.ncoll A P Q) (h2 : GeoLib.ncoll B P Q) (h3 : GeoLib.ncoll C P Q)
    (h4 : ¬ GeoLib.sameSide A B (GeoLib.EuclidGeom.lineOf P Q))
    (h5 : ¬ GeoLib.sameSide A C (GeoLib.EuclidGeom.lineOf P Q)) :
    GeoLib.sameSide B C (GeoLib.EuclidGeom.lineOf P Q) := by
  have hPQ : P ≠ Q := (GeoLib.Builtins.ncoll_ne_23 h1)
  have hPQ' : eucToR2 P ≠ eucToR2 Q := fun he => hPQ (eucToR2_injective he)
  rw [show GeoLib.sameSide B C (GeoLib.EuclidGeom.lineOf P Q) ↔
      0 < vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 B) (eucToR2 P)) *
          vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 C) (eucToR2 P))
      from sameSideR2_lineOf_iff hPQ']
  have ha0 : vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 A) (eucToR2 P)) ≠ 0 := by
    intro hc; apply h1
    change vcross (vsub (eucToR2 P) (eucToR2 A)) (vsub (eucToR2 Q) (eucToR2 A)) = 0
    unfold vcross vsub at hc ⊢; dsimp only at hc ⊢; linarith
  have hb0 : vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 B) (eucToR2 P)) ≠ 0 := by
    intro hc; apply h2
    change vcross (vsub (eucToR2 P) (eucToR2 B)) (vsub (eucToR2 Q) (eucToR2 B)) = 0
    unfold vcross vsub at hc ⊢; dsimp only at hc ⊢; linarith
  have hc0 : vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 C) (eucToR2 P)) ≠ 0 := by
    intro hc; apply h3
    change vcross (vsub (eucToR2 P) (eucToR2 C)) (vsub (eucToR2 Q) (eucToR2 C)) = 0
    unfold vcross vsub at hc ⊢; dsimp only at hc ⊢; linarith
  have hab : ¬ (0 < vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 A) (eucToR2 P)) *
      vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 B) (eucToR2 P))) :=
    fun h => h4 ((sameSideR2_lineOf_iff hPQ').mpr h)
  have hac : ¬ (0 < vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 A) (eucToR2 P)) *
      vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 C) (eucToR2 P))) :=
    fun h => h5 ((sameSideR2_lineOf_iff hPQ').mpr h)
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos <;>
  rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos <;>
  rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos <;>
  nlinarith

lemma u_out_same_side (V W X Y : E2)
    (h1 : GeoLib.coll X V Y) (h2 : ¬ GeoLib.between X V Y)
    (h3 : GeoLib.gt (GeoLib.EuclidGeom.segLen V Y) 0) (h4 : GeoLib.ncoll V W X) :
    GeoLib.sameSide X Y (GeoLib.EuclidGeom.lineOf V W) := by
  have hVX : V ≠ X := GeoLib.Builtins.ncoll_ne_13 h4
  have hVY : V ≠ Y := GeoLib.Builtins.gt_segLen_zero_ne h3
  have hVW : V ≠ W := GeoLib.Builtins.ncoll_ne_12 h4
  have hVX' : eucToR2 V ≠ eucToR2 X := fun he => hVX (eucToR2_injective he)
  have hVY' : eucToR2 V ≠ eucToR2 Y := fun he => hVY (eucToR2_injective he)
  have hVW' : eucToR2 V ≠ eucToR2 W := fun he => hVW (eucToR2_injective he)
  have hcoll : collR2 (eucToR2 V) (eucToR2 X) (eucToR2 Y) := by
    change vcross (vsub (eucToR2 V) (eucToR2 X)) (vsub (eucToR2 Y) (eucToR2 X)) = 0 at h1
    change vcross (vsub (eucToR2 X) (eucToR2 V)) (vsub (eucToR2 Y) (eucToR2 V)) = 0
    unfold vcross vsub at h1 ⊢; dsimp only at h1 ⊢; linarith
  obtain ⟨s, hs, hXY⟩ := same_dir_of_coll_ray hVX' hVY' hcoll (fun h => h2 (GeoLib.Builtins.between_symm h))
  change sameSideR2 (eucToR2 X) (eucToR2 Y) (lineOfR2 (eucToR2 V) (eucToR2 W))
  rw [sameSideR2_lineOf_iff hVW']
  have hvc_eq : vcross (vsub (eucToR2 W) (eucToR2 V)) (vsub (eucToR2 Y) (eucToR2 V)) =
      s * vcross (vsub (eucToR2 W) (eucToR2 V)) (vsub (eucToR2 X) (eucToR2 V)) := by
    rw [hXY]; unfold vcross vsmul vsub; dsimp only; ring
  rw [hvc_eq]
  have hne0 : vcross (vsub (eucToR2 W) (eucToR2 V)) (vsub (eucToR2 X) (eucToR2 V)) ≠ 0 := by
    intro hc; apply h4; exact hc
  nlinarith [sq_pos_of_ne_zero hne0]

lemma u_para_strict_same_side (A B C D : E2)
    (h : GeoLib.para_strict (GeoLib.EuclidGeom.lineOf A B) (GeoLib.EuclidGeom.lineOf C D)) :
    GeoLib.sameSide C D (GeoLib.EuclidGeom.lineOf A B) := by
  have hAB : A ≠ B := GeoLib.Builtins.para_strict_ne_left h
  have hCD : C ≠ D := GeoLib.Builtins.para_strict_ne_right h
  have hAB' : eucToR2 A ≠ eucToR2 B := fun he => hAB (eucToR2_injective he)
  have hCD' : eucToR2 C ≠ eucToR2 D := fun he => hCD (eucToR2_injective he)
  obtain ⟨hdir, hnc⟩ := (paraStrictR2_lineOf_iff hAB' hCD').mp h
  change sameSideR2 (eucToR2 C) (eucToR2 D) (lineOfR2 (eucToR2 A) (eucToR2 B))
  rw [sameSideR2_lineOf_iff hAB']
  have hvc_eq : vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 D) (eucToR2 A)) =
      vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) := by
    unfold vcross vsub at hdir ⊢; dsimp only at hdir ⊢; linarith
  rw [hvc_eq]
  exact mul_self_pos.mpr hnc

lemma u_strict_opposite_to_ts (A B P Q : E2)
    (h1 : ¬ GeoLib.sameSide_inclusive P Q (GeoLib.EuclidGeom.lineOf A B))
    (_h2 : GeoLib.ncoll P A B) (_h3 : GeoLib.ncoll Q A B) :
    GeoLib.ts A B P Q := h1

lemma u_ts_to_strict_opposite (A B P Q : E2) (h : GeoLib.ts A B P Q) :
    ¬ GeoLib.sameSide_inclusive P Q (GeoLib.EuclidGeom.lineOf A B) := h

lemma u_ts_line_swap (A B P Q : E2) (h : GeoLib.ts A B P Q) :
    GeoLib.ts B A P Q := by
  change ¬ sameSideInclusiveR2 (eucToR2 P) (eucToR2 Q) (lineOfR2 (eucToR2 B) (eucToR2 A))
  rw [lineOfR2_comm]
  exact h

lemma u_ts_points_swap (A B P Q : E2) (h : GeoLib.ts A B P Q) :
    GeoLib.ts A B Q P := by
  intro hqp; apply h
  change sameSideInclusiveR2 (eucToR2 Q) (eucToR2 P) (lineOfR2 (eucToR2 A) (eucToR2 B)) at hqp
  change sameSideInclusiveR2 (eucToR2 P) (eucToR2 Q) (lineOfR2 (eucToR2 A) (eucToR2 B))
  cases hline : lineOfR2 (eucToR2 A) (eucToR2 B) with
  | none => simp [sameSideInclusiveR2]
  | some l =>
    rw [hline] at hqp
    unfold sameSideInclusiveR2 at hqp ⊢
    linarith

lemma u_ts_points_distinct (A B P Q : E2) (h : GeoLib.ts A B P Q) :
    ¬ GeoLib.same_point P Q := by
  rintro rfl
  apply h
  change sameSideInclusiveR2 (eucToR2 P) (eucToR2 P) (lineOfR2 (eucToR2 A) (eucToR2 B))
  cases lineOfR2 (eucToR2 A) (eucToR2 B) with
  | none => simp [sameSideInclusiveR2]
  | some l => unfold sameSideInclusiveR2; exact mul_self_nonneg _

lemma u_opposite_side_crossing_between (E G P Q X : E2)
    (h1 : ¬ GeoLib.sameSide_inclusive E G (GeoLib.EuclidGeom.lineOf P Q))
    (h2 : GeoLib.coll P Q X) (h3 : GeoLib.coll E G X) :
    GeoLib.between E X G := by
  have hPQ : P ≠ Q := by
    intro heq
    apply h1
    change sameSideInclusiveR2 (eucToR2 E) (eucToR2 G) (lineOfR2 (eucToR2 P) (eucToR2 Q))
    rw [show eucToR2 P = eucToR2 Q from congrArg eucToR2 heq]
    simp [lineOfR2, sameSideInclusiveR2]
  have hPQ' : eucToR2 P ≠ eucToR2 Q := fun he => hPQ (eucToR2_injective he)
  have h_opp : vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 E) (eucToR2 P)) *
      vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 G) (eucToR2 P)) < 0 := by
    by_contra hge; push_neg at hge
    exact h1 ((sameSideInclusiveR2_lineOf_iff hPQ').mpr hge)
  set cE := vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 E) (eucToR2 P))
  set cG := vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 G) (eucToR2 P))
  have hcE_ne : cE ≠ 0 := fun h0 => by rw [h0, zero_mul] at h_opp; exact lt_irrefl 0 h_opp
  have hcG_ne : cG ≠ 0 := fun h0 => by rw [h0, mul_zero] at h_opp; exact lt_irrefl 0 h_opp
  have hEG' : eucToR2 E ≠ eucToR2 G := by
    intro hEG; dsimp only [cE, cG] at h_opp; rw [hEG] at h_opp
    exact absurd h_opp (not_lt_of_ge (mul_self_nonneg _))
  have h_cX : vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 X) (eucToR2 P)) = 0 := h2
  have h_EGX : vcross (vsub (eucToR2 G) (eucToR2 E)) (vsub (eucToR2 X) (eucToR2 E)) = 0 := h3
  have h_cX : vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 X) (eucToR2 P)) = 0 := h2
  have h_EGX : vcross (vsub (eucToR2 G) (eucToR2 E)) (vsub (eucToR2 X) (eucToR2 E)) = 0 := h3
  have h_cross_diff : vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 G) (eucToR2 E)) = cG - cE := by
    simp only [cG, cE, vcross, vsub]; ring
  have h_cross_X : vcross (vsub (eucToR2 Q) (eucToR2 P)) (vsub (eucToR2 X) (eucToR2 E)) = -cE := by
    have := h_cX
    simp only [cE, vcross, vsub] at this ⊢; linarith
  have h1x : (cE - cG) * ((eucToR2 X).1 - (eucToR2 E).1) = cE * ((eucToR2 G).1 - (eucToR2 E).1) := by
    have ha := h_EGX; have hb := h_cross_X; have hc := h_cross_diff
    simp only [vcross, vsub] at ha hb hc
    linear_combination -((eucToR2 G).1 - (eucToR2 E).1) * hb +
      ((eucToR2 X).1 - (eucToR2 E).1) * hc + ((eucToR2 Q).1 - (eucToR2 P).1) * ha
  have h1y : (cE - cG) * ((eucToR2 X).2 - (eucToR2 E).2) = cE * ((eucToR2 G).2 - (eucToR2 E).2) := by
    have ha := h_EGX; have hb := h_cross_X; have hc := h_cross_diff
    simp only [vcross, vsub] at ha hb hc
    linear_combination -((eucToR2 G).2 - (eucToR2 E).2) * hb +
      ((eucToR2 X).2 - (eucToR2 E).2) * hc + ((eucToR2 Q).2 - (eucToR2 P).2) * ha
  have hden_ne : cE - cG ≠ 0 := by
    rcases lt_or_gt_of_ne hcE_ne with hE | hE <;>
    rcases lt_or_gt_of_ne hcG_ne with hG | hG <;>
    nlinarith
  have ht0 : 0 < cE / (cE - cG) := by
    rcases lt_or_gt_of_ne hcE_ne with hE | hE <;>
    rcases lt_or_gt_of_ne hcG_ne with hG | hG
    · exfalso; nlinarith
    · exact div_pos_of_neg_of_neg hE (by linarith)
    · exact div_pos hE (by linarith)
    · exfalso; nlinarith
  have ht1 : cE / (cE - cG) < 1 := by
    rcases lt_or_gt_of_ne hcE_ne with hE | hE <;>
    rcases lt_or_gt_of_ne hcG_ne with hG | hG
    · exfalso; nlinarith
    · rw [div_lt_iff_of_neg (by linarith)]; linarith
    · rw [div_lt_one (by linarith)]; linarith
    · exfalso; nlinarith
  change betweenR2 (eucToR2 E) (eucToR2 X) (eucToR2 G)
  refine ⟨cE / (cE - cG), ht0, ht1, ?_, hEG'⟩
  ext
  · dsimp only; field_simp; linarith
  · dsimp only; field_simp; linarith

lemma u_segment_crosses_line_opposite_side (A B C E : E2)
    (h1 : GeoLib.between A B C) (h2 : GeoLib.ncoll A B E) :
    ¬ GeoLib.sameSide A C (GeoLib.EuclidGeom.lineOf B E) := by
  have hBE : B ≠ E := GeoLib.Builtins.ncoll_ne_23 h2
  have hBE' : eucToR2 B ≠ eucToR2 E := fun he => hBE (eucToR2_injective he)
  obtain ⟨t, ht0, ht1, hB, _⟩ := h1
  change ¬ sameSideR2 (eucToR2 A) (eucToR2 C) (lineOfR2 (eucToR2 B) (eucToR2 E))
  rw [sameSideR2_lineOf_iff hBE']
  have hBx : (eucToR2 B).1 = (eucToR2 A).1 + t * ((eucToR2 C).1 - (eucToR2 A).1) := congrArg Prod.fst hB
  have hBy : (eucToR2 B).2 = (eucToR2 A).2 + t * ((eucToR2 C).2 - (eucToR2 A).2) := congrArg Prod.snd hB
  have h_rel : t * vcross (vsub (eucToR2 E) (eucToR2 B)) (vsub (eucToR2 C) (eucToR2 B)) =
      -(1 - t) * vcross (vsub (eucToR2 E) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B)) := by
    unfold vcross vsub; dsimp only
    linear_combination ((eucToR2 E).2 - (eucToR2 B).2) * hBx - ((eucToR2 E).1 - (eucToR2 B).1) * hBy
  have hcA_ne : vcross (vsub (eucToR2 E) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B)) ≠ 0 := by
    intro hc; apply h2
    change vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 E) (eucToR2 A)) = 0
    unfold vcross vsub at hc ⊢; dsimp only at hc ⊢; linarith
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have hprod : t * (vcross (vsub (eucToR2 E) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B)) *
      vcross (vsub (eucToR2 E) (eucToR2 B)) (vsub (eucToR2 C) (eucToR2 B))) =
      -(1 - t) * (vcross (vsub (eucToR2 E) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B))) ^ 2 := by
    linear_combination vcross (vsub (eucToR2 E) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B)) * h_rel
  have hneg : -(1 - t) * (vcross (vsub (eucToR2 E) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B))) ^ 2 < 0 := by
    have := sq_pos_of_ne_zero hcA_ne
    nlinarith
  intro hpos
  have : 0 < t * (vcross (vsub (eucToR2 E) (eucToR2 B)) (vsub (eucToR2 A) (eucToR2 B)) *
      vcross (vsub (eucToR2 E) (eucToR2 B)) (vsub (eucToR2 C) (eucToR2 B))) := mul_pos ht0 hpos
  linarith

lemma u_perpendicular_crossing_strict_opposite (A B C D M : E2)
    (h1 : GeoLib.between A M B) (h2 : GeoLib.between C M D)
    (h3 : GeoLib.perp (GeoLib.EuclidGeom.lineOf A B) (GeoLib.EuclidGeom.lineOf C D)) :
    (¬ GeoLib.sameSide_inclusive A B (GeoLib.EuclidGeom.lineOf C D)) ∧
    (¬ GeoLib.sameSide_inclusive C D (GeoLib.EuclidGeom.lineOf A B)) := by
  have hAB : A ≠ B := GeoLib.Builtins.between_ne_13 h1
  have hCD : C ≠ D := GeoLib.Builtins.between_ne_13 h2
  have hAB' : eucToR2 A ≠ eucToR2 B := fun he => hAB (eucToR2_injective he)
  have hCD' : eucToR2 C ≠ eucToR2 D := fun he => hCD (eucToR2_injective he)
  have h_vdot : vdot (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 D) (eucToR2 C)) = 0 := by
    have hAB_c : GeoLib.perp (GeoLib.EuclidGeom.lineOf A B) (GeoLib.EuclidGeom.lineOf C D) := h3
    change perpR2 (lineOfR2 (eucToR2 A) (eucToR2 B)) (lineOfR2 (eucToR2 C) (eucToR2 D)) at hAB_c
    unfold perpR2 lineOfR2 at hAB_c
    rw [dif_neg hAB', dif_neg hCD'] at hAB_c
    dsimp only at hAB_c
    -- Use canonLineOf unit normal perpendicular to direction
    have hL1 : (canonLineOf (eucToR2 A) (eucToR2 B) hAB').nx * ((eucToR2 B).1 - (eucToR2 A).1) +
        (canonLineOf (eucToR2 A) (eucToR2 B) hAB').ny * ((eucToR2 B).2 - (eucToR2 A).2) = 0 := by
      have ha := evalLine_canonLineOf_left hAB'
      have hb := evalLine_canonLineOf_right hAB'
      unfold evalLine at ha hb; linarith
    have hL2 : (canonLineOf (eucToR2 C) (eucToR2 D) hCD').nx * ((eucToR2 D).1 - (eucToR2 C).1) +
        (canonLineOf (eucToR2 C) (eucToR2 D) hCD').ny * ((eucToR2 D).2 - (eucToR2 C).2) = 0 := by
      have hc := evalLine_canonLineOf_left hCD'
      have hd := evalLine_canonLineOf_right hCD'
      unfold evalLine at hc hd; linarith
    have hu1 := (canonLineOf (eucToR2 A) (eucToR2 B) hAB').unit
    have hu2 := (canonLineOf (eucToR2 C) (eucToR2 D) hCD').unit
    have h0 : (canonLineOf (eucToR2 A) (eucToR2 B) hAB').nx ≠ 0 ∨
        (canonLineOf (eucToR2 A) (eucToR2 B) hAB').ny ≠ 0 := by
      by_contra hc; push_neg at hc; rw [hc.1, hc.2] at hu1; norm_num at hu1
    have h1' : (canonLineOf (eucToR2 C) (eucToR2 D) hCD').nx ≠ 0 ∨
        (canonLineOf (eucToR2 C) (eucToR2 D) hCD').ny ≠ 0 := by
      by_contra hc; push_neg at hc; rw [hc.1, hc.2] at hu2; norm_num at hu2
    unfold vdot vsub; dsimp only
    rcases h0 with hx1 | hy1 <;> rcases h1' with hx2 | hy2
    · have : (canonLineOf (eucToR2 A) (eucToR2 B) hAB').nx *
          (canonLineOf (eucToR2 C) (eucToR2 D) hCD').nx *
          (((eucToR2 B).1 - (eucToR2 A).1) * ((eucToR2 D).1 - (eucToR2 C).1) +
           ((eucToR2 B).2 - (eucToR2 A).2) * ((eucToR2 D).2 - (eucToR2 C).2)) = 0 := by
        linear_combination (canonLineOf (eucToR2 C) (eucToR2 D) hCD').nx * ((eucToR2 D).1 - (eucToR2 C).1) * hL1 -
          (canonLineOf (eucToR2 A) (eucToR2 B) hAB').ny * ((eucToR2 B).2 - (eucToR2 A).2) * hL2 +
          ((eucToR2 B).2 - (eucToR2 A).2) * ((eucToR2 D).2 - (eucToR2 C).2) * hAB_c
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hx1 hx2)
    · have : (canonLineOf (eucToR2 A) (eucToR2 B) hAB').nx *
          (canonLineOf (eucToR2 C) (eucToR2 D) hCD').ny *
          (((eucToR2 B).1 - (eucToR2 A).1) * ((eucToR2 D).1 - (eucToR2 C).1) +
           ((eucToR2 B).2 - (eucToR2 A).2) * ((eucToR2 D).2 - (eucToR2 C).2)) = 0 := by
        linear_combination (canonLineOf (eucToR2 C) (eucToR2 D) hCD').ny * ((eucToR2 D).1 - (eucToR2 C).1) * hL1 -
          ((eucToR2 B).2 - (eucToR2 A).2) * ((eucToR2 D).1 - (eucToR2 C).1) * hAB_c +
          (canonLineOf (eucToR2 A) (eucToR2 B) hAB').nx * ((eucToR2 B).2 - (eucToR2 A).2) * hL2
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hx1 hy2)
    · have : (canonLineOf (eucToR2 A) (eucToR2 B) hAB').ny *
          (canonLineOf (eucToR2 C) (eucToR2 D) hCD').nx *
          (((eucToR2 B).1 - (eucToR2 A).1) * ((eucToR2 D).1 - (eucToR2 C).1) +
           ((eucToR2 B).2 - (eucToR2 A).2) * ((eucToR2 D).2 - (eucToR2 C).2)) = 0 := by
        linear_combination (canonLineOf (eucToR2 C) (eucToR2 D) hCD').nx * ((eucToR2 D).2 - (eucToR2 C).2) * hL1 -
          ((eucToR2 B).1 - (eucToR2 A).1) * ((eucToR2 D).2 - (eucToR2 C).2) * hAB_c +
          (canonLineOf (eucToR2 A) (eucToR2 B) hAB').ny * ((eucToR2 B).1 - (eucToR2 A).1) * hL2
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hy1 hx2)
    · have : (canonLineOf (eucToR2 A) (eucToR2 B) hAB').ny *
          (canonLineOf (eucToR2 C) (eucToR2 D) hCD').ny *
          (((eucToR2 B).1 - (eucToR2 A).1) * ((eucToR2 D).1 - (eucToR2 C).1) +
           ((eucToR2 B).2 - (eucToR2 A).2) * ((eucToR2 D).2 - (eucToR2 C).2)) = 0 := by
        linear_combination (canonLineOf (eucToR2 C) (eucToR2 D) hCD').ny * ((eucToR2 D).2 - (eucToR2 C).2) * hL1 -
          (canonLineOf (eucToR2 A) (eucToR2 B) hAB').nx * ((eucToR2 B).1 - (eucToR2 A).1) * hL2 +
          ((eucToR2 B).1 - (eucToR2 A).1) * ((eucToR2 D).1 - (eucToR2 C).1) * hAB_c
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hy1 hy2)
  have hvc_ne : vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 D) (eucToR2 C)) ≠ 0 := by
    intro hc
    have hlag := lagrange_id (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 D) (eucToR2 C))
    rw [h_vdot, hc] at hlag
    have hp1 := normSq_pos_of_ne (vsub_ne_zero hAB'.symm)
    have hp2 := normSq_pos_of_ne (vsub_ne_zero hCD'.symm)
    nlinarith
  obtain ⟨t1, ht10, ht11, hM1, _⟩ := h1
  obtain ⟨t2, ht20, ht21, hM2, _⟩ := h2
  have hMx1 : (eucToR2 M).1 = (eucToR2 A).1 + t1 * ((eucToR2 B).1 - (eucToR2 A).1) := congrArg Prod.fst hM1
  have hMy1 : (eucToR2 M).2 = (eucToR2 A).2 + t1 * ((eucToR2 B).2 - (eucToR2 A).2) := congrArg Prod.snd hM1
  have hMx2 : (eucToR2 M).1 = (eucToR2 C).1 + t2 * ((eucToR2 D).1 - (eucToR2 C).1) := congrArg Prod.fst hM2
  have hMy2 : (eucToR2 M).2 = (eucToR2 C).2 + t2 * ((eucToR2 D).2 - (eucToR2 C).2) := congrArg Prod.snd hM2
  have h_nc : vcross (vsub (eucToR2 D) (eucToR2 C)) (vsub (eucToR2 A) (eucToR2 C)) ≠ 0 := by
    intro hc; apply hvc_ne; unfold vcross vsub at hc ⊢; dsimp only at hc ⊢
    have hmul : t1 * (((eucToR2 B).1 - (eucToR2 A).1) * ((eucToR2 D).2 - (eucToR2 C).2) -
        ((eucToR2 B).2 - (eucToR2 A).2) * ((eucToR2 D).1 - (eucToR2 C).1)) = 0 := by
      linear_combination ((eucToR2 D).2 - (eucToR2 C).2) * (hMx2 - hMx1) -
        ((eucToR2 D).1 - (eucToR2 C).1) * (hMy2 - hMy1) + hc
    exact (mul_eq_zero.mp hmul).resolve_left ht10.ne'
  have h_nc2 : vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) ≠ 0 := by
    intro hc; apply hvc_ne; unfold vcross vsub at hc ⊢; dsimp only at hc ⊢
    have hmul : t2 * (((eucToR2 B).1 - (eucToR2 A).1) * ((eucToR2 D).2 - (eucToR2 C).2) -
        ((eucToR2 B).2 - (eucToR2 A).2) * ((eucToR2 D).1 - (eucToR2 C).1)) = 0 := by
      linear_combination ((eucToR2 B).1 - (eucToR2 A).1) * (hMy1 - hMy2) -
        ((eucToR2 B).2 - (eucToR2 A).2) * (hMx1 - hMx2) - hc
    exact (mul_eq_zero.mp hmul).resolve_left ht20.ne'
  have h_rel1 : (1 - t1) * vcross (vsub (eucToR2 D) (eucToR2 C)) (vsub (eucToR2 A) (eucToR2 C)) =
      -t1 * vcross (vsub (eucToR2 D) (eucToR2 C)) (vsub (eucToR2 B) (eucToR2 C)) := by
    unfold vcross vsub
    linear_combination ((eucToR2 D).2 - (eucToR2 C).2) * (hMx1 - hMx2) -
      ((eucToR2 D).1 - (eucToR2 C).1) * (hMy1 - hMy2)
  have h_rel2 : (1 - t2) * vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) =
      -t2 * vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 D) (eucToR2 A)) := by
    unfold vcross vsub
    linear_combination ((eucToR2 B).2 - (eucToR2 A).2) * (hMx2 - hMx1) -
      ((eucToR2 B).1 - (eucToR2 A).1) * (hMy2 - hMy1)
  constructor
  · change ¬ sameSideInclusiveR2 (eucToR2 A) (eucToR2 B) (lineOfR2 (eucToR2 C) (eucToR2 D))
    rw [sameSideInclusiveR2_lineOf_iff hCD']
    push_neg
    have h1mt1 : 0 < 1 - t1 := sub_pos.mpr ht11
    have hsq := sq_pos_of_ne_zero h_nc
    have hneg : -(1 - t1) * (vcross (vsub (eucToR2 D) (eucToR2 C)) (vsub (eucToR2 A) (eucToR2 C))) ^ 2 < 0 := by nlinarith
    have hprod : t1 * (vcross (vsub (eucToR2 D) (eucToR2 C)) (vsub (eucToR2 A) (eucToR2 C)) *
        vcross (vsub (eucToR2 D) (eucToR2 C)) (vsub (eucToR2 B) (eucToR2 C))) =
        -(1 - t1) * (vcross (vsub (eucToR2 D) (eucToR2 C)) (vsub (eucToR2 A) (eucToR2 C))) ^ 2 := by
      linear_combination vcross (vsub (eucToR2 D) (eucToR2 C)) (vsub (eucToR2 A) (eucToR2 C)) * h_rel1
    nlinarith [ht10, hneg, hprod]
  · change ¬ sameSideInclusiveR2 (eucToR2 C) (eucToR2 D) (lineOfR2 (eucToR2 A) (eucToR2 B))
    rw [sameSideInclusiveR2_lineOf_iff hAB']
    push_neg
    have h1mt2 : 0 < 1 - t2 := sub_pos.mpr ht21
    have hsq := sq_pos_of_ne_zero h_nc2
    have hneg : -(1 - t2) * (vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A))) ^ 2 < 0 := by nlinarith
    have hprod : t2 * (vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) *
        vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 D) (eucToR2 A))) =
        -(1 - t2) * (vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A))) ^ 2 := by
      linear_combination vcross (vsub (eucToR2 B) (eucToR2 A)) (vsub (eucToR2 C) (eucToR2 A)) * h_rel2
    nlinarith [ht20, hneg, hprod]

end GeoLib.Mathlib
