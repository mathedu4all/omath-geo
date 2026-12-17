import GeoLib.Model.R2.Angles

/-!
# GeoLib.Model.R2.Primitives — `PrimitiveSymmetryAxioms (ℝ × ℝ)` & `ConstructionAxioms (ℝ × ℝ)`

Proves all 96 atomic symmetry/carrier/order axioms (`PrimitiveSymmetryAxioms`) and all 25
ruler-and-compass / transformation existence axioms (`ConstructionAxioms`) over `ℝ × ℝ`.
-/

namespace GeoLib.Model.R2

-- ── 1. Helper lemmas for lines, betweenness, rays, and half-planes ───────────

lemma perpR2_lineOf_iff {A B C D : R2} (hAB : A ≠ B) (hCD : C ≠ D) :
    perpR2 (lineOfR2 A B) (lineOfR2 C D) ↔ vdot (vsub B A) (vsub D C) = 0 := by
  unfold perpR2 lineOfR2
  rw [dif_neg hAB, dif_neg hCD]
  dsimp only
  set l1 := canonLineOf A B hAB
  set l2 := canonLineOf C D hCD
  have h1 : l1.nx * (B.1 - A.1) + l1.ny * (B.2 - A.2) = 0 := by
    have ha := evalLine_canonLineOf_left hAB
    have hb := evalLine_canonLineOf_right hAB
    unfold evalLine at ha hb; linear_combination hb - ha
  have h2 : l2.nx * (D.1 - C.1) + l2.ny * (D.2 - C.2) = 0 := by
    have hc := evalLine_canonLineOf_left hCD
    have hd := evalLine_canonLineOf_right hCD
    unfold evalLine at hc hd; linear_combination hd - hc
  -- Direct 2x2 determinant identity relating line normals to direction vectors
  have hBA_cross : (B.1 - A.1) * l1.ny - (B.2 - A.2) * l1.nx ≠ 0 := by
    intro h0
    have hsq : ((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2) * (l1.nx ^ 2 + l1.ny ^ 2) =
        (l1.nx * (B.1 - A.1) + l1.ny * (B.2 - A.2)) ^ 2 + ((B.1 - A.1) * l1.ny - (B.2 - A.2) * l1.nx) ^ 2 := by ring
    rw [l1.unit, h1, h0] at hsq
    have hp := normSq_pos_of_ne (vsub_ne_zero (Ne.symm hAB))
    unfold normSq vsub at hp; dsimp only at hp; linarith
  have hDC_cross : (D.1 - C.1) * l2.ny - (D.2 - C.2) * l2.nx ≠ 0 := by
    intro h0
    have hsq : ((D.1 - C.1) ^ 2 + (D.2 - C.2) ^ 2) * (l2.nx ^ 2 + l2.ny ^ 2) =
        (l2.nx * (D.1 - C.1) + l2.ny * (D.2 - C.2)) ^ 2 + ((D.1 - C.1) * l2.ny - (D.2 - C.2) * l2.nx) ^ 2 := by ring
    rw [l2.unit, h2, h0] at hsq
    have hp := normSq_pos_of_ne (vsub_ne_zero (Ne.symm hCD))
    unfold normSq vsub at hp; dsimp only at hp; linarith
  have hid : ((B.1 - A.1) * l1.ny - (B.2 - A.2) * l1.nx) * ((D.1 - C.1) * l2.ny - (D.2 - C.2) * l2.nx) *
      (l1.nx * l2.nx + l1.ny * l2.ny) =
      ((B.1 - A.1) * (D.1 - C.1) + (B.2 - A.2) * (D.2 - C.2)) * (l1.nx ^ 2 + l1.ny ^ 2) * (l2.nx ^ 2 + l2.ny ^ 2) -
      (l1.nx * (B.1 - A.1) + l1.ny * (B.2 - A.2)) * ((D.1 - C.1) * l1.nx + (D.2 - C.2) * l1.ny) * (l2.nx ^ 2 + l2.ny ^ 2) -
      (l2.nx * (D.1 - C.1) + l2.ny * (D.2 - C.2)) * ((B.1 - A.1) * l2.nx + (B.2 - A.2) * l2.ny) * (l1.nx ^ 2 + l1.ny ^ 2) +
      (l1.nx * (B.1 - A.1) + l1.ny * (B.2 - A.2)) * (l2.nx * (D.1 - C.1) + l2.ny * (D.2 - C.2)) * (l1.nx * l2.nx + l1.ny * l2.ny) := by
    ring
  rw [l1.unit, l2.unit, h1, h2] at hid
  unfold vdot vsub; dsimp only
  have hnz : ((B.1 - A.1) * l1.ny - (B.2 - A.2) * l1.nx) * ((D.1 - C.1) * l2.ny - (D.2 - C.2) * l2.nx) ≠ 0 :=
    mul_ne_zero hBA_cross hDC_cross
  constructor
  · intro hp; rw [hp, mul_zero] at hid; linarith
  · intro hd
    have hmul : ((B.1 - A.1) * l1.ny - (B.2 - A.2) * l1.nx) * ((D.1 - C.1) * l2.ny - (D.2 - C.2) * l2.nx) *
        (l1.nx * l2.nx + l1.ny * l2.ny) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hnz

lemma canonLine_vec_perp {l : CanonLine} {A B : R2}
    (hAB : A ≠ B) (hperp : l.nx * (B.1 - A.1) + l.ny * (B.2 - A.2) = 0) :
    (canonLineOf A B hAB).nx = l.nx ∧ (canonLineOf A B hAB).ny = l.ny := by
  have hnz : B.1 - A.1 ≠ 0 ∨ B.2 - A.2 ≠ 0 := by
    by_contra h; push_neg at h; exact hAB (Prod.ext (by linarith) (by linarith))
  have h2 : (canonLineOf A B hAB).nx * (B.1 - A.1) + (canonLineOf A B hAB).ny * (B.2 - A.2) = 0 := by
    have ha := evalLine_canonLineOf_left hAB
    have hb := evalLine_canonLineOf_right hAB
    unfold evalLine at ha hb; linear_combination hb - ha
  exact canonLine_normal_eq_of_perp hnz h2 hperp

lemma perpR2_lineOf_canon_iff {A B : R2} (hAB : A ≠ B) (l : CanonLine) :
    perpR2 (lineOfR2 A B) (some l) ↔ (B.1 - A.1) * l.ny - (B.2 - A.2) * l.nx = 0 := by
  set P0 : R2 := (l.c * l.nx, l.c * l.ny)
  set P1 : R2 := (l.c * l.nx - l.ny, l.c * l.ny + l.nx)
  have hP01 : P0 ≠ P1 := by
    intro heq
    have h1 : l.ny = 0 := by have := congrArg Prod.fst heq; dsimp [P0, P1] at this; linarith
    have h2 : l.nx = 0 := by have := congrArg Prod.snd heq; dsimp [P0, P1] at this; linarith
    have hu := l.unit; rw [h1, h2] at hu; norm_num at hu
  have h0 : evalLine l P0 = 0 := by unfold evalLine P0; linear_combination l.c * l.unit
  have h1 : evalLine l P1 = 0 := by unfold evalLine P1; linear_combination l.c * l.unit
  have hLeq : some l = lineOfR2 P0 P1 := line_eq_of_onLine_R2 h0 h1 hP01
  rw [hLeq, perpR2_lineOf_iff hAB hP01]
  unfold vdot vsub P0 P1; dsimp only
  constructor <;> intro h <;> linarith

lemma betweenR2_symm {A B C : R2} (h : betweenR2 A B C) : betweenR2 C B A := by
  rcases h with ⟨t, ht0, ht1, hB, hAC⟩
  refine ⟨1 - t, by linarith, by linarith, ?_, Ne.symm hAC⟩
  rw [hB]; apply Prod.ext <;> dsimp only <;> ring

lemma betweenR2_ne_12 {A B C : R2} (h : betweenR2 A B C) : A ≠ B := by
  rcases h with ⟨t, ht0, _, hB, hAC⟩
  intro heq; apply hAC
  have h1 : t * (C.1 - A.1) = 0 := by have := congrArg Prod.fst (heq.trans hB); dsimp at this; linarith
  have h2 : t * (C.2 - A.2) = 0 := by have := congrArg Prod.snd (heq.trans hB); dsimp at this; linarith
  exact Prod.ext (by linarith [(mul_eq_zero.mp h1).resolve_left (ne_of_gt ht0)])
                 (by linarith [(mul_eq_zero.mp h2).resolve_left (ne_of_gt ht0)])

lemma betweenR2_ne_23 {A B C : R2} (h : betweenR2 A B C) : B ≠ C :=
  Ne.symm (betweenR2_ne_12 (betweenR2_symm h))

lemma betweenR2_ne_13 {A B C : R2} (h : betweenR2 A B C) : A ≠ C := by
  rcases h with ⟨_, _, _, _, hAC⟩; exact hAC

lemma betweenR2_coll {A B C : R2} (h : betweenR2 A B C) : collR2 A B C := by
  rcases h with ⟨t, _, _, hB, _⟩
  rw [hB]; unfold collR2 vcross vsub; dsimp only; ring

lemma collR2_swap_12 {A B C : R2} (h : collR2 A B C) : collR2 B A C := by
  unfold collR2 vcross vsub at h ⊢; dsimp only at h ⊢; linarith

lemma collR2_swap_23 {A B C : R2} (h : collR2 A B C) : collR2 A C B := by
  unfold collR2 vcross vsub at h ⊢; dsimp only at h ⊢; linarith

lemma ncollR2_ne_12 {A B C : R2} (h : ncollR2 A B C) : A ≠ B := by
  intro heq; subst heq; apply h; unfold collR2 vcross vsub; dsimp only; ring

lemma ncollR2_ne_23 {A B C : R2} (h : ncollR2 A B C) : B ≠ C := by
  intro heq; subst heq; apply h; unfold collR2 vcross vsub; dsimp only; ring

lemma ncollR2_ne_13 {A B C : R2} (h : ncollR2 A B C) : A ≠ C := by
  intro heq; subst heq; apply h; unfold collR2 vcross vsub; dsimp only; ring

lemma rayToLineR2_rayOf {A B : R2} : rayToLineR2 (rayOfR2 A B) = lineOfR2 A B := by
  by_cases h : A = B
  · subst h; unfold rayOfR2 rayToLineR2 lineOfR2; simp
  · unfold rayOfR2 rayToLineR2
    rw [dif_neg h]
    dsimp only
    set r := distR2 A B
    have hr : 0 < r := distR2_pos_of_ne h
    have hr_ne : r ≠ 0 := ne_of_gt hr
    set Q : R2 := (A.1 + (B.1 - A.1) / r, A.2 + (B.2 - A.2) / r)
    have hAQ : A ≠ Q := by
      intro heq
      have h1 : (B.1 - A.1) / r = 0 := by have := congrArg Prod.fst heq; dsimp [Q] at this; linarith
      have h2 : (B.2 - A.2) / r = 0 := by have := congrArg Prod.snd heq; dsimp [Q] at this; linarith
      exact h (Prod.ext (by linarith [(div_eq_zero_iff.mp h1).resolve_right hr_ne])
                        (by linarith [(div_eq_zero_iff.mp h2).resolve_right hr_ne]))
    have honA : onLineR2 A (lineOfR2 A B) := by
      unfold onLineR2 lineOfR2; rw [dif_neg h]; exact evalLine_canonLineOf_left h
    have honQ : onLineR2 Q (lineOfR2 A B) := by
      unfold onLineR2 lineOfR2; rw [dif_neg h]; dsimp only
      rw [evalLine_canonLineOf_eq_zero_iff h]
      unfold vcross vsub Q; dsimp only; ring
    exact (line_eq_of_onLine_R2 honA honQ hAQ).symm

lemma sameSideR2_symm_aux {A B : R2} {L : LineR2} (h : sameSideR2 A B L) : sameSideR2 B A L := by
  cases L with
  | none => exact h
  | some l =>
    change 0 < evalLine l B * evalLine l A
    change 0 < evalLine l A * evalLine l B at h
    linarith

-- ── 2. `PrimitiveSymmetryAxioms (ℝ × ℝ)` Instance ────────────────────────────

noncomputable instance instPrimitiveSymmetryAxiomsR2 : GeoLib.PrimitiveSymmetryAxioms R2 where
  segLen_comm := distR2_comm
  segLen_nonneg := distR2_nonneg
  ptLineDist_nonneg P L := by
    cases L with
    | none => exact le_refl 0
    | some l => exact abs_nonneg _
  angMeasure_comm := angMeasureR2_comm
  lineOf_comm := lineOfR2_comm
  triArea_swap_12 A B C := by
    change triAreaR2 A B C = triAreaR2 B A C
    unfold triAreaR2 vcross vsub; dsimp only
    have h : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) =
        -((A.1 - B.1) * (C.2 - B.2) - (A.2 - B.2) * (C.1 - B.1)) := by ring
    rw [h, abs_neg]
  triArea_swap_23 A B C := by
    change triAreaR2 A B C = triAreaR2 A C B
    unfold triAreaR2 vcross vsub; dsimp only
    have h : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) =
        -((C.1 - A.1) * (B.2 - A.2) - (C.2 - A.2) * (B.1 - A.1)) := by ring
    rw [h, abs_neg]
  ang_ray_between_left X _ _ _ h := angMeasureR2_ray_between X h

  coll_swap_12 h := collR2_swap_12 h
  coll_swap_23 h := collR2_swap_23 h
  between_symm h := betweenR2_symm h
  midp_symm {M A B} h := by
    change M = midpt B A
    change M = midpt A B at h
    rw [h]; unfold midpt; apply Prod.ext <;> ring
  out_symm {A B C} h := by
    rcases h with ⟨hAB, hAC, t, ht, heq⟩
    refine ⟨hAC, hAB, 1 / t, div_pos one_pos ht, ?_⟩
    have htne : t ≠ 0 := ne_of_gt ht
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    unfold vsub vsmul at h1 h2 ⊢; dsimp only at h1 h2 ⊢
    apply Prod.ext <;> dsimp only <;> field_simp [htne] <;> linarith
  para_symm {L1 L2} h := by
    cases L1 <;> cases L2 <;> try exact h
    exact ⟨h.1.symm, h.2.symm⟩
  para_strict_symm {L1 L2} h := by
    cases L1 <;> cases L2 <;> try exact h
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  perp_symm {L1 L2} h := by
    cases L1 <;> cases L2 <;> try exact h
    change _ = 0 at h ⊢; linarith
  sameSide_symm {A B L} h := by
    cases L with
    | none => exact h
    | some l => change 0 < evalLine l B * evalLine l A; change 0 < evalLine l A * evalLine l B at h; linarith
  sameSide_inclusive_symm {A B L} h := by
    cases L with
    | none => exact trivial
    | some l => change 0 ≤ evalLine l B * evalLine l A; change 0 ≤ evalLine l A * evalLine l B at h; linarith
  os_swap_ab {A B C D} h := by
    change sameSideR2 C D (lineOfR2 B A); change sameSideR2 C D (lineOfR2 A B) at h
    rwa [lineOfR2_comm B A]
  os_swap_cd {A B C D} h := sameSideR2_symm_aux h
  ts_swap_ab {A B C D} h := by
    change ¬ sameSideInclusiveR2 C D (lineOfR2 B A); change ¬ sameSideInclusiveR2 C D (lineOfR2 A B) at h
    rwa [lineOfR2_comm B A]
  ts_swap_cd {A B C D} h := by
    change ¬ sameSideInclusiveR2 D C (lineOfR2 A B); change ¬ sameSideInclusiveR2 C D (lineOfR2 A B) at h
    intro hs; apply h
    cases hL : lineOfR2 A B with
    | none => exact trivial
    | some l =>
      rw [hL] at hs
      change 0 ≤ evalLine l C * evalLine l D
      change 0 ≤ evalLine l D * evalLine l C at hs
      linarith
  interior_symm {X A B C} h := by
    rcases h with ⟨h1, h2⟩
    exact ⟨by rwa [lineOfR2_comm C B], by rwa [lineOfR2_comm B A]⟩
  isPerpBisector_symm {L A B} h := by
    rcases h with ⟨hne, hmid, hp⟩
    refine ⟨Ne.symm hne, ?_, ?_⟩
    · have hm : midpt B A = midpt A B := by unfold midpt; apply Prod.ext <;> ring
      rwa [hm]
    · rwa [lineOfR2_comm B A]
  isAngleBisector_symm {L A B C} h := by
    rcases h with ⟨hnc, heq⟩
    refine ⟨fun hc => hnc (collR2_swap_12 (collR2_swap_23 (collR2_swap_12 hc))), ?_⟩
    rwa [bisectorTip_comm C B A]
  isAngleBisectorRay_symm {R A B C} h := by
    rcases h with ⟨hnc, heq⟩
    refine ⟨fun hc => hnc (collR2_swap_12 (collR2_swap_23 (collR2_swap_12 hc))), ?_⟩
    rwa [bisectorTip_comm C B A]
  isAngleBisectorRay_to_line {R A B C} h := by
    rcases h with ⟨hnc, rfl⟩
    exact ⟨hnc, rayToLineR2_rayOf⟩
  congtri_symm {A B C D E F} h := by
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, h3.symm, h4.symm, h5.symm⟩
  congtri_swap_12 {A B C D E F} h := by
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun hc => h1 (collR2_swap_12 hc), fun hc => h2 (collR2_swap_12 hc), ?_, h5, h4⟩
    rw [distR2_comm B A, distR2_comm E D]; exact h3
  congtri_swap_23 {A B C D E F} h := by
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun hc => h1 (collR2_swap_23 hc), fun hc => h2 (collR2_swap_23 hc), h5, ?_, h3⟩
    rw [distR2_comm C B, distR2_comm F E]; exact h4
  simtri_symm {A B C D E F} h := by
    rcases h with ⟨h1, h2, k, hk, h3, h4, h5⟩
    refine ⟨h2, h1, 1 / k, div_pos one_pos hk, ?_, ?_, ?_⟩
    · have hne : k ≠ 0 := ne_of_gt hk; rw [h3]; field_simp [hne]
    · have hne : k ≠ 0 := ne_of_gt hk; rw [h4]; field_simp [hne]
    · have hne : k ≠ 0 := ne_of_gt hk; rw [h5]; field_simp [hne]
  simtri_swap_12 {A B C D E F} h := by
    rcases h with ⟨h1, h2, k, hk, h3, h4, h5⟩
    refine ⟨fun hc => h1 (collR2_swap_12 hc), fun hc => h2 (collR2_swap_12 hc), k, hk, ?_, h5, h4⟩
    rw [distR2_comm E D, distR2_comm B A]; exact h3
  simtri_swap_23 {A B C D E F} h := by
    rcases h with ⟨h1, h2, k, hk, h3, h4, h5⟩
    refine ⟨fun hc => h1 (collR2_swap_23 hc), fun hc => h2 (collR2_swap_23 hc), k, hk, h5, ?_, h3⟩
    rw [distR2_comm F E, distR2_comm C B]; exact h4
  congCircle_symm h := h.symm
  simCircle_symm _ := trivial
  sameCircle_symm h := h.symm
  ccw_cycle {A B C} h := by
    change 0 < vcross (vsub C B) (vsub A B); change 0 < vcross (vsub B A) (vsub C A) at h
    unfold vcross vsub at h ⊢; dsimp only at h ⊢; linarith
  para_strict_to_general {L1 L2} h := by
    cases L1 <;> cases L2 <;> try exact h
    exact ⟨h.1, h.2.1⟩
  sameSide_to_inclusive {A B L} h := by
    cases L with
    | none => exact trivial
    | some l =>
      change 0 ≤ evalLine l A * evalLine l B
      change 0 < evalLine l A * evalLine l B at h
      exact le_of_lt h
  alternate_interior_symm {A1 B1 C1 A2 B2 C2 L} h := by
    have hbase : ∀ {P Q R S T U : R2}, altIntBase P Q R S T U L → altIntBase S T U P Q R L := by
      intro P Q R S T U hb
      rcases hb with ⟨hL, hnc1, hnc2, hc1, hc2, hnss, hnb1, hne1, hnb2, hne2⟩
      refine ⟨hL.trans (lineOfR2_comm Q T),
        fun hc => hnc2 (collR2_swap_23 hc),
        fun hc => hnc1 (collR2_swap_23 hc),
        collR2_swap_12 hc2, collR2_swap_12 hc1,
        fun hs => hnss (sameSideR2_symm_aux hs),
        hnb2, hne2, hnb1, hne1⟩
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inl (hbase h1)
    · exact Or.inr (Or.inr (Or.inl (hbase h2)))
    · exact Or.inr (Or.inl (hbase h3))
    · exact Or.inr (Or.inr (Or.inr (hbase h4)))
  alternate_interior_swap_1 h := by
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))
  alternate_interior_swap_2 h := by
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h2))
    · exact Or.inl h3
    · exact Or.inr (Or.inl h4)
  corresponding_symm {A1 B1 C1 A2 B2 C2 L} h := by
    have hbase : ∀ {P Q R S T U : R2}, corrBase P Q R S T U L → corrBase S T U P Q R L := by
      intro P Q R S T U hb
      rcases hb with ⟨hL, hnc1, hnc2, hc1, hc2, hss, hne1, hne2, hor, hnand⟩
      refine ⟨hL.trans (lineOfR2_comm Q T),
        fun hc => hnc2 (collR2_swap_23 hc),
        fun hc => hnc1 (collR2_swap_23 hc),
        collR2_swap_12 hc2, collR2_swap_12 hc1, sameSideR2_symm_aux hss, hne2, hne1, ?_, ?_⟩
      · rcases hor with hb1 | hb2
        · exact Or.inr (betweenR2_symm hb1)
        · exact Or.inl (betweenR2_symm hb2)
      · rcases hnand with hnb1 | hnb2
        · exact Or.inr (fun hb => hnb1 (betweenR2_symm hb))
        · exact Or.inl (fun hb => hnb2 (betweenR2_symm hb))
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inl (hbase h1)
    · exact Or.inr (Or.inr (Or.inl (hbase h2)))
    · exact Or.inr (Or.inl (hbase h3))
    · exact Or.inr (Or.inr (Or.inr (hbase h4)))
  corresponding_swap_1 h := by
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))
  corresponding_swap_2 h := by
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h2))
    · exact Or.inl h3
    · exact Or.inr (Or.inl h4)
  same_side_interior_symm {A1 B1 C1 A2 B2 C2 L} h := by
    have hbase : ∀ {P Q R S T U : R2}, ssIntBase P Q R S T U L → ssIntBase S T U P Q R L := by
      intro P Q R S T U hb
      rcases hb with ⟨hL, hnc1, hnc2, hc1, hc2, hss, hnb1, hne1, hnb2, hne2⟩
      refine ⟨hL.trans (lineOfR2_comm Q T),
        fun hc => hnc2 (collR2_swap_23 hc),
        fun hc => hnc1 (collR2_swap_23 hc),
        collR2_swap_12 hc2, collR2_swap_12 hc1, sameSideR2_symm_aux hss, hnb2, hne2, hnb1, hne1⟩
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inl (hbase h1)
    · exact Or.inr (Or.inr (Or.inl (hbase h2)))
    · exact Or.inr (Or.inl (hbase h3))
    · exact Or.inr (Or.inr (Or.inr (hbase h4)))
  same_side_interior_swap_1 h := by
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))
  same_side_interior_swap_2 h := by
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h2))
    · exact Or.inl h3
    · exact Or.inr (Or.inl h4)
  parallelogram_cycle {A B C D} h := by
    rcases h with ⟨hnc, hx, hy⟩
    have hD1 : D.1 = A.1 + C.1 - B.1 := by linarith
    have hD2 : D.2 = A.2 + C.2 - B.2 := by linarith
    refine ⟨?_, by linarith, by linarith⟩
    intro hc; apply hnc
    unfold collR2 vcross vsub at hc ⊢; dsimp only at hc ⊢
    rw [hD1, hD2] at hc; linarith
  parallelogram_rev {A B C D} h := by
    rcases h with ⟨hnc, hx, hy⟩
    have hD1 : D.1 = A.1 + C.1 - B.1 := by linarith
    have hD2 : D.2 = A.2 + C.2 - B.2 := by linarith
    refine ⟨?_, by linarith, by linarith⟩
    intro hc; apply hnc
    unfold collR2 vcross vsub at hc ⊢; dsimp only at hc ⊢
    rw [hD1, hD2] at hc; linarith
  rectangle_cycle {A B C D} h := by
    rcases h with ⟨⟨hnc, hx, hy⟩, hp⟩
    have hD1 : D.1 = A.1 + C.1 - B.1 := by linarith
    have hD2 : D.2 = A.2 + C.2 - B.2 := by linarith
    have hAB : A ≠ B := ncollR2_ne_12 hnc
    have hBC : B ≠ C := ncollR2_ne_23 hnc
    have hCD : C ≠ D := fun heq => hAB (Prod.ext (by have := congrArg Prod.fst heq; linarith) (by have := congrArg Prod.snd heq; linarith))
    have hdot := (perpR2_lineOf_iff hAB hBC).mp hp
    refine ⟨⟨?_, by linarith, by linarith⟩, ?_⟩
    · intro hc; apply hnc; unfold collR2 vcross vsub at hc ⊢; dsimp only at hc ⊢
      rw [hD1, hD2] at hc; linarith
    · rw [perpR2_lineOf_iff hBC hCD]
      unfold vdot vsub at hdot ⊢; dsimp only at hdot ⊢
      rw [hD1, hD2]; linarith
  rectangle_rev {A B C D} h := by
    rcases h with ⟨⟨hnc, hx, hy⟩, hp⟩
    have hD1 : D.1 = A.1 + C.1 - B.1 := by linarith
    have hD2 : D.2 = A.2 + C.2 - B.2 := by linarith
    have hAB : A ≠ B := ncollR2_ne_12 hnc
    have hBC : B ≠ C := ncollR2_ne_23 hnc
    have hAD : A ≠ D := fun heq => hBC (Prod.ext (by have := congrArg Prod.fst heq; linarith) (by have := congrArg Prod.snd heq; linarith))
    have hDC : D ≠ C := fun heq => hAB (Prod.ext (by have := congrArg Prod.fst heq; linarith) (by have := congrArg Prod.snd heq; linarith))
    have hdot := (perpR2_lineOf_iff hAB hBC).mp hp
    refine ⟨⟨?_, by linarith, by linarith⟩, ?_⟩
    · intro hc; apply hnc; unfold collR2 vcross vsub at hc ⊢; dsimp only at hc ⊢
      rw [hD1, hD2] at hc; linarith
    · rw [perpR2_lineOf_iff hAD hDC]
      unfold vdot vsub at hdot ⊢; dsimp only at hdot ⊢
      rw [hD1, hD2]; linarith
  rhombus_cycle {A B C D} h := by
    rcases h with ⟨⟨hnc, hx, hy⟩, hcong⟩
    have hD1 : D.1 = A.1 + C.1 - B.1 := by linarith
    have hD2 : D.2 = A.2 + C.2 - B.2 := by linarith
    refine ⟨⟨?_, by linarith, by linarith⟩, ?_⟩
    · intro hc; apply hnc; unfold collR2 vcross vsub at hc ⊢; dsimp only at hc ⊢
      rw [hD1, hD2] at hc; linarith
    · have hcd : distR2 C D = distR2 A B := by
        unfold distR2 vnorm normSq vsub; dsimp only; rw [hD1, hD2]; congr 1; ring
      linarith
  rhombus_rev {A B C D} h := by
    rcases h with ⟨⟨hnc, hx, hy⟩, hcong⟩
    have hD1 : D.1 = A.1 + C.1 - B.1 := by linarith
    have hD2 : D.2 = A.2 + C.2 - B.2 := by linarith
    refine ⟨⟨?_, by linarith, by linarith⟩, ?_⟩
    · intro hc; apply hnc; unfold collR2 vcross vsub at hc ⊢; dsimp only at hc ⊢
      rw [hD1, hD2] at hc; linarith
    · have had : distR2 A D = distR2 B C := by
        unfold distR2 vnorm normSq vsub; dsimp only; rw [hD1, hD2]; congr 1; ring
      have hdc : distR2 D C = distR2 A B := by
        unfold distR2 vnorm normSq vsub; dsimp only; rw [hD1, hD2]; congr 1; ring
      linarith
  square_cycle {A B C D} h := by
    rcases h with ⟨⟨⟨hnc, hx, hy⟩, hp⟩, hcong⟩
    have hD1 : D.1 = A.1 + C.1 - B.1 := by linarith
    have hD2 : D.2 = A.2 + C.2 - B.2 := by linarith
    have hAB : A ≠ B := ncollR2_ne_12 hnc
    have hBC : B ≠ C := ncollR2_ne_23 hnc
    have hCD : C ≠ D := fun heq => hAB (Prod.ext (by have := congrArg Prod.fst heq; linarith) (by have := congrArg Prod.snd heq; linarith))
    have hdot := (perpR2_lineOf_iff hAB hBC).mp hp
    refine ⟨⟨⟨?_, by linarith, by linarith⟩, ?_⟩, ?_⟩
    · intro hc; apply hnc; unfold collR2 vcross vsub at hc ⊢; dsimp only at hc ⊢
      rw [hD1, hD2] at hc; linarith
    · rw [perpR2_lineOf_iff hBC hCD]
      unfold vdot vsub at hdot ⊢; dsimp only at hdot ⊢
      rw [hD1, hD2]; linarith
    · have hcd : distR2 C D = distR2 A B := by
        unfold distR2 vnorm normSq vsub; dsimp only; rw [hD1, hD2]; congr 1; ring
      linarith
  square_rev {A B C D} h := by
    rcases h with ⟨⟨⟨hnc, hx, hy⟩, hp⟩, hcong⟩
    have hD1 : D.1 = A.1 + C.1 - B.1 := by linarith
    have hD2 : D.2 = A.2 + C.2 - B.2 := by linarith
    have hAB : A ≠ B := ncollR2_ne_12 hnc
    have hBC : B ≠ C := ncollR2_ne_23 hnc
    have hAD : A ≠ D := fun heq => hBC (Prod.ext (by have := congrArg Prod.fst heq; linarith) (by have := congrArg Prod.snd heq; linarith))
    have hDC : D ≠ C := fun heq => hAB (Prod.ext (by have := congrArg Prod.fst heq; linarith) (by have := congrArg Prod.snd heq; linarith))
    have hdot := (perpR2_lineOf_iff hAB hBC).mp hp
    refine ⟨⟨⟨?_, by linarith, by linarith⟩, ?_⟩, ?_⟩
    · intro hc; apply hnc; unfold collR2 vcross vsub at hc ⊢; dsimp only at hc ⊢
      rw [hD1, hD2] at hc; linarith
    · rw [perpR2_lineOf_iff hAD hDC]
      unfold vdot vsub at hdot ⊢; dsimp only at hdot ⊢
      rw [hD1, hD2]; linarith
    · have had : distR2 A D = distR2 B C := by
        unfold distR2 vnorm normSq vsub; dsimp only; rw [hD1, hD2]; congr 1; ring
      have hdc : distR2 D C = distR2 A B := by
        unfold distR2 vnorm normSq vsub; dsimp only; rw [hD1, hD2]; congr 1; ring
      linarith
  convex_quad_cycle {A B C D} h := by
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h2, h3, h4, h1, ?_, ?_⟩
    · intro hs; apply h6; exact sameSideR2_symm_aux hs
    · intro hs; apply h5; rw [lineOfR2_comm A C]; exact hs
  convex_quad_rev {A B C D} h := by
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun hc => h3 (collR2_swap_12 (collR2_swap_23 (collR2_swap_12 hc))),
            fun hc => h2 (collR2_swap_12 (collR2_swap_23 (collR2_swap_12 hc))),
            fun hc => h1 (collR2_swap_12 (collR2_swap_23 (collR2_swap_12 hc))),
            fun hc => h4 (collR2_swap_12 (collR2_swap_23 (collR2_swap_12 hc))), ?_, ?_⟩
    · intro hs; apply h5; exact sameSideR2_symm_aux hs
    · intro hs; apply h6; rw [lineOfR2_comm B D]; exact hs

  onLine_lineOf_left {A B} h := by
    change onLineR2 A (lineOfR2 A B)
    unfold onLineR2 lineOfR2; rw [dif_neg h]; exact evalLine_canonLineOf_left h
  onLine_lineOf_right {A B} h := by
    change onLineR2 B (lineOfR2 A B)
    unfold onLineR2 lineOfR2; rw [dif_neg h]; exact evalLine_canonLineOf_right h
  line_eq_of_onLine hA hB hne := line_eq_of_onLine_R2 hA hB hne
  validLine_of_onLine {P L} h := by
    cases L with
    | none => exact False.elim h
    | some _ => rfl
  ne_of_validLine_lineOf {A B} h := by
    intro heq; subst heq
    change (lineOfR2 A A).isSome at h
    unfold lineOfR2 at h; simp at h
  validLine_of_perp_left {L1 L2} h := by
    cases L1 with
    | none => exact False.elim h
    | some _ => rfl
  validLine_of_para_left {L1 L2} h := by
    cases L1 with
    | none => exact False.elim h
    | some _ => rfl
  para_trans {L1 L2 L3} h1 h2 := by
    cases L1 <;> cases L2 <;> cases L3 <;> try exact False.elim h1
    · exact False.elim h2
    · exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  para_eq_of_common_point {L1 L2 P} hpara h1 h2 := by
    cases L1 with
    | none => exact False.elim h1
    | some l1 =>
      cases L2 with
      | none => exact False.elim h2
      | some l2 =>
        change l1.nx = l2.nx ∧ l1.ny = l2.ny at hpara
        change evalLine l1 P = 0 at h1
        change evalLine l2 P = 0 at h2
        unfold evalLine at h1 h2
        have hc : l1.c = l2.c := by rw [hpara.1, hpara.2] at h1; linarith
        exact congrArg some (CanonLine.ext hpara.1 hpara.2 hc)
  para_strict_iff {L1 L2} := by
    cases L1 with
    | none => simp [GeoLib.para_strict, GeoLib.para, EuclidGeom.paraStrictP, EuclidGeom.paraP, paraStrictR2, paraR2]
    | some l1 =>
      cases L2 with
      | none => simp [GeoLib.para_strict, GeoLib.para, EuclidGeom.paraStrictP, EuclidGeom.paraP, paraStrictR2, paraR2]
      | some l2 =>
        constructor
        · rintro ⟨hx, hy, hc⟩
          refine ⟨⟨hx, hy⟩, ?_⟩
          rintro ⟨P, h1, h2⟩
          change evalLine l1 P = 0 at h1; change evalLine l2 P = 0 at h2
          unfold evalLine at h1 h2; rw [hx, hy] at h1; exact hc (by linarith)
        · rintro ⟨⟨hx, hy⟩, hno⟩
          refine ⟨hx, hy, ?_⟩
          intro hc
          apply hno
          refine ⟨(l1.c * l1.nx, l1.c * l1.ny), ?_, ?_⟩
          · change evalLine l1 _ = 0; unfold evalLine; linear_combination l1.c * l1.unit
          · change evalLine l2 _ = 0; unfold evalLine; rw [← hx, ← hy, ← hc]; linear_combination l1.c * l1.unit
  between_ne_12 h := betweenR2_ne_12 h
  between_ne_23 h := betweenR2_ne_23 h
  between_ne_13 h := betweenR2_ne_13 h
  between_coll h := betweenR2_coll h
  midp_between_of_ne {M A B} h hne := by
    change M = midpt A B at h
    refine ⟨1 / 2, by norm_num, by norm_num, ?_, hne⟩
    rw [h]; unfold midpt; apply Prod.ext <;> ring
  coll_three_between {A B C} h := by
    by_cases hAB : A = B
    · exact Or.inl (Or.inr (Or.inl hAB.symm))
    · obtain ⟨s, hs⟩ := coll_exists_scalar h hAB
      have hx : C.1 - B.1 = s * (A.1 - B.1) := congrArg Prod.fst hs
      have hy : C.2 - B.2 = s * (A.2 - B.2) := congrArg Prod.snd hs
      by_cases hs0 : s = 0
      · subst hs0
        have hCB : C = B := Prod.ext (by linarith) (by linarith)
        exact Or.inl (Or.inr (Or.inr hCB.symm))
      · by_cases hs1 : s = 1
        · subst hs1
          have hCA : C = A := Prod.ext (by linarith) (by linarith)
          exact Or.inr (Or.inl (Or.inr (Or.inr hCA.symm)))
        · by_cases hlt0 : s < 0
          · left; left
            refine ⟨1 / (1 - s), div_pos one_pos (by linarith), by rw [div_lt_one (by linarith)]; linarith, ?_, ?_⟩
            · have hd : (1 - s : ℝ) ≠ 0 := by linarith
              apply Prod.ext <;> dsimp only <;> field_simp [hd] <;> linarith
            · intro hAC; subst hAC
              have h1 : (1 - s) * (A.1 - B.1) = 0 := by linarith
              have h2 : (1 - s) * (A.2 - B.2) = 0 := by linarith
              exact hAB (Prod.ext (by linarith [(mul_eq_zero.mp h1).resolve_left (by linarith)])
                                  (by linarith [(mul_eq_zero.mp h2).resolve_left (by linarith)]))
          · by_cases hlt1 : s < 1
            · right; right; left
              refine ⟨1 - s, by linarith, by linarith [lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm hs0)], ?_, hAB⟩
              apply Prod.ext <;> dsimp only <;> linarith
            · right; left; left
              have hgt1 : 1 < s := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm hs1)
              refine ⟨1 / s, div_pos one_pos (by linarith), by rw [div_lt_one (by linarith)]; exact hgt1, ?_, ?_⟩
              · have hne : s ≠ 0 := by linarith
                apply Prod.ext <;> dsimp only <;> field_simp [hne] <;> linarith
              · intro hBC; subst hBC
                have h1 : s * (A.1 - B.1) = 0 := by linarith
                have h2 : s * (A.2 - B.2) = 0 := by linarith
                exact hAB (Prod.ext (by linarith [(mul_eq_zero.mp h1).resolve_left (by linarith)])
                                    (by linarith [(mul_eq_zero.mp h2).resolve_left (by linarith)]))
  coll_five_positions {A B M} h hne := by
    obtain ⟨s, hs⟩ := coll_exists_scalar (collR2_swap_12 h) (Ne.symm hne)
    -- M - A = s * (B - A)
    have hx : M.1 - A.1 = s * (B.1 - A.1) := congrArg Prod.fst hs
    have hy : M.2 - A.2 = s * (B.2 - A.2) := congrArg Prod.snd hs
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · left
      refine ⟨1 / (1 - s), div_pos one_pos (by linarith), by rw [div_lt_one (by linarith)]; linarith, ?_, ?_⟩
      · have hd : (1 - s : ℝ) ≠ 0 := by linarith
        apply Prod.ext <;> dsimp only <;> field_simp [hd] <;> linarith
      · intro hBM; subst hBM
        have h1 : (1 - s) * (B.1 - A.1) = 0 := by linarith
        have h2 : (1 - s) * (B.2 - A.2) = 0 := by linarith
        exact hne (Prod.ext (by linarith [(mul_eq_zero.mp h1).resolve_left (by linarith)])
                            (by linarith [(mul_eq_zero.mp h2).resolve_left (by linarith)]))
    · right; left
      exact Prod.ext (by linarith) (by linarith)
    · rcases lt_trichotomy s 1 with hlt1 | rfl | hgt1
      · right; right; left
        refine ⟨s, hpos, hlt1, by apply Prod.ext <;> dsimp only <;> linarith, hne⟩
      · right; right; right; left
        exact Prod.ext (by linarith) (by linarith)
      · right; right; right; right
        refine ⟨1 / s, div_pos one_pos hpos, by rw [div_lt_one hpos]; exact hgt1, ?_, ?_⟩
        · have hsne : s ≠ 0 := ne_of_gt hpos
          apply Prod.ext <;> dsimp only <;> field_simp [hsne] <;> linarith
        · intro hAM; subst hAM
          have h1 : s * (B.1 - A.1) = 0 := by linarith
          have h2 : s * (B.2 - A.2) = 0 := by linarith
          exact hne (Prod.ext (by linarith [(mul_eq_zero.mp h1).resolve_left (ne_of_gt hpos)])
                              (by linarith [(mul_eq_zero.mp h2).resolve_left (ne_of_gt hpos)]))
  sameSide_trans {X A D L} h1 h2 := by
    cases L with
    | none => exact h1
    | some l =>
      change 0 < evalLine l X * evalLine l A at h1
      change 0 < evalLine l A * evalLine l D at h2
      change 0 < evalLine l X * evalLine l D
      have hA : evalLine l A ≠ 0 := by intro h0; rw [h0, mul_zero] at h1; linarith
      have hAsq : 0 < (evalLine l A) ^ 2 := sq_pos_of_ne_zero hA
      nlinarith only [h1, h2, hAsq]
  sameSide_of_onRay {V B A D} hnc hray hne := by
    have hVB : V ≠ B := ncollR2_ne_12 hnc
    have hVA : V ≠ A := ncollR2_ne_13 hnc
    change sameSideR2 A D (lineOfR2 V B)
    rw [sameSideR2_lineOf_iff hVB]
    change onRayR2 D (rayOfR2 V A) at hray
    unfold rayOfR2 onRayR2 at hray
    rw [dif_neg hVA] at hray
    rcases hray with ⟨t, ht0, hD⟩
    have ht_pos : 0 < t := by
      refine lt_of_le_of_ne ht0 ?_
      intro h0; subst h0; apply hne
      rw [hD]; apply Prod.ext <;> simp
    have hcr : vcross (vsub B V) (vsub D V) = (t / distR2 V A) * vcross (vsub B V) (vsub A V) := by
      rw [hD]; unfold vcross vsub; dsimp only; ring
    rw [hcr]
    have hc_ne : vcross (vsub B V) (vsub A V) ≠ 0 := hnc
    have hc_sq : 0 < (vcross (vsub B V) (vsub A V)) ^ 2 := sq_pos_of_ne_zero hc_ne
    have htr : 0 < t / distR2 V A := div_pos ht_pos (distR2_pos_of_ne hVA)
    nlinarith only [hc_sq, htr]
  sameSide_of_between_endpoint {V B A D} hnc hbet := by
    have hVB : V ≠ B := ncollR2_ne_12 hnc
    change sameSideR2 A D (lineOfR2 V B)
    rw [sameSideR2_lineOf_iff hVB]
    rcases hbet with ⟨t, ht0, ht1, hD, _⟩
    have hcr : vcross (vsub B V) (vsub D V) = (1 - t) * vcross (vsub B V) (vsub A V) := by
      rw [hD]; unfold vcross vsub; dsimp only; ring
    rw [hcr]
    have hc_sq : 0 < (vcross (vsub B V) (vsub A V)) ^ 2 := sq_pos_of_ne_zero hnc
    nlinarith only [hc_sq, ht1]
  not_sameSide_of_between {V B A D} hbet hnc := by
    have hVB : V ≠ B := ncollR2_ne_12 hnc
    change ¬ sameSideR2 A D (lineOfR2 V B)
    rw [sameSideR2_lineOf_iff hVB]
    rcases hbet with ⟨t, ht0, ht1, hV, _⟩
    have hcr : vcross (vsub B V) (vsub D V) = -((1 - t) / t) * vcross (vsub B V) (vsub A V) := by
      have htne : t ≠ 0 := ne_of_gt ht0
      have hx : V.1 = A.1 + t * (D.1 - A.1) := congrArg Prod.fst hV
      have hy : V.2 = A.2 + t * (D.2 - A.2) := congrArg Prod.snd hV
      unfold vcross vsub; dsimp only
      field_simp [htne]
      linear_combination -(B.1 - V.1) * hy + (B.2 - V.2) * hx
    rw [hcr]
    have hc_sq : 0 < (vcross (vsub B V) (vsub A V)) ^ 2 := sq_pos_of_ne_zero hnc
    have hrat : 0 < (1 - t) / t := div_pos (by linarith) ht0
    intro hpos
    nlinarith only [hc_sq, hrat, hpos]
  not_between_of_between_both {A V B D} h1 h2 := by
    rintro ⟨t3, ht30, ht31, hV3, hBD⟩
    rcases h1 with ⟨t1, ht10, ht11, hV1, hAB⟩
    rcases h2 with ⟨t2, ht20, ht21, hV2, hAD⟩
    have hx1 : B.1 - V.1 = ((1 - t1) / t1) * (V.1 - A.1) := by
      have := congrArg Prod.fst hV1; dsimp only at this
      have htne : t1 ≠ 0 := ne_of_gt ht10; field_simp [htne]; linarith
    have hy1 : B.2 - V.2 = ((1 - t1) / t1) * (V.2 - A.2) := by
      have := congrArg Prod.snd hV1; dsimp only at this
      have htne : t1 ≠ 0 := ne_of_gt ht10; field_simp [htne]; linarith
    have hx2 : D.1 - V.1 = ((1 - t2) / t2) * (V.1 - A.1) := by
      have := congrArg Prod.fst hV2; dsimp only at this
      have htne : t2 ≠ 0 := ne_of_gt ht20; field_simp [htne]; linarith
    have hy2 : D.2 - V.2 = ((1 - t2) / t2) * (V.2 - A.2) := by
      have := congrArg Prod.snd hV2; dsimp only at this
      have htne : t2 ≠ 0 := ne_of_gt ht20; field_simp [htne]; linarith
    have hx3 : (1 - t3) * (B.1 - V.1) + t3 * (D.1 - V.1) = 0 := by
      have := congrArg Prod.fst hV3; dsimp only at this; linarith
    have hy3 : (1 - t3) * (B.2 - V.2) + t3 * (D.2 - V.2) = 0 := by
      have := congrArg Prod.snd hV3; dsimp only at this; linarith
    rw [hx1, hx2] at hx3
    rw [hy1, hy2] at hy3
    set c := (1 - t3) * ((1 - t1) / t1) + t3 * ((1 - t2) / t2)
    have hc_pos : 0 < c := by
      have h1' : 0 < (1 - t1) / t1 := div_pos (by linarith) ht10
      have h2' : 0 < (1 - t2) / t2 := div_pos (by linarith) ht20
      dsimp only [c]; nlinarith only [ht30, ht31, h1', h2']
    have hcx : c * (V.1 - A.1) = 0 := by dsimp [c]; linarith
    have hcy : c * (V.2 - A.2) = 0 := by dsimp [c]; linarith
    have hAV : A = V := Prod.ext (by linarith [(mul_eq_zero.mp hcx).resolve_left (ne_of_gt hc_pos)])
                                 (by linarith [(mul_eq_zero.mp hcy).resolve_left (ne_of_gt hc_pos)])
    exact betweenR2_ne_12 ⟨t1, ht10, ht11, hV1, hAB⟩ hAV

  rectangle_def_intro_builtin h1 h2 := ⟨h1, h2⟩
  rhombus_def_intro_builtin h1 h2 := ⟨h1, h2⟩
  simtri_intro {A B C D E F} hnc1 hnc2 _ _ _ hr1 hr2 := by
    have hAB : 0 < distR2 A B := distR2_pos_of_ne (ncollR2_ne_12 hnc1)
    have hBC : 0 < distR2 B C := distR2_pos_of_ne (ncollR2_ne_23 hnc1)
    have hDE : 0 < distR2 D E := distR2_pos_of_ne (ncollR2_ne_12 hnc2)
    refine ⟨hnc1, hnc2, distR2 D E / distR2 A B, div_pos hDE hAB, ?_, ?_, ?_⟩
    · field_simp [ne_of_gt hAB]
    · unfold GeoLib.eqratio at hr1; change distR2 A B * distR2 E F = distR2 D E * distR2 B C at hr1
      field_simp [ne_of_gt hAB]; linarith
    · unfold GeoLib.eqratio at hr1 hr2
      change distR2 A B * distR2 E F = distR2 D E * distR2 B C at hr1
      change distR2 B C * distR2 F D = distR2 E F * distR2 C A at hr2
      rw [distR2_comm F D, distR2_comm C A] at hr2
      have hmul : distR2 B C * (distR2 A B * distR2 D F) = distR2 B C * (distR2 D E * distR2 A C) := by
        linear_combination distR2 A B * hr2 + distR2 A C * hr1
      have h3 : distR2 A B * distR2 D F = distR2 D E * distR2 A C := mul_left_cancel₀ (ne_of_gt hBC) hmul
      field_simp [ne_of_gt hAB]; linarith
  congtri_ncoll_left h := h.1
  parallelogram_ncoll_123 h := h.1
  ccw_ncoll {A B C} h := by intro hc; change vcross (vsub B A) (vsub C A) = 0 at hc; change 0 < vcross (vsub B A) (vsub C A) at h; linarith
  isPerpBisector_ne h := h.1
  alternate_interior_ne_12 {A B C D E F L} h := by
    rcases h with hb | hb | hb | hb
    · exact ncollR2_ne_12 hb.2.1
    · exact Ne.symm hb.2.2.2.2.2.2.2.1
    · exact ncollR2_ne_12 hb.2.1
    · exact Ne.symm hb.2.2.2.2.2.2.2.1
  convexQuad_ncoll_123 h := h.1
  convexQuad_not_sameSide_24_13 h := h.2.2.2.2.1
  quad_ne_12_trapezoid h := ncollR2_ne_12 h.1.1
  quad_ne_23_trapezoid h := ncollR2_ne_23 h.1.1
  quad_ne_34_trapezoid h := ncollR2_ne_23 h.1.2.1
  quad_ne_41_trapezoid h := ncollR2_ne_23 h.1.2.2.1
  quad_ne_13_trapezoid h := ncollR2_ne_13 h.1.1
  quad_ne_24_trapezoid h := ncollR2_ne_13 h.1.2.1

-- ── 3. `ConstructionAxioms (ℝ × ℝ)` Instance (all 25 `exists_*`) ─────────────

noncomputable instance instConstructionAxiomsR2 : GeoLib.ConstructionAxioms R2 where
  exists_circle_centre W := ⟨W.center, rfl⟩
  exists_midpoint A B := ⟨midpt A B, rfl⟩
  exists_foot P A B hnc := by
    have hAB : A ≠ B := ncollR2_ne_23 hnc
    set l := canonLineOf A B hAB
    set e := evalLine l P
    set F : R2 := (P.1 - e * l.nx, P.2 - e * l.ny)
    have he_ne : e ≠ 0 := by
      intro h0
      have hcoll : vcross (vsub B A) (vsub P A) = 0 := (evalLine_canonLineOf_eq_zero_iff hAB).mp h0
      apply hnc; change collR2 P A B; unfold collR2 vcross vsub at hcoll ⊢; dsimp only at hcoll ⊢; linarith
    have hPF : P ≠ F := by
      intro heq
      have h1 : e * l.nx = 0 := by have := congrArg Prod.fst heq; dsimp [F] at this; linarith
      have h2 : e * l.ny = 0 := by have := congrArg Prod.snd heq; dsimp [F] at this; linarith
      have hnx := (mul_eq_zero.mp h1).resolve_left he_ne
      have hny := (mul_eq_zero.mp h2).resolve_left he_ne
      have hu := l.unit; rw [hnx, hny] at hu; norm_num at hu
    have hF_on : evalLine l F = 0 := by
      unfold evalLine; dsimp only [F, e]; unfold evalLine
      linear_combination -(l.nx * P.1 + l.ny * P.2 - l.c) * l.unit
    refine ⟨F, (evalLine_canonLineOf_eq_zero_iff hAB).mp hF_on, ?_⟩
    change perpR2 (lineOfR2 P F) (lineOfR2 A B)
    have hL : lineOfR2 A B = some l := by unfold lineOfR2; rw [dif_neg hAB]
    rw [hL, perpR2_lineOf_canon_iff hPF l]
    dsimp [F]; ring
  exists_foot_line P L hv hn := by
    cases L with
    | none => simp [GeoLib.validLine, EuclidGeom.validLineP] at hv
    | some l =>
      set e := evalLine l P
      have he_ne : e ≠ 0 := hn
      set F : R2 := (P.1 - e * l.nx, P.2 - e * l.ny)
      have hPF : P ≠ F := by
        intro heq
        have h1 : e * l.nx = 0 := by have := congrArg Prod.fst heq; dsimp [F] at this; linarith
        have h2 : e * l.ny = 0 := by have := congrArg Prod.snd heq; dsimp [F] at this; linarith
        have hnx := (mul_eq_zero.mp h1).resolve_left he_ne
        have hny := (mul_eq_zero.mp h2).resolve_left he_ne
        have hu := l.unit; rw [hnx, hny] at hu; norm_num at hu
      refine ⟨F, ?_, ?_⟩
      · change evalLine l F = 0
        unfold evalLine; dsimp only [F, e]; unfold evalLine
        linear_combination -(l.nx * P.1 + l.ny * P.2 - l.c) * l.unit
      · change perpR2 (lineOfR2 P F) (some l)
        rw [perpR2_lineOf_canon_iff hPF l]; dsimp [F]; ring
  exists_perp_bisector A B hne := by
    have hnz : B.1 - A.1 ≠ 0 ∨ B.2 - A.2 ≠ 0 :=
      Classical.byContradiction fun hc => by
        have ⟨h1, h2⟩ := not_or.mp hc
        exact hne (Prod.ext (by linarith [not_not.mp h1]) (by linarith [not_not.mp h2]))
    set M := midpt A B
    set l := mkCanonLine (B.1 - A.1) (B.2 - A.2) ((B.1 - A.1) * M.1 + (B.2 - A.2) * M.2) hnz
    refine ⟨some l, hne, ?_, ?_⟩
    · change evalLine l M = 0; exact evalLine_mkCanonLine_eq_zero.mpr rfl
    · change perpR2 (some l) (lineOfR2 A B)
      have hsym : perpR2 (lineOfR2 A B) (some l) := by
        rw [perpR2_lineOf_canon_iff hne l]
        dsimp only [l, mkCanonLine]
        split_ifs <;> ring
      cases hL : lineOfR2 A B with
      | none => rw [hL] at hsym; exact hsym
      | some l2 => rw [hL] at hsym; change l.nx * l2.nx + l.ny * l2.ny = 0; change l2.nx * l.nx + l2.ny * l.ny = 0 at hsym; linarith
  exists_parallel_through P L hv := by
    cases L with
    | none => simp [GeoLib.validLine, EuclidGeom.validLineP] at hv
    | some l =>
      refine ⟨some ⟨l.nx, l.ny, l.nx * P.1 + l.ny * P.2, l.unit, l.canon⟩, ?_, ⟨rfl, rfl⟩⟩
      change evalLine _ P = 0; unfold evalLine; ring
  exists_point_on_line L hv := by
    cases L with
    | none => simp [GeoLib.validLine, EuclidGeom.validLineP] at hv
    | some l =>
      refine ⟨(l.c * l.nx, l.c * l.ny), ?_⟩
      change evalLine l _ = 0; unfold evalLine; linear_combination l.c * l.unit
  exists_point_on_line_ne L Q hv := by
    cases L with
    | none => simp [GeoLib.validLine, EuclidGeom.validLineP] at hv
    | some l =>
      set P0 : R2 := (l.c * l.nx, l.c * l.ny)
      set P1 : R2 := (l.c * l.nx - l.ny, l.c * l.ny + l.nx)
      have h0 : evalLine l P0 = 0 := by unfold evalLine P0; linear_combination l.c * l.unit
      have h1 : evalLine l P1 = 0 := by unfold evalLine P1; linear_combination l.c * l.unit
      have hne : P0 ≠ P1 := by
        intro heq
        have h1' : l.ny = 0 := by have := congrArg Prod.fst heq; dsimp [P0, P1] at this; linarith
        have h2' : l.nx = 0 := by have := congrArg Prod.snd heq; dsimp [P0, P1] at this; linarith
        have hu := l.unit; rw [h1', h2'] at hu; norm_num at hu
      by_cases hq : P0 = Q
      · exact ⟨P1, h1, fun h => hne (hq.trans h.symm)⟩
      · exact ⟨P0, h0, hq⟩
  exists_extend A B hne := by
    refine ⟨(2 * B.1 - A.1, 2 * B.2 - A.2), 1 / 2, by norm_num, by norm_num, ?_, ?_⟩
    · apply Prod.ext <;> dsimp only <;> ring
    · intro heq; apply hne
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
      exact Prod.ext (by linarith) (by linarith)
  exists_perp_through P L hv := by
    cases L with
    | none => simp [GeoLib.validLine, EuclidGeom.validLineP] at hv
    | some l =>
      have hnz : -l.ny ≠ 0 ∨ l.nx ≠ 0 :=
        Classical.byContradiction fun hc => by
          have ⟨h1, h2⟩ := not_or.mp hc
          have hu := l.unit
          rw [not_not.mp h2, neg_eq_zero.mp (not_not.mp h1)] at hu; norm_num at hu
      set k := mkCanonLine (-l.ny) l.nx ((-l.ny) * P.1 + l.nx * P.2) hnz
      refine ⟨some k, ?_, ?_⟩
      · change evalLine k P = 0; exact evalLine_mkCanonLine_eq_zero.mpr rfl
      · change k.nx * l.nx + k.ny * l.ny = 0
        dsimp only [k, mkCanonLine]; split_ifs <;> ring
  exists_circle_center_point O A hne :=
    ⟨⟨O, distR2 A O, distR2_pos_of_ne (Ne.symm hne)⟩, rfl, rfl⟩
  exists_reflect_point P A :=
    ⟨(2 * A.1 - P.1, 2 * A.2 - P.2), by change A = midpt P _; unfold midpt; apply Prod.ext <;> dsimp only <;> ring⟩
  exists_intersection_lines L1 L2 hv1 hv2 hnp := by
    cases L1 with
    | none => simp [GeoLib.validLine, EuclidGeom.validLineP] at hv1
    | some l1 =>
      cases L2 with
      | none => simp [GeoLib.validLine, EuclidGeom.validLineP] at hv2
      | some l2 =>
        set det := l1.nx * l2.ny - l1.ny * l2.nx
        have hdet : det ≠ 0 := by
          intro h0
          apply hnp
          have hnz : -l1.ny ≠ 0 ∨ l1.nx ≠ 0 :=
            Classical.byContradiction fun hc => by
              have ⟨h1, h2⟩ := not_or.mp hc
              have hu := l1.unit
              rw [not_not.mp h2, neg_eq_zero.mp (not_not.mp h1)] at hu; norm_num at hu
          have hp1 : l1.nx * (-l1.ny) + l1.ny * l1.nx = 0 := by ring
          have hp2 : l2.nx * (-l1.ny) + l2.ny * l1.nx = 0 := by dsimp [det] at h0; linarith
          exact canonLine_normal_eq_of_perp hnz hp1 hp2
        refine ⟨((l1.c * l2.ny - l2.c * l1.ny) / det, (l1.nx * l2.c - l2.nx * l1.c) / det), ?_, ?_⟩
        · change evalLine l1 _ = 0; unfold evalLine; field_simp [hdet]; dsimp [det]; ring
        · change evalLine l2 _ = 0; unfold evalLine; field_simp [hdet]; dsimp [det]; ring
  exists_intersection_line_circle L W P hL hW := by
    cases L with
    | none => exact False.elim hL
    | some l =>
      set ux := -l.ny
      set uy := l.nx
      set b := (P.1 - W.center.1) * ux + (P.2 - W.center.2) * uy
      set c := (P.1 - W.center.1) ^ 2 + (P.2 - W.center.2) ^ 2 - W.radius ^ 2
      have hc_neg : c < 0 := by
        change distR2 P W.center < W.radius at hW
        have hsq : (distR2 P W.center) ^ 2 < W.radius ^ 2 := by
          nlinarith [distR2_nonneg P W.center, W.radius_pos]
        rw [distR2_sq] at hsq; dsimp [c]; linarith
      have hdisc_nn : 0 ≤ b ^ 2 - c := by nlinarith [sq_nonneg b, hc_neg]
      set t := -b + Real.sqrt (b ^ 2 - c)
      set X : R2 := (P.1 + t * ux, P.2 + t * uy)
      refine ⟨X, ?_, ?_⟩
      · change evalLine l X = 0; change evalLine l P = 0 at hL
        unfold evalLine at hL ⊢; dsimp [X, ux, uy]; linarith
      · change distR2 X W.center = W.radius
        have hsq : (distR2 X W.center) ^ 2 = W.radius ^ 2 := by
          rw [distR2_sq]
          have hrt : (Real.sqrt (b ^ 2 - c)) ^ 2 = b ^ 2 - c := Real.sq_sqrt hdisc_nn
          have hu : ux ^ 2 + uy ^ 2 = 1 := by dsimp [ux, uy]; linarith [l.unit]
          dsimp [X, t]
          linear_combination (-b + Real.sqrt (b ^ 2 - c)) ^ 2 * hu + hrt
        nlinarith [distR2_nonneg X W.center, W.radius_pos]
  exists_intersection_ray_circle A B W hW hne := by
    set r := distR2 A B
    have hr_pos : 0 < r := distR2_pos_of_ne hne
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    set ux := (B.1 - A.1) / r
    set uy := (B.2 - A.2) / r
    have hu : ux ^ 2 + uy ^ 2 = 1 := by
      have hsq : r ^ 2 = (A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2 := distR2_sq A B
      dsimp [ux, uy]; field_simp [hr_ne]; linarith
    set b := (A.1 - W.center.1) * ux + (A.2 - W.center.2) * uy
    set c := (A.1 - W.center.1) ^ 2 + (A.2 - W.center.2) ^ 2 - W.radius ^ 2
    have hc_neg : c < 0 := by
      change distR2 A W.center < W.radius at hW
      have hsq : (distR2 A W.center) ^ 2 < W.radius ^ 2 := by
        nlinarith [distR2_nonneg A W.center, W.radius_pos]
      rw [distR2_sq] at hsq; dsimp [c]; linarith
    have hdisc_nn : 0 ≤ b ^ 2 - c := by nlinarith [sq_nonneg b, hc_neg]
    set t := -b + Real.sqrt (b ^ 2 - c)
    have ht_nn : 0 ≤ t := by
      have hsq : b ^ 2 ≤ (Real.sqrt (b ^ 2 - c)) ^ 2 := by rw [Real.sq_sqrt hdisc_nn]; linarith
      have habs : |b| ≤ Real.sqrt (b ^ 2 - c) := by
        nlinarith [abs_nonneg b, Real.sqrt_nonneg (b ^ 2 - c), sq_abs b]
      have hle := le_abs_self b
      dsimp [t]; linarith
    set X : R2 := (A.1 + t * ux, A.2 + t * uy)
    refine ⟨X, ?_, ?_⟩
    · change onRayR2 X (rayOfR2 A B)
      unfold rayOfR2 onRayR2; rw [dif_neg hne]
      exact ⟨t, ht_nn, rfl⟩
    · change distR2 X W.center = W.radius
      have hsq : (distR2 X W.center) ^ 2 = W.radius ^ 2 := by
        rw [distR2_sq]
        have hrt : (Real.sqrt (b ^ 2 - c)) ^ 2 = b ^ 2 - c := Real.sq_sqrt hdisc_nn
        dsimp [X, t]
        linear_combination (-b + Real.sqrt (b ^ 2 - c)) ^ 2 * hu + hrt
      nlinarith [distR2_nonneg X W.center, W.radius_pos]
  exists_point_on_segment_len A B C D hgt hne := by
    change distR2 A B > distR2 C D at hgt
    have hCD_pos : 0 < distR2 C D := distR2_pos_of_ne hne
    have hAB_pos : 0 < distR2 A B := lt_trans hCD_pos hgt
    have hAB_ne : A ≠ B := fun h => by subst h; rw [distR2_self] at hAB_pos; linarith
    set t := distR2 C D / distR2 A B
    have ht0 : 0 < t := div_pos hCD_pos hAB_pos
    have ht1 : t < 1 := (div_lt_one hAB_pos).mpr hgt
    set G : R2 := (A.1 + t * (B.1 - A.1), A.2 + t * (B.2 - A.2))
    refine ⟨G, ⟨t, ht0, ht1, rfl, hAB_ne⟩, ?_⟩
    change distR2 A G = distR2 C D
    have hsub : vsub A G = vsmul t (vsub A B) := by
      unfold vsub vsmul G; apply Prod.ext <;> dsimp only <;> ring
    unfold distR2; rw [hsub, vnorm_smul, abs_of_pos ht0]
    change t * distR2 A B = distR2 C D
    dsimp [t]; field_simp [ne_of_gt hAB_pos]
  exists_point_on_ray_len A B C D h1 h2 := by
    set d := distR2 C D
    have hd_pos : 0 < d := distR2_pos_of_ne h2
    set r := distR2 A B
    have hr_pos : 0 < r := distR2_pos_of_ne h1
    set G : R2 := (A.1 + d * ((B.1 - A.1) / r), A.2 + d * ((B.2 - A.2) / r))
    have hdist : distR2 A G = d := by
      have hsub : vsub A G = vsmul (d / r) (vsub A B) := by
        unfold vsub vsmul G; apply Prod.ext <;> dsimp only <;> ring
      unfold distR2; rw [hsub, vnorm_smul, abs_of_pos (div_pos hd_pos hr_pos)]
      change (d / r) * r = d; field_simp [ne_of_gt hr_pos]
    refine ⟨G, ?_, hdist, ?_⟩
    · change onRayR2 G (rayOfR2 A B)
      unfold rayOfR2 onRayR2; rw [dif_neg h1]
      exact ⟨d, le_of_lt hd_pos, rfl⟩
    · intro heq; rw [heq, distR2_self] at hdist; linarith
  exists_point_on_line_sameSide L A B C hA hnB hnc := by
    cases L with
    | none => exact False.elim hA
    | some l =>
      have hAB : A ≠ B := ncollR2_ne_12 hnc
      set ux := -l.ny
      set uy := l.nx
      have heB : evalLine l B ≠ 0 := hnB
      have hcr_u : vcross (vsub B A) (ux, uy) = evalLine l B := by
        change evalLine l A = 0 at hA
        unfold evalLine at hA
        unfold vcross vsub evalLine ux uy; dsimp only; linarith
      have hcC : vcross (vsub B A) (vsub C A) ≠ 0 := hnc
      by_cases hpos : 0 < evalLine l B * vcross (vsub B A) (vsub C A)
      · set Y : R2 := (A.1 + ux, A.2 + uy)
        have hcrY : vcross (vsub B A) (vsub Y A) = evalLine l B := by
          have : vsub Y A = (ux, uy) := by unfold vsub Y; apply Prod.ext <;> simp
          rw [this, hcr_u]
        refine ⟨Y, ?_, ?_, ?_⟩
        · change evalLine l Y = 0; change evalLine l A = 0 at hA
          unfold evalLine at hA ⊢; dsimp only [Y, ux, uy]; linarith
        · change sameSideR2 Y C (lineOfR2 A B)
          rw [sameSideR2_lineOf_iff hAB, hcrY]; exact hpos
        · intro hc; apply heB
          change collR2 Y A B at hc
          have : vcross (vsub B A) (vsub Y A) = 0 := by
            unfold collR2 at hc; unfold vcross vsub at hc ⊢; dsimp only at hc ⊢; linarith
          linarith
      · set Y : R2 := (A.1 - ux, A.2 - uy)
        have hcrY : vcross (vsub B A) (vsub Y A) = -evalLine l B := by
          have : vsub Y A = (-ux, -uy) := by unfold vsub Y; apply Prod.ext <;> simp
          rw [this]; unfold vcross at hcr_u ⊢; dsimp only at hcr_u ⊢; linarith
        have hneg : evalLine l B * vcross (vsub B A) (vsub C A) < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) (mul_ne_zero heB hcC)
        refine ⟨Y, ?_, ?_, ?_⟩
        · change evalLine l Y = 0; change evalLine l A = 0 at hA
          unfold evalLine at hA ⊢; dsimp only [Y, ux, uy]; linarith
        · change sameSideR2 Y C (lineOfR2 A B)
          rw [sameSideR2_lineOf_iff hAB, hcrY]; linarith
        · intro hc; apply heB
          change collR2 Y A B at hc
          have : vcross (vsub B A) (vsub Y A) = 0 := by
            unfold collR2 at hc; unfold vcross vsub at hc ⊢; dsimp only at hc ⊢; linarith
          linarith
  exists_point_on_line_ccw L O A hA hnO := by
    cases L with
    | none => exact False.elim hA
    | some l =>
      set ux := -l.ny
      set uy := l.nx
      have heO : evalLine l O ≠ 0 := hnO
      have hcr_u : vcross (vsub A O) (ux, uy) = -evalLine l O := by
        change evalLine l A = 0 at hA
        unfold evalLine at hA
        unfold vcross vsub evalLine ux uy; dsimp only; linarith
      have hu_ne : (ux, uy) ≠ (0, 0) := by
        intro h0
        have h1 : l.ny = 0 := by have := congrArg Prod.fst h0; dsimp [ux] at this; linarith
        have h2 : l.nx = 0 := by have := congrArg Prod.snd h0; dsimp [uy] at this; linarith
        have hu := l.unit; rw [h1, h2] at hu; norm_num at hu
      by_cases hneg : evalLine l O < 0
      · set T : R2 := (A.1 + ux, A.2 + uy)
        refine ⟨T, ?_, ?_, ?_⟩
        · change evalLine l T = 0; change evalLine l A = 0 at hA
          unfold evalLine at hA ⊢; dsimp only [T, ux, uy]; linarith
        · change 0 < vcross (vsub A O) (vsub T O)
          have h1 : vcross (vsub A O) (vsub T O) = vcross (vsub A O) (ux, uy) := by
            unfold vcross vsub T; dsimp only; ring
          rw [h1, hcr_u]; linarith
        · intro heq; apply hu_ne
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp [T] at h1 h2
          apply Prod.ext <;> dsimp only <;> linarith
      · have hpos : 0 < evalLine l O := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm heO)
        set T : R2 := (A.1 - ux, A.2 - uy)
        refine ⟨T, ?_, ?_, ?_⟩
        · change evalLine l T = 0; change evalLine l A = 0 at hA
          unfold evalLine at hA ⊢; dsimp only [T, ux, uy]; linarith
        · change 0 < vcross (vsub A O) (vsub T O)
          have h1 : vcross (vsub A O) (vsub T O) = -vcross (vsub A O) (ux, uy) := by
            unfold vcross vsub T; dsimp only; ring
          rw [h1, hcr_u]; linarith
        · intro heq; apply hu_ne
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp [T] at h1 h2
          apply Prod.ext <;> dsimp only <;> linarith
  exists_translation O1 O2 :=
    ⟨{ scale := 1, scale_pos := one_pos, rc := 1, rs := 0, rot_unit := by norm_num,
       refl := false, tx := O2.1 - O1.1, ty := O2.2 - O1.2 },
     ⟨rfl, rfl, rfl, rfl⟩, rfl, by
       change O2 = Similarity2D.apply _ O1
       unfold Similarity2D.apply; apply Prod.ext <;> simp⟩
  exists_image_point T P := ⟨T.apply P, rfl⟩
  exists_image_circle T W := ⟨T.applyCircle W, rfl⟩
  exists_positive_homothety O A B h1 h2 := by
    set k := distR2 B O / distR2 A O
    have hk : 0 < k := div_pos (distR2_pos_of_ne (Ne.symm h2)) (distR2_pos_of_ne (Ne.symm h1))
    set H : Similarity2D :=
      { scale := k, scale_pos := hk, rc := 1, rs := 0, rot_unit := by norm_num,
        refl := false, tx := (1 - k) * O.1, ty := (1 - k) * O.2 }
    have hHO : H.apply O = O := by
      simp [Similarity2D.apply, H]; apply Prod.ext <;> ring
    refine ⟨H, rfl, rfl, rfl, hHO, ?_⟩
    nth_rw 1 [← hHO]
    rw [H.dist_apply]
    dsimp [H, k]; field_simp [ne_of_gt (distR2_pos_of_ne (Ne.symm h1))]
  exists_compose_transform T1 T2 := ⟨T1.comp T2, rfl⟩
  exists_point_at_angle_same_side V U P Q R S h1 h2 := by
    have hVU : V ≠ U := ncollR2_ne_12 h1
    have hPQ : P ≠ Q := ncollR2_ne_12 h2
    have hRQ : R ≠ Q := Ne.symm (ncollR2_ne_23 h2)
    set rVU := distR2 U V
    have hrVU : 0 < rVU := distR2_pos_of_ne (Ne.symm hVU)
    set e1x := (U.1 - V.1) / rVU
    set e1y := (U.2 - V.2) / rVU
    have he1 : e1x ^ 2 + e1y ^ 2 = 1 := by
      have hsq : rVU ^ 2 = (U.1 - V.1) ^ 2 + (U.2 - V.2) ^ 2 := distR2_sq U V
      dsimp [e1x, e1y]; field_simp [ne_of_gt hrVU]; linarith
    set c := cosAngleVal P Q R
    set s := |vcross (vsub P Q) (vsub R Q)| / (distR2 P Q * distR2 R Q)
    have hs_pos : 0 < s := by
      apply div_pos
      · rw [abs_pos]; intro h0; apply h2; change collR2 P Q R; unfold collR2; unfold vcross vsub at h0 ⊢; dsimp only at h0 ⊢; linarith
      · exact mul_pos (distR2_pos_of_ne hPQ) (distR2_pos_of_ne hRQ)
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have h1' := cosDeg_angMeasureR2 hPQ hRQ
      have h2' := sinDeg_angMeasureR2 hPQ hRQ
      have hpy := Real.sin_sq_add_cos_sq (GeoLib.degToRad (angMeasureR2 P Q R))
      unfold GeoLib.cosDeg at h1'; unfold GeoLib.sinDeg at h2'
      rw [h1', h2'] at hpy; dsimp [c, s]; linarith
    set sgn : ℝ := if 0 < vcross (vsub U V) (vsub S V) then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    set X : R2 := (V.1 + c * e1x - sgn * s * e1y, V.2 + c * e1y + sgn * s * e1x)
    have hXV_sq : (distR2 X V) ^ 2 = 1 := by
      rw [distR2_sq]; dsimp [X]
      linear_combination (c ^ 2 + sgn ^ 2 * s ^ 2) * he1 + s ^ 2 * hsgn_sq + hcs
    have hXV_dist : distR2 X V = 1 := by nlinarith [distR2_nonneg X V]
    have hXV : X ≠ V := fun h => by rw [h, distR2_self] at hXV_dist; norm_num at hXV_dist
    have hdot_XU : vdot (vsub X V) (vsub U V) = c * rVU := by
      unfold vdot vsub; dsimp [X, e1x, e1y]
      have hsq : (U.1 - V.1) ^ 2 + (U.2 - V.2) ^ 2 = rVU ^ 2 := (distR2_sq U V).symm
      field_simp [ne_of_gt hrVU]
      linear_combination c * hsq
    have hcr_XU : vcross (vsub U V) (vsub X V) = sgn * s * rVU := by
      unfold vcross vsub; dsimp [X, e1x, e1y]
      have hsq : (U.1 - V.1) ^ 2 + (U.2 - V.2) ^ 2 = rVU ^ 2 := (distR2_sq U V).symm
      field_simp [ne_of_gt hrVU]
      linear_combination sgn * s * hsq
    refine ⟨X, ⟨hXV, hVU, hPQ, Ne.symm hRQ, ?_⟩, ?_, hXV⟩
    · change angMeasureR2 X V U = angMeasureR2 P Q R
      rw [angMeasureR2_eq_iff_cos_eq hXV (Ne.symm hVU) hPQ hRQ]
      unfold cosAngleVal; rw [hdot_XU, hXV_dist, one_mul]
      change c * rVU / rVU = c; field_simp [ne_of_gt hrVU]
    · change sameSideR2 X S (lineOfR2 V U)
      rw [sameSideR2_lineOf_iff hVU, hcr_XU]
      have hcS : vcross (vsub U V) (vsub S V) ≠ 0 := h1
      dsimp [sgn]
      split_ifs with hpos
      · have : 0 < 1 * s * rVU := by positivity
        exact mul_pos this hpos
      · have hneg : vcross (vsub U V) (vsub S V) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hcS
        have : -1 * s * rVU < 0 := by nlinarith [hs_pos, hrVU]
        nlinarith only [this, hneg]

end GeoLib.Model.R2
