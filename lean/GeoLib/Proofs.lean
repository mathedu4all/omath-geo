import GeoLib.Builtins
import GeoLib.Statements

/-!
# GeoLib.Proofs — Deterministically Compiled Lean 4 Proofs (183/183)

Auto-generated from lib/theorems/*.thm. Do not edit manually.
-/

namespace GeoLib.Proofs

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem proof_all_circles_similar {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (O1 : Pt) (O2 : Pt) (A : Pt) (B : Pt)
    (h1 : (GeoLib.isCentre O1 W1))
    (h2 : (GeoLib.isCentre O2 W2))
    (h3 : (GeoLib.onCircle A W1))
    (h4 : (GeoLib.onCircle B W2))
    : (GeoLib.simCircle W1 W2) := by
    obtain ⟨T, h_T_trans, h_T_iso, h_T⟩ := GeoLib.Builtins.exists_translation O1 O2
    obtain ⟨A1, h_A1⟩ := GeoLib.Builtins.exists_image_point T A
    obtain ⟨WT, h_WT⟩ := GeoLib.Builtins.exists_image_circle T W1
    have s0 : (GeoLib.onCircle A1 WT) := (GeoLib.Statements.image_circle_onCircle_transfer T W1 WT A A1 h_WT h_A1 h3)
    have s1 : (GeoLib.isCentre O2 WT) := (GeoLib.Statements.image_circle_center T W1 WT O1 O2 h_WT h_T h1)
    obtain ⟨H, h_H⟩ := GeoLib.Builtins.exists_positive_homothety O2 A1 B (Ne.symm (GeoLib.Builtins.onCircle_ne_centre s0 s1)) (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h4 h2))
    obtain ⟨A2, h_A2⟩ := GeoLib.Builtins.exists_image_point H A1
    obtain ⟨O2h, h_O2h⟩ := GeoLib.Builtins.exists_image_point H O2
    obtain ⟨WD, h_WD⟩ := GeoLib.Builtins.exists_image_circle H WT
    have s2 : (GeoLib.onCircle A2 WD) := (GeoLib.Statements.image_circle_onCircle_transfer H WT WD A1 A2 h_WD h_A2 s0)
    have s3 : (GeoLib.isCentre O2h WD) := (GeoLib.Statements.image_circle_center H WT WD O2 O2h h_WD h_O2h s1)
    have s4 : (GeoLib.same_point O2 O2h) := (Eq.symm (GeoLib.Statements.radius_homothety_center_fixed H O2 A1 B O2h h_H h_O2h))
    have s5 : (GeoLib.isCentre O2 WD) := by
      have h_sub := s3
      have h_eq_ := s4
      unfold GeoLib.same_point at h_eq_
      first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
    have s6 : (GeoLib.cong A2 O2 B O2) := (GeoLib.Statements.radius_homothety_preserves_radius H O2 A1 B A2 h_H h_A2)
    have s7 : (GeoLib.sameCircle W2 WD) := (GeoLib.Statements.sameCircle_from_equal_center_radii O2 B A2 W2 WD h2 s5 h4 s2 (GeoLib.Builtins.cong_symm s6))
    obtain ⟨U, h_U⟩ := GeoLib.Builtins.exists_compose_transform H T
    have s8 : (GeoLib.circleImage WD U W1) := (GeoLib.Statements.circle_image_compose U H T W1 WT WD h_U h_WT h_WD)
    have s9 : (GeoLib.circleImage W2 U W1) := (GeoLib.Statements.circle_image_sameCircle_transfer U W1 WD W2 s8 (GeoLib.Builtins.sameCircle_symm s7))
    have s10 : (GeoLib.simCircle W1 W2) := (GeoLib.Statements.image_circle_is_similar U W1 W2 s9)
    exact s10

theorem proof_angle_bisector_point_off_side {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (C : Pt) (L : EuclidGeom.Line Pt)
    (h1 : (GeoLib.isAngleBisector L A B C))
    (h2 : (GeoLib.onLine P L))
    (h3 : (¬ (GeoLib.same_point P B)))
    : (GeoLib.ncoll P B A) := by
    have n0 : (GeoLib.ncoll A B C) := (GeoLib.Statements.angle_bisector_ncoll L A B C h1)
    have e1 : (GeoLib.onLine B L) := (GeoLib.Statements.angle_bisector_def L A B C h1)
    by_cases h_em : (GeoLib.coll A B P)
    · have c1 := h_em
      have a1 : (GeoLib.onLine A L) := (GeoLib.Statements.line_membership_from_collinear L P B A h2 e1 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 c1))) h3)
      have a2 : (GeoLib.eqangle A B A A B C) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Statements.angle_bisector_property_angle_equal A A B C L (Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.isAngleBisector_ncoll h1))) h1 a1))
      have a6 : (¬ (GeoLib.same_point A B)) := ((GeoLib.Statements.ncoll_distinct A B C (GeoLib.Builtins.isAngleBisector_ncoll h1))).1
      have a3 : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A B (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.isAngleBisector_ncoll h1)))
      have a4 : ((EuclidGeom.angMeasure A B A) = (0 : ℝ)) := (GeoLib.Statements.zero_angle_collinear A B A (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.not_between_self A B) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.isAngleBisector_ncoll h1))) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.isAngleBisector_ncoll h1)))))
      have a5 : (GeoLib.gt (EuclidGeom.angMeasure A B C) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range A B C (GeoLib.Builtins.isAngleBisector_ncoll h1))).1
      exact False.elim (by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos a5
        have h_z_ : ((EuclidGeom.angMeasure A B C) - (0 : ℝ)) = (0 : ℝ) := by
          have a2 := GeoLib.Builtins.eqangle_eq a2
          linear_combination (-1 : ℝ) * a2 + (1 : ℝ) * a4
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)
    · have c2 := h_em
      exact (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 c2)))

theorem proof_angle_bisector_unique {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (C : Pt) (L : EuclidGeom.Line Pt)
    (h1 : (GeoLib.isAngleBisector L A B C))
    (h2 : (GeoLib.eqangle A B P C B P))
    (h3 : (GeoLib.interior P A B C))
    : (GeoLib.onLine P L) := by
    obtain ⟨Q, h_Q_1, h_Q_2⟩ := GeoLib.Builtins.exists_point_on_line_ne L B (GeoLib.Builtins.validLine_of_isAngleBisector h1)
    have s1 : (GeoLib.onLine B L) := (GeoLib.Statements.angle_bisector_def L A B C h1)
    have s2 : (GeoLib.eqangle A B Q C B Q) := (GeoLib.Statements.angle_bisector_property_angle_equal Q A B C L (Ne.symm h_Q_2) h1 h_Q_1)
    have s3 : (GeoLib.coll B P Q) := (GeoLib.Statements.angle_bisector_ray_unique A B C P Q h2 s2 (GeoLib.Builtins.isAngleBisector_ncoll h1))
    have s4 : (GeoLib.onLine P L) := (GeoLib.Statements.line_membership_from_collinear L B Q P s1 h_Q_1 (GeoLib.Builtins.coll_swap_23 s3) (Ne.symm h_Q_2))
    exact s4

theorem proof_circles_common_diameter_equal {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (O1 : Pt) (O2 : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O1 W1))
    (h2 : (GeoLib.isCentre O2 W2))
    (h3 : (GeoLib.midp O1 A B))
    (h4 : (GeoLib.midp O2 A B))
    (h5 : (GeoLib.onCircle A W1))
    (h6 : (GeoLib.onCircle A W2))
    : (GeoLib.sameCircle W1 W2) := by
    have s1 : (GeoLib.same_point O1 O2) := (GeoLib.Statements.midpoint_unique O1 O2 A B h3 h4)
    have s2 : (GeoLib.isCentre O1 W2) := by
      have h_sub := h2
      have h_eq_ := s1
      unfold GeoLib.same_point at h_eq_
      first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
    have s3 : (GeoLib.sameCircle W1 W2) := (GeoLib.Statements.sameCircle_from_common_center_point O1 A W1 W2 h1 s2 h5 h6)
    exact s3

theorem proof_circumcircle_from_center_point {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (O : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCircumcenter O A B C))
    (h2 : (GeoLib.isCentre O W))
    (h3 : (GeoLib.onCircle A W))
    : (GeoLib.circumcircleOf W A B C) := by
    have s0 : (GeoLib.ncoll A B C) := ((GeoLib.Statements.circumcenter_def O A B C h1)).1
    have s1 : (GeoLib.cong A O B O) := (((GeoLib.Statements.circumcenter_def O A B C h1)).2).1
    have s2 : (GeoLib.cong A O C O) := (((GeoLib.Statements.circumcenter_def O A B C h1)).2).2
    have s3 : (GeoLib.onCircle B W) := (GeoLib.Statements.circle_radius_onCircle O A B W h2 h3 (GeoLib.Builtins.cong_swap_rhs s1))
    have s4 : (GeoLib.onCircle C W) := (GeoLib.Statements.circle_radius_onCircle O A C W h2 h3 (GeoLib.Builtins.cong_swap_rhs s2))
    have s5 : (GeoLib.circumcircleOf W A B C) := (GeoLib.Statements.circumcircle_intro A B C W s0 h3 s3 s4)
    exact s5

theorem proof_collinear_point_off_line {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (P : Pt) (Q : Pt) (A : Pt) (D : Pt)
    (h1 : (GeoLib.ncoll P Q A))
    (h2 : (GeoLib.coll A P D))
    (h3 : (GeoLib.gt (EuclidGeom.segLen D P) (0 : ℝ)))
    : (GeoLib.ncoll D P Q) := by
    by_cases h_em : (GeoLib.coll D P Q)
    · have c1 := h_em
      have k1 : (GeoLib.coll A P Q) := (GeoLib.Builtins.coll_swap_12 (GeoLib.Statements.collinear_transitive P D A Q (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h2)) (GeoLib.Builtins.coll_swap_12 c1) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne h3)))))
      exact False.elim ((GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h1)) k1)
    · have c2 := h_em
      exact c2

theorem proof_collinear_violates_triangle_inequality {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.coll A B C))
    (h2 : (GeoLib.gt ((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) (EuclidGeom.segLen A C)))
    (h3 : (GeoLib.gt ((EuclidGeom.segLen B C) + (EuclidGeom.segLen A C)) (EuclidGeom.segLen A B)))
    : (GeoLib.ge (EuclidGeom.segLen B C) ((EuclidGeom.segLen A B) + (EuclidGeom.segLen A C))) := by
    rcases GeoLib.Builtins.coll_three_between h1 with c1 | c2 | c3
    · have a1 : (((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) = (EuclidGeom.segLen A C)) := (GeoLib.Statements.segment_sum_split A B C c1)
      exact False.elim (GeoLib.Builtins.gt_eq_false h2 a1)
    · have b1 : (((EuclidGeom.segLen A C) + (EuclidGeom.segLen B A)) = (EuclidGeom.segLen B C)) := by
        have h_raw := (GeoLib.Statements.segment_sum_split C A B (GeoLib.Builtins.between_inclusive_symm c2))
        try rw [GeoLib.Builtins.segLen_comm B A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm B A]
        try rw [GeoLib.Builtins.segLen_comm C A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.segLen_comm C B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm C B]
        linear_combination h_raw
      have b2 : (GeoLib.ge (EuclidGeom.segLen B C) ((EuclidGeom.segLen A B) + (EuclidGeom.segLen A C))) := by
        have h_eq_ge_ : (((EuclidGeom.segLen A B) + (EuclidGeom.segLen A C))) = ((EuclidGeom.segLen B C)) := by
          try rw [GeoLib.Builtins.segLen_comm B A] at b1
          try rw [GeoLib.Builtins.segLen_comm B A]
          linear_combination (1 : ℝ) * b1
        exact le_of_eq h_eq_ge_
      exact b2
    · have e1 : (((EuclidGeom.segLen B C) + (EuclidGeom.segLen C A)) = (EuclidGeom.segLen B A)) := (GeoLib.Statements.segment_sum_split B C A (GeoLib.Builtins.between_inclusive_symm c3))
      exact False.elim (by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos h3
        have h_z_ : (((EuclidGeom.segLen B C) + (EuclidGeom.segLen A C)) - (EuclidGeom.segLen A B)) = (0 : ℝ) := by
          try rw [GeoLib.Builtins.segLen_comm B A] at e1
          try rw [GeoLib.Builtins.segLen_comm B A]
          try rw [GeoLib.Builtins.segLen_comm C A] at e1
          try rw [GeoLib.Builtins.segLen_comm C A]
          linear_combination (1 : ℝ) * e1
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)

theorem proof_congruent_central_angles_imply_equal_arcs {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (O1 : Pt) (O2 : Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.congCircle W1 W2))
    (h2 : (GeoLib.isCentre O1 W1))
    (h3 : (GeoLib.isCentre O2 W2))
    (h4 : (GeoLib.onCircle A W1))
    (h5 : (GeoLib.onCircle B W1))
    (h6 : (GeoLib.onCircle C W2))
    (h7 : (GeoLib.onCircle D W2))
    (h8 : (GeoLib.ccw O1 A B))
    (h9 : (GeoLib.ccw O2 C D))
    (h10 : (GeoLib.eqangle A O1 B C O2 D))
    : ((EuclidGeom.arcMeasure W1 A B) = (EuclidGeom.arcMeasure W2 C D)) := by
    have d1 : ((EuclidGeom.dangMeasure A O1 B) = (EuclidGeom.angMeasure A O1 B)) := (GeoLib.Statements.directed_angle_projection A O1 B (GeoLib.Builtins.onCircle_ne_centre h4 h2) (GeoLib.Builtins.onCircle_ne_centre h5 h2) h8)
    have d2 : ((EuclidGeom.dangMeasure C O2 D) = (EuclidGeom.angMeasure C O2 D)) := (GeoLib.Statements.directed_angle_projection C O2 D (GeoLib.Builtins.onCircle_ne_centre h6 h3) (GeoLib.Builtins.onCircle_ne_centre h7 h3) h9)
    have c1 : ((EuclidGeom.arcMeasure W1 A B) = (EuclidGeom.dangMeasure A O1 B)) := (GeoLib.Statements.central_angle_def O1 A B W1 h2 h4 h5)
    have c2 : ((EuclidGeom.arcMeasure W2 C D) = (EuclidGeom.dangMeasure C O2 D)) := (GeoLib.Statements.central_angle_def O2 C D W2 h3 h6 h7)
    have q1 : ((EuclidGeom.arcMeasure W1 A B) = (EuclidGeom.arcMeasure W2 C D)) := by
      have h10 := GeoLib.Builtins.eqangle_eq h10
      linear_combination (1 : ℝ) * h10 + (1 : ℝ) * d1 + (-1 : ℝ) * d2 + (1 : ℝ) * c1 + (-1 : ℝ) * c2
    exact q1

theorem proof_equal_arcs_imply_congruent_central_angles {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (O1 : Pt) (O2 : Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.congCircle W1 W2))
    (h2 : (GeoLib.isCentre O1 W1))
    (h3 : (GeoLib.isCentre O2 W2))
    (h4 : (GeoLib.onCircle A W1))
    (h5 : (GeoLib.onCircle B W1))
    (h6 : (GeoLib.onCircle C W2))
    (h7 : (GeoLib.onCircle D W2))
    (h8 : (GeoLib.ccw O1 A B))
    (h9 : (GeoLib.ccw O2 C D))
    (h10 : ((EuclidGeom.arcMeasure W1 A B) = (EuclidGeom.arcMeasure W2 C D)))
    : (GeoLib.eqangle A O1 B C O2 D) := by
    have d1 : ((EuclidGeom.dangMeasure A O1 B) = (EuclidGeom.angMeasure A O1 B)) := (GeoLib.Statements.directed_angle_projection A O1 B (GeoLib.Builtins.onCircle_ne_centre h4 h2) (GeoLib.Builtins.onCircle_ne_centre h5 h2) h8)
    have d2 : ((EuclidGeom.dangMeasure C O2 D) = (EuclidGeom.angMeasure C O2 D)) := (GeoLib.Statements.directed_angle_projection C O2 D (GeoLib.Builtins.onCircle_ne_centre h6 h3) (GeoLib.Builtins.onCircle_ne_centre h7 h3) h9)
    have c1 : ((EuclidGeom.arcMeasure W1 A B) = (EuclidGeom.dangMeasure A O1 B)) := (GeoLib.Statements.central_angle_def O1 A B W1 h2 h4 h5)
    have c2 : ((EuclidGeom.arcMeasure W2 C D) = (EuclidGeom.dangMeasure C O2 D)) := (GeoLib.Statements.central_angle_def O2 C D W2 h3 h6 h7)
    have q1 : (GeoLib.eqangle A O1 B C O2 D) := by
      refine ⟨(GeoLib.Builtins.onCircle_ne_centre h4 h2), (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h5 h2)), (GeoLib.Builtins.onCircle_ne_centre h6 h3), (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h7 h3)), ?_⟩
      linear_combination (1 : ℝ) * h10 + (-1 : ℝ) * d1 + (1 : ℝ) * d2 + (-1 : ℝ) * c1 + (1 : ℝ) * c2
    exact q1

theorem proof_equal_arcs_imply_congruent_chords {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (O1 : Pt) (O2 : Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.congCircle W1 W2))
    (h2 : (GeoLib.isCentre O1 W1))
    (h3 : (GeoLib.isCentre O2 W2))
    (h4 : (GeoLib.onCircle A W1))
    (h5 : (GeoLib.onCircle B W1))
    (h6 : (GeoLib.onCircle C W2))
    (h7 : (GeoLib.onCircle D W2))
    (h8 : ((EuclidGeom.arcMeasure W1 A B) = (EuclidGeom.arcMeasure W2 C D)))
    (h9 : (GeoLib.ccw O1 A B))
    (h10 : (GeoLib.ccw O2 C D))
    : (GeoLib.cong A B C D) := by
    have d1 : ((EuclidGeom.dangMeasure A O1 B) = (EuclidGeom.angMeasure A O1 B)) := (GeoLib.Statements.directed_angle_projection A O1 B (GeoLib.Builtins.onCircle_ne_centre h4 h2) (GeoLib.Builtins.onCircle_ne_centre h5 h2) h9)
    have d2 : ((EuclidGeom.dangMeasure C O2 D) = (EuclidGeom.angMeasure C O2 D)) := (GeoLib.Statements.directed_angle_projection C O2 D (GeoLib.Builtins.onCircle_ne_centre h6 h3) (GeoLib.Builtins.onCircle_ne_centre h7 h3) h10)
    have c1 : ((EuclidGeom.arcMeasure W1 A B) = (EuclidGeom.dangMeasure A O1 B)) := (GeoLib.Statements.central_angle_def O1 A B W1 h2 h4 h5)
    have c2 : ((EuclidGeom.arcMeasure W2 C D) = (EuclidGeom.dangMeasure C O2 D)) := (GeoLib.Statements.central_angle_def O2 C D W2 h3 h6 h7)
    have a1 : (GeoLib.eqangle A O1 B C O2 D) := by
      refine ⟨(GeoLib.Builtins.onCircle_ne_centre h4 h2), (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h5 h2)), (GeoLib.Builtins.onCircle_ne_centre h6 h3), (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h7 h3)), ?_⟩
      linear_combination (1 : ℝ) * h8 + (-1 : ℝ) * c1 + (1 : ℝ) * c2 + (-1 : ℝ) * d1 + (1 : ℝ) * d2
    have r1 : (GeoLib.cong A O1 C O2) := (GeoLib.Statements.equal_radius_from_congCircle W1 W2 O1 O2 A C h1 h2 h3 h4 h6)
    have r2 : (GeoLib.cong B O1 D O2) := (GeoLib.Statements.equal_radius_from_congCircle W1 W2 O1 O2 B D h1 h2 h3 h5 h7)
    have t1 : (GeoLib.congtri A B O1 C D O2) := (GeoLib.Builtins.congtri_swap_23 (GeoLib.Builtins.congtri_swap_12 (GeoLib.Statements.congruent_triangle_judgment_sas O1 A B O2 C D (GeoLib.Builtins.ccw_ncoll h9) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs r1)) a1 (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs r2)))))
    have q1 : (GeoLib.cong A B C D) := ((GeoLib.Statements.congruent_triangle_property_line_equal A B O1 C D O2 t1)).1
    exact q1

theorem proof_equidistant_point_distinct {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (P : Pt) (A : Pt) (B : Pt)
    (h1 : (GeoLib.cong A P B P))
    (h2 : (¬ (GeoLib.same_point A B)))
    : (¬ (GeoLib.same_point P A)) := by
    have s0 : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A B h2)
    by_cases h_em : (GeoLib.same_point A P)
    · have c1 := h_em
      have s1 : ((EuclidGeom.segLen A B) = (0 : ℝ)) := by
        have h_z_0 := GeoLib.Builtins.same_point_segLen_zero c1
        have h_speq_1 : A = P := c1
        have h_speqs_2 : P = A := c1.symm
        have h_self_3 := GeoLib.Builtins.segLen_self P
        have h_sp_4 := h1
        rw [h_speq_1] at h_sp_4
        have h_sp_6 := h_z_0
        rw [h_speq_1] at h_sp_6
        have h_sp_8 := h1
        rw [h_speqs_2] at h_sp_8
        have h_sp_10 := h_z_0
        rw [h_speqs_2] at h_sp_10
        unfold GeoLib.cong at h_sp_8
        try rw [GeoLib.Builtins.segLen_comm B A] at h_sp_8
        try rw [GeoLib.Builtins.segLen_comm B A] at h_sp_10
        try rw [GeoLib.Builtins.segLen_comm B A]
        linear_combination (-1 : ℝ) * h_sp_8 + (1 : ℝ) * h_sp_10
      exact False.elim (GeoLib.Builtins.gt_eq_false (GeoLib.Builtins.ne_gt_segLen_zero h2) s1)
    · have c2 := h_em
      exact (Ne.symm c2)

theorem proof_excenter_off_line {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (F : Pt) (L1 : EuclidGeom.Line Pt) (L2 : EuclidGeom.Line Pt) (E : Pt)
    (h1 : (GeoLib.between B A D))
    (h2 : (GeoLib.isAngleBisector L1 C A D))
    (h3 : (GeoLib.onLine E L1))
    (h4 : (GeoLib.between B C F))
    (h5 : (GeoLib.isAngleBisector L2 A C F))
    (h6 : (GeoLib.onLine E L2))
    : (GeoLib.ncoll E A B) := by
    have n1 : (GeoLib.ncoll A C D) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Statements.angle_bisector_ncoll L1 C A D h2))
    have n2 : (¬ (GeoLib.same_point A B)) := (Ne.symm (GeoLib.Statements.between_left_distinct B A D h1))
    have n3 : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A B (Ne.symm (GeoLib.Builtins.between_ne_12 h1)))
    have n4 : (GeoLib.ncoll A B C) := (proof_collinear_point_off_line B C A A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.isAngleBisector_ncoll h2) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h1))) (Ne.symm (GeoLib.Builtins.between_ne_12 h1))))) (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.between_ne_12 h1))))
    have n5 : (¬ (GeoLib.same_point A C)) := ((GeoLib.Statements.ncoll_distinct A C B (GeoLib.Builtins.ncoll_swap_23 n4))).1
    have n6 : (GeoLib.gt (EuclidGeom.segLen A C) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A C (Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.isAngleBisector_ncoll h2))))
    by_cases h_em : (GeoLib.same_point A E)
    · have c1 := h_em
      have ea0 : (GeoLib.cong A C C E) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.length_same_point_extend A E C c1))
      have ea1 : (GeoLib.gt (EuclidGeom.segLen C E) (0 : ℝ)) := by
        have h_diff : ((EuclidGeom.segLen C E) - (0 : ℝ)) = ((EuclidGeom.segLen A C) - (0 : ℝ)) := by
          unfold GeoLib.cong at ea0
          linear_combination (-1 : ℝ) * ea0
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos n6)
      have ea2 : (¬ (GeoLib.same_point C E)) := (GeoLib.Statements.positive_length_distinct C E (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm c1) (Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.isAngleBisector_ncoll h2)))))))
      have ea3 : (GeoLib.ncoll A C E) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (proof_angle_bisector_point_off_side E A C F L2 h5 h6 (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm c1) (Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.isAngleBisector_ncoll h2))))))))
      have ea4 : (GeoLib.coll A C E) := (GeoLib.Builtins.coll_swap_23 (GeoLib.Statements.same_point_collinear A E C c1))
      exact False.elim (ea3 ea4)
    · have c2 := h_em
      have p4 : (GeoLib.ncoll A D E) := (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (proof_angle_bisector_point_off_side E D A C L1 (GeoLib.Builtins.isAngleBisector_symm h2) h3 (Ne.symm c2))))
      have q0 : (GeoLib.ncoll A B E) := (proof_collinear_point_off_line B E A A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 p4)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h1))) (Ne.symm (GeoLib.Builtins.between_ne_12 h1))))) (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.between_ne_12 h1))))
      exact (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 q0))

theorem proof_image_circle_chord_transfer {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (T : EuclidGeom.Transform Pt) (W : EuclidGeom.Circle Pt) (W1 : EuclidGeom.Circle Pt) (A : Pt) (B : Pt) (A1 : Pt) (B1 : Pt)
    (h1 : (GeoLib.circleImage W1 T W))
    (h2 : (GeoLib.pointImage A1 T A))
    (h3 : (GeoLib.pointImage B1 T B))
    (h4 : (GeoLib.onCircle A W))
    (h5 : (GeoLib.onCircle B W))
    : ((GeoLib.onCircle A1 W1) ∧ (GeoLib.onCircle B1 W1)) := by
    have s0 : (GeoLib.onCircle A1 W1) := (GeoLib.Statements.image_circle_onCircle_transfer T W W1 A A1 h1 h2 h4)
    have s1 : (GeoLib.onCircle B1 W1) := (GeoLib.Statements.image_circle_onCircle_transfer T W W1 B B1 h1 h3 h5)
    exact ⟨s0, s1⟩

theorem proof_congruent_triangle_judgment_asa {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.eqangle B A C E D F))
    (h2 : (GeoLib.cong A B D E))
    (h3 : (GeoLib.eqangle A B C D E F))
    (h4 : (GeoLib.ncoll A B C))
    : (GeoLib.congtri A B C D E F) := by
    have n1 : (GeoLib.gt (EuclidGeom.angMeasure B A C) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range B A C (GeoLib.Builtins.ncoll_swap_12 h4))).1
    have n2 : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure B A C)) := ((GeoLib.Statements.noncollinear_angle_range B A C (GeoLib.Builtins.ncoll_swap_12 h4))).2
    have n3 : (GeoLib.gt (EuclidGeom.angMeasure E D F) (0 : ℝ)) := by
      have h_diff : ((EuclidGeom.angMeasure E D F) - (0 : ℝ)) = ((EuclidGeom.angMeasure B A C) - (0 : ℝ)) := by
        have h1 := GeoLib.Builtins.eqangle_eq h1
        linear_combination (-1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos n1)
    have n4 : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure E D F)) := by
      have h_diff : ((180 : ℝ) - (EuclidGeom.angMeasure E D F)) = ((180 : ℝ) - (EuclidGeom.angMeasure B A C)) := by
        have h1 := GeoLib.Builtins.eqangle_eq h1
        linear_combination (1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos n2)
    have n5 : (GeoLib.ncoll D E F) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Statements.angle_range_noncollinear E D F n3 n4))
    rcases GeoLib.Builtins.segLen_trichotomy A C D F with c1 | c2 | c3
    · have u1 : (GeoLib.congtri A B C D E F) := (GeoLib.Statements.congruent_triangle_judgment_sas A B C D E F h4 h2 h1 c1)
      exact u1
    · obtain ⟨G, h_G_1, h_G_2⟩ := GeoLib.Builtins.exists_point_on_segment_len A C D F c2 (GeoLib.Builtins.eqangle_ne_56 h1)
      have t1 : (GeoLib.congtri A B G D E F) := (GeoLib.Statements.congruent_triangle_judgment_sas A B G D E F (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 h4) h_G_1)) h2 (by
          have h_base_ := GeoLib.Builtins.eqangle_eq h1
          refine ⟨(GeoLib.Builtins.eqangle_ne_12 h1), (GeoLib.Builtins.between_ne_12 h_G_1), (GeoLib.Builtins.eqangle_ne_45 h1), (GeoLib.Builtins.eqangle_ne_56 h1), ?_⟩
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm F D E] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm G A B]
          try rw [GeoLib.Builtins.angMeasure_comm F D E]
          have h_rw1_ := (GeoLib.Builtins.ang_ray_between_left B h_G_1)
          try rw [GeoLib.Builtins.angMeasure_comm G A B] at h_rw1_
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_rw1_
          try rw [h_rw1_] at h_base_
          try rw [← h_rw1_] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm G A B] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm F D E] at h_base_
          exact h_base_) h_G_2)
      have t2 : (GeoLib.eqangle A B G D E F) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 B A G E D F (GeoLib.Builtins.eqangle_ne_12 h1) (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h4)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_G_1))))) (GeoLib.Builtins.eqangle_ne_45 h1) (GeoLib.Builtins.eqangle_ne_56 h3) (GeoLib.Builtins.congtri_swap_12 t1))
      have t2b : (GeoLib.interior G A B C) := (GeoLib.Statements.interior_from_segment_point B A C G (GeoLib.Builtins.ncoll_swap_12 h4) h_G_1)
      have t3 : ((EuclidGeom.angMeasure A B C) = ((EuclidGeom.angMeasure A B G) + (EuclidGeom.angMeasure G B C))) := (GeoLib.Statements.angle_sum_split A B C G t2b)
      have t3b : (GeoLib.gt (EuclidGeom.angMeasure C B G) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range C B G (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h4)) (GeoLib.Builtins.between_symm h_G_1))))).1
      have t4 : (GeoLib.gt (EuclidGeom.angMeasure A B C) (EuclidGeom.angMeasure A B G)) := by
        have h_diff : ((EuclidGeom.angMeasure A B C) - (EuclidGeom.angMeasure A B G)) = ((EuclidGeom.angMeasure C B G) - (0 : ℝ)) := by
          try rw [GeoLib.Builtins.angMeasure_comm G B C] at t3
          try rw [GeoLib.Builtins.angMeasure_comm G B C]
          linear_combination (1 : ℝ) * t3
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos t3b)
      exact False.elim (by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos t4
        have h_z_ : ((EuclidGeom.angMeasure A B C) - (EuclidGeom.angMeasure A B G)) = (0 : ℝ) := by
          have t2 := GeoLib.Builtins.eqangle_eq t2
          have h3 := GeoLib.Builtins.eqangle_eq h3
          linear_combination (-1 : ℝ) * t2 + (1 : ℝ) * h3
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)
    · obtain ⟨H, h_H_1, h_H_2⟩ := GeoLib.Builtins.exists_point_on_segment_len D F A C c3 (GeoLib.Builtins.eqangle_ne_23 h1)
      have v1 : (GeoLib.congtri A B C D E H) := (GeoLib.Builtins.congtri_symm (GeoLib.Statements.congruent_triangle_judgment_sas D E H A B C (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 n5) h_H_1)) (GeoLib.Builtins.cong_symm h2) (by
          have h_base_ := GeoLib.Builtins.eqangle_eq (GeoLib.Builtins.eqangle_symm h1)
          refine ⟨(GeoLib.Builtins.eqangle_ne_45 h1), (GeoLib.Builtins.between_ne_12 h_H_1), (GeoLib.Builtins.eqangle_ne_12 h1), (GeoLib.Builtins.eqangle_ne_23 h1), ?_⟩
          try rw [GeoLib.Builtins.angMeasure_comm F D E] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm H D E]
          try rw [GeoLib.Builtins.angMeasure_comm C A B]
          have h_rw1_ := (GeoLib.Builtins.ang_ray_between_left E h_H_1)
          try rw [GeoLib.Builtins.angMeasure_comm H D E] at h_rw1_
          try rw [GeoLib.Builtins.angMeasure_comm F D E] at h_rw1_
          try rw [h_rw1_] at h_base_
          try rw [← h_rw1_] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm H D E] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_base_
          exact h_base_) h_H_2))
      have v2 : (GeoLib.eqangle A B C D E H) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 B A C E D H (GeoLib.Builtins.eqangle_ne_12 h1) (GeoLib.Builtins.eqangle_ne_23 h3) (GeoLib.Builtins.eqangle_ne_45 h1) (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 n5)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_H_1))))) (GeoLib.Builtins.congtri_swap_12 v1))
      have v2b : (GeoLib.interior H D E F) := (GeoLib.Statements.interior_from_segment_point E D F H (GeoLib.Builtins.ncoll_swap_12 n5) h_H_1)
      have v3 : ((EuclidGeom.angMeasure D E F) = ((EuclidGeom.angMeasure D E H) + (EuclidGeom.angMeasure H E F))) := (GeoLib.Statements.angle_sum_split D E F H v2b)
      have v3b : (GeoLib.gt (EuclidGeom.angMeasure F E H) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range F E H (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 n5)) (GeoLib.Builtins.between_symm h_H_1))))).1
      have v4 : (GeoLib.gt (EuclidGeom.angMeasure D E F) (EuclidGeom.angMeasure D E H)) := by
        have h_diff : ((EuclidGeom.angMeasure D E F) - (EuclidGeom.angMeasure D E H)) = ((EuclidGeom.angMeasure F E H) - (0 : ℝ)) := by
          try rw [GeoLib.Builtins.angMeasure_comm H E F] at v3
          try rw [GeoLib.Builtins.angMeasure_comm H E F]
          linear_combination (1 : ℝ) * v3
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos v3b)
      exact False.elim (by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos v4
        have h_z_ : ((EuclidGeom.angMeasure D E F) - (EuclidGeom.angMeasure D E H)) = (0 : ℝ) := by
          have v2 := GeoLib.Builtins.eqangle_eq v2
          have h3 := GeoLib.Builtins.eqangle_eq h3
          linear_combination (1 : ℝ) * v2 + (-1 : ℝ) * h3
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)

theorem proof_isosceles_triangle_judgment_angle_equal {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.eqangle A B C A C B))
    (h2 : (GeoLib.ncoll A B C))
    : (GeoLib.cong A B A C) := by
    have s1 : (GeoLib.cong B C B C) := GeoLib.Builtins.segment_reflexive B C
    have s2 : (GeoLib.eqangle A B C A C B) := by
      refine ⟨(GeoLib.Builtins.eqangle_ne_12 h1), (GeoLib.Builtins.eqangle_ne_23 h1), (GeoLib.Builtins.eqangle_ne_45 h1), (Ne.symm (GeoLib.Builtins.eqangle_ne_23 h1)), ?_⟩
      have h1 := GeoLib.Builtins.eqangle_eq h1
      linear_combination (1 : ℝ) * h1
    have s3 : (GeoLib.congtri A B C A C B) := (GeoLib.Builtins.congtri_swap_12 (GeoLib.Builtins.congtri_swap_23 (proof_congruent_triangle_judgment_asa B C A C B A (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs h1)) (GeoLib.Builtins.cong_swap_rhs s1) (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_symm h1))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h2)))))
    have s4 : (GeoLib.cong A B A C) := ((GeoLib.Statements.congruent_triangle_property_line_equal A B C A C B s3)).1
    exact s4

theorem proof_equiangular_triangle_equilateral {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.eqangle A B C A C B))
    : (GeoLib.cong A B A C) := by
    have s1 : (GeoLib.cong A B A C) := (proof_isosceles_triangle_judgment_angle_equal A B C h2 h1)
    exact s1

theorem proof_circle_three_distinct_noncollinear {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O : Pt) (W : EuclidGeom.Circle Pt) (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle B W))
    (h4 : (GeoLib.onCircle C W))
    (h5 : (¬ (GeoLib.same_point A B)))
    (h6 : (¬ (GeoLib.same_point A C)))
    (h7 : (¬ (GeoLib.same_point B C)))
    : (GeoLib.ncoll A B C) := by
    by_cases h_em : (GeoLib.coll A B C)
    · have c1 := h_em
      have s1 : ((GeoLib.same_point A C) ∨ (GeoLib.same_point B C)) := (GeoLib.Statements.line_circle_two_points W A B C h5 c1 h2 h3 h4)
      exact False.elim (Or.elim s1 (fun _oc0 => h6 _oc0) (fun _oc0r => h7 _oc0r))
    · have c2 := h_em
      exact c2

theorem proof_linear_pair_perpendicular {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (P : Pt) (C : Pt) (B : Pt)
    (h1 : (GeoLib.between A P C))
    (h2 : (GeoLib.ncoll A P B))
    (h3 : (GeoLib.eqangle A P B B P C))
    : (GeoLib.perp (EuclidGeom.lineOf B P) (EuclidGeom.lineOf A C)) := by
    have s1 : (((EuclidGeom.angMeasure A P B) + (EuclidGeom.angMeasure B P C)) = (180 : ℝ)) := (GeoLib.Statements.straight_angle A P C B h1 h2)
    have s2 : ((EuclidGeom.angMeasure B P A) = (90 : ℝ)) := by
      have h3 := GeoLib.Builtins.eqangle_eq h3
      try rw [GeoLib.Builtins.angMeasure_comm B P A] at s1
      try rw [GeoLib.Builtins.angMeasure_comm B P A] at h3
      try rw [GeoLib.Builtins.angMeasure_comm B P A]
      linear_combination ((1 : ℝ) / (2 : ℝ)) * s1 + ((1 : ℝ) / (2 : ℝ)) * h3
    have s3 : (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B P)) := (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_judgment_angle B P A C (GeoLib.Builtins.between_ne_13 h1) s2 (GeoLib.Builtins.between_coll h1))))
    exact (GeoLib.Builtins.perp_symm s3)

theorem proof_midpoint_judgment_coll {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (M : Pt) (A : Pt) (B : Pt)
    (h1 : (GeoLib.coll A M B))
    (h2 : (GeoLib.cong A M B M))
    (h3 : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)))
    : (GeoLib.midp M A B) := by
    rcases GeoLib.Builtins.coll_five_positions (GeoLib.Builtins.coll_swap_23 h1) (GeoLib.Builtins.gt_segLen_zero_ne h3) with c1 | c2 | c3 | c4 | c5
    · have a1 : (((EuclidGeom.segLen A B) + (EuclidGeom.segLen M A)) = (EuclidGeom.segLen M B)) := by
        have h_raw := (GeoLib.Statements.segment_sum_split B A M (GeoLib.Builtins.between_to_inclusive c1))
        try rw [GeoLib.Builtins.segLen_comm B A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm B A]
        try rw [GeoLib.Builtins.segLen_comm M A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm M A]
        try rw [GeoLib.Builtins.segLen_comm M B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm M B]
        linear_combination h_raw
      have a2 : ((EuclidGeom.segLen A B) = (0 : ℝ)) := by
        unfold GeoLib.cong at h2
        try rw [GeoLib.Builtins.segLen_comm M A] at h2
        try rw [GeoLib.Builtins.segLen_comm M A] at a1
        try rw [GeoLib.Builtins.segLen_comm M A]
        try rw [GeoLib.Builtins.segLen_comm M B] at h2
        try rw [GeoLib.Builtins.segLen_comm M B] at a1
        try rw [GeoLib.Builtins.segLen_comm M B]
        linear_combination (-1 : ℝ) * h2 + (1 : ℝ) * a1
      exact False.elim (GeoLib.Builtins.gt_eq_false h3 a2)
    · have b1 : ((EuclidGeom.segLen A B) = (0 : ℝ)) := by
        have h_z_0 := GeoLib.Builtins.same_point_segLen_zero c2
        have h_speq_1 : A = M := c2
        have h_speqs_2 : M = A := c2.symm
        have h_self_3 := GeoLib.Builtins.segLen_self M
        have h_sp_4 := h2
        rw [h_speq_1] at h_sp_4
        have h_sp_6 := h_z_0
        rw [h_speq_1] at h_sp_6
        have h_sp_8 := h2
        rw [h_speqs_2] at h_sp_8
        have h_sp_10 := h_z_0
        rw [h_speqs_2] at h_sp_10
        unfold GeoLib.cong at h_sp_8
        try rw [GeoLib.Builtins.segLen_comm B A] at h_sp_8
        try rw [GeoLib.Builtins.segLen_comm B A] at h_sp_10
        try rw [GeoLib.Builtins.segLen_comm B A]
        linear_combination (-1 : ℝ) * h_sp_8 + (1 : ℝ) * h_sp_10
      exact False.elim (GeoLib.Builtins.gt_eq_false h3 b1)
    · have c31 : (GeoLib.midp M A B) := (GeoLib.Statements.midpoint_judgment_cong M A B h2 c3)
      exact c31
    · have d1 : ((EuclidGeom.segLen A B) = (0 : ℝ)) := by
        have h_z_0 := GeoLib.Builtins.same_point_segLen_zero c4
        have h_speq_1 : B = M := c4
        have h_speqs_2 : M = B := c4.symm
        have h_self_3 := GeoLib.Builtins.segLen_self M
        have h_sp_4 := h2
        rw [h_speq_1] at h_sp_4
        have h_sp_6 := h_z_0
        rw [h_speq_1] at h_sp_6
        have h_sp_8 := h2
        rw [h_speqs_2] at h_sp_8
        have h_sp_10 := h_z_0
        rw [h_speqs_2] at h_sp_10
        unfold GeoLib.cong at h_sp_8
        linear_combination (1 : ℝ) * h_sp_8 + (1 : ℝ) * h_sp_10
      exact False.elim (GeoLib.Builtins.gt_eq_false h3 d1)
    · have e1 : (((EuclidGeom.segLen A B) + (EuclidGeom.segLen B M)) = (EuclidGeom.segLen A M)) := (GeoLib.Statements.segment_sum_split A B M (GeoLib.Builtins.between_to_inclusive c5))
      have e2 : ((EuclidGeom.segLen A B) = (0 : ℝ)) := by
        unfold GeoLib.cong at h2
        linear_combination (1 : ℝ) * h2 + (1 : ℝ) * e1
      exact False.elim (GeoLib.Builtins.gt_eq_false h3 e2)

theorem proof_circle_center_chord_midpoint {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (O : Pt) (W : EuclidGeom.Circle Pt) (D : Pt) (F : Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle D W))
    (h3 : (GeoLib.onCircle F W))
    (h4 : (GeoLib.coll D O F))
    (h5 : (GeoLib.gt (EuclidGeom.segLen D F) (0 : ℝ)))
    : (GeoLib.midp O D F) := by
    have s1 : (GeoLib.cong D O F O) := (GeoLib.Statements.circle_radius_cong D F O W h2 h3 h1)
    have s2 : (GeoLib.midp O D F) := (proof_midpoint_judgment_coll O D F h4 s1 h5)
    exact s2

theorem proof_isosceles_bisector_bisects_base {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.cong A B A C))
    (h2 : (GeoLib.ncoll A B C))
    (h3 : (GeoLib.between B D C))
    (h4 : (GeoLib.eqangle B A D C A D))
    : (GeoLib.midp D B C) := by
    have s1 : (GeoLib.cong A D A D) := GeoLib.Builtins.segment_reflexive A D
    have s2 : (GeoLib.congtri A B D A C D) := (GeoLib.Statements.congruent_triangle_judgment_sas A B D A C D (GeoLib.Builtins.ncoll_transfer_between_left h2 h3) h1 h4 s1)
    have s3 : (GeoLib.cong B D C D) := ((GeoLib.Statements.congruent_triangle_property_line_equal B D A C D A (GeoLib.Builtins.congtri_swap_23 (GeoLib.Builtins.congtri_swap_12 s2)))).1
    have s4 : (GeoLib.midp D B C) := (proof_midpoint_judgment_coll D B C (GeoLib.Builtins.between_coll h3) s3 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h2)))
    exact s4

theorem proof_isosceles_triangle_property_angle_equal {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (B ≠ C))
    (h1 : (GeoLib.cong A B A C))
    : (GeoLib.eqangle A B C A C B) := by
    have n0 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B C hwfd2)
    by_cases h_em : (GeoLib.coll A B C)
    · have c2 := h_em
      have t1 : (GeoLib.midp A B C) := (proof_midpoint_judgment_coll A B C (GeoLib.Builtins.coll_swap_12 c2) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs h1)) (GeoLib.Builtins.ne_gt_segLen_zero hwfd2))
      have t2 : (¬ (GeoLib.between A B C)) := ((GeoLib.Statements.between_unique_middle B A C (GeoLib.Builtins.midp_between_of_ne t1 hwfd2))).1
      have t3 : (¬ (GeoLib.between A C B)) := ((GeoLib.Statements.between_unique_middle C A B (GeoLib.Builtins.between_symm (GeoLib.Builtins.midp_between_of_ne t1 hwfd2)))).1
      have t4 : ((EuclidGeom.angMeasure A B C) = (0 : ℝ)) := (GeoLib.Statements.zero_angle_collinear A B C c2 t2 (GeoLib.Builtins.ne_gt_segLen_zero hwfd1) (GeoLib.Builtins.ne_gt_segLen_zero hwfd2))
      have t5 : ((EuclidGeom.angMeasure A C B) = (0 : ℝ)) := (GeoLib.Statements.zero_angle_collinear A C B (GeoLib.Builtins.coll_swap_23 c2) t3 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_right h1 hwfd1)) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm hwfd2)))
      have t6 : (GeoLib.eqangle A B C A C B) := by
        refine ⟨hwfd1, hwfd2, (GeoLib.Builtins.cong_ne_right h1 hwfd1), (Ne.symm hwfd2), ?_⟩
        linear_combination (1 : ℝ) * t4 + (-1 : ℝ) * t5
      exact t6
    · have c1 := h_em
      have s1 : (GeoLib.cong A B A C) := by
        unfold GeoLib.cong at ⊢ h1
        linear_combination (1 : ℝ) * h1
      have s2 : (GeoLib.eqangle B A C B A C) := GeoLib.Builtins.angle_reflexive (Ne.symm hwfd1) (GeoLib.Builtins.cong_ne_right h1 hwfd1)
      have s3 : (GeoLib.congtri A B C A C B) := (GeoLib.Statements.congruent_triangle_judgment_sas A B C A C B c1 h1 (GeoLib.Builtins.eqangle_swap_rhs s2) (GeoLib.Builtins.cong_symm h1))
      have s4 : (GeoLib.eqangle A B C A C B) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 B A C C A B (Ne.symm hwfd1) hwfd2 (Ne.symm (GeoLib.Builtins.cong_ne_right h1 hwfd1)) (Ne.symm hwfd2) (GeoLib.Builtins.congtri_swap_12 s3))
      exact s4

theorem proof_equilateral_triangle_equiangular {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (hwfd1 : (A ≠ B))
    (h1 : (GeoLib.cong A B B C))
    (h2 : (GeoLib.cong B C A C))
    : (GeoLib.eqangle A B C A C B) := by
    have s1 : (GeoLib.cong A B A C) := by
      unfold GeoLib.cong at ⊢ h1 h2
      linear_combination (1 : ℝ) * h1 + (1 : ℝ) * h2
    have s2 : (GeoLib.eqangle A B C A C B) := (proof_isosceles_triangle_property_angle_equal A B C hwfd1 (GeoLib.Builtins.cong_ne_right h1 hwfd1) s1)
    exact s2

theorem proof_isosceles_median_bisects_apex {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ D))
    (h1 : (GeoLib.cong A B A C))
    (h2 : (GeoLib.ncoll A B C))
    (h3 : (GeoLib.midp D B C))
    : (GeoLib.eqangle B A D C A D) := by
    have s1 : (GeoLib.eqangle A B C A C B) := (proof_isosceles_triangle_property_angle_equal A B C (GeoLib.Builtins.ncoll_ne_12 h2) (GeoLib.Builtins.ncoll_ne_23 h2) h1)
    have s2 : (GeoLib.eqangle A B D A C D) := by
      have h_mc_0 := GeoLib.Builtins.midp_cong h3
      have h_ray_1 := GeoLib.Builtins.ang_ray_between_left A (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.ncoll_ne_23 h2))
      have h_ray_2 := GeoLib.Builtins.ang_ray_between_right A (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.ncoll_ne_23 h2))
      refine ⟨(GeoLib.Builtins.ncoll_ne_12 h2), (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.ncoll_ne_23 h2))), (GeoLib.Builtins.ncoll_ne_13 h2), (Ne.symm (GeoLib.Builtins.between_ne_23 (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.ncoll_ne_23 h2)))), ?_⟩
      have s1 := GeoLib.Builtins.eqangle_eq s1
      linear_combination (1 : ℝ) * s1 + (1 : ℝ) * h_ray_1 + (-1 : ℝ) * h_ray_2
    have s3 : (GeoLib.cong B D C D) := by
      have h_mc_0 := GeoLib.Builtins.midp_cong h3
      unfold GeoLib.cong at ⊢ h_mc_0
      try rw [GeoLib.Builtins.segLen_comm D C] at h_mc_0
      try rw [GeoLib.Builtins.segLen_comm D C]
      linear_combination (1 : ℝ) * h_mc_0
    have s4 : (GeoLib.congtri A B D A C D) := (GeoLib.Builtins.congtri_swap_12 (GeoLib.Statements.congruent_triangle_judgment_sas B A D C A D (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left h2 (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.ncoll_ne_23 h2)))) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs h1)) s2 s3))
    have s5 : (GeoLib.eqangle B A D C A D) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 A B D A C D (GeoLib.Builtins.ncoll_ne_12 h2) hwfd1 (GeoLib.Builtins.ncoll_ne_13 h2) hwfd1 s4)
    exact s5

theorem proof_opposite_sides_not_parallel {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (B : Pt) (D : Pt) (P : Pt) (Q : Pt)
    (hwfd1 : (B ≠ D))
    (hwfd2 : (P ≠ Q))
    (h1 : (¬ (GeoLib.sameSide B D (EuclidGeom.lineOf P Q))))
    : (¬ (GeoLib.para_strict (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf B D))) := by
    by_cases h_em : (GeoLib.para_strict (EuclidGeom.lineOf B D) (EuclidGeom.lineOf P Q))
    · have c1 := h_em
      have a1 : (GeoLib.sameSide B D (EuclidGeom.lineOf P Q)) := (GeoLib.Statements.para_strict_same_side P Q B D (GeoLib.Builtins.para_strict_symm c1))
      exact False.elim (h1 a1)
    · have c2 := h_em
      exact (GeoLib.Builtins.not_para_strict_symm c2)

theorem proof_angle_side_inequality {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.gt (EuclidGeom.angMeasure A C B) (EuclidGeom.angMeasure A B C)))
    : (GeoLib.gt (EuclidGeom.segLen A B) (EuclidGeom.segLen A C)) := by
    obtain ⟨X, h_X_1, h_X_2, h_X_3⟩ := GeoLib.Builtins.exists_point_at_angle_same_side C B C B A A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)))
    let xb : EuclidGeom.Ray Pt := EuclidGeom.rayOf C X
    have i0 : (GeoLib.gt (EuclidGeom.angMeasure A C B) (EuclidGeom.angMeasure B C X)) := by
      have h_ci_0 := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_symm h_X_1)))
      have h_ci_1 := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm h_X_2))
      have h_diff : ((EuclidGeom.angMeasure A C B) - (EuclidGeom.angMeasure B C X)) = ((EuclidGeom.angMeasure A C B) - (EuclidGeom.angMeasure A B C)) := by
        have h_ci_0 := GeoLib.Builtins.eqangle_eq h_ci_0
        linear_combination (1 : ℝ) * h_ci_0
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos h2)
    have i1 : (GeoLib.interior X A C B) := (GeoLib.Builtins.interior_symm (GeoLib.Statements.interior_from_smaller_angle B C A X (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm h_X_2)) (GeoLib.Builtins.gt_lhs_ang_comm i0)))
    have j1 : (¬ (GeoLib.sameSide_inclusive A B (EuclidGeom.lineOf C X))) := (GeoLib.Statements.interior_opposite_sides A C B X i1)
    have j2 : (¬ (GeoLib.same_point A B)) := ((GeoLib.Statements.ncoll_distinct A B C h1)).1
    have j3 : (¬ (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C X))) := (GeoLib.Builtins.not_para_strict_symm (proof_opposite_sides_not_parallel A B C X (GeoLib.Builtins.ncoll_ne_12 h1) (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h_X_1)) (GeoLib.Builtins.not_sameSide_of_not_inclusive j1)))
    obtain ⟨D, h_D_1, h_D_2⟩ := GeoLib.Builtins.exists_intersection_lines (EuclidGeom.lineOf C X) (EuclidGeom.lineOf A B) (GeoLib.Builtins.validLine_lineOf (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h_X_1))) (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.ncoll_ne_12 h1)) (GeoLib.Builtins.not_para_symm (GeoLib.Builtins.not_para_of_not_para_strict_ncoll j3 h1))
    have i2 : (GeoLib.between A D B) := (GeoLib.Statements.crossbar C A B X D i1 (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1) (GeoLib.Builtins.coll_of_onLine_lineOf h_D_2))
    have s1 : (GeoLib.eqangle A B C A B C) := GeoLib.Builtins.angle_reflexive (GeoLib.Builtins.ncoll_ne_12 h1) (GeoLib.Builtins.ncoll_ne_23 h1)
    have s2 : (GeoLib.eqangle A B C C B D) := (by
          refine ⟨(GeoLib.Builtins.ncoll_ne_12 h1), (GeoLib.Builtins.ncoll_ne_23 h1), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear C B X A h_X_2).1)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1))), ?_⟩
          have h_rw2_ := (GeoLib.Builtins.ang_ray_between_right C i2)
          try rw [GeoLib.Builtins.angMeasure_comm D B C] at h_rw2_
          try rw [GeoLib.Builtins.angMeasure_comm D B C]
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_rw2_
          try rw [GeoLib.Builtins.angMeasure_comm C B A]
          try rw [h_rw2_]
          try rw [← h_rw2_]
          try rw [GeoLib.Builtins.angMeasure_comm C B A]
          try rw [GeoLib.Builtins.angMeasure_comm C B A]
          try rfl)
    have s3a : (GeoLib.eqangle B C D B C X) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_coll_sameSide_arm (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1) (GeoLib.Builtins.sameSide_between_trans h_X_2 i2))))
    have s3 : (GeoLib.eqangle B C D C B D) := by
      refine ⟨(GeoLib.Builtins.ncoll_ne_23 h1), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_D_2)))), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear C B X A h_X_2).1)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1))), ?_⟩
      have s3a := GeoLib.Builtins.eqangle_eq s3a
      have h_X_1 := GeoLib.Builtins.eqangle_eq h_X_1
      have s2 := GeoLib.Builtins.eqangle_eq s2
      try rw [GeoLib.Builtins.angMeasure_comm C B A] at s3a
      try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_X_1
      try rw [GeoLib.Builtins.angMeasure_comm C B A] at s2
      try rw [GeoLib.Builtins.angMeasure_comm C B A]
      try rw [GeoLib.Builtins.angMeasure_comm X C B] at s3a
      try rw [GeoLib.Builtins.angMeasure_comm X C B] at h_X_1
      try rw [GeoLib.Builtins.angMeasure_comm X C B] at s2
      try rw [GeoLib.Builtins.angMeasure_comm X C B]
      linear_combination (1 : ℝ) * s3a + (1 : ℝ) * h_X_1 + (1 : ℝ) * s2
    have s4 : (GeoLib.cong B D C D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (proof_isosceles_triangle_judgment_angle_equal D B C (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_symm s3))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1))) (GeoLib.Builtins.between_symm i2))))))))
    have s5 : (GeoLib.gt ((EuclidGeom.segLen A D) + (EuclidGeom.segLen C D)) (EuclidGeom.segLen A C)) := by
      have h_ci_0 := (GeoLib.Statements.triangle_inequality A D C (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h1)) i2))))
      have h_diff : (((EuclidGeom.segLen A D) + (EuclidGeom.segLen C D)) - (EuclidGeom.segLen A C)) = (((EuclidGeom.segLen A D) + (EuclidGeom.segLen D C)) - (EuclidGeom.segLen A C)) := by
        try rw [GeoLib.Builtins.segLen_comm D C]
        first | done | linear_combination
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos h_ci_0)
    have s6 : (GeoLib.gt ((EuclidGeom.segLen A D) + (EuclidGeom.segLen B D)) (EuclidGeom.segLen A C)) := by
      have h_diff : (((EuclidGeom.segLen A D) + (EuclidGeom.segLen B D)) - (EuclidGeom.segLen A C)) = (((EuclidGeom.segLen A D) + (EuclidGeom.segLen C D)) - (EuclidGeom.segLen A C)) := by
        unfold GeoLib.cong at s4
        linear_combination (1 : ℝ) * s4
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos s5)
    have s7 : (((EuclidGeom.segLen A D) + (EuclidGeom.segLen D B)) = (EuclidGeom.segLen A B)) := (GeoLib.Statements.segment_sum_split A D B (GeoLib.Builtins.between_to_inclusive i2))
    have s8 : (GeoLib.gt (EuclidGeom.segLen A B) (EuclidGeom.segLen A C)) := by
      have h_diff : ((EuclidGeom.segLen A B) - (EuclidGeom.segLen A C)) = (((EuclidGeom.segLen A D) + (EuclidGeom.segLen B D)) - (EuclidGeom.segLen A C)) := by
        try rw [GeoLib.Builtins.segLen_comm D B] at s7
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination (-1 : ℝ) * s7
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos s6)
    exact s8

theorem proof_parallel_transitive {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf E F)))
    (h2 : (GeoLib.para_strict (EuclidGeom.lineOf C D) (EuclidGeom.lineOf E F)))
    (h3 : (GeoLib.ncoll A B C))
    (h4 : (GeoLib.ncoll C D A))
    : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) := by
    by_cases h_em : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D))
    · have c1 := h_em
      exact c1
    · have c2 := h_em
      obtain ⟨X, h_X_1, h_X_2⟩ := GeoLib.Builtins.exists_intersection_lines (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D) (GeoLib.Builtins.validLine_of_para_strict_left h1) (GeoLib.Builtins.validLine_of_para_strict_left h2) (GeoLib.Builtins.not_para_of_not_para_strict_ncoll c2 h3)
      have k1 : (GeoLib.para_strict (EuclidGeom.lineOf A X) (EuclidGeom.lineOf E F)) := (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm (GeoLib.Statements.para_line_extend E F A B X (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h4)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_X_2)))) (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_symm h1)) (GeoLib.Builtins.coll_of_onLine_lineOf h_X_1))))
      have k2 : (GeoLib.para_strict (EuclidGeom.lineOf C X) (EuclidGeom.lineOf E F)) := (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm (GeoLib.Statements.para_line_extend E F C D X (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_X_1))))) (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_symm h2)) (GeoLib.Builtins.coll_of_onLine_lineOf h_X_2))))
      have k3 : (GeoLib.coll A C X) := (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Statements.parallel_unique X A C (EuclidGeom.lineOf E F) (GeoLib.Builtins.para_strict_line_comm_left k1) (GeoLib.Builtins.para_strict_line_comm_left k2))))
      have k4 : (GeoLib.coll A B C) := (GeoLib.Statements.collinear_transitive A X B C (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_X_1)) (GeoLib.Builtins.coll_swap_23 k3) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h4)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_X_2)))))
      exact False.elim (h3 k4)

theorem proof_perp_bisector_equidistant {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (O : Pt) (M : Pt) (A : Pt) (B : Pt) (L : EuclidGeom.Line Pt)
    (h1 : (GeoLib.isPerpBisector L A B))
    (h2 : (GeoLib.onLine O L))
    (h3 : (GeoLib.midp M A B))
    : (GeoLib.cong A O B O) := by
    by_cases h_em : (GeoLib.same_point M O)
    · have c1 := h_em
      have a1 : (GeoLib.cong A M B M) := ((GeoLib.Statements.midpoint_def M A B h3)).1
      have a2 : (GeoLib.cong A O B O) := by
        have h_sub := a1
        have h_eq_ := c1
        unfold GeoLib.same_point at h_eq_
        first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
      exact a2
    · have c2 := h_em
      have b2 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf M O)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_bisector_property L A B M O (GeoLib.Builtins.isPerpBisector_ne h1) c2 h1 h3 h2))
      have b3 : (GeoLib.coll A B M) := (GeoLib.Builtins.coll_swap_23 (((GeoLib.Statements.midpoint_def M A B h3)).2).1)
      have b4 : ((EuclidGeom.angMeasure O M A) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 O M A B (Ne.symm (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.isPerpBisector_ne h1)))) (GeoLib.Builtins.perp_symm b2) (GeoLib.Builtins.midp_coll h3))
      have b4b : ((EuclidGeom.angMeasure O M B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 O M B A (GeoLib.Builtins.between_ne_23 (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.isPerpBisector_ne h1))) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm b2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h3)))))
      have b5 : (GeoLib.gt (EuclidGeom.angMeasure A M O) (0 : ℝ)) := by
        have h_diff : ((EuclidGeom.angMeasure A M O) - (0 : ℝ)) = (90 : ℝ) := by
          try rw [GeoLib.Builtins.angMeasure_comm O M A] at b4
          try rw [GeoLib.Builtins.angMeasure_comm O M A]
          linear_combination (1 : ℝ) * b4
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
      have b6 : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure A M O)) := by
        have h_diff : ((180 : ℝ) - (EuclidGeom.angMeasure A M O)) = (90 : ℝ) := by
          try rw [GeoLib.Builtins.angMeasure_comm O M A] at b4
          try rw [GeoLib.Builtins.angMeasure_comm O M A]
          linear_combination (-1 : ℝ) * b4
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
      have b7 : (GeoLib.ncoll A M O) := (GeoLib.Statements.angle_range_noncollinear A M O b5 b6)
      have b8 : (GeoLib.eqangle A M O B M O) := by
        refine ⟨(GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.isPerpBisector_ne h1))), c2, (Ne.symm (GeoLib.Builtins.between_ne_23 (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.isPerpBisector_ne h1)))), c2, ?_⟩
        try rw [GeoLib.Builtins.angMeasure_comm O M A] at b4
        try rw [GeoLib.Builtins.angMeasure_comm O M A] at b4b
        try rw [GeoLib.Builtins.angMeasure_comm O M A]
        try rw [GeoLib.Builtins.angMeasure_comm O M B] at b4
        try rw [GeoLib.Builtins.angMeasure_comm O M B] at b4b
        try rw [GeoLib.Builtins.angMeasure_comm O M B]
        linear_combination (1 : ℝ) * b4 + (-1 : ℝ) * b4b
      have b9 : (GeoLib.cong A M B M) := ((GeoLib.Statements.midpoint_def M A B h3)).1
      have b10 : (GeoLib.cong M O M O) := GeoLib.Builtins.segment_reflexive M O
      have b11 : (GeoLib.congtri A M O B M O) := (GeoLib.Builtins.congtri_swap_12 (GeoLib.Statements.congruent_triangle_judgment_sas M A O M B O (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll b4))) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs b9)) b8 b10))
      have b12 : (GeoLib.cong A O B O) := ((GeoLib.Statements.congruent_triangle_property_line_equal A O M B O M (GeoLib.Builtins.congtri_swap_23 b11))).1
      exact b12

theorem proof_circumcenter_equidistant {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (O : Pt) (L1 : EuclidGeom.Line Pt) (L2 : EuclidGeom.Line Pt)
    (h1 : (GeoLib.isPerpBisector L1 A B))
    (h2 : (GeoLib.onLine O L1))
    (h3 : (GeoLib.isPerpBisector L2 B C))
    (h4 : (GeoLib.onLine O L2))
    : (GeoLib.cong A O C O) := by
    obtain ⟨M1, h_M1⟩ := GeoLib.Builtins.exists_midpoint A B
    obtain ⟨M2, h_M2⟩ := GeoLib.Builtins.exists_midpoint B C
    have s1 : (GeoLib.cong A O B O) := (proof_perp_bisector_equidistant O M1 A B L1 h1 h2 h_M1)
    have s2 : (GeoLib.cong B O C O) := (proof_perp_bisector_equidistant O M2 B C L2 h3 h4 h_M2)
    have s3 : (GeoLib.cong A O C O) := by
      unfold GeoLib.cong at ⊢ s1 s2
      linear_combination (1 : ℝ) * s1 + (1 : ℝ) * s2
    exact s3

theorem proof_perp_bisector_unique {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (P : Pt) (M : Pt) (A : Pt) (B : Pt) (L : EuclidGeom.Line Pt)
    (h1 : (GeoLib.isPerpBisector L A B))
    (h2 : (GeoLib.midp M A B))
    (h3 : (GeoLib.perp (EuclidGeom.lineOf M P) (EuclidGeom.lineOf A B)))
    : (GeoLib.onLine P L) := by
    obtain ⟨Q, h_Q_1, h_Q_2⟩ := GeoLib.Builtins.exists_point_on_line_ne L M (GeoLib.Builtins.validLine_of_isPerpBisector h1)
    have s1 : (GeoLib.onLine M L) := (GeoLib.Statements.perp_bisector_def L A B M h1 h2)
    have s2 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf M Q)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_bisector_property L A B M Q (GeoLib.Builtins.isPerpBisector_ne h1) (Ne.symm h_Q_2) h1 h2 h_Q_1))
    have s3 : (GeoLib.coll M P Q) := (GeoLib.Statements.perpendicular_unique M P Q (EuclidGeom.lineOf A B) h3 (GeoLib.Builtins.perp_symm s2))
    have s4 : (GeoLib.onLine P L) := (GeoLib.Statements.line_membership_from_collinear L M Q P s1 h_Q_1 (GeoLib.Builtins.coll_swap_23 s3) (Ne.symm h_Q_2))
    exact s4

theorem proof_perp_parallel_iff {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A1 : Pt) (A2 : Pt) (B1 : Pt) (B2 : Pt) (C1 : Pt) (C2 : Pt) (D1 : Pt) (D2 : Pt)
    (h1 : (GeoLib.perp (EuclidGeom.lineOf A1 A2) (EuclidGeom.lineOf C1 C2)))
    (h2 : (GeoLib.perp (EuclidGeom.lineOf B1 B2) (EuclidGeom.lineOf D1 D2)))
    (h3 : (GeoLib.para (EuclidGeom.lineOf A1 A2) (EuclidGeom.lineOf B1 B2)))
    : (GeoLib.para (EuclidGeom.lineOf C1 C2) (EuclidGeom.lineOf D1 D2)) := by
    have s1 : (GeoLib.para (EuclidGeom.lineOf C1 C2) (EuclidGeom.lineOf D1 D2)) := (GeoLib.Statements.perp_parallel_perp_postulate A1 A2 B1 B2 C1 C2 D1 D2 h3 h1 h2)
    exact s1

theorem proof_perpendicular_bisector_property_angle {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (P : Pt) (M : Pt) (A : Pt) (B : Pt) (L : EuclidGeom.Line Pt)
    (hwfd1 : (A ≠ M))
    (hwfd2 : (B ≠ M))
    (hwfd3 : (M ≠ P))
    (h1 : (GeoLib.isPerpBisector L A B))
    (h2 : (GeoLib.onLine P L))
    (h3 : (GeoLib.midp M A B))
    : (GeoLib.eqangle A M P B M P) := by
    have s1 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf M P)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_bisector_property L A B M P (GeoLib.Builtins.isPerpBisector_ne h1) hwfd3 h1 h3 h2))
    have s2a : ((EuclidGeom.angMeasure P M A) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 P M A B (Ne.symm hwfd1) (GeoLib.Builtins.perp_symm s1) (GeoLib.Builtins.midp_coll h3))
    have s2b : ((EuclidGeom.angMeasure P M B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 P M B A (Ne.symm hwfd2) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm s1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h3)))))
    have s3 : (GeoLib.eqangle A M P B M P) := by
      refine ⟨hwfd1, hwfd3, hwfd2, hwfd3, ?_⟩
      try rw [GeoLib.Builtins.angMeasure_comm P M A] at s2a
      try rw [GeoLib.Builtins.angMeasure_comm P M A] at s2b
      try rw [GeoLib.Builtins.angMeasure_comm P M A]
      try rw [GeoLib.Builtins.angMeasure_comm P M B] at s2a
      try rw [GeoLib.Builtins.angMeasure_comm P M B] at s2b
      try rw [GeoLib.Builtins.angMeasure_comm P M B]
      linear_combination (1 : ℝ) * s2a + (-1 : ℝ) * s2b
    exact s3

theorem proof_perps_to_two_sides_not_parallel {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt) (Q : Pt) (R : Pt) (S : Pt)
    (h1 : (GeoLib.perp (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf A B)))
    (h2 : (GeoLib.perp (EuclidGeom.lineOf R S) (EuclidGeom.lineOf B C)))
    (h3 : (GeoLib.ncoll A B C))
    : (¬ (GeoLib.para_strict (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf R S))) := by
    by_cases h_em : (GeoLib.para_strict (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf R S))
    · have c1 := h_em
      have a1 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf R S)) := (GeoLib.Statements.perp_parallel_transfer P Q R S A B (GeoLib.Builtins.para_strict_to_general c1) (GeoLib.Builtins.perp_symm h1))
      have a2 : (GeoLib.coll A B C) := (GeoLib.Builtins.coll_swap_12 (GeoLib.Statements.perpendicular_unique B A C (EuclidGeom.lineOf R S) (GeoLib.Builtins.perp_line_comm_left a1) (GeoLib.Builtins.perp_symm h2)))
      exact False.elim (h3 a2)
    · have c2 := h_em
      exact c2

theorem proof_rectangle_four_right_angles_property {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ D))
    (hwfd2 : (C ≠ D))
    (h1 : (GeoLib.parallelogram A B C D))
    (h2 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)))
    : ((GeoLib.perp (EuclidGeom.lineOf B C) (EuclidGeom.lineOf C D)) ∧ (GeoLib.perp (EuclidGeom.lineOf C D) (EuclidGeom.lineOf A D)) ∧ (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf A B))) := by
    have p1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) := (GeoLib.Statements.parallelogram_def_c1 A B C D (GeoLib.Builtins.quad_ne_12_parallelogram h1) hwfd2 h1)
    have p2 : (GeoLib.para_strict (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Statements.parallelogram_def_c1 A D C B hwfd1 (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (GeoLib.Builtins.parallelogram_rev h1)))
    have s1 : (GeoLib.perp (EuclidGeom.lineOf B C) (EuclidGeom.lineOf C D)) := (GeoLib.Statements.perp_parallel_transfer A B C D B C (GeoLib.Builtins.para_strict_to_general p1) (GeoLib.Builtins.perp_symm h2))
    have s2 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf A D)) := (GeoLib.Statements.perp_parallel_transfer B C A D A B (GeoLib.Builtins.para_strict_to_general (GeoLib.Builtins.para_strict_symm p2)) h2)
    have s3 : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_parallel_transfer B C A D C D (GeoLib.Builtins.para_strict_to_general (GeoLib.Builtins.para_strict_symm p2)) (GeoLib.Builtins.perp_symm s1)))
    exact ⟨s1, (GeoLib.Builtins.perp_symm s3), (GeoLib.Builtins.perp_symm s2)⟩

theorem proof_rhombus_def_intro {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.parallelogram A B C D))
    (h2 : (GeoLib.cong A B B C))
    : (GeoLib.rhombus A B C D) := by
    have s6 : (GeoLib.rhombus A B C D) := GeoLib.Builtins.rhombus_def_intro_builtin h1 h2
    exact s6

theorem proof_hinge_theorem {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h4 : (GeoLib.cong A B D E))
    (h5 : (GeoLib.cong B C E F))
    (h6 : (GeoLib.ncoll A B C))
    (h7 : (GeoLib.ncoll D E F))
    (h8 : (GeoLib.gt (EuclidGeom.angMeasure D E F) (EuclidGeom.angMeasure A B C)))
    : (GeoLib.gt (EuclidGeom.segLen D F) (EuclidGeom.segLen A C)) := by
    obtain ⟨G0, h_G0_1, h_G0_2, h_G0_3⟩ := GeoLib.Builtins.exists_point_at_angle_same_side E F A B C D (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h7)) h6
    let n : EuclidGeom.Ray Pt := EuclidGeom.rayOf E G0
    obtain ⟨Wd, h_Wd_1, h_Wd_2⟩ := GeoLib.Builtins.exists_circle_center_point E D (Ne.symm (GeoLib.Builtins.ncoll_ne_12 h7))
    have c0 : (GeoLib.inCircle E Wd) := (GeoLib.Statements.circle_center_inside E Wd h_Wd_1)
    obtain ⟨G, h_G_1, h_G_2⟩ := GeoLib.Builtins.exists_intersection_ray_circle E G0 Wd c0 (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h_G0_1))
    have r1 : (GeoLib.cong D E E G) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.circle_radius_cong D G E Wd h_Wd_2 h_G_2 h_Wd_1))
    have r2 : (¬ (GeoLib.same_point E G)) := (GeoLib.Statements.circle_interior_boundary_distinct Wd E G c0 h_G_2)
    have r3 : (GeoLib.gt (EuclidGeom.segLen E G) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length E G (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h_G_2 h_Wd_1)))
    have r4 : (GeoLib.coll E G G0) := (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward E G0 G h_G_1)).1)
    have r5 : (¬ (GeoLib.between G E G0)) := ((GeoLib.Statements.onRay_collinear_forward E G0 G h_G_1)).2
    have r6 : (GeoLib.ncoll E F G0) := ((GeoLib.Statements.same_side_noncollinear E F G0 D h_G0_2)).1
    have r7 : (GeoLib.sameSide G G0 (EuclidGeom.lineOf E F)) := (GeoLib.Statements.out_same_side E F G G0 ((GeoLib.Statements.onRay_collinear_forward E G0 G h_G_1).1) (GeoLib.Builtins.not_between_of_onRay h_G_1) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h_G0_1))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear E F G0 D h_G0_2).1)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward E G0 G h_G_1).1))) (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h_G_2 h_Wd_1)))))
    have r8 : (GeoLib.sameSide D G (EuclidGeom.lineOf E F)) := (GeoLib.Statements.same_side_transitive G0 D G (EuclidGeom.lineOf E F) h_G0_2 (GeoLib.Builtins.sameSide_symm r7))
    have r10 : (GeoLib.eqangle A B C F E G) := ((GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_symm h_G0_1)).trans (GeoLib.Builtins.eqangle_onRay_right h_G_1 (GeoLib.Builtins.onCircle_ne_centre h_G_2 h_Wd_1) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h7)) (GeoLib.Builtins.eqangle_ne_12 h_G0_1)).symm)
    have i0 : (GeoLib.gt (EuclidGeom.angMeasure D E F) (EuclidGeom.angMeasure F E G)) := by
      have h_diff : ((EuclidGeom.angMeasure D E F) - (EuclidGeom.angMeasure F E G)) = ((EuclidGeom.angMeasure D E F) - (EuclidGeom.angMeasure A B C)) := by
        have r10 := GeoLib.Builtins.eqangle_eq r10
        linear_combination (1 : ℝ) * r10
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos h8)
    have i1 : (GeoLib.interior G D E F) := (GeoLib.Builtins.interior_symm (GeoLib.Statements.interior_from_smaller_angle F E D G (GeoLib.Builtins.sameSide_line_comm r8) (GeoLib.Builtins.gt_lhs_ang_comm i0)))
    have i2 : (GeoLib.sameSide F G (EuclidGeom.lineOf D E)) := (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides D E F G i1)).1)
    have r9 : (GeoLib.cong A B E G) := by
      unfold GeoLib.cong at ⊢ h4 r1
      linear_combination (1 : ℝ) * h4 + (1 : ℝ) * r1
    have s1 : (GeoLib.congtri A B C G E F) := (GeoLib.Builtins.congtri_swap_12 (GeoLib.Statements.congruent_triangle_judgment_sas B A C E G F (GeoLib.Builtins.ncoll_swap_12 h6) (GeoLib.Builtins.cong_swap_lhs r9) (GeoLib.Builtins.eqangle_swap_rhs r10) h5))
    have s2 : (GeoLib.cong A C F G) := (GeoLib.Builtins.cong_swap_rhs ((GeoLib.Statements.congruent_triangle_property_line_equal A C B G F E (GeoLib.Builtins.congtri_swap_23 s1))).1)
    have s3 : (GeoLib.cong D E E G) := by
      unfold GeoLib.cong at ⊢ r1
      linear_combination (1 : ℝ) * r1
    have m0 : (GeoLib.ncoll D E G) := ((GeoLib.Statements.same_side_noncollinear D E G F (GeoLib.Builtins.sameSide_symm i2))).1
    have m1 : (¬ (GeoLib.same_point D G)) := ((GeoLib.Statements.ncoll_distinct D G E (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2)))).1
    have m2 : (GeoLib.gt (EuclidGeom.segLen D G) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length D G (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2)))
    obtain ⟨M, h_M⟩ := GeoLib.Builtins.exists_midpoint D G
    have m3 : (GeoLib.between D M G) := (GeoLib.Statements.midpoint_between M D G h_M (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2))))
    have m4 : (GeoLib.cong D M G M) := ((GeoLib.Statements.midpoint_def M D G h_M)).1
    have b1 : (GeoLib.eqangle D G E E D G) := (GeoLib.Builtins.eqangle_swap_lhs (proof_isosceles_triangle_property_angle_equal E G D (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h_G_2 h_Wd_1)) (Ne.symm (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2))) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_symm r1))))
    have b1b : (GeoLib.eqangle E D M E G M) := by
      have h_mc_0 := GeoLib.Builtins.midp_cong h_M
      have h_ray_1 := GeoLib.Builtins.ang_ray_between_left E (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2)))
      have h_ray_2 := GeoLib.Builtins.ang_ray_between_right E (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2)))
      refine ⟨(Ne.symm (GeoLib.Builtins.ncoll_ne_12 h7)), (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2)))), (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h_G_2 h_Wd_1)), (Ne.symm (GeoLib.Builtins.between_ne_23 (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2))))), ?_⟩
      have b1 := GeoLib.Builtins.eqangle_eq b1
      try rw [GeoLib.Builtins.angMeasure_comm E G D] at b1
      try rw [GeoLib.Builtins.angMeasure_comm E G D] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm E G D] at h_ray_2
      try rw [GeoLib.Builtins.angMeasure_comm E G D]
      linear_combination (-1 : ℝ) * b1 + (1 : ℝ) * h_ray_1 + (-1 : ℝ) * h_ray_2
    have b2 : (GeoLib.congtri D E M G E M) := (GeoLib.Statements.congruent_triangle_judgment_sas D E M G E M (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2)) (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2))))) (GeoLib.Builtins.cong_swap_rhs r1) b1b m4)
    have b3 : (GeoLib.eqangle D E M G E M) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 E D M E G M (Ne.symm (GeoLib.Builtins.ncoll_ne_12 h7)) (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M))))) (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h_G_2 h_Wd_1)) (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M))))) (GeoLib.Builtins.congtri_swap_12 b2))
    have h1 : (GeoLib.interior M D E G) := (GeoLib.Statements.interior_from_segment_point E D G M (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2)) (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2))))
    have h2 : (GeoLib.interior M D E F) := (GeoLib.Statements.interior_trans D E F M G h1 i1)
    have x1 : (¬ (GeoLib.sameSide_inclusive D F (EuclidGeom.lineOf E M))) := (GeoLib.Statements.interior_opposite_sides D E F M h2)
    have x2 : (GeoLib.sameSide G M (EuclidGeom.lineOf D E)) := (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides D E G M h1)).1)
    have x3 : (GeoLib.ncoll D E M) := ((GeoLib.Statements.same_side_noncollinear D E M G (GeoLib.Builtins.sameSide_symm x2))).1
    have x4 : (¬ (GeoLib.same_point E M)) := ((GeoLib.Statements.ncoll_distinct E M D (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.congtri_ncoll_left b2))))).1
    have x5 : (¬ (GeoLib.para_strict (EuclidGeom.lineOf D F) (EuclidGeom.lineOf E M))) := (GeoLib.Builtins.not_para_strict_symm (proof_opposite_sides_not_parallel D F E M (GeoLib.Builtins.ncoll_ne_13 h7) (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M))))) (GeoLib.Builtins.not_sameSide_of_not_inclusive x1)))
    obtain ⟨H, h_H_1, h_H_2⟩ := GeoLib.Builtins.exists_intersection_lines (EuclidGeom.lineOf E M) (EuclidGeom.lineOf D F) (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M)))))) (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.ncoll_ne_13 h7)) (GeoLib.Builtins.not_para_symm (GeoLib.Builtins.not_para_of_not_para_strict_ncoll x5 (GeoLib.Builtins.ncoll_swap_23 h7)))
    have h3 : (GeoLib.between D H F) := (GeoLib.Statements.crossbar E D F M H h2 (GeoLib.Builtins.coll_of_onLine_lineOf h_H_1) (GeoLib.Builtins.coll_of_onLine_lineOf h_H_2))
    have b4 : (GeoLib.eqangle D E H G E H) := by
      have h_ci_0 := (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_H_1))
      have h_ci_1 := (GeoLib.Builtins.coll_of_onLine_lineOf h_H_2)
      have h_coll_eq_2 := GeoLib.Builtins.eqangle_coll_both_sides b3 h_ci_0 (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h7)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_H_2)))) (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M)))))
      refine ⟨(GeoLib.Builtins.ncoll_ne_12 h7), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h7)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_H_2)))), (GeoLib.Builtins.onCircle_ne_centre h_G_2 h_Wd_1), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h7)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_H_2)))), ?_⟩
      have h_coll_eq_2 := GeoLib.Builtins.eqangle_eq h_coll_eq_2
      linear_combination (1 : ℝ) * h_coll_eq_2
    have b4a : (GeoLib.cong E H E H) := GeoLib.Builtins.segment_reflexive E H
    have b5 : (GeoLib.congtri D E H G E H) := (GeoLib.Builtins.congtri_swap_12 (GeoLib.Statements.congruent_triangle_judgment_sas E D H E G H (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 h7) h3) (GeoLib.Builtins.cong_swap_lhs r1) b4 b4a))
    have b6 : (GeoLib.cong D H G H) := ((GeoLib.Statements.congruent_triangle_property_line_equal D H E G H E (GeoLib.Builtins.congtri_swap_23 b5))).1
    have u1 : (GeoLib.gt (EuclidGeom.segLen D F) (EuclidGeom.segLen F G)) := (GeoLib.Statements.farthest_point_through_center D F G H h3 b6 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear D E F G i2).2))))
    have u2 : (GeoLib.gt (EuclidGeom.segLen D F) (EuclidGeom.segLen A C)) := by
      have h_diff : ((EuclidGeom.segLen D F) - (EuclidGeom.segLen A C)) = ((EuclidGeom.segLen D F) - (EuclidGeom.segLen F G)) := by
        unfold GeoLib.cong at s2
        linear_combination (-1 : ℝ) * s2
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos u1)
    exact u2

theorem proof_hinge_theorem_converse {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.cong A B D E))
    (h2 : (GeoLib.cong B C E F))
    (h3 : (GeoLib.ncoll A B C))
    (h4 : (GeoLib.ncoll D E F))
    (h5 : (GeoLib.gt (EuclidGeom.segLen D F) (EuclidGeom.segLen A C)))
    : (GeoLib.gt (EuclidGeom.angMeasure D E F) (EuclidGeom.angMeasure A B C)) := by
    rcases GeoLib.Builtins.angle_trichotomy (GeoLib.Builtins.ncoll_ne_12 h3) (GeoLib.Builtins.ncoll_ne_23 h3) (GeoLib.Builtins.ncoll_ne_12 h4) (GeoLib.Builtins.ncoll_ne_23 h4) with c1 | c2 | c3
    · have u1 : (GeoLib.congtri A B C D E F) := (GeoLib.Builtins.congtri_swap_12 (GeoLib.Statements.congruent_triangle_judgment_sas B A C E D F (GeoLib.Builtins.ncoll_swap_12 h3) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs h1)) c1 h2))
      have u2 : (GeoLib.cong A C D F) := ((GeoLib.Statements.congruent_triangle_property_line_equal A C B D F E (GeoLib.Builtins.congtri_swap_23 u1))).1
      exact False.elim (by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos h5
        have h_z_ : ((EuclidGeom.segLen D F) - (EuclidGeom.segLen A C)) = (0 : ℝ) := by
          unfold GeoLib.cong at u2
          linear_combination (-1 : ℝ) * u2
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)
    · have v1 : (GeoLib.gt (EuclidGeom.segLen A C) (EuclidGeom.segLen D F)) := (proof_hinge_theorem D E F A B C (GeoLib.Builtins.cong_symm h1) (GeoLib.Builtins.cong_symm h2) h4 h3 c2)
      exact False.elim (GeoLib.Builtins.gt_asym_false h5 v1)
    · exact c3

theorem proof_median_ray_angle_strict_monotonic {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (D : Pt) (M : Pt) (C : Pt)
    (hwfd1 : (A ≠ C))
    (hwfd2 : (B ≠ C))
    (h1 : (GeoLib.ncoll A B D))
    (h2 : (GeoLib.midp M A B))
    (h3 : (GeoLib.between D C M))
    : (GeoLib.gt (EuclidGeom.angMeasure A C B) (EuclidGeom.angMeasure A D B)) := by
    have b0 : (GeoLib.between A M B) := (GeoLib.Statements.midpoint_between M A B h2 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h1)))
    have b1 : (¬ (GeoLib.between C M D)) := ((GeoLib.Statements.between_unique_middle M C D (GeoLib.Builtins.between_symm h3))).1
    have b2 : (¬ (GeoLib.between C D M)) := ((GeoLib.Statements.between_unique_middle D C M h3)).1
    have i0 : (GeoLib.interior M A D B) := (GeoLib.Statements.interior_from_segment_point D A B M (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h1)) (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.ncoll_ne_12 h1)))
    have i1 : (GeoLib.sameSide A M (EuclidGeom.lineOf B D)) := (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides B D A M (GeoLib.Builtins.interior_symm i0))).1)
    have i2 : (GeoLib.sameSide B M (EuclidGeom.lineOf A D)) := (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides A D B M i0)).1)
    have p0 : (GeoLib.sameSide C D (EuclidGeom.lineOf A M)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.out_same_side M A C D (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h3))) b1 (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h2))))))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear B D A M i1).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll h3))) (Ne.symm (GeoLib.Builtins.between_ne_23 h3)))))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h2))) (Ne.symm (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.ncoll_ne_12 h1)))))))))
    have p1 : (GeoLib.sameSide C M (EuclidGeom.lineOf B D)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.out_same_side D B C M (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h3)) b2 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h2)))))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left ((GeoLib.Statements.same_side_noncollinear B D A M i1).2) h3))))
    have p2 : (GeoLib.sameSide C M (EuclidGeom.lineOf A D)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.out_same_side D A C M (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h3)) b2 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h2)))))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left ((GeoLib.Statements.same_side_noncollinear A D B M i2).2) h3))))
    have p3 : (GeoLib.sameSide A C (EuclidGeom.lineOf B D)) := (GeoLib.Statements.same_side_transitive M A C (EuclidGeom.lineOf B D) (GeoLib.Builtins.sameSide_symm i1) (GeoLib.Builtins.sameSide_symm p1))
    have p4 : (GeoLib.sameSide B C (EuclidGeom.lineOf A D)) := (GeoLib.Statements.same_side_transitive M B C (EuclidGeom.lineOf A D) (GeoLib.Builtins.sameSide_symm i2) (GeoLib.Builtins.sameSide_symm p2))
    have p5 : (GeoLib.sameSide C D (EuclidGeom.lineOf A B)) := (GeoLib.Statements.same_side_line_extend C D A M B p0 (GeoLib.Builtins.midp_coll h2) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h1)))
    have s1 : (GeoLib.gt (EuclidGeom.angMeasure A C B) (EuclidGeom.angMeasure A D B)) := (GeoLib.Statements.interior_point_angle_greater D A B C hwfd1 hwfd2 (GeoLib.Builtins.sameSide_line_comm p4) (GeoLib.Builtins.sameSide_symm p5) (GeoLib.Builtins.sameSide_line_comm p3))
    exact s1

theorem proof_parallel_property_same_side_interior {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf D E)))
    (h2 : (GeoLib.ncoll B E A))
    (h3 : (GeoLib.ncoll B E D))
    (h4 : (GeoLib.same_side_interior A B C D E F (EuclidGeom.lineOf B E)))
    : (((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure D E F)) = (180 : ℝ)) := by
    obtain ⟨G, h_G⟩ := GeoLib.Builtins.exists_extend E B (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2)))
    obtain ⟨X, h_X_1, h_X_2, h_X_3⟩ := GeoLib.Builtins.exists_point_at_angle_same_side B G D E F A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_G)) (GeoLib.Builtins.between_ne_23 h_G)))) (GeoLib.Builtins.ncoll_transfer_coll_ne ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2) (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.same_side_interior_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2))).2.1)) (GeoLib.Builtins.gt_segLen_zero_ne ((GeoLib.Statements.same_side_interior_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2))).2.2.2.2.2.2)))
    let n : EuclidGeom.Ray Pt := EuclidGeom.rayOf B X
    have u1 : (GeoLib.sameSide A D (EuclidGeom.lineOf B E)) := ((((GeoLib.Statements.same_side_interior_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))).2).2).1
    have u2 : (GeoLib.coll B C E) := (GeoLib.Builtins.coll_swap_23 ((GeoLib.Statements.same_side_interior_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))).1)
    have u3 : (GeoLib.coll B E F) := (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.same_side_interior_def D E F A B C (GeoLib.Builtins.same_side_interior_line_comm (GeoLib.Builtins.same_side_interior_symm h4)) ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2)))).1)
    have u4 : (¬ (GeoLib.between C B E)) := (((((GeoLib.Statements.same_side_interior_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))).2).2).2).1
    have u5 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) := ((((((GeoLib.Statements.same_side_interior_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))).2).2).2).2).1
    have u6 : (¬ (GeoLib.between B E F)) := (GeoLib.Builtins.not_between_symm (((((GeoLib.Statements.same_side_interior_def D E F A B C (GeoLib.Builtins.same_side_interior_line_comm (GeoLib.Builtins.same_side_interior_symm h4)) ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2)))).2).2).2).1)
    have u7 : (GeoLib.gt (EuclidGeom.segLen E F) (0 : ℝ)) := ((((((GeoLib.Statements.same_side_interior_def D E F A B C (GeoLib.Builtins.same_side_interior_line_comm (GeoLib.Builtins.same_side_interior_symm h4)) ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2)))).2).2).2).2).1
    have s1x : (GeoLib.sameSide D X (EuclidGeom.lineOf B E)) := (GeoLib.Statements.same_side_transitive A D X (EuclidGeom.lineOf B E) u1 (GeoLib.Builtins.sameSide_coll_replace (GeoLib.Builtins.sameSide_symm h_X_2) (GeoLib.Builtins.coll_refl_13 B G) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_G))) (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2))))
    have s1y : (GeoLib.corresponding D E F G B X (EuclidGeom.lineOf B E)) := (GeoLib.Builtins.corresponding_line_comm (GeoLib.Builtins.corresponding_swap_2 (GeoLib.Statements.corresponding_from_position D E F X B G (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.same_side_interior_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2))).2.1)) (GeoLib.Builtins.between_coll h_G) (GeoLib.Builtins.sameSide_line_comm s1x) ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear B E D X s1x).2)))) (GeoLib.Builtins.not_between_symm u6) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.gt_segLen_zero_ne ((GeoLib.Statements.same_side_interior_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2))).2.2.2.2.2.2))) h_G)))
    have s2 : (GeoLib.para_strict (EuclidGeom.lineOf B X) (EuclidGeom.lineOf D E)) := (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Statements.parallel_judgment_corresponding_angle X B G D E F (GeoLib.Builtins.corresponding_swap_1 (GeoLib.Builtins.corresponding_symm s1y)) h_X_1 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear B E D X s1x).2))) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2))))
    have s3 : (GeoLib.coll A B X) := (GeoLib.Builtins.coll_swap_12 (GeoLib.Statements.parallel_unique B A X (EuclidGeom.lineOf D E) (GeoLib.Builtins.para_strict_line_comm_left h1) s2))
    have s4 : (GeoLib.eqangle A B G G B X) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_coll_sameSide_arm (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 s3)) h_X_2))
    have s5 : (GeoLib.eqangle A B G D E F) := by
      refine ⟨(GeoLib.Builtins.para_strict_ne_left h1), (GeoLib.Builtins.between_ne_23 h_G), (GeoLib.Builtins.para_strict_ne_right h1), (GeoLib.Builtins.gt_segLen_zero_ne ((GeoLib.Statements.same_side_interior_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2))).2.2.2.2.2.2)), ?_⟩
      have s4 := GeoLib.Builtins.eqangle_eq s4
      have h_X_1 := GeoLib.Builtins.eqangle_eq h_X_1
      try rw [GeoLib.Builtins.angMeasure_comm X B G] at s4
      try rw [GeoLib.Builtins.angMeasure_comm X B G] at h_X_1
      try rw [GeoLib.Builtins.angMeasure_comm X B G]
      linear_combination (1 : ℝ) * s4 + (1 : ℝ) * h_X_1
    have s5b : (GeoLib.between C B G) := (GeoLib.Builtins.between_symm (GeoLib.Statements.line_separation_opposite_ray B C E G h_G (GeoLib.Builtins.coll_swap_23 u2) u4 u5))
    have s6 : (((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure A B G)) = (180 : ℝ)) := by
      have h_raw := (GeoLib.Statements.straight_angle C B G A s5b (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.coll_swap_23 u2) (GeoLib.Builtins.gt_segLen_zero_ne u5))))))
      try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm C B A]
      linear_combination h_raw
    have s7 : (((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure D E F)) = (180 : ℝ)) := by
      have s5 := GeoLib.Builtins.eqangle_eq s5
      linear_combination (-1 : ℝ) * s5 + (1 : ℝ) * s6
    exact s7

theorem proof_parallel_property_corresponding_angle {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf D E)))
    (h2 : (GeoLib.ncoll B E A))
    (h3 : (GeoLib.ncoll B E D))
    (h4 : (GeoLib.corresponding A B C D E F (EuclidGeom.lineOf B E)))
    : (GeoLib.eqangle A B C D E F) := by
    have u1 : (GeoLib.coll B C E) := (GeoLib.Builtins.coll_swap_23 ((GeoLib.Statements.corresponding_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))).1)
    have u2 : (GeoLib.coll B E F) := (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.corresponding_def D E F A B C (GeoLib.Builtins.corresponding_line_comm (GeoLib.Builtins.corresponding_symm h4)) ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2)))).1)
    have u3 : (GeoLib.sameSide A D (EuclidGeom.lineOf B E)) := ((((GeoLib.Statements.corresponding_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))).2).2).1
    have u4 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) := (((((GeoLib.Statements.corresponding_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))).2).2).2).1
    have u5 : (GeoLib.gt (EuclidGeom.segLen E F) (0 : ℝ)) := (((((GeoLib.Statements.corresponding_def D E F A B C (GeoLib.Builtins.corresponding_line_comm (GeoLib.Builtins.corresponding_symm h4)) ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2)))).2).2).2).1
    have u6 : ((GeoLib.between C B E) ∨ (GeoLib.between B E F)) := (((((((GeoLib.Statements.corresponding_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))).2).2).2).2).2).1
    have u7 : ((¬ (GeoLib.between C B E)) ∨ (¬ (GeoLib.between B E F))) := (((((((GeoLib.Statements.corresponding_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))).2).2).2).2).2).2
    by_cases h_em : (GeoLib.between C B E)
    · have c2 := h_em
      have o2 : (¬ (GeoLib.between B E F)) := by
        rcases u7 with h_l_ | h_r_
        · exact False.elim (by first | exact c2 h_l_ | exact h_l_ c2)
        · exact h_r_
      have t0 : (GeoLib.same_side_interior A B E D E F (EuclidGeom.lineOf B E)) := (GeoLib.Statements.same_side_interior_from_position A B E D E F (GeoLib.Builtins.para_strict_ne_left h1) (GeoLib.Builtins.para_strict_ne_right h1) (GeoLib.Builtins.coll_refl_23 B E) u2 u3 (GeoLib.Builtins.not_between_self E B) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2))) (GeoLib.Builtins.not_between_symm o2) u5)
      have t1 : (((EuclidGeom.angMeasure A B E) + (EuclidGeom.angMeasure D E F)) = (180 : ℝ)) := (proof_parallel_property_same_side_interior A B E D E F h1 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))) t0)
      have t2 : (((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure E B A)) = (180 : ℝ)) := by
        have h_raw := (GeoLib.Statements.straight_angle C B E A c2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.coll_swap_23 u1) (GeoLib.Builtins.gt_segLen_zero_ne u4))))))
        try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_raw
        try rw [GeoLib.Builtins.angMeasure_comm C B A]
        try rw [GeoLib.Builtins.angMeasure_comm E B A] at h_raw
        try rw [GeoLib.Builtins.angMeasure_comm E B A]
        linear_combination h_raw
      have k2 : (GeoLib.eqangle A B C D E F) := by
        refine ⟨(GeoLib.Builtins.para_strict_ne_left h1), (GeoLib.Builtins.gt_segLen_zero_ne u4), (GeoLib.Builtins.para_strict_ne_right h1), (GeoLib.Builtins.gt_segLen_zero_ne u5), ?_⟩
        try rw [GeoLib.Builtins.angMeasure_comm E B A] at t1
        try rw [GeoLib.Builtins.angMeasure_comm E B A] at t2
        try rw [GeoLib.Builtins.angMeasure_comm E B A]
        linear_combination (-1 : ℝ) * t1 + (1 : ℝ) * t2
      have k3 : (GeoLib.eqangle A B C D E F) := by
        refine ⟨(GeoLib.Builtins.para_strict_ne_left h1), (GeoLib.Builtins.gt_segLen_zero_ne u4), (GeoLib.Builtins.para_strict_ne_right h1), (GeoLib.Builtins.gt_segLen_zero_ne u5), ?_⟩
        have k2 := GeoLib.Builtins.eqangle_eq k2
        linear_combination (1 : ℝ) * k2
      exact k2
    · have c1 := h_em
      have o1 : (GeoLib.between B E F) := by
        rcases u6 with h_l_ | h_r_
        · exact False.elim (by first | exact c1 h_l_ | exact h_l_ c1)
        · exact h_r_
      have s0 : (GeoLib.same_side_interior A B C B E D (EuclidGeom.lineOf B E)) := (GeoLib.Builtins.same_side_interior_swap_2 (GeoLib.Statements.same_side_interior_from_position A B C D E B (GeoLib.Builtins.para_strict_ne_left h1) (GeoLib.Builtins.para_strict_ne_right h1) (GeoLib.Builtins.coll_swap_23 u1) (GeoLib.Builtins.coll_refl_13 B E) u3 c1 u4 (GeoLib.Builtins.not_between_self B E) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2))))))
      have s1 : (((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure D E B)) = (180 : ℝ)) := (proof_parallel_property_same_side_interior A B C D E B h1 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))) (GeoLib.Builtins.same_side_interior_swap_2 s0))
      have s2 : (((EuclidGeom.angMeasure B E D) + (EuclidGeom.angMeasure D E F)) = (180 : ℝ)) := (GeoLib.Statements.straight_angle B E F D o1 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))))
      have k1 : (GeoLib.eqangle A B C D E F) := by
        refine ⟨(GeoLib.Builtins.para_strict_ne_left h1), (GeoLib.Builtins.gt_segLen_zero_ne u4), (GeoLib.Builtins.para_strict_ne_right h1), (GeoLib.Builtins.gt_segLen_zero_ne u5), ?_⟩
        try rw [GeoLib.Builtins.angMeasure_comm D E B] at s1
        try rw [GeoLib.Builtins.angMeasure_comm D E B] at s2
        try rw [GeoLib.Builtins.angMeasure_comm D E B]
        linear_combination (1 : ℝ) * s1 + (-1 : ℝ) * s2
      exact k1

theorem proof_parallel_property_corresponding_angle_directed {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf D E)))
    (h2 : (GeoLib.ncoll B E A))
    (h3 : (GeoLib.ncoll B E D))
    (h4 : (GeoLib.coll B E C))
    (h5 : (GeoLib.sameSide A D (EuclidGeom.lineOf B E)))
    (h6 : (¬ (GeoLib.between C B E)))
    (h7 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)))
    (h8 : (GeoLib.between B E F))
    : (GeoLib.eqangle A B C D E F) := by
    have s0 : (GeoLib.same_side_interior A B C B E D (EuclidGeom.lineOf B E)) := (GeoLib.Builtins.same_side_interior_swap_2 (GeoLib.Statements.same_side_interior_from_position A B C D E B (GeoLib.Builtins.para_strict_ne_left h1) (GeoLib.Builtins.para_strict_ne_right h1) h4 (GeoLib.Builtins.coll_refl_13 B E) h5 h6 h7 (GeoLib.Builtins.not_between_self B E) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2))))))
    have s1 : (((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure D E B)) = (180 : ℝ)) := (proof_parallel_property_same_side_interior A B C D E B h1 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))) (GeoLib.Builtins.same_side_interior_swap_2 s0))
    have s2 : (((EuclidGeom.angMeasure B E D) + (EuclidGeom.angMeasure D E F)) = (180 : ℝ)) := (GeoLib.Statements.straight_angle B E F D h8 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))))
    have s3 : (GeoLib.eqangle A B C D E F) := by
      refine ⟨(GeoLib.Builtins.para_strict_ne_left h1), (GeoLib.Builtins.gt_segLen_zero_ne h7), (GeoLib.Builtins.para_strict_ne_right h1), (GeoLib.Builtins.between_ne_23 h8), ?_⟩
      try rw [GeoLib.Builtins.angMeasure_comm D E B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm D E B] at s2
      try rw [GeoLib.Builtins.angMeasure_comm D E B]
      linear_combination (1 : ℝ) * s1 + (-1 : ℝ) * s2
    exact s3

theorem proof_median_ray_equal_angle_unique {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (M : Pt)
    (h1 : (GeoLib.midp M A B))
    (h2 : (GeoLib.coll C M D))
    (h3 : (GeoLib.sameSide C D (EuclidGeom.lineOf A B)))
    (h4 : (GeoLib.eqangle A C B A D B))
    : (GeoLib.same_point C D) := by
    have s0 : (GeoLib.coll A B M) := (GeoLib.Builtins.coll_swap_23 (((GeoLib.Statements.midpoint_def M A B h1)).2).1)
    rcases GeoLib.Builtins.coll_five_positions (GeoLib.Builtins.coll_swap_12 h2) (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A B C D h3).1)))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h1)))))) with c1 | c2 | c3 | c4 | c5
    · have t1 : (¬ (GeoLib.sameSide C D (EuclidGeom.lineOf A M))) := (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Statements.segment_crosses_line_opposite_side C M D A c1 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear A B C D h3).1))) (GeoLib.Builtins.midp_between_of_ne h1 (GeoLib.Builtins.ncoll_ne_12 ((GeoLib.Statements.same_side_noncollinear A B C D h3).1)))))))
      have t2 : (GeoLib.sameSide C D (EuclidGeom.lineOf A M)) := (GeoLib.Statements.same_side_line_extend C D A B M h3 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h1)) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h1 (GeoLib.Builtins.ncoll_ne_12 ((GeoLib.Statements.same_side_noncollinear A B C D h3).1))))))
      exact False.elim (t1 t2)
    · have t3 : (GeoLib.coll A B D) := by
        have h_sub := (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h1))
        have h_eq_ := c2
        unfold GeoLib.same_point at h_eq_
        first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
      have t6 : (GeoLib.ncoll A B D) := ((GeoLib.Statements.same_side_noncollinear A B D C (GeoLib.Builtins.sameSide_symm h3))).1
      exact False.elim (((GeoLib.Statements.same_side_noncollinear A B C D h3).2) t3)
    · have t4 : (GeoLib.gt (EuclidGeom.angMeasure A D B) (EuclidGeom.angMeasure A C B)) := (proof_median_ray_angle_strict_monotonic A B C M D (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear A B C D h3).2)) (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.same_side_noncollinear A B C D h3).2)) ((GeoLib.Statements.same_side_noncollinear A B C D h3).1) h1 (GeoLib.Builtins.between_symm c3))
      exact False.elim (by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos t4
        have h_z_ : ((EuclidGeom.angMeasure A D B) - (EuclidGeom.angMeasure A C B)) = (0 : ℝ) := by
          have h4 := GeoLib.Builtins.eqangle_eq h4
          linear_combination (-1 : ℝ) * h4
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)
    · exact c4
    · have t5 : (GeoLib.gt (EuclidGeom.angMeasure A C B) (EuclidGeom.angMeasure A D B)) := (proof_median_ray_angle_strict_monotonic A B D M C (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear A B C D h3).1)) (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.same_side_noncollinear A B C D h3).1)) ((GeoLib.Statements.same_side_noncollinear A B C D h3).2) h1 (GeoLib.Builtins.between_symm c5))
      exact False.elim (by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos t5
        have h_z_ : ((EuclidGeom.angMeasure A C B) - (EuclidGeom.angMeasure A D B)) = (0 : ℝ) := by
          have h4 := GeoLib.Builtins.eqangle_eq h4
          linear_combination (1 : ℝ) * h4
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)

theorem proof_parallel_cut_inner_between {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt)
    (h1 : (GeoLib.between A D B))
    (h2 : (GeoLib.coll A E C))
    (h3 : (GeoLib.para_strict (EuclidGeom.lineOf D E) (EuclidGeom.lineOf B C)))
    (h4 : (GeoLib.ncoll A B C))
    : (GeoLib.between A E C) := by
    have p1 : (GeoLib.sameSide B C (EuclidGeom.lineOf D E)) := (GeoLib.Statements.para_strict_same_side D E B C h3)
    have p2 : (¬ (GeoLib.sameSide A B (EuclidGeom.lineOf D E))) := (GeoLib.Statements.segment_crosses_line_opposite_side A D B E h1 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h1))) (Ne.symm (GeoLib.Builtins.between_ne_12 h1)))))))
    have p3 : (¬ (GeoLib.sameSide A C (EuclidGeom.lineOf D E))) := (GeoLib.Builtins.not_sameSide_symm (GeoLib.Statements.same_side_opposite_side B C A (EuclidGeom.lineOf D E) p1 (GeoLib.Builtins.not_sameSide_symm p2)))
    have p4 : (¬ (GeoLib.sameSide_inclusive A C (EuclidGeom.lineOf D E))) := (GeoLib.Statements.opposite_side_strict A C D E p3 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h1))) (Ne.symm (GeoLib.Builtins.between_ne_12 h1)))))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2))))
    have p5 : (GeoLib.between A E C) := (GeoLib.Statements.opposite_side_crossing_between A C D E E p4 (GeoLib.Builtins.coll_refl_23 D E) (GeoLib.Builtins.coll_swap_23 h2))
    exact p5

theorem proof_parallel_cut_outer_between {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt)
    (h1 : (GeoLib.between D A B))
    (h2 : (GeoLib.coll A E C))
    (h3 : (GeoLib.para_strict (EuclidGeom.lineOf D E) (EuclidGeom.lineOf B C)))
    (h4 : (GeoLib.ncoll A B C))
    : (GeoLib.between E A C) := by
    have q1 : (GeoLib.sameSide D E (EuclidGeom.lineOf B C)) := (GeoLib.Statements.para_strict_same_side B C D E (GeoLib.Builtins.para_strict_symm h3))
    have q2 : (GeoLib.interior A B C D) := (GeoLib.Statements.interior_from_segment_point C B D A (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1)) (GeoLib.Builtins.between_symm h1))
    have q3 : (GeoLib.sameSide A D (EuclidGeom.lineOf B C)) := ((GeoLib.Statements.interior_sides B C D A q2)).1
    have q4 : (GeoLib.sameSide A E (EuclidGeom.lineOf B C)) := (GeoLib.Statements.same_side_transitive D A E (EuclidGeom.lineOf B C) (GeoLib.Builtins.sameSide_symm q3) q1)
    have q5 : (GeoLib.sameSide B C (EuclidGeom.lineOf D E)) := (GeoLib.Statements.para_strict_same_side D E B C h3)
    have q6 : (GeoLib.interior A B E D) := (GeoLib.Statements.interior_from_segment_point E B D A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.between_symm h1))
    have q7 : (GeoLib.sameSide A B (EuclidGeom.lineOf D E)) := ((GeoLib.Statements.interior_sides D E B A (GeoLib.Builtins.interior_symm q6))).1
    have q8 : (GeoLib.sameSide A C (EuclidGeom.lineOf D E)) := (GeoLib.Statements.same_side_transitive B A C (EuclidGeom.lineOf D E) (GeoLib.Builtins.sameSide_symm q7) q5)
    rcases GeoLib.Builtins.coll_five_positions (GeoLib.Builtins.coll_swap_23 h2) (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h1)))))) with c1 | c2 | c3 | c4 | c5
    · exact (GeoLib.Builtins.between_symm c1)
    · exact False.elim ((Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h1)))))) c2)
    · have r1 : (¬ (GeoLib.sameSide A C (EuclidGeom.lineOf D E))) := (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Statements.segment_crosses_line_opposite_side A E C D c3 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear D E A B q7).1))))))
      exact False.elim (r1 q8)
    · exact False.elim ((Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2))) c4)
    · have t1 : (¬ (GeoLib.sameSide A E (EuclidGeom.lineOf B C))) := (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Statements.segment_crosses_line_opposite_side A C E B c5 (GeoLib.Builtins.ncoll_swap_23 h4)))
      exact False.elim (t1 q4)

theorem proof_parallel_property_alternate_interior_angle {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf D E)))
    (h2 : (GeoLib.ncoll B E A))
    (h3 : (GeoLib.ncoll B E D))
    (h4 : (GeoLib.alternate_interior A B C D E F (EuclidGeom.lineOf B E)))
    : (GeoLib.eqangle A B C D E F) := by
    obtain ⟨A2, h_A2⟩ := GeoLib.Builtins.exists_extend A B (GeoLib.Builtins.para_strict_ne_left h1)
    have u1 : (¬ (GeoLib.sameSide A D (EuclidGeom.lineOf B E))) := ((((GeoLib.Statements.alternate_interior_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))).2).2).1
    have u2 : (GeoLib.coll B C E) := (GeoLib.Builtins.coll_swap_23 ((GeoLib.Statements.alternate_interior_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))).1)
    have u3 : (GeoLib.coll B E F) := (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.alternate_interior_def D E F A B C (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_symm h4)) ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2)))).1)
    have u4 : (¬ (GeoLib.between C B E)) := (((((GeoLib.Statements.alternate_interior_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))).2).2).2).1
    have u5 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) := ((((((GeoLib.Statements.alternate_interior_def A B C D E F h4 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))).2).2).2).2).1
    have u6 : (¬ (GeoLib.between B E F)) := (GeoLib.Builtins.not_between_symm (((((GeoLib.Statements.alternate_interior_def D E F A B C (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_symm h4)) ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2)))).2).2).2).1)
    have u7 : (GeoLib.gt (EuclidGeom.segLen E F) (0 : ℝ)) := ((((((GeoLib.Statements.alternate_interior_def D E F A B C (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_symm h4)) ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2)))).2).2).2).2).1
    have x1 : (¬ (GeoLib.sameSide A A2 (EuclidGeom.lineOf B E))) := (GeoLib.Statements.segment_crosses_line_opposite_side A B A2 E h_A2 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2))
    have x2 : (GeoLib.sameSide A2 D (EuclidGeom.lineOf B E)) := (GeoLib.Statements.plane_separation_two_classes A A2 D B E ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2)))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_A2)) (GeoLib.Builtins.between_ne_23 h_A2))))) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)) x1 u1)
    have x3 : (GeoLib.same_side_interior A2 B C D E F (EuclidGeom.lineOf B E)) := (GeoLib.Statements.same_side_interior_from_position A2 B C D E F (Ne.symm (GeoLib.Builtins.between_ne_23 h_A2)) (GeoLib.Builtins.para_strict_ne_right h1) (GeoLib.Builtins.coll_swap_23 u2) u3 x2 u4 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.alternate_interior_ne_23 h4)) (GeoLib.Builtins.not_between_symm u6) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.alternate_interior_ne_56 h4)))
    have s1 : (((EuclidGeom.angMeasure A2 B C) + (EuclidGeom.angMeasure D E F)) = (180 : ℝ)) := (proof_parallel_property_same_side_interior A2 B C D E F (GeoLib.Builtins.para_strict_symm (GeoLib.Builtins.para_strict_coll_replace_right (GeoLib.Builtins.para_strict_symm h1) (GeoLib.Builtins.between_coll h_A2) (GeoLib.Builtins.coll_refl_23 A B) (Ne.symm (GeoLib.Builtins.between_ne_23 h_A2)))) ((GeoLib.Statements.same_side_noncollinear B E A2 D x2).1) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm h1)).2)))) x3)
    have n1 : (GeoLib.ncoll A B C) := (proof_collinear_point_off_line B C A A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne ((GeoLib.Statements.para_strict_noncollinear A B D E h1).2) (GeoLib.Builtins.coll_swap_23 u2) (GeoLib.Builtins.alternate_interior_ne_23 h4)))) (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.para_strict_ne_left h1)))
    have s2 : (((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure C B A2)) = (180 : ℝ)) := (GeoLib.Statements.straight_angle A B A2 C h_A2 n1)
    have s3 : (GeoLib.eqangle A B C D E F) := by
      refine ⟨(GeoLib.Builtins.para_strict_ne_left h1), (GeoLib.Builtins.alternate_interior_ne_23 h4), (GeoLib.Builtins.para_strict_ne_right h1), (GeoLib.Builtins.alternate_interior_ne_56 h4), ?_⟩
      try rw [GeoLib.Builtins.angMeasure_comm C B A2] at s1
      try rw [GeoLib.Builtins.angMeasure_comm C B A2] at s2
      try rw [GeoLib.Builtins.angMeasure_comm C B A2]
      linear_combination (-1 : ℝ) * s1 + (1 : ℝ) * s2
    exact s3

theorem proof_parallelogram_property_opposite_angle {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (A ≠ D))
    (hwfd3 : (B ≠ C))
    (hwfd4 : (C ≠ D))
    (h1 : (GeoLib.parallelogram A B C D))
    : ((GeoLib.eqangle B A D B C D) ∧ (GeoLib.eqangle A B C A D C)) := by
    have s1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) := (GeoLib.Statements.parallelogram_def_c1 A B C D hwfd1 hwfd4 h1)
    have s2 : (GeoLib.para_strict (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Statements.parallelogram_def_c1 A D C B hwfd2 (Ne.symm hwfd3) (GeoLib.Builtins.parallelogram_rev h1)))
    have x1 : (¬ (GeoLib.sameSide B D (EuclidGeom.lineOf A C))) := (GeoLib.Statements.parallelogram_diagonal_opposite_side A B C D (GeoLib.Builtins.quad_ne_13_parallelogram h1) h1)
    have x2 : (GeoLib.alternate_interior A C D B A C (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Statements.alternate_interior_on_segment D C A B (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Builtins.not_sameSide_symm x1)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev h1)))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 h1))))))
    have x3 : (GeoLib.alternate_interior A C B C A D (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Statements.alternate_interior_on_segment B C A D (GeoLib.Builtins.not_sameSide_line_comm x1) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev h1))))))
    have s3 : (GeoLib.eqangle A C D B A C) := (GeoLib.Builtins.eqangle_swap_lhs (proof_parallel_property_alternate_interior_angle D C A B A C (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm s1))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev h1)))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_1 x2))))
    have s4 : (GeoLib.eqangle A C B C A D) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (proof_parallel_property_alternate_interior_angle B C A D A C (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_symm s2)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev h1)))) (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Builtins.alternate_interior_swap_1 x3))))))
    have s5 : (GeoLib.cong A C A C) := GeoLib.Builtins.segment_reflexive A C
    have s6 : (GeoLib.congtri A B C C D A) := (GeoLib.Builtins.congtri_swap_23 (proof_congruent_triangle_judgment_asa A C B C A D (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_symm s3)) (GeoLib.Builtins.cong_swap_rhs s5) s4 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))))
    have s7 : (GeoLib.eqangle A B C A D C) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 B A C D C A (Ne.symm hwfd1) hwfd3 (Ne.symm hwfd4) (Ne.symm hwfd2) (GeoLib.Builtins.congtri_swap_12 s6)))
    have x4 : (GeoLib.interior C B A D) := (GeoLib.Statements.parallelogram_vertex_interior_opposite_angle A B C D hwfd1 hwfd2 h1)
    have x5 : (GeoLib.interior A B C D) := (GeoLib.Statements.parallelogram_vertex_interior_opposite_angle C B A D (Ne.symm hwfd3) hwfd4 (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle (GeoLib.Builtins.parallelogram_cycle h1))))
    have s8 : ((EuclidGeom.angMeasure D A B) = ((EuclidGeom.angMeasure C A B) + (EuclidGeom.angMeasure D A C))) := by
      have h_raw := (GeoLib.Statements.angle_sum_split D A B C (GeoLib.Builtins.interior_symm x4))
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      try rw [GeoLib.Builtins.angMeasure_comm D A B] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm D A B]
      try rw [GeoLib.Builtins.angMeasure_comm D A C] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm D A C]
      linear_combination h_raw
    have s9 : ((EuclidGeom.angMeasure B C D) = ((EuclidGeom.angMeasure A C D) + (EuclidGeom.angMeasure B C A))) := by
      have h_raw := (GeoLib.Statements.angle_sum_split B C D A x5)
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      linear_combination h_raw
    have s10 : (GeoLib.eqangle B A D B C D) := by
      refine ⟨(Ne.symm hwfd1), hwfd2, hwfd3, hwfd4, ?_⟩
      have s3 := GeoLib.Builtins.eqangle_eq s3
      have s4 := GeoLib.Builtins.eqangle_eq s4
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s3
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s4
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s8
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s9
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s3
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s4
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s8
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s9
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      try rw [GeoLib.Builtins.angMeasure_comm D A B] at s3
      try rw [GeoLib.Builtins.angMeasure_comm D A B] at s4
      try rw [GeoLib.Builtins.angMeasure_comm D A B] at s8
      try rw [GeoLib.Builtins.angMeasure_comm D A B] at s9
      try rw [GeoLib.Builtins.angMeasure_comm D A B]
      try rw [GeoLib.Builtins.angMeasure_comm D A C] at s3
      try rw [GeoLib.Builtins.angMeasure_comm D A C] at s4
      try rw [GeoLib.Builtins.angMeasure_comm D A C] at s8
      try rw [GeoLib.Builtins.angMeasure_comm D A C] at s9
      try rw [GeoLib.Builtins.angMeasure_comm D A C]
      linear_combination (-1 : ℝ) * s3 + (-1 : ℝ) * s4 + (1 : ℝ) * s8 + (-1 : ℝ) * s9
    exact ⟨s10, s7⟩

theorem proof_parallelogram_property_opposite_cong {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.parallelogram A B C D))
    : ((GeoLib.cong A B C D) ∧ (GeoLib.cong B C A D)) := by
    have s1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) := (GeoLib.Statements.parallelogram_def_c1 A B C D (GeoLib.Builtins.quad_ne_12_parallelogram h1) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle h1))) h1)
    have s2 : (GeoLib.para_strict (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Statements.parallelogram_def_c1 A D C B (GeoLib.Builtins.quad_ne_12_parallelogram (GeoLib.Builtins.parallelogram_rev h1)) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (GeoLib.Builtins.parallelogram_rev h1)))
    have x1 : (¬ (GeoLib.sameSide B D (EuclidGeom.lineOf A C))) := (GeoLib.Statements.parallelogram_diagonal_opposite_side A B C D (GeoLib.Builtins.quad_ne_13_parallelogram h1) h1)
    have x2 : (GeoLib.alternate_interior A C D B A C (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Statements.alternate_interior_on_segment D C A B (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Builtins.not_sameSide_symm x1)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev h1)))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 h1))))))
    have x3 : (GeoLib.alternate_interior A C B C A D (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Statements.alternate_interior_on_segment B C A D (GeoLib.Builtins.not_sameSide_line_comm x1) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev h1))))))
    have s3 : (GeoLib.eqangle A C D B A C) := (GeoLib.Builtins.eqangle_swap_lhs (proof_parallel_property_alternate_interior_angle D C A B A C (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm s1))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev h1)))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_1 x2))))
    have s4 : (GeoLib.eqangle A C B C A D) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (proof_parallel_property_alternate_interior_angle B C A D A C (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_symm s2)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev h1)))) (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Builtins.alternate_interior_swap_1 x3))))))
    have s5 : (GeoLib.cong A C A C) := GeoLib.Builtins.segment_reflexive A C
    have s6 : (GeoLib.congtri A B C C D A) := (GeoLib.Builtins.congtri_swap_23 (proof_congruent_triangle_judgment_asa A C B C A D (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_symm s3)) (GeoLib.Builtins.cong_swap_rhs s5) s4 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))))
    have s7 : (GeoLib.cong A B C D) := ((GeoLib.Statements.congruent_triangle_property_line_equal A B C C D A s6)).1
    have s8 : (GeoLib.cong A D B C) := (GeoLib.Builtins.cong_swap_rhs ((GeoLib.Statements.congruent_triangle_property_line_equal A D C C B A (GeoLib.Builtins.congtri_swap_12 (GeoLib.Builtins.congtri_swap_23 (GeoLib.Builtins.congtri_swap_12 (GeoLib.Builtins.congtri_symm s6)))))).1)
    exact ⟨s7, (GeoLib.Builtins.cong_symm s8)⟩

theorem proof_parallelogram_property_diagonal_bisect {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (M : Pt)
    (h1 : (GeoLib.parallelogram A B C D))
    (h2 : (GeoLib.coll A M C))
    (h3 : (GeoLib.coll B M D))
    : ((GeoLib.midp M A C) ∧ (GeoLib.midp M B D)) := by
    have s1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) := (GeoLib.Statements.parallelogram_def_c1 A B C D (GeoLib.Builtins.quad_ne_12_parallelogram h1) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle h1))) h1)
    have s2 : (GeoLib.cong A B C D) := ((proof_parallelogram_property_opposite_cong A B C D h1)).1
    have x1 : (¬ (GeoLib.sameSide B D (EuclidGeom.lineOf A C))) := (GeoLib.Statements.parallelogram_diagonal_opposite_side A B C D (GeoLib.Builtins.quad_ne_13_parallelogram h1) h1)
    have x2 : (¬ (GeoLib.sameSide A C (EuclidGeom.lineOf B D))) := (GeoLib.Statements.parallelogram_diagonal_opposite_side B A D C (GeoLib.Builtins.quad_ne_13_parallelogram (GeoLib.Builtins.parallelogram_cycle h1)) (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle h1)))
    have x3 : (GeoLib.alternate_interior A C D B A C (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Statements.alternate_interior_on_segment D C A B (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Builtins.not_sameSide_symm x1)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev h1)))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 h1))))))
    have x4 : (GeoLib.alternate_interior A B D B D C (EuclidGeom.lineOf B D)) := (GeoLib.Builtins.alternate_interior_swap_1 (GeoLib.Statements.alternate_interior_on_segment A B D C x2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle h1)))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle h1)))))
    have s3 : (GeoLib.eqangle A C D B A C) := (GeoLib.Builtins.eqangle_swap_lhs (proof_parallel_property_alternate_interior_angle D C A B A C (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm s1))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev h1)))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_1 x3))))
    have s4 : (GeoLib.eqangle A B D B D C) := (GeoLib.Builtins.eqangle_swap_rhs (proof_parallel_property_alternate_interior_angle A B D C D B s1 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle h1)))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle h1))) (GeoLib.Builtins.alternate_interior_swap_2 x4)))
    have y1 : (¬ (GeoLib.sameSide_inclusive A C (EuclidGeom.lineOf B D))) := (GeoLib.Statements.opposite_side_strict A C B D x2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle h1)))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle h1))))
    have y2 : (GeoLib.between A M C) := (GeoLib.Statements.opposite_side_crossing_between A C B D M y1 (GeoLib.Builtins.coll_swap_23 h3) (GeoLib.Builtins.coll_swap_23 h2))
    have y3 : (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))) := (GeoLib.Statements.opposite_side_strict B D A C x1 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 h1)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev h1))))
    have y4 : (GeoLib.between B M D) := (GeoLib.Statements.opposite_side_crossing_between B D A C M y3 (GeoLib.Builtins.coll_swap_23 h2) (GeoLib.Builtins.coll_swap_23 h3))
    have s3b : (GeoLib.eqangle B A M D C M) := by
      have h_ray_0 := GeoLib.Builtins.ang_ray_between_right D y2
      have h_ray_1 := GeoLib.Builtins.ang_ray_between_left B y2
      refine ⟨(Ne.symm (GeoLib.Builtins.quad_ne_12_parallelogram h1)), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle h1)))) h3), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle h1)))), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle h1))) h3), ?_⟩
      have s3 := GeoLib.Builtins.eqangle_eq s3
      try rw [GeoLib.Builtins.angMeasure_comm D C A] at s3
      try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm D C A]
      linear_combination (-1 : ℝ) * s3 + (-1 : ℝ) * h_ray_0 + (1 : ℝ) * h_ray_1
    have s4b : (GeoLib.eqangle A B M C D M) := by
      have h_ray_0 := GeoLib.Builtins.ang_ray_between_right C y4
      have h_ray_1 := GeoLib.Builtins.ang_ray_between_left A y4
      refine ⟨(GeoLib.Builtins.quad_ne_12_parallelogram h1), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h2)))), (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle h1))), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev h1)))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h2)))), ?_⟩
      have s4 := GeoLib.Builtins.eqangle_eq s4
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at s4
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm C D B]
      linear_combination (1 : ℝ) * s4 + (-1 : ℝ) * h_ray_0 + (1 : ℝ) * h_ray_1
    have s5 : (GeoLib.congtri A B M C D M) := (proof_congruent_triangle_judgment_asa A B M C D M s3b s2 s4b (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 h1)) y2)))
    have s6 : (GeoLib.cong A M C M) := ((GeoLib.Statements.congruent_triangle_property_line_equal A M B C M D (GeoLib.Builtins.congtri_swap_23 s5))).1
    have s7 : (GeoLib.midp M A C) := (GeoLib.Statements.midpoint_judgment_cong M A C s6 y2)
    have s8 : (GeoLib.cong B M D M) := ((GeoLib.Statements.congruent_triangle_property_line_equal B M A D M C (GeoLib.Builtins.congtri_swap_23 (GeoLib.Builtins.congtri_swap_12 s5)))).1
    have s9 : (GeoLib.midp M B D) := (GeoLib.Statements.midpoint_judgment_cong M B D s8 y4)
    exact ⟨s7, s9⟩

theorem proof_rhombus_four_sides_property {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.parallelogram A B C D))
    (h2 : (GeoLib.cong A B B C))
    : ((GeoLib.cong A B B C) ∧ (GeoLib.cong B C C D) ∧ (GeoLib.cong C D A D) ∧ (GeoLib.cong A D A B)) := by
    have s0 : (GeoLib.cong A B B C) := by
      unfold GeoLib.cong at ⊢ h2
      linear_combination (1 : ℝ) * h2
    have s1 : (GeoLib.cong A B C D) := ((proof_parallelogram_property_opposite_cong A B C D h1)).1
    have s2 : (GeoLib.cong A D B C) := (GeoLib.Builtins.cong_swap_rhs ((proof_parallelogram_property_opposite_cong A D C B (GeoLib.Builtins.parallelogram_rev h1))).1)
    have s3 : (GeoLib.cong B C C D) := by
      unfold GeoLib.cong at ⊢ h2 s1
      linear_combination (-1 : ℝ) * h2 + (1 : ℝ) * s1
    have s4 : (GeoLib.cong A D C D) := by
      unfold GeoLib.cong at ⊢ s1 s2 h2
      linear_combination (1 : ℝ) * s1 + (1 : ℝ) * s2 + (-1 : ℝ) * h2
    have s5 : (GeoLib.cong A B A D) := by
      unfold GeoLib.cong at ⊢ s2 h2
      linear_combination (-1 : ℝ) * s2 + (1 : ℝ) * h2
    exact ⟨h2, s3, (GeoLib.Builtins.cong_symm s4), (GeoLib.Builtins.cong_symm s5)⟩

theorem proof_rhombus_judgment_diagonal_bisects_angle {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.parallelogram A B C D))
    (h2 : (GeoLib.eqangle B A C C A D))
    (h3 : (GeoLib.ncoll A B C))
    : (GeoLib.cong A B B C) := by
    have s1 : (¬ (GeoLib.sameSide B D (EuclidGeom.lineOf A C))) := (GeoLib.Statements.parallelogram_diagonal_opposite_side A B C D (GeoLib.Builtins.quad_ne_13_parallelogram h1) h1)
    have s2 : (GeoLib.alternate_interior A C B C A D (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Statements.alternate_interior_on_segment B C A D (GeoLib.Builtins.not_sameSide_line_comm s1) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev h1))))))
    have s3 : (GeoLib.para_strict (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Statements.parallelogram_def_c1 A D C B (GeoLib.Builtins.quad_ne_12_parallelogram (GeoLib.Builtins.parallelogram_rev h1)) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (GeoLib.Builtins.parallelogram_rev h1)))
    have s4 : (GeoLib.eqangle A C B C A D) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (proof_parallel_property_alternate_interior_angle B C A D A C (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_symm s3)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev h1)))) (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Builtins.alternate_interior_swap_1 s2))))))
    have s5 : (GeoLib.eqangle A C B B A C) := by
      refine ⟨(GeoLib.Builtins.quad_ne_13_parallelogram h1), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))), (Ne.symm (GeoLib.Builtins.quad_ne_12_parallelogram h1)), (GeoLib.Builtins.quad_ne_13_parallelogram h1), ?_⟩
      have h2 := GeoLib.Builtins.eqangle_eq h2
      have s4 := GeoLib.Builtins.eqangle_eq s4
      linear_combination (-1 : ℝ) * h2 + (1 : ℝ) * s4
    have s6 : (GeoLib.cong A B B C) := (GeoLib.Builtins.cong_swap_lhs (proof_isosceles_triangle_judgment_angle_equal B A C (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_symm s5)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 h1))))
    have s7 : (GeoLib.cong A B B C) := by
      unfold GeoLib.cong at ⊢ s6
      linear_combination (1 : ℝ) * s6
    exact s6

theorem proof_same_side_not_between {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (X : Pt) (P : Pt) (A : Pt) (C : Pt)
    (h1 : (GeoLib.sameSide X P (EuclidGeom.lineOf A C)))
    : (¬ (GeoLib.between X A P)) := by
    have n1 : (GeoLib.ncoll A C X) := ((GeoLib.Statements.same_side_noncollinear A C X P h1)).1
    by_cases h_em : (GeoLib.between P A X)
    · have c1 := h_em
      have a1 : (¬ (GeoLib.sameSide P X (EuclidGeom.lineOf A C))) := (GeoLib.Statements.segment_crosses_line_opposite_side P A X C c1 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear A C X P h1).2))))
      exact False.elim (a1 (GeoLib.Builtins.sameSide_symm h1))
    · have c2 := h_em
      exact (GeoLib.Builtins.not_between_symm c2)

theorem proof_crossbar_existence {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt)
    (h1 : (GeoLib.interior P B A C))
    (h2 : (GeoLib.sameSide P A (EuclidGeom.lineOf B C)))
    : (∃ (X : Pt), ((GeoLib.onRay X (EuclidGeom.rayOf A P)) ∧ (GeoLib.between B X C))) := by
    have s1 : (¬ (GeoLib.sameSide_inclusive B C (EuclidGeom.lineOf A P))) := (GeoLib.Statements.interior_opposite_sides B A C P h1)
    have s2 : (GeoLib.sameSide C P (EuclidGeom.lineOf A B)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides B A C P h1)).1))
    have s3 : (GeoLib.sameSide B P (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides C A B P (GeoLib.Builtins.interior_symm h1))).1))
    have s4 : (GeoLib.ncoll A B C) := ((GeoLib.Statements.same_side_noncollinear A B C P s2)).1
    have s5 : (¬ (GeoLib.same_point B C)) := ((GeoLib.Statements.ncoll_distinct B C A ((GeoLib.Statements.same_side_noncollinear B C P A h2).2))).1
    have s6 : (¬ (GeoLib.para_strict (EuclidGeom.lineOf A P) (EuclidGeom.lineOf B C))) := (proof_opposite_sides_not_parallel B C A P (GeoLib.Builtins.ncoll_ne_12 ((GeoLib.Statements.same_side_noncollinear B C P A h2).1)) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 s1)) (GeoLib.Builtins.not_sameSide_of_not_inclusive s1))
    obtain ⟨X, h_X_1, h_X_2⟩ := GeoLib.Builtins.exists_intersection_lines (EuclidGeom.lineOf A P) (EuclidGeom.lineOf B C) (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 s1))) (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.ncoll_ne_12 ((GeoLib.Statements.same_side_noncollinear B C P A h2).1))) (GeoLib.Builtins.not_para_of_not_para_strict_ncoll s6 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 s1))))
    have s7 : (GeoLib.between B X C) := (GeoLib.Statements.opposite_side_crossing_between B C A P X s1 (GeoLib.Builtins.coll_of_onLine_lineOf h_X_1) (GeoLib.Builtins.coll_of_onLine_lineOf h_X_2))
    have s8 : (¬ (GeoLib.between B C X)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.between_unique_middle C X B (GeoLib.Builtins.between_symm s7))).1)
    have s9 : (¬ (GeoLib.same_point C X)) := (Ne.symm (GeoLib.Statements.between_right_distinct B X C s7))
    have s10 : (GeoLib.gt (EuclidGeom.segLen C X) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length C X (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 s1)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_X_1)))))
    have s11 : (GeoLib.sameSide B X (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.out_same_side C A B X (GeoLib.Builtins.coll_of_onLine_lineOf h_X_2) s8 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 s1)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_X_1))))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear B C P A h2).2)))))
    have s12 : (GeoLib.sameSide P X (EuclidGeom.lineOf A C)) := (GeoLib.Statements.same_side_transitive B P X (EuclidGeom.lineOf A C) s3 s11)
    have s13 : (¬ (GeoLib.between P A X)) := (proof_same_side_not_between P X A C s12)
    have s14 : (GeoLib.onRay X (EuclidGeom.rayOf A P)) := (GeoLib.Statements.onRay_from_collinear_forward X A P (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 s1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_X_1))) (GeoLib.Builtins.not_between_symm s13))
    have e0 : (∃ (X : Pt), ((GeoLib.onRay X (EuclidGeom.rayOf A P)) ∧ (GeoLib.between B X C))) := ⟨X, s14, s7⟩
    exact e0

theorem proof_side_angle_inequality {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.gt (EuclidGeom.segLen A C) (EuclidGeom.segLen A B)))
    : (GeoLib.gt (EuclidGeom.angMeasure A B C) (EuclidGeom.angMeasure A C B)) := by
    rcases GeoLib.Builtins.angle_trichotomy (GeoLib.Builtins.ncoll_ne_12 h1) (GeoLib.Builtins.ncoll_ne_23 h1) (GeoLib.Builtins.ncoll_ne_13 h1) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)) with c1 | c3 | c2
    · have s1 : (GeoLib.cong A B A C) := (proof_isosceles_triangle_judgment_angle_equal A B C c1 h1)
      exact False.elim (by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos h2
        have h_z_ : ((EuclidGeom.segLen A C) - (EuclidGeom.segLen A B)) = (0 : ℝ) := by
          unfold GeoLib.cong at s1
          linear_combination (-1 : ℝ) * s1
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)
    · exact c3
    · have s2 : (GeoLib.gt (EuclidGeom.segLen A B) (EuclidGeom.segLen A C)) := (proof_angle_side_inequality A B C h1 c2)
      exact False.elim (GeoLib.Builtins.gt_asym_false h2 s2)

theorem proof_similar_triangle_perimeter_ratio {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (K : Pt) (L : Pt) (M : Pt) (P : Pt) (Q : Pt) (R : Pt)
    (hwfd1 : (K ≠ L))
    (hwfd2 : (K ≠ M))
    (hwfd3 : (L ≠ M))
    (h1 : (GeoLib.simtri K L M P Q R))
    : ((((((EuclidGeom.segLen P Q) + (EuclidGeom.segLen Q R)) + (EuclidGeom.segLen R P)) / (((EuclidGeom.segLen K L) + (EuclidGeom.segLen L M)) + (EuclidGeom.segLen M K))) = ((EuclidGeom.segLen P Q) / (EuclidGeom.segLen K L))) ∧ (((((EuclidGeom.segLen P Q) + (EuclidGeom.segLen Q R)) + (EuclidGeom.segLen R P)) / (((EuclidGeom.segLen K L) + (EuclidGeom.segLen L M)) + (EuclidGeom.segLen M K))) = ((EuclidGeom.segLen Q R) / (EuclidGeom.segLen L M))) ∧ (((((EuclidGeom.segLen P Q) + (EuclidGeom.segLen Q R)) + (EuclidGeom.segLen R P)) / (((EuclidGeom.segLen K L) + (EuclidGeom.segLen L M)) + (EuclidGeom.segLen M K))) = ((EuclidGeom.segLen R P) / (EuclidGeom.segLen M K)))) := by
    have s1 : (GeoLib.eqratio K L L M P Q Q R) := (GeoLib.Builtins.eqratio_alt ((GeoLib.Statements.similar_triangle_property_ratio K L M P Q R h1)).1)
    have s2 : (GeoLib.eqratio K M L M P R Q R) := (GeoLib.Builtins.eqratio_swap_4 (GeoLib.Builtins.eqratio_swap_2 (GeoLib.Builtins.eqratio_alt ((GeoLib.Statements.similar_triangle_property_ratio K M L P R Q (GeoLib.Builtins.simtri_swap_23 h1))).1)))
    have n3 : (GeoLib.ncoll K L M) := ((GeoLib.Statements.simtri_noncollinear K L M P Q R h1)).1
    have n0 : (¬ (GeoLib.same_point K L)) := ((GeoLib.Statements.ncoll_distinct K L M (GeoLib.Builtins.simtri_ncoll_left h1))).1
    have n1 : (¬ (GeoLib.same_point L M)) := ((GeoLib.Statements.ncoll_distinct L M K (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.simtri_ncoll_left h1))))).1
    have n2 : (¬ (GeoLib.same_point K M)) := ((GeoLib.Statements.ncoll_distinct K M L (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.simtri_ncoll_left h1)))).1
    have p0 : (GeoLib.gt (EuclidGeom.segLen K L) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length K L hwfd1)
    have p1 : (GeoLib.gt (EuclidGeom.segLen L M) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length L M hwfd3)
    have p2 : (GeoLib.gt (EuclidGeom.segLen K M) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length K M hwfd2)
    have s6 : (GeoLib.eqratio K L K M P Q P R) := (GeoLib.Builtins.eqratio_swap_3 (GeoLib.Builtins.eqratio_swap_1 (GeoLib.Builtins.eqratio_alt ((GeoLib.Statements.similar_triangle_property_ratio L K M Q P R (GeoLib.Builtins.simtri_swap_12 h1))).1)))
    have c1 : (((EuclidGeom.segLen K L) * (EuclidGeom.segLen Q R)) = ((EuclidGeom.segLen L M) * (EuclidGeom.segLen P Q))) := by
      have h_er_0 : GeoLib.eqratio K L L M P Q Q R := s1
      unfold GeoLib.eqratio at h_er_0
      linear_combination (1 : ℝ) * h_er_0
    have c2 : (((EuclidGeom.segLen L M) * (EuclidGeom.segLen R P)) = ((EuclidGeom.segLen M K) * (EuclidGeom.segLen Q R))) := by
      have h_er_0 : GeoLib.eqratio K M L M P R Q R := s2
      unfold GeoLib.eqratio at h_er_0
      try rw [GeoLib.Builtins.segLen_comm M K] at h_er_0
      try rw [GeoLib.Builtins.segLen_comm M K]
      try rw [GeoLib.Builtins.segLen_comm R P] at h_er_0
      try rw [GeoLib.Builtins.segLen_comm R P]
      linear_combination (-1 : ℝ) * h_er_0
    have c3 : (((EuclidGeom.segLen M K) * (EuclidGeom.segLen P Q)) = ((EuclidGeom.segLen K L) * (EuclidGeom.segLen R P))) := by
      have h_er_0 : GeoLib.eqratio K L K M P Q P R := s6
      unfold GeoLib.eqratio at h_er_0
      try rw [GeoLib.Builtins.segLen_comm M K] at h_er_0
      try rw [GeoLib.Builtins.segLen_comm M K]
      try rw [GeoLib.Builtins.segLen_comm R P] at h_er_0
      try rw [GeoLib.Builtins.segLen_comm R P]
      linear_combination (-1 : ℝ) * h_er_0
    have q0 : (GeoLib.gt (((EuclidGeom.segLen K L) + (EuclidGeom.segLen L M)) + (EuclidGeom.segLen K M)) (0 : ℝ)) := by
      have h_diff : ((((EuclidGeom.segLen K L) + (EuclidGeom.segLen L M)) + (EuclidGeom.segLen K M)) - (0 : ℝ)) = (((EuclidGeom.segLen K L) - (0 : ℝ)) + ((EuclidGeom.segLen L M) - (0 : ℝ)) + ((EuclidGeom.segLen K M) - (0 : ℝ))) := by
        first | done | linear_combination
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (add_pos (add_pos (GeoLib.Builtins.gt_sub_pos p0) (GeoLib.Builtins.gt_sub_pos p1)) (GeoLib.Builtins.gt_sub_pos p2))
    have s3 : (((((EuclidGeom.segLen P Q) + (EuclidGeom.segLen Q R)) + (EuclidGeom.segLen R P)) / (((EuclidGeom.segLen K L) + (EuclidGeom.segLen L M)) + (EuclidGeom.segLen M K))) = ((EuclidGeom.segLen P Q) / (EuclidGeom.segLen K L))) := by
      have h_nz_b_ := (_root_.ne_of_gt q0)
      have h_nz_d_ := (_root_.ne_of_gt p0)
      try rw [GeoLib.Builtins.segLen_comm M K]
      try rw [GeoLib.Builtins.segLen_comm R P]
      rw [div_eq_div_iff h_nz_b_ h_nz_d_]
      try rw [GeoLib.Builtins.segLen_comm M K] at c1
      try rw [GeoLib.Builtins.segLen_comm M K] at c3
      try rw [GeoLib.Builtins.segLen_comm M K]
      try rw [GeoLib.Builtins.segLen_comm R P] at c1
      try rw [GeoLib.Builtins.segLen_comm R P] at c3
      try rw [GeoLib.Builtins.segLen_comm R P]
      linear_combination (1 : ℝ) * c1 + (-1 : ℝ) * c3
    have s4 : (((((EuclidGeom.segLen P Q) + (EuclidGeom.segLen Q R)) + (EuclidGeom.segLen R P)) / (((EuclidGeom.segLen K L) + (EuclidGeom.segLen L M)) + (EuclidGeom.segLen M K))) = ((EuclidGeom.segLen Q R) / (EuclidGeom.segLen L M))) := by
      have h_nz_b_ := (_root_.ne_of_gt q0)
      have h_nz_d_ := (_root_.ne_of_gt p1)
      try rw [GeoLib.Builtins.segLen_comm M K]
      try rw [GeoLib.Builtins.segLen_comm R P]
      rw [div_eq_div_iff h_nz_b_ h_nz_d_]
      try rw [GeoLib.Builtins.segLen_comm M K] at c1
      try rw [GeoLib.Builtins.segLen_comm M K] at c2
      try rw [GeoLib.Builtins.segLen_comm M K]
      try rw [GeoLib.Builtins.segLen_comm R P] at c1
      try rw [GeoLib.Builtins.segLen_comm R P] at c2
      try rw [GeoLib.Builtins.segLen_comm R P]
      linear_combination (-1 : ℝ) * c1 + (1 : ℝ) * c2
    have s5 : (((((EuclidGeom.segLen P Q) + (EuclidGeom.segLen Q R)) + (EuclidGeom.segLen R P)) / (((EuclidGeom.segLen K L) + (EuclidGeom.segLen L M)) + (EuclidGeom.segLen M K))) = ((EuclidGeom.segLen R P) / (EuclidGeom.segLen M K))) := by
      have h_nz_b_ := (_root_.ne_of_gt q0)
      have h_nz_d_ := (_root_.ne_of_gt p2)
      try rw [GeoLib.Builtins.segLen_comm M K]
      try rw [GeoLib.Builtins.segLen_comm R P]
      rw [div_eq_div_iff h_nz_b_ h_nz_d_]
      try rw [GeoLib.Builtins.segLen_comm M K] at c2
      try rw [GeoLib.Builtins.segLen_comm M K] at c3
      try rw [GeoLib.Builtins.segLen_comm M K]
      try rw [GeoLib.Builtins.segLen_comm R P] at c2
      try rw [GeoLib.Builtins.segLen_comm R P] at c3
      try rw [GeoLib.Builtins.segLen_comm R P]
      linear_combination (-1 : ℝ) * c2 + (1 : ℝ) * c3
    exact ⟨s3, s4, s5⟩

theorem proof_square_property_area {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.square A B C D))
    : ((EuclidGeom.quadArea A B C D) = ((EuclidGeom.segLen A B) ^ (2 : ℕ))) := by
    have s1 : (GeoLib.parallelogram A B C D) := (GeoLib.Statements.square_def_c1 A B C D h1)
    have s2 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) := (GeoLib.Statements.square_def_c2 A B C D (GeoLib.Builtins.quad_ne_12_square h1) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.square_ncoll_123 h1)) h1)
    have s3 : (GeoLib.cong A B B C) := (GeoLib.Statements.square_def_c3 A B C D h1)
    have s3b : (GeoLib.rectangle A B C D) := GeoLib.Builtins.rectangle_def_intro_builtin s1 s2
    have s4 : ((EuclidGeom.quadArea A B C D) = ((EuclidGeom.segLen A B) * (EuclidGeom.segLen B C))) := (GeoLib.Statements.area_rectangle A B C D s3b)
    have s5 : ((EuclidGeom.quadArea A B C D) = ((EuclidGeom.segLen A B) ^ (2 : ℕ))) := by
      have h_sub_eq_ := s4
      try rw [h_sub_eq_]
      have h_sc_0 := s3
      unfold GeoLib.cong at h_sc_0
      try rw [h_sub_eq_] at h_sc_0
      linear_combination ((-(EuclidGeom.segLen A B))) * h_sc_0
    exact s5

theorem proof_square_rhombus_rectangle_property {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (A ≠ D))
    (hwfd3 : (B ≠ C))
    (hwfd4 : (C ≠ D))
    (h1 : (GeoLib.square A B C D))
    : ((GeoLib.cong A B B C) ∧ (GeoLib.cong B C C D) ∧ (GeoLib.cong C D A D) ∧ (GeoLib.cong A D A B) ∧ (GeoLib.perp (EuclidGeom.lineOf B C) (EuclidGeom.lineOf C D)) ∧ (GeoLib.perp (EuclidGeom.lineOf C D) (EuclidGeom.lineOf A D)) ∧ (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf A B))) := by
    have s1 : (GeoLib.cong A B B C) := ((GeoLib.Statements.square_property_side_cong A B C D h1)).1
    have s2 : (GeoLib.cong B C C D) := ((GeoLib.Statements.square_property_side_cong B C D A (GeoLib.Builtins.square_cycle h1))).1
    have s3 : (GeoLib.cong A D C D) := (GeoLib.Builtins.cong_swap_rhs ((GeoLib.Statements.square_property_side_cong A D C B (GeoLib.Builtins.square_rev h1))).1)
    have s4 : (GeoLib.cong A B A D) := (GeoLib.Builtins.cong_swap_lhs ((GeoLib.Statements.square_property_side_cong B A D C (GeoLib.Builtins.square_rev (GeoLib.Builtins.square_cycle h1)))).1)
    have p1 : (GeoLib.parallelogram A B C D) := (GeoLib.Statements.square_def_c1 A B C D h1)
    have p2 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) := (GeoLib.Statements.square_def_c2 A B C D hwfd1 hwfd3 h1)
    have s5 : (GeoLib.perp (EuclidGeom.lineOf B C) (EuclidGeom.lineOf C D)) := ((proof_rectangle_four_right_angles_property A B C D hwfd2 hwfd4 p1 p2)).1
    have s6 : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf C D)) := (((proof_rectangle_four_right_angles_property C B A D hwfd4 hwfd2 (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle (GeoLib.Builtins.parallelogram_cycle p1))) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm p2))))).2).1
    have s7 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf A D)) := (GeoLib.Builtins.perp_line_comm_left ((proof_rectangle_four_right_angles_property C B A D hwfd4 hwfd2 (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle (GeoLib.Builtins.parallelogram_cycle p1))) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm p2))))).1)
    exact ⟨s1, s2, (GeoLib.Builtins.cong_symm s3), (GeoLib.Builtins.cong_symm s4), s5, (GeoLib.Builtins.perp_symm s6), (GeoLib.Builtins.perp_symm s7)⟩

theorem proof_stewart_collinear_inner {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.between B D C))
    (h2 : (GeoLib.between B A C))
    : (((((EuclidGeom.segLen A B) ^ (2 : ℕ)) * (EuclidGeom.segLen D C)) + (((EuclidGeom.segLen A C) ^ (2 : ℕ)) * (EuclidGeom.segLen B D))) = ((((EuclidGeom.segLen B D) * (EuclidGeom.segLen D C)) + ((EuclidGeom.segLen A D) ^ (2 : ℕ))) * (EuclidGeom.segLen B C))) := by
    have t1 : (((EuclidGeom.segLen B D) + (EuclidGeom.segLen D C)) = (EuclidGeom.segLen B C)) := (GeoLib.Statements.segment_sum_split B D C (GeoLib.Builtins.between_to_inclusive h1))
    have t2 : (¬ (GeoLib.same_point B D)) := (GeoLib.Statements.between_left_distinct B D C h1)
    have t3 : (¬ (GeoLib.same_point B C)) := (GeoLib.Statements.between_endpoints_distinct B D C h1)
    have t4 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B C (GeoLib.Builtins.between_ne_13 h1))
    have t5 : (GeoLib.coll A B D) := (GeoLib.Builtins.coll_swap_12 (GeoLib.Statements.collinear_transitive B C A D (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll h2)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll h1)) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_13 h1))))
    rcases GeoLib.Builtins.coll_five_positions (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 t5)) (GeoLib.Builtins.between_ne_12 h1) with i1 | i2 | i3 | i4 | i5
    · have k1 : (¬ (GeoLib.between A B C)) := ((GeoLib.Statements.between_unique_middle B A C h2)).1
      have k2 : (¬ (GeoLib.same_point B C)) := (GeoLib.Statements.between_endpoints_distinct B D C h1)
      have k3 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B C (GeoLib.Builtins.between_ne_13 h1))
      have k4 : (GeoLib.between C B D) := (GeoLib.Builtins.between_symm (GeoLib.Statements.line_separation_opposite_ray B C A D (GeoLib.Builtins.between_symm i1) (GeoLib.Builtins.between_coll h2) (GeoLib.Builtins.not_between_symm k1) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_13 h1))))
      have k5 : (¬ (GeoLib.between C B D)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.between_unique_middle B D C h1)).1)
      exact False.elim (k5 k4)
    · have m1 : (¬ (GeoLib.same_point A B)) := (Ne.symm (GeoLib.Statements.between_left_distinct B A C h2))
      exact False.elim ((GeoLib.Builtins.between_ne_12 h2) i2)
    · have p1 : (GeoLib.between A D C) := ((GeoLib.Statements.between_exchange B A D C i3 h1)).1
      have p2 : (((EuclidGeom.segLen A D) + (EuclidGeom.segLen B A)) = (EuclidGeom.segLen B D)) := by
        have h_raw := (GeoLib.Statements.segment_sum_split D A B (GeoLib.Builtins.between_to_inclusive (GeoLib.Builtins.between_symm i3)))
        try rw [GeoLib.Builtins.segLen_comm B A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm B A]
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination h_raw
      have p3 : (((EuclidGeom.segLen A D) + (EuclidGeom.segLen D C)) = (EuclidGeom.segLen A C)) := (GeoLib.Statements.segment_sum_split A D C (GeoLib.Builtins.between_to_inclusive p1))
      have p4 : (((((EuclidGeom.segLen A B) ^ (2 : ℕ)) * (EuclidGeom.segLen D C)) + (((EuclidGeom.segLen A C) ^ (2 : ℕ)) * (EuclidGeom.segLen B D))) = ((((EuclidGeom.segLen B D) * (EuclidGeom.segLen D C)) + ((EuclidGeom.segLen A D) ^ (2 : ℕ))) * (EuclidGeom.segLen B C))) := by
        have h_sub_eq_ := t1
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm D C]
        try rw [← h_sub_eq_]
        have h_sc_0 := p2
        try rw [GeoLib.Builtins.segLen_comm B A] at h_sc_0
        try rw [← h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm B A] at h_sc_0
        have h_sc_1 := p3
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_1
        try rw [← h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination (((EuclidGeom.segLen A B) * (EuclidGeom.segLen C D)) + (-((EuclidGeom.segLen C D) * (EuclidGeom.segLen A D))) + ((EuclidGeom.segLen A C) * (EuclidGeom.segLen B D)) + (-((EuclidGeom.segLen B D) * (EuclidGeom.segLen A D)))) * h_sc_0 + (((EuclidGeom.segLen A B) * (EuclidGeom.segLen B D)) + (-((EuclidGeom.segLen C D) * (EuclidGeom.segLen B D))) + (-((EuclidGeom.segLen A C) * (EuclidGeom.segLen B D))) + (-((EuclidGeom.segLen B D) * (EuclidGeom.segLen B D)))) * h_sc_1
      exact p4
    · have q1 : ((EuclidGeom.segLen A D) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length A D (Eq.symm i4))
      have q2 : (GeoLib.cong A B B D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.length_same_point_extend A D B (Eq.symm i4)))
      have q3 : (GeoLib.cong A C C D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.length_same_point_extend A D C (Eq.symm i4)))
      have q4 : (((((EuclidGeom.segLen A B) ^ (2 : ℕ)) * (EuclidGeom.segLen D C)) + (((EuclidGeom.segLen A C) ^ (2 : ℕ)) * (EuclidGeom.segLen B D))) = ((((EuclidGeom.segLen B D) * (EuclidGeom.segLen D C)) + ((EuclidGeom.segLen A D) ^ (2 : ℕ))) * (EuclidGeom.segLen B C))) := by
        have h_sub_eq_ := t1
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm D C]
        try rw [← h_sub_eq_]
        have h_sc_0 := q1
        try rw [← h_sub_eq_] at h_sc_0
        have h_sc_1 := q2
        unfold GeoLib.cong at h_sc_1
        try rw [← h_sub_eq_] at h_sc_1
        have h_sc_2 := q3
        unfold GeoLib.cong at h_sc_2
        try rw [← h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination ((-((EuclidGeom.segLen C D) * (EuclidGeom.segLen A D))) + (-((EuclidGeom.segLen B D) * (EuclidGeom.segLen A D)))) * h_sc_0 + (((EuclidGeom.segLen A B) * (EuclidGeom.segLen C D)) + ((EuclidGeom.segLen C D) * (EuclidGeom.segLen C D)) + ((EuclidGeom.segLen C D) * (EuclidGeom.segLen B D)) + (-((EuclidGeom.segLen A C) * (EuclidGeom.segLen A C)))) * h_sc_1 + (((EuclidGeom.segLen A B) * (EuclidGeom.segLen C D)) + ((EuclidGeom.segLen A B) * (EuclidGeom.segLen A C))) * h_sc_2
      exact q4
    · have r1 : (GeoLib.between C A D) := (GeoLib.Builtins.between_symm ((GeoLib.Statements.between_exchange B D A C i5 h2)).1)
      have r2 : (((EuclidGeom.segLen B D) + (EuclidGeom.segLen D A)) = (EuclidGeom.segLen B A)) := (GeoLib.Statements.segment_sum_split B D A (GeoLib.Builtins.between_to_inclusive i5))
      have r3 : (((EuclidGeom.segLen A C) + (EuclidGeom.segLen D A)) = (EuclidGeom.segLen D C)) := by
        have h_raw := (GeoLib.Statements.segment_sum_split C A D (GeoLib.Builtins.between_to_inclusive r1))
        try rw [GeoLib.Builtins.segLen_comm C A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have r4 : (((((EuclidGeom.segLen A B) ^ (2 : ℕ)) * (EuclidGeom.segLen D C)) + (((EuclidGeom.segLen A C) ^ (2 : ℕ)) * (EuclidGeom.segLen B D))) = ((((EuclidGeom.segLen B D) * (EuclidGeom.segLen D C)) + ((EuclidGeom.segLen A D) ^ (2 : ℕ))) * (EuclidGeom.segLen B C))) := by
        have h_sub_eq_ := t1
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm D C]
        try rw [← h_sub_eq_]
        have h_sc_0 := r2
        try rw [GeoLib.Builtins.segLen_comm B A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        try rw [← h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm B A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        have h_sc_1 := r3
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_1
        try rw [← h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination ((-((EuclidGeom.segLen A B) * (EuclidGeom.segLen C D))) + (-((EuclidGeom.segLen C D) * (EuclidGeom.segLen A D))) + (-((EuclidGeom.segLen A C) * (EuclidGeom.segLen B D))) + (-((EuclidGeom.segLen B D) * (EuclidGeom.segLen A D)))) * h_sc_0 + ((-((EuclidGeom.segLen A B) * (EuclidGeom.segLen B D))) + ((EuclidGeom.segLen C D) * (EuclidGeom.segLen B D)) + ((EuclidGeom.segLen A C) * (EuclidGeom.segLen B D)) + ((EuclidGeom.segLen B D) * (EuclidGeom.segLen B D))) * h_sc_1
      exact r4

theorem proof_stewart_collinear {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h5 : (GeoLib.between B D C))
    (h6 : (GeoLib.coll A B C))
    : (((((EuclidGeom.segLen A B) ^ (2 : ℕ)) * (EuclidGeom.segLen D C)) + (((EuclidGeom.segLen A C) ^ (2 : ℕ)) * (EuclidGeom.segLen B D))) = ((((EuclidGeom.segLen B D) * (EuclidGeom.segLen D C)) + ((EuclidGeom.segLen A D) ^ (2 : ℕ))) * (EuclidGeom.segLen B C))) := by
    have t1 : (((EuclidGeom.segLen B D) + (EuclidGeom.segLen D C)) = (EuclidGeom.segLen B C)) := (GeoLib.Statements.segment_sum_split B D C (GeoLib.Builtins.between_to_inclusive h5))
    rcases GeoLib.Builtins.coll_five_positions (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h6)) (GeoLib.Builtins.between_ne_13 h5) with c1 | c2 | c3 | c4 | c5
    · have a1 : (GeoLib.between A B D) := (GeoLib.Builtins.between_symm ((GeoLib.Statements.between_exchange C D B A (GeoLib.Builtins.between_symm h5) c1)).1)
      have a1b : (GeoLib.between A D C) := (GeoLib.Builtins.between_symm ((GeoLib.Statements.between_exchange C D B A (GeoLib.Builtins.between_symm h5) c1)).2)
      have a2 : (((EuclidGeom.segLen B A) + (EuclidGeom.segLen D B)) = (EuclidGeom.segLen D A)) := by
        have h_raw := (GeoLib.Statements.segment_sum_split A B D (GeoLib.Builtins.between_to_inclusive a1))
        try rw [GeoLib.Builtins.segLen_comm B A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm B A]
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination h_raw
      have a3 : (((EuclidGeom.segLen C D) + (EuclidGeom.segLen D A)) = (EuclidGeom.segLen C A)) := (GeoLib.Statements.segment_sum_split C D A (GeoLib.Builtins.between_to_inclusive (GeoLib.Builtins.between_symm a1b)))
      have a4 : (((((EuclidGeom.segLen A B) ^ (2 : ℕ)) * (EuclidGeom.segLen D C)) + (((EuclidGeom.segLen A C) ^ (2 : ℕ)) * (EuclidGeom.segLen B D))) = ((((EuclidGeom.segLen B D) * (EuclidGeom.segLen D C)) + ((EuclidGeom.segLen A D) ^ (2 : ℕ))) * (EuclidGeom.segLen B C))) := by
        have h_sub_eq_ := t1
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm D C]
        try rw [← h_sub_eq_]
        have h_sc_0 := a2
        try rw [GeoLib.Builtins.segLen_comm B A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        try rw [← h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm B A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        have h_sc_1 := a3
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_1
        try rw [← h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination (((EuclidGeom.segLen A B) * (EuclidGeom.segLen C D)) + ((EuclidGeom.segLen C D) * (EuclidGeom.segLen A D)) + (-((EuclidGeom.segLen A C) * (EuclidGeom.segLen B D))) + ((EuclidGeom.segLen B D) * (EuclidGeom.segLen A D))) * h_sc_0 + ((-((EuclidGeom.segLen A B) * (EuclidGeom.segLen B D))) + (-((EuclidGeom.segLen C D) * (EuclidGeom.segLen B D))) + (-((EuclidGeom.segLen A C) * (EuclidGeom.segLen B D))) + (-((EuclidGeom.segLen B D) * (EuclidGeom.segLen B D)))) * h_sc_1
      exact a4
    · have b1 : ((EuclidGeom.segLen A B) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length A B (Eq.symm c2))
      have b2 : (GeoLib.cong A D B D) := (GeoLib.Statements.length_same_point_extend A B D (Eq.symm c2))
      have b3 : (GeoLib.cong A C B C) := (GeoLib.Statements.length_same_point_extend A B C (Eq.symm c2))
      have b4 : (((((EuclidGeom.segLen A B) ^ (2 : ℕ)) * (EuclidGeom.segLen D C)) + (((EuclidGeom.segLen A C) ^ (2 : ℕ)) * (EuclidGeom.segLen B D))) = ((((EuclidGeom.segLen B D) * (EuclidGeom.segLen D C)) + ((EuclidGeom.segLen A D) ^ (2 : ℕ))) * (EuclidGeom.segLen B C))) := by
        have h_sub_eq_ := b1
        try rw [GeoLib.Builtins.segLen_comm D C]
        try rw [h_sub_eq_]
        have h_sc_0 := t1
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_0
        have h_sc_1 := b2
        unfold GeoLib.cong at h_sc_1
        try rw [h_sub_eq_] at h_sc_1
        have h_sc_2 := b3
        unfold GeoLib.cong at h_sc_2
        try rw [h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination ((-((EuclidGeom.segLen A C) * (EuclidGeom.segLen B D))) + (-((EuclidGeom.segLen B D) * (EuclidGeom.segLen B D))) + ((EuclidGeom.segLen A D) * (EuclidGeom.segLen A D))) * h_sc_0 + ((-((EuclidGeom.segLen C D) * (EuclidGeom.segLen B D))) + (-((EuclidGeom.segLen C D) * (EuclidGeom.segLen A D))) + (-((EuclidGeom.segLen B D) * (EuclidGeom.segLen B D))) + (-((EuclidGeom.segLen B D) * (EuclidGeom.segLen A D)))) * h_sc_1 + (((EuclidGeom.segLen C D) * (EuclidGeom.segLen B D)) + ((EuclidGeom.segLen A C) * (EuclidGeom.segLen B D)) + ((EuclidGeom.segLen B D) * (EuclidGeom.segLen B D))) * h_sc_2
      exact b4
    · have e1 : (((((EuclidGeom.segLen A B) ^ (2 : ℕ)) * (EuclidGeom.segLen D C)) + (((EuclidGeom.segLen A C) ^ (2 : ℕ)) * (EuclidGeom.segLen B D))) = ((((EuclidGeom.segLen B D) * (EuclidGeom.segLen D C)) + ((EuclidGeom.segLen A D) ^ (2 : ℕ))) * (EuclidGeom.segLen B C))) := (proof_stewart_collinear_inner A B C D h5 c3)
      exact e1
    · have f1 : ((EuclidGeom.segLen A C) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length A C (Eq.symm c4))
      have f2 : (GeoLib.cong A D C D) := (GeoLib.Statements.length_same_point_extend A C D (Eq.symm c4))
      have f3 : (GeoLib.cong A B B C) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.length_same_point_extend A C B (Eq.symm c4)))
      have f4 : (((((EuclidGeom.segLen A B) ^ (2 : ℕ)) * (EuclidGeom.segLen D C)) + (((EuclidGeom.segLen A C) ^ (2 : ℕ)) * (EuclidGeom.segLen B D))) = ((((EuclidGeom.segLen B D) * (EuclidGeom.segLen D C)) + ((EuclidGeom.segLen A D) ^ (2 : ℕ))) * (EuclidGeom.segLen B C))) := by
        have h_sub_eq_ := f1
        try rw [GeoLib.Builtins.segLen_comm D C]
        try rw [h_sub_eq_]
        have h_sc_0 := t1
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_0
        have h_sc_1 := f2
        unfold GeoLib.cong at h_sc_1
        try rw [h_sub_eq_] at h_sc_1
        have h_sc_2 := f3
        unfold GeoLib.cong at h_sc_2
        try rw [h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination ((-((EuclidGeom.segLen A B) * (EuclidGeom.segLen C D))) + (-((EuclidGeom.segLen C D) * (EuclidGeom.segLen C D))) + ((EuclidGeom.segLen A D) * (EuclidGeom.segLen A D))) * h_sc_0 + ((-((EuclidGeom.segLen C D) * (EuclidGeom.segLen C D))) + (-((EuclidGeom.segLen C D) * (EuclidGeom.segLen B D))) + (-((EuclidGeom.segLen C D) * (EuclidGeom.segLen A D))) + (-((EuclidGeom.segLen B D) * (EuclidGeom.segLen A D)))) * h_sc_1 + (((EuclidGeom.segLen A B) * (EuclidGeom.segLen C D)) + ((EuclidGeom.segLen C D) * (EuclidGeom.segLen C D)) + ((EuclidGeom.segLen C D) * (EuclidGeom.segLen B D))) * h_sc_2
      exact f4
    · have h1 : (GeoLib.between A C D) := (GeoLib.Builtins.between_symm ((GeoLib.Statements.between_exchange B D C A h5 c5)).1)
      have h1b : (GeoLib.between A D B) := (GeoLib.Builtins.between_symm ((GeoLib.Statements.between_exchange B D C A h5 c5)).2)
      have h2 : (((EuclidGeom.segLen C A) + (EuclidGeom.segLen D C)) = (EuclidGeom.segLen D A)) := by
        have h_raw := (GeoLib.Statements.segment_sum_split A C D (GeoLib.Builtins.between_to_inclusive h1))
        try rw [GeoLib.Builtins.segLen_comm C A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have h3 : (((EuclidGeom.segLen B D) + (EuclidGeom.segLen D A)) = (EuclidGeom.segLen B A)) := (GeoLib.Statements.segment_sum_split B D A (GeoLib.Builtins.between_to_inclusive (GeoLib.Builtins.between_symm h1b)))
      have h4 : (((((EuclidGeom.segLen A B) ^ (2 : ℕ)) * (EuclidGeom.segLen D C)) + (((EuclidGeom.segLen A C) ^ (2 : ℕ)) * (EuclidGeom.segLen B D))) = ((((EuclidGeom.segLen B D) * (EuclidGeom.segLen D C)) + ((EuclidGeom.segLen A D) ^ (2 : ℕ))) * (EuclidGeom.segLen B C))) := by
        have h_sub_eq_ := t1
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm D C]
        try rw [← h_sub_eq_]
        have h_sc_0 := h2
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_0
        try rw [← h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_0
        have h_sc_1 := h3
        try rw [GeoLib.Builtins.segLen_comm B A] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_1
        try rw [← h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm B A] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination ((-((EuclidGeom.segLen A B) * (EuclidGeom.segLen C D))) + ((EuclidGeom.segLen C D) * (EuclidGeom.segLen A D)) + ((EuclidGeom.segLen A C) * (EuclidGeom.segLen B D)) + ((EuclidGeom.segLen B D) * (EuclidGeom.segLen A D))) * h_sc_0 + ((-((EuclidGeom.segLen A B) * (EuclidGeom.segLen C D))) + (-((EuclidGeom.segLen C D) * (EuclidGeom.segLen C D))) + (-((EuclidGeom.segLen C D) * (EuclidGeom.segLen A C))) + (-((EuclidGeom.segLen C D) * (EuclidGeom.segLen B D)))) * h_sc_1
      exact h4

theorem proof_triangle_angle_sum {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    : ((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C A)) + (EuclidGeom.angMeasure C A B)) = (180 : ℝ)) := by
    let BC : EuclidGeom.Line Pt := EuclidGeom.lineOf B C
    have h_BC_1 : GeoLib.onLine B BC := GeoLib.Builtins.onLine_lineOf_left (GeoLib.Builtins.ncoll_ne_23 h1)
    have h_BC_2 : GeoLib.onLine C BC := GeoLib.Builtins.onLine_lineOf_right (GeoLib.Builtins.ncoll_ne_23 h1)
    obtain ⟨XY, h_XY_1, h_XY_2⟩ := GeoLib.Builtins.exists_parallel_through A BC (GeoLib.Builtins.validLine_of_onLine h_BC_1)
    obtain ⟨Y, h_Y_1, h_Y_2, h_Y_3⟩ := GeoLib.Builtins.exists_point_on_line_sameSide XY A B C h_XY_1 (GeoLib.Builtins.not_onLine_of_para_onLines_ncoll h_XY_1 h_BC_1 h_BC_2 h_XY_2 h1) h1
    obtain ⟨X, h_X⟩ := GeoLib.Builtins.exists_extend Y A (Ne.symm (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear A B Y C h_Y_2).1)))
    have q1 : (GeoLib.sameSide B C (EuclidGeom.lineOf A Y)) := (GeoLib.Statements.para_strict_same_side A Y B C (GeoLib.Builtins.para_strict_of_para_onLines_ncoll h_XY_1 h_Y_1 (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear A B Y C h_Y_2).1)) h_BC_1 h_BC_2 h_XY_2 h1))
    have q2 : (GeoLib.interior C B A Y) := (GeoLib.Statements.interior_from_two_sides B A Y C (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm h_Y_2)) (GeoLib.Builtins.sameSide_symm q1))
    have q3 : (¬ (GeoLib.sameSide_inclusive B Y (EuclidGeom.lineOf A C))) := (GeoLib.Statements.interior_opposite_sides B A Y C q2)
    have q4 : (¬ (GeoLib.sameSide X Y (EuclidGeom.lineOf A B))) := (GeoLib.Statements.segment_crosses_line_opposite_side X A Y B (GeoLib.Builtins.between_symm h_X) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A B Y C h_Y_2).1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_X)) (GeoLib.Builtins.between_ne_23 h_X))))))
    have q5 : (¬ (GeoLib.sameSide C X (EuclidGeom.lineOf A B))) := (GeoLib.Statements.same_side_opposite_side Y C X (EuclidGeom.lineOf A B) h_Y_2 (GeoLib.Builtins.not_sameSide_symm q4))
    have a1 : (GeoLib.alternate_interior A B C B A X (EuclidGeom.lineOf A B)) := (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Statements.alternate_interior_on_segment C B A X (GeoLib.Builtins.not_sameSide_line_comm q5) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A B Y C h_Y_2).1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_X)) (GeoLib.Builtins.between_ne_23 h_X))))))
    have a2 : (GeoLib.alternate_interior A C B C A Y (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Statements.alternate_interior_on_segment B C A Y (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Builtins.not_sameSide_of_not_inclusive q3)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A Y B C q1).2)))))
    have pX : (GeoLib.para_strict (EuclidGeom.lineOf A X) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm (GeoLib.Statements.para_line_extend B C A Y X (Ne.symm (GeoLib.Builtins.between_ne_23 h_X)) (GeoLib.Builtins.para_strict_of_para_onLines_ncoll h_BC_1 h_BC_2 (GeoLib.Builtins.ncoll_ne_23 h1) h_Y_1 h_XY_1 (GeoLib.Builtins.para_symm h_XY_2) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A B Y C h_Y_2).1)))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_X)))))
    have pY : (GeoLib.para_strict (EuclidGeom.lineOf A Y) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm (GeoLib.Statements.para_line_extend B C A X Y (Ne.symm (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear A B Y C h_Y_2).1))) (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_symm pX)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_X))))))
    have s1 : (GeoLib.eqangle A B C B A X) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (proof_parallel_property_alternate_interior_angle C B A X A B (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm pX))) (GeoLib.Builtins.ncoll_swap_12 h1) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear A X B C pX).1))) (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Builtins.alternate_interior_swap_1 a1))))))
    have s2 : (GeoLib.eqangle A C B C A Y) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (proof_parallel_property_alternate_interior_angle B C A Y A C (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_symm pY)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h1)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear A Y B C q1).2))) (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Builtins.alternate_interior_swap_1 a2))))))
    have s3a : (((EuclidGeom.angMeasure B A Y) + (EuclidGeom.angMeasure X A B)) = (180 : ℝ)) := by
      have h_raw := (GeoLib.Statements.straight_angle Y A X B h_X (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear A B Y C h_Y_2).1))))
      try rw [GeoLib.Builtins.angMeasure_comm X A B] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm X A B]
      try rw [GeoLib.Builtins.angMeasure_comm Y A B] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm Y A B]
      linear_combination h_raw
    have s3b : ((EuclidGeom.angMeasure B A Y) = ((EuclidGeom.angMeasure B A C) + (EuclidGeom.angMeasure C A Y))) := (GeoLib.Statements.angle_sum_split B A Y C q2)
    have s3 : ((((EuclidGeom.angMeasure B A C) + (EuclidGeom.angMeasure C A Y)) + (EuclidGeom.angMeasure X A B)) = (180 : ℝ)) := by
      try rw [GeoLib.Builtins.angMeasure_comm X A B] at s3a
      try rw [GeoLib.Builtins.angMeasure_comm X A B] at s3b
      try rw [GeoLib.Builtins.angMeasure_comm X A B]
      linear_combination (1 : ℝ) * s3a + (-1 : ℝ) * s3b
    have s4 : ((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B A C)) + (EuclidGeom.angMeasure B C A)) = (180 : ℝ)) := by
      have s1 := GeoLib.Builtins.eqangle_eq s1
      have s2 := GeoLib.Builtins.eqangle_eq s2
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s1
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s2
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s3
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      try rw [GeoLib.Builtins.angMeasure_comm X A B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm X A B] at s2
      try rw [GeoLib.Builtins.angMeasure_comm X A B] at s3
      try rw [GeoLib.Builtins.angMeasure_comm X A B]
      linear_combination (1 : ℝ) * s1 + (1 : ℝ) * s2 + (1 : ℝ) * s3
    have h_goal_0 : ((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C A)) + (EuclidGeom.angMeasure C A B)) = (180 : ℝ)) := by
      have s1 := GeoLib.Builtins.eqangle_eq s1
      have s2 := GeoLib.Builtins.eqangle_eq s2
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s1
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s2
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s3a
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s3b
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s2
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s3a
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s3b
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      try rw [GeoLib.Builtins.angMeasure_comm X A B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm X A B] at s2
      try rw [GeoLib.Builtins.angMeasure_comm X A B] at s3a
      try rw [GeoLib.Builtins.angMeasure_comm X A B] at s3b
      try rw [GeoLib.Builtins.angMeasure_comm X A B]
      linear_combination (1 : ℝ) * s1 + (1 : ℝ) * s2 + (1 : ℝ) * s3a + (-1 : ℝ) * s3b
    exact h_goal_0

theorem proof_circle_tangent_half {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O : Pt) (W : EuclidGeom.Circle Pt) (A : Pt) (T : Pt) (X : Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle X W))
    (h4 : (GeoLib.perp (EuclidGeom.lineOf A T) (EuclidGeom.lineOf A O)))
    (h5 : (GeoLib.sameSide X T (EuclidGeom.lineOf A O)))
    : (GeoLib.sameSide X O (EuclidGeom.lineOf A T)) := by
    have s2 : ((EuclidGeom.angMeasure T A O) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 T A O A (GeoLib.Builtins.onCircle_ne_centre h2 h1) (GeoLib.Builtins.perp_line_comm_right h4) (GeoLib.Builtins.coll_refl_23 O A))
    have s3 : (GeoLib.cong A O O X) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.circle_radius_cong A X O W h2 h3 h1))
    have s4 : (GeoLib.eqangle A X O O A X) := (GeoLib.Builtins.eqangle_swap_lhs (proof_isosceles_triangle_property_angle_equal O X A (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h3 h1)) (Ne.symm (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear A O X T h5).1))) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_symm s3))))
    have s5 : ((((EuclidGeom.angMeasure A X O) + (EuclidGeom.angMeasure O A X)) + (EuclidGeom.angMeasure X O A)) = (180 : ℝ)) := by
      have h_raw := (proof_triangle_angle_sum O X A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A O X T h5).1))))
      try rw [GeoLib.Builtins.angMeasure_comm O X A] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm O X A]
      try rw [GeoLib.Builtins.angMeasure_comm X A O] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm X A O]
      try rw [GeoLib.Builtins.angMeasure_comm X O A] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm X O A]
      linear_combination h_raw
    have s6 : (GeoLib.gt (EuclidGeom.angMeasure A O X) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range A O X ((GeoLib.Statements.same_side_noncollinear A O X T h5).1))).1
    have s7 : (GeoLib.gt (EuclidGeom.angMeasure O A T) (EuclidGeom.angMeasure O A X)) := by
      have h_diff : ((EuclidGeom.angMeasure O A T) - (EuclidGeom.angMeasure O A X)) = ((((1 : ℝ) / (2 : ℝ)) * ((EuclidGeom.angMeasure A O X) - (0 : ℝ)))) := by
        have s4 := GeoLib.Builtins.eqangle_eq s4
        try rw [GeoLib.Builtins.angMeasure_comm T A O] at s2
        try rw [GeoLib.Builtins.angMeasure_comm T A O] at s4
        try rw [GeoLib.Builtins.angMeasure_comm T A O] at s5
        try rw [GeoLib.Builtins.angMeasure_comm T A O]
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at s2
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at s4
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at s5
        try rw [GeoLib.Builtins.angMeasure_comm X O A]
        linear_combination (1 : ℝ) * s2 + ((1 : ℝ) / (2 : ℝ)) * s4 + ((-1 : ℝ) / (2 : ℝ)) * s5
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (mul_pos (by norm_num : (1 : ℝ) / (2 : ℝ) > 0) (GeoLib.Builtins.gt_sub_pos s6))
    have s8 : (GeoLib.interior X O A T) := (GeoLib.Statements.interior_from_smaller_angle O A T X (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm h5)) s7)
    have s9 : (GeoLib.sameSide O X (EuclidGeom.lineOf A T)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides T A O X (GeoLib.Builtins.interior_symm s8))).1))
    exact (GeoLib.Builtins.sameSide_symm s9)

theorem proof_circle_tangent_same_side {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O : Pt) (W : EuclidGeom.Circle Pt) (A : Pt) (T : Pt) (X : Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle X W))
    (h4 : (GeoLib.perp (EuclidGeom.lineOf A T) (EuclidGeom.lineOf A O)))
    (h5 : (GeoLib.gt (EuclidGeom.segLen A X) (0 : ℝ)))
    : (GeoLib.sameSide X O (EuclidGeom.lineOf A T)) := by
    obtain ⟨T2, h_T2⟩ := GeoLib.Builtins.exists_reflect_point T A
    have p0a : (¬ (GeoLib.same_point A T)) := ((GeoLib.Statements.perp_endpoints_distinct A T A O h4)).1
    have p0b : (GeoLib.gt (EuclidGeom.segLen A T) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A T (GeoLib.Builtins.perp_line_ne_left h4))
    have p0c : (GeoLib.cong A T A T2) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs ((GeoLib.Statements.midpoint_def A T T2 h_T2)).1))
    have p0d : (GeoLib.gt (EuclidGeom.segLen A T2) (0 : ℝ)) := by
      have h_diff : ((EuclidGeom.segLen A T2) - (0 : ℝ)) = ((EuclidGeom.segLen A T) - (0 : ℝ)) := by
        unfold GeoLib.cong at p0c
        linear_combination (-1 : ℝ) * p0c
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos p0b)
    have p0e : (¬ (GeoLib.same_point A T2)) := (GeoLib.Statements.positive_length_distinct A T2 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_right p0c (GeoLib.Builtins.perp_line_ne_left h4))))
    have p0 : (GeoLib.perp (EuclidGeom.lineOf A O) (EuclidGeom.lineOf A T2)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_line_extend A T T2 O A (GeoLib.Builtins.cong_ne_right p0c (GeoLib.Builtins.perp_line_ne_left h4)) h4 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_T2))))
    have p0f : ((EuclidGeom.angMeasure T A O) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 T A O A (GeoLib.Builtins.onCircle_ne_centre h2 h1) (GeoLib.Builtins.perp_line_comm_right h4) (GeoLib.Builtins.coll_refl_23 O A))
    have p0g : (GeoLib.gt (EuclidGeom.angMeasure O A T) (0 : ℝ)) := by
      have h_diff : ((EuclidGeom.angMeasure O A T) - (0 : ℝ)) = (90 : ℝ) := by
        try rw [GeoLib.Builtins.angMeasure_comm T A O] at p0f
        try rw [GeoLib.Builtins.angMeasure_comm T A O]
        linear_combination (1 : ℝ) * p0f
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have p0h : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure O A T)) := by
      have h_diff : ((180 : ℝ) - (EuclidGeom.angMeasure O A T)) = (90 : ℝ) := by
        try rw [GeoLib.Builtins.angMeasure_comm T A O] at p0f
        try rw [GeoLib.Builtins.angMeasure_comm T A O]
        linear_combination (-1 : ℝ) * p0f
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have p0i : (GeoLib.ncoll A O T) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Statements.angle_range_noncollinear O A T p0g p0h))
    by_cases h_pc_0 : (GeoLib.coll A O X)
    · have c1 : (GeoLib.coll A O X) := h_pc_0
      have k1 : (GeoLib.cong A O O X) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.circle_radius_cong A X O W h2 h3 h1))
      have k2 : (GeoLib.midp O A X) := (proof_midpoint_judgment_coll O A X c1 (GeoLib.Builtins.cong_swap_rhs k1) h5)
      have k2a : (¬ (GeoLib.same_point A X)) := (GeoLib.Statements.positive_length_distinct A X h5)
      have k2b : (GeoLib.perp (EuclidGeom.lineOf A T) (EuclidGeom.lineOf A X)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_line_extend A O X T A (GeoLib.Builtins.gt_segLen_zero_ne h5) (GeoLib.Builtins.perp_symm h4) c1))
      have k2c : ((EuclidGeom.angMeasure T A X) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 T A X A (GeoLib.Builtins.gt_segLen_zero_ne h5) (GeoLib.Builtins.perp_line_comm_right k2b) (GeoLib.Builtins.coll_refl_23 X A))
      have k2d : (GeoLib.gt (EuclidGeom.angMeasure T A X) (0 : ℝ)) := by
        have h_diff : ((EuclidGeom.angMeasure T A X) - (0 : ℝ)) = (90 : ℝ) := by
          linear_combination (1 : ℝ) * k2c
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
      have k2e : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure T A X)) := by
        have h_diff : ((180 : ℝ) - (EuclidGeom.angMeasure T A X)) = (90 : ℝ) := by
          linear_combination (-1 : ℝ) * k2c
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
      have k2f : (GeoLib.ncoll A T X) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Statements.angle_range_noncollinear T A X k2d k2e))
      have k3 : (GeoLib.interior O A T X) := (GeoLib.Statements.interior_from_segment_point T A X O (GeoLib.Builtins.right_angle_ncoll k2c) (GeoLib.Builtins.midp_between_of_ne k2 (GeoLib.Builtins.gt_segLen_zero_ne h5)))
      have k4 : (GeoLib.sameSide O X (EuclidGeom.lineOf A T)) := ((GeoLib.Statements.interior_sides A T X O k3)).1
      exact (GeoLib.Builtins.sameSide_symm k4)
    · by_cases h_pc_1 : (GeoLib.sameSide T X (EuclidGeom.lineOf A O))
      · have c2 : ((GeoLib.ncoll A O X) ∧ (GeoLib.sameSide T X (EuclidGeom.lineOf A O))) := ⟨h_pc_0, h_pc_1⟩
        have m1 : (GeoLib.sameSide O X (EuclidGeom.lineOf A T)) := (GeoLib.Builtins.sameSide_symm (proof_circle_tangent_half O W A T X h1 h2 h3 h4 (GeoLib.Builtins.sameSide_symm c2.2)))
        exact (GeoLib.Builtins.sameSide_symm m1)
      · have c3 : ((GeoLib.ncoll A O X) ∧ (¬ (GeoLib.sameSide T X (EuclidGeom.lineOf A O)))) := ⟨h_pc_0, h_pc_1⟩
        have n1 : (¬ (GeoLib.sameSide T T2 (EuclidGeom.lineOf A O))) := (GeoLib.Statements.segment_crosses_line_opposite_side T A T2 O (GeoLib.Builtins.midp_between_of_ne h_T2 (GeoLib.Builtins.midp_ne_of_ne_left h_T2 (Ne.symm (GeoLib.Builtins.perp_line_ne_left h4)))) (GeoLib.Builtins.right_angle_ncoll p0f))
        have n2 : (GeoLib.sameSide T2 X (EuclidGeom.lineOf A O)) := (GeoLib.Statements.plane_separation_two_classes T T2 X A O (GeoLib.Builtins.right_angle_ncoll p0f) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll p0f)))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_T2)) (GeoLib.Builtins.cong_ne_right p0c (GeoLib.Builtins.perp_line_ne_left h4)))))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 c3.1)) n1 c3.2)
        have n3 : (GeoLib.sameSide O X (EuclidGeom.lineOf A T2)) := (GeoLib.Builtins.sameSide_symm (proof_circle_tangent_half O W A T2 X h1 h2 h3 (GeoLib.Builtins.perp_symm p0) (GeoLib.Builtins.sameSide_symm n2)))
        have n4 : (GeoLib.sameSide O X (EuclidGeom.lineOf A T)) := (GeoLib.Statements.same_side_line_extend O X A T2 T n3 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_T2))) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.perp_line_ne_left h4)))
        exact (GeoLib.Builtins.sameSide_symm n4)

theorem proof_exterior_angle_theorem {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.between A C D))
    (h2 : (GeoLib.ncoll A B C))
    : ((EuclidGeom.angMeasure B C D) = ((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure C A B))) := by
    have s1 : (((EuclidGeom.angMeasure A C B) + (EuclidGeom.angMeasure B C D)) = (180 : ℝ)) := (GeoLib.Statements.straight_angle A C D B h1 (GeoLib.Builtins.ncoll_swap_23 h2))
    have s2 : ((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C A)) + (EuclidGeom.angMeasure C A B)) = (180 : ℝ)) := (proof_triangle_angle_sum A B C h2)
    have s3 : ((EuclidGeom.angMeasure B C D) = ((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure C A B))) := by
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s1
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s2
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s2
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      linear_combination (1 : ℝ) * s1 + (-1 : ℝ) * s2
    exact s3

theorem proof_exterior_angle_inequality {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.between A C D))
    (h2 : (GeoLib.ncoll A B C))
    : ((GeoLib.gt (EuclidGeom.angMeasure B C D) (EuclidGeom.angMeasure B A C)) ∧ (GeoLib.gt (EuclidGeom.angMeasure B C D) (EuclidGeom.angMeasure A B C))) := by
    have s1 : ((EuclidGeom.angMeasure B C D) = ((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure C A B))) := (proof_exterior_angle_theorem A B C D h1 h2)
    have s2 : (GeoLib.gt (EuclidGeom.angMeasure B A C) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range B A C (GeoLib.Builtins.ncoll_swap_12 h2))).1
    have s3 : (GeoLib.gt (EuclidGeom.angMeasure A B C) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range A B C h2)).1
    have s4 : (GeoLib.gt (EuclidGeom.angMeasure B C D) (EuclidGeom.angMeasure B A C)) := by
      have h_diff : ((EuclidGeom.angMeasure B C D) - (EuclidGeom.angMeasure B A C)) = ((EuclidGeom.angMeasure A B C) - (0 : ℝ)) := by
        try rw [GeoLib.Builtins.angMeasure_comm C A B] at s1
        try rw [GeoLib.Builtins.angMeasure_comm C A B]
        linear_combination (1 : ℝ) * s1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos s3)
    have s5 : (GeoLib.gt (EuclidGeom.angMeasure B C D) (EuclidGeom.angMeasure A B C)) := by
      have h_diff : ((EuclidGeom.angMeasure B C D) - (EuclidGeom.angMeasure A B C)) = ((EuclidGeom.angMeasure B A C) - (0 : ℝ)) := by
        try rw [GeoLib.Builtins.angMeasure_comm C A B] at s1
        try rw [GeoLib.Builtins.angMeasure_comm C A B]
        linear_combination (1 : ℝ) * s1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos s2)
    exact ⟨s4, s5⟩

theorem proof_congruent_triangle_judgment_saa {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.eqangle B A C E D F))
    (h2 : (GeoLib.eqangle A B C D E F))
    (h3 : (GeoLib.cong B C E F))
    (h4 : (GeoLib.ncoll A B C))
    : (GeoLib.congtri A B C D E F) := by
    rcases GeoLib.Builtins.segLen_trichotomy A B D E with c1 | c2 | c3
    · have u1 : (GeoLib.congtri A B C D E F) := (proof_congruent_triangle_judgment_asa A B C D E F h1 c1 h2 h4)
      exact u1
    · obtain ⟨H, h_H_1, h_H_2⟩ := GeoLib.Builtins.exists_point_on_segment_len B A D E (GeoLib.Builtins.gt_lhs_segLen_comm c2) (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1))
      have t1 : (GeoLib.congtri B C H E F D) := (GeoLib.Statements.congruent_triangle_judgment_sas B C H E F D (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h4))) h_H_1)) h3 (by
          have h_base_ := GeoLib.Builtins.eqangle_eq (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs h2))
          refine ⟨(Ne.symm (GeoLib.Builtins.eqangle_ne_23 h2)), (GeoLib.Builtins.between_ne_12 h_H_1), (Ne.symm (GeoLib.Builtins.eqangle_ne_56 h2)), (GeoLib.Builtins.eqangle_ne_45 h1), ?_⟩
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm F E D] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm H B C]
          try rw [GeoLib.Builtins.angMeasure_comm F E D]
          have h_rw1_ := (GeoLib.Builtins.ang_ray_between_left C h_H_1)
          try rw [GeoLib.Builtins.angMeasure_comm H B C] at h_rw1_
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_rw1_
          try rw [h_rw1_] at h_base_
          try rw [← h_rw1_] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm H B C] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm F E D] at h_base_
          exact h_base_) (GeoLib.Builtins.cong_swap_rhs h_H_2))
      have t2 : (GeoLib.eqangle B H C E D F) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 H B C D E F (Ne.symm (GeoLib.Builtins.between_ne_12 h_H_1)) (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h4))) (GeoLib.Builtins.between_coll h_H_1))) (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1)) (GeoLib.Builtins.eqangle_ne_56 h1) (GeoLib.Builtins.congtri_swap_12 (GeoLib.Builtins.congtri_swap_23 t1)))
      have t3 : (GeoLib.gt (EuclidGeom.angMeasure B H C) (EuclidGeom.angMeasure C A H)) := by
        have h_ci_0 := ((proof_exterior_angle_inequality A C H B (GeoLib.Builtins.between_symm h_H_1) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h4)) (GeoLib.Builtins.between_symm h_H_1))))).1
        have h_diff : ((EuclidGeom.angMeasure B H C) - (EuclidGeom.angMeasure C A H)) = ((EuclidGeom.angMeasure C H B) - (EuclidGeom.angMeasure C A H)) := by
          try rw [GeoLib.Builtins.angMeasure_comm C H B]
          first | done | linear_combination
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos h_ci_0)
      exact False.elim (by
        have h_rayc_0 := GeoLib.Builtins.ang_ray_between_right C h_H_1
        have h_pos_ := GeoLib.Builtins.gt_sub_pos t3
        have h_z_ : ((EuclidGeom.angMeasure B H C) - (EuclidGeom.angMeasure C A H)) = (0 : ℝ) := by
          have t2 := GeoLib.Builtins.eqangle_eq t2
          have h1 := GeoLib.Builtins.eqangle_eq h1
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at t2
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at h1
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_rayc_0
          try rw [GeoLib.Builtins.angMeasure_comm C A B]
          linear_combination (1 : ℝ) * t2 + (-1 : ℝ) * h1 + (-1 : ℝ) * h_rayc_0
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)
    · obtain ⟨K, h_K_1, h_K_2⟩ := GeoLib.Builtins.exists_point_on_segment_len E D A B (GeoLib.Builtins.gt_lhs_segLen_comm c3) (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h1))
      have v1 : (GeoLib.congtri A B C K E F) := (GeoLib.Builtins.congtri_swap_12 (GeoLib.Statements.congruent_triangle_judgment_sas B A C E K F (GeoLib.Builtins.ncoll_swap_12 h4) (GeoLib.Builtins.cong_swap_lhs (GeoLib.Builtins.cong_symm h_K_2)) (by
          have h_base_ := GeoLib.Builtins.eqangle_eq h2
          refine ⟨(Ne.symm (GeoLib.Builtins.eqangle_ne_12 h1)), (GeoLib.Builtins.eqangle_ne_23 h2), (Ne.symm (GeoLib.Builtins.between_ne_12 h_K_1)), (GeoLib.Builtins.eqangle_ne_56 h2), ?_⟩
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm F E D] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm C B A]
          try rw [GeoLib.Builtins.angMeasure_comm K E F]
          have h_rw2_ := (GeoLib.Builtins.ang_ray_between_left F h_K_1)
          try rw [GeoLib.Builtins.angMeasure_comm K E F] at h_rw2_
          try rw [GeoLib.Builtins.angMeasure_comm F E D] at h_rw2_
          try rw [h_rw2_] at h_base_
          try rw [← h_rw2_] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm K E F] at h_base_
          exact h_base_) h3))
      have v2 : (GeoLib.eqangle B A C E K F) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 A B C K E F (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h1)) (GeoLib.Builtins.eqangle_ne_23 h1) (Ne.symm (GeoLib.Builtins.between_ne_12 h_K_1)) (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.congtri_ncoll_right v1)) v1)
      have v3 : (GeoLib.gt (EuclidGeom.angMeasure E K F) (EuclidGeom.angMeasure F D K)) := by
        have h_ci_0 := ((proof_exterior_angle_inequality D F K E (GeoLib.Builtins.between_symm h_K_1) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.congtri_ncoll_right v1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_K_1)) (GeoLib.Builtins.between_ne_23 h_K_1)))))).1
        have h_diff : ((EuclidGeom.angMeasure E K F) - (EuclidGeom.angMeasure F D K)) = ((EuclidGeom.angMeasure F K E) - (EuclidGeom.angMeasure F D K)) := by
          try rw [GeoLib.Builtins.angMeasure_comm F K E]
          first | done | linear_combination
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos h_ci_0)
      exact False.elim (by
        have h_rayc_0 := GeoLib.Builtins.ang_ray_between_right F h_K_1
        have h_pos_ := GeoLib.Builtins.gt_sub_pos v3
        have h_z_ : ((EuclidGeom.angMeasure E K F) - (EuclidGeom.angMeasure F D K)) = (0 : ℝ) := by
          have v2 := GeoLib.Builtins.eqangle_eq v2
          have h1 := GeoLib.Builtins.eqangle_eq h1
          try rw [GeoLib.Builtins.angMeasure_comm F D E] at v2
          try rw [GeoLib.Builtins.angMeasure_comm F D E] at h1
          try rw [GeoLib.Builtins.angMeasure_comm F D E] at h_rayc_0
          try rw [GeoLib.Builtins.angMeasure_comm F D E]
          linear_combination (-1 : ℝ) * v2 + (1 : ℝ) * h1 + (-1 : ℝ) * h_rayc_0
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)

theorem proof_angle_bisector_equidistant {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (C : Pt) (L : EuclidGeom.Line Pt)
    (h1 : (GeoLib.isAngleBisector L A B C))
    (h2 : (GeoLib.onLine P L))
    (h3 : (GeoLib.gt (EuclidGeom.segLen B P) (0 : ℝ)))
    : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B A)) = (EuclidGeom.ptLineDist P (EuclidGeom.lineOf B C))) := by
    have n0 : (¬ (GeoLib.same_point B P)) := (GeoLib.Statements.positive_length_distinct B P h3)
    have n1 : (GeoLib.ncoll A B P) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (proof_angle_bisector_point_off_side P A B C L h1 h2 (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne h3))))))
    have n2 : (GeoLib.ncoll B C P) := (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (proof_angle_bisector_point_off_side P C B A L (GeoLib.Builtins.isAngleBisector_symm h1) h2 (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne h3)))))
    obtain ⟨Q, h_Q_1, h_Q_2⟩ := GeoLib.Builtins.exists_foot P B A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 n1)))
    obtain ⟨R, h_R_1, h_R_2⟩ := GeoLib.Builtins.exists_foot P B C (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 n2))
    have s1 : (GeoLib.eqangle A B P C B P) := (GeoLib.Statements.angle_bisector_property_angle_equal P A B C L (GeoLib.Builtins.gt_segLen_zero_ne h3) h1 h2)
    have s2 : ((EuclidGeom.angMeasure P Q B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 P Q B A (GeoLib.Builtins.angle_bisector_foot_ne h1 h2 (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne h3)) h_Q_2 h_Q_1) (GeoLib.Builtins.perp_line_comm_left h_Q_2) (GeoLib.Builtins.coll_swap_23 h_Q_1))
    have s3 : ((EuclidGeom.angMeasure P R B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 P R B C (GeoLib.Builtins.angle_bisector_foot_ne (GeoLib.Builtins.isAngleBisector_symm h1) h2 (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne h3)) h_R_2 h_R_1) (GeoLib.Builtins.perp_line_comm_left h_R_2) (GeoLib.Builtins.coll_swap_23 h_R_1))
    have s4 : (GeoLib.cong B P B P) := GeoLib.Builtins.segment_reflexive B P
    have s5 : (GeoLib.eqangle P B Q P B R) := (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_foot_transfer (GeoLib.Builtins.isAngleBisector_ncoll h1) (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs s1)) h_Q_1 h_Q_2 h_R_1 h_R_2 (Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.isAngleBisector_ncoll h1))) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.isAngleBisector_ncoll h1)))))
    have s6 : (GeoLib.congtri B P Q B P R) := (GeoLib.Builtins.congtri_swap_23 (GeoLib.Builtins.congtri_swap_12 (proof_congruent_triangle_judgment_saa Q B P R B P (GeoLib.Builtins.eqangle_of_both_90 (Eq.trans (GeoLib.Builtins.angMeasure_comm B Q P) s2) (Eq.trans (GeoLib.Builtins.angMeasure_comm B R P) s3)) (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs s5)) s4 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll s2))))))
    have s7 : (GeoLib.cong P Q P R) := ((GeoLib.Statements.congruent_triangle_property_line_equal P Q B P R B (GeoLib.Builtins.congtri_swap_23 (GeoLib.Builtins.congtri_swap_12 s6)))).1
    have s8 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B A)) = (EuclidGeom.segLen P Q)) := (GeoLib.Statements.point_line_distance_def P B A Q h_Q_1 h_Q_2)
    have s9 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B C)) = (EuclidGeom.segLen P R)) := (GeoLib.Statements.point_line_distance_def P B C R h_R_1 h_R_2)
    have s10 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B A)) = (EuclidGeom.ptLineDist P (EuclidGeom.lineOf B C))) := by
      unfold GeoLib.cong at s7
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A] at s7
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A] at s8
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A] at s9
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A]
      linear_combination (1 : ℝ) * s7 + (1 : ℝ) * s8 + (-1 : ℝ) * s9
    exact s10

theorem proof_external_angle_bisector_equidistant {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (L : EuclidGeom.Line Pt)
    (h1 : (GeoLib.between A B D))
    (h2 : (GeoLib.isAngleBisector L C B D))
    (h3 : (GeoLib.onLine P L))
    (h4 : (GeoLib.gt (EuclidGeom.segLen B P) (0 : ℝ)))
    : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B A)) = (EuclidGeom.ptLineDist P (EuclidGeom.lineOf B C))) := by
    have s1 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B D)) = (EuclidGeom.ptLineDist P (EuclidGeom.lineOf B C))) := (proof_angle_bisector_equidistant P D B C L (GeoLib.Builtins.isAngleBisector_symm h2) h3 h4)
    have n0 : (¬ (GeoLib.same_point B P)) := (GeoLib.Statements.positive_length_distinct B P h4)
    have n1 : (GeoLib.ncoll B D P) := (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (proof_angle_bisector_point_off_side P D B C L (GeoLib.Builtins.isAngleBisector_symm h2) h3 (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne h4)))))
    obtain ⟨Q, h_Q_1, h_Q_2⟩ := GeoLib.Builtins.exists_foot P B D (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 n1))
    have s2 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B D)) = (EuclidGeom.segLen P Q)) := (GeoLib.Statements.point_line_distance_def P B D Q h_Q_1 h_Q_2)
    have d1 : (¬ (GeoLib.same_point B D)) := (GeoLib.Statements.between_right_distinct A B D h1)
    have d2 : (GeoLib.gt (EuclidGeom.segLen B D) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B D (GeoLib.Builtins.between_ne_23 h1))
    have c1 : (GeoLib.coll A B Q) := (GeoLib.Builtins.coll_swap_12 (GeoLib.Statements.collinear_transitive B D A Q (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h1))) h_Q_1 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_23 h1))))
    have s3 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B A)) = (EuclidGeom.segLen P Q)) := (GeoLib.Statements.point_line_distance_def P B A Q (GeoLib.Builtins.coll_swap_12 c1) (GeoLib.Builtins.perp_coll_replace_right h_Q_2 (GeoLib.Builtins.coll_refl_13 B D) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h1))) (Ne.symm (GeoLib.Builtins.between_ne_12 h1))))
    have s4 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B A)) = (EuclidGeom.ptLineDist P (EuclidGeom.lineOf B C))) := by
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A] at s1
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A] at s2
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A] at s3
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A]
      linear_combination (1 : ℝ) * s1 + (-1 : ℝ) * s2 + (1 : ℝ) * s3
    exact s4

theorem proof_incenter_equidistant {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (C : Pt) (L1 : EuclidGeom.Line Pt) (L2 : EuclidGeom.Line Pt) (L3 : EuclidGeom.Line Pt)
    (h4 : (GeoLib.ncoll A B C))
    (h5 : (GeoLib.isAngleBisector L1 A B C))
    (h6 : (GeoLib.onLine P L1))
    (h7 : (GeoLib.interior P A B C))
    (h8 : (GeoLib.isAngleBisector L2 A C B))
    (h9 : (GeoLib.onLine P L2))
    (h10 : (GeoLib.interior P A C B))
    (h11 : (GeoLib.isAngleBisector L3 B A C))
    (h12 : (GeoLib.onLine P L3))
    (h13 : (GeoLib.interior P B A C))
    : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist P (EuclidGeom.lineOf B C))) := by
    have i1 : (GeoLib.sameSide C P (EuclidGeom.lineOf A B)) := (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides A B C P h7)).1)
    have i2 : (GeoLib.sameSide A P (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides C B A P (GeoLib.Builtins.interior_symm h7))).1))
    have i3 : (GeoLib.sameSide B P (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides A C B P h10)).1)
    have i5 : (GeoLib.ncoll A B P) := ((GeoLib.Statements.same_side_noncollinear A B P C (GeoLib.Builtins.sameSide_symm i1))).1
    have i6 : (GeoLib.ncoll B C P) := ((GeoLib.Statements.same_side_noncollinear B C P A (GeoLib.Builtins.sameSide_symm i2))).1
    have i7 : (GeoLib.ncoll A C P) := ((GeoLib.Statements.same_side_noncollinear A C P B (GeoLib.Builtins.sameSide_symm i3))).1
    obtain ⟨Q1, h_Q1_1, h_Q1_2⟩ := GeoLib.Builtins.exists_foot P B A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A B C P i1).2))))
    obtain ⟨R1, h_R1_1, h_R1_2⟩ := GeoLib.Builtins.exists_foot P B C (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear B C A P i2).2)))
    obtain ⟨Q2, h_Q2_1, h_Q2_2⟩ := GeoLib.Builtins.exists_foot P C B (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear B C A P i2).2))))
    obtain ⟨R2, h_R2_1, h_R2_2⟩ := GeoLib.Builtins.exists_foot P C A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A C B P i3).2))))
    have a1 : (GeoLib.eqangle A B P C B P) := (GeoLib.Statements.angle_bisector_property_angle_equal P A B C L1 (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.same_side_noncollinear A B C P i1).2)) h5 h6)
    have a2 : ((EuclidGeom.angMeasure P Q1 B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 P Q1 B A (GeoLib.Builtins.angle_bisector_foot_ne h5 h6 (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.same_side_noncollinear A B C P i1).2))) h_Q1_2 h_Q1_1) (GeoLib.Builtins.perp_line_comm_left h_Q1_2) (GeoLib.Builtins.coll_swap_23 h_Q1_1))
    have a3 : ((EuclidGeom.angMeasure P R1 B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 P R1 B C (GeoLib.Builtins.angle_bisector_foot_ne (GeoLib.Builtins.isAngleBisector_symm h5) h6 (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.same_side_noncollinear A B C P i1).2))) h_R1_2 h_R1_1) (GeoLib.Builtins.perp_line_comm_left h_R1_2) (GeoLib.Builtins.coll_swap_23 h_R1_1))
    have a4 : (GeoLib.cong B P B P) := GeoLib.Builtins.segment_reflexive B P
    have a5 : (GeoLib.eqangle P B Q1 P B R1) := (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_foot_transfer h4 (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs a1)) h_Q1_1 h_Q1_2 h_R1_1 h_R1_2 (Ne.symm (GeoLib.Builtins.ncoll_ne_12 h4)) (GeoLib.Builtins.ncoll_ne_23 h4))))
    have a6 : (GeoLib.congtri B P Q1 B P R1) := (GeoLib.Builtins.congtri_swap_23 (GeoLib.Builtins.congtri_swap_12 (proof_congruent_triangle_judgment_saa Q1 B P R1 B P (GeoLib.Builtins.eqangle_of_both_90 (Eq.trans (GeoLib.Builtins.angMeasure_comm B Q1 P) a2) (Eq.trans (GeoLib.Builtins.angMeasure_comm B R1 P) a3)) (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs a5)) a4 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll a2))))))
    have a7 : (GeoLib.cong P Q1 P R1) := ((GeoLib.Statements.congruent_triangle_property_line_equal P Q1 B P R1 B (GeoLib.Builtins.congtri_swap_23 (GeoLib.Builtins.congtri_swap_12 a6)))).1
    have a8 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B A)) = (EuclidGeom.segLen P Q1)) := (GeoLib.Statements.point_line_distance_def P B A Q1 h_Q1_1 h_Q1_2)
    have a9 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B C)) = (EuclidGeom.segLen P R1)) := (GeoLib.Statements.point_line_distance_def P B C R1 h_R1_1 h_R1_2)
    have a10 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist P (EuclidGeom.lineOf B C))) := by
      unfold GeoLib.cong at a7
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A] at a7
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A] at a8
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A] at a9
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A]
      linear_combination (1 : ℝ) * a7 + (1 : ℝ) * a8 + (-1 : ℝ) * a9
    exact a10

theorem proof_incenter_equidistant_bc_ca {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (C : Pt) (L1 : EuclidGeom.Line Pt) (L2 : EuclidGeom.Line Pt) (L3 : EuclidGeom.Line Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h3 : (GeoLib.isAngleBisector L1 A B C))
    (h4 : (GeoLib.onLine P L1))
    (h5 : (GeoLib.interior P A B C))
    (h6 : (GeoLib.isAngleBisector L2 A C B))
    (h7 : (GeoLib.onLine P L2))
    (h8 : (GeoLib.interior P A C B))
    (h9 : (GeoLib.isAngleBisector L3 B A C))
    (h10 : (GeoLib.onLine P L3))
    (h11 : (GeoLib.interior P B A C))
    : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B C)) = (EuclidGeom.ptLineDist P (EuclidGeom.lineOf C A))) := by
    have i1 : (GeoLib.sameSide A P (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides B C A P (GeoLib.Builtins.interior_symm h8))).1)
    have i2 : (GeoLib.sameSide B P (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides A C B P h8)).1)
    have i3 : (GeoLib.ncoll B C P) := ((GeoLib.Statements.same_side_noncollinear B C P A (GeoLib.Builtins.sameSide_symm i1))).1
    have i4 : (GeoLib.ncoll A C P) := ((GeoLib.Statements.same_side_noncollinear A C P B (GeoLib.Builtins.sameSide_symm i2))).1
    obtain ⟨Q, h_Q_1, h_Q_2⟩ := GeoLib.Builtins.exists_foot P C B (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear B C A P i1).2))))
    obtain ⟨R, h_R_1, h_R_2⟩ := GeoLib.Builtins.exists_foot P C A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A C B P i2).2))))
    have s1 : (GeoLib.eqangle A C P B C P) := (GeoLib.Statements.angle_bisector_property_angle_equal P A C B L2 (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.same_side_noncollinear B C A P i1).2)) h6 h7)
    have s2 : ((EuclidGeom.angMeasure P Q C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 P Q C B (GeoLib.Builtins.angle_bisector_foot_ne (GeoLib.Builtins.isAngleBisector_symm h6) h7 (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.same_side_noncollinear B C A P i1).2))) h_Q_2 h_Q_1) (GeoLib.Builtins.perp_line_comm_left h_Q_2) (GeoLib.Builtins.coll_swap_23 h_Q_1))
    have s3 : ((EuclidGeom.angMeasure P R C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 P R C A (GeoLib.Builtins.angle_bisector_foot_ne h6 h7 (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.same_side_noncollinear B C A P i1).2))) h_R_2 h_R_1) (GeoLib.Builtins.perp_line_comm_left h_R_2) (GeoLib.Builtins.coll_swap_23 h_R_1))
    have s4 : (GeoLib.cong C P C P) := GeoLib.Builtins.segment_reflexive C P
    have s5 : (GeoLib.eqangle P C Q P C R) := (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_foot_transfer (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)) (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_symm s1))) h_Q_1 h_Q_2 h_R_1 h_R_2 (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)) (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h1)))))
    have s6 : (GeoLib.congtri C P Q C P R) := (GeoLib.Builtins.congtri_swap_23 (GeoLib.Builtins.congtri_swap_12 (proof_congruent_triangle_judgment_saa Q C P R C P (GeoLib.Builtins.eqangle_of_both_90 (Eq.trans (GeoLib.Builtins.angMeasure_comm C Q P) s2) (Eq.trans (GeoLib.Builtins.angMeasure_comm C R P) s3)) (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs s5)) s4 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll s2))))))
    have s7 : (GeoLib.cong P Q P R) := ((GeoLib.Statements.congruent_triangle_property_line_equal P Q C P R C (GeoLib.Builtins.congtri_swap_23 (GeoLib.Builtins.congtri_swap_12 s6)))).1
    have s8 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf C B)) = (EuclidGeom.segLen P Q)) := (GeoLib.Statements.point_line_distance_def P C B Q h_Q_1 h_Q_2)
    have s9 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf C A)) = (EuclidGeom.segLen P R)) := (GeoLib.Statements.point_line_distance_def P C A R h_R_1 h_R_2)
    have s10 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B C)) = (EuclidGeom.ptLineDist P (EuclidGeom.lineOf C A))) := by
      unfold GeoLib.cong at s7
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P C A] at s7
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P C A] at s8
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P C A] at s9
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P C A]
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P C B] at s7
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P C B] at s8
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P C B] at s9
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P C B]
      linear_combination (1 : ℝ) * s7 + (1 : ℝ) * s8 + (-1 : ℝ) * s9
    exact s10

theorem proof_right_triangle_acute_complementary {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : ((EuclidGeom.angMeasure A C B) = (90 : ℝ)))
    : (((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure C A B)) = (90 : ℝ)) := by
    have s1 : ((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C A)) + (EuclidGeom.angMeasure C A B)) = (180 : ℝ)) := (proof_triangle_angle_sum A B C h1)
    have s2 : (((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure C A B)) = (90 : ℝ)) := by
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s1
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h2
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h2
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      linear_combination (1 : ℝ) * s1 + (-1 : ℝ) * h2
    exact s2

theorem proof_tangent_half_arc_offaxis {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O : Pt) (W : EuclidGeom.Circle Pt) (A : Pt) (T : Pt) (X : Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle X W))
    (h4 : (GeoLib.perp (EuclidGeom.lineOf A T) (EuclidGeom.lineOf A O)))
    (h5 : (GeoLib.ccw O A T))
    (h6 : (GeoLib.ncoll A O X))
    : ((EuclidGeom.arcMeasure W A X) = ((EuclidGeom.angMeasure T A X) * (2 : ℝ))) := by
    obtain ⟨T2, h_T2⟩ := GeoLib.Builtins.exists_reflect_point T A
    have s1 : ((EuclidGeom.angMeasure T A O) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 T A O A (GeoLib.Builtins.onCircle_ne_centre h2 h1) (GeoLib.Builtins.perp_line_comm_right h4) (GeoLib.Builtins.coll_refl_23 O A))
    have s2 : (GeoLib.cong A O O X) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.circle_radius_cong A X O W h2 h3 h1))
    have s3 : (GeoLib.eqangle A X O O A X) := (GeoLib.Builtins.eqangle_swap_lhs (proof_isosceles_triangle_property_angle_equal O X A (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h3 h1)) (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h6)) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_symm s2))))
    have s4 : ((((EuclidGeom.angMeasure A X O) + (EuclidGeom.angMeasure O A X)) + (EuclidGeom.angMeasure X O A)) = (180 : ℝ)) := by
      have h_raw := (proof_triangle_angle_sum O X A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h6)))
      try rw [GeoLib.Builtins.angMeasure_comm O X A] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm O X A]
      try rw [GeoLib.Builtins.angMeasure_comm X A O] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm X A O]
      try rw [GeoLib.Builtins.angMeasure_comm X O A] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm X O A]
      linear_combination h_raw
    have s5 : ((EuclidGeom.arcMeasure W A X) = (EuclidGeom.dangMeasure A O X)) := (GeoLib.Statements.central_angle_def O A X W h1 h2 h3)
    by_cases h_em : (GeoLib.sameSide T X (EuclidGeom.lineOf A O))
    · have c1 := h_em
      have k1 : (GeoLib.ccw A X O) := (GeoLib.Builtins.ccw_cycle (GeoLib.Statements.same_side_ccw O A T X (GeoLib.Builtins.sameSide_line_comm c1) h5))
      have k2 : ((EuclidGeom.dangMeasure A O X) = (EuclidGeom.angMeasure A O X)) := (GeoLib.Statements.directed_angle_projection A O X (GeoLib.Builtins.onCircle_ne_centre h2 h1) (GeoLib.Builtins.onCircle_ne_centre h3 h1) (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle k1)))
      have k3 : (GeoLib.sameSide O X (EuclidGeom.lineOf A T)) := (GeoLib.Builtins.sameSide_symm (proof_circle_tangent_half O W A T X h1 h2 h3 h4 (GeoLib.Builtins.sameSide_symm c1)))
      have k4 : (GeoLib.interior X O A T) := (GeoLib.Statements.interior_from_two_sides O A T X (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm c1)) (GeoLib.Builtins.sameSide_symm k3))
      have k5 : ((EuclidGeom.angMeasure O A T) = ((EuclidGeom.angMeasure O A X) + (EuclidGeom.angMeasure X A T))) := (GeoLib.Statements.angle_sum_split O A T X k4)
      have k6 : ((EuclidGeom.arcMeasure W A X) = ((EuclidGeom.angMeasure T A X) * (2 : ℝ))) := by
        have s3 := GeoLib.Builtins.eqangle_eq s3
        try rw [GeoLib.Builtins.angMeasure_comm T A O] at s1
        try rw [GeoLib.Builtins.angMeasure_comm T A O] at s3
        try rw [GeoLib.Builtins.angMeasure_comm T A O] at s4
        try rw [GeoLib.Builtins.angMeasure_comm T A O] at s5
        try rw [GeoLib.Builtins.angMeasure_comm T A O] at k2
        try rw [GeoLib.Builtins.angMeasure_comm T A O] at k5
        try rw [GeoLib.Builtins.angMeasure_comm T A O]
        try rw [GeoLib.Builtins.angMeasure_comm X A T] at s1
        try rw [GeoLib.Builtins.angMeasure_comm X A T] at s3
        try rw [GeoLib.Builtins.angMeasure_comm X A T] at s4
        try rw [GeoLib.Builtins.angMeasure_comm X A T] at s5
        try rw [GeoLib.Builtins.angMeasure_comm X A T] at k2
        try rw [GeoLib.Builtins.angMeasure_comm X A T] at k5
        try rw [GeoLib.Builtins.angMeasure_comm X A T]
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at s1
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at s3
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at s4
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at s5
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at k2
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at k5
        try rw [GeoLib.Builtins.angMeasure_comm X O A]
        linear_combination (-2 : ℝ) * s1 + (-1 : ℝ) * s3 + (1 : ℝ) * s4 + (1 : ℝ) * s5 + (1 : ℝ) * k2 + (2 : ℝ) * k5
      exact k6
    · have c2 := h_em
      have m0 : (¬ (GeoLib.sameSide_inclusive T X (EuclidGeom.lineOf A O))) := (GeoLib.Statements.opposite_side_strict T X A O c2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ccw_ncoll h5)))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h6)))
      have m1 : (GeoLib.ccw A O X) := (GeoLib.Statements.opposite_side_ccw O A T X (GeoLib.Builtins.not_sameSide_inclusive_lineOf_comm m0) h5)
      have m2 : ((EuclidGeom.dangMeasure A O X) = ((-(EuclidGeom.angMeasure A O X)) + (360 : ℝ))) := (GeoLib.Statements.directed_angle_projection_reflex A O X (GeoLib.Builtins.onCircle_ne_centre h2 h1) (GeoLib.Builtins.onCircle_ne_centre h3 h1) (GeoLib.Builtins.ccw_cycle m1))
      have m3 : (¬ (GeoLib.sameSide T T2 (EuclidGeom.lineOf A O))) := (GeoLib.Statements.segment_crosses_line_opposite_side T A T2 O (GeoLib.Builtins.midp_between_of_ne h_T2 (GeoLib.Builtins.midp_ne_of_ne_left h_T2 (Ne.symm (GeoLib.Builtins.perp_line_ne_left h4)))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ccw_ncoll h5)))))
      have m5a : (¬ (GeoLib.same_point A T)) := ((GeoLib.Statements.perp_endpoints_distinct A T A O h4)).1
      have m5b : (GeoLib.gt (EuclidGeom.segLen A T) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A T (GeoLib.Builtins.perp_line_ne_left h4))
      have m5c : (GeoLib.cong A T A T2) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs ((GeoLib.Statements.midpoint_def A T T2 h_T2)).1))
      have m5d : (GeoLib.gt (EuclidGeom.segLen A T2) (0 : ℝ)) := by
        have h_diff : ((EuclidGeom.segLen A T2) - (0 : ℝ)) = ((EuclidGeom.segLen A T) - (0 : ℝ)) := by
          unfold GeoLib.cong at m5c
          linear_combination (-1 : ℝ) * m5c
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos m5b)
      have m5e : (¬ (GeoLib.same_point A T2)) := (GeoLib.Statements.positive_length_distinct A T2 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_right m5c (GeoLib.Builtins.perp_line_ne_left h4))))
      have m5 : (GeoLib.perp (EuclidGeom.lineOf A O) (EuclidGeom.lineOf A T2)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_line_extend A T T2 O A (GeoLib.Builtins.cong_ne_right m5c (GeoLib.Builtins.perp_line_ne_left h4)) h4 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_T2))))
      have m5f : ((EuclidGeom.angMeasure T2 A O) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 T2 A O A (GeoLib.Builtins.onCircle_ne_centre h2 h1) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm m5)) (GeoLib.Builtins.coll_refl_23 O A))
      have m5g : (GeoLib.gt (EuclidGeom.angMeasure O A T2) (0 : ℝ)) := by
        have h_diff : ((EuclidGeom.angMeasure O A T2) - (0 : ℝ)) = (90 : ℝ) := by
          try rw [GeoLib.Builtins.angMeasure_comm T2 A O] at m5f
          try rw [GeoLib.Builtins.angMeasure_comm T2 A O]
          linear_combination (1 : ℝ) * m5f
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
      have m5h : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure O A T2)) := by
        have h_diff : ((180 : ℝ) - (EuclidGeom.angMeasure O A T2)) = (90 : ℝ) := by
          try rw [GeoLib.Builtins.angMeasure_comm T2 A O] at m5f
          try rw [GeoLib.Builtins.angMeasure_comm T2 A O]
          linear_combination (-1 : ℝ) * m5f
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
      have m5i : (GeoLib.ncoll A O T2) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Statements.angle_range_noncollinear O A T2 m5g m5h))
      have m4 : (GeoLib.sameSide T2 X (EuclidGeom.lineOf A O)) := (GeoLib.Statements.plane_separation_two_classes T T2 X A O (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ccw_ncoll h5)))) (GeoLib.Builtins.right_angle_ncoll m5f) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h6)) m3 c2)
      have m6 : (GeoLib.sameSide O X (EuclidGeom.lineOf A T2)) := (GeoLib.Builtins.sameSide_symm (proof_circle_tangent_half O W A T2 X h1 h2 h3 (GeoLib.Builtins.perp_symm m5) (GeoLib.Builtins.sameSide_symm m4)))
      have m7 : (GeoLib.interior X O A T2) := (GeoLib.Statements.interior_from_two_sides O A T2 X (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm m4)) (GeoLib.Builtins.sameSide_symm m6))
      have m8 : ((EuclidGeom.angMeasure O A T2) = ((EuclidGeom.angMeasure O A X) + (EuclidGeom.angMeasure X A T2))) := (GeoLib.Statements.angle_sum_split O A T2 X m7)
      have m9 : ((EuclidGeom.angMeasure T2 A O) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 T2 A O A (GeoLib.Builtins.onCircle_ne_centre h2 h1) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm m5)) (GeoLib.Builtins.coll_refl_23 O A))
      have ma : (((EuclidGeom.angMeasure T A X) + (EuclidGeom.angMeasure X A T2)) = (180 : ℝ)) := (GeoLib.Statements.straight_angle T A T2 X (GeoLib.Builtins.midp_between_of_ne h_T2 (GeoLib.Builtins.midp_ne_of_ne_left h_T2 (Ne.symm (GeoLib.Builtins.perp_line_ne_left h4)))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear A T2 O X m6).2))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_T2))) (GeoLib.Builtins.perp_line_ne_left h4))))))
      have mb : ((EuclidGeom.arcMeasure W A X) = ((EuclidGeom.angMeasure T A X) * (2 : ℝ))) := by
        have s3 := GeoLib.Builtins.eqangle_eq s3
        try rw [GeoLib.Builtins.angMeasure_comm T2 A O] at s3
        try rw [GeoLib.Builtins.angMeasure_comm T2 A O] at s4
        try rw [GeoLib.Builtins.angMeasure_comm T2 A O] at s5
        try rw [GeoLib.Builtins.angMeasure_comm T2 A O] at m2
        try rw [GeoLib.Builtins.angMeasure_comm T2 A O] at m8
        try rw [GeoLib.Builtins.angMeasure_comm T2 A O] at m9
        try rw [GeoLib.Builtins.angMeasure_comm T2 A O] at ma
        try rw [GeoLib.Builtins.angMeasure_comm T2 A O]
        try rw [GeoLib.Builtins.angMeasure_comm X A T2] at s3
        try rw [GeoLib.Builtins.angMeasure_comm X A T2] at s4
        try rw [GeoLib.Builtins.angMeasure_comm X A T2] at s5
        try rw [GeoLib.Builtins.angMeasure_comm X A T2] at m2
        try rw [GeoLib.Builtins.angMeasure_comm X A T2] at m8
        try rw [GeoLib.Builtins.angMeasure_comm X A T2] at m9
        try rw [GeoLib.Builtins.angMeasure_comm X A T2] at ma
        try rw [GeoLib.Builtins.angMeasure_comm X A T2]
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at s3
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at s4
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at s5
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at m2
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at m8
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at m9
        try rw [GeoLib.Builtins.angMeasure_comm X O A] at ma
        try rw [GeoLib.Builtins.angMeasure_comm X O A]
        linear_combination (1 : ℝ) * s3 + (-1 : ℝ) * s4 + (1 : ℝ) * s5 + (1 : ℝ) * m2 + (-2 : ℝ) * m8 + (2 : ℝ) * m9 + (-2 : ℝ) * ma
      exact mb

theorem proof_tangent_half_arc {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O : Pt) (W : EuclidGeom.Circle Pt) (A : Pt) (T : Pt) (X : Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle X W))
    (h4 : (GeoLib.perp (EuclidGeom.lineOf A T) (EuclidGeom.lineOf A O)))
    (h5 : (GeoLib.ccw O A T))
    (h6 : (GeoLib.gt (EuclidGeom.segLen A X) (0 : ℝ)))
    : ((EuclidGeom.arcMeasure W A X) = ((EuclidGeom.angMeasure T A X) * (2 : ℝ))) := by
    by_cases h_em : (GeoLib.coll A O X)
    · have c1 := h_em
      have k1 : (GeoLib.cong A O O X) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.circle_radius_cong A X O W h2 h3 h1))
      have k2 : (GeoLib.midp O A X) := (proof_midpoint_judgment_coll O A X c1 (GeoLib.Builtins.cong_swap_rhs k1) h6)
      have k3 : ((EuclidGeom.arcMeasure W A X) = (EuclidGeom.dangMeasure A O X)) := (GeoLib.Statements.central_angle_def O A X W h1 h2 h3)
      have k4 : ((EuclidGeom.dangMeasure A O X) = (180 : ℝ)) := (GeoLib.Statements.directed_straight_angle A O X (GeoLib.Builtins.midp_between_of_ne k2 (GeoLib.Builtins.gt_segLen_zero_ne h6)))
      have k5 : (GeoLib.perp (EuclidGeom.lineOf A T) (EuclidGeom.lineOf O X)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_line_extend O A X T A (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h3 h1)) (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm h4)) (GeoLib.Builtins.coll_swap_12 c1)))
      have k6 : ((EuclidGeom.angMeasure T A X) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 T A X O (GeoLib.Builtins.gt_segLen_zero_ne h6) (GeoLib.Builtins.perp_line_comm_right k5) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 c1)))
      have k7 : ((EuclidGeom.arcMeasure W A X) = ((EuclidGeom.angMeasure T A X) * (2 : ℝ))) := by
        linear_combination (1 : ℝ) * k3 + (1 : ℝ) * k4 + (-2 : ℝ) * k6
      exact k7
    · have c2 := h_em
      have m1 : ((EuclidGeom.arcMeasure W A X) = ((EuclidGeom.angMeasure T A X) * (2 : ℝ))) := (proof_tangent_half_arc_offaxis O W A T X h1 h2 h3 h4 h5 c2)
      exact m1

theorem proof_inscribed_angle_half_arc {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (O : Pt) (W : EuclidGeom.Circle Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (A ≠ C))
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle B W))
    (h4 : (GeoLib.onCircle C W))
    (h5 : (GeoLib.ccw A B C))
    : ((EuclidGeom.arcMeasure W B C) = ((EuclidGeom.angMeasure B A C) * (2 : ℝ))) := by
    obtain ⟨k, h_k_1, h_k_2⟩ := GeoLib.Builtins.exists_perp_through A (EuclidGeom.lineOf A O) (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.onCircle_ne_centre h2 h1))
    obtain ⟨T, h_T_1, h_T_2, h_T_3⟩ := GeoLib.Builtins.exists_point_on_line_ccw k O A h_k_1 (GeoLib.Builtins.not_onLine_of_perp_ne h_k_1 h_k_2 (GeoLib.Builtins.onCircle_ne_centre h2 h1))
    have t0 : (GeoLib.perp (EuclidGeom.lineOf A O) (EuclidGeom.lineOf A T)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_line_segment k (EuclidGeom.lineOf A O) A T (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.ccw_ncoll h_T_2)) h_k_1 h_T_1 h_k_2))
    have a1 : ((EuclidGeom.arcMeasure W A B) = ((EuclidGeom.angMeasure T A B) * (2 : ℝ))) := (proof_tangent_half_arc O W A T B h1 h2 h3 (GeoLib.Builtins.perp_symm t0) h_T_2 (GeoLib.Builtins.ne_gt_segLen_zero hwfd1))
    have a2 : ((EuclidGeom.arcMeasure W A C) = ((EuclidGeom.angMeasure T A C) * (2 : ℝ))) := (proof_tangent_half_arc O W A T C h1 h2 h4 (GeoLib.Builtins.perp_symm t0) h_T_2 (GeoLib.Builtins.ne_gt_segLen_zero hwfd2))
    have a3 : ((EuclidGeom.arcMeasure W A C) = ((EuclidGeom.arcMeasure W A B) + (EuclidGeom.arcMeasure W B C))) := (GeoLib.Statements.arc_addition A B C W h2 h3 h4 h5)
    have b1 : (GeoLib.sameSide B O (EuclidGeom.lineOf A T)) := (proof_circle_tangent_same_side O W A T B h1 h2 h3 (GeoLib.Builtins.perp_symm t0) (GeoLib.Builtins.ne_gt_segLen_zero hwfd1))
    have b2 : (GeoLib.sameSide C O (EuclidGeom.lineOf A T)) := (proof_circle_tangent_same_side O W A T C h1 h2 h4 (GeoLib.Builtins.perp_symm t0) (GeoLib.Builtins.ne_gt_segLen_zero hwfd2))
    have b3 : (GeoLib.sameSide B C (EuclidGeom.lineOf A T)) := (GeoLib.Statements.same_side_transitive O B C (EuclidGeom.lineOf A T) (GeoLib.Builtins.sameSide_symm b1) (GeoLib.Builtins.sameSide_symm b2))
    have b4 : (GeoLib.ccw A T C) := (GeoLib.Statements.same_side_ccw A T O C (GeoLib.Builtins.sameSide_symm b2) (GeoLib.Builtins.ccw_cycle h_T_2))
    have b5 : (GeoLib.sameSide B T (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.ccw_same_side C A B T (Ne.symm hwfd2) (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle h5)) (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle b4))))
    have b6 : (GeoLib.interior B C A T) := (GeoLib.Statements.interior_from_two_sides C A T B (GeoLib.Builtins.sameSide_line_comm b5) b3)
    have b7 : ((EuclidGeom.angMeasure T A C) = ((EuclidGeom.angMeasure B A C) + (EuclidGeom.angMeasure T A B))) := by
      have h_raw := (GeoLib.Statements.angle_sum_split T A C B (GeoLib.Builtins.interior_symm b6))
      try rw [GeoLib.Builtins.angMeasure_comm T A B] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm T A B]
      try rw [GeoLib.Builtins.angMeasure_comm T A C] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm T A C]
      linear_combination h_raw
    have s1 : ((EuclidGeom.arcMeasure W B C) = ((EuclidGeom.angMeasure B A C) * (2 : ℝ))) := by
      try rw [GeoLib.Builtins.angMeasure_comm T A B] at a1
      try rw [GeoLib.Builtins.angMeasure_comm T A B] at a2
      try rw [GeoLib.Builtins.angMeasure_comm T A B] at a3
      try rw [GeoLib.Builtins.angMeasure_comm T A B] at b7
      try rw [GeoLib.Builtins.angMeasure_comm T A B]
      try rw [GeoLib.Builtins.angMeasure_comm T A C] at a1
      try rw [GeoLib.Builtins.angMeasure_comm T A C] at a2
      try rw [GeoLib.Builtins.angMeasure_comm T A C] at a3
      try rw [GeoLib.Builtins.angMeasure_comm T A C] at b7
      try rw [GeoLib.Builtins.angMeasure_comm T A C]
      linear_combination (-1 : ℝ) * a1 + (1 : ℝ) * a2 + (-1 : ℝ) * a3 + (2 : ℝ) * b7
    exact s1

theorem proof_inscribed_angle_same_arc {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (P : Pt) (Q : Pt) (W : EuclidGeom.Circle Pt)
    (hwfd1 : (A ≠ P))
    (hwfd2 : (A ≠ Q))
    (hwfd3 : (B ≠ P))
    (hwfd4 : (B ≠ Q))
    (h1 : (GeoLib.onCircle A W))
    (h2 : (GeoLib.onCircle B W))
    (h3 : (GeoLib.onCircle P W))
    (h4 : (GeoLib.onCircle Q W))
    (h5 : (GeoLib.sameSide P Q (EuclidGeom.lineOf A B)))
    : (GeoLib.eqangle A P B A Q B) := by
    obtain ⟨O, h_ctr_W⟩ := GeoLib.Builtins.exists_circle_centre W
    by_cases h_em : (GeoLib.ccw A B P)
    · have c1 := h_em
      have k1 : (GeoLib.ccw A B Q) := (GeoLib.Statements.same_side_ccw A B P Q h5 c1)
      have k2 : ((EuclidGeom.arcMeasure W A B) = ((EuclidGeom.angMeasure A P B) * (2 : ℝ))) := (proof_inscribed_angle_half_arc P A B O W (Ne.symm hwfd1) (Ne.symm hwfd3) h_ctr_W h3 h1 h2 (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle c1)))
      have k3 : ((EuclidGeom.arcMeasure W A B) = ((EuclidGeom.angMeasure A Q B) * (2 : ℝ))) := (proof_inscribed_angle_half_arc Q A B O W (Ne.symm hwfd2) (Ne.symm hwfd4) h_ctr_W h4 h1 h2 (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle k1)))
      have k4 : (GeoLib.eqangle A P B A Q B) := by
        refine ⟨hwfd1, (Ne.symm hwfd3), hwfd2, (Ne.symm hwfd4), ?_⟩
        linear_combination ((-1 : ℝ) / (2 : ℝ)) * k2 + ((1 : ℝ) / (2 : ℝ)) * k3
      exact k4
    · have c2 := h_em
      have m1 : (GeoLib.ccw A P B) := (GeoLib.Statements.ccw_flip A B P c2 ((GeoLib.Statements.same_side_noncollinear A B P Q h5).1))
      have m2 : (GeoLib.ccw A Q B) := (GeoLib.Builtins.ccw_cycle (GeoLib.Statements.same_side_ccw B A P Q (GeoLib.Builtins.sameSide_line_comm h5) (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle m1))))
      have m3 : ((EuclidGeom.arcMeasure W B A) = ((EuclidGeom.angMeasure B P A) * (2 : ℝ))) := (proof_inscribed_angle_half_arc P B A O W (Ne.symm hwfd3) (Ne.symm hwfd1) h_ctr_W h3 h2 h1 (GeoLib.Builtins.ccw_cycle m1))
      have m4 : ((EuclidGeom.arcMeasure W B A) = ((EuclidGeom.angMeasure B Q A) * (2 : ℝ))) := (proof_inscribed_angle_half_arc Q B A O W (Ne.symm hwfd4) (Ne.symm hwfd2) h_ctr_W h4 h2 h1 (GeoLib.Builtins.ccw_cycle m2))
      have m5 : (GeoLib.eqangle A P B A Q B) := by
        refine ⟨hwfd1, (Ne.symm hwfd3), hwfd2, (Ne.symm hwfd4), ?_⟩
        try rw [GeoLib.Builtins.angMeasure_comm B P A] at m3
        try rw [GeoLib.Builtins.angMeasure_comm B P A] at m4
        try rw [GeoLib.Builtins.angMeasure_comm B P A]
        try rw [GeoLib.Builtins.angMeasure_comm B Q A] at m3
        try rw [GeoLib.Builtins.angMeasure_comm B Q A] at m4
        try rw [GeoLib.Builtins.angMeasure_comm B Q A]
        linear_combination ((-1 : ℝ) / (2 : ℝ)) * m3 + ((1 : ℝ) / (2 : ℝ)) * m4
      exact m5

theorem proof_tangent_chord_angle {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (T : Pt) (A : Pt) (B : Pt) (W : EuclidGeom.Circle Pt)
    (hwfd1 : (A ≠ T))
    (hwfd2 : (B ≠ T))
    (h1 : (GeoLib.tangent (EuclidGeom.lineOf P T) W T))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle B W))
    (h4 : (GeoLib.between P A B))
    : (GeoLib.eqangle A T P P B T) := by
    obtain ⟨O, h_ctr_W⟩ := GeoLib.Builtins.exists_circle_centre W
    obtain ⟨S, h_S⟩ := GeoLib.Builtins.exists_extend P T (GeoLib.Builtins.tangent_ne h1)
    have q0 : (GeoLib.onCircle T W) := (GeoLib.Statements.tangent_def (EuclidGeom.lineOf P T) W T h1)
    have q1 : (GeoLib.ncoll A P T) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Statements.tangent_secant_noncollinear P A B T O W h_ctr_W h1 h2 h3 h4)))
    have q2 : (GeoLib.ncoll B P T) := (proof_collinear_point_off_line P T A B (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 q1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h4)) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.between_ne_13 h4))))
    have q3 : (¬ (GeoLib.same_point A T)) := ((GeoLib.Statements.ncoll_distinct A T P (GeoLib.Builtins.ncoll_swap_23 q1))).1
    have q4 : (GeoLib.gt (EuclidGeom.segLen A T) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A T hwfd1)
    have q6 : (¬ (GeoLib.same_point B T)) := ((GeoLib.Statements.ncoll_distinct B T P (GeoLib.Builtins.ncoll_swap_23 q2))).1
    have q7 : (GeoLib.gt (EuclidGeom.segLen B T) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B T hwfd2)
    have e1 : (GeoLib.perp (EuclidGeom.lineOf O T) (EuclidGeom.lineOf P T)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.tangent_property_perp_radius (EuclidGeom.lineOf P T) W T O (Ne.symm (GeoLib.Builtins.onCircle_ne_centre q0 h_ctr_W)) h1 h_ctr_W))
    have e2 : ((EuclidGeom.angMeasure O T P) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 O T P T (Ne.symm (GeoLib.Builtins.tangent_ne h1)) (GeoLib.Builtins.perp_line_comm_left e1) (GeoLib.Builtins.coll_refl_23 P T))
    have e3 : (GeoLib.sameSide B O (EuclidGeom.lineOf P T)) := (GeoLib.Builtins.sameSide_line_comm (proof_circle_tangent_same_side O W T P B h_ctr_W q0 h3 (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm e1))) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm hwfd2))))
    have e4 : (GeoLib.sameSide A O (EuclidGeom.lineOf P T)) := (GeoLib.Builtins.sameSide_line_comm (proof_circle_tangent_same_side O W T P A h_ctr_W q0 h2 (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm e1))) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm hwfd1))))
    have e6 : (GeoLib.interior A B T P) := (GeoLib.Statements.interior_from_segment_point T B P A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 q2)) (GeoLib.Builtins.between_symm h4))
    have e7 : (GeoLib.sameSide A P (EuclidGeom.lineOf B T)) := ((GeoLib.Statements.interior_sides B T P A e6)).1
    by_cases h_em : (GeoLib.ccw O T P)
    · have c1 := h_em
      have k1 : ((EuclidGeom.arcMeasure W T A) = ((EuclidGeom.angMeasure P T A) * (2 : ℝ))) := (proof_tangent_half_arc O W T P A h_ctr_W q0 h2 (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm e1))) c1 (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm hwfd1)))
      have k2 : (GeoLib.ccw B T P) := (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle (GeoLib.Statements.same_side_ccw T P O B (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm e3)) (GeoLib.Builtins.ccw_cycle c1))))
      have k3 : (GeoLib.ccw A B T) := (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle (GeoLib.Statements.same_side_ccw B T P A (GeoLib.Builtins.sameSide_symm e7) k2)))
      have k4 : ((EuclidGeom.arcMeasure W T A) = ((EuclidGeom.angMeasure T B A) * (2 : ℝ))) := (proof_inscribed_angle_half_arc B T A O W hwfd2 (Ne.symm (GeoLib.Builtins.between_ne_23 h4)) h_ctr_W h3 q0 h2 (GeoLib.Builtins.ccw_cycle k3))
      have k5 : (GeoLib.eqangle A T P P B T) := by
        have h_ray_0 := GeoLib.Builtins.ang_ray_between_right T h4
        refine ⟨hwfd1, (Ne.symm (GeoLib.Builtins.tangent_ne h1)), (GeoLib.Builtins.between_ne_13 h4), hwfd2, ?_⟩
        try rw [GeoLib.Builtins.angMeasure_comm P T A] at k1
        try rw [GeoLib.Builtins.angMeasure_comm P T A] at k4
        try rw [GeoLib.Builtins.angMeasure_comm P T A] at h_ray_0
        try rw [GeoLib.Builtins.angMeasure_comm P T A]
        try rw [GeoLib.Builtins.angMeasure_comm T B A] at k1
        try rw [GeoLib.Builtins.angMeasure_comm T B A] at k4
        try rw [GeoLib.Builtins.angMeasure_comm T B A] at h_ray_0
        try rw [GeoLib.Builtins.angMeasure_comm T B A]
        try rw [GeoLib.Builtins.angMeasure_comm T B P] at k1
        try rw [GeoLib.Builtins.angMeasure_comm T B P] at k4
        try rw [GeoLib.Builtins.angMeasure_comm T B P] at h_ray_0
        try rw [GeoLib.Builtins.angMeasure_comm T B P]
        linear_combination ((-1 : ℝ) / (2 : ℝ)) * k1 + ((1 : ℝ) / (2 : ℝ)) * k4 + (1 : ℝ) * h_ray_0
      exact k5
    · have c2 := h_em
      have m2 : (GeoLib.ccw O P T) := (GeoLib.Statements.ccw_flip O T P c2 (GeoLib.Builtins.right_angle_ncoll e2))
      have m3 : (¬ (GeoLib.sameSide P S (EuclidGeom.lineOf O T))) := (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Statements.segment_crosses_line_opposite_side P T S O h_S (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll e2))))))
      have m4 : (GeoLib.ncoll O S T) := (proof_collinear_point_off_line S T O O (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.right_angle_ncoll e2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_S)) (GeoLib.Builtins.between_ne_23 h_S))))) (GeoLib.Builtins.coll_refl_13 O S) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.right_angle_ncoll e2) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_S))))))
      have m5 : (¬ (GeoLib.sameSide_inclusive P S (EuclidGeom.lineOf O T))) := (GeoLib.Statements.opposite_side_strict P S O T m3 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll e2))) (GeoLib.Builtins.ncoll_swap_12 m4))
      have m6 : (GeoLib.ccw O T S) := (GeoLib.Statements.opposite_side_ccw T O P S (GeoLib.Builtins.not_sameSide_inclusive_lineOf_comm m5) (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle m2)))
      have m7 : (GeoLib.perp (EuclidGeom.lineOf O T) (EuclidGeom.lineOf S T)) := (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_line_extend T P S T O (GeoLib.Builtins.between_ne_23 h_S) (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm e1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_S)))))
      have m8 : ((EuclidGeom.arcMeasure W T A) = ((EuclidGeom.angMeasure S T A) * (2 : ℝ))) := (proof_tangent_half_arc O W T S A h_ctr_W q0 h2 (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm m7))) m6 (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm hwfd1)))
      have m9 : (((EuclidGeom.angMeasure A T P) + (EuclidGeom.angMeasure S T A)) = (180 : ℝ)) := by
        have h_raw := (GeoLib.Statements.straight_angle P T S A h_S (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 q1)))
        try rw [GeoLib.Builtins.angMeasure_comm P T A] at h_raw
        try rw [GeoLib.Builtins.angMeasure_comm P T A]
        try rw [GeoLib.Builtins.angMeasure_comm S T A] at h_raw
        try rw [GeoLib.Builtins.angMeasure_comm S T A]
        linear_combination h_raw
      have ma : (GeoLib.ccw B P T) := (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle (GeoLib.Statements.same_side_ccw P T O B (GeoLib.Builtins.sameSide_symm e3) (GeoLib.Builtins.ccw_cycle m2))))
      have mb : (GeoLib.ccw A T B) := (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle (GeoLib.Statements.same_side_ccw T B P A (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm e7)) (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle ma)))))
      have mc : ((EuclidGeom.arcMeasure W A T) = ((EuclidGeom.angMeasure A B T) * (2 : ℝ))) := (proof_inscribed_angle_half_arc B A T O W (Ne.symm (GeoLib.Builtins.between_ne_23 h4)) hwfd2 h_ctr_W h3 h2 q0 (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle mb)))
      have md : (((EuclidGeom.arcMeasure W A T) + (EuclidGeom.arcMeasure W T A)) = (360 : ℝ)) := (GeoLib.Statements.arc_complement A T W h2 q0 hwfd1)
      have me : (GeoLib.eqangle A T P P B T) := by
        have h_ray_0 := GeoLib.Builtins.ang_ray_between_right T h4
        refine ⟨hwfd1, (Ne.symm (GeoLib.Builtins.tangent_ne h1)), (GeoLib.Builtins.between_ne_13 h4), hwfd2, ?_⟩
        try rw [GeoLib.Builtins.angMeasure_comm S T A] at m8
        try rw [GeoLib.Builtins.angMeasure_comm S T A] at m9
        try rw [GeoLib.Builtins.angMeasure_comm S T A] at mc
        try rw [GeoLib.Builtins.angMeasure_comm S T A] at md
        try rw [GeoLib.Builtins.angMeasure_comm S T A] at h_ray_0
        try rw [GeoLib.Builtins.angMeasure_comm S T A]
        try rw [GeoLib.Builtins.angMeasure_comm T B A] at m8
        try rw [GeoLib.Builtins.angMeasure_comm T B A] at m9
        try rw [GeoLib.Builtins.angMeasure_comm T B A] at mc
        try rw [GeoLib.Builtins.angMeasure_comm T B A] at md
        try rw [GeoLib.Builtins.angMeasure_comm T B A] at h_ray_0
        try rw [GeoLib.Builtins.angMeasure_comm T B A]
        try rw [GeoLib.Builtins.angMeasure_comm T B P] at m8
        try rw [GeoLib.Builtins.angMeasure_comm T B P] at m9
        try rw [GeoLib.Builtins.angMeasure_comm T B P] at mc
        try rw [GeoLib.Builtins.angMeasure_comm T B P] at md
        try rw [GeoLib.Builtins.angMeasure_comm T B P] at h_ray_0
        try rw [GeoLib.Builtins.angMeasure_comm T B P]
        linear_combination ((1 : ℝ) / (2 : ℝ)) * m8 + (1 : ℝ) * m9 + ((1 : ℝ) / (2 : ℝ)) * mc + ((-1 : ℝ) / (2 : ℝ)) * md + (1 : ℝ) * h_ray_0
      exact me

theorem proof_external_tangent_secant_angle_difference {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (T : Pt) (A : Pt) (B : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.outCircle P W))
    (h2 : (GeoLib.tangent (EuclidGeom.lineOf P T) W T))
    (h3 : (GeoLib.onCircle T W))
    (h4 : (GeoLib.onCircle A W))
    (h5 : (GeoLib.onCircle B W))
    (h6 : (GeoLib.between P A B))
    (h7 : (GeoLib.ccw B A T))
    (h8 : (GeoLib.gt (180 : ℝ) (EuclidGeom.arcMeasure W T B)))
    (h9 : (GeoLib.gt (180 : ℝ) (EuclidGeom.arcMeasure W A T)))
    : (((EuclidGeom.angMeasure B P T) * (2 : ℝ)) = ((EuclidGeom.arcMeasure W T B) + (-(EuclidGeom.arcMeasure W A T)))) := by
    obtain ⟨O, h_ctr_W⟩ := GeoLib.Builtins.exists_circle_centre W
    have s1 : ((EuclidGeom.angMeasure T A B) = ((EuclidGeom.angMeasure A P T) + (EuclidGeom.angMeasure P T A))) := by
      have h_raw := (proof_exterior_angle_theorem P T A B h6 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ccw_ncoll h7)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h6))) (Ne.symm (GeoLib.Builtins.between_ne_12 h6))))))
      try rw [GeoLib.Builtins.angMeasure_comm P T A] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm P T A]
      try rw [GeoLib.Builtins.angMeasure_comm T A B] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm T A B]
      linear_combination h_raw
    have s2 : ((EuclidGeom.arcMeasure W T B) = ((EuclidGeom.angMeasure T A B) * (2 : ℝ))) := (proof_inscribed_angle_half_arc A T B O W (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.ccw_ncoll h7)) (GeoLib.Builtins.between_ne_23 h6) h_ctr_W h4 h3 h5 (GeoLib.Builtins.ccw_cycle h7))
    have s3 : ((EuclidGeom.arcMeasure W A T) = ((EuclidGeom.angMeasure A B T) * (2 : ℝ))) := (proof_inscribed_angle_half_arc B A T O W (Ne.symm (GeoLib.Builtins.between_ne_23 h6)) (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.ccw_ncoll h7)) h_ctr_W h5 h4 h3 h7)
    have s4 : (GeoLib.eqangle A T P P B T) := (proof_tangent_chord_angle P T A B W (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.ccw_ncoll h7)) (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.ccw_ncoll h7)) h2 h4 h5 h6)
    have s5 : (((EuclidGeom.angMeasure B P T) * (2 : ℝ)) = ((EuclidGeom.arcMeasure W T B) + (-(EuclidGeom.arcMeasure W A T)))) := by
      have h_ray_0 := GeoLib.Builtins.ang_ray_between_left T h6
      have h_ray_1 := GeoLib.Builtins.ang_ray_between_right T h6
      have s4 := GeoLib.Builtins.eqangle_eq s4
      try rw [GeoLib.Builtins.angMeasure_comm P T A] at s1
      try rw [GeoLib.Builtins.angMeasure_comm P T A] at s2
      try rw [GeoLib.Builtins.angMeasure_comm P T A] at s3
      try rw [GeoLib.Builtins.angMeasure_comm P T A] at s4
      try rw [GeoLib.Builtins.angMeasure_comm P T A] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm P T A] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm P T A]
      try rw [GeoLib.Builtins.angMeasure_comm T A B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm T A B] at s2
      try rw [GeoLib.Builtins.angMeasure_comm T A B] at s3
      try rw [GeoLib.Builtins.angMeasure_comm T A B] at s4
      try rw [GeoLib.Builtins.angMeasure_comm T A B] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm T A B] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm T A B]
      try rw [GeoLib.Builtins.angMeasure_comm T B A] at s1
      try rw [GeoLib.Builtins.angMeasure_comm T B A] at s2
      try rw [GeoLib.Builtins.angMeasure_comm T B A] at s3
      try rw [GeoLib.Builtins.angMeasure_comm T B A] at s4
      try rw [GeoLib.Builtins.angMeasure_comm T B A] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm T B A] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm T B A]
      try rw [GeoLib.Builtins.angMeasure_comm T B P] at s1
      try rw [GeoLib.Builtins.angMeasure_comm T B P] at s2
      try rw [GeoLib.Builtins.angMeasure_comm T B P] at s3
      try rw [GeoLib.Builtins.angMeasure_comm T B P] at s4
      try rw [GeoLib.Builtins.angMeasure_comm T B P] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm T B P] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm T B P]
      try rw [GeoLib.Builtins.angMeasure_comm T P A] at s1
      try rw [GeoLib.Builtins.angMeasure_comm T P A] at s2
      try rw [GeoLib.Builtins.angMeasure_comm T P A] at s3
      try rw [GeoLib.Builtins.angMeasure_comm T P A] at s4
      try rw [GeoLib.Builtins.angMeasure_comm T P A] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm T P A] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm T P A]
      try rw [GeoLib.Builtins.angMeasure_comm T P B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm T P B] at s2
      try rw [GeoLib.Builtins.angMeasure_comm T P B] at s3
      try rw [GeoLib.Builtins.angMeasure_comm T P B] at s4
      try rw [GeoLib.Builtins.angMeasure_comm T P B] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm T P B] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm T P B]
      linear_combination (-2 : ℝ) * s1 + (-1 : ℝ) * s2 + (1 : ℝ) * s3 + (-2 : ℝ) * s4 + (-2 : ℝ) * h_ray_0 + (2 : ℝ) * h_ray_1
    exact s5

theorem proof_thales_semicircle_right_angle {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (O : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.onCircle A W))
    (h2 : (GeoLib.onCircle B W))
    (h3 : (GeoLib.isCentre O W))
    (h4 : (GeoLib.midp O B C))
    (h5 : (GeoLib.ncoll A B C))
    : ((EuclidGeom.angMeasure B A C) = (90 : ℝ)) := by
    have b0 : (GeoLib.between B O C) := (GeoLib.Statements.midpoint_between O B C h4 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h5)))
    have i1 : (GeoLib.interior O B A C) := (GeoLib.Statements.interior_from_segment_point A B C O h5 b0)
    have s1 : (GeoLib.cong A O B O) := (GeoLib.Statements.circle_radius_cong A B O W h1 h2 h3)
    have m1 : (GeoLib.cong B O C O) := ((GeoLib.Statements.midpoint_def O B C h4)).1
    have s2 : (GeoLib.cong A O C O) := by
      unfold GeoLib.cong at ⊢ s1 m1
      linear_combination (1 : ℝ) * s1 + (1 : ℝ) * m1
    have s3 : (GeoLib.eqangle A B O B A O) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (proof_isosceles_triangle_property_angle_equal O B A (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h2 h3)) (Ne.symm (GeoLib.Builtins.ncoll_ne_12 h5)) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Builtins.cong_symm s1))))))
    have s4 : (GeoLib.eqangle A C O C A O) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (proof_isosceles_triangle_property_angle_equal O C A (GeoLib.Builtins.between_ne_23 b0) (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h5)) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Builtins.cong_symm s2))))))
    have s5 : ((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C A)) + (EuclidGeom.angMeasure C A B)) = (180 : ℝ)) := (proof_triangle_angle_sum A B C h5)
    have s8 : ((EuclidGeom.angMeasure C A B) = ((EuclidGeom.angMeasure O A B) + (EuclidGeom.angMeasure O A C))) := by
      have h_raw := (GeoLib.Statements.angle_sum_split C A B O (GeoLib.Builtins.interior_symm i1))
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      try rw [GeoLib.Builtins.angMeasure_comm O A B] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm O A B]
      try rw [GeoLib.Builtins.angMeasure_comm O A C] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm O A C]
      linear_combination h_raw
    have s9 : ((EuclidGeom.angMeasure B A C) = (90 : ℝ)) := by
      have h_ray_0 := GeoLib.Builtins.ang_ray_between_right A b0
      have h_ray_1 := GeoLib.Builtins.ang_ray_between_left A b0
      have s3 := GeoLib.Builtins.eqangle_eq s3
      have s4 := GeoLib.Builtins.eqangle_eq s4
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s3
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s4
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s5
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s8
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s3
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s4
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s5
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s8
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      try rw [GeoLib.Builtins.angMeasure_comm O A B] at s3
      try rw [GeoLib.Builtins.angMeasure_comm O A B] at s4
      try rw [GeoLib.Builtins.angMeasure_comm O A B] at s5
      try rw [GeoLib.Builtins.angMeasure_comm O A B] at s8
      try rw [GeoLib.Builtins.angMeasure_comm O A B] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm O A B] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm O A B]
      try rw [GeoLib.Builtins.angMeasure_comm O A C] at s3
      try rw [GeoLib.Builtins.angMeasure_comm O A C] at s4
      try rw [GeoLib.Builtins.angMeasure_comm O A C] at s5
      try rw [GeoLib.Builtins.angMeasure_comm O A C] at s8
      try rw [GeoLib.Builtins.angMeasure_comm O A C] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm O A C] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm O A C]
      linear_combination ((-1 : ℝ) / (2 : ℝ)) * s3 + ((-1 : ℝ) / (2 : ℝ)) * s4 + ((1 : ℝ) / (2 : ℝ)) * s5 + ((1 : ℝ) / (2 : ℝ)) * s8 + ((1 : ℝ) / (2 : ℝ)) * h_ray_0 + ((1 : ℝ) / (2 : ℝ)) * h_ray_1
    exact s9

theorem proof_third_angles_theorem {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.ncoll D E F))
    (h3 : (GeoLib.eqangle A B C D E F))
    (h4 : (GeoLib.eqangle B A C E D F))
    : (GeoLib.eqangle A C B D F E) := by
    have s1 : ((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C A)) + (EuclidGeom.angMeasure C A B)) = (180 : ℝ)) := (proof_triangle_angle_sum A B C h1)
    have s2 : ((((EuclidGeom.angMeasure D E F) + (EuclidGeom.angMeasure E F D)) + (EuclidGeom.angMeasure F D E)) = (180 : ℝ)) := (proof_triangle_angle_sum D E F h2)
    have s3 : (GeoLib.eqangle A C B D F E) := by
      refine ⟨(GeoLib.Builtins.ncoll_ne_13 h1), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)), (GeoLib.Builtins.ncoll_ne_13 h2), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h2)), ?_⟩
      have h3 := GeoLib.Builtins.eqangle_eq h3
      have h4 := GeoLib.Builtins.eqangle_eq h4
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s1
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s2
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h3
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h4
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s2
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h3
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h4
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      try rw [GeoLib.Builtins.angMeasure_comm E F D] at s1
      try rw [GeoLib.Builtins.angMeasure_comm E F D] at s2
      try rw [GeoLib.Builtins.angMeasure_comm E F D] at h3
      try rw [GeoLib.Builtins.angMeasure_comm E F D] at h4
      try rw [GeoLib.Builtins.angMeasure_comm E F D]
      try rw [GeoLib.Builtins.angMeasure_comm F D E] at s1
      try rw [GeoLib.Builtins.angMeasure_comm F D E] at s2
      try rw [GeoLib.Builtins.angMeasure_comm F D E] at h3
      try rw [GeoLib.Builtins.angMeasure_comm F D E] at h4
      try rw [GeoLib.Builtins.angMeasure_comm F D E]
      linear_combination (1 : ℝ) * s1 + (-1 : ℝ) * s2 + (-1 : ℝ) * h3 + (-1 : ℝ) * h4
    exact s3

theorem proof_triangle_circumscription {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    : (∃ (O : Pt) (W : EuclidGeom.Circle Pt), ((GeoLib.ncoll A B C) ∧ (GeoLib.isCentre O W) ∧ (GeoLib.circumcircleOf W A B C))) := by
    obtain ⟨M1, h_M1⟩ := GeoLib.Builtins.exists_midpoint A B
    obtain ⟨M2, h_M2⟩ := GeoLib.Builtins.exists_midpoint B C
    obtain ⟨k1, h_k1⟩ := GeoLib.Builtins.exists_perp_bisector A B (GeoLib.Builtins.ncoll_ne_12 h1)
    obtain ⟨k2, h_k2⟩ := GeoLib.Builtins.exists_perp_bisector B C (GeoLib.Builtins.ncoll_ne_23 h1)
    obtain ⟨N1, h_N1_1, h_N1_2⟩ := GeoLib.Builtins.exists_point_on_line_ne k1 M1 (GeoLib.Builtins.validLine_of_isPerpBisector h_k1)
    obtain ⟨N2, h_N2_1, h_N2_2⟩ := GeoLib.Builtins.exists_point_on_line_ne k2 M2 (GeoLib.Builtins.validLine_of_isPerpBisector h_k2)
    have s1 : (GeoLib.onLine M1 k1) := (GeoLib.Statements.perp_bisector_def k1 A B M1 h_k1 h_M1)
    have s2 : (GeoLib.onLine M2 k2) := (GeoLib.Statements.perp_bisector_def k2 B C M2 h_k2 h_M2)
    have t1 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf M1 N1)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_bisector_property k1 A B M1 N1 (GeoLib.Builtins.ncoll_ne_12 h1) (Ne.symm h_N1_2) h_k1 h_M1 h_N1_1))
    have t2 : (GeoLib.perp (EuclidGeom.lineOf B C) (EuclidGeom.lineOf M2 N2)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_bisector_property k2 B C M2 N2 (GeoLib.Builtins.ncoll_ne_23 h1) (Ne.symm h_N2_2) h_k2 h_M2 h_N2_1))
    have s3 : (¬ (GeoLib.para_strict (EuclidGeom.lineOf M1 N1) (EuclidGeom.lineOf M2 N2))) := (proof_perps_to_two_sides_not_parallel A B C M1 N1 M2 N2 (GeoLib.Builtins.perp_symm t1) (GeoLib.Builtins.perp_symm t2) h1)
    obtain ⟨O, h_O_1, h_O_2⟩ := GeoLib.Builtins.exists_intersection_lines (EuclidGeom.lineOf N1 M1) (EuclidGeom.lineOf N2 M2) (GeoLib.Builtins.validLine_lineOf h_N1_2) (GeoLib.Builtins.validLine_lineOf h_N2_2) (GeoLib.Builtins.not_para_of_perps_ncoll (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm t1)) (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm t2)) h1)
    have s4 : (GeoLib.onLine O k1) := (GeoLib.Statements.line_membership_from_collinear k1 M1 N1 O s1 h_N1_1 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_O_1)) (Ne.symm h_N1_2))
    have s5 : (GeoLib.onLine O k2) := (GeoLib.Statements.line_membership_from_collinear k2 M2 N2 O s2 h_N2_1 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_O_2)) (Ne.symm h_N2_2))
    have s6 : (GeoLib.cong A O B O) := (proof_perp_bisector_equidistant O M1 A B k1 h_k1 s4 h_M1)
    have s7 : (GeoLib.cong B O C O) := (proof_perp_bisector_equidistant O M2 B C k2 h_k2 s5 h_M2)
    have s8 : (GeoLib.cong A O C O) := by
      unfold GeoLib.cong at ⊢ s6 s7
      linear_combination (1 : ℝ) * s6 + (1 : ℝ) * s7
    have d1 : (¬ (GeoLib.same_point A B)) := ((GeoLib.Statements.ncoll_distinct A B C h1)).1
    have s9 : (¬ (GeoLib.same_point A O)) := (Ne.symm (proof_equidistant_point_distinct O A B s6 (GeoLib.Builtins.ncoll_ne_12 h1)))
    obtain ⟨W, h_W_1, h_W_2⟩ := GeoLib.Builtins.exists_circle_center_point O A (Ne.symm s9)
    have s10 : (GeoLib.onCircle B W) := (GeoLib.Statements.circle_radius_onCircle O A B W h_W_1 h_W_2 (GeoLib.Builtins.cong_swap_rhs s6))
    have s11 : (GeoLib.onCircle C W) := (GeoLib.Statements.circle_radius_onCircle O A C W h_W_1 h_W_2 (GeoLib.Builtins.cong_swap_rhs s8))
    have s12 : (GeoLib.circumcircleOf W A B C) := (GeoLib.Statements.circumcircle_intro A B C W h1 h_W_2 s10 s11)
    have e0 : (∃ (O : Pt) (W : EuclidGeom.Circle Pt), ((GeoLib.ncoll A B C) ∧ (GeoLib.isCentre O W) ∧ (GeoLib.circumcircleOf W A B C))) := ⟨O, W, h1, h_W_1, s12⟩
    exact e0

theorem proof_triangle_inequality_converse {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.gt ((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) (EuclidGeom.segLen A C)))
    (h2 : (GeoLib.gt ((EuclidGeom.segLen B C) + (EuclidGeom.segLen A C)) (EuclidGeom.segLen A B)))
    (h3 : (GeoLib.gt ((EuclidGeom.segLen A B) + (EuclidGeom.segLen A C)) (EuclidGeom.segLen B C)))
    : (GeoLib.ncoll A B C) := by
    by_cases h_em : (GeoLib.coll A B C)
    · have c2 := h_em
      have s1 : (GeoLib.ge (EuclidGeom.segLen B C) ((EuclidGeom.segLen A B) + (EuclidGeom.segLen A C))) := (proof_collinear_violates_triangle_inequality A B C c2 h1 h2)
      exact False.elim (by
        have h_p1_ := GeoLib.Builtins.gt_sub_pos h3
        have h_p2_ := GeoLib.Builtins.ge_sub_nonneg s1
        have h_z_ : ((((EuclidGeom.segLen A B) + (EuclidGeom.segLen A C)) - (EuclidGeom.segLen B C)) + ((EuclidGeom.segLen B C) - ((EuclidGeom.segLen A B) + (EuclidGeom.segLen A C)))) = (0 : ℝ) := by
          first | done | linear_combination
        exact GeoLib.Builtins.pos_add_nonneg_eq_zero_false h_p1_ h_p2_ h_z_)
    · have c1 := h_em
      exact c1

theorem proof_congruent_triangle_judgment_sss {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.cong A B D E))
    (h3 : (GeoLib.cong B C E F))
    (h4 : (GeoLib.cong A C D F))
    : (GeoLib.congtri A B C D E F) := by
    have t1 : (GeoLib.gt ((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) (EuclidGeom.segLen A C)) := (GeoLib.Statements.triangle_inequality A B C h1)
    have t2 : (GeoLib.gt ((EuclidGeom.segLen B C) + (EuclidGeom.segLen A C)) (EuclidGeom.segLen A B)) := by
      have h_ci_0 := (GeoLib.Statements.triangle_inequality B C A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)))
      have h_diff : (((EuclidGeom.segLen B C) + (EuclidGeom.segLen A C)) - (EuclidGeom.segLen A B)) = (((EuclidGeom.segLen B C) + (EuclidGeom.segLen C A)) - (EuclidGeom.segLen B A)) := by
        try rw [GeoLib.Builtins.segLen_comm B A]
        try rw [GeoLib.Builtins.segLen_comm C A]
        first | done | linear_combination
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos h_ci_0)
    have t3 : (GeoLib.gt ((EuclidGeom.segLen A B) + (EuclidGeom.segLen A C)) (EuclidGeom.segLen B C)) := by
      have h_ci_0 := (GeoLib.Statements.triangle_inequality B A C (GeoLib.Builtins.ncoll_swap_12 h1))
      have h_diff : (((EuclidGeom.segLen A B) + (EuclidGeom.segLen A C)) - (EuclidGeom.segLen B C)) = (((EuclidGeom.segLen B A) + (EuclidGeom.segLen A C)) - (EuclidGeom.segLen B C)) := by
        try rw [GeoLib.Builtins.segLen_comm B A]
        first | done | linear_combination
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos h_ci_0)
    have t4 : (GeoLib.gt ((EuclidGeom.segLen D E) + (EuclidGeom.segLen E F)) (EuclidGeom.segLen D F)) := by
      have h_diff : (((EuclidGeom.segLen D E) + (EuclidGeom.segLen E F)) - (EuclidGeom.segLen D F)) = (((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) - (EuclidGeom.segLen A C)) := by
        unfold GeoLib.cong at h2 h3 h4
        linear_combination (-1 : ℝ) * h2 + (-1 : ℝ) * h3 + (1 : ℝ) * h4
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos t1)
    have t5 : (GeoLib.gt ((EuclidGeom.segLen E F) + (EuclidGeom.segLen D F)) (EuclidGeom.segLen D E)) := by
      have h_diff : (((EuclidGeom.segLen E F) + (EuclidGeom.segLen D F)) - (EuclidGeom.segLen D E)) = (((EuclidGeom.segLen B C) + (EuclidGeom.segLen A C)) - (EuclidGeom.segLen A B)) := by
        unfold GeoLib.cong at h2 h3 h4
        linear_combination (1 : ℝ) * h2 + (-1 : ℝ) * h3 + (-1 : ℝ) * h4
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos t2)
    have t6 : (GeoLib.gt ((EuclidGeom.segLen D E) + (EuclidGeom.segLen D F)) (EuclidGeom.segLen E F)) := by
      have h_diff : (((EuclidGeom.segLen D E) + (EuclidGeom.segLen D F)) - (EuclidGeom.segLen E F)) = (((EuclidGeom.segLen A B) + (EuclidGeom.segLen A C)) - (EuclidGeom.segLen B C)) := by
        unfold GeoLib.cong at h2 h3 h4
        linear_combination (-1 : ℝ) * h2 + (1 : ℝ) * h3 + (-1 : ℝ) * h4
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos t3)
    have t7 : (GeoLib.ncoll D E F) := (proof_triangle_inequality_converse D E F t4 t5 t6)
    rcases GeoLib.Builtins.angle_trichotomy (Ne.symm (GeoLib.Builtins.ncoll_ne_12 h1)) (GeoLib.Builtins.ncoll_ne_13 h1) (Ne.symm (GeoLib.Builtins.cong_ne_right h2 (GeoLib.Builtins.ncoll_ne_12 h1))) (GeoLib.Builtins.cong_ne_right h4 (GeoLib.Builtins.ncoll_ne_13 h1)) with c1 | c2 | c3
    · have u1 : (GeoLib.congtri A B C D E F) := (GeoLib.Statements.congruent_triangle_judgment_sas A B C D E F h1 h2 c1 h4)
      exact u1
    · have v1 : (GeoLib.gt (EuclidGeom.segLen B C) (EuclidGeom.segLen E F)) := (proof_hinge_theorem E D F B A C (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Builtins.cong_symm h2))) (GeoLib.Builtins.cong_symm h4) (GeoLib.Builtins.ncoll_swap_12 t7) (GeoLib.Builtins.ncoll_swap_12 h1) c2)
      exact False.elim (by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos v1
        have h_z_ : ((EuclidGeom.segLen B C) - (EuclidGeom.segLen E F)) = (0 : ℝ) := by
          unfold GeoLib.cong at h3
          linear_combination (1 : ℝ) * h3
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)
    · have w1 : (GeoLib.gt (EuclidGeom.segLen E F) (EuclidGeom.segLen B C)) := (proof_hinge_theorem B A C E D F (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs h2)) h4 (GeoLib.Builtins.ncoll_swap_12 h1) (GeoLib.Builtins.ncoll_swap_12 t7) c3)
      exact False.elim (by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos w1
        have h_z_ : ((EuclidGeom.segLen E F) - (EuclidGeom.segLen B C)) = (0 : ℝ) := by
          unfold GeoLib.cong at h3
          linear_combination (-1 : ℝ) * h3
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)

theorem proof_congruent_chords_imply_equal_arcs {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (O1 : Pt) (O2 : Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.congCircle W1 W2))
    (h2 : (GeoLib.isCentre O1 W1))
    (h3 : (GeoLib.isCentre O2 W2))
    (h4 : (GeoLib.onCircle A W1))
    (h5 : (GeoLib.onCircle B W1))
    (h6 : (GeoLib.onCircle C W2))
    (h7 : (GeoLib.onCircle D W2))
    (h8 : (GeoLib.cong A B C D))
    (h9 : (GeoLib.ccw O1 A B))
    (h10 : (GeoLib.ccw O2 C D))
    : ((EuclidGeom.arcMeasure W1 A B) = (EuclidGeom.arcMeasure W2 C D)) := by
    have r1 : (GeoLib.cong A O1 C O2) := (GeoLib.Statements.equal_radius_from_congCircle W1 W2 O1 O2 A C h1 h2 h3 h4 h6)
    have r2 : (GeoLib.cong B O1 D O2) := (GeoLib.Statements.equal_radius_from_congCircle W1 W2 O1 O2 B D h1 h2 h3 h5 h7)
    have t1 : (GeoLib.congtri A B O1 C D O2) := (proof_congruent_triangle_judgment_sss A B O1 C D O2 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ccw_ncoll h9))) h8 r2 r1)
    have a1 : (GeoLib.eqangle A O1 B C O2 D) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 O1 A B O2 C D (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h4 h2)) (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h5 h2)) (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h6 h3)) (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h7 h3)) (GeoLib.Builtins.congtri_swap_12 (GeoLib.Builtins.congtri_swap_23 t1)))
    have d1 : ((EuclidGeom.dangMeasure A O1 B) = (EuclidGeom.angMeasure A O1 B)) := (GeoLib.Statements.directed_angle_projection A O1 B (GeoLib.Builtins.onCircle_ne_centre h4 h2) (GeoLib.Builtins.onCircle_ne_centre h5 h2) h9)
    have d2 : ((EuclidGeom.dangMeasure C O2 D) = (EuclidGeom.angMeasure C O2 D)) := (GeoLib.Statements.directed_angle_projection C O2 D (GeoLib.Builtins.onCircle_ne_centre h6 h3) (GeoLib.Builtins.onCircle_ne_centre h7 h3) h10)
    have c1 : ((EuclidGeom.arcMeasure W1 A B) = (EuclidGeom.dangMeasure A O1 B)) := (GeoLib.Statements.central_angle_def O1 A B W1 h2 h4 h5)
    have c2 : ((EuclidGeom.arcMeasure W2 C D) = (EuclidGeom.dangMeasure C O2 D)) := (GeoLib.Statements.central_angle_def O2 C D W2 h3 h6 h7)
    have q1 : ((EuclidGeom.arcMeasure W1 A B) = (EuclidGeom.arcMeasure W2 C D)) := by
      have a1 := GeoLib.Builtins.eqangle_eq a1
      linear_combination (1 : ℝ) * a1 + (1 : ℝ) * d1 + (-1 : ℝ) * d2 + (1 : ℝ) * c1 + (-1 : ℝ) * c2
    exact q1

theorem proof_congruent_triangle_judgment_ssa_longer_side {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.cong A B D E))
    (h3 : (GeoLib.cong A C D F))
    (h4 : (GeoLib.eqangle A B C D E F))
    (h5 : (GeoLib.gt (EuclidGeom.segLen A C) (EuclidGeom.segLen A B)))
    : (GeoLib.congtri A B C D E F) := by
    rcases GeoLib.Builtins.segLen_trichotomy B C E F with c1 | c3 | c2
    · have u1 : (GeoLib.congtri A B C D E F) := (proof_congruent_triangle_judgment_sss A B C D E F h1 h2 c1 h3)
      exact u1
    · obtain ⟨J, h_J_1, h_J_2⟩ := GeoLib.Builtins.exists_point_on_segment_len B C E F c3 (GeoLib.Builtins.eqangle_ne_56 h4)
      have v1 : (GeoLib.congtri A B J D E F) := (GeoLib.Builtins.congtri_swap_12 (GeoLib.Statements.congruent_triangle_judgment_sas B A J E D F (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left h1 h_J_1)) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs h2)) (by
          have h_base_ := GeoLib.Builtins.eqangle_eq h4
          refine ⟨(GeoLib.Builtins.ncoll_ne_12 h1), (GeoLib.Builtins.between_ne_12 h_J_1), (GeoLib.Builtins.cong_ne_right h2 (GeoLib.Builtins.ncoll_ne_12 h1)), (GeoLib.Builtins.eqangle_ne_56 h4), ?_⟩
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm F E D] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm J B A]
          try rw [GeoLib.Builtins.angMeasure_comm F E D]
          have h_rw1_ := (GeoLib.Builtins.ang_ray_between_left A h_J_1)
          try rw [GeoLib.Builtins.angMeasure_comm J B A] at h_rw1_
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_rw1_
          try rw [h_rw1_] at h_base_
          try rw [← h_rw1_] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm J B A] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm F E D] at h_base_
          exact h_base_) h_J_2))
      have v2 : (GeoLib.cong A J D F) := ((GeoLib.Statements.congruent_triangle_property_line_equal A J B D F E (GeoLib.Builtins.congtri_swap_23 v1))).1
      have v3 : (GeoLib.cong A C A J) := by
        unfold GeoLib.cong at ⊢ h3 v2
        linear_combination (1 : ℝ) * h3 + (-1 : ℝ) * v2
      have v4 : (GeoLib.eqangle A C J A J C) := (proof_isosceles_triangle_property_angle_equal A C J (GeoLib.Builtins.ncoll_ne_13 h1) (Ne.symm (GeoLib.Builtins.between_ne_23 h_J_1)) v3)
      have v5 : (GeoLib.gt (EuclidGeom.angMeasure A B C) (EuclidGeom.angMeasure A C B)) := (proof_side_angle_inequality A B C h1 h5)
      have v6 : (GeoLib.gt (EuclidGeom.angMeasure A J C) (EuclidGeom.angMeasure A B J)) := ((proof_exterior_angle_inequality B A J C h_J_1 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.congtri_ncoll_left v1)))).1
      exact False.elim (by
        have h_rayc_0 := GeoLib.Builtins.ang_ray_between_right A h_J_1
        have h_rayc_1 := GeoLib.Builtins.ang_ray_between_left A h_J_1
        have h_p1_ := GeoLib.Builtins.gt_sub_pos v5
        have h_p2_ := GeoLib.Builtins.gt_sub_pos v6
        have h_z_ : (((EuclidGeom.angMeasure A B C) - (EuclidGeom.angMeasure A C B)) + ((EuclidGeom.angMeasure A J C) - (EuclidGeom.angMeasure A B J))) = (0 : ℝ) := by
          have v4 := GeoLib.Builtins.eqangle_eq v4
          linear_combination (-1 : ℝ) * v4 + (1 : ℝ) * h_rayc_0 + (-1 : ℝ) * h_rayc_1
        exact GeoLib.Builtins.pos_add_pos_eq_zero_false h_p1_ h_p2_ h_z_)
    · obtain ⟨H, h_H_1, h_H_2⟩ := GeoLib.Builtins.exists_point_on_segment_len E F B C c2 (GeoLib.Builtins.ncoll_ne_23 h1)
      have t1 : (GeoLib.congtri A B C D E H) := (GeoLib.Builtins.congtri_swap_12 (GeoLib.Statements.congruent_triangle_judgment_sas B A C E D H (GeoLib.Builtins.ncoll_swap_12 h1) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs h2)) (by
          have h_base_ := GeoLib.Builtins.eqangle_eq h4
          refine ⟨(GeoLib.Builtins.ncoll_ne_12 h1), (GeoLib.Builtins.ncoll_ne_23 h1), (GeoLib.Builtins.cong_ne_right h2 (GeoLib.Builtins.ncoll_ne_12 h1)), (GeoLib.Builtins.between_ne_12 h_H_1), ?_⟩
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm F E D] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm C B A]
          try rw [GeoLib.Builtins.angMeasure_comm H E D]
          have h_rw2_ := (GeoLib.Builtins.ang_ray_between_left D h_H_1)
          try rw [GeoLib.Builtins.angMeasure_comm H E D] at h_rw2_
          try rw [GeoLib.Builtins.angMeasure_comm F E D] at h_rw2_
          try rw [h_rw2_] at h_base_
          try rw [← h_rw2_] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_base_
          try rw [GeoLib.Builtins.angMeasure_comm H E D] at h_base_
          exact h_base_) (GeoLib.Builtins.cong_symm h_H_2)))
      have t2 : (GeoLib.cong A C D H) := ((GeoLib.Statements.congruent_triangle_property_line_equal A C B D H E (GeoLib.Builtins.congtri_swap_23 t1))).1
      have t3 : (GeoLib.cong D F D H) := by
        unfold GeoLib.cong at ⊢ h3 t2
        linear_combination (-1 : ℝ) * h3 + (1 : ℝ) * t2
      have t4 : (GeoLib.eqangle D F H D H F) := (proof_isosceles_triangle_property_angle_equal D F H (GeoLib.Builtins.cong_ne_right h3 (GeoLib.Builtins.ncoll_ne_13 h1)) (Ne.symm (GeoLib.Builtins.between_ne_23 h_H_1)) t3)
      have t4b : (GeoLib.gt (EuclidGeom.segLen D F) (EuclidGeom.segLen D E)) := by
        have h_diff : ((EuclidGeom.segLen D F) - (EuclidGeom.segLen D E)) = ((EuclidGeom.segLen A C) - (EuclidGeom.segLen A B)) := by
          unfold GeoLib.cong at h2 h3
          linear_combination (1 : ℝ) * h2 + (-1 : ℝ) * h3
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos h5)
      have t5 : (GeoLib.gt (EuclidGeom.angMeasure D E F) (EuclidGeom.angMeasure D F E)) := (proof_side_angle_inequality D E F (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.congtri_ncoll_right t1) (GeoLib.Builtins.between_coll h_H_1) (GeoLib.Builtins.eqangle_ne_56 h4)) t4b)
      have t6 : (GeoLib.gt (EuclidGeom.angMeasure D H F) (EuclidGeom.angMeasure D E H)) := ((proof_exterior_angle_inequality E D H F h_H_1 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.congtri_ncoll_right t1)))).1
      exact False.elim (by
        have h_rayc_0 := GeoLib.Builtins.ang_ray_between_left D h_H_1
        have h_rayc_1 := GeoLib.Builtins.ang_ray_between_right D h_H_1
        have h_p1_ := GeoLib.Builtins.gt_sub_pos t5
        have h_p2_ := GeoLib.Builtins.gt_sub_pos t6
        have h_z_ : (((EuclidGeom.angMeasure D E F) - (EuclidGeom.angMeasure D F E)) + ((EuclidGeom.angMeasure D H F) - (EuclidGeom.angMeasure D E H))) = (0 : ℝ) := by
          have t4 := GeoLib.Builtins.eqangle_eq t4
          linear_combination (-1 : ℝ) * t4 + (-1 : ℝ) * h_rayc_0 + (1 : ℝ) * h_rayc_1
        exact GeoLib.Builtins.pos_add_pos_eq_zero_false h_p1_ h_p2_ h_z_)

theorem proof_equidistant_perp_bisector_judgment {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O : Pt) (M : Pt) (A : Pt) (C : Pt)
    (h1 : (GeoLib.cong A O C O))
    (h2 : (GeoLib.midp M A C))
    (h3 : (GeoLib.gt (EuclidGeom.segLen M O) (0 : ℝ)))
    (h4 : (GeoLib.gt (EuclidGeom.segLen A C) (0 : ℝ)))
    : (GeoLib.perp (EuclidGeom.lineOf M O) (EuclidGeom.lineOf A C)) := by
    have s1 : (GeoLib.cong A M C M) := ((GeoLib.Statements.midpoint_def M A C h2)).1
    have s2 : (GeoLib.coll A C M) := (GeoLib.Builtins.coll_swap_23 (((GeoLib.Statements.midpoint_def M A C h2)).2).1)
    have d1 : (GeoLib.between A M C) := (GeoLib.Statements.midpoint_between M A C h2 h4)
    by_cases h_em : (GeoLib.coll A M O)
    · have c1 := h_em
      have k1 : (GeoLib.coll A C O) := (GeoLib.Statements.collinear_transitive A M C O (GeoLib.Builtins.midp_coll h2) c1 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_12 d1)))
      have k2 : (GeoLib.midp O A C) := (proof_midpoint_judgment_coll O A C (GeoLib.Builtins.coll_swap_23 k1) h1 h4)
      have k3 : (GeoLib.eqratio A M A O C M C O) := by
        have h_mc_0 := GeoLib.Builtins.midp_cong k2
        have h_c1_ : GeoLib.cong A M C M := by
          unfold GeoLib.cong at ⊢ s1
          linear_combination (1 : ℝ) * s1
        have h_c2_ : GeoLib.cong A O C O := by
          unfold GeoLib.cong at ⊢ h_mc_0
          try rw [GeoLib.Builtins.segLen_comm O C] at h_mc_0
          try rw [GeoLib.Builtins.segLen_comm O C]
          linear_combination (1 : ℝ) * h_mc_0
        exact GeoLib.Builtins.eqratio_of_cong_pairs h_c1_ h_c2_
      have k4 : (GeoLib.same_point M O) := (GeoLib.Statements.segment_ratio_point_unique A C M O d1 (GeoLib.Builtins.midp_between_of_ne k2 (GeoLib.Builtins.gt_segLen_zero_ne h4)) (GeoLib.Builtins.eqratio_alt k3))
      have k5 : ((EuclidGeom.segLen O M) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length O M (Eq.symm k4))
      exact False.elim (by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos h3
        have h_z_ : ((EuclidGeom.segLen M O) - (0 : ℝ)) = (0 : ℝ) := by
          try rw [GeoLib.Builtins.segLen_comm O M] at k5
          try rw [GeoLib.Builtins.segLen_comm O M]
          linear_combination (1 : ℝ) * k5
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)
    · have c2 := h_em
      have s3 : (GeoLib.cong M O M O) := GeoLib.Builtins.segment_reflexive M O
      have s4 : (GeoLib.congtri A M O C M O) := (proof_congruent_triangle_judgment_sss A M O C M O c2 s1 s3 h1)
      have s5 : (GeoLib.eqangle A M O C M O) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 M A O M C O (Ne.symm (GeoLib.Builtins.between_ne_12 d1)) (GeoLib.Builtins.gt_segLen_zero_ne h3) (GeoLib.Builtins.between_ne_23 d1) (GeoLib.Builtins.gt_segLen_zero_ne h3) (GeoLib.Builtins.congtri_swap_12 s4))
      have s6 : (((EuclidGeom.angMeasure A M O) + (EuclidGeom.angMeasure O M C)) = (180 : ℝ)) := (GeoLib.Statements.straight_angle A M C O d1 c2)
      have s7 : ((EuclidGeom.angMeasure O M A) = (90 : ℝ)) := by
        have s5 := GeoLib.Builtins.eqangle_eq s5
        try rw [GeoLib.Builtins.angMeasure_comm O M A] at s5
        try rw [GeoLib.Builtins.angMeasure_comm O M A] at s6
        try rw [GeoLib.Builtins.angMeasure_comm O M A]
        try rw [GeoLib.Builtins.angMeasure_comm O M C] at s5
        try rw [GeoLib.Builtins.angMeasure_comm O M C] at s6
        try rw [GeoLib.Builtins.angMeasure_comm O M C]
        linear_combination ((1 : ℝ) / (2 : ℝ)) * s5 + ((1 : ℝ) / (2 : ℝ)) * s6
      have s8 : (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf M O)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_judgment_angle O M A C (GeoLib.Builtins.gt_segLen_zero_ne h4) s7 (GeoLib.Builtins.midp_coll h2)))
      exact (GeoLib.Builtins.perp_symm s8)

theorem proof_chord_midpoint_perpendicular {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O : Pt) (A : Pt) (B : Pt) (M : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.onCircle A W))
    (h2 : (GeoLib.onCircle B W))
    (h3 : (GeoLib.isCentre O W))
    (h4 : (GeoLib.midp M A B))
    (h5 : (GeoLib.gt (EuclidGeom.segLen M O) (0 : ℝ)))
    (h6 : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)))
    : (GeoLib.perp (EuclidGeom.lineOf M O) (EuclidGeom.lineOf A B)) := by
    have s1 : (GeoLib.cong A O B O) := (GeoLib.Statements.circle_radius_cong A B O W h1 h2 h3)
    have s2 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf M O)) := (GeoLib.Builtins.perp_symm (proof_equidistant_perp_bisector_judgment O M A B s1 h4 h5 h6))
    exact (GeoLib.Builtins.perp_symm s2)

theorem proof_circumcenter_concurrency {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (O : Pt) (L1 : EuclidGeom.Line Pt) (L2 : EuclidGeom.Line Pt) (L3 : EuclidGeom.Line Pt)
    (h1 : (GeoLib.isPerpBisector L1 A B))
    (h2 : (GeoLib.onLine O L1))
    (h3 : (GeoLib.isPerpBisector L2 B C))
    (h4 : (GeoLib.onLine O L2))
    (h5 : (GeoLib.isPerpBisector L3 C A))
    (h6 : (GeoLib.ncoll A B C))
    : (GeoLib.onLine O L3) := by
    obtain ⟨M1, h_M1⟩ := GeoLib.Builtins.exists_midpoint A B
    obtain ⟨M2, h_M2⟩ := GeoLib.Builtins.exists_midpoint B C
    obtain ⟨M3, h_M3⟩ := GeoLib.Builtins.exists_midpoint C A
    have s1 : (GeoLib.cong A O B O) := (proof_perp_bisector_equidistant O M1 A B L1 h1 h2 h_M1)
    have s2 : (GeoLib.cong B O C O) := (proof_perp_bisector_equidistant O M2 B C L2 h3 h4 h_M2)
    have s3 : (GeoLib.cong A O C O) := by
      unfold GeoLib.cong at ⊢ s1 s2
      linear_combination (1 : ℝ) * s1 + (1 : ℝ) * s2
    have s4 : (GeoLib.onLine M3 L3) := (GeoLib.Statements.perp_bisector_def L3 A C M3 (GeoLib.Builtins.isPerpBisector_symm h5) (GeoLib.Builtins.midp_symm h_M3))
    by_cases h_em : (GeoLib.same_point M3 O)
    · have c1 := h_em
      have c1_s5 : (GeoLib.onLine O L3) := by
        have h_sub := s4
        have h_eq_ := c1
        unfold GeoLib.same_point at h_eq_
        first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
      exact c1_s5
    · have c2 := h_em
      have c2_s5 : (GeoLib.gt (EuclidGeom.segLen M3 O) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length M3 O c2)
      have c2_s6 : (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf M3 O)) := (GeoLib.Builtins.perp_symm (proof_equidistant_perp_bisector_judgment O M3 A C s3 (GeoLib.Builtins.midp_symm h_M3) (GeoLib.Builtins.ne_gt_segLen_zero c2) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.isPerpBisector_ne h5)))))
      have c2_s7 : (GeoLib.onLine O L3) := (proof_perp_bisector_unique O M3 A C L3 (GeoLib.Builtins.isPerpBisector_symm h5) (GeoLib.Builtins.midp_symm h_M3) (GeoLib.Builtins.perp_symm c2_s6))
      exact c2_s7

theorem proof_equidistant_pair_perp {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (C : Pt) (B : Pt) (D : Pt)
    (h1 : (GeoLib.cong A B A D))
    (h2 : (GeoLib.cong B C C D))
    (h3 : (GeoLib.gt (EuclidGeom.segLen B D) (0 : ℝ)))
    (h4 : (GeoLib.gt (EuclidGeom.segLen A C) (0 : ℝ)))
    : (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B D)) := by
    obtain ⟨N, h_N⟩ := GeoLib.Builtins.exists_midpoint B D
    by_cases h_pc_0 : (GeoLib.same_point A N)
    · have c1 : (GeoLib.same_point A N) := h_pc_0
      have k1 : (GeoLib.gt (EuclidGeom.segLen C N) (0 : ℝ)) := by
        have h_z_0 := GeoLib.Builtins.same_point_segLen_zero c1
        have h_speq_1 : A = N := c1
        have h_speqs_2 : N = A := c1.symm
        have h_self_3 := GeoLib.Builtins.segLen_self N
        have h_sp_4 := h_z_0
        rw [h_speq_1] at h_sp_4
        have h_spg_6 := h4
        rw [h_speq_1] at h_spg_6
        have h_sp_8 := h_z_0
        rw [h_speqs_2] at h_sp_8
        have h_diff : ((EuclidGeom.segLen C N) - (0 : ℝ)) = ((EuclidGeom.segLen N C) - (0 : ℝ)) := by
          try rw [GeoLib.Builtins.segLen_comm N C]
          first | done | linear_combination
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos h_spg_6)
      have k2 : (GeoLib.perp (EuclidGeom.lineOf B D) (EuclidGeom.lineOf C N)) := (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm (proof_equidistant_perp_bisector_judgment C N B D (GeoLib.Builtins.cong_swap_rhs h2) h_N (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm c1) (GeoLib.Builtins.gt_segLen_zero_ne h4))) h3)))
      have k3 : (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B D)) := (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_same_point_extend (EuclidGeom.lineOf B D) C N A (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne h4)) (Eq.symm c1) k2)))
      exact k3
    · by_cases h_pc_1 : (GeoLib.same_point C N)
      · have c2 : ((¬ (GeoLib.same_point A N)) ∧ (GeoLib.same_point C N)) := ⟨h_pc_0, h_pc_1⟩
        have m1 : (GeoLib.gt (EuclidGeom.segLen A N) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A N c2.1)
        have m2 : (GeoLib.perp (EuclidGeom.lineOf A N) (EuclidGeom.lineOf B D)) := (GeoLib.Builtins.perp_line_comm_left (proof_equidistant_perp_bisector_judgment A N B D (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs h1)) h_N (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne m1))) h3))
        have m3 : (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B D)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_same_point_extend (EuclidGeom.lineOf B D) A N C (GeoLib.Builtins.gt_segLen_zero_ne h4) (Eq.symm c2.2) (GeoLib.Builtins.perp_symm m2)))
        exact m3
      · have c3 : ((¬ (GeoLib.same_point A N)) ∧ (¬ (GeoLib.same_point C N))) := ⟨h_pc_0, h_pc_1⟩
        have n1 : (GeoLib.gt (EuclidGeom.segLen A N) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A N c3.1)
        have n2 : (GeoLib.perp (EuclidGeom.lineOf A N) (EuclidGeom.lineOf B D)) := (GeoLib.Builtins.perp_line_comm_left (proof_equidistant_perp_bisector_judgment A N B D (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs h1)) h_N (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne n1))) h3))
        have n3 : (GeoLib.gt (EuclidGeom.segLen C N) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length C N c3.2)
        have n4 : (GeoLib.perp (EuclidGeom.lineOf B D) (EuclidGeom.lineOf C N)) := (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm (proof_equidistant_perp_bisector_judgment C N B D (GeoLib.Builtins.cong_swap_rhs h2) h_N (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne n3))) h3)))
        have n5 : (GeoLib.coll A C N) := (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Statements.perpendicular_unique N A C (EuclidGeom.lineOf B D) (GeoLib.Builtins.perp_line_comm_left n2) (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm n4)))))
        have n6 : (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B D)) := (GeoLib.Statements.perp_line_extend A N C D B (GeoLib.Builtins.gt_segLen_zero_ne h4) n2 (GeoLib.Builtins.coll_swap_23 n5))
        exact n6

theorem proof_equidistant_perp_bisector {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O : Pt) (M : Pt) (A : Pt) (B : Pt) (L : EuclidGeom.Line Pt)
    (h1 : (GeoLib.cong A O B O))
    (h2 : (GeoLib.midp M A B))
    (h3 : (GeoLib.isPerpBisector L A B))
    (h4 : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)))
    : (GeoLib.onLine O L) := by
    by_cases h_em : (GeoLib.same_point M O)
    · have c1 := h_em
      have s1 : (GeoLib.onLine M L) := (GeoLib.Statements.perp_bisector_def L A B M h3 h2)
      have s2 : (GeoLib.onLine O L) := by
        have h_sub := s1
        have h_eq_ := c1
        unfold GeoLib.same_point at h_eq_
        first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
      exact s2
    · have c2 := h_em
      have s3 : (GeoLib.gt (EuclidGeom.segLen M O) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length M O c2)
      have s4 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf M O)) := (GeoLib.Builtins.perp_symm (proof_equidistant_perp_bisector_judgment O M A B h1 h2 (GeoLib.Builtins.ne_gt_segLen_zero c2) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.isPerpBisector_ne h3))))
      have s5 : (GeoLib.onLine O L) := (proof_perp_bisector_unique O M A B L h3 h2 (GeoLib.Builtins.perp_symm s4))
      exact s5

theorem proof_diameter_perpendicular_chord_bisects_arc {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O : Pt) (W : EuclidGeom.Circle Pt) (D : Pt) (F : Pt) (G : Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle D W))
    (h3 : (GeoLib.onCircle F W))
    (h4 : (GeoLib.onCircle G W))
    (h5 : (GeoLib.perp (EuclidGeom.lineOf G O) (EuclidGeom.lineOf D F)))
    (h6 : (¬ (GeoLib.same_point D F)))
    : ((EuclidGeom.arcMeasure W F G) = (EuclidGeom.arcMeasure W G D)) := by
    obtain ⟨M, h_M⟩ := GeoLib.Builtins.exists_midpoint D F
    obtain ⟨L, h_L⟩ := GeoLib.Builtins.exists_perp_bisector D F (GeoLib.Builtins.perp_line_ne_right h5)
    obtain ⟨Q, h_Q_1, h_Q_2⟩ := GeoLib.Builtins.exists_point_on_line_ne L O (GeoLib.Builtins.validLine_of_isPerpBisector h_L)
    have s1 : (GeoLib.cong D O F O) := (GeoLib.Statements.circle_radius_cong D F O W h2 h3 h1)
    have s1a : (GeoLib.gt (EuclidGeom.segLen D F) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length D F (GeoLib.Builtins.perp_line_ne_right h5))
    have s2 : (GeoLib.onLine O L) := (proof_equidistant_perp_bisector O M D F L s1 h_M h_L (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.perp_line_ne_right h5)))
    have s3 : (GeoLib.perp (EuclidGeom.lineOf D F) (EuclidGeom.lineOf O Q)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_line_segment L (EuclidGeom.lineOf D F) O Q (Ne.symm h_Q_2) s2 h_Q_1 (GeoLib.Builtins.isPerpBisector_perp h_L)))
    have s4 : (GeoLib.coll G O Q) := (GeoLib.Builtins.coll_swap_12 (GeoLib.Statements.perpendicular_unique O G Q (EuclidGeom.lineOf D F) (GeoLib.Builtins.perp_line_comm_left h5) (GeoLib.Builtins.perp_symm s3)))
    have s5 : (GeoLib.onLine G L) := (GeoLib.Statements.line_membership_from_collinear L O Q G s2 h_Q_1 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 s4)) (Ne.symm h_Q_2))
    have s6 : (GeoLib.cong D G F G) := (proof_perp_bisector_equidistant G M D F L h_L s5 h_M)
    have s7 : (¬ (GeoLib.same_point D G)) := (Ne.symm (proof_equidistant_point_distinct G D F s6 (GeoLib.Builtins.perp_line_ne_right h5)))
    have s8 : (¬ (GeoLib.same_point F G)) := (Ne.symm (proof_equidistant_point_distinct G F D (GeoLib.Builtins.cong_symm s6) (Ne.symm (GeoLib.Builtins.perp_line_ne_right h5))))
    have s9 : (GeoLib.ncoll D F G) := (proof_circle_three_distinct_noncollinear O W D F G h1 h2 h3 h4 (GeoLib.Builtins.perp_line_ne_right h5) s7 s8)
    have s10 : (GeoLib.eqangle D F G F D G) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (proof_isosceles_triangle_property_angle_equal G F D (Ne.symm s8) (Ne.symm (GeoLib.Builtins.perp_line_ne_right h5)) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Builtins.cong_symm s6))))))
    by_cases h_em : (GeoLib.ccw D F G)
    · have c1 := h_em
      have p1 : ((EuclidGeom.arcMeasure W F G) = ((EuclidGeom.angMeasure F D G) * (2 : ℝ))) := (proof_inscribed_angle_half_arc D F G O W (GeoLib.Builtins.perp_line_ne_right h5) s7 h1 h2 h3 h4 c1)
      have p2 : ((EuclidGeom.arcMeasure W G D) = ((EuclidGeom.angMeasure G F D) * (2 : ℝ))) := (proof_inscribed_angle_half_arc F G D O W s8 (Ne.symm (GeoLib.Builtins.perp_line_ne_right h5)) h1 h3 h4 h2 (GeoLib.Builtins.ccw_cycle c1))
      have p3 : ((EuclidGeom.arcMeasure W F G) = (EuclidGeom.arcMeasure W G D)) := by
        have s10 := GeoLib.Builtins.eqangle_eq s10
        try rw [GeoLib.Builtins.angMeasure_comm G F D] at s10
        try rw [GeoLib.Builtins.angMeasure_comm G F D] at p1
        try rw [GeoLib.Builtins.angMeasure_comm G F D] at p2
        try rw [GeoLib.Builtins.angMeasure_comm G F D]
        linear_combination (-2 : ℝ) * s10 + (1 : ℝ) * p1 + (-1 : ℝ) * p2
      exact p3
    · have c2 := h_em
      have n1 : (GeoLib.ccw D G F) := (GeoLib.Statements.ccw_flip D F G c2 s9)
      have n2 : ((EuclidGeom.arcMeasure W G F) = ((EuclidGeom.angMeasure G D F) * (2 : ℝ))) := (proof_inscribed_angle_half_arc D G F O W s7 (GeoLib.Builtins.perp_line_ne_right h5) h1 h2 h4 h3 n1)
      have n3 : ((EuclidGeom.arcMeasure W D G) = ((EuclidGeom.angMeasure D F G) * (2 : ℝ))) := (proof_inscribed_angle_half_arc F D G O W (Ne.symm (GeoLib.Builtins.perp_line_ne_right h5)) s8 h1 h3 h2 h4 (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle n1)))
      have n5 : (((EuclidGeom.arcMeasure W F G) + (EuclidGeom.arcMeasure W G F)) = (360 : ℝ)) := (GeoLib.Statements.arc_complement F G W h3 h4 s8)
      have n6 : (((EuclidGeom.arcMeasure W D G) + (EuclidGeom.arcMeasure W G D)) = (360 : ℝ)) := (GeoLib.Statements.arc_complement D G W h2 h4 s7)
      have n7 : ((EuclidGeom.arcMeasure W F G) = (EuclidGeom.arcMeasure W G D)) := by
        have s10 := GeoLib.Builtins.eqangle_eq s10
        try rw [GeoLib.Builtins.angMeasure_comm G D F] at s10
        try rw [GeoLib.Builtins.angMeasure_comm G D F] at n2
        try rw [GeoLib.Builtins.angMeasure_comm G D F] at n3
        try rw [GeoLib.Builtins.angMeasure_comm G D F] at n5
        try rw [GeoLib.Builtins.angMeasure_comm G D F] at n6
        try rw [GeoLib.Builtins.angMeasure_comm G D F]
        linear_combination (2 : ℝ) * s10 + (-1 : ℝ) * n2 + (1 : ℝ) * n3 + (1 : ℝ) * n5 + (-1 : ℝ) * n6
      exact n7

theorem proof_equidistant_pair_midpoint_collinear {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (O : Pt) (P : Pt) (M : Pt)
    (h1 : (GeoLib.cong A O B O))
    (h2 : (GeoLib.cong A P B P))
    (h3 : (GeoLib.midp M A B))
    (h4 : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)))
    : (GeoLib.coll O P M) := by
    obtain ⟨L, h_L⟩ := GeoLib.Builtins.exists_perp_bisector A B (GeoLib.Builtins.gt_segLen_zero_ne h4)
    have s1 : (GeoLib.onLine O L) := (proof_equidistant_perp_bisector O M A B L h1 h3 h_L h4)
    have s2 : (GeoLib.onLine P L) := (proof_equidistant_perp_bisector P M A B L h2 h3 h_L h4)
    have s3 : (GeoLib.onLine M L) := (GeoLib.Statements.perp_bisector_def L A B M h_L h3)
    by_cases h_em : (GeoLib.same_point O P)
    · have c1 := h_em
      have t1 : (GeoLib.coll M O P) := (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Statements.same_point_collinear O P M c1)))
      exact (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 t1))
    · have c2 := h_em
      have t2 : (GeoLib.coll M O P) := (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Statements.line_membership_collinear L O P M s1 s2 s3 c2)))
      exact (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 t2))

theorem proof_equidistant_three_points_unique {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (O : Pt) (P : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.cong A O B O))
    (h3 : (GeoLib.cong A O C O))
    (h4 : (GeoLib.cong A P B P))
    (h5 : (GeoLib.cong A P C P))
    : (GeoLib.same_point O P) := by
    by_cases h_em : (GeoLib.same_point O P)
    · have c1 := h_em
      exact c1
    · have c2 := h_em
      have d1 : (GeoLib.gt (EuclidGeom.segLen O P) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length O P c2)
      have s1 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf O P)) := (GeoLib.Builtins.perp_symm (proof_equidistant_pair_perp O P A B (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs h2)) (GeoLib.Builtins.cong_swap_rhs h4) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h1)) (GeoLib.Builtins.ne_gt_segLen_zero c2)))
      have s2 : (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf O P)) := (GeoLib.Builtins.perp_symm (proof_equidistant_pair_perp O P A C (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs h3)) (GeoLib.Builtins.cong_swap_rhs h5) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 h1)) (GeoLib.Builtins.ne_gt_segLen_zero c2)))
      have s3 : (GeoLib.coll A B C) := (GeoLib.Statements.perpendicular_unique A B C (EuclidGeom.lineOf O P) s1 s2)
      exact False.elim (h1 s3)

theorem proof_circle_unique_by_three_points {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.onCircle A W1))
    (h3 : (GeoLib.onCircle B W1))
    (h4 : (GeoLib.onCircle C W1))
    (h5 : (GeoLib.onCircle A W2))
    (h6 : (GeoLib.onCircle B W2))
    (h7 : (GeoLib.onCircle C W2))
    : (GeoLib.sameCircle W1 W2) := by
    obtain ⟨O1, h_ctr_W1⟩ := GeoLib.Builtins.exists_circle_centre W1
    obtain ⟨O2, h_ctr_W2⟩ := GeoLib.Builtins.exists_circle_centre W2
    have s1 : (GeoLib.cong A O1 B O1) := (GeoLib.Statements.circle_radius_cong A B O1 W1 h2 h3 h_ctr_W1)
    have s2 : (GeoLib.cong A O1 C O1) := (GeoLib.Statements.circle_radius_cong A C O1 W1 h2 h4 h_ctr_W1)
    have s3 : (GeoLib.cong A O2 B O2) := (GeoLib.Statements.circle_radius_cong A B O2 W2 h5 h6 h_ctr_W2)
    have s4 : (GeoLib.cong A O2 C O2) := (GeoLib.Statements.circle_radius_cong A C O2 W2 h5 h7 h_ctr_W2)
    have s5 : (GeoLib.same_point O1 O2) := (proof_equidistant_three_points_unique A B C O1 O2 h1 s1 s2 s3 s4)
    have s6 : (GeoLib.isCentre O1 W2) := by
      have h_sub := h_ctr_W2
      have h_eq_ := s5
      unfold GeoLib.same_point at h_eq_
      first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
    have s7 : (GeoLib.sameCircle W1 W2) := (GeoLib.Statements.sameCircle_from_common_center_point O1 A W1 W2 h_ctr_W1 s6 h2 h5)
    exact s7

theorem proof_isosceles_bisector_perp_base {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.cong A B A C))
    (h2 : (GeoLib.ncoll A B C))
    (h3 : (GeoLib.eqangle B A D C A D))
    : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B C)) := by
    obtain ⟨M, h_M⟩ := GeoLib.Builtins.exists_midpoint B C
    have s1 : (GeoLib.eqangle B A M C A M) := (proof_isosceles_median_bisects_apex A B C M (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 h2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M))))) h1 h2 h_M)
    have s2 : (GeoLib.coll A D M) := (GeoLib.Statements.angle_bisector_ray_unique B A C D M h3 s1 (GeoLib.Builtins.ncoll_swap_12 h2))
    have s3 : (GeoLib.perp (EuclidGeom.lineOf A M) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.perp_line_comm_left (proof_equidistant_perp_bisector_judgment A M B C (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs h1)) h_M (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 h2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M))))))) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h2))))
    have s4 : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B C)) := (GeoLib.Statements.perp_line_extend A M D C B (GeoLib.Builtins.eqangle_ne_23 h3) s3 (GeoLib.Builtins.coll_swap_23 s2))
    exact s4

theorem proof_kite_diagonals_perpendicular {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (M : Pt)
    (hwfd1 : (B ≠ M))
    (h1 : (GeoLib.cong A B A D))
    (h2 : (GeoLib.cong B C C D))
    (h3 : (GeoLib.coll B M D))
    (h4 : (GeoLib.coll A M C))
    (h5 : (¬ (GeoLib.same_point A C)))
    (h6 : (GeoLib.gt (EuclidGeom.segLen B D) (0 : ℝ)))
    (h7 : (GeoLib.gt (EuclidGeom.segLen A M) (0 : ℝ)))
    : ((EuclidGeom.angMeasure A M B) = (90 : ℝ)) := by
    have s1 : (GeoLib.gt (EuclidGeom.segLen A C) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A C h5)
    have s2 : (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B D)) := (proof_equidistant_pair_perp A C B D h1 h2 h6 (GeoLib.Builtins.ne_gt_segLen_zero h5))
    have s3 : (GeoLib.perp (EuclidGeom.lineOf A M) (EuclidGeom.lineOf B D)) := (GeoLib.Statements.perp_line_extend A C M D B (GeoLib.Builtins.gt_segLen_zero_ne h7) s2 (GeoLib.Builtins.coll_swap_23 h4))
    have s4 : ((EuclidGeom.angMeasure A M B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 A M B D (Ne.symm hwfd1) (GeoLib.Builtins.perp_line_comm_left s3) h3)
    exact s4

theorem proof_kite_opposite_angle_equal {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.cong A B A D))
    (h2 : (GeoLib.cong B C C D))
    (h3 : (GeoLib.ncoll A B C))
    (h4 : (GeoLib.ncoll A D C))
    (h5 : (¬ (GeoLib.parallelogram A B C D)))
    : (GeoLib.eqangle A B C A D C) := by
    have p1 : (GeoLib.cong B C C D) := by
      unfold GeoLib.cong at ⊢ h2
      linear_combination (1 : ℝ) * h2
    have s1 : (GeoLib.cong A C A C) := GeoLib.Builtins.segment_reflexive A C
    have s2 : (GeoLib.congtri A B C A D C) := (proof_congruent_triangle_judgment_sss A B C A D C h3 h1 (GeoLib.Builtins.cong_swap_rhs h2) s1)
    have s3 : (GeoLib.eqangle A B C A D C) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 B A C D A C (Ne.symm (GeoLib.Builtins.ncoll_ne_12 h3)) (GeoLib.Builtins.ncoll_ne_23 h3) (Ne.symm (GeoLib.Builtins.ncoll_ne_12 h4)) (GeoLib.Builtins.ncoll_ne_23 h4) (GeoLib.Builtins.congtri_swap_12 s2))
    exact s3

theorem proof_perpendicular_chord_bisector_converse {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O : Pt) (W : EuclidGeom.Circle Pt) (L : EuclidGeom.Line Pt) (R : Pt) (T : Pt) (M : Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle R W))
    (h3 : (GeoLib.onCircle T W))
    (h4 : (GeoLib.isPerpBisector L R T))
    (h5 : (GeoLib.midp M R T))
    (h6 : (GeoLib.gt (EuclidGeom.segLen R T) (0 : ℝ)))
    : (GeoLib.onLine O L) := by
    by_cases h_em : (GeoLib.same_point M O)
    · have c1 := h_em
      have s1 : (GeoLib.onLine M L) := (GeoLib.Statements.perp_bisector_def L R T M h4 h5)
      have s2 : (GeoLib.onLine O L) := by
        have h_sub := s1
        have h_eq_ := c1
        unfold GeoLib.same_point at h_eq_
        first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
      exact s2
    · have c2 := h_em
      have p1 : (GeoLib.cong O R O T) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Statements.circle_radius_cong R T O W h2 h3 h1)))
      have s3 : (GeoLib.gt (EuclidGeom.segLen M O) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length M O c2)
      have p2 : (GeoLib.perp (EuclidGeom.lineOf M O) (EuclidGeom.lineOf R T)) := (proof_equidistant_perp_bisector_judgment O M R T (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs p1)) h5 (GeoLib.Builtins.ne_gt_segLen_zero c2) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.isPerpBisector_ne h4)))
      have p3 : (GeoLib.onLine O L) := (proof_perp_bisector_unique O M R T L h4 h5 p2)
      exact p3

theorem proof_rectangle_diagonals_judgment {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.parallelogram A B C D))
    (h2 : (GeoLib.cong A C B D))
    : (GeoLib.rectangle A B C D) := by
    have p0 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) := (GeoLib.Statements.parallelogram_def_c1 A B C D (GeoLib.Builtins.quad_ne_12_parallelogram h1) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle h1))) h1)
    have p1 : (GeoLib.para_strict (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Statements.parallelogram_def_c1 A D C B (GeoLib.Builtins.quad_ne_12_parallelogram (GeoLib.Builtins.parallelogram_rev h1)) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (GeoLib.Builtins.parallelogram_rev h1)))
    have p2 : (GeoLib.cong A D B C) := (GeoLib.Builtins.cong_swap_rhs ((proof_parallelogram_property_opposite_cong A D C B (GeoLib.Builtins.parallelogram_rev h1))).1)
    have n1 : (GeoLib.ncoll A B C) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear B C A D (GeoLib.Builtins.para_strict_symm p1))).1))
    have n2 : (GeoLib.ncoll A B D) := (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear A D B C p1)).1)
    have c0 : (GeoLib.cong A B A B) := GeoLib.Builtins.segment_reflexive A B
    have c1 : (GeoLib.congtri A B C B A D) := (proof_congruent_triangle_judgment_sss A B C B A D (GeoLib.Builtins.parallelogram_ncoll_123 h1) (GeoLib.Builtins.cong_swap_rhs c0) (GeoLib.Builtins.cong_symm p2) h2)
    have a1 : (GeoLib.eqangle A B C B A D) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 B A C A B D (Ne.symm (GeoLib.Builtins.quad_ne_12_parallelogram h1)) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1)) (GeoLib.Builtins.quad_ne_12_parallelogram h1) (GeoLib.Builtins.quad_ne_12_parallelogram (GeoLib.Builtins.parallelogram_rev h1)) (GeoLib.Builtins.congtri_swap_12 c1))
    have q1 : (GeoLib.sameSide C D (EuclidGeom.lineOf A B)) := (GeoLib.Statements.para_strict_same_side A B C D p0)
    have q2 : (GeoLib.same_side_interior A B C B A D (EuclidGeom.lineOf A B)) := (GeoLib.Builtins.same_side_interior_line_comm (GeoLib.Builtins.same_side_interior_swap_2 (GeoLib.Builtins.same_side_interior_swap_1 (GeoLib.Statements.same_side_interior_from_position C B A D A B (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (Ne.symm (GeoLib.Builtins.quad_ne_12_parallelogram (GeoLib.Builtins.parallelogram_rev h1))) (GeoLib.Builtins.coll_refl_23 B A) (GeoLib.Builtins.coll_refl_13 B A) (GeoLib.Builtins.sameSide_line_comm q1) (GeoLib.Builtins.not_between_self A B) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.quad_ne_12_parallelogram h1))) (GeoLib.Builtins.not_between_self B A) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.quad_ne_12_parallelogram h1))))))
    have a2 : (((EuclidGeom.angMeasure C B A) + (EuclidGeom.angMeasure D A B)) = (180 : ℝ)) := (proof_parallel_property_same_side_interior C B A D A B (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm p1))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 h1)) (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle h1))) (GeoLib.Builtins.same_side_interior_line_comm (GeoLib.Builtins.same_side_interior_swap_2 (GeoLib.Builtins.same_side_interior_swap_1 q2))))
    have a3 : ((EuclidGeom.angMeasure A B C) = (90 : ℝ)) := by
      have a1 := GeoLib.Builtins.eqangle_eq a1
      try rw [GeoLib.Builtins.angMeasure_comm C B A] at a1
      try rw [GeoLib.Builtins.angMeasure_comm C B A] at a2
      try rw [GeoLib.Builtins.angMeasure_comm C B A]
      try rw [GeoLib.Builtins.angMeasure_comm D A B] at a1
      try rw [GeoLib.Builtins.angMeasure_comm D A B] at a2
      try rw [GeoLib.Builtins.angMeasure_comm D A B]
      linear_combination ((1 : ℝ) / (2 : ℝ)) * a1 + ((1 : ℝ) / (2 : ℝ)) * a2
    have s1 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left (GeoLib.Statements.perpendicular_judgment_angle A B C B (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) a3 (GeoLib.Builtins.coll_refl_23 C B))))
    have s2 : (GeoLib.rectangle A B C D) := GeoLib.Builtins.rectangle_def_intro_builtin h1 s1
    exact s2

theorem proof_rhombus_diagonal_bisects_angles {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (A ≠ C))
    (hwfd3 : (A ≠ D))
    (hwfd4 : (B ≠ D))
    (hwfd5 : (C ≠ D))
    (h1 : (GeoLib.parallelogram A B C D))
    (h2 : (GeoLib.cong A B B C))
    : ((GeoLib.eqangle B A C C A D) ∧ (GeoLib.eqangle A C B A C D) ∧ (GeoLib.eqangle A B D C B D) ∧ (GeoLib.eqangle A D B B D C)) := by
    have q1 : (GeoLib.cong A B C D) := ((proof_parallelogram_property_opposite_cong A B C D h1)).1
    have q2 : (GeoLib.cong A D B C) := (GeoLib.Builtins.cong_swap_rhs ((proof_parallelogram_property_opposite_cong A D C B (GeoLib.Builtins.parallelogram_rev h1))).1)
    have p1 : (GeoLib.cong A B A D) := by
      unfold GeoLib.cong at ⊢ h2 q2
      linear_combination (1 : ℝ) * h2 + (-1 : ℝ) * q2
    have p2 : (GeoLib.cong B C C D) := by
      unfold GeoLib.cong at ⊢ h2 q1
      linear_combination (-1 : ℝ) * h2 + (1 : ℝ) * q1
    have p3 : (GeoLib.cong A C A C) := GeoLib.Builtins.segment_reflexive A C
    have t1 : (GeoLib.congtri A B C A D C) := (proof_congruent_triangle_judgment_sss A B C A D C (GeoLib.Builtins.parallelogram_ncoll_123 h1) p1 (GeoLib.Builtins.cong_swap_rhs p2) p3)
    have a1 : (GeoLib.eqangle B A C C A D) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 A B C A D C hwfd1 hwfd2 hwfd3 hwfd2 t1))
    have a2 : (GeoLib.eqangle A C B A C D) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 C A B C A D (Ne.symm hwfd2) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1))) (Ne.symm hwfd2) hwfd5 (GeoLib.Builtins.congtri_swap_12 (GeoLib.Builtins.congtri_swap_23 t1)))
    have p4 : (GeoLib.cong A B B C) := by
      unfold GeoLib.cong at ⊢ h2
      linear_combination (1 : ℝ) * h2
    have p5 : (GeoLib.cong A D C D) := by
      unfold GeoLib.cong at ⊢ p2 q2
      linear_combination (1 : ℝ) * p2 + (1 : ℝ) * q2
    have p6 : (GeoLib.cong B D B D) := GeoLib.Builtins.segment_reflexive B D
    have t2 : (GeoLib.congtri A B D C B D) := (proof_congruent_triangle_judgment_sss A B D C B D (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle h1)))) (GeoLib.Builtins.cong_swap_rhs h2) p6 p5)
    have a3 : (GeoLib.eqangle A B D C B D) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 B A D B C D (Ne.symm hwfd1) hwfd4 (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1)) hwfd4 (GeoLib.Builtins.congtri_swap_12 t2))
    have a4 : (GeoLib.eqangle A D B B D C) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 D A B D C B (Ne.symm hwfd3) (Ne.symm hwfd4) (Ne.symm hwfd5) (Ne.symm hwfd4) (GeoLib.Builtins.congtri_swap_12 (GeoLib.Builtins.congtri_swap_23 t2))))
    exact ⟨a1, a2, a3, a4⟩

theorem proof_rhombus_diagonals_perpendicular {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (M : Pt)
    (hwfd1 : (A ≠ M))
    (hwfd2 : (B ≠ M))
    (h1 : (GeoLib.parallelogram A B C D))
    (h2 : (GeoLib.cong A B B C))
    (h3 : (GeoLib.coll A M C))
    (h4 : (GeoLib.coll B M D))
    : ((EuclidGeom.angMeasure A M B) = (90 : ℝ)) := by
    have s1 : (GeoLib.midp M A C) := ((proof_parallelogram_property_diagonal_bisect A B C D M h1 h3 h4)).1
    have s2 : (GeoLib.cong A M C M) := ((GeoLib.Statements.midpoint_def M A C s1)).1
    have s3 : (GeoLib.cong B M B M) := GeoLib.Builtins.segment_reflexive B M
    have s4 : (GeoLib.congtri A B M C B M) := (proof_congruent_triangle_judgment_sss A B M C B M (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 h1)) (GeoLib.Builtins.midp_between_of_ne s1 (GeoLib.Builtins.quad_ne_13_parallelogram h1)))) (GeoLib.Builtins.cong_swap_rhs h2) s3 s2)
    have s5 : (GeoLib.eqangle A M B B M C) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 M A B M C B (Ne.symm hwfd1) (Ne.symm hwfd2) (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle h1))) h4)) (Ne.symm hwfd2) (GeoLib.Builtins.congtri_swap_12 (GeoLib.Builtins.congtri_swap_23 s4))))
    have s6 : (((EuclidGeom.angMeasure A M B) + (EuclidGeom.angMeasure B M C)) = (180 : ℝ)) := (GeoLib.Statements.straight_angle A M C B (GeoLib.Builtins.midp_between_of_ne s1 (GeoLib.Builtins.quad_ne_13_parallelogram h1)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.congtri_ncoll_left s4)))
    have s7 : ((EuclidGeom.angMeasure A M B) = (90 : ℝ)) := by
      have s5 := GeoLib.Builtins.eqangle_eq s5
      linear_combination ((1 : ℝ) / (2 : ℝ)) * s5 + ((1 : ℝ) / (2 : ℝ)) * s6
    exact s7

theorem proof_same_side_equal_angle_circle_unique {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.onCircle A W1))
    (h2 : (GeoLib.onCircle B W1))
    (h3 : (GeoLib.onCircle C W1))
    (h4 : (GeoLib.onCircle A W2))
    (h5 : (GeoLib.onCircle B W2))
    (h6 : (GeoLib.onCircle D W2))
    (h7 : (GeoLib.sameSide C D (EuclidGeom.lineOf A B)))
    (h8 : (GeoLib.eqangle A C B A D B))
    : (GeoLib.sameCircle W1 W2) := by
    obtain ⟨M, h_M⟩ := GeoLib.Builtins.exists_midpoint A B
    have s0 : (GeoLib.between A M B) := (GeoLib.Statements.midpoint_between M A B h_M (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 ((GeoLib.Statements.same_side_noncollinear A B C D h7).1))))
    have s1 : (GeoLib.inCircle M W2) := (GeoLib.Statements.chord_between_incircle W2 A B M h4 h5 (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_12 ((GeoLib.Statements.same_side_noncollinear A B C D h7).1))))
    obtain ⟨E, h_E_1, h_E_2⟩ := GeoLib.Builtins.exists_intersection_ray_circle M C W2 s1 (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A B C D h7).1)))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M))))))
    have s2 : (¬ (GeoLib.same_point E M)) := (Ne.symm (GeoLib.Statements.circle_interior_boundary_distinct W2 M E s1 h_E_2))
    have s3 : (GeoLib.gt (EuclidGeom.segLen E M) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length E M s2)
    have s4 : (GeoLib.coll C E M) := (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 ((GeoLib.Statements.onRay_collinear_forward M C E h_E_1)).1))
    have s5 : (¬ (GeoLib.between C M E)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.onRay_collinear_forward M C E h_E_1)).2)
    have s6 : (GeoLib.sameSide C E (EuclidGeom.lineOf A M)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.out_same_side M A C E (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward M C E h_E_1).1)))) (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_E_1)) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm s2)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear A B C D h7).1))) (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_12 ((GeoLib.Statements.same_side_noncollinear A B C D h7).1)))))))))
    have s7 : (GeoLib.sameSide C E (EuclidGeom.lineOf A B)) := (GeoLib.Statements.same_side_line_extend C E A M B s6 (GeoLib.Builtins.midp_coll h_M) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 ((GeoLib.Statements.same_side_noncollinear A B C D h7).1))))
    have s8 : (GeoLib.sameSide D E (EuclidGeom.lineOf A B)) := (GeoLib.Statements.same_side_transitive C D E (EuclidGeom.lineOf A B) h7 s7)
    have s9 : (GeoLib.eqangle A D B A E B) := (proof_inscribed_angle_same_arc A B D E W2 (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear A B C D h7).2)) (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear A M C E s6).1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 ((GeoLib.Statements.onRay_collinear_forward M C E h_E_1).1)))) (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.same_side_noncollinear A B C D h7).2)) (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A M C E s6).2)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M))))) h4 h5 h6 h_E_2 s8)
    have s10 : (GeoLib.eqangle A C B A E B) := by
      refine ⟨(GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear A B C D h7).1)), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.same_side_noncollinear A B C D h7).1))), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear A M C E s6).1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 ((GeoLib.Statements.onRay_collinear_forward M C E h_E_1).1)))), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A M C E s6).2)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M)))), ?_⟩
      have h8 := GeoLib.Builtins.eqangle_eq h8
      have s9 := GeoLib.Builtins.eqangle_eq s9
      linear_combination (1 : ℝ) * h8 + (1 : ℝ) * s9
    have s11 : (GeoLib.same_point C E) := (proof_median_ray_equal_angle_unique A B C E M h_M (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward M C E h_E_1).1)))) s7 s10)
    have s12 : (GeoLib.onCircle C W2) := by
      have h_sub := h_E_2
      have h_eq_ := s11
      unfold GeoLib.same_point at h_eq_
      first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
    have s13 : (GeoLib.sameCircle W1 W2) := (proof_circle_unique_by_three_points C A B W1 W2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear A B C D h7).1))) h3 h1 h2 s12 h4 h5)
    exact s13

theorem proof_inscribed_angle_converse {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (Q : Pt) (S : Pt) (X : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.onCircle P W))
    (h2 : (GeoLib.onCircle Q W))
    (h3 : (GeoLib.onCircle S W))
    (h4 : (GeoLib.sameSide X S (EuclidGeom.lineOf P Q)))
    (h5 : (GeoLib.eqangle P X Q P S Q))
    : (GeoLib.onCircle X W) := by
    have n1 : (GeoLib.ncoll P Q X) := ((GeoLib.Statements.same_side_noncollinear P Q X S h4)).1
    obtain ⟨M1, h_M1⟩ := GeoLib.Builtins.exists_midpoint P Q
    obtain ⟨M2, h_M2⟩ := GeoLib.Builtins.exists_midpoint Q X
    obtain ⟨k1, h_k1⟩ := GeoLib.Builtins.exists_perp_bisector P Q (GeoLib.Builtins.ncoll_ne_12 ((GeoLib.Statements.same_side_noncollinear P Q X S h4).1))
    obtain ⟨k2, h_k2⟩ := GeoLib.Builtins.exists_perp_bisector Q X (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.same_side_noncollinear P Q X S h4).1))
    obtain ⟨N1, h_N1_1, h_N1_2⟩ := GeoLib.Builtins.exists_point_on_line_ne k1 M1 (GeoLib.Builtins.validLine_of_isPerpBisector h_k1)
    obtain ⟨N2, h_N2_1, h_N2_2⟩ := GeoLib.Builtins.exists_point_on_line_ne k2 M2 (GeoLib.Builtins.validLine_of_isPerpBisector h_k2)
    have m1 : (GeoLib.onLine M1 k1) := (GeoLib.Statements.perp_bisector_def k1 P Q M1 h_k1 h_M1)
    have m2 : (GeoLib.onLine M2 k2) := (GeoLib.Statements.perp_bisector_def k2 Q X M2 h_k2 h_M2)
    have t1 : (GeoLib.perp (EuclidGeom.lineOf M1 N1) (EuclidGeom.lineOf P Q)) := (GeoLib.Statements.perp_bisector_property k1 P Q M1 N1 (GeoLib.Builtins.ncoll_ne_12 ((GeoLib.Statements.same_side_noncollinear P Q X S h4).1)) (Ne.symm h_N1_2) h_k1 h_M1 h_N1_1)
    have t2 : (GeoLib.perp (EuclidGeom.lineOf M2 N2) (EuclidGeom.lineOf Q X)) := (GeoLib.Statements.perp_bisector_property k2 Q X M2 N2 (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.same_side_noncollinear P Q X S h4).1)) (Ne.symm h_N2_2) h_k2 h_M2 h_N2_1)
    have t3 : (¬ (GeoLib.para_strict (EuclidGeom.lineOf M1 N1) (EuclidGeom.lineOf M2 N2))) := (proof_perps_to_two_sides_not_parallel P Q X M1 N1 M2 N2 t1 t2 ((GeoLib.Statements.same_side_noncollinear P Q X S h4).1))
    obtain ⟨O, h_O_1, h_O_2⟩ := GeoLib.Builtins.exists_intersection_lines (EuclidGeom.lineOf N1 M1) (EuclidGeom.lineOf N2 M2) (GeoLib.Builtins.validLine_lineOf h_N1_2) (GeoLib.Builtins.validLine_lineOf h_N2_2) (GeoLib.Builtins.not_para_of_perps_ncoll (GeoLib.Builtins.perp_line_comm_left t1) (GeoLib.Builtins.perp_line_comm_left t2) ((GeoLib.Statements.same_side_noncollinear P Q X S h4).1))
    have o1 : (GeoLib.onLine O k1) := (GeoLib.Statements.line_membership_from_collinear k1 M1 N1 O m1 h_N1_1 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_O_1)) (Ne.symm h_N1_2))
    have o2 : (GeoLib.onLine O k2) := (GeoLib.Statements.line_membership_from_collinear k2 M2 N2 O m2 h_N2_1 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_O_2)) (Ne.symm h_N2_2))
    have o3 : (GeoLib.cong O P O Q) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (proof_perp_bisector_equidistant O M1 P Q k1 h_k1 o1 h_M1)))
    have o4 : (GeoLib.cong O Q O X) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (proof_perp_bisector_equidistant O M2 Q X k2 h_k2 o2 h_M2)))
    have o5 : (GeoLib.cong O P O X) := by
      unfold GeoLib.cong at ⊢ o3 o4
      linear_combination (1 : ℝ) * o3 + (1 : ℝ) * o4
    have d1 : (¬ (GeoLib.same_point P Q)) := ((GeoLib.Statements.ncoll_distinct P Q X ((GeoLib.Statements.same_side_noncollinear P Q X S h4).1))).1
    have d2 : (¬ (GeoLib.same_point O P)) := (proof_equidistant_point_distinct O P Q (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs o3)) (GeoLib.Builtins.ncoll_ne_12 ((GeoLib.Statements.same_side_noncollinear P Q X S h4).1)))
    obtain ⟨V, h_V_1, h_V_2⟩ := GeoLib.Builtins.exists_circle_center_point O P d2
    have v1 : (GeoLib.onCircle Q V) := (GeoLib.Statements.circle_radius_onCircle O P Q V h_V_1 h_V_2 (GeoLib.Builtins.cong_swap_lhs o3))
    have v2 : (GeoLib.onCircle X V) := (GeoLib.Statements.circle_radius_onCircle O P X V h_V_1 h_V_2 (GeoLib.Builtins.cong_swap_lhs o5))
    have s1 : (GeoLib.sameCircle V W) := (proof_same_side_equal_angle_circle_unique P Q X S V W h_V_2 v1 v2 h1 h2 h3 h4 h5)
    have s2 : (GeoLib.onCircle X W) := (GeoLib.Statements.sameCircle_onCircle_transfer V W X s1 v2)
    exact s2

theorem proof_triangle_sides_not_parallel {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    : (¬ (GeoLib.para (EuclidGeom.lineOf A B) (EuclidGeom.lineOf A C))) := by
    obtain ⟨X, h_X_1, h_X_2⟩ := GeoLib.Builtins.exists_foot C A B (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h1))
    by_cases h_em : (GeoLib.para (EuclidGeom.lineOf A B) (EuclidGeom.lineOf A C))
    · have c1 := h_em
      have a1 : (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf C X)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_parallel_transfer A B A C C X c1 h_X_2))
      have a2 : (GeoLib.coll A B C) := (GeoLib.Statements.perpendicular_unique A B C (EuclidGeom.lineOf C X) (GeoLib.Builtins.perp_symm h_X_2) a1)
      exact False.elim (h1 a2)
    · have c2 := h_em
      exact c2

theorem proof_trig_special_45 {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : ((EuclidGeom.angMeasure A B C) = (90 : ℝ)))
    (h2 : ((EuclidGeom.angMeasure B A C) = (45 : ℝ)))
    : ((GeoLib.sinDeg (EuclidGeom.angMeasure B A C)) = (GeoLib.cosDeg (EuclidGeom.angMeasure B A C))) := by
    have n0a : (GeoLib.gt (EuclidGeom.angMeasure A B C) (0 : ℝ)) := by
      have h_diff : ((EuclidGeom.angMeasure A B C) - (0 : ℝ)) = (90 : ℝ) := by
        linear_combination (1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have n0b : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure A B C)) := by
      have h_diff : ((180 : ℝ) - (EuclidGeom.angMeasure A B C)) = (90 : ℝ) := by
        linear_combination (-1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have n0 : (GeoLib.ncoll A B C) := (GeoLib.Statements.angle_range_noncollinear A B C n0a n0b)
    have n1 : (¬ (GeoLib.same_point A C)) := ((GeoLib.Statements.ncoll_distinct A C B (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll h1)))).1
    have n2 : (GeoLib.gt (EuclidGeom.segLen A C) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A C (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1)))
    have n3 : (¬ ((EuclidGeom.segLen A C) = (0 : ℝ))) := by
      have h_diff : ((EuclidGeom.segLen A C) - (0 : ℝ)) = ((EuclidGeom.segLen A C) - (0 : ℝ)) := by
        first | done | linear_combination
      have h_gt_ := GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos n2)
      exact sub_ne_zero.mp (GeoLib.Builtins.ne_zero_of_gt_zero (GeoLib.Builtins.gt_sub_pos h_gt_))
    have c1_s0 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left (GeoLib.Statements.perpendicular_judgment_angle A B C B (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1))) h1 (GeoLib.Builtins.coll_refl_23 C B))))
    have c1_s1 : (((GeoLib.cosDeg (EuclidGeom.angMeasure B A C)) * (EuclidGeom.segLen A C)) = (EuclidGeom.segLen A B)) := (GeoLib.Statements.trig_right_triangle_def_c1 A B C (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1)) c1_s0)
    have c1_s2 : (((EuclidGeom.segLen A C) * (GeoLib.sinDeg (EuclidGeom.angMeasure B A C))) = (EuclidGeom.segLen B C)) := (GeoLib.Statements.trig_right_triangle_def_c2 A B C (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1)) c1_s0)
    have c1_s3 : ((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C A)) + (EuclidGeom.angMeasure C A B)) = (180 : ℝ)) := (proof_triangle_angle_sum A B C (GeoLib.Builtins.right_angle_ncoll h1))
    have c1_s4 : ((EuclidGeom.angMeasure B C A) = (45 : ℝ)) := by
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h1
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h2
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at c1_s3
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h1
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h2
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at c1_s3
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      linear_combination (-1 : ℝ) * h1 + (-1 : ℝ) * h2 + (1 : ℝ) * c1_s3
    have c1_s5 : (GeoLib.eqangle A C B B A C) := by
      refine ⟨(GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1)), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1))), (Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.right_angle_ncoll h1))), (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1)), ?_⟩
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h2
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at c1_s4
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      linear_combination (-1 : ℝ) * h2 + (1 : ℝ) * c1_s4
    have c1_s6 : (GeoLib.cong A B B C) := (GeoLib.Builtins.cong_swap_lhs (proof_isosceles_triangle_judgment_angle_equal B A C (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_symm c1_s5)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))))
    have c1_s7 : ((GeoLib.sinDeg (EuclidGeom.angMeasure B A C)) = (GeoLib.cosDeg (EuclidGeom.angMeasure B A C))) := by
      apply mul_left_cancel₀ n3
      unfold GeoLib.cong at c1_s6
      linear_combination (-1 : ℝ) * c1_s1 + (1 : ℝ) * c1_s2 + (-1 : ℝ) * c1_s6
    exact c1_s7

theorem proof_cyclic_quadrilateral_opposite_supplementary {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (W : EuclidGeom.Circle Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (A ≠ D))
    (hwfd3 : (B ≠ C))
    (hwfd4 : (C ≠ D))
    (h1 : (GeoLib.onCircle A W))
    (h2 : (GeoLib.onCircle B W))
    (h3 : (GeoLib.onCircle C W))
    (h4 : (GeoLib.onCircle D W))
    (h5 : (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))))
    : (((EuclidGeom.angMeasure B C D) + (EuclidGeom.angMeasure D A B)) = (180 : ℝ)) := by
    obtain ⟨O, h_ctr_W⟩ := GeoLib.Builtins.exists_circle_centre W
    by_cases h_em : (GeoLib.ccw A B C)
    · have c1 := h_em
      have o1 : (GeoLib.ccw A B D) := (GeoLib.Statements.cyclic_quad_orientation_positive A B C D W h1 h2 h3 h4 h5 c1)
      have o2 : (GeoLib.ccw B C D) := (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle (GeoLib.Statements.cyclic_quad_orientation_positive_other A B C D W h1 h2 h3 h4 h5 c1)))
      have p1 : ((EuclidGeom.arcMeasure W B D) = ((EuclidGeom.angMeasure D A B) * (2 : ℝ))) := by
        have h_raw := (proof_inscribed_angle_half_arc A B D O W hwfd1 hwfd2 h_ctr_W h1 h2 h4 o1)
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at h_raw
        try rw [GeoLib.Builtins.angMeasure_comm D A B]
        linear_combination h_raw
      have p2 : ((EuclidGeom.arcMeasure W D B) = ((EuclidGeom.angMeasure B C D) * (2 : ℝ))) := by
        have h_raw := (proof_inscribed_angle_half_arc C D B O W hwfd4 (Ne.symm hwfd3) h_ctr_W h3 h4 h2 (GeoLib.Builtins.ccw_cycle o2))
        try rw [GeoLib.Builtins.angMeasure_comm D C B] at h_raw
        try rw [GeoLib.Builtins.angMeasure_comm D C B]
        linear_combination h_raw
      have p0 : (GeoLib.ts A C B D) := (GeoLib.Statements.strict_opposite_to_ts A C B D h5 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h5) (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 h5))
      have pz : (¬ (GeoLib.same_point B D)) := (GeoLib.Statements.ts_points_distinct A C B D p0)
      have p3 : (((EuclidGeom.arcMeasure W B D) + (EuclidGeom.arcMeasure W D B)) = (360 : ℝ)) := (GeoLib.Statements.arc_complement B D W h2 h4 (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.ccw_ncoll o1)))
      have p4 : (((EuclidGeom.angMeasure B C D) + (EuclidGeom.angMeasure D A B)) = (180 : ℝ)) := by
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at p1
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at p2
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at p3
        try rw [GeoLib.Builtins.angMeasure_comm D A B]
        linear_combination ((-1 : ℝ) / (2 : ℝ)) * p1 + ((-1 : ℝ) / (2 : ℝ)) * p2 + ((1 : ℝ) / (2 : ℝ)) * p3
      exact p4
    · have c2 := h_em
      have n_o1 : (GeoLib.ccw A D B) := (GeoLib.Statements.cyclic_quad_orientation_negative A B C D W h1 h2 h3 h4 h5 c2)
      have n_o2 : (GeoLib.ccw B D C) := (GeoLib.Builtins.ccw_cycle (GeoLib.Statements.cyclic_quad_orientation_negative_other A B C D W h1 h2 h3 h4 h5 c2))
      have m1 : ((EuclidGeom.arcMeasure W D B) = ((EuclidGeom.angMeasure D A B) * (2 : ℝ))) := (proof_inscribed_angle_half_arc A D B O W hwfd2 hwfd1 h_ctr_W h1 h4 h2 n_o1)
      have m2 : ((EuclidGeom.arcMeasure W B D) = ((EuclidGeom.angMeasure B C D) * (2 : ℝ))) := (proof_inscribed_angle_half_arc C B D O W (Ne.symm hwfd3) hwfd4 h_ctr_W h3 h2 h4 (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle n_o2)))
      have n0 : (GeoLib.ts A C B D) := (GeoLib.Statements.strict_opposite_to_ts A C B D h5 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h5) (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 h5))
      have nz : (¬ (GeoLib.same_point B D)) := (GeoLib.Statements.ts_points_distinct A C B D n0)
      have m3 : (((EuclidGeom.arcMeasure W B D) + (EuclidGeom.arcMeasure W D B)) = (360 : ℝ)) := (GeoLib.Statements.arc_complement B D W h2 h4 (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.ccw_ncoll n_o1))))
      have m4 : (((EuclidGeom.angMeasure B C D) + (EuclidGeom.angMeasure D A B)) = (180 : ℝ)) := by
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at m1
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at m2
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at m3
        try rw [GeoLib.Builtins.angMeasure_comm D A B]
        linear_combination ((-1 : ℝ) / (2 : ℝ)) * m1 + ((-1 : ℝ) / (2 : ℝ)) * m2 + ((1 : ℝ) / (2 : ℝ)) * m3
      exact m4

theorem proof_quadrilateral_angle_sum {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (hwfd1 : (A ≠ B))
    (hwfd2 : (A ≠ D))
    (hwfd3 : (B ≠ C))
    (hwfd4 : (C ≠ D))
    (h1 : (¬ (GeoLib.sameSide_inclusive A C (EuclidGeom.lineOf B D))))
    (h2 : (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))))
    : (((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C D)) + (EuclidGeom.angMeasure C D A)) + (EuclidGeom.angMeasure D A B)) = (360 : ℝ)) := by
    have s1 : ((((EuclidGeom.angMeasure A B D) + (EuclidGeom.angMeasure B D A)) + (EuclidGeom.angMeasure D A B)) = (180 : ℝ)) := (proof_triangle_angle_sum A B D (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h1))
    have s2 : ((((EuclidGeom.angMeasure B C D) + (EuclidGeom.angMeasure C D B)) + (EuclidGeom.angMeasure D B C)) = (180 : ℝ)) := (proof_triangle_angle_sum B C D (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 h1)))
    have u1 : (GeoLib.ts B D A C) := (GeoLib.Statements.strict_opposite_to_ts B D A C h1 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h1) (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 h1))
    have u2 : (GeoLib.ts A C B D) := (GeoLib.Statements.strict_opposite_to_ts A C B D h2 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h2) (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 h2))
    have t1 : (GeoLib.interior D A B C) := (GeoLib.Statements.ts2_interior A B C D u2 u1)
    have q1 : (GeoLib.ts A C B D) := (GeoLib.Statements.ts_points_swap A C D B (GeoLib.Builtins.ts_swap_cd u2))
    have q2 : (GeoLib.ts A C B D) := (GeoLib.Statements.ts_line_swap C A B D (GeoLib.Builtins.ts_swap_ab u2))
    have r1 : (GeoLib.ts B D A C) := (GeoLib.Statements.ts_points_swap B D C A (GeoLib.Builtins.ts_swap_cd u1))
    have r2 : (GeoLib.ts B D A C) := (GeoLib.Statements.ts_line_swap D B A C (GeoLib.Builtins.ts_swap_ab u1))
    have t2 : (GeoLib.interior B A D C) := (GeoLib.Statements.ts2_interior A D C B (GeoLib.Builtins.ts_swap_cd u2) (GeoLib.Builtins.ts_swap_ab u1))
    have s3 : ((EuclidGeom.angMeasure A B C) = ((EuclidGeom.angMeasure A B D) + (EuclidGeom.angMeasure D B C))) := (GeoLib.Statements.angle_sum_split A B C D t1)
    have s4 : ((EuclidGeom.angMeasure C D A) = ((EuclidGeom.angMeasure B D A) + (EuclidGeom.angMeasure C D B))) := by
      have h_raw := (GeoLib.Statements.angle_sum_split C D A B (GeoLib.Builtins.interior_symm t2))
      try rw [GeoLib.Builtins.angMeasure_comm B D A] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm B D A]
      try rw [GeoLib.Builtins.angMeasure_comm C D A] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm C D A]
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm C D B]
      linear_combination h_raw
    have s5 : (((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C D)) + (EuclidGeom.angMeasure C D A)) + (EuclidGeom.angMeasure D A B)) = (360 : ℝ)) := by
      try rw [GeoLib.Builtins.angMeasure_comm B D A] at s1
      try rw [GeoLib.Builtins.angMeasure_comm B D A] at s2
      try rw [GeoLib.Builtins.angMeasure_comm B D A] at s3
      try rw [GeoLib.Builtins.angMeasure_comm B D A] at s4
      try rw [GeoLib.Builtins.angMeasure_comm B D A]
      try rw [GeoLib.Builtins.angMeasure_comm C D A] at s1
      try rw [GeoLib.Builtins.angMeasure_comm C D A] at s2
      try rw [GeoLib.Builtins.angMeasure_comm C D A] at s3
      try rw [GeoLib.Builtins.angMeasure_comm C D A] at s4
      try rw [GeoLib.Builtins.angMeasure_comm C D A]
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at s2
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at s3
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at s4
      try rw [GeoLib.Builtins.angMeasure_comm C D B]
      try rw [GeoLib.Builtins.angMeasure_comm D A B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm D A B] at s2
      try rw [GeoLib.Builtins.angMeasure_comm D A B] at s3
      try rw [GeoLib.Builtins.angMeasure_comm D A B] at s4
      try rw [GeoLib.Builtins.angMeasure_comm D A B]
      try rw [GeoLib.Builtins.angMeasure_comm D B C] at s1
      try rw [GeoLib.Builtins.angMeasure_comm D B C] at s2
      try rw [GeoLib.Builtins.angMeasure_comm D B C] at s3
      try rw [GeoLib.Builtins.angMeasure_comm D B C] at s4
      try rw [GeoLib.Builtins.angMeasure_comm D B C]
      linear_combination (1 : ℝ) * s1 + (1 : ℝ) * s2 + (1 : ℝ) * s3 + (1 : ℝ) * s4
    exact s5

theorem proof_cyclic_quadrilateral_judgment_supplementary {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (O : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle B W))
    (h4 : (GeoLib.onCircle C W))
    (h5 : (((EuclidGeom.angMeasure B C D) + (EuclidGeom.angMeasure D A B)) = (180 : ℝ)))
    (h6 : (GeoLib.convex_quad A B C D))
    : (GeoLib.onCircle D W) := by
    have d1 : (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))) := (GeoLib.Statements.opposite_side_strict B D A C (GeoLib.Builtins.convexQuad_not_sameSide_24_13 h6) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.convexQuad_ncoll_123 h6)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.convexQuad_ncoll_341 h6))))
    have d2 : (¬ (GeoLib.sameSide_inclusive A C (EuclidGeom.lineOf B D))) := (GeoLib.Statements.opposite_side_strict A C B D (GeoLib.Builtins.convexQuad_not_sameSide_13_24 h6) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.convexQuad_ncoll_412 h6))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.convexQuad_ncoll_234 h6)))
    have q1 : (((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C D)) + (EuclidGeom.angMeasure C D A)) + (EuclidGeom.angMeasure D A B)) = (360 : ℝ)) := (proof_quadrilateral_angle_sum A B C D (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.convexQuad_ncoll_123 h6)) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.convexQuad_ncoll_341 h6))) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.convexQuad_ncoll_123 h6)) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.convexQuad_ncoll_234 h6)) d2 d1)
    have q2 : (((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure C D A)) = (180 : ℝ)) := by
      try rw [GeoLib.Builtins.angMeasure_comm C D A] at h5
      try rw [GeoLib.Builtins.angMeasure_comm C D A] at q1
      try rw [GeoLib.Builtins.angMeasure_comm C D A]
      try rw [GeoLib.Builtins.angMeasure_comm D A B] at h5
      try rw [GeoLib.Builtins.angMeasure_comm D A B] at q1
      try rw [GeoLib.Builtins.angMeasure_comm D A B]
      linear_combination (-1 : ℝ) * h5 + (1 : ℝ) * q1
    have z : (¬ (GeoLib.same_point A C)) := ((GeoLib.Statements.ncoll_distinct A C B (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.convexQuad_ncoll_123 h6)))).1
    have z1 : (GeoLib.gt (EuclidGeom.segLen A C) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A C (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.convexQuad_ncoll_123 h6)))
    obtain ⟨M, h_M⟩ := GeoLib.Builtins.exists_midpoint A C
    have m1 : (GeoLib.between A M C) := (GeoLib.Statements.midpoint_between M A C h_M (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.convexQuad_ncoll_123 h6))))
    have m2 : (GeoLib.inCircle M W) := (GeoLib.Statements.chord_between_incircle W A C M h2 h4 (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.convexQuad_ncoll_123 h6))))
    have m3 : (¬ (GeoLib.same_point B M)) := (Ne.symm (GeoLib.Statements.circle_interior_boundary_distinct W M B m2 h3))
    have m4 : (¬ (GeoLib.same_point A M)) := (Ne.symm (GeoLib.Statements.circle_interior_boundary_distinct W M A m2 h2))
    have m5 : (GeoLib.gt (EuclidGeom.segLen A M) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A M (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.convexQuad_ncoll_123 h6)))))
    have m6 : (GeoLib.ncoll A B M) := (proof_collinear_point_off_line B M A A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.convexQuad_ncoll_123 h6)) (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.convexQuad_ncoll_123 h6))))) (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.convexQuad_ncoll_123 h6))))
    obtain ⟨B2, h_B2⟩ := GeoLib.Builtins.exists_extend B M (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.convexQuad_ncoll_123 h6))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M)))))
    obtain ⟨E, h_E_1, h_E_2⟩ := GeoLib.Builtins.exists_intersection_ray_circle M B2 W m2 (GeoLib.Builtins.between_ne_23 h_B2)
    have e0 : (¬ (GeoLib.same_point E M)) := (Ne.symm (GeoLib.Statements.circle_interior_boundary_distinct W M E m2 h_E_2))
    have e1 : (GeoLib.gt (EuclidGeom.segLen E M) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length E M e0)
    have e2 : (¬ (GeoLib.between B2 M E)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.onRay_collinear_forward M B2 E h_E_1)).2)
    have e3 : (GeoLib.between B M E) := (GeoLib.Statements.line_separation_opposite_ray M E B2 B (GeoLib.Builtins.between_symm h_B2) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward M B2 E h_E_1).1))) (GeoLib.Builtins.not_between_of_onRay h_E_1) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm e0)))
    have e4 : (¬ (GeoLib.sameSide B E (EuclidGeom.lineOf A M))) := (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Statements.segment_crosses_line_opposite_side B M E A e3 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 m6))))
    have e5 : (GeoLib.ncoll A E M) := (proof_collinear_point_off_line E M A A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_23 m6) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll e3)) (Ne.symm e0))))) (GeoLib.Builtins.coll_refl_13 A E) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne m6 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll e3)))))
    have e6 : (¬ (GeoLib.sameSide B E (EuclidGeom.lineOf A C))) := (GeoLib.Statements.opposite_side_line_extend B E A M C (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.convexQuad_ncoll_123 h6)))) e4 (GeoLib.Builtins.midp_coll h_M) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.convexQuad_ncoll_123 h6))))
    have e8 : (GeoLib.ncoll A C E) := (proof_collinear_point_off_line C E A A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 e5) (GeoLib.Builtins.midp_coll h_M) (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.convexQuad_ncoll_123 h6))))) (GeoLib.Builtins.coll_refl_13 A C) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.convexQuad_ncoll_123 h6))))
    have e7 : (¬ (GeoLib.sameSide_inclusive B E (EuclidGeom.lineOf A C))) := (GeoLib.Statements.opposite_side_strict B E A C e6 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.convexQuad_ncoll_123 h6)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 e8)))
    have arc : (((EuclidGeom.arcMeasure W A C) + (EuclidGeom.arcMeasure W C A)) = (360 : ℝ)) := (GeoLib.Statements.arc_complement A C W h2 h4 (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.convexQuad_ncoll_123 h6)))
    have s3 : (GeoLib.sameSide D E (EuclidGeom.lineOf A C)) := (GeoLib.Statements.plane_separation_two_classes B D E A C (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.convexQuad_ncoll_123 h6)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.convexQuad_ncoll_341 h6))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 e8)) (GeoLib.Builtins.convexQuad_not_sameSide_24_13 h6) e6)
    by_cases h_em : (GeoLib.ccw A B C)
    · have c1 := h_em
      have p1 : ((EuclidGeom.arcMeasure W C A) = ((EuclidGeom.angMeasure C B A) * (2 : ℝ))) := (proof_inscribed_angle_half_arc B C A O W (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.convexQuad_ncoll_123 h6)) (Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.convexQuad_ncoll_123 h6))) h1 h3 h4 h2 (GeoLib.Builtins.ccw_cycle c1))
      have p2 : (GeoLib.ccw A C E) := (GeoLib.Statements.opposite_side_ccw C A B E (GeoLib.Builtins.not_sameSide_inclusive_lineOf_comm e7) (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle c1)))
      have p3 : ((EuclidGeom.arcMeasure W A C) = ((EuclidGeom.angMeasure A E C) * (2 : ℝ))) := (proof_inscribed_angle_half_arc E A C O W (Ne.symm (GeoLib.Builtins.ncoll_coll_ne m6 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll e3)))) (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 e5)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M)))) h1 h_E_2 h2 h4 (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle p2)))
      have p4 : (GeoLib.eqangle A D C A E C) := by
        refine ⟨(Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.convexQuad_ncoll_341 h6))), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.convexQuad_ncoll_234 h6))), (GeoLib.Builtins.ncoll_coll_ne m6 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll e3))), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 e5)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M)))), ?_⟩
        try rw [GeoLib.Builtins.angMeasure_comm C B A] at p1
        try rw [GeoLib.Builtins.angMeasure_comm C B A] at p3
        try rw [GeoLib.Builtins.angMeasure_comm C B A] at arc
        try rw [GeoLib.Builtins.angMeasure_comm C B A] at q2
        try rw [GeoLib.Builtins.angMeasure_comm C B A]
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at p1
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at p3
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at arc
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at q2
        try rw [GeoLib.Builtins.angMeasure_comm C D A]
        linear_combination ((1 : ℝ) / (2 : ℝ)) * p1 + ((1 : ℝ) / (2 : ℝ)) * p3 + ((-1 : ℝ) / (2 : ℝ)) * arc + (1 : ℝ) * q2
      have p5 : (GeoLib.onCircle D W) := (proof_inscribed_angle_converse A C E D W h2 h4 h_E_2 s3 p4)
      exact p5
    · have c2 := h_em
      have n0 : (GeoLib.ccw A C B) := (GeoLib.Statements.ccw_flip A B C c2 (GeoLib.Builtins.convexQuad_ncoll_123 h6))
      have n1 : ((EuclidGeom.arcMeasure W A C) = ((EuclidGeom.angMeasure A B C) * (2 : ℝ))) := (proof_inscribed_angle_half_arc B A C O W (Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.convexQuad_ncoll_123 h6))) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.convexQuad_ncoll_123 h6)) h1 h3 h2 h4 (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle n0)))
      have n2 : (GeoLib.ccw A E C) := (GeoLib.Builtins.ccw_cycle (GeoLib.Statements.opposite_side_ccw A C B E e7 n0))
      have n3 : ((EuclidGeom.arcMeasure W C A) = ((EuclidGeom.angMeasure C E A) * (2 : ℝ))) := (proof_inscribed_angle_half_arc E C A O W (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 e5)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M)))) (Ne.symm (GeoLib.Builtins.ncoll_coll_ne m6 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll e3)))) h1 h_E_2 h4 h2 (GeoLib.Builtins.ccw_cycle n2))
      have n4 : (GeoLib.eqangle A D C A E C) := by
        refine ⟨(Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.convexQuad_ncoll_341 h6))), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.convexQuad_ncoll_234 h6))), (GeoLib.Builtins.ncoll_coll_ne m6 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll e3))), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 e5)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M)))), ?_⟩
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at n1
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at n3
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at arc
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at q2
        try rw [GeoLib.Builtins.angMeasure_comm C D A]
        try rw [GeoLib.Builtins.angMeasure_comm C E A] at n1
        try rw [GeoLib.Builtins.angMeasure_comm C E A] at n3
        try rw [GeoLib.Builtins.angMeasure_comm C E A] at arc
        try rw [GeoLib.Builtins.angMeasure_comm C E A] at q2
        try rw [GeoLib.Builtins.angMeasure_comm C E A]
        linear_combination ((1 : ℝ) / (2 : ℝ)) * n1 + ((1 : ℝ) / (2 : ℝ)) * n3 + ((-1 : ℝ) / (2 : ℝ)) * arc + (1 : ℝ) * q2
      have n5 : (GeoLib.onCircle D W) := (proof_inscribed_angle_converse A C E D W h2 h4 h_E_2 s3 n4)
      exact n5

theorem proof_intersecting_chords_angle_sum {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (W : EuclidGeom.Circle Pt)
    (hwfd1 : (B ≠ E))
    (hwfd2 : (C ≠ E))
    (hwfd3 : (D ≠ E))
    (h1 : (GeoLib.onCircle A W))
    (h2 : (GeoLib.onCircle B W))
    (h3 : (GeoLib.onCircle C W))
    (h4 : (GeoLib.onCircle D W))
    (h5 : (GeoLib.ts A C B D))
    (h6 : (GeoLib.ts B D A C))
    (h7 : (GeoLib.ccw A B C))
    (h8 : (GeoLib.coll A C E))
    (h9 : (GeoLib.coll B D E))
    : ((((EuclidGeom.angMeasure D E C) * (2 : ℝ)) = ((EuclidGeom.arcMeasure W A B) + (EuclidGeom.arcMeasure W C D))) ∧ (((EuclidGeom.angMeasure B E C) * (2 : ℝ)) = ((EuclidGeom.arcMeasure W B C) + (EuclidGeom.arcMeasure W D A)))) := by
    obtain ⟨O, h_ctr_W⟩ := GeoLib.Builtins.exists_circle_centre W
    have p0 : (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))) := (GeoLib.Statements.ts_to_strict_opposite A C B D h5)
    have p1 : (¬ (GeoLib.sameSide_inclusive A C (EuclidGeom.lineOf B D))) := (GeoLib.Statements.ts_to_strict_opposite B D A C h6)
    have p2 : (GeoLib.between B E D) := (GeoLib.Statements.opposite_side_crossing_between B D A C E p0 h8 h9)
    have p3 : (GeoLib.between A E C) := (GeoLib.Statements.opposite_side_crossing_between A C B D E p1 h9 h8)
    have o1 : (GeoLib.ccw A B D) := (GeoLib.Statements.cyclic_quad_orientation_positive A B C D W h1 h2 h3 h4 p0 h7)
    have o2 : (GeoLib.ccw B C D) := (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle (GeoLib.Statements.cyclic_quad_orientation_positive_other A B C D W h1 h2 h3 h4 p0 h7)))
    have o3 : (GeoLib.ccw A C D) := (GeoLib.Builtins.ccw_cycle (GeoLib.Statements.cyclic_quad_orientation_positive_other B C D A W h2 h3 h4 h1 (GeoLib.Builtins.not_sameSide_inclusive_symm p1) o2))
    have a1 : ((EuclidGeom.arcMeasure W C D) = ((EuclidGeom.angMeasure C B D) * (2 : ℝ))) := (proof_inscribed_angle_half_arc B C D O W (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.ccw_ncoll h7)) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 p1)) h_ctr_W h2 h3 h4 o2)
    have a2 : ((EuclidGeom.arcMeasure W A B) = ((EuclidGeom.angMeasure A C B) * (2 : ℝ))) := (proof_inscribed_angle_half_arc C A B O W (Ne.symm (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.ccw_ncoll h7))) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.ccw_ncoll h7))) h_ctr_W h3 h1 h2 (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle h7)))
    have a3 : ((EuclidGeom.arcMeasure W D A) = ((EuclidGeom.angMeasure D C A) * (2 : ℝ))) := (proof_inscribed_angle_half_arc C D A O W (Ne.symm (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 p0))) (Ne.symm (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.ccw_ncoll h7))) h_ctr_W h3 h4 h1 (GeoLib.Builtins.ccw_cycle o3))
    have a4 : ((EuclidGeom.arcMeasure W B C) = ((EuclidGeom.angMeasure B D C) * (2 : ℝ))) := (proof_inscribed_angle_half_arc D B C O W (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 p1))) (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 p0)) h_ctr_W h4 h2 h3 (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle o2)))
    have e1 : ((EuclidGeom.angMeasure C E D) = ((EuclidGeom.angMeasure B C E) + (EuclidGeom.angMeasure E B C))) := (proof_exterior_angle_theorem B C E D p2 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ccw_ncoll h7))) (GeoLib.Builtins.between_symm p3)))
    have e2 : ((EuclidGeom.angMeasure C E B) = ((EuclidGeom.angMeasure D C E) + (EuclidGeom.angMeasure E D C))) := (proof_exterior_angle_theorem D C E B (GeoLib.Builtins.between_symm p2) (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 p0)) (GeoLib.Builtins.between_symm p3)))
    have z1 : (((EuclidGeom.angMeasure D E C) * (2 : ℝ)) = ((EuclidGeom.arcMeasure W A B) + (EuclidGeom.arcMeasure W C D))) := by
      have h_ray_0 := GeoLib.Builtins.ang_ray_between_left C p2
      have h_ray_1 := GeoLib.Builtins.ang_ray_between_right B p3
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at e1
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at a1
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at a2
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      try rw [GeoLib.Builtins.angMeasure_comm D E C] at e1
      try rw [GeoLib.Builtins.angMeasure_comm D E C] at a1
      try rw [GeoLib.Builtins.angMeasure_comm D E C] at a2
      try rw [GeoLib.Builtins.angMeasure_comm D E C] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm D E C] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm D E C]
      try rw [GeoLib.Builtins.angMeasure_comm E B C] at e1
      try rw [GeoLib.Builtins.angMeasure_comm E B C] at a1
      try rw [GeoLib.Builtins.angMeasure_comm E B C] at a2
      try rw [GeoLib.Builtins.angMeasure_comm E B C] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm E B C] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm E B C]
      linear_combination (2 : ℝ) * e1 + (-1 : ℝ) * a1 + (-1 : ℝ) * a2 + (2 : ℝ) * h_ray_0 + (2 : ℝ) * h_ray_1
    have z2 : (((EuclidGeom.angMeasure B E C) * (2 : ℝ)) = ((EuclidGeom.arcMeasure W B C) + (EuclidGeom.arcMeasure W D A))) := by
      have h_ray_0 := GeoLib.Builtins.ang_ray_between_right C p2
      have h_ray_1 := GeoLib.Builtins.ang_ray_between_right D p3
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at e2
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at a3
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at a4
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm C D B]
      try rw [GeoLib.Builtins.angMeasure_comm C E B] at e2
      try rw [GeoLib.Builtins.angMeasure_comm C E B] at a3
      try rw [GeoLib.Builtins.angMeasure_comm C E B] at a4
      try rw [GeoLib.Builtins.angMeasure_comm C E B] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm C E B] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm C E B]
      try rw [GeoLib.Builtins.angMeasure_comm D C A] at e2
      try rw [GeoLib.Builtins.angMeasure_comm D C A] at a3
      try rw [GeoLib.Builtins.angMeasure_comm D C A] at a4
      try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm D C A]
      try rw [GeoLib.Builtins.angMeasure_comm E D C] at e2
      try rw [GeoLib.Builtins.angMeasure_comm E D C] at a3
      try rw [GeoLib.Builtins.angMeasure_comm E D C] at a4
      try rw [GeoLib.Builtins.angMeasure_comm E D C] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm E D C] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm E D C]
      linear_combination (2 : ℝ) * e2 + (-1 : ℝ) * a3 + (-1 : ℝ) * a4 + (2 : ℝ) * h_ray_0 + (2 : ℝ) * h_ray_1
    exact ⟨z1, z2⟩

theorem proof_two_rays_order_ccw {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (U : Pt) (X : Pt) (Z : Pt) (Y : Pt)
    (h1 : (GeoLib.between P U X))
    (h2 : (GeoLib.between P Z Y))
    (h3 : (GeoLib.ccw U X Y))
    : (GeoLib.ccw Y Z U) := by
    have d1 : (¬ (GeoLib.between P X U)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.between_unique_middle X U P (GeoLib.Builtins.between_symm h1))).1)
    have d5 : (¬ (GeoLib.between Y P Z)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.between_unique_middle P Z Y h2)).1)
    have d8 : (¬ (GeoLib.between U P X)) := ((GeoLib.Statements.between_unique_middle P U X h1)).1
    have d11 : (¬ (GeoLib.between Y P Z)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.between_unique_middle P Z Y h2)).1)
    have d14 : (¬ (GeoLib.between P Y Z)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.between_unique_middle Y Z P (GeoLib.Builtins.between_symm h2))).1)
    have s0 : (GeoLib.sameSide P U (EuclidGeom.lineOf X Y)) := (GeoLib.Statements.out_same_side X Y P U (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll h1)) d1 (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.between_ne_23 h1))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ccw_ncoll h3)))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h1)))) (Ne.symm (GeoLib.Builtins.between_ne_13 h1)))))
    have s1 : (GeoLib.ccw P X Y) := (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle (GeoLib.Statements.same_side_ccw X Y U P (GeoLib.Builtins.sameSide_symm s0) (GeoLib.Builtins.ccw_cycle h3))))
    have s2 : (GeoLib.sameSide Y Z (EuclidGeom.lineOf P X)) := (GeoLib.Statements.out_same_side P X Y Z (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll h2))) d5 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_12 h2)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear X Y P U s0).1))))
    have s3 : (GeoLib.ccw P X Z) := (GeoLib.Statements.same_side_ccw P X Y Z s2 s1)
    have s4 : (GeoLib.sameSide U X (EuclidGeom.lineOf P Z)) := (GeoLib.Statements.out_same_side P Z U X (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h1)) d8 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_13 h1)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear X Y P U s0).1)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll h2)) (GeoLib.Builtins.between_ne_12 h2))))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll h1)) (GeoLib.Builtins.between_ne_12 h1))))
    have s5 : (GeoLib.ccw P U Z) := (GeoLib.Builtins.ccw_cycle (GeoLib.Statements.same_side_ccw Z P X U (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm s4)) (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle s3))))
    have s6 : (GeoLib.sameSide Y Z (EuclidGeom.lineOf P U)) := (GeoLib.Statements.out_same_side P U Y Z (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll h2))) d5 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_12 h2)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ccw_ncoll h3))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h1))) (Ne.symm (GeoLib.Builtins.between_ne_12 h1)))))))
    have s7 : (GeoLib.ccw P U Y) := (GeoLib.Statements.same_side_ccw P U Z Y (GeoLib.Builtins.sameSide_symm s6) s5)
    have s8 : (GeoLib.sameSide P Z (EuclidGeom.lineOf U Y)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.out_same_side Y U P Z (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll h2)) d14 (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.between_ne_23 h2))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear P U Y Z s6).1))))))
    have s9 : (GeoLib.ccw U Y Z) := (GeoLib.Statements.same_side_ccw U Y P Z s8 (GeoLib.Builtins.ccw_cycle s7))
    exact (GeoLib.Builtins.ccw_cycle s9)

theorem proof_external_secants_angle_difference {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (U : Pt) (X : Pt) (Z : Pt) (Y : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.onCircle U W))
    (h2 : (GeoLib.onCircle X W))
    (h3 : (GeoLib.onCircle Z W))
    (h4 : (GeoLib.onCircle Y W))
    (h5 : (GeoLib.between P U X))
    (h6 : (GeoLib.between P Z Y))
    (h7 : (GeoLib.ccw U X Y))
    : (((EuclidGeom.angMeasure X P Y) * (2 : ℝ)) = ((EuclidGeom.arcMeasure W X Y) + (-(EuclidGeom.arcMeasure W Z U)))) := by
    obtain ⟨O, h_ctr_W⟩ := GeoLib.Builtins.exists_circle_centre W
    have s1 : ((EuclidGeom.angMeasure Y U X) = ((EuclidGeom.angMeasure P Y U) + (EuclidGeom.angMeasure U P Y))) := (proof_exterior_angle_theorem P Y U X h5 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ccw_ncoll h7))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h5))) (Ne.symm (GeoLib.Builtins.between_ne_12 h5))))))
    have s2 : ((EuclidGeom.arcMeasure W X Y) = ((EuclidGeom.angMeasure X U Y) * (2 : ℝ))) := (proof_inscribed_angle_half_arc U X Y O W (GeoLib.Builtins.between_ne_23 h5) (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.ccw_ncoll h7)) h_ctr_W h1 h2 h4 h7)
    have o1 : (GeoLib.ccw U Y Z) := (GeoLib.Builtins.ccw_cycle (GeoLib.Builtins.ccw_cycle (proof_two_rays_order_ccw P U X Z Y h5 h6 h7)))
    have s3 : ((EuclidGeom.arcMeasure W Z U) = ((EuclidGeom.angMeasure Z Y U) * (2 : ℝ))) := (proof_inscribed_angle_half_arc Y Z U O W (Ne.symm (GeoLib.Builtins.between_ne_23 h6)) (Ne.symm (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.ccw_ncoll h7))) h_ctr_W h4 h3 h1 (GeoLib.Builtins.ccw_cycle o1))
    have s4 : (((EuclidGeom.angMeasure X P Y) * (2 : ℝ)) = ((EuclidGeom.arcMeasure W X Y) + (-(EuclidGeom.arcMeasure W Z U)))) := by
      have h_ray_0 := GeoLib.Builtins.ang_ray_between_left Y h5
      have h_ray_1 := GeoLib.Builtins.ang_ray_between_left X h6
      have h_ray_2 := GeoLib.Builtins.ang_ray_between_left U h6
      have h_ray_3 := GeoLib.Builtins.ang_ray_between_right U h6
      try rw [GeoLib.Builtins.angMeasure_comm U Y P] at s1
      try rw [GeoLib.Builtins.angMeasure_comm U Y P] at s2
      try rw [GeoLib.Builtins.angMeasure_comm U Y P] at s3
      try rw [GeoLib.Builtins.angMeasure_comm U Y P] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm U Y P] at h_ray_3
      try rw [GeoLib.Builtins.angMeasure_comm U Y P]
      try rw [GeoLib.Builtins.angMeasure_comm Y P U] at s1
      try rw [GeoLib.Builtins.angMeasure_comm Y P U] at s2
      try rw [GeoLib.Builtins.angMeasure_comm Y P U] at s3
      try rw [GeoLib.Builtins.angMeasure_comm Y P U] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm Y P U] at h_ray_3
      try rw [GeoLib.Builtins.angMeasure_comm Y P U]
      try rw [GeoLib.Builtins.angMeasure_comm Y P X] at s1
      try rw [GeoLib.Builtins.angMeasure_comm Y P X] at s2
      try rw [GeoLib.Builtins.angMeasure_comm Y P X] at s3
      try rw [GeoLib.Builtins.angMeasure_comm Y P X] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm Y P X] at h_ray_3
      try rw [GeoLib.Builtins.angMeasure_comm Y P X]
      try rw [GeoLib.Builtins.angMeasure_comm Y U X] at s1
      try rw [GeoLib.Builtins.angMeasure_comm Y U X] at s2
      try rw [GeoLib.Builtins.angMeasure_comm Y U X] at s3
      try rw [GeoLib.Builtins.angMeasure_comm Y U X] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm Y U X] at h_ray_3
      try rw [GeoLib.Builtins.angMeasure_comm Y U X]
      try rw [GeoLib.Builtins.angMeasure_comm Z Y U] at s1
      try rw [GeoLib.Builtins.angMeasure_comm Z Y U] at s2
      try rw [GeoLib.Builtins.angMeasure_comm Z Y U] at s3
      try rw [GeoLib.Builtins.angMeasure_comm Z Y U] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm Z Y U] at h_ray_3
      try rw [GeoLib.Builtins.angMeasure_comm Z Y U]
      linear_combination (-2 : ℝ) * s1 + (-1 : ℝ) * s2 + (1 : ℝ) * s3 + (-2 : ℝ) * h_ray_0 + (2 : ℝ) * h_ray_3
    exact s4

theorem proof_vertical_angle_equal {Pt : Type} [EuclidGeom Pt] [CoreAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (P : Pt)
    (h1 : (GeoLib.between A P C))
    (h2 : (GeoLib.between B P D))
    (h3 : (GeoLib.ncoll A P B))
    : (GeoLib.eqangle A P B C P D) := by
    have s1 : (((EuclidGeom.angMeasure A P B) + (EuclidGeom.angMeasure B P C)) = (180 : ℝ)) := (GeoLib.Statements.straight_angle A P C B h1 h3)
    have s2 : (((EuclidGeom.angMeasure B P C) + (EuclidGeom.angMeasure C P D)) = (180 : ℝ)) := (GeoLib.Statements.straight_angle B P D C h2 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h1)) (GeoLib.Builtins.between_ne_23 h1)))
    have s3 : (GeoLib.eqangle A P B C P D) := by
      refine ⟨(GeoLib.Builtins.between_ne_12 h1), (Ne.symm (GeoLib.Builtins.between_ne_12 h2)), (Ne.symm (GeoLib.Builtins.between_ne_23 h1)), (GeoLib.Builtins.between_ne_23 h2), ?_⟩
      linear_combination (1 : ℝ) * s1 + (-1 : ℝ) * s2
    exact s3

theorem proof_parallel_judgment_alternate_interior_angle {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.alternate_interior A B C D E F (EuclidGeom.lineOf B E)))
    (h2 : (GeoLib.eqangle A B C D E F))
    (h3 : (GeoLib.ncoll A B E))
    (h4 : (GeoLib.ncoll D B E))
    : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf D E)) := by
    obtain ⟨A2, h_A2⟩ := GeoLib.Builtins.exists_extend A B (GeoLib.Builtins.alternate_interior_ne_12 h1)
    obtain ⟨C2, h_C2⟩ := GeoLib.Builtins.exists_extend C B (Ne.symm (GeoLib.Builtins.alternate_interior_ne_23 h1))
    have u1 : (¬ (GeoLib.sameSide A D (EuclidGeom.lineOf B E))) := ((((GeoLib.Statements.alternate_interior_def A B C D E F h1 h3 h4)).2).2).1
    have u2 : (GeoLib.coll B C E) := (GeoLib.Builtins.coll_swap_23 ((GeoLib.Statements.alternate_interior_def A B C D E F h1 h3 h4)).1)
    have u3 : (GeoLib.coll B E F) := (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.alternate_interior_def D E F A B C (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_symm h1)) (GeoLib.Builtins.ncoll_swap_23 h4) (GeoLib.Builtins.ncoll_swap_23 h3))).1)
    have u4 : (¬ (GeoLib.between C B E)) := (((((GeoLib.Statements.alternate_interior_def A B C D E F h1 h3 h4)).2).2).2).1
    have u5 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) := ((((((GeoLib.Statements.alternate_interior_def A B C D E F h1 h3 h4)).2).2).2).2).1
    have u6 : (¬ (GeoLib.between B E F)) := (GeoLib.Builtins.not_between_symm (((((GeoLib.Statements.alternate_interior_def D E F A B C (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_symm h1)) (GeoLib.Builtins.ncoll_swap_23 h4) (GeoLib.Builtins.ncoll_swap_23 h3))).2).2).2).1)
    have u7 : (GeoLib.gt (EuclidGeom.segLen E F) (0 : ℝ)) := ((((((GeoLib.Statements.alternate_interior_def D E F A B C (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_symm h1)) (GeoLib.Builtins.ncoll_swap_23 h4) (GeoLib.Builtins.ncoll_swap_23 h3))).2).2).2).2).1
    have n1 : (GeoLib.ncoll A B C) := (proof_collinear_point_off_line B C A A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne h3 (GeoLib.Builtins.coll_swap_23 u2) (GeoLib.Builtins.alternate_interior_ne_23 h1)))) (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.alternate_interior_ne_12 h1)))
    have s1 : (GeoLib.eqangle A B C A2 B C2) := (proof_vertical_angle_equal A C A2 C2 B h_A2 h_C2 n1)
    have s2 : (GeoLib.eqangle A2 B C2 D E F) := by
      refine ⟨(Ne.symm (GeoLib.Builtins.between_ne_23 h_A2)), (GeoLib.Builtins.between_ne_23 h_C2), (GeoLib.Builtins.alternate_interior_ne_45 h1), (GeoLib.Builtins.alternate_interior_ne_56 h1), ?_⟩
      have h2 := GeoLib.Builtins.eqangle_eq h2
      have s1 := GeoLib.Builtins.eqangle_eq s1
      linear_combination (1 : ℝ) * h2 + (-1 : ℝ) * s1
    have t1 : (GeoLib.between C2 B E) := (GeoLib.Statements.line_separation_opposite_ray B E C C2 h_C2 u2 (GeoLib.Builtins.not_between_symm u4) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h3)))
    have t2 : (¬ (GeoLib.sameSide A A2 (EuclidGeom.lineOf B E))) := (GeoLib.Statements.segment_crosses_line_opposite_side A B A2 E h_A2 h3)
    have t3 : (GeoLib.sameSide A2 D (EuclidGeom.lineOf B E)) := (GeoLib.Statements.plane_separation_two_classes A A2 D B E h3 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_A2)) (GeoLib.Builtins.between_ne_23 h_A2))))) h4 t2 u1)
    have n2 : (GeoLib.ncoll A2 B E) := (proof_collinear_point_off_line B E A A2 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3)) (GeoLib.Builtins.between_coll h_A2) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.between_ne_23 h_A2))))
    have t4 : (GeoLib.corresponding A2 B C2 D E F (EuclidGeom.lineOf B E)) := (GeoLib.Builtins.corresponding_line_comm (GeoLib.Builtins.corresponding_symm (GeoLib.Statements.corresponding_from_position D E F A2 B C2 (GeoLib.Builtins.coll_swap_12 u3) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll t1)))) (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm t3)) (GeoLib.Builtins.ncoll_swap_23 h4) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear B E A2 D t3).1)))) (GeoLib.Builtins.not_between_symm u6) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.alternate_interior_ne_56 h1)) (GeoLib.Builtins.between_symm t1))))
    have s3 : (GeoLib.para_strict (EuclidGeom.lineOf A2 B) (EuclidGeom.lineOf D E)) := (GeoLib.Statements.parallel_judgment_corresponding_angle A2 B C2 D E F t4 s2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear B E A2 D t3).1))) h4)
    have s4 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf D E)) := (GeoLib.Builtins.para_strict_symm (GeoLib.Statements.para_line_extend D E B A2 A (GeoLib.Builtins.alternate_interior_ne_12 h1) (GeoLib.Builtins.para_strict_symm s3) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_A2)))))
    exact s4

theorem proof_parallel_judgment_same_side_interior {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.same_side_interior A B C D E F (EuclidGeom.lineOf B E)))
    (h2 : (((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure D E F)) = (180 : ℝ)))
    (h3 : (GeoLib.ncoll A B E))
    (h4 : (GeoLib.ncoll D B E))
    : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf D E)) := by
    obtain ⟨A2, h_A2⟩ := GeoLib.Builtins.exists_extend A B (GeoLib.Builtins.ncoll_ne_12 h3)
    have u1 : (GeoLib.sameSide A D (EuclidGeom.lineOf B E)) := ((((GeoLib.Statements.same_side_interior_def A B C D E F h1 h3 h4)).2).2).1
    have u2 : (GeoLib.coll B C E) := (GeoLib.Builtins.coll_swap_23 ((GeoLib.Statements.same_side_interior_def A B C D E F h1 h3 h4)).1)
    have u3 : (GeoLib.coll B E F) := (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.same_side_interior_def D E F A B C (GeoLib.Builtins.same_side_interior_line_comm (GeoLib.Builtins.same_side_interior_symm h1)) (GeoLib.Builtins.ncoll_swap_23 h4) (GeoLib.Builtins.ncoll_swap_23 h3))).1)
    have u4 : (¬ (GeoLib.between C B E)) := (((((GeoLib.Statements.same_side_interior_def A B C D E F h1 h3 h4)).2).2).2).1
    have u5 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) := ((((((GeoLib.Statements.same_side_interior_def A B C D E F h1 h3 h4)).2).2).2).2).1
    have u6 : (¬ (GeoLib.between B E F)) := (GeoLib.Builtins.not_between_symm (((((GeoLib.Statements.same_side_interior_def D E F A B C (GeoLib.Builtins.same_side_interior_line_comm (GeoLib.Builtins.same_side_interior_symm h1)) (GeoLib.Builtins.ncoll_swap_23 h4) (GeoLib.Builtins.ncoll_swap_23 h3))).2).2).2).1)
    have u7 : (GeoLib.gt (EuclidGeom.segLen E F) (0 : ℝ)) := ((((((GeoLib.Statements.same_side_interior_def D E F A B C (GeoLib.Builtins.same_side_interior_line_comm (GeoLib.Builtins.same_side_interior_symm h1)) (GeoLib.Builtins.ncoll_swap_23 h4) (GeoLib.Builtins.ncoll_swap_23 h3))).2).2).2).2).1
    have n1 : (GeoLib.ncoll A B C) := (proof_collinear_point_off_line B C A A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne h3 (GeoLib.Builtins.coll_swap_23 u2) (GeoLib.Builtins.gt_segLen_zero_ne u5)))) (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h3)))
    have s1 : (((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure A2 B C)) = (180 : ℝ)) := by
      have h_raw := (GeoLib.Statements.straight_angle A B A2 C h_A2 n1)
      try rw [GeoLib.Builtins.angMeasure_comm C B A2] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm C B A2]
      linear_combination h_raw
    have s2 : (GeoLib.eqangle A2 B C D E F) := by
      refine ⟨(Ne.symm (GeoLib.Builtins.between_ne_23 h_A2)), (GeoLib.Builtins.gt_segLen_zero_ne u5), (GeoLib.Builtins.ncoll_ne_13 h4), (GeoLib.Builtins.gt_segLen_zero_ne u7), ?_⟩
      linear_combination (1 : ℝ) * s1 + (-1 : ℝ) * h2
    have x1 : (¬ (GeoLib.sameSide A A2 (EuclidGeom.lineOf B E))) := (GeoLib.Statements.segment_crosses_line_opposite_side A B A2 E h_A2 h3)
    have x2 : (¬ (GeoLib.sameSide A2 D (EuclidGeom.lineOf B E))) := (GeoLib.Builtins.not_sameSide_symm (GeoLib.Statements.same_side_opposite_side A D A2 (EuclidGeom.lineOf B E) u1 x1))
    have n2 : (GeoLib.ncoll A2 B E) := (proof_collinear_point_off_line B E A A2 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3)) (GeoLib.Builtins.between_coll h_A2) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.between_ne_23 h_A2))))
    have x3 : (GeoLib.alternate_interior A2 B C D E F (EuclidGeom.lineOf B E)) := (GeoLib.Statements.alternate_interior_from_position A2 B C D E F (GeoLib.Builtins.coll_swap_23 u2) u3 x2 n2 h4 u4 u5 (GeoLib.Builtins.not_between_symm u6) u7)
    have s3 : (GeoLib.para_strict (EuclidGeom.lineOf A2 B) (EuclidGeom.lineOf D E)) := (proof_parallel_judgment_alternate_interior_angle A2 B C D E F x3 s2 n2 h4)
    have s4 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf D E)) := (GeoLib.Builtins.para_strict_symm (GeoLib.Statements.para_line_extend D E B A2 A (GeoLib.Builtins.ncoll_ne_12 h3) (GeoLib.Builtins.para_strict_symm s3) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_A2)))))
    exact s4

theorem proof_parallelogram_judgment_one_pair_cong_para {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.cong A B C D))
    (h2 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)))
    (h3 : (GeoLib.sameSide A D (EuclidGeom.lineOf B C)))
    : (GeoLib.parallelogram A B C D) := by
    have s1 : (GeoLib.sameSide C D (EuclidGeom.lineOf A B)) := (GeoLib.Statements.para_strict_same_side A B C D h2)
    have s2 : (GeoLib.interior D A B C) := (GeoLib.Statements.interior_from_two_sides A B C D (GeoLib.Builtins.sameSide_symm s1) (GeoLib.Builtins.sameSide_symm h3))
    have s3 : (¬ (GeoLib.sameSide_inclusive A C (EuclidGeom.lineOf B D))) := (GeoLib.Statements.interior_opposite_sides A B C D s2)
    have s4 : (GeoLib.alternate_interior A B D B D C (EuclidGeom.lineOf B D)) := (GeoLib.Builtins.alternate_interior_swap_1 (GeoLib.Statements.alternate_interior_on_segment A B D C (GeoLib.Builtins.not_sameSide_of_not_inclusive s3) ((GeoLib.Statements.para_strict_noncollinear A B C D h2).2) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear C D A B (GeoLib.Builtins.para_strict_symm h2)).2))))
    have s5 : (GeoLib.eqangle A B D B D C) := (GeoLib.Builtins.eqangle_swap_rhs (proof_parallel_property_alternate_interior_angle A B D C D B h2 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear A B C D h2).2))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear C D A B (GeoLib.Builtins.para_strict_symm h2)).2)))) (GeoLib.Builtins.alternate_interior_swap_2 s4)))
    have s6 : (GeoLib.cong B D B D) := GeoLib.Builtins.segment_reflexive B D
    have s7 : (GeoLib.congtri A B D C D B) := (GeoLib.Builtins.congtri_swap_12 (GeoLib.Statements.congruent_triangle_judgment_sas B A D D C B (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear A B C D h2).2)) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs h1)) (GeoLib.Builtins.eqangle_swap_rhs s5) (GeoLib.Builtins.cong_swap_rhs s6)))
    have s8 : (GeoLib.eqangle A D B C B D) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 D A B B C D (Ne.symm (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.para_strict_noncollinear A B C D h2).2))) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear A B C D h2).2))) (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear A B C D h2).1)) (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear A B C D h2).2)) (GeoLib.Builtins.congtri_swap_12 (GeoLib.Builtins.congtri_swap_23 s7)))
    have s9 : (GeoLib.alternate_interior A D B C B D (EuclidGeom.lineOf B D)) := (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Builtins.alternate_interior_swap_1 (GeoLib.Statements.alternate_interior_on_segment A D B C (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Builtins.not_sameSide_of_not_inclusive s3)) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear A B C D h2).2)) ((GeoLib.Statements.para_strict_noncollinear C D A B (GeoLib.Builtins.para_strict_symm h2)).2)))))
    have sa : (GeoLib.para_strict (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.para_strict_line_comm_right (proof_parallel_judgment_alternate_interior_angle A D B C B D (GeoLib.Builtins.alternate_interior_line_comm s9) s8 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear A B C D h2).2)) ((GeoLib.Statements.para_strict_noncollinear C D A B (GeoLib.Builtins.para_strict_symm h2)).2)))
    have sb : (GeoLib.parallelogram A B C D) := (GeoLib.Statements.parallelogram_def_intro A B C D h2 (GeoLib.Builtins.para_strict_symm sa) ((GeoLib.Statements.para_strict_noncollinear A B C D h2).1))
    exact sb

theorem proof_parallelogram_judgment_diagonal_bisect {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (M : Pt)
    (h1 : (GeoLib.midp M A C))
    (h2 : (GeoLib.midp M B D))
    (h3 : (GeoLib.ncoll A B C))
    : (GeoLib.parallelogram A B C D) := by
    have s1 : (GeoLib.cong A M C M) := ((GeoLib.Statements.midpoint_def M A C h1)).1
    have s2 : (GeoLib.cong B M D M) := ((GeoLib.Statements.midpoint_def M B D h2)).1
    have s3 : (GeoLib.eqangle A M B C M D) := (proof_vertical_angle_equal A B C D M (GeoLib.Builtins.midp_between_of_ne h1 (GeoLib.Builtins.ncoll_ne_13 h3)) (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.midp_ne_of_ne_left h2 (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h1))))))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 h3) (GeoLib.Builtins.midp_between_of_ne h1 (GeoLib.Builtins.ncoll_ne_13 h3))))))
    have s4 : (GeoLib.congtri A B M C D M) := (GeoLib.Builtins.congtri_swap_23 (GeoLib.Builtins.congtri_swap_12 (GeoLib.Statements.congruent_triangle_judgment_sas M A B M C D (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 h3) (GeoLib.Builtins.midp_between_of_ne h1 (GeoLib.Builtins.ncoll_ne_13 h3)))))) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs s1)) s3 (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs s2)))))
    have s5 : (GeoLib.cong A B C D) := ((GeoLib.Statements.congruent_triangle_property_line_equal A B M C D M s4)).1
    have s6 : (GeoLib.eqangle B A M D C M) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 A B M C D M (GeoLib.Builtins.ncoll_ne_12 h3) (GeoLib.Builtins.eqangle_ne_12 s3) (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.congtri_ncoll_right s4)) (GeoLib.Builtins.eqangle_ne_45 s3) s4)
    have p0 : (¬ (GeoLib.sameSide B D (EuclidGeom.lineOf A M))) := (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Statements.segment_crosses_line_opposite_side B M D A (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.midp_ne_of_ne_left h2 (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h1))))))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.congtri_ncoll_left s4)))))
    have p1 : (¬ (GeoLib.sameSide B D (EuclidGeom.lineOf A C))) := (GeoLib.Statements.opposite_side_line_extend B D A M C (GeoLib.Builtins.eqangle_ne_12 s3) p0 (GeoLib.Builtins.midp_coll h1) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 h3)))
    have p2 : (GeoLib.alternate_interior A C D B A C (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Statements.alternate_interior_on_segment D C A B (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Builtins.not_sameSide_symm p1)) (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.congtri_ncoll_right s4)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h1)))) (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h3))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3)))))
    have p3 : (GeoLib.eqangle A C D B A C) := by
      have h_mc_0 := GeoLib.Builtins.midp_cong h1
      have h_ray_1 := GeoLib.Builtins.ang_ray_between_right D (GeoLib.Builtins.midp_between_of_ne h1 (GeoLib.Builtins.ncoll_ne_13 h3))
      have h_ray_2 := GeoLib.Builtins.ang_ray_between_left B (GeoLib.Builtins.midp_between_of_ne h1 (GeoLib.Builtins.ncoll_ne_13 h3))
      refine ⟨(GeoLib.Builtins.ncoll_ne_13 h3), (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.congtri_ncoll_right s4)), (Ne.symm (GeoLib.Builtins.ncoll_ne_12 h3)), (GeoLib.Builtins.ncoll_ne_13 h3), ?_⟩
      have s6 := GeoLib.Builtins.eqangle_eq s6
      try rw [GeoLib.Builtins.angMeasure_comm D C A] at s6
      try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_ray_1
      try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_ray_2
      try rw [GeoLib.Builtins.angMeasure_comm D C A]
      linear_combination (-1 : ℝ) * s6 + (-1 : ℝ) * h_ray_1 + (1 : ℝ) * h_ray_2
    have s7 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (proof_parallel_judgment_alternate_interior_angle B A C D C A (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Builtins.alternate_interior_symm p2)) (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_symm p3)) (GeoLib.Builtins.ncoll_swap_12 h3) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.congtri_ncoll_right s4)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h1)))) (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h3)))))))
    have p4 : (GeoLib.interior M A B C) := (GeoLib.Statements.interior_from_segment_point B A C M (GeoLib.Builtins.ncoll_swap_12 h3) (GeoLib.Builtins.midp_between_of_ne h1 (GeoLib.Builtins.ncoll_ne_13 h3)))
    have p5 : (GeoLib.sameSide A M (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides C B A M (GeoLib.Builtins.interior_symm p4))).1))
    have p6 : (GeoLib.interior M B C D) := (GeoLib.Statements.interior_from_segment_point C B D M (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear C D A B (GeoLib.Builtins.para_strict_symm s7)).2)) (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear A B C D s7).2))))
    have p7 : (GeoLib.sameSide D M (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides B C D M p6)).1)
    have p8 : (GeoLib.sameSide A D (EuclidGeom.lineOf B C)) := (GeoLib.Statements.same_side_transitive M A D (EuclidGeom.lineOf B C) (GeoLib.Builtins.sameSide_symm p5) (GeoLib.Builtins.sameSide_symm p7))
    have s8 : (GeoLib.parallelogram A B C D) := (proof_parallelogram_judgment_one_pair_cong_para A B C D s5 s7 p8)
    exact s8

theorem proof_parallelogram_judgment_two_pairs_angle {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h9 : (GeoLib.eqangle B A D B C D))
    (h10 : (GeoLib.eqangle A B C A D C))
    (h11 : (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))))
    : (GeoLib.parallelogram A B C D) := by
    have qb : (GeoLib.ncoll A B C) := (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.opposite_side_strict_noncollinear B D A C h11)).1)
    have qd : (GeoLib.ncoll A C D) := (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.opposite_side_strict_noncollinear D B A C (GeoLib.Builtins.not_sameSide_inclusive_symm h11))).1))
    have qt : (GeoLib.ts A C B D) := (GeoLib.Statements.strict_opposite_to_ts A C B D h11 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11) (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 h11))
    have qe : (¬ (GeoLib.same_point B D)) := (GeoLib.Statements.ts_points_distinct A C B D qt)
    have q0 : (¬ (GeoLib.para_strict (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B D))) := (proof_opposite_sides_not_parallel B D A C qe (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)) (GeoLib.Builtins.not_sameSide_of_not_inclusive h11))
    obtain ⟨P, h_P_1, h_P_2⟩ := GeoLib.Builtins.exists_intersection_lines (EuclidGeom.lineOf B D) (EuclidGeom.lineOf A C) (GeoLib.Builtins.validLine_lineOf qe) (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11))) (GeoLib.Builtins.not_para_symm (GeoLib.Builtins.not_para_of_not_para_strict_ncoll q0 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)))))
    have n0 : (GeoLib.ncoll A B C) := (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.opposite_side_strict_noncollinear B D A C h11)).1)
    have p1 : (GeoLib.between B P D) := (GeoLib.Statements.opposite_side_crossing_between B D A C P h11 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2) (GeoLib.Builtins.coll_of_onLine_lineOf h_P_1))
    have n3 : (¬ (GeoLib.between D B P)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.between_unique_middle B P D p1)).1)
    have n4 : (¬ (GeoLib.between B D P)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.between_unique_middle D P B (GeoLib.Builtins.between_symm p1))).1)
    rcases GeoLib.Builtins.coll_five_positions (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)) with c1 | c2 | c3 | c4 | c5
    · have a1 : (¬ (GeoLib.between A P C)) := ((GeoLib.Statements.between_unique_middle P A C (GeoLib.Builtins.between_symm c1))).1
      have a2 : (¬ (GeoLib.between A C P)) := ((GeoLib.Statements.between_unique_middle C A P c1)).1
      have a3 : (GeoLib.sameSide A C (EuclidGeom.lineOf B P)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.out_same_side P B A C (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2)) a1 (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.between_ne_13 c1))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11) (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2) (GeoLib.Builtins.between_ne_23 c1))))))
      have a4 : (GeoLib.sameSide A C (EuclidGeom.lineOf B D)) := (GeoLib.Statements.same_side_line_extend A C B P D a3 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_1)) (GeoLib.Builtins.ne_gt_segLen_zero qe))
      have a5 : (GeoLib.sameSide D P (EuclidGeom.lineOf B C)) := (GeoLib.Statements.out_same_side B C D P (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_1)) n3 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2))))) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear B D A C a4).2)))
      have a6 : (GeoLib.sameSide A P (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.out_same_side C B A P (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2) a2 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_13 c1)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)))))
      have a7 : (GeoLib.sameSide A D (EuclidGeom.lineOf B C)) := (GeoLib.Statements.same_side_transitive P A D (EuclidGeom.lineOf B C) (GeoLib.Builtins.sameSide_symm a6) (GeoLib.Builtins.sameSide_symm a5))
      have a8 : (GeoLib.sameSide B P (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.out_same_side D C B P (GeoLib.Builtins.coll_of_onLine_lineOf h_P_1) n4 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 h11)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2))))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear B D A C a4).2)))))
      have a9 : (GeoLib.sameSide A P (EuclidGeom.lineOf C D)) := (GeoLib.Statements.out_same_side C D A P (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2) a2 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_13 c1)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 h11))))
      have a10 : (GeoLib.sameSide A B (EuclidGeom.lineOf C D)) := (GeoLib.Statements.same_side_transitive P A B (EuclidGeom.lineOf C D) (GeoLib.Builtins.sameSide_symm a9) (GeoLib.Builtins.sameSide_symm a8))
      have a11 : (GeoLib.gt (EuclidGeom.angMeasure B A D) (EuclidGeom.angMeasure B C D)) := (GeoLib.Statements.interior_point_angle_greater C B D A (GeoLib.Builtins.eqangle_ne_12 h9) (Ne.symm (GeoLib.Builtins.eqangle_ne_23 h9)) (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm a7)) (GeoLib.Builtins.sameSide_symm a4) (GeoLib.Builtins.sameSide_symm a10))
      exact False.elim (by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos a11
        have h_z_ : ((EuclidGeom.angMeasure B A D) - (EuclidGeom.angMeasure B C D)) = (0 : ℝ) := by
          have h9 := GeoLib.Builtins.eqangle_eq h9
          linear_combination (1 : ℝ) * h9
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)
    · have b0 : (GeoLib.between B A D) := by
        have h_sub := p1
        have h_eq_ := c2
        unfold GeoLib.same_point at h_eq_
        first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
      have b1 : (GeoLib.ncoll B C D) := (proof_collinear_point_off_line C D B B (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11))) (GeoLib.Builtins.between_coll b0) qe)) (GeoLib.Builtins.coll_refl_13 B C) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.eqangle_ne_45 h9)))
      have b2 : ((EuclidGeom.angMeasure D A B) = (180 : ℝ)) := (GeoLib.Statements.straight_angle_between D A B (GeoLib.Builtins.between_symm b0))
      have b3 : ((EuclidGeom.angMeasure B C D) = (180 : ℝ)) := by
        have h9 := GeoLib.Builtins.eqangle_eq h9
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at h9
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at b2
        try rw [GeoLib.Builtins.angMeasure_comm D A B]
        linear_combination (-1 : ℝ) * h9 + (1 : ℝ) * b2
      have b4 : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure B C D)) := ((GeoLib.Statements.noncollinear_angle_range B C D b1)).2
      exact False.elim (GeoLib.Builtins.gt_eq_false b4 (Eq.symm b3))
    · have g5 : (¬ (GeoLib.between C A P)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.between_unique_middle A P C c3)).1)
      have g6 : (¬ (GeoLib.between A C P)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.between_unique_middle C P A (GeoLib.Builtins.between_symm c3))).1)
      have h1 : (GeoLib.sameSide D P (EuclidGeom.lineOf B C)) := (GeoLib.Statements.out_same_side B C D P (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_1)) n3 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2))))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 h11)) (GeoLib.Builtins.between_symm c3))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_1))) (Ne.symm qe)))))
      have h2 : (GeoLib.sameSide A P (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.out_same_side C B A P (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2) g6 (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.between_ne_23 c3))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)))))
      have h3 : (GeoLib.sameSide A D (EuclidGeom.lineOf B C)) := (GeoLib.Statements.same_side_transitive P A D (EuclidGeom.lineOf B C) (GeoLib.Builtins.sameSide_symm h2) (GeoLib.Builtins.sameSide_symm h1))
      have h4 : (GeoLib.same_side_interior A B C B C D (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.same_side_interior_swap_2 (GeoLib.Statements.same_side_interior_from_position A B C D C B (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h9)) (Ne.symm (GeoLib.Builtins.eqangle_ne_56 h9)) (GeoLib.Builtins.coll_refl_23 B C) (GeoLib.Builtins.coll_refl_13 B C) h3 (GeoLib.Builtins.not_between_self C B) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.eqangle_ne_45 h9)) (GeoLib.Builtins.not_between_self B C) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h9)))))
      have h5 : (GeoLib.sameSide D P (EuclidGeom.lineOf A B)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.out_same_side B A D P (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_1)) n3 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2))))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 h11) c3)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_1))) (Ne.symm qe))))))
      have h6 : (GeoLib.sameSide C P (EuclidGeom.lineOf A B)) := (GeoLib.Statements.out_same_side A B C P (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2)) g5 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_12 c3)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)))
      have h7 : (GeoLib.sameSide C D (EuclidGeom.lineOf A B)) := (GeoLib.Statements.same_side_transitive P C D (EuclidGeom.lineOf A B) (GeoLib.Builtins.sameSide_symm h6) (GeoLib.Builtins.sameSide_symm h5))
      have h8 : (GeoLib.same_side_interior A B C B A D (EuclidGeom.lineOf A B)) := (GeoLib.Builtins.same_side_interior_line_comm (GeoLib.Builtins.same_side_interior_swap_2 (GeoLib.Builtins.same_side_interior_swap_1 (GeoLib.Statements.same_side_interior_from_position C B A D A B (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h9)) (Ne.symm (GeoLib.Builtins.eqangle_ne_23 h9)) (GeoLib.Builtins.coll_refl_23 B A) (GeoLib.Builtins.coll_refl_13 B A) (GeoLib.Builtins.sameSide_line_comm h7) (GeoLib.Builtins.not_between_self A B) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.eqangle_ne_12 h9)) (GeoLib.Builtins.not_between_self B A) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h9)))))))
      have m1 : (¬ (GeoLib.sameSide A C (EuclidGeom.lineOf B P))) := (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Statements.segment_crosses_line_opposite_side A P C B c3 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear A B D P h5).2))))
      have m2 : (¬ (GeoLib.sameSide A C (EuclidGeom.lineOf B D))) := (GeoLib.Statements.opposite_side_line_extend A C B P D (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2)))) m1 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_1)) (GeoLib.Builtins.ne_gt_segLen_zero qe))
      have s0 : (¬ (GeoLib.sameSide_inclusive A C (EuclidGeom.lineOf B D))) := (GeoLib.Statements.opposite_side_strict A C B D m2 ((GeoLib.Statements.same_side_noncollinear A B D P h5).1) (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear B C D P h1).1)))
      have s1 : (((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C D)) + (EuclidGeom.angMeasure C D A)) + (EuclidGeom.angMeasure D A B)) = (360 : ℝ)) := (proof_quadrilateral_angle_sum A B C D (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h9)) (GeoLib.Builtins.eqangle_ne_23 h9) (GeoLib.Builtins.eqangle_ne_45 h9) (GeoLib.Builtins.eqangle_ne_56 h9) s0 h11)
      have s2 : (((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure D A B)) = (180 : ℝ)) := by
        have h9 := GeoLib.Builtins.eqangle_eq h9
        have h10 := GeoLib.Builtins.eqangle_eq h10
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at s1
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at h9
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at h10
        try rw [GeoLib.Builtins.angMeasure_comm C D A]
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at s1
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at h9
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at h10
        try rw [GeoLib.Builtins.angMeasure_comm D A B]
        linear_combination ((1 : ℝ) / (2 : ℝ)) * s1 + ((1 : ℝ) / (2 : ℝ)) * h9 + ((1 : ℝ) / (2 : ℝ)) * h10
      have s3 : (((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C D)) = (180 : ℝ)) := by
        have h9 := GeoLib.Builtins.eqangle_eq h9
        have h10 := GeoLib.Builtins.eqangle_eq h10
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at s1
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at h9
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at h10
        try rw [GeoLib.Builtins.angMeasure_comm C D A]
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at s1
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at h9
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at h10
        try rw [GeoLib.Builtins.angMeasure_comm D A B]
        linear_combination ((1 : ℝ) / (2 : ℝ)) * s1 + ((-1 : ℝ) / (2 : ℝ)) * h9 + ((1 : ℝ) / (2 : ℝ)) * h10
      have s4 : (GeoLib.para_strict (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (proof_parallel_judgment_same_side_interior D A B C B A (GeoLib.Builtins.same_side_interior_swap_2 (GeoLib.Builtins.same_side_interior_swap_1 (GeoLib.Builtins.same_side_interior_symm h8))) (by have h_ac_ := s2; rw [add_comm] at h_ac_; rw [GeoLib.Builtins.angMeasure_comm A B C] at h_ac_; exact h_ac_) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear A B D P h5).1))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)))))))
      have s5 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.para_strict_line_comm_right (proof_parallel_judgment_same_side_interior A B C D C B (GeoLib.Builtins.same_side_interior_swap_2 h4) (by have h_ac_ := s3; rw [GeoLib.Builtins.angMeasure_comm B C D] at h_ac_; exact h_ac_) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear B C D P h1).1)))))
      have s6 : (GeoLib.parallelogram A B C D) := (GeoLib.Statements.parallelogram_def_intro A B C D s5 (GeoLib.Builtins.para_strict_symm s4) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)))
      exact s6
    · have e0 : (GeoLib.between B C D) := by
        have h_sub := p1
        have h_eq_ := c4
        unfold GeoLib.same_point at h_eq_
        first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
      have e1 : (GeoLib.ncoll A B D) := (proof_collinear_point_off_line B D A A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)) (GeoLib.Builtins.between_coll e0) qe))) (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h9))))
      have e2 : ((EuclidGeom.angMeasure B C D) = (180 : ℝ)) := (GeoLib.Statements.straight_angle_between B C D e0)
      have e3 : ((EuclidGeom.angMeasure D A B) = (180 : ℝ)) := by
        have h9 := GeoLib.Builtins.eqangle_eq h9
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at h9
        try rw [GeoLib.Builtins.angMeasure_comm D A B] at e2
        try rw [GeoLib.Builtins.angMeasure_comm D A B]
        linear_combination (1 : ℝ) * h9 + (1 : ℝ) * e2
      have e4 : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure B A D)) := ((GeoLib.Statements.noncollinear_angle_range B A D (GeoLib.Builtins.ncoll_swap_12 e1))).2
      exact False.elim (GeoLib.Builtins.gt_eq_false e4 (Eq.trans (Eq.symm e3) (GeoLib.Builtins.angMeasure_comm D A B)))
    · have f1 : (¬ (GeoLib.between C A P)) := ((GeoLib.Statements.between_unique_middle A C P c5)).1
      have f2 : (¬ (GeoLib.between A P C)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.between_unique_middle P C A (GeoLib.Builtins.between_symm c5))).1)
      have f3 : (GeoLib.sameSide A C (EuclidGeom.lineOf B P)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.out_same_side P B A C (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2)) f2 (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.between_ne_23 c5))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11) (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2) (GeoLib.Builtins.between_ne_13 c5))))))
      have f4 : (GeoLib.sameSide A C (EuclidGeom.lineOf B D)) := (GeoLib.Statements.same_side_line_extend A C B P D f3 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_1)) (GeoLib.Builtins.ne_gt_segLen_zero qe))
      have f5 : (GeoLib.sameSide D P (EuclidGeom.lineOf A B)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.out_same_side B A D P (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_1)) n3 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2))))) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear B D A C f4).1))))
      have f6 : (GeoLib.sameSide C P (EuclidGeom.lineOf A B)) := (GeoLib.Statements.out_same_side A B C P (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2)) f1 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_13 c5)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 h11)))
      have f7 : (GeoLib.sameSide C D (EuclidGeom.lineOf A B)) := (GeoLib.Statements.same_side_transitive P C D (EuclidGeom.lineOf A B) (GeoLib.Builtins.sameSide_symm f6) (GeoLib.Builtins.sameSide_symm f5))
      have f8 : (GeoLib.sameSide B P (EuclidGeom.lineOf A D)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.out_same_side D A B P (GeoLib.Builtins.coll_of_onLine_lineOf h_P_1) n4 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 h11)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2))))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear B D A C f4).1)))))
      have f9 : (GeoLib.sameSide C P (EuclidGeom.lineOf A D)) := (GeoLib.Statements.out_same_side A D C P (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_P_2)) f1 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_13 c5)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_2 h11)))
      have f10 : (GeoLib.sameSide B C (EuclidGeom.lineOf A D)) := (GeoLib.Statements.same_side_transitive P B C (EuclidGeom.lineOf A D) (GeoLib.Builtins.sameSide_symm f8) (GeoLib.Builtins.sameSide_symm f9))
      have f11 : (GeoLib.gt (EuclidGeom.angMeasure B C D) (EuclidGeom.angMeasure B A D)) := (GeoLib.Statements.interior_point_angle_greater A B D C (GeoLib.Builtins.eqangle_ne_45 h9) (Ne.symm (GeoLib.Builtins.eqangle_ne_56 h9)) (GeoLib.Builtins.sameSide_symm f7) f4 f10)
      exact False.elim (by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos f11
        have h_z_ : ((EuclidGeom.angMeasure B C D) - (EuclidGeom.angMeasure B A D)) = (0 : ℝ) := by
          have h9 := GeoLib.Builtins.eqangle_eq h9
          linear_combination (-1 : ℝ) * h9
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)

theorem proof_parallelogram_judgment_two_pairs_cong {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.cong A B C D))
    (h3 : (GeoLib.cong B C A D))
    (h4 : (¬ (GeoLib.sameSide B D (EuclidGeom.lineOf A C))))
    : (GeoLib.parallelogram A B C D) := by
    have s0 : (GeoLib.cong A C A C) := GeoLib.Builtins.segment_reflexive A C
    have s1 : (GeoLib.congtri A B C C D A) := (proof_congruent_triangle_judgment_sss A B C C D A h1 h2 (GeoLib.Builtins.cong_swap_rhs h3) (GeoLib.Builtins.cong_swap_rhs s0))
    have s2 : (GeoLib.eqangle A C D B A C) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 C A D A C B (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h1)) (GeoLib.Builtins.cong_ne_right h2 (GeoLib.Builtins.ncoll_ne_12 h1)) (GeoLib.Builtins.ncoll_ne_13 h1) (GeoLib.Builtins.ncoll_ne_12 h1) (GeoLib.Builtins.congtri_swap_23 (GeoLib.Builtins.congtri_symm s1))))
    have p1 : (GeoLib.alternate_interior A C D B A C (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Statements.alternate_interior_on_segment D C A B (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Builtins.not_sameSide_symm h4)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.congtri_ncoll_right s1)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)))))
    have s3 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (proof_parallel_judgment_alternate_interior_angle B A C D C A (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Builtins.alternate_interior_symm p1)) (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_symm s2)) (GeoLib.Builtins.ncoll_swap_12 h1) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.congtri_ncoll_right s1))))))
    have s2b : (GeoLib.eqangle A C B C A D) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 C A B A C D (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h1)) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)) (GeoLib.Builtins.ncoll_ne_13 h1) (GeoLib.Builtins.cong_ne_right h3 (GeoLib.Builtins.ncoll_ne_23 h1)) (GeoLib.Builtins.congtri_swap_12 (GeoLib.Builtins.congtri_swap_23 s1)))
    have p2 : (GeoLib.alternate_interior A C B C A D (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Statements.alternate_interior_on_segment B C A D (GeoLib.Builtins.not_sameSide_line_comm h4) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.congtri_ncoll_right s1))))
    have s3b : (GeoLib.para_strict (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.para_strict_line_comm_left (proof_parallel_judgment_alternate_interior_angle D A C B C A (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Builtins.alternate_interior_swap_1 (GeoLib.Builtins.alternate_interior_symm p2))) (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_symm s2b))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.congtri_ncoll_right s1))) (GeoLib.Builtins.ncoll_swap_12 h1)))
    have s4 : (GeoLib.parallelogram A B C D) := (GeoLib.Statements.parallelogram_def_intro A B C D s3 (GeoLib.Builtins.para_strict_symm s3b) h1)
    exact s4

theorem proof_perpendicular_to_same_line_parallel {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (R : Pt) (S : Pt) (T : Pt)
    (h1 : (GeoLib.perp (EuclidGeom.lineOf P R) (EuclidGeom.lineOf P S)))
    (h2 : (GeoLib.perp (EuclidGeom.lineOf S T) (EuclidGeom.lineOf P S)))
    (h3 : (GeoLib.ncoll P S R))
    (h4 : (GeoLib.ncoll P S T))
    : (GeoLib.para_strict (EuclidGeom.lineOf P R) (EuclidGeom.lineOf S T)) := by
    obtain ⟨S2, h_S2⟩ := GeoLib.Builtins.exists_extend P S (GeoLib.Builtins.perp_line_ne_right h1)
    obtain ⟨P2, h_P2⟩ := GeoLib.Builtins.exists_extend S P (Ne.symm (GeoLib.Builtins.perp_line_ne_right h1))
    have s1 : ((EuclidGeom.angMeasure R P S) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 R P S P (GeoLib.Builtins.perp_line_ne_right h1) (GeoLib.Builtins.perp_line_comm_right h1) (GeoLib.Builtins.coll_refl_23 S P))
    by_cases h_em : (GeoLib.sameSide R T (EuclidGeom.lineOf P S))
    · have c1 := h_em
      have k1 : (GeoLib.corresponding R P S S2 S T (EuclidGeom.lineOf P S)) := (GeoLib.Builtins.corresponding_swap_2 (GeoLib.Statements.corresponding_from_position R P S T S S2 (GeoLib.Builtins.coll_refl_23 P S) (GeoLib.Builtins.between_coll h_S2) c1 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h3)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h4)) (GeoLib.Builtins.not_between_self S P) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.perp_line_ne_right h1)) h_S2))
      have k2 : ((EuclidGeom.angMeasure T S S2) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 T S S2 P (GeoLib.Builtins.between_ne_23 h_S2) (GeoLib.Builtins.perp_coll_replace_right h2 (GeoLib.Builtins.between_coll h_S2) (GeoLib.Builtins.coll_refl_13 P S) (Ne.symm (GeoLib.Builtins.between_ne_13 h_S2))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h_S2)))))
      have k3 : (GeoLib.eqangle R P S S2 S T) := by
        refine ⟨(Ne.symm (GeoLib.Builtins.perp_line_ne_left h1)), (GeoLib.Builtins.perp_line_ne_right h1), (Ne.symm (GeoLib.Builtins.between_ne_23 h_S2)), (GeoLib.Builtins.perp_line_ne_left h2), ?_⟩
        try rw [GeoLib.Builtins.angMeasure_comm T S S2] at s1
        try rw [GeoLib.Builtins.angMeasure_comm T S S2] at k2
        try rw [GeoLib.Builtins.angMeasure_comm T S S2]
        linear_combination (1 : ℝ) * s1 + (-1 : ℝ) * k2
      have k4 : (GeoLib.para_strict (EuclidGeom.lineOf P R) (EuclidGeom.lineOf S T)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Statements.parallel_judgment_corresponding_angle R P S T S S2 (GeoLib.Builtins.corresponding_swap_2 k1) (GeoLib.Builtins.eqangle_swap_rhs k3) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h3)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h4)))))
      exact k4
    · have c2 := h_em
      have a1 : (GeoLib.alternate_interior P S T R P S (EuclidGeom.lineOf P S)) := (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Statements.alternate_interior_on_segment T S P R (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Builtins.not_sameSide_symm c2)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h4))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3))))))
      have a2 : ((EuclidGeom.angMeasure T S P) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 T S P S (Ne.symm (GeoLib.Builtins.perp_line_ne_right h1)) h2 (GeoLib.Builtins.coll_refl_23 P S))
      have a3 : (GeoLib.eqangle P S T R P S) := by
        refine ⟨(GeoLib.Builtins.perp_line_ne_right h1), (GeoLib.Builtins.perp_line_ne_left h2), (Ne.symm (GeoLib.Builtins.perp_line_ne_left h1)), (GeoLib.Builtins.perp_line_ne_right h1), ?_⟩
        try rw [GeoLib.Builtins.angMeasure_comm T S P] at s1
        try rw [GeoLib.Builtins.angMeasure_comm T S P] at a2
        try rw [GeoLib.Builtins.angMeasure_comm T S P]
        linear_combination (-1 : ℝ) * s1 + (1 : ℝ) * a2
      have a4 : (GeoLib.para_strict (EuclidGeom.lineOf P R) (EuclidGeom.lineOf S T)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (proof_parallel_judgment_alternate_interior_angle R P S T S P (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Builtins.alternate_interior_symm a1)) (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_symm a3)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h3)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h4)))))
      exact a4

theorem proof_rectangle_four_right_angles_judgment {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)))
    (h2 : (GeoLib.perp (EuclidGeom.lineOf B C) (EuclidGeom.lineOf C D)))
    (h3 : (GeoLib.perp (EuclidGeom.lineOf C D) (EuclidGeom.lineOf A D)))
    (h4 : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf A B)))
    (h5 : (GeoLib.ncoll A B C))
    (h6 : (GeoLib.ncoll B C D))
    (h7 : (GeoLib.ncoll C D A))
    (h8 : (GeoLib.ncoll D A B))
    : (GeoLib.rectangle A B C D) := by
    have p1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.para_strict_line_comm_left (proof_perpendicular_to_same_line_parallel B A C D (GeoLib.Builtins.perp_line_comm_left h1) (GeoLib.Builtins.perp_symm h2) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h5)) h6))
    have p2 : (GeoLib.para_strict (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (proof_perpendicular_to_same_line_parallel D A C B (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm h3))) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left h2)) (GeoLib.Builtins.ncoll_swap_12 h7) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h6))))))
    have p3 : (GeoLib.parallelogram A B C D) := (GeoLib.Statements.parallelogram_def_intro A B C D p1 (GeoLib.Builtins.para_strict_symm p2) h5)
    have s1 : (GeoLib.rectangle A B C D) := GeoLib.Builtins.rectangle_def_intro_builtin p3 h1
    exact s1

theorem proof_rhombus_four_sides_judgment {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.convex_quad A B C D))
    (h2 : (GeoLib.cong A B B C))
    (h3 : (GeoLib.cong B C C D))
    (h4 : (GeoLib.cong C D A D))
    : (GeoLib.rhombus A B C D) := by
    have s1 : (GeoLib.cong A B C D) := by
      unfold GeoLib.cong at ⊢ h2 h3
      linear_combination (1 : ℝ) * h2 + (1 : ℝ) * h3
    have s2 : (GeoLib.cong A D B C) := by
      unfold GeoLib.cong at ⊢ h3 h4
      linear_combination (-1 : ℝ) * h3 + (-1 : ℝ) * h4
    have s3 : (GeoLib.parallelogram A B C D) := (proof_parallelogram_judgment_two_pairs_cong A B C D (GeoLib.Builtins.convexQuad_ncoll_123 h1) s1 (GeoLib.Builtins.cong_symm s2) (GeoLib.Builtins.convexQuad_not_sameSide_24_13 h1))
    have s4 : (GeoLib.rhombus A B C D) := (proof_rhombus_def_intro A B C D s3 h2)
    exact s4

theorem proof_right_triangle_area {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (H : Pt) (B : Pt)
    (h1 : (GeoLib.perp (EuclidGeom.lineOf A H) (EuclidGeom.lineOf B H)))
    : ((EuclidGeom.triArea A H B) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen H B)) / (2 : ℝ))) := by
    obtain ⟨M, h_M⟩ := GeoLib.Builtins.exists_midpoint A B
    obtain ⟨Q, h_Q⟩ := GeoLib.Builtins.exists_reflect_point H M
    have s0a : ((EuclidGeom.angMeasure A H B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 A H B H (Ne.symm (GeoLib.Builtins.perp_line_ne_right h1)) (GeoLib.Builtins.perp_line_comm_left h1) (GeoLib.Builtins.coll_refl_23 B H))
    have s0b : (GeoLib.gt (EuclidGeom.angMeasure A H B) (0 : ℝ)) := by
      have h_diff : ((EuclidGeom.angMeasure A H B) - (0 : ℝ)) = (90 : ℝ) := by
        linear_combination (1 : ℝ) * s0a
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have s0c : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure A H B)) := by
      have h_diff : ((180 : ℝ) - (EuclidGeom.angMeasure A H B)) = (90 : ℝ) := by
        linear_combination (-1 : ℝ) * s0a
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have s0d : (GeoLib.ncoll A B H) := (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Statements.angle_range_noncollinear A H B s0b s0c))
    have s1 : (GeoLib.parallelogram A H B Q) := (proof_parallelogram_judgment_diagonal_bisect A H B Q M h_M h_Q (GeoLib.Builtins.right_angle_ncoll s0a))
    have s1b : (GeoLib.rectangle A H B Q) := GeoLib.Builtins.rectangle_def_intro_builtin s1 (GeoLib.Builtins.perp_line_comm_right h1)
    have s2 : ((EuclidGeom.quadArea A H B Q) = ((EuclidGeom.segLen A H) * (EuclidGeom.segLen H B))) := (GeoLib.Statements.area_rectangle A H B Q s1b)
    have p1 : (¬ (GeoLib.sameSide H Q (EuclidGeom.lineOf A M))) := (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Statements.segment_crosses_line_opposite_side H M Q A (GeoLib.Builtins.midp_between_of_ne h_Q (GeoLib.Builtins.quad_ne_13_parallelogram (GeoLib.Builtins.parallelogram_cycle s1))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll s0a)) (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll s0a)))))))
    have p2 : (¬ (GeoLib.sameSide H Q (EuclidGeom.lineOf A B))) := (GeoLib.Statements.opposite_side_line_extend H Q A M B (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle s1))))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_Q))))) p1 (GeoLib.Builtins.midp_coll h_M) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll s0a))))
    have s3 : ((EuclidGeom.quadArea A H B Q) = ((EuclidGeom.triArea A B Q) + (EuclidGeom.triArea A H B))) := by
      have h_raw := (GeoLib.Statements.area_additivity_diagonal A H B Q (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll s0a)) p2)
      try rw [GeoLib.Builtins.triArea_swap_23 A H B] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_23 A H B]
      linear_combination h_raw
    have s4 : (GeoLib.cong A H B Q) := ((proof_parallelogram_property_opposite_cong A H B Q s1)).1
    have s5 : (GeoLib.cong A Q B H) := ((proof_parallelogram_property_opposite_cong A Q B H (GeoLib.Builtins.parallelogram_rev s1))).1
    have s5b : (GeoLib.cong A B A B) := by
      unfold GeoLib.cong at ⊢
      first | done | linear_combination
    have s6 : (GeoLib.congtri A B H B A Q) := (proof_congruent_triangle_judgment_sss A B H B A Q (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll s0a)) (GeoLib.Builtins.cong_swap_rhs s5b) (GeoLib.Builtins.cong_symm s5) s4)
    have s7 : ((EuclidGeom.triArea A H B) = (EuclidGeom.triArea B Q A)) := (GeoLib.Statements.area_invariance A H B B Q A (GeoLib.Builtins.congtri_swap_23 s6))
    have s8 : ((EuclidGeom.triArea A H B) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen H B)) / (2 : ℝ))) := by
      try rw [GeoLib.Builtins.segLen_comm H B] at s2
      try rw [GeoLib.Builtins.segLen_comm H B] at s3
      try rw [GeoLib.Builtins.segLen_comm H B] at s7
      try rw [GeoLib.Builtins.segLen_comm H B]
      try rw [GeoLib.Builtins.triArea_swap_23 A H B] at s2
      try rw [GeoLib.Builtins.triArea_swap_23 A H B] at s3
      try rw [GeoLib.Builtins.triArea_swap_23 A H B] at s7
      try rw [GeoLib.Builtins.triArea_swap_23 A H B]
      try rw [GeoLib.Builtins.triArea_swap_23 B Q A] at s2
      try rw [GeoLib.Builtins.triArea_swap_23 B Q A] at s3
      try rw [GeoLib.Builtins.triArea_swap_23 B Q A] at s7
      try rw [GeoLib.Builtins.triArea_swap_23 B Q A]
      try rw [GeoLib.Builtins.triArea_swap_12 B A Q] at s2
      try rw [GeoLib.Builtins.triArea_swap_12 B A Q] at s3
      try rw [GeoLib.Builtins.triArea_swap_12 B A Q] at s7
      try rw [GeoLib.Builtins.triArea_swap_12 B A Q]
      linear_combination ((1 : ℝ) / (2 : ℝ)) * s2 + ((-1 : ℝ) / (2 : ℝ)) * s3 + ((1 : ℝ) / (2 : ℝ)) * s7
    exact s8

theorem proof_triangle_area_base_height {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (H : Pt)
    (h1 : (GeoLib.coll B C H))
    (h2 : (GeoLib.perp (EuclidGeom.lineOf A H) (EuclidGeom.lineOf B C)))
    : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := by
    rcases GeoLib.Builtins.coll_five_positions h1 (GeoLib.Builtins.perp_line_ne_right h2) with c1 | c2 | c3 | c4 | c5
    · have k1 : ((EuclidGeom.triArea A H C) = ((EuclidGeom.triArea A B C) + (EuclidGeom.triArea A H B))) := by
        have h_raw := (GeoLib.Statements.area_additivity_cevian A H C B (GeoLib.Builtins.between_symm c1))
        try rw [GeoLib.Builtins.triArea_swap_23 A H B] at h_raw
        try rw [GeoLib.Builtins.triArea_swap_23 A H B]
        try rw [GeoLib.Builtins.triArea_swap_23 A H C] at h_raw
        try rw [GeoLib.Builtins.triArea_swap_23 A H C]
        linear_combination h_raw
      have k2 : ((EuclidGeom.triArea A H B) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen H B)) / (2 : ℝ))) := (proof_right_triangle_area A H B (GeoLib.Builtins.perp_coll_replace_right h2 (GeoLib.Builtins.coll_refl_13 B C) h1 (GeoLib.Builtins.between_ne_23 c1)))
      have k3 : ((EuclidGeom.triArea A H C) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen H C)) / (2 : ℝ))) := (proof_right_triangle_area A H C (GeoLib.Builtins.perp_coll_replace_right h2 (GeoLib.Builtins.coll_refl_23 B C) h1 (GeoLib.Builtins.between_ne_13 c1)))
      have k4 : (((EuclidGeom.segLen B C) + (EuclidGeom.segLen H B)) = (EuclidGeom.segLen H C)) := by
        have h_raw := (GeoLib.Statements.segment_sum_split C B H (GeoLib.Builtins.between_to_inclusive c1))
        try rw [GeoLib.Builtins.segLen_comm C B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm C B]
        try rw [GeoLib.Builtins.segLen_comm H B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm H B]
        try rw [GeoLib.Builtins.segLen_comm H C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm H C]
        linear_combination h_raw
      have k5 : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := by
        have h_sub_eq_ := k1
        try rw [GeoLib.Builtins.triArea_swap_23 A H B] at h_sub_eq_
        try rw [GeoLib.Builtins.triArea_swap_23 A H C] at h_sub_eq_
        try rw [h_sub_eq_]
        have h_sc_0 := k2
        try rw [GeoLib.Builtins.segLen_comm H B] at h_sc_0
        try rw [GeoLib.Builtins.triArea_swap_23 A H B] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm H B] at h_sc_0
        try rw [GeoLib.Builtins.triArea_swap_23 A H B] at h_sc_0
        have h_sc_1 := k3
        try rw [GeoLib.Builtins.segLen_comm H C] at h_sc_1
        try rw [GeoLib.Builtins.triArea_swap_23 A H C] at h_sc_1
        try rw [h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm H C] at h_sc_1
        try rw [GeoLib.Builtins.triArea_swap_23 A H B] at h_sc_1
        have h_sc_2 := k4
        try rw [GeoLib.Builtins.segLen_comm H B] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm H C] at h_sc_2
        try rw [h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm H B] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm H C] at h_sc_2
        linear_combination ((-1 : ℝ)) * h_sc_0 + ((1 : ℝ)) * h_sc_1 + (((-1 / 2 : ℝ) * (EuclidGeom.segLen A H))) * h_sc_2
      exact k5
    · have m1 : ((EuclidGeom.triArea A H C) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen H C)) / (2 : ℝ))) := (proof_right_triangle_area A H C (GeoLib.Builtins.perp_coll_replace_right h2 (GeoLib.Builtins.coll_refl_23 B C) h1 (Ne.symm (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm c2) (GeoLib.Builtins.perp_line_ne_right h2)))))
      have m3 : (GeoLib.cong A B A H) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Statements.length_same_point_extend B H A c2)))
      have m2 : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := by
        have h_z_0 := GeoLib.Builtins.same_point_segLen_zero c2
        have h_speq_1 : B = H := c2
        have h_speqs_2 : H = B := c2.symm
        have h_self_3 := GeoLib.Builtins.segLen_self H
        have h_sp_4 := m3
        rw [h_speq_1] at h_sp_4
        have h_sp_6 := h_z_0
        rw [h_speq_1] at h_sp_6
        have h_sp_8 := m1
        rw [h_speqs_2] at h_sp_8
        have h_sp_10 := m3
        rw [h_speqs_2] at h_sp_10
        have h_sp_12 := h_z_0
        rw [h_speqs_2] at h_sp_12
        have h_sub_eq_ := m1
        try rw [GeoLib.Builtins.segLen_comm H C] at h_sub_eq_
        try rw [GeoLib.Builtins.triArea_swap_23 A H C] at h_sub_eq_
        try rw [h_sub_eq_]
        have h_sc_0 := m3
        unfold GeoLib.cong at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        have h_sc_1 := h_sp_8
        try rw [h_sub_eq_] at h_sc_1
        linear_combination (((1 / 2 : ℝ) * (EuclidGeom.segLen B C))) * h_sc_0 + ((1 : ℝ)) * h_sc_1
      exact m2
    · have s1 : ((EuclidGeom.triArea A B C) = ((EuclidGeom.triArea A B H) + (EuclidGeom.triArea A H C))) := (GeoLib.Statements.area_additivity_cevian A B C H c3)
      have s2 : ((EuclidGeom.triArea A H B) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen H B)) / (2 : ℝ))) := (proof_right_triangle_area A H B (GeoLib.Builtins.perp_coll_replace_right h2 (GeoLib.Builtins.coll_refl_13 B C) h1 (GeoLib.Builtins.between_ne_12 c3)))
      have s3 : ((EuclidGeom.triArea A H C) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen H C)) / (2 : ℝ))) := (proof_right_triangle_area A H C (GeoLib.Builtins.perp_coll_replace_right h2 (GeoLib.Builtins.coll_refl_23 B C) h1 (Ne.symm (GeoLib.Builtins.between_ne_23 c3))))
      have s4 : (((EuclidGeom.segLen B H) + (EuclidGeom.segLen H C)) = (EuclidGeom.segLen B C)) := (GeoLib.Statements.segment_sum_split B H C (GeoLib.Builtins.between_to_inclusive c3))
      have s5 : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := by
        have h_sub_eq_ := s1
        try rw [GeoLib.Builtins.triArea_swap_23 A H C] at h_sub_eq_
        try rw [h_sub_eq_]
        have h_sc_0 := s2
        try rw [GeoLib.Builtins.segLen_comm H B] at h_sc_0
        try rw [GeoLib.Builtins.triArea_swap_23 A H B] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm H B] at h_sc_0
        try rw [GeoLib.Builtins.triArea_swap_23 A H B] at h_sc_0
        have h_sc_1 := s3
        try rw [GeoLib.Builtins.segLen_comm H C] at h_sc_1
        try rw [GeoLib.Builtins.triArea_swap_23 A H C] at h_sc_1
        try rw [h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm H C] at h_sc_1
        try rw [GeoLib.Builtins.triArea_swap_23 A H C] at h_sc_1
        have h_sc_2 := s4
        try rw [GeoLib.Builtins.segLen_comm H C] at h_sc_2
        try rw [h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm H C] at h_sc_2
        try rw [GeoLib.Builtins.triArea_swap_23 A H C]
        linear_combination ((1 : ℝ)) * h_sc_0 + ((1 : ℝ)) * h_sc_1 + (((1 / 2 : ℝ) * (EuclidGeom.segLen A H))) * h_sc_2
      exact s5
    · have n1 : ((EuclidGeom.triArea A H B) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen H B)) / (2 : ℝ))) := (proof_right_triangle_area A H B (GeoLib.Builtins.perp_coll_replace_right h2 (GeoLib.Builtins.coll_refl_13 B C) h1 (Ne.symm (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm c4) (Ne.symm (GeoLib.Builtins.perp_line_ne_right h2))))))
      have n3 : (GeoLib.cong A C A H) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Statements.length_same_point_extend C H A c4)))
      have n2 : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := by
        have h_z_0 := GeoLib.Builtins.same_point_segLen_zero c4
        have h_speq_1 : C = H := c4
        have h_speqs_2 : H = C := c4.symm
        have h_self_3 := GeoLib.Builtins.segLen_self H
        have h_sp_4 := n3
        rw [h_speq_1] at h_sp_4
        have h_sp_6 := h_z_0
        rw [h_speq_1] at h_sp_6
        have h_sp_8 := n1
        rw [h_speqs_2] at h_sp_8
        have h_sp_10 := n3
        rw [h_speqs_2] at h_sp_10
        have h_sp_12 := h_z_0
        rw [h_speqs_2] at h_sp_12
        have h_sub_eq_ := n1
        try rw [GeoLib.Builtins.segLen_comm H B] at h_sub_eq_
        try rw [GeoLib.Builtins.triArea_swap_23 A H B] at h_sub_eq_
        try rw [h_sub_eq_]
        have h_sc_0 := n3
        unfold GeoLib.cong at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        have h_sc_1 := h_sp_8
        try rw [GeoLib.Builtins.segLen_comm C B] at h_sc_1
        try rw [GeoLib.Builtins.triArea_swap_23 A C B] at h_sc_1
        try rw [h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm C B] at h_sc_1
        try rw [GeoLib.Builtins.triArea_swap_23 A C B] at h_sc_1
        linear_combination (((1 / 2 : ℝ) * (EuclidGeom.segLen B C))) * h_sc_0 + ((1 : ℝ)) * h_sc_1
      exact n2
    · have e1 : ((EuclidGeom.triArea A B H) = ((EuclidGeom.triArea A B C) + (EuclidGeom.triArea A C H))) := (GeoLib.Statements.area_additivity_cevian A B H C c5)
      have e2 : ((EuclidGeom.triArea A H B) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen H B)) / (2 : ℝ))) := (proof_right_triangle_area A H B (GeoLib.Builtins.perp_coll_replace_right h2 (GeoLib.Builtins.coll_refl_13 B C) h1 (GeoLib.Builtins.between_ne_13 c5)))
      have e3 : ((EuclidGeom.triArea A H C) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen H C)) / (2 : ℝ))) := (proof_right_triangle_area A H C (GeoLib.Builtins.perp_coll_replace_right h2 (GeoLib.Builtins.coll_refl_23 B C) h1 (GeoLib.Builtins.between_ne_23 c5)))
      have e4 : (((EuclidGeom.segLen B C) + (EuclidGeom.segLen C H)) = (EuclidGeom.segLen B H)) := (GeoLib.Statements.segment_sum_split B C H (GeoLib.Builtins.between_to_inclusive c5))
      have e5 : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A H) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := by
        have h_sub_eq_ := e1
        try rw [h_sub_eq_]
        have h_sc_0 := e2
        try rw [GeoLib.Builtins.segLen_comm H B] at h_sc_0
        try rw [GeoLib.Builtins.triArea_swap_23 A H B] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm H B] at h_sc_0
        have h_sc_1 := e3
        try rw [GeoLib.Builtins.segLen_comm H C] at h_sc_1
        try rw [GeoLib.Builtins.triArea_swap_23 A H C] at h_sc_1
        try rw [h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm H C] at h_sc_1
        try rw [GeoLib.Builtins.triArea_swap_23 A H C] at h_sc_1
        have h_sc_2 := e4
        try rw [h_sub_eq_] at h_sc_2
        linear_combination ((1 : ℝ)) * h_sc_0 + ((-1 : ℝ)) * h_sc_1 + (((-1 / 2 : ℝ) * (EuclidGeom.segLen A H))) * h_sc_2
      exact e5

theorem proof_parallel_equal_area {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (B : Pt) (C : Pt) (D : Pt) (E : Pt)
    (h1 : (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf D E)))
    : ((EuclidGeom.triArea B D E) = (EuclidGeom.triArea C D E)) := by
    obtain ⟨H1, h_H1_1, h_H1_2⟩ := GeoLib.Builtins.exists_foot B D E (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C (GeoLib.Builtins.para_strict_symm h1)).1)))
    obtain ⟨H2, h_H2_1, h_H2_2⟩ := GeoLib.Builtins.exists_foot C D E (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C (GeoLib.Builtins.para_strict_symm h1)).2)))
    have s1 : ((EuclidGeom.triArea B D E) = (((EuclidGeom.segLen B H1) * (EuclidGeom.segLen D E)) / (2 : ℝ))) := (proof_triangle_area_base_height B D E H1 h_H1_1 h_H1_2)
    have s2 : ((EuclidGeom.triArea C D E) = (((EuclidGeom.segLen C H2) * (EuclidGeom.segLen D E)) / (2 : ℝ))) := (proof_triangle_area_base_height C D E H2 h_H2_1 h_H2_2)
    have h_cases_inline : (¬ (GeoLib.same_point H1 H2)) := by
      by_cases h_em : (GeoLib.same_point H1 H2)
      · have c1 := h_em
        have k1 : (GeoLib.perp (EuclidGeom.lineOf C H1) (EuclidGeom.lineOf D E)) := (GeoLib.Statements.perp_line_extend C H1 H1 E D (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C (GeoLib.Builtins.para_strict_symm h1)).2)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h_H1_1))) (by have h_sp_ := c1; unfold GeoLib.same_point at h_sp_; rw [h_sp_]; exact h_H2_2) (GeoLib.Builtins.coll_refl_23 C H1))
        have k2 : (GeoLib.coll B C H1) := (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Statements.perpendicular_unique H1 B C (EuclidGeom.lineOf D E) (GeoLib.Builtins.perp_line_comm_left h_H1_2) (GeoLib.Builtins.perp_line_comm_left k1))))
        have k3 : (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf D H1)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Statements.para_line_extend B C D E H1 (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E h1).1)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 k2)))) (GeoLib.Builtins.para_strict_line_comm_right h1) h_H1_1))
        have k4 : (GeoLib.ncoll B C H1) := ((GeoLib.Statements.para_strict_noncollinear B C H1 D (GeoLib.Builtins.para_strict_line_comm_right k3))).1
        exact False.elim (((GeoLib.Statements.para_strict_noncollinear B C D H1 k3).2) k2)
      · have c2 := h_em
        exact c2
    have n1 : ((EuclidGeom.angMeasure B H1 H2) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 B H1 H2 H1 h_cases_inline (GeoLib.Builtins.perp_coll_replace_right (GeoLib.Builtins.perp_line_comm_left h_H1_2) h_H2_1 h_H1_1 (Ne.symm h_cases_inline)) (GeoLib.Builtins.coll_refl_23 H2 H1))
    have n1a : (GeoLib.gt (EuclidGeom.angMeasure B H1 H2) (0 : ℝ)) := by
      have h_diff : ((EuclidGeom.angMeasure B H1 H2) - (0 : ℝ)) = (90 : ℝ) := by
        linear_combination (1 : ℝ) * n1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have n1b : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure B H1 H2)) := by
      have h_diff : ((180 : ℝ) - (EuclidGeom.angMeasure B H1 H2)) = (90 : ℝ) := by
        linear_combination (-1 : ℝ) * n1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have n2 : (GeoLib.ncoll B H1 H2) := (GeoLib.Statements.angle_range_noncollinear B H1 H2 n1a n1b)
    have n3 : ((EuclidGeom.angMeasure C H2 H1) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 C H2 H1 H2 (Ne.symm h_cases_inline) (GeoLib.Builtins.perp_coll_replace_right (GeoLib.Builtins.perp_line_comm_left h_H2_2) h_H1_1 h_H2_1 h_cases_inline) (GeoLib.Builtins.coll_refl_23 H1 H2))
    have n3a : (GeoLib.gt (EuclidGeom.angMeasure C H2 H1) (0 : ℝ)) := by
      have h_diff : ((EuclidGeom.angMeasure C H2 H1) - (0 : ℝ)) = (90 : ℝ) := by
        linear_combination (1 : ℝ) * n3
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have n3b : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure C H2 H1)) := by
      have h_diff : ((180 : ℝ) - (EuclidGeom.angMeasure C H2 H1)) = (90 : ℝ) := by
        linear_combination (-1 : ℝ) * n3
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have n4 : (GeoLib.ncoll C H1 H2) := (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Statements.angle_range_noncollinear C H2 H1 n3a n3b))
    have s3 : (GeoLib.para_strict (EuclidGeom.lineOf B H1) (EuclidGeom.lineOf C H2)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (proof_perpendicular_to_same_line_parallel H1 B H2 C (GeoLib.Builtins.perp_coll_replace_right (GeoLib.Builtins.perp_line_comm_left h_H1_2) h_H1_1 h_H2_1 h_cases_inline) (GeoLib.Builtins.perp_coll_replace_right (GeoLib.Builtins.perp_line_comm_left h_H2_2) h_H1_1 h_H2_1 h_cases_inline) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll n1))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll n3)))))))
    have s4 : (GeoLib.parallelogram B C H2 H1) := (GeoLib.Statements.parallelogram_def_intro B C H2 H1 (GeoLib.Builtins.para_strict_coll_replace_right h1 h_H2_1 h_H1_1 (Ne.symm h_cases_inline)) (GeoLib.Builtins.para_strict_symm s3) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear C H2 B H1 (GeoLib.Builtins.para_strict_symm s3)).1))))
    have s5 : (GeoLib.cong B H1 C H2) := (GeoLib.Builtins.cong_swap_rhs ((proof_parallelogram_property_opposite_cong B H1 H2 C (GeoLib.Builtins.parallelogram_rev s4))).1)
    have s6 : ((EuclidGeom.triArea B D E) = (EuclidGeom.triArea C D E)) := by
      have h_sub_eq_ := s1
      try rw [h_sub_eq_]
      have h_sc_0 := s2
      try rw [h_sub_eq_] at h_sc_0
      have h_sc_1 := s5
      unfold GeoLib.cong at h_sc_1
      try rw [h_sub_eq_] at h_sc_1
      linear_combination ((-1 : ℝ)) * h_sc_0 + (((1 / 2 : ℝ) * (EuclidGeom.segLen D E))) * h_sc_1
    exact s6

theorem proof_parallelogram_area_base_height {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (H : Pt)
    (h1 : (GeoLib.parallelogram A B C D))
    (h2 : (GeoLib.coll A B H))
    (h3 : (GeoLib.perp (EuclidGeom.lineOf C H) (EuclidGeom.lineOf A B)))
    : ((EuclidGeom.quadArea A B C D) = ((EuclidGeom.segLen A B) * (EuclidGeom.segLen C H))) := by
    have n0 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) := (GeoLib.Statements.parallelogram_def_c1 A B C D (GeoLib.Builtins.quad_ne_12_parallelogram h1) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle h1))) h1)
    have n1 : (GeoLib.ncoll A B C) := ((GeoLib.Statements.para_strict_noncollinear A B C D n0)).1
    have s1 : (¬ (GeoLib.sameSide B D (EuclidGeom.lineOf A C))) := (GeoLib.Statements.parallelogram_diagonal_opposite_side A B C D (GeoLib.Builtins.quad_ne_13_parallelogram h1) h1)
    have s2 : ((EuclidGeom.quadArea A B C D) = ((EuclidGeom.triArea A B C) + (EuclidGeom.triArea A C D))) := (GeoLib.Statements.area_additivity_diagonal A B C D (GeoLib.Builtins.quad_ne_13_parallelogram h1) s1)
    have s3 : (GeoLib.cong A B C D) := ((proof_parallelogram_property_opposite_cong A B C D h1)).1
    have s4 : (GeoLib.cong A D B C) := (GeoLib.Builtins.cong_swap_rhs ((proof_parallelogram_property_opposite_cong A D C B (GeoLib.Builtins.parallelogram_rev h1))).1)
    have s5 : (GeoLib.cong A C A C) := GeoLib.Builtins.segment_reflexive A C
    have s6 : (GeoLib.congtri A B C C D A) := (proof_congruent_triangle_judgment_sss A B C C D A (GeoLib.Builtins.parallelogram_ncoll_123 h1) s3 (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_symm s4)) (GeoLib.Builtins.cong_swap_rhs s5))
    have s7 : ((EuclidGeom.triArea A B C) = (EuclidGeom.triArea C D A)) := (GeoLib.Statements.area_invariance A B C C D A s6)
    have s8 : ((EuclidGeom.triArea C A B) = (((EuclidGeom.segLen A B) * (EuclidGeom.segLen C H)) / (2 : ℝ))) := by
      have h_raw := (proof_triangle_area_base_height C A B H h2 h3)
      try rw [GeoLib.Builtins.triArea_swap_12 C A B] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_12 C A B]
      try rw [GeoLib.Builtins.triArea_swap_23 A C B] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_23 A C B]
      linear_combination h_raw
    have s9 : ((EuclidGeom.quadArea A B C D) = ((EuclidGeom.segLen A B) * (EuclidGeom.segLen C H))) := by
      try rw [GeoLib.Builtins.triArea_swap_12 C A B] at s2
      try rw [GeoLib.Builtins.triArea_swap_12 C A B] at s7
      try rw [GeoLib.Builtins.triArea_swap_12 C A B] at s8
      try rw [GeoLib.Builtins.triArea_swap_12 C A B]
      try rw [GeoLib.Builtins.triArea_swap_23 A C B] at s2
      try rw [GeoLib.Builtins.triArea_swap_23 A C B] at s7
      try rw [GeoLib.Builtins.triArea_swap_23 A C B] at s8
      try rw [GeoLib.Builtins.triArea_swap_23 A C B]
      try rw [GeoLib.Builtins.triArea_swap_23 C D A] at s2
      try rw [GeoLib.Builtins.triArea_swap_23 C D A] at s7
      try rw [GeoLib.Builtins.triArea_swap_23 C D A] at s8
      try rw [GeoLib.Builtins.triArea_swap_23 C D A]
      try rw [GeoLib.Builtins.triArea_swap_12 C A D] at s2
      try rw [GeoLib.Builtins.triArea_swap_12 C A D] at s7
      try rw [GeoLib.Builtins.triArea_swap_12 C A D] at s8
      try rw [GeoLib.Builtins.triArea_swap_12 C A D]
      linear_combination (1 : ℝ) * s2 + (-1 : ℝ) * s7 + (2 : ℝ) * s8
    exact s9

theorem proof_quadrilateral_area_perp_diagonals {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (P : Pt)
    (h1 : (GeoLib.between A P C))
    (h2 : (GeoLib.between B P D))
    (h3 : (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B D)))
    : ((EuclidGeom.quadArea A B C D) = (((EuclidGeom.segLen A C) * (EuclidGeom.segLen B D)) / (2 : ℝ))) := by
    have s1 : (¬ (GeoLib.sameSide_inclusive B D (EuclidGeom.lineOf A C))) := ((GeoLib.Statements.perpendicular_crossing_strict_opposite B D A C P h2 h1 (GeoLib.Builtins.perp_symm h3))).1
    have s3 : ((EuclidGeom.quadArea A B C D) = ((EuclidGeom.triArea A B C) + (EuclidGeom.triArea A C D))) := (GeoLib.Statements.area_additivity_diagonal A B C D (GeoLib.Builtins.between_ne_13 h1) (GeoLib.Builtins.not_sameSide_of_not_inclusive s1))
    have s6 : (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B P)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_line_extend B D P C A (GeoLib.Builtins.between_ne_12 h2) (GeoLib.Builtins.perp_symm h3) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll h2))))
    have s7 : (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf D P)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_line_extend D B P C A (Ne.symm (GeoLib.Builtins.between_ne_23 h2)) (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm h3)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll h2)))))
    have s8 : ((EuclidGeom.triArea B A C) = (((EuclidGeom.segLen A C) * (EuclidGeom.segLen B P)) / (2 : ℝ))) := by
      have h_raw := (proof_triangle_area_base_height B A C P (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll h1)) (GeoLib.Builtins.perp_symm s6))
      try rw [GeoLib.Builtins.triArea_swap_12 B A C] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_12 B A C]
      linear_combination h_raw
    have s9 : ((EuclidGeom.triArea D A C) = (((EuclidGeom.segLen A C) * (EuclidGeom.segLen D P)) / (2 : ℝ))) := by
      have h_raw := (proof_triangle_area_base_height D A C P (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll h1)) (GeoLib.Builtins.perp_symm s7))
      try rw [GeoLib.Builtins.triArea_swap_12 D A C] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_12 D A C]
      try rw [GeoLib.Builtins.triArea_swap_23 A D C] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_23 A D C]
      linear_combination h_raw
    have s10 : (((EuclidGeom.segLen B P) + (EuclidGeom.segLen P D)) = (EuclidGeom.segLen B D)) := (GeoLib.Statements.segment_sum_split B P D (GeoLib.Builtins.between_to_inclusive h2))
    have s11 : ((EuclidGeom.quadArea A B C D) = (((EuclidGeom.segLen A C) * (EuclidGeom.segLen B D)) / (2 : ℝ))) := by
      have h_sub_eq_ := s3
      try rw [h_sub_eq_]
      have h_sc_0 := s8
      try rw [GeoLib.Builtins.triArea_swap_12 B A C] at h_sc_0
      try rw [h_sub_eq_] at h_sc_0
      try rw [GeoLib.Builtins.triArea_swap_12 B A C] at h_sc_0
      have h_sc_1 := s9
      try rw [GeoLib.Builtins.triArea_swap_12 D A C] at h_sc_1
      try rw [GeoLib.Builtins.triArea_swap_23 A D C] at h_sc_1
      try rw [h_sub_eq_] at h_sc_1
      try rw [GeoLib.Builtins.triArea_swap_12 D A C] at h_sc_1
      try rw [GeoLib.Builtins.triArea_swap_23 A D C] at h_sc_1
      have h_sc_2 := s10
      try rw [GeoLib.Builtins.segLen_comm P D] at h_sc_2
      try rw [h_sub_eq_] at h_sc_2
      try rw [GeoLib.Builtins.segLen_comm P D] at h_sc_2
      linear_combination ((1 : ℝ)) * h_sc_0 + ((1 : ℝ)) * h_sc_1 + (((1 / 2 : ℝ) * (EuclidGeom.segLen A C))) * h_sc_2
    exact s11

theorem proof_triangle_area_ratio_shared_base {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (D : Pt) (E : Pt)
    (h1 : (GeoLib.coll A D B))
    (h2 : (GeoLib.ncoll B D E))
    : (((EuclidGeom.triArea A D E) / (EuclidGeom.triArea B D E)) = ((EuclidGeom.segLen A D) / (EuclidGeom.segLen D B))) := by
    obtain ⟨H, h_H_1, h_H_2⟩ := GeoLib.Builtins.exists_foot E B D (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h2))
    have s2 : ((EuclidGeom.triArea B D E) = (((EuclidGeom.segLen D B) * (EuclidGeom.segLen E H)) / (2 : ℝ))) := by
      have h_raw := (proof_triangle_area_base_height E B D H h_H_1 h_H_2)
      try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
      try rw [GeoLib.Builtins.segLen_comm D B]
      try rw [GeoLib.Builtins.triArea_swap_12 E B D] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_12 E B D]
      try rw [GeoLib.Builtins.triArea_swap_23 B E D] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_23 B E D]
      linear_combination h_raw
    by_cases h_em : (GeoLib.same_point A D)
    · have c1 := h_em
      have a1 : (GeoLib.coll A D E) := (GeoLib.Statements.same_point_collinear A D E c1)
      have a2 : ((EuclidGeom.triArea A D E) = (0 : ℝ)) := (GeoLib.Statements.collinear_triangle_area_zero A D E a1)
      have a3 : ((EuclidGeom.segLen A D) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length A D c1)
      have a4 : (((EuclidGeom.triArea A D E) / (EuclidGeom.triArea B D E)) = (0 : ℝ)) := by
        have h_sub_eq_ := a2
        try rw [h_sub_eq_]
        first | done | linear_combination
      have a5 : (((EuclidGeom.segLen A D) / (EuclidGeom.segLen D B)) = (0 : ℝ)) := by
        have h_sub_eq_ := a3
        try rw [GeoLib.Builtins.segLen_comm D B]
        try rw [h_sub_eq_]
        try rw [GeoLib.Builtins.segLen_comm D B]
        first | done | linear_combination
      have a6 : (((EuclidGeom.triArea A D E) / (EuclidGeom.triArea B D E)) = ((EuclidGeom.segLen A D) / (EuclidGeom.segLen D B))) := by
        try rw [GeoLib.Builtins.segLen_comm D B] at a4
        try rw [GeoLib.Builtins.segLen_comm D B] at a5
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination (1 : ℝ) * a4 + (-1 : ℝ) * a5
      exact a6
    · have c2 := h_em
      have b9 : (¬ (GeoLib.same_point B D)) := ((GeoLib.Statements.ncoll_distinct B D E h2)).1
      have b0 : (GeoLib.gt (EuclidGeom.segLen B D) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B D (GeoLib.Builtins.ncoll_ne_12 h2))
      have b1 : (GeoLib.coll A D H) := (GeoLib.Builtins.coll_swap_12 (GeoLib.Statements.collinear_transitive D B A H (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h1)) (GeoLib.Builtins.coll_swap_12 h_H_1) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_12 h2)))))
      have b2 : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf E H)) := (GeoLib.Builtins.perp_line_comm_left (GeoLib.Statements.perp_line_extend D B A H E (Ne.symm c2) (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm h_H_2)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h1))))
      have s1 : ((EuclidGeom.triArea A D E) = (((EuclidGeom.segLen A D) * (EuclidGeom.segLen E H)) / (2 : ℝ))) := by
        have h_raw := (proof_triangle_area_base_height E A D H b1 (GeoLib.Builtins.perp_symm b2))
        try rw [GeoLib.Builtins.triArea_swap_12 E A D] at h_raw
        try rw [GeoLib.Builtins.triArea_swap_12 E A D]
        try rw [GeoLib.Builtins.triArea_swap_23 A E D] at h_raw
        try rw [GeoLib.Builtins.triArea_swap_23 A E D]
        linear_combination h_raw
      have s3 : (((EuclidGeom.triArea A D E) / (EuclidGeom.triArea B D E)) = ((EuclidGeom.segLen A D) / (EuclidGeom.segLen D B))) := by
        have h_nz_b_ := (show ((EuclidGeom.triArea B D E) ≠ 0) by have h_nz_eq_ := s2; have h_nz_r_ := (div_ne_zero (mul_ne_zero (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h2))) (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h2)) (GeoLib.Builtins.coll_swap_23 h_H_1))))) (by norm_num : (2 : ℝ) ≠ 0)); (try rw [GeoLib.Builtins.segLen_comm D B] at h_nz_eq_); (try rw [GeoLib.Builtins.segLen_comm D B] at h_nz_r_); exact h_nz_eq_.symm ▸ h_nz_r_)
        have h_nz_d_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h2)))
        try rw [GeoLib.Builtins.segLen_comm D B]
        rw [div_eq_div_iff h_nz_b_ h_nz_d_]
        try rw [GeoLib.Builtins.segLen_comm D B] at s1
        try rw [GeoLib.Builtins.segLen_comm D B] at s2
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination ((EuclidGeom.segLen B D)) * s1 + ((-(EuclidGeom.segLen A D))) * s2
      exact s3

theorem proof_parallel_lines_proportional_segments {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt)
    (h1 : (GeoLib.coll A D B))
    (h2 : (GeoLib.coll A E C))
    (h3 : (GeoLib.para_strict (EuclidGeom.lineOf D E) (EuclidGeom.lineOf B C)))
    (h4 : (GeoLib.ncoll A B C))
    : (GeoLib.eqratio A D B D A E C E) := by
    have n1 : (GeoLib.ncoll B D E) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3)).1))
    have n2 : (GeoLib.ncoll C D E) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E C B (GeoLib.Builtins.para_strict_line_comm_right h3))).1))
    have s1 : (((EuclidGeom.triArea A D E) / (EuclidGeom.triArea B D E)) = ((EuclidGeom.segLen A D) / (EuclidGeom.segLen D B))) := (proof_triangle_area_ratio_shared_base A B D E h1 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))))
    have s2 : (((EuclidGeom.triArea A D E) / (EuclidGeom.triArea C D E)) = ((EuclidGeom.segLen A E) / (EuclidGeom.segLen E C))) := by
      have h_raw := (proof_triangle_area_ratio_shared_base A C E D h2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)))))
      try rw [GeoLib.Builtins.segLen_comm E C] at h_raw
      try rw [GeoLib.Builtins.segLen_comm E C]
      try rw [GeoLib.Builtins.triArea_swap_23 A E D] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_23 A E D]
      try rw [GeoLib.Builtins.triArea_swap_23 C E D] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_23 C E D]
      linear_combination h_raw
    have s3 : ((EuclidGeom.triArea B D E) = (EuclidGeom.triArea C D E)) := (proof_parallel_equal_area B C D E (GeoLib.Builtins.para_strict_symm h3))
    have s4 : (GeoLib.eqratio A D A E B D C E) := by
      unfold GeoLib.eqratio
      have h_d1_ := s1
      have h_d2_ := s2
      have h_lhs_eq_ : (((EuclidGeom.triArea A D E) = (EuclidGeom.triArea A D E))) := by
        first | done | linear_combination
      have h_den_eq_ : (((EuclidGeom.triArea B D E) = (EuclidGeom.triArea C D E))) := by
        linear_combination (1 : ℝ) * s3
      rw [h_lhs_eq_, h_den_eq_] at h_d1_
      have h_div_ := h_d1_.symm.trans h_d2_
      have h_nz1_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1)))))
      have h_nz2_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)))))
      try rw [GeoLib.Builtins.segLen_comm D B] at h_div_
      try rw [GeoLib.Builtins.segLen_comm D B] at h_nz1_
      try rw [GeoLib.Builtins.segLen_comm D B] at h_nz2_
      try rw [GeoLib.Builtins.segLen_comm D B]
      try rw [GeoLib.Builtins.segLen_comm E C] at h_div_
      try rw [GeoLib.Builtins.segLen_comm E C] at h_nz1_
      try rw [GeoLib.Builtins.segLen_comm E C] at h_nz2_
      try rw [GeoLib.Builtins.segLen_comm E C]
      have h_cr_ := (div_eq_div_iff h_nz1_ h_nz2_).mp h_div_
      first | linear_combination h_cr_ | linear_combination -h_cr_
    exact (GeoLib.Builtins.eqratio_alt s4)

theorem proof_parallel_cut_whole_ratio {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt)
    (h1 : (GeoLib.coll A D B))
    (h2 : (GeoLib.coll A E C))
    (h3 : (GeoLib.para_strict (EuclidGeom.lineOf D E) (EuclidGeom.lineOf B C)))
    (h4 : (GeoLib.ncoll A B C))
    : (GeoLib.eqratio A B A D A C A E) := by
    have n1 : (GeoLib.ncoll B C D) := ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3))).1
    have n2 : (GeoLib.ncoll B C E) := ((GeoLib.Statements.para_strict_noncollinear B C E D (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_symm h3)))).1
    have s1 : (GeoLib.eqratio A D A E B D C E) := (GeoLib.Builtins.eqratio_alt (proof_parallel_lines_proportional_segments A B C D E h1 h2 h3 h4))
    have s2 : (((EuclidGeom.triArea D B C) / (EuclidGeom.triArea A B C)) = ((EuclidGeom.segLen D B) / (EuclidGeom.segLen B A))) := (proof_triangle_area_ratio_shared_base D A B C (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h1)) h4)
    have s3 : (((EuclidGeom.triArea E C B) / (EuclidGeom.triArea A C B)) = ((EuclidGeom.segLen E C) / (EuclidGeom.segLen C A))) := (proof_triangle_area_ratio_shared_base E A C B (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h2)) (GeoLib.Builtins.ncoll_swap_23 h4))
    have s4 : ((EuclidGeom.triArea D B C) = (EuclidGeom.triArea E B C)) := (proof_parallel_equal_area D E B C h3)
    have s5 : (GeoLib.eqratio A B A C B D C E) := by
      unfold GeoLib.eqratio
      have h_d1_ := s2
      have h_d2_ := s3
      have h_lhs_eq_ : (((EuclidGeom.triArea D B C) = (EuclidGeom.triArea E C B))) := by
        try rw [GeoLib.Builtins.triArea_swap_12 D B C] at s4
        try rw [GeoLib.Builtins.triArea_swap_12 D B C]
        try rw [GeoLib.Builtins.triArea_swap_23 B D C] at s4
        try rw [GeoLib.Builtins.triArea_swap_23 B D C]
        try rw [GeoLib.Builtins.triArea_swap_12 E B C] at s4
        try rw [GeoLib.Builtins.triArea_swap_12 E B C]
        try rw [GeoLib.Builtins.triArea_swap_23 B E C] at s4
        try rw [GeoLib.Builtins.triArea_swap_23 B E C]
        try rw [GeoLib.Builtins.triArea_swap_12 E C B] at s4
        try rw [GeoLib.Builtins.triArea_swap_12 E C B]
        try rw [GeoLib.Builtins.triArea_swap_23 C E B] at s4
        try rw [GeoLib.Builtins.triArea_swap_23 C E B]
        try rw [GeoLib.Builtins.triArea_swap_12 C B E] at s4
        try rw [GeoLib.Builtins.triArea_swap_12 C B E]
        linear_combination (1 : ℝ) * s4
      have h_den_eq_ : (((EuclidGeom.triArea A B C) = (EuclidGeom.triArea A C B))) := by
        try rw [GeoLib.Builtins.triArea_swap_23 A C B]
        first | done | linear_combination
      rw [h_lhs_eq_, h_den_eq_] at h_d1_
      have h_div_ := h_d1_.symm.trans h_d2_
      have h_nz1_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))))))
      have h_nz2_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1))))))
      try rw [GeoLib.Builtins.segLen_comm B A] at h_div_
      try rw [GeoLib.Builtins.segLen_comm B A] at h_nz1_
      try rw [GeoLib.Builtins.segLen_comm B A] at h_nz2_
      try rw [GeoLib.Builtins.segLen_comm B A]
      try rw [GeoLib.Builtins.segLen_comm C A] at h_div_
      try rw [GeoLib.Builtins.segLen_comm C A] at h_nz1_
      try rw [GeoLib.Builtins.segLen_comm C A] at h_nz2_
      try rw [GeoLib.Builtins.segLen_comm C A]
      try rw [GeoLib.Builtins.segLen_comm D B] at h_div_
      try rw [GeoLib.Builtins.segLen_comm D B] at h_nz1_
      try rw [GeoLib.Builtins.segLen_comm D B] at h_nz2_
      try rw [GeoLib.Builtins.segLen_comm D B]
      try rw [GeoLib.Builtins.segLen_comm E C] at h_div_
      try rw [GeoLib.Builtins.segLen_comm E C] at h_nz1_
      try rw [GeoLib.Builtins.segLen_comm E C] at h_nz2_
      try rw [GeoLib.Builtins.segLen_comm E C]
      have h_cr_ := (div_eq_div_iff h_nz1_ h_nz2_).mp h_div_
      first | linear_combination h_cr_ | linear_combination -h_cr_
    have s6 : (GeoLib.eqratio A B A C A D A E) := by
      have h_er_0 : GeoLib.eqratio A D A E B D C E := s1
      unfold GeoLib.eqratio at h_er_0
      have h_er_2 : GeoLib.eqratio A B A C B D C E := s5
      unfold GeoLib.eqratio at h_er_2
      have h_erc_4 : ((EuclidGeom.segLen A D) * (EuclidGeom.segLen A C)) = ((EuclidGeom.segLen A E) * (EuclidGeom.segLen A B)) := by
        have h_e1_ := h_er_0
        have h_e2_ := h_er_2.symm
        have h_nf1_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)))))
        have h_nf2_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1)))))
        have h_prod_ := congrArg₂ (· * ·) h_e1_ h_e2_
        apply mul_left_cancel₀ h_nf1_
        apply mul_left_cancel₀ h_nf2_
        linear_combination h_prod_
      unfold GeoLib.eqratio
      have h_e1_ := h_er_0
      have h_e2_ := h_er_2.symm
      have h_nf1_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)))))
      have h_nf2_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1)))))
      have h_prod_ := congrArg₂ (· * ·) h_e1_ h_e2_
      apply mul_left_cancel₀ h_nf1_
      apply mul_left_cancel₀ h_nf2_
      linear_combination -h_prod_
    exact (GeoLib.Builtins.eqratio_alt s6)

theorem proof_parallel_cut_triangle_similar {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt)
    (h1 : (GeoLib.coll A D B))
    (h2 : (GeoLib.coll A E C))
    (h3 : (GeoLib.para_strict (EuclidGeom.lineOf D E) (EuclidGeom.lineOf B C)))
    (h4 : (GeoLib.ncoll A B C))
    : (GeoLib.simtri A B C A D E) := by
    obtain ⟨ql, h_ql_1, h_ql_2⟩ := GeoLib.Builtins.exists_parallel_through E (EuclidGeom.lineOf A B) (GeoLib.Builtins.validLine_lineOf (Ne.symm (GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2)))))
    have k0 : (¬ (GeoLib.para (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C))) := (GeoLib.Builtins.not_para_line_comm_left (proof_triangle_sides_not_parallel B A C (GeoLib.Builtins.ncoll_swap_12 h4)))
    obtain ⟨F, h_F_1, h_F_2⟩ := GeoLib.Builtins.exists_intersection_lines (EuclidGeom.lineOf B C) ql (GeoLib.Builtins.validLine_of_para_strict_right h3) (GeoLib.Builtins.validLine_of_onLine h_ql_1) (GeoLib.Builtins.not_para_of_para_ncoll h_ql_2 h4)
    have n1 : (GeoLib.ncoll B D E) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3)).1))
    have n2 : (GeoLib.ncoll C D E) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E C B (GeoLib.Builtins.para_strict_line_comm_right h3))).1))
    have n3 : (GeoLib.ncoll B C E) := ((GeoLib.Statements.para_strict_noncollinear B C E D (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_symm h3)))).1
    have n4 : (GeoLib.ncoll A B E) := (proof_collinear_point_off_line B E A A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h1))) (GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))))) (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))))))
    have n5 : (GeoLib.ncoll C E F) := (proof_collinear_point_off_line E F C C (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2)))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_F_1)) (Ne.symm (GeoLib.Builtins.parallel_line_off_point_ne h_ql_2 h_ql_1 h_F_2 h2 h4 (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)))))) (GeoLib.Builtins.coll_refl_13 C E) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)))))
    have s1 : (GeoLib.eqratio A B A C A D A E) := (GeoLib.Builtins.eqratio_alt (proof_parallel_cut_whole_ratio A B C D E h1 h2 h3 h4))
    have s2 : (GeoLib.eqratio A E B F C E C F) := (GeoLib.Builtins.eqratio_alt (GeoLib.Builtins.eqratio_flip (proof_parallel_lines_proportional_segments C A B E F (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h2))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_F_1))) (GeoLib.Builtins.para_strict_of_para_lineOf_ncoll h_ql_1 h_F_2 (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_F_1)))) h_ql_2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 n4))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h4)))))
    have s3 : (GeoLib.eqratio A C B C C E C F) := (GeoLib.Builtins.eqratio_swap_2 (GeoLib.Builtins.eqratio_swap_1 (GeoLib.Builtins.eqratio_alt (proof_parallel_cut_whole_ratio C A B E F (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h2))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_F_1))) (GeoLib.Builtins.para_strict_of_para_lineOf_ncoll h_ql_1 h_F_2 (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_F_1)))) h_ql_2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 n4))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h4))))))
    have s4 : (GeoLib.eqratio A C A E B C B F) := by
      have h_er_0 : GeoLib.eqratio A E B F C E C F := s2
      unfold GeoLib.eqratio at h_er_0
      have h_er_2 : GeoLib.eqratio A C B C C E C F := s3
      unfold GeoLib.eqratio at h_er_2
      have h_pnz_4_eq := h_er_0.symm
      have h_pnz_4_c := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1))))))
      have h_pnz_4_d := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 n5)))
      have h_pnz_4_mul := mul_ne_zero h_pnz_4_c h_pnz_4_d
      rw [← h_pnz_4_eq] at h_pnz_4_mul
      have h_erc_9 : ((EuclidGeom.segLen A E) * (EuclidGeom.segLen B C)) = ((EuclidGeom.segLen B F) * (EuclidGeom.segLen A C)) := by
        have h_e1_ := h_er_0
        have h_e2_ := h_er_2.symm
        have h_nf1_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 n5)))
        have h_nf2_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)))))
        have h_prod_ := congrArg₂ (· * ·) h_e1_ h_e2_
        apply mul_left_cancel₀ h_nf1_
        apply mul_left_cancel₀ h_nf2_
        linear_combination h_prod_
      unfold GeoLib.eqratio
      have h_e1_ := h_er_0
      have h_e2_ := h_er_2.symm
      have h_nf1_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 n5)))
      have h_nf2_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)))))
      have h_prod_ := congrArg₂ (· * ·) h_e1_ h_e2_
      apply mul_left_cancel₀ h_nf1_
      apply mul_left_cancel₀ h_nf2_
      linear_combination -h_prod_
    have w1 : (GeoLib.para_strict (EuclidGeom.lineOf A D) (EuclidGeom.lineOf E F)) := (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm (GeoLib.Statements.para_line_extend E F A B D (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))) (GeoLib.Builtins.para_strict_of_para_lineOf_ncoll h_ql_1 h_F_2 (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_F_1)))) (GeoLib.Builtins.para_line_comm_right h_ql_2) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 n4)))) (GeoLib.Builtins.coll_swap_23 h1))))
    have w2 : (GeoLib.para_strict (EuclidGeom.lineOf B D) (EuclidGeom.lineOf E F)) := (GeoLib.Builtins.para_strict_symm (GeoLib.Statements.para_line_extend E F D A B (Ne.symm (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.para_strict_symm w1) (GeoLib.Builtins.coll_swap_12 h1)))
    have s5 : (GeoLib.parallelogram B D E F) := (GeoLib.Statements.parallelogram_def_intro B D E F w2 (GeoLib.Builtins.para_strict_coll_replace_right h3 (GeoLib.Builtins.coll_refl_13 B C) (GeoLib.Builtins.coll_of_onLine_lineOf h_F_1) (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear A D E F w1).2))) (GeoLib.Builtins.coll_swap_23 h1)))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))))
    have s6 : (GeoLib.cong B F D E) := (GeoLib.Builtins.cong_swap_rhs ((proof_parallelogram_property_opposite_cong B F E D (GeoLib.Builtins.parallelogram_rev s5))).1)
    have s7 : (GeoLib.eqratio A B A D B C D E) := by
      have h_er_0 : GeoLib.eqratio A B A C A D A E := s1
      unfold GeoLib.eqratio at h_er_0
      have h_er_2 : GeoLib.eqratio A C A E B C B F := s4
      unfold GeoLib.eqratio at h_er_2
      have h_erc_4 : ((EuclidGeom.segLen A B) * (EuclidGeom.segLen B F)) = ((EuclidGeom.segLen A D) * (EuclidGeom.segLen B C)) := by
        have h_e1_ := h_er_0
        have h_e2_ := h_er_2
        have h_nf1_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1))))))
        have h_nf2_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1))))))
        have h_prod_ := congrArg₂ (· * ·) h_e1_ h_e2_
        apply mul_left_cancel₀ h_nf1_
        apply mul_left_cancel₀ h_nf2_
        linear_combination h_prod_
      unfold GeoLib.eqratio
      have h_ms_0 := s6
      unfold GeoLib.cong at h_ms_0
      try rw [h_ms_0]
      try rw [h_ms_0]
      have h_mc_0 := h_erc_4
      try rw [h_ms_0] at h_mc_0
      try rw [h_ms_0] at h_mc_0
      linear_combination h_mc_0
    have s8 : (GeoLib.eqratio A C A E B C D E) := by
      have h_er_0 : GeoLib.eqratio A C A E B C B F := s4
      unfold GeoLib.eqratio at h_er_0
      unfold GeoLib.eqratio
      have h_ms_0 := s6
      unfold GeoLib.cong at h_ms_0
      try rw [h_ms_0]
      try rw [h_ms_0]
      have h_mc_0 := h_er_0
      try rw [h_ms_0] at h_mc_0
      try rw [h_ms_0] at h_mc_0
      linear_combination h_mc_0
    have m1 : ((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C A)) + (EuclidGeom.angMeasure C A B)) = (180 : ℝ)) := (proof_triangle_angle_sum A B C h4)
    have m2 : ((((EuclidGeom.angMeasure A D E) + (EuclidGeom.angMeasure D E A)) + (EuclidGeom.angMeasure E A D)) = (180 : ℝ)) := (proof_triangle_angle_sum A D E ((GeoLib.Statements.para_strict_noncollinear A D E F w1).1))
    rcases GeoLib.Builtins.coll_five_positions (GeoLib.Builtins.coll_swap_23 h1) (Ne.symm (GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2)))) with c1 | c2 | c3 | c4 | c5
    · have c1n : (GeoLib.ncoll A D E) := (proof_collinear_point_off_line D E B A ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h1))) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))))))
      have a1 : (GeoLib.between C A E) := (proof_parallel_cut_outer_between A D E B C c1 (GeoLib.Builtins.coll_swap_23 h2) (GeoLib.Builtins.para_strict_symm h3) ((GeoLib.Statements.para_strict_noncollinear A D E F w1).1))
      have a2 : (GeoLib.eqangle B A C D A E) := (proof_vertical_angle_equal B C D E A c1 a1 (GeoLib.Builtins.ncoll_swap_12 h4))
      have a3 : (¬ (GeoLib.sameSide C E (EuclidGeom.lineOf A D))) := (GeoLib.Statements.segment_crosses_line_opposite_side C A E D a1 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) a1))))
      have a3b : (¬ (GeoLib.sameSide C E (EuclidGeom.lineOf B D))) := (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Statements.opposite_side_line_extend C E D A B (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))) (GeoLib.Builtins.not_sameSide_line_comm a3) (GeoLib.Builtins.coll_swap_12 h1) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1)))))
      have a4 : (GeoLib.alternate_interior B D E C B D (EuclidGeom.lineOf B D)) := (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Statements.alternate_interior_on_segment E D B C (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Builtins.not_sameSide_symm a3b)) (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1))))))
      have a5 : (GeoLib.eqangle B D E C B D) := (GeoLib.Builtins.eqangle_swap_lhs (proof_parallel_property_alternate_interior_angle E D B C B D (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left h3)) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1))) (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_1 a4))))
      have a6 : (GeoLib.simtri A B C A D E) := by
        have h_er_0 : GeoLib.eqratio A B A D B C D E := s7
        unfold GeoLib.eqratio at h_er_0
        have h_er_2 : GeoLib.eqratio A C A E B C D E := s8
        unfold GeoLib.eqratio at h_er_2
        have h_ray_4 := GeoLib.Builtins.ang_ray_between_right E c1
        have h_ray_5 := GeoLib.Builtins.ang_ray_between_left C c1
        have h_ea0_ : GeoLib.eqangle B A C D A E := by
          refine ⟨(GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1)))), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1)))), ?_⟩
          have a2 := GeoLib.Builtins.eqangle_eq a2
          linear_combination (1 : ℝ) * a2
        have h_ea1_ : GeoLib.eqangle A B C A D E := by
          refine ⟨(Ne.symm (GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2)))), (GeoLib.Builtins.para_strict_ne_right h3), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2)))), (GeoLib.Builtins.para_strict_ne_left h3), ?_⟩
          have a5 := GeoLib.Builtins.eqangle_eq a5
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at a5
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_ray_4
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_ray_5
          try rw [GeoLib.Builtins.angMeasure_comm C B A]
          try rw [GeoLib.Builtins.angMeasure_comm E D A] at a5
          try rw [GeoLib.Builtins.angMeasure_comm E D A] at h_ray_4
          try rw [GeoLib.Builtins.angMeasure_comm E D A] at h_ray_5
          try rw [GeoLib.Builtins.angMeasure_comm E D A]
          try rw [GeoLib.Builtins.angMeasure_comm E D B] at a5
          try rw [GeoLib.Builtins.angMeasure_comm E D B] at h_ray_4
          try rw [GeoLib.Builtins.angMeasure_comm E D B] at h_ray_5
          try rw [GeoLib.Builtins.angMeasure_comm E D B]
          linear_combination (-1 : ℝ) * a5 + (-1 : ℝ) * h_ray_4 + (1 : ℝ) * h_ray_5
        have h_ea2_ : GeoLib.eqangle B C A D E A := by
          refine ⟨(GeoLib.Builtins.para_strict_ne_right h3), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1))), (GeoLib.Builtins.para_strict_ne_left h3), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1))), ?_⟩
          have a2 := GeoLib.Builtins.eqangle_eq a2
          have a5 := GeoLib.Builtins.eqangle_eq a5
          try rw [GeoLib.Builtins.angMeasure_comm B C A] at a2
          try rw [GeoLib.Builtins.angMeasure_comm B C A] at a5
          try rw [GeoLib.Builtins.angMeasure_comm B C A] at m1
          try rw [GeoLib.Builtins.angMeasure_comm B C A] at m2
          try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_ray_4
          try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_ray_5
          try rw [GeoLib.Builtins.angMeasure_comm B C A]
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at a2
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at a5
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at m1
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at m2
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_ray_4
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_ray_5
          try rw [GeoLib.Builtins.angMeasure_comm C A B]
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at a2
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at a5
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at m1
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at m2
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_ray_4
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_ray_5
          try rw [GeoLib.Builtins.angMeasure_comm C B A]
          try rw [GeoLib.Builtins.angMeasure_comm D E A] at a2
          try rw [GeoLib.Builtins.angMeasure_comm D E A] at a5
          try rw [GeoLib.Builtins.angMeasure_comm D E A] at m1
          try rw [GeoLib.Builtins.angMeasure_comm D E A] at m2
          try rw [GeoLib.Builtins.angMeasure_comm D E A] at h_ray_4
          try rw [GeoLib.Builtins.angMeasure_comm D E A] at h_ray_5
          try rw [GeoLib.Builtins.angMeasure_comm D E A]
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at a2
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at a5
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at m1
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at m2
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at h_ray_4
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at h_ray_5
          try rw [GeoLib.Builtins.angMeasure_comm E A D]
          try rw [GeoLib.Builtins.angMeasure_comm E D A] at a2
          try rw [GeoLib.Builtins.angMeasure_comm E D A] at a5
          try rw [GeoLib.Builtins.angMeasure_comm E D A] at m1
          try rw [GeoLib.Builtins.angMeasure_comm E D A] at m2
          try rw [GeoLib.Builtins.angMeasure_comm E D A] at h_ray_4
          try rw [GeoLib.Builtins.angMeasure_comm E D A] at h_ray_5
          try rw [GeoLib.Builtins.angMeasure_comm E D A]
          try rw [GeoLib.Builtins.angMeasure_comm E D B] at a2
          try rw [GeoLib.Builtins.angMeasure_comm E D B] at a5
          try rw [GeoLib.Builtins.angMeasure_comm E D B] at m1
          try rw [GeoLib.Builtins.angMeasure_comm E D B] at m2
          try rw [GeoLib.Builtins.angMeasure_comm E D B] at h_ray_4
          try rw [GeoLib.Builtins.angMeasure_comm E D B] at h_ray_5
          try rw [GeoLib.Builtins.angMeasure_comm E D B]
          linear_combination (-1 : ℝ) * a2 + (1 : ℝ) * a5 + (1 : ℝ) * m1 + (-1 : ℝ) * m2 + (1 : ℝ) * h_ray_4 + (-1 : ℝ) * h_ray_5
        exact GeoLib.Builtins.simtri_intro h4 ((GeoLib.Statements.para_strict_noncollinear A D E F w1).1) h_ea0_ h_ea1_ h_ea2_ s7 (GeoLib.Builtins.eqratio_swap_4 (GeoLib.Builtins.eqratio_swap_3 (GeoLib.Builtins.eqratio_symm s8)))
      exact a6
    · exact False.elim ((Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2)))) c2)
    · have c3n : (GeoLib.ncoll A D E) := (proof_collinear_point_off_line D E B A ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h1))) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))))))
      have b1 : (GeoLib.between A E C) := (proof_parallel_cut_inner_between A B C D E c3 h2 h3 h4)
      have b2 : (GeoLib.interior E A B C) := (GeoLib.Statements.interior_from_segment_point B A C E (GeoLib.Builtins.ncoll_swap_12 h4) b1)
      have b3 : (GeoLib.sameSide C E (EuclidGeom.lineOf A B)) := (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides A B C E b2)).1)
      have b4 : (¬ (GeoLib.between A B D)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.between_unique_middle B D A (GeoLib.Builtins.between_symm c3))).1)
      have b5 : (GeoLib.corresponding A B C A D E (EuclidGeom.lineOf B D)) := (GeoLib.Builtins.corresponding_swap_2 (GeoLib.Builtins.corresponding_swap_1 (GeoLib.Statements.corresponding_from_position C B A E D A (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h1))) (GeoLib.Builtins.sameSide_coll_replace b3 (GeoLib.Builtins.coll_refl_23 A B) (GeoLib.Builtins.coll_swap_23 h1) (Ne.symm (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1)))) (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) b4 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2)))) (GeoLib.Builtins.between_symm c3))))
      have b6 : (GeoLib.eqangle A B C A D E) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (proof_parallel_property_corresponding_angle C B A E D A (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm h3))) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.corresponding_swap_2 (GeoLib.Builtins.corresponding_swap_1 b5)))))
      have b8 : (GeoLib.eqangle B A C D A E) := by
        have h_ray_0 := GeoLib.Builtins.ang_ray_between_left C c3
        have h_ray_1 := GeoLib.Builtins.ang_ray_between_left E c3
        have h_ray_2 := GeoLib.Builtins.ang_ray_between_left B b1
        have h_ray_3 := GeoLib.Builtins.ang_ray_between_left D b1
        refine ⟨(GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1)))), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1)))), ?_⟩
        try rw [GeoLib.Builtins.angMeasure_comm E A B] at h_ray_1
        try rw [GeoLib.Builtins.angMeasure_comm E A B] at h_ray_2
        try rw [GeoLib.Builtins.angMeasure_comm E A B]
        try rw [GeoLib.Builtins.angMeasure_comm E A D] at h_ray_1
        try rw [GeoLib.Builtins.angMeasure_comm E A D] at h_ray_2
        try rw [GeoLib.Builtins.angMeasure_comm E A D]
        linear_combination (-1 : ℝ) * h_ray_1 + (-1 : ℝ) * h_ray_2
      have b7 : (GeoLib.simtri A B C A D E) := by
        have h_er_0 : GeoLib.eqratio A B A D B C D E := s7
        unfold GeoLib.eqratio at h_er_0
        have h_er_2 : GeoLib.eqratio A C A E B C D E := s8
        unfold GeoLib.eqratio at h_er_2
        have h_ea0_ : GeoLib.eqangle B A C D A E := by
          refine ⟨(GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1)))), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1)))), ?_⟩
          have b8 := GeoLib.Builtins.eqangle_eq b8
          linear_combination (1 : ℝ) * b8
        have h_ea1_ : GeoLib.eqangle A B C A D E := by
          refine ⟨(Ne.symm (GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2)))), (GeoLib.Builtins.para_strict_ne_right h3), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2)))), (GeoLib.Builtins.para_strict_ne_left h3), ?_⟩
          have b6 := GeoLib.Builtins.eqangle_eq b6
          linear_combination (1 : ℝ) * b6
        have h_ea2_ : GeoLib.eqangle B C A D E A := by
          refine ⟨(GeoLib.Builtins.para_strict_ne_right h3), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1))), (GeoLib.Builtins.para_strict_ne_left h3), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1))), ?_⟩
          have b6 := GeoLib.Builtins.eqangle_eq b6
          have b8 := GeoLib.Builtins.eqangle_eq b8
          try rw [GeoLib.Builtins.angMeasure_comm B C A] at b6
          try rw [GeoLib.Builtins.angMeasure_comm B C A] at b8
          try rw [GeoLib.Builtins.angMeasure_comm B C A] at m1
          try rw [GeoLib.Builtins.angMeasure_comm B C A] at m2
          try rw [GeoLib.Builtins.angMeasure_comm B C A]
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at b6
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at b8
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at m1
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at m2
          try rw [GeoLib.Builtins.angMeasure_comm C A B]
          try rw [GeoLib.Builtins.angMeasure_comm D E A] at b6
          try rw [GeoLib.Builtins.angMeasure_comm D E A] at b8
          try rw [GeoLib.Builtins.angMeasure_comm D E A] at m1
          try rw [GeoLib.Builtins.angMeasure_comm D E A] at m2
          try rw [GeoLib.Builtins.angMeasure_comm D E A]
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at b6
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at b8
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at m1
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at m2
          try rw [GeoLib.Builtins.angMeasure_comm E A D]
          linear_combination (-1 : ℝ) * b6 + (-1 : ℝ) * b8 + (1 : ℝ) * m1 + (-1 : ℝ) * m2
        exact GeoLib.Builtins.simtri_intro h4 ((GeoLib.Statements.para_strict_noncollinear A D E F w1).1) h_ea0_ h_ea1_ h_ea2_ s7 (GeoLib.Builtins.eqratio_swap_4 (GeoLib.Builtins.eqratio_swap_3 (GeoLib.Builtins.eqratio_symm s8)))
      exact b7
    · exact False.elim ((Ne.symm (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) c4)
    · have c5n : (GeoLib.ncoll A D E) := (proof_collinear_point_off_line D E B A ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h1))) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))))))
      have e1 : (GeoLib.between A C E) := (proof_parallel_cut_inner_between A D E B C c5 (GeoLib.Builtins.coll_swap_23 h2) (GeoLib.Builtins.para_strict_symm h3) ((GeoLib.Statements.para_strict_noncollinear A D E F w1).1))
      have e2 : (GeoLib.interior C A D E) := (GeoLib.Statements.interior_from_segment_point D A E C (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear A D E F w1).1)) e1)
      have e3 : (GeoLib.sameSide C E (EuclidGeom.lineOf A D)) := ((GeoLib.Statements.interior_sides A D E C e2)).1
      have e4 : (¬ (GeoLib.between A D B)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.between_unique_middle D B A (GeoLib.Builtins.between_symm c5))).1)
      have e5 : (GeoLib.corresponding A B C A D E (EuclidGeom.lineOf B D)) := (GeoLib.Builtins.corresponding_line_comm (GeoLib.Builtins.corresponding_swap_2 (GeoLib.Builtins.corresponding_swap_1 (GeoLib.Builtins.corresponding_symm (GeoLib.Statements.corresponding_from_position E D A C B A (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h1)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h1)) (GeoLib.Builtins.sameSide_coll_replace (GeoLib.Builtins.sameSide_symm e3) (GeoLib.Builtins.coll_refl_23 A D) h1 (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1))) e4 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2)))) (GeoLib.Builtins.between_symm c5))))))
      have e6 : (GeoLib.eqangle A B C A D E) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (proof_parallel_property_corresponding_angle C B A E D A (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm h3))) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.corresponding_swap_2 (GeoLib.Builtins.corresponding_swap_1 e5)))))
      have e8 : (GeoLib.eqangle B A C D A E) := by
        have h_ray_0 := GeoLib.Builtins.ang_ray_between_left C c5
        have h_ray_1 := GeoLib.Builtins.ang_ray_between_left E c5
        have h_ray_2 := GeoLib.Builtins.ang_ray_between_left B e1
        have h_ray_3 := GeoLib.Builtins.ang_ray_between_left D e1
        refine ⟨(GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1)))), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1)))), ?_⟩
        try rw [GeoLib.Builtins.angMeasure_comm E A B] at h_ray_1
        try rw [GeoLib.Builtins.angMeasure_comm E A B] at h_ray_2
        try rw [GeoLib.Builtins.angMeasure_comm E A B]
        try rw [GeoLib.Builtins.angMeasure_comm E A D] at h_ray_1
        try rw [GeoLib.Builtins.angMeasure_comm E A D] at h_ray_2
        try rw [GeoLib.Builtins.angMeasure_comm E A D]
        linear_combination (1 : ℝ) * h_ray_1 + (1 : ℝ) * h_ray_2
      have e7 : (GeoLib.simtri A B C A D E) := by
        have h_er_0 : GeoLib.eqratio A B A D B C D E := s7
        unfold GeoLib.eqratio at h_er_0
        have h_er_2 : GeoLib.eqratio A C A E B C D E := s8
        unfold GeoLib.eqratio at h_er_2
        have h_ea0_ : GeoLib.eqangle B A C D A E := by
          refine ⟨(GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1)))), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2))), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1)))), ?_⟩
          have e8 := GeoLib.Builtins.eqangle_eq e8
          linear_combination (1 : ℝ) * e8
        have h_ea1_ : GeoLib.eqangle A B C A D E := by
          refine ⟨(Ne.symm (GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2)))), (GeoLib.Builtins.para_strict_ne_right h3), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h2)))), (GeoLib.Builtins.para_strict_ne_left h3), ?_⟩
          have e6 := GeoLib.Builtins.eqangle_eq e6
          linear_combination (1 : ℝ) * e6
        have h_ea2_ : GeoLib.eqangle B C A D E A := by
          refine ⟨(GeoLib.Builtins.para_strict_ne_right h3), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B C D E (GeoLib.Builtins.para_strict_symm h3)).1)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1))), (GeoLib.Builtins.para_strict_ne_left h3), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h3).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h1))), ?_⟩
          have e6 := GeoLib.Builtins.eqangle_eq e6
          have e8 := GeoLib.Builtins.eqangle_eq e8
          try rw [GeoLib.Builtins.angMeasure_comm B C A] at e6
          try rw [GeoLib.Builtins.angMeasure_comm B C A] at e8
          try rw [GeoLib.Builtins.angMeasure_comm B C A] at m1
          try rw [GeoLib.Builtins.angMeasure_comm B C A] at m2
          try rw [GeoLib.Builtins.angMeasure_comm B C A]
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at e6
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at e8
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at m1
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at m2
          try rw [GeoLib.Builtins.angMeasure_comm C A B]
          try rw [GeoLib.Builtins.angMeasure_comm D E A] at e6
          try rw [GeoLib.Builtins.angMeasure_comm D E A] at e8
          try rw [GeoLib.Builtins.angMeasure_comm D E A] at m1
          try rw [GeoLib.Builtins.angMeasure_comm D E A] at m2
          try rw [GeoLib.Builtins.angMeasure_comm D E A]
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at e6
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at e8
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at m1
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at m2
          try rw [GeoLib.Builtins.angMeasure_comm E A D]
          linear_combination (-1 : ℝ) * e6 + (-1 : ℝ) * e8 + (1 : ℝ) * m1 + (-1 : ℝ) * m2
        exact GeoLib.Builtins.simtri_intro h4 ((GeoLib.Statements.para_strict_noncollinear A D E F w1).1) h_ea0_ h_ea1_ h_ea2_ s7 (GeoLib.Builtins.eqratio_swap_4 (GeoLib.Builtins.eqratio_swap_3 (GeoLib.Builtins.eqratio_symm s8)))
      exact e7

theorem proof_parallel_cut_cevian_ratio {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (P : Pt) (Q : Pt)
    (h9 : (GeoLib.ncoll A B C))
    (h10 : (GeoLib.coll A D B))
    (h11 : (GeoLib.coll A E C))
    (h12 : (GeoLib.para_strict (EuclidGeom.lineOf D E) (EuclidGeom.lineOf B C)))
    (h13 : (GeoLib.coll B C P))
    (h14 : (GeoLib.coll D E Q))
    (h15 : (GeoLib.coll A P Q))
    : (GeoLib.eqratio B P C P D Q E Q) := by
    have k1 : (GeoLib.ncoll B D E) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h12)).1))
    have k2 : (GeoLib.ncoll C D E) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E C B (GeoLib.Builtins.para_strict_line_comm_right h12))).1))
    by_cases h_pc_0 : (GeoLib.same_point A D)
    · have c1 : (GeoLib.same_point A D) := h_pc_0
      have a1 : (GeoLib.coll C D E) := (GeoLib.Builtins.coll_swap_23 (GeoLib.Statements.coll_same_point_extend C E D A (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h11))) (Eq.symm c1)))
      exact False.elim ((GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).2))) a1)
    · by_cases h_pc_1 : (GeoLib.same_point A E)
      · have c2 : ((¬ (GeoLib.same_point A D)) ∧ (GeoLib.same_point A E)) := ⟨h_pc_0, h_pc_1⟩
        have b1 : (GeoLib.coll B D E) := (GeoLib.Statements.coll_same_point_extend B D E A (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h10))) (Eq.symm c2.2))
        exact False.elim ((GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).1))) b1)
      · by_cases h_pc_2 : (GeoLib.same_point B P)
        · by_cases h_pc_3 : (GeoLib.same_point D Q)
          · have c3 : ((¬ (GeoLib.same_point A D)) ∧ (¬ (GeoLib.same_point A E)) ∧ (GeoLib.same_point B P) ∧ (GeoLib.same_point D Q)) := ⟨h_pc_0, h_pc_1, h_pc_2, h_pc_3⟩
            have d1 : ((EuclidGeom.segLen B P) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length B P c3.2.2.1)
            have d2 : ((EuclidGeom.segLen D Q) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length D Q c3.2.2.2)
            have d3 : (GeoLib.eqratio B P C P D Q E Q) := by
              unfold GeoLib.eqratio
              have h_ms_0 := d1
              have h_ms_1 := d2
              try rw [h_ms_0]
              try rw [h_ms_1]
              try rw [h_ms_0]
              try rw [h_ms_1]
              first | done | linear_combination
            exact d3
          · have c4 : ((¬ (GeoLib.same_point A D)) ∧ (¬ (GeoLib.same_point A E)) ∧ (GeoLib.same_point B P) ∧ (¬ (GeoLib.same_point D Q))) := ⟨h_pc_0, h_pc_1, h_pc_2, h_pc_3⟩
            have e1 : (GeoLib.gt (EuclidGeom.segLen D Q) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length D Q c4.2.2.2)
            have e2 : (GeoLib.gt (EuclidGeom.segLen A D) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A D (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h11)))))
            have e3 : (¬ (GeoLib.same_point A B)) := ((GeoLib.Statements.ncoll_distinct A B C h9)).1
            have e4 : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A B (GeoLib.Builtins.ncoll_ne_12 h9))
            have e5 : (GeoLib.coll A B Q) := (GeoLib.Builtins.coll_swap_23 (GeoLib.Statements.coll_same_point_extend A Q B P (GeoLib.Builtins.coll_swap_23 h15) c4.2.2.1))
            have e6 : (GeoLib.ncoll B D Q) := (proof_collinear_point_off_line D Q B B (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).1))) h14 (GeoLib.Builtins.gt_segLen_zero_ne e1)))) (GeoLib.Builtins.coll_refl_13 B D) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).1)))))
            have e7 : (GeoLib.ncoll A D Q) := (proof_collinear_point_off_line D Q B A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 e6)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h10))) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h11))))))
            have e8 : (GeoLib.ncoll A B Q) := (proof_collinear_point_off_line B Q A A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 e6)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h10))) (Ne.symm (GeoLib.Builtins.ncoll_ne_12 h9)))) (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h9)))
            exact False.elim (e8 e5)
        · by_cases h_pc_4 : (GeoLib.same_point C P)
          · by_cases h_pc_5 : (GeoLib.same_point E Q)
            · have c5 : ((¬ (GeoLib.same_point A D)) ∧ (¬ (GeoLib.same_point A E)) ∧ (¬ (GeoLib.same_point B P)) ∧ (GeoLib.same_point C P) ∧ (GeoLib.same_point E Q)) := ⟨h_pc_0, h_pc_1, h_pc_2, h_pc_4, h_pc_5⟩
              have f1 : ((EuclidGeom.segLen C P) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length C P c5.2.2.2.1)
              have f2 : ((EuclidGeom.segLen E Q) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length E Q c5.2.2.2.2)
              have f3 : (GeoLib.eqratio B P C P D Q E Q) := by
                unfold GeoLib.eqratio
                have h_ms_0 := f1
                have h_ms_1 := f2
                try rw [h_ms_0]
                try rw [h_ms_1]
                try rw [h_ms_0]
                try rw [h_ms_1]
                first | done | linear_combination
              exact f3
            · have c6 : ((¬ (GeoLib.same_point A D)) ∧ (¬ (GeoLib.same_point A E)) ∧ (¬ (GeoLib.same_point B P)) ∧ (GeoLib.same_point C P) ∧ (¬ (GeoLib.same_point E Q))) := ⟨h_pc_0, h_pc_1, h_pc_2, h_pc_4, h_pc_5⟩
              have h1 : (GeoLib.gt (EuclidGeom.segLen E Q) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length E Q c6.2.2.2.2)
              have h2 : (GeoLib.gt (EuclidGeom.segLen A E) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A E (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h10)))))
              have h3 : (¬ (GeoLib.same_point A C)) := ((GeoLib.Statements.ncoll_distinct A C B (GeoLib.Builtins.ncoll_swap_23 h9))).1
              have h4 : (GeoLib.gt (EuclidGeom.segLen A C) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A C (GeoLib.Builtins.ncoll_ne_13 h9))
              have h5 : (GeoLib.coll A C Q) := (GeoLib.Builtins.coll_swap_23 (GeoLib.Statements.coll_same_point_extend A Q C P (GeoLib.Builtins.coll_swap_23 h15) c6.2.2.2.1))
              have h6 : (GeoLib.ncoll C E Q) := (proof_collinear_point_off_line E Q C C (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).2)))) (GeoLib.Builtins.coll_swap_12 h14) (GeoLib.Builtins.gt_segLen_zero_ne h1)))) (GeoLib.Builtins.coll_refl_13 C E) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).2)))))
              have h7 : (GeoLib.ncoll A E Q) := (proof_collinear_point_off_line E Q C A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h6)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h11))) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h10))))))
              have h8 : (GeoLib.ncoll A C Q) := (proof_collinear_point_off_line C Q A A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h6)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h11))) (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h9)))) (GeoLib.Builtins.coll_refl_13 A C) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 h9)))
              exact False.elim (h8 h5)
          · by_cases h_pc_6 : (GeoLib.same_point D Q)
            · have c7 : ((¬ (GeoLib.same_point A D)) ∧ (¬ (GeoLib.same_point A E)) ∧ (¬ (GeoLib.same_point B P)) ∧ (¬ (GeoLib.same_point C P)) ∧ (GeoLib.same_point D Q)) := ⟨h_pc_0, h_pc_1, h_pc_2, h_pc_4, h_pc_6⟩
              have m1 : (GeoLib.gt (EuclidGeom.segLen B P) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B P c7.2.2.1)
              have m2 : (GeoLib.gt (EuclidGeom.segLen A D) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A D (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h11)))))
              have m3 : (GeoLib.ncoll A B P) := (proof_collinear_point_off_line B P A A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne h9 h13 (GeoLib.Builtins.gt_segLen_zero_ne m1)))) (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h9)))
              have m4 : (GeoLib.ncoll A D P) := (proof_collinear_point_off_line D P A A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 m3)) (GeoLib.Builtins.coll_swap_23 h10) (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h11))))))) (GeoLib.Builtins.coll_refl_13 A D) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h11))))))
              have m5 : (GeoLib.coll A D P) := (GeoLib.Builtins.coll_swap_23 (GeoLib.Statements.coll_same_point_extend A P D Q h15 c7.2.2.2.2))
              exact False.elim (m4 m5)
            · by_cases h_pc_7 : (GeoLib.same_point E Q)
              · have c8 : ((¬ (GeoLib.same_point A D)) ∧ (¬ (GeoLib.same_point A E)) ∧ (¬ (GeoLib.same_point B P)) ∧ (¬ (GeoLib.same_point C P)) ∧ (¬ (GeoLib.same_point D Q)) ∧ (GeoLib.same_point E Q)) := ⟨h_pc_0, h_pc_1, h_pc_2, h_pc_4, h_pc_6, h_pc_7⟩
                have o1 : (GeoLib.gt (EuclidGeom.segLen C P) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length C P c8.2.2.2.1)
                have o2 : (GeoLib.gt (EuclidGeom.segLen A E) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A E (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h10)))))
                have o3 : (GeoLib.ncoll A C P) := (proof_collinear_point_off_line C P A A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_23 h9) (GeoLib.Builtins.coll_swap_12 h13) (GeoLib.Builtins.gt_segLen_zero_ne o1)))) (GeoLib.Builtins.coll_refl_13 A C) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 h9)))
                have o4 : (GeoLib.ncoll A E P) := (proof_collinear_point_off_line E P A A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 o3)) (GeoLib.Builtins.coll_swap_23 h11) (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h10))))))) (GeoLib.Builtins.coll_refl_13 A E) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h10))))))
                have o5 : (GeoLib.coll A E P) := (GeoLib.Builtins.coll_swap_23 (GeoLib.Statements.coll_same_point_extend A P E Q h15 c8.2.2.2.2.2))
                exact False.elim (o4 o5)
              · have c9 : ((¬ (GeoLib.same_point A D)) ∧ (¬ (GeoLib.same_point A E)) ∧ (¬ (GeoLib.same_point B P)) ∧ (¬ (GeoLib.same_point C P)) ∧ (¬ (GeoLib.same_point D Q)) ∧ (¬ (GeoLib.same_point E Q))) := ⟨h_pc_0, h_pc_1, h_pc_2, h_pc_4, h_pc_6, h_pc_7⟩
                have n1 : (GeoLib.gt (EuclidGeom.segLen B P) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B P c9.2.2.1)
                have n2 : (GeoLib.gt (EuclidGeom.segLen C P) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length C P c9.2.2.2.1)
                have n5 : (GeoLib.ncoll A B P) := (proof_collinear_point_off_line B P A A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne h9 h13 (GeoLib.Builtins.gt_segLen_zero_ne n1)))) (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h9)))
                have n6 : (GeoLib.ncoll A C P) := (proof_collinear_point_off_line C P A A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_23 h9) (GeoLib.Builtins.coll_swap_12 h13) (GeoLib.Builtins.gt_segLen_zero_ne n2)))) (GeoLib.Builtins.coll_refl_13 A C) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 h9)))
                have n7 : (GeoLib.para_strict (EuclidGeom.lineOf B P) (EuclidGeom.lineOf D E)) := (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm (GeoLib.Statements.para_line_extend D E B C P (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne n1)) (GeoLib.Builtins.para_strict_line_comm_right h12) h13)))
                have n8 : (GeoLib.para_strict (EuclidGeom.lineOf B P) (EuclidGeom.lineOf D Q)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Statements.para_line_extend B P D E Q (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 n5)) (GeoLib.Builtins.coll_swap_23 h10) (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).2)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h11))))))) (GeoLib.Builtins.coll_swap_12 h15) (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B P (GeoLib.Builtins.para_strict_symm n7)).2)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h14))))))) (GeoLib.Builtins.para_strict_line_comm_right n7) h14))
                have n9 : (GeoLib.simtri A B P A D Q) := (proof_parallel_cut_triangle_similar A B P D Q h10 (GeoLib.Builtins.coll_swap_23 h15) (GeoLib.Builtins.para_strict_symm n8) n5)
                have n10 : (GeoLib.eqratio A P A Q B P D Q) := (GeoLib.Builtins.eqratio_swap_4 (GeoLib.Builtins.eqratio_swap_3 ((GeoLib.Statements.similar_triangle_property_ratio A P B A Q D (GeoLib.Builtins.simtri_swap_23 n9))).1))
                have n11 : (GeoLib.para_strict (EuclidGeom.lineOf C P) (EuclidGeom.lineOf D E)) := (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm (GeoLib.Statements.para_line_extend D E C B P (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne n2)) h12 (GeoLib.Builtins.coll_swap_12 h13))))
                have n12 : (GeoLib.para_strict (EuclidGeom.lineOf C P) (EuclidGeom.lineOf E Q)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Statements.para_line_extend C P E D Q (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 n6) h15 (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D Q B P (GeoLib.Builtins.para_strict_symm n8)).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h10)))))))) (GeoLib.Builtins.coll_swap_23 h11) (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D E B C h12).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h10))))))) n11 (GeoLib.Builtins.coll_swap_12 h14)))
                have n13 : (GeoLib.simtri A C P A E Q) := (proof_parallel_cut_triangle_similar A C P E Q h11 (GeoLib.Builtins.coll_swap_23 h15) (GeoLib.Builtins.para_strict_symm n12) n6)
                have n14 : (GeoLib.eqratio A P A Q C P E Q) := (GeoLib.Builtins.eqratio_swap_4 (GeoLib.Builtins.eqratio_swap_3 ((GeoLib.Statements.similar_triangle_property_ratio A P C A Q E (GeoLib.Builtins.simtri_swap_23 n13))).1))
                have n15 : (GeoLib.ncoll A D Q) := ((GeoLib.Statements.simtri_noncollinear A D Q A B P (GeoLib.Builtins.simtri_symm n9))).1
                have n16 : (¬ (GeoLib.same_point A Q)) := ((GeoLib.Statements.ncoll_distinct A Q D (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.simtri_ncoll_right n9)))).1
                have n17 : (GeoLib.gt (EuclidGeom.segLen A Q) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A Q (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear D Q B P (GeoLib.Builtins.para_strict_symm n8)).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h10)))))
                have n18 : (GeoLib.eqratio B P C P D Q E Q) := by
                  have h_er_0 : GeoLib.eqratio A P A Q B P D Q := n10
                  unfold GeoLib.eqratio at h_er_0
                  have h_er_2 : GeoLib.eqratio A P A Q C P E Q := n14
                  unfold GeoLib.eqratio at h_er_2
                  have h_erc_4 : ((EuclidGeom.segLen D Q) * (EuclidGeom.segLen C P)) = ((EuclidGeom.segLen B P) * (EuclidGeom.segLen E Q)) := by
                    have h_e1_ := h_er_0
                    have h_e2_ := h_er_2.symm
                    have h_nf1_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 h9) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h13)))))
                    have h_nf2_ := (_root_.ne_of_gt n17)
                    have h_prod_ := congrArg₂ (· * ·) h_e1_ h_e2_
                    apply mul_left_cancel₀ h_nf1_
                    apply mul_left_cancel₀ h_nf2_
                    linear_combination h_prod_
                  unfold GeoLib.eqratio
                  have h_e1_ := h_er_0
                  have h_e2_ := h_er_2.symm
                  have h_nf1_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 h9) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h13)))))
                  have h_nf2_ := (_root_.ne_of_gt n17)
                  have h_prod_ := congrArg₂ (· * ·) h_e1_ h_e2_
                  apply mul_left_cancel₀ h_nf1_
                  apply mul_left_cancel₀ h_nf2_
                  linear_combination -h_prod_
                exact n18

theorem proof_parallel_judgment_ratio_segments {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt)
    (hwfd1 : (D ≠ E))
    (h1 : (GeoLib.between A D B))
    (h2 : (GeoLib.between A E C))
    (h3 : (GeoLib.eqratio A D B D A E C E))
    (h4 : (GeoLib.ncoll A B C))
    : (GeoLib.para_strict (EuclidGeom.lineOf D E) (EuclidGeom.lineOf B C)) := by
    obtain ⟨pl, h_pl_1, h_pl_2⟩ := GeoLib.Builtins.exists_parallel_through D (EuclidGeom.lineOf B C) (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.ncoll_ne_23 h4))
    have k0 : (¬ (GeoLib.para (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B C))) := (GeoLib.Builtins.not_para_line_comm_right (GeoLib.Builtins.not_para_line_comm_left (proof_triangle_sides_not_parallel C A B (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h4)))))
    obtain ⟨R, h_R_1, h_R_2⟩ := GeoLib.Builtins.exists_intersection_lines (EuclidGeom.lineOf A C) pl (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.between_ne_13 h2)) (GeoLib.Builtins.validLine_of_onLine h_pl_1) (GeoLib.Builtins.not_para_lineOf_comm_left (GeoLib.Builtins.not_para_of_para_ncoll h_pl_2 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h4))))
    have s1 : (GeoLib.eqratio A D A R B D C R) := (GeoLib.Builtins.eqratio_alt (proof_parallel_lines_proportional_segments A B C D R (GeoLib.Builtins.between_coll h1) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_R_1)) (GeoLib.Builtins.para_strict_of_para_lineOf_ncoll h_pl_1 h_R_2 (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h4)) h1)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_R_1))) h_pl_2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h4))) (GeoLib.Builtins.between_symm h1)))))) h4))
    have s2 : (GeoLib.eqratio A E A R C E C R) := by
      have h_er_0 : GeoLib.eqratio A D A R B D C R := s1
      unfold GeoLib.eqratio at h_er_0
      have h_er_2 : GeoLib.eqratio A D B D A E C E := h3
      unfold GeoLib.eqratio at h_er_2
      have h_erc_4 : ((EuclidGeom.segLen C R) * (EuclidGeom.segLen A E)) = ((EuclidGeom.segLen A R) * (EuclidGeom.segLen C E)) := by
        have h_e1_ := h_er_0
        have h_e2_ := h_er_2.symm
        have h_nf1_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_12 h1)))
        have h_nf2_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.between_ne_23 h1))))
        have h_prod_ := congrArg₂ (· * ·) h_e1_ h_e2_
        apply mul_left_cancel₀ h_nf1_
        apply mul_left_cancel₀ h_nf2_
        linear_combination h_prod_
      unfold GeoLib.eqratio
      have h_e1_ := h_er_0
      have h_e2_ := h_er_2.symm
      have h_nf1_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_12 h1)))
      have h_nf2_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.between_ne_23 h1))))
      have h_prod_ := congrArg₂ (· * ·) h_e1_ h_e2_
      apply mul_left_cancel₀ h_nf1_
      apply mul_left_cancel₀ h_nf2_
      linear_combination h_prod_
    have s2b : (GeoLib.between A R C) := (proof_parallel_cut_inner_between A B C D R h1 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_R_1)) (GeoLib.Builtins.para_strict_of_para_lineOf_ncoll h_pl_1 h_R_2 (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h4)) h1)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_R_1))) h_pl_2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h4))) (GeoLib.Builtins.between_symm h1)))))) h4)
    have s3 : (GeoLib.same_point E R) := (GeoLib.Statements.segment_ratio_point_unique A C E R h2 s2b (GeoLib.Builtins.eqratio_alt s2))
    have s4 : (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf D E)) := (GeoLib.Statements.para_line_extend B C E D D hwfd1 (by have h_sp_ := s3; unfold GeoLib.same_point at h_sp_; rw [h_sp_]; exact (GeoLib.Builtins.para_strict_symm (GeoLib.Builtins.para_strict_of_para_lineOf_ncoll h_pl_1 h_R_2 (Ne.symm (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm s3) (Ne.symm hwfd1))) h_pl_2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h4))) (GeoLib.Builtins.between_symm h1)))))))) (GeoLib.Builtins.coll_refl_23 E D))
    exact (GeoLib.Builtins.para_strict_symm s4)

theorem proof_parallel_projection_preserves_ratio {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.coll A B C))
    (h2 : (GeoLib.coll D E F))
    (h3 : (GeoLib.para_strict (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B E)))
    (h4 : (GeoLib.para_strict (EuclidGeom.lineOf B E) (EuclidGeom.lineOf C F)))
    : (GeoLib.eqratio A B B C D E E F) := by
    have n1 : (GeoLib.ncoll A B E) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear B E A D (GeoLib.Builtins.para_strict_symm h3))).1))
    have n2 : (GeoLib.ncoll B D E) := (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear B E D A (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_symm h3)))).1)
    have n3 : (GeoLib.ncoll B C E) := (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear B E C F h4)).1)
    have n4 : (GeoLib.ncoll B E F) := ((GeoLib.Statements.para_strict_noncollinear B E F C (GeoLib.Builtins.para_strict_line_comm_right h4))).1
    have s1 : ((EuclidGeom.triArea A B E) = (EuclidGeom.triArea D B E)) := (proof_parallel_equal_area A D B E h3)
    have s2 : ((EuclidGeom.triArea C B E) = (EuclidGeom.triArea F B E)) := (proof_parallel_equal_area C F B E (GeoLib.Builtins.para_strict_symm h4))
    have s3 : (((EuclidGeom.triArea A B E) / (EuclidGeom.triArea C B E)) = ((EuclidGeom.segLen A B) / (EuclidGeom.segLen B C))) := (proof_triangle_area_ratio_shared_base A C B E h1 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear B E C F h4).1))))
    have s4 : (((EuclidGeom.triArea D B E) / (EuclidGeom.triArea F B E)) = ((EuclidGeom.segLen D E) / (EuclidGeom.segLen E F))) := by
      have h_raw := (proof_triangle_area_ratio_shared_base D F E B h2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.para_strict_noncollinear B E C F h4).2)))))
      try rw [GeoLib.Builtins.triArea_swap_12 D B E] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_12 D B E]
      try rw [GeoLib.Builtins.triArea_swap_23 D E B] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_23 D E B]
      try rw [GeoLib.Builtins.triArea_swap_12 D B E] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_12 D B E]
      try rw [GeoLib.Builtins.triArea_swap_12 F B E] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_12 F B E]
      try rw [GeoLib.Builtins.triArea_swap_23 B F E] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_23 B F E]
      try rw [GeoLib.Builtins.triArea_swap_12 F E B] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_12 F E B]
      try rw [GeoLib.Builtins.triArea_swap_23 E F B] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_23 E F B]
      try rw [GeoLib.Builtins.triArea_swap_12 E B F] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_12 E B F]
      linear_combination h_raw
    have s5 : (GeoLib.eqratio A B B C D E E F) := by
      unfold GeoLib.eqratio
      have h_d1_ := s3
      have h_d2_ := s4
      have h_lhs_eq_ : (((EuclidGeom.triArea A B E) = (EuclidGeom.triArea D B E))) := by
        try rw [GeoLib.Builtins.triArea_swap_12 D B E] at s1
        try rw [GeoLib.Builtins.triArea_swap_12 D B E]
        linear_combination (1 : ℝ) * s1
      have h_den_eq_ : (((EuclidGeom.triArea C B E) = (EuclidGeom.triArea F B E))) := by
        try rw [GeoLib.Builtins.triArea_swap_12 C B E] at s2
        try rw [GeoLib.Builtins.triArea_swap_12 C B E]
        try rw [GeoLib.Builtins.triArea_swap_12 F B E] at s2
        try rw [GeoLib.Builtins.triArea_swap_12 F B E]
        try rw [GeoLib.Builtins.triArea_swap_23 B F E] at s2
        try rw [GeoLib.Builtins.triArea_swap_23 B F E]
        linear_combination (1 : ℝ) * s2
      rw [h_lhs_eq_, h_den_eq_] at h_d1_
      have h_div_ := h_d1_.symm.trans h_d2_
      have h_nz1_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.para_strict_noncollinear B E C F h4).1))))
      have h_nz2_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.para_strict_noncollinear B E C F h4).2))))
      have h_cr_ := (div_eq_div_iff h_nz1_ h_nz2_).mp h_div_
      first | linear_combination h_cr_ | linear_combination -h_cr_
    exact s5

theorem proof_similar_triangle_judgment_aa {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.eqangle B A C E D F))
    (h2 : (GeoLib.eqangle A B C D E F))
    (h3 : (GeoLib.ncoll A B C))
    : (GeoLib.simtri A B C D E F) := by
    rcases GeoLib.Builtins.segLen_trichotomy A B D E with c1 | c2 | c3
    · have u1 : (GeoLib.congtri A B C D E F) := (proof_congruent_triangle_judgment_asa A B C D E F h1 c1 h2 h3)
      have u2 : (GeoLib.simtri A B C D E F) := GeoLib.Builtins.congtri_simtri u1
      exact u2
    · obtain ⟨G, h_G_1, h_G_2, h_G_3⟩ := GeoLib.Builtins.exists_point_on_ray_len A B D E (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h1)) (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1))
      obtain ⟨H, h_H_1, h_H_2, h_H_3⟩ := GeoLib.Builtins.exists_point_on_ray_len A C D F (GeoLib.Builtins.eqangle_ne_23 h1) (GeoLib.Builtins.eqangle_ne_56 h1)
      have s0a : (GeoLib.gt (EuclidGeom.segLen A B) (EuclidGeom.segLen A G)) := by
        have h_ci_0 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_G_1))
        have h_ci_1 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_G_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1))))
        have h_diff : ((EuclidGeom.segLen A B) - (EuclidGeom.segLen A G)) = ((EuclidGeom.segLen A B) - (EuclidGeom.segLen D E)) := by
          unfold GeoLib.cong at h_G_2
          linear_combination (-1 : ℝ) * h_G_2
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos c2)
      have s0b : (GeoLib.between A G B) := (GeoLib.Statements.ray_shorter_between A G B (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B G h_G_1).1)) (GeoLib.Builtins.not_between_of_onRay h_G_1) s0a (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_G_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1)))))
      have s1 : (GeoLib.eqangle B A C G A H) := ((GeoLib.Builtins.eqangle_onRay_both h_G_1 (Ne.symm (GeoLib.Builtins.cong_ne_left h_G_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1)))) h_H_1 (Ne.symm (GeoLib.Builtins.cong_ne_left h_H_2 (GeoLib.Builtins.eqangle_ne_56 h1))) (GeoLib.Builtins.eqangle_ne_12 h1) (Ne.symm (GeoLib.Builtins.eqangle_ne_23 h1))).symm)
      have s2 : (GeoLib.eqangle E D F G A H) := by
        refine ⟨(GeoLib.Builtins.eqangle_ne_45 h1), (GeoLib.Builtins.eqangle_ne_56 h1), (Ne.symm (GeoLib.Builtins.cong_ne_left h_G_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1)))), (GeoLib.Builtins.cong_ne_left h_H_2 (GeoLib.Builtins.eqangle_ne_56 h1)), ?_⟩
        have s1 := GeoLib.Builtins.eqangle_eq s1
        have h1 := GeoLib.Builtins.eqangle_eq h1
        linear_combination (1 : ℝ) * s1 + (-1 : ℝ) * h1
      have s3 : (GeoLib.congtri A G H D E F) := (GeoLib.Statements.congruent_triangle_judgment_sas A G H D E F (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h3)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B G h_G_1).1))) (GeoLib.Builtins.cong_ne_left h_G_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1))))))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A C H h_H_1).1))) (GeoLib.Builtins.cong_ne_left h_H_2 (GeoLib.Builtins.eqangle_ne_56 h1)))) h_G_2 (GeoLib.Builtins.eqangle_symm s2) h_H_2)
      have s4 : (GeoLib.eqangle A G H D E F) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 G A H E D F (Ne.symm (GeoLib.Builtins.cong_ne_left h_G_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1)))) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.congtri_ncoll_left s3)) (GeoLib.Builtins.eqangle_ne_45 h1) (GeoLib.Builtins.eqangle_ne_56 h2) (GeoLib.Builtins.congtri_swap_12 s3))
      have s5 : (GeoLib.eqangle A B C A G H) := by
        refine ⟨(Ne.symm (GeoLib.Builtins.eqangle_ne_12 h1)), (GeoLib.Builtins.eqangle_ne_23 h2), (GeoLib.Builtins.cong_ne_left h_G_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1))), (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.congtri_ncoll_left s3)), ?_⟩
        have s4 := GeoLib.Builtins.eqangle_eq s4
        have h2 := GeoLib.Builtins.eqangle_eq h2
        linear_combination (-1 : ℝ) * s4 + (1 : ℝ) * h2
      have s6 : (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf G H)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Statements.parallel_judgment_corresponding_angle C B A H G A (GeoLib.Builtins.corresponding_of_ray_between h3 s0b h_H_1 (Ne.symm (GeoLib.Builtins.cong_ne_left h_H_2 (GeoLib.Builtins.eqangle_ne_56 h1)))) (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs s5)) (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3))) (GeoLib.Builtins.between_symm s0b)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.congtri_ncoll_left s3)))) ((GeoLib.Statements.onRay_collinear_forward A B G h_G_1).1) (GeoLib.Builtins.between_ne_23 s0b))))))
      have s7 : (GeoLib.simtri A B C A G H) := (proof_parallel_cut_triangle_similar A B C G H (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B G h_G_1).1)) (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A C H h_H_1).1)) (GeoLib.Builtins.para_strict_symm s6) h3)
      have s8 : (GeoLib.simtri A B C D E F) := GeoLib.Builtins.simtri_trans s7 (GeoLib.Builtins.congtri_simtri s3)
      exact s8
    · obtain ⟨P, h_P_1, h_P_2, h_P_3⟩ := GeoLib.Builtins.exists_point_on_ray_len A B D E (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h1)) (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1))
      obtain ⟨Q, h_Q_1, h_Q_2, h_Q_3⟩ := GeoLib.Builtins.exists_point_on_ray_len A C D F (GeoLib.Builtins.eqangle_ne_23 h1) (GeoLib.Builtins.eqangle_ne_56 h1)
      have v0a : (GeoLib.gt (EuclidGeom.segLen A P) (EuclidGeom.segLen A B)) := by
        have h_ci_0 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_P_1))
        have h_ci_1 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_P_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1))))
        have h_diff : ((EuclidGeom.segLen A P) - (EuclidGeom.segLen A B)) = ((EuclidGeom.segLen D E) - (EuclidGeom.segLen A B)) := by
          unfold GeoLib.cong at h_P_2
          linear_combination (1 : ℝ) * h_P_2
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos c3)
      have v0b : (GeoLib.between A B P) := (GeoLib.Statements.ray_shorter_between A B P (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B P h_P_1).1))) (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_P_1)) v0a (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h1))))
      have v1 : (GeoLib.eqangle B A C P A Q) := ((GeoLib.Builtins.eqangle_onRay_both h_P_1 (Ne.symm (GeoLib.Builtins.cong_ne_left h_P_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1)))) h_Q_1 (Ne.symm (GeoLib.Builtins.cong_ne_left h_Q_2 (GeoLib.Builtins.eqangle_ne_56 h1))) (GeoLib.Builtins.eqangle_ne_12 h1) (Ne.symm (GeoLib.Builtins.eqangle_ne_23 h1))).symm)
      have v2 : (GeoLib.eqangle E D F P A Q) := by
        refine ⟨(GeoLib.Builtins.eqangle_ne_45 h1), (GeoLib.Builtins.eqangle_ne_56 h1), (Ne.symm (GeoLib.Builtins.cong_ne_left h_P_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1)))), (GeoLib.Builtins.cong_ne_left h_Q_2 (GeoLib.Builtins.eqangle_ne_56 h1)), ?_⟩
        have v1 := GeoLib.Builtins.eqangle_eq v1
        have h1 := GeoLib.Builtins.eqangle_eq h1
        linear_combination (1 : ℝ) * v1 + (-1 : ℝ) * h1
      have v3 : (GeoLib.congtri A P Q D E F) := (GeoLib.Statements.congruent_triangle_judgment_sas A P Q D E F (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 h3) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A C Q h_Q_1).1))) (GeoLib.Builtins.cong_ne_left h_Q_2 (GeoLib.Builtins.eqangle_ne_56 h1)))))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B P h_P_1).1))) (GeoLib.Builtins.cong_ne_left h_P_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1)))))) h_P_2 (GeoLib.Builtins.eqangle_symm v2) h_Q_2)
      have v4 : (GeoLib.eqangle A P Q D E F) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 P A Q E D F (Ne.symm (GeoLib.Builtins.cong_ne_left h_P_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1)))) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.congtri_ncoll_left v3)) (GeoLib.Builtins.eqangle_ne_45 h1) (GeoLib.Builtins.eqangle_ne_56 h2) (GeoLib.Builtins.congtri_swap_12 v3))
      have v5 : (GeoLib.eqangle A B C A P Q) := by
        refine ⟨(Ne.symm (GeoLib.Builtins.eqangle_ne_12 h1)), (GeoLib.Builtins.eqangle_ne_23 h2), (GeoLib.Builtins.cong_ne_left h_P_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h1))), (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.congtri_ncoll_left v3)), ?_⟩
        have v4 := GeoLib.Builtins.eqangle_eq v4
        have h2 := GeoLib.Builtins.eqangle_eq h2
        linear_combination (-1 : ℝ) * v4 + (1 : ℝ) * h2
      have v6 : (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf P Q)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Statements.parallel_judgment_corresponding_angle C B A Q P A (GeoLib.Builtins.corresponding_of_ray_between_outer h3 v0b h_Q_1 (Ne.symm (GeoLib.Builtins.cong_ne_left h_Q_2 (GeoLib.Builtins.eqangle_ne_56 h1)))) (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs v5)) (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B P h_P_1).1)))) (GeoLib.Builtins.between_ne_23 v0b)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.congtri_ncoll_left v3)))) (GeoLib.Builtins.between_symm v0b))))))
      have v7 : (GeoLib.simtri A B C A P Q) := (proof_parallel_cut_triangle_similar A B C P Q (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B P h_P_1).1)) (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A C Q h_Q_1).1)) (GeoLib.Builtins.para_strict_symm v6) h3)
      have v8 : (GeoLib.simtri A B C D E F) := GeoLib.Builtins.simtri_trans v7 (GeoLib.Builtins.congtri_simtri v3)
      exact v8

theorem proof_angle_bisector_ratio_theorem {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (L : EuclidGeom.Ray Pt)
    (h1 : (GeoLib.isAngleBisectorRay L B A C))
    (h2 : (GeoLib.onRay D L))
    (h3 : (GeoLib.onLine D (EuclidGeom.rayToLine L)))
    (h4 : (GeoLib.coll B C D))
    : (GeoLib.eqratio A B A C B D C D) := by
    obtain ⟨l, h_l_1, h_l_2⟩ := GeoLib.Builtins.exists_parallel_through C (EuclidGeom.rayToLine L) (GeoLib.Builtins.validLine_of_isAngleBisector (GeoLib.Builtins.isAngleBisectorRay_to_line h1))
    obtain ⟨K, h_K_1, h_K_2⟩ := GeoLib.Builtins.exists_point_on_line_ne (EuclidGeom.rayToLine L) A (GeoLib.Builtins.validLine_of_isAngleBisector (GeoLib.Builtins.isAngleBisectorRay_to_line h1))
    have k0 : (GeoLib.onLine A (EuclidGeom.rayToLine L)) := (GeoLib.Statements.angle_bisector_def (EuclidGeom.rayToLine L) B A C (GeoLib.Builtins.isAngleBisectorRay_to_line h1))
    have k1 : (GeoLib.ncoll A B K) := (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (proof_angle_bisector_point_off_side K B A C (EuclidGeom.rayToLine L) (GeoLib.Builtins.isAngleBisectorRay_to_line h1) h_K_1 h_K_2)))
    have k2 : (¬ (GeoLib.para (EuclidGeom.lineOf A B) (EuclidGeom.lineOf A K))) := (proof_triangle_sides_not_parallel A B K k1)
    obtain ⟨E, h_E_1, h_E_2⟩ := GeoLib.Builtins.exists_intersection_lines l (EuclidGeom.lineOf A B) (GeoLib.Builtins.validLine_of_onLine h_l_1) (GeoLib.Builtins.validLine_lineOf (Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1))))) (GeoLib.Builtins.not_para_symm (GeoLib.Builtins.not_para_of_para_onLines_ncoll h_l_2 h_K_1 k0 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 k1))))
    have n0 : (GeoLib.ncoll A B C) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Statements.angle_bisector_ncoll (EuclidGeom.rayToLine L) B A C (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))
    by_cases h_em : (GeoLib.same_point A D)
    · have dc1 := h_em
      have e1 : (GeoLib.coll A B C) := by
        have h_sub := (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h4))
        have h_eq_ := dc1
        unfold GeoLib.same_point at h_eq_
        first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
      exact False.elim ((GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1))) e1)
    · have dc2 := h_em
      have i0 : (GeoLib.interior D B A C) := (GeoLib.Statements.angle_bisector_ray_interior D B A C L h1 h2 h3 (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h4)))))
      have i1 : (GeoLib.between B D C) := (GeoLib.Statements.crossbar A B C D D i0 (GeoLib.Builtins.coll_refl_23 A D) h4)
      have sL : (GeoLib.onLine A (EuclidGeom.rayToLine L)) := (GeoLib.Statements.angle_bisector_def (EuclidGeom.rayToLine L) B A C (GeoLib.Builtins.isAngleBisectorRay_to_line h1))
      have p1 : (GeoLib.sameSide C E (EuclidGeom.lineOf A D)) := (GeoLib.Statements.para_strict_same_side A D C E (GeoLib.Builtins.para_strict_symm (GeoLib.Builtins.para_strict_of_para_onLines_ncoll h_l_1 h_E_1 (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_E_2)))) k0 h3 h_l_2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))) (GeoLib.Builtins.between_symm i1))))))
      have p2 : (¬ (GeoLib.sameSide B C (EuclidGeom.lineOf A D))) := (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Statements.segment_crosses_line_opposite_side B D C A i1 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1))) i1)))))
      have p3 : (¬ (GeoLib.sameSide B E (EuclidGeom.lineOf A D))) := (GeoLib.Builtins.not_sameSide_symm (GeoLib.Statements.same_side_opposite_side C E B (EuclidGeom.lineOf A D) p1 (GeoLib.Builtins.not_sameSide_symm p2)))
      have p4 : (¬ (GeoLib.sameSide_inclusive B E (EuclidGeom.lineOf A D))) := (GeoLib.Statements.opposite_side_strict B E A D p3 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1))) i1)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear A D C E p1).2))))
      have p5 : (GeoLib.between B A E) := (GeoLib.Statements.opposite_side_crossing_between B E A D A p4 (GeoLib.Builtins.coll_refl_13 A D) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_E_2))))
      have p6 : (GeoLib.sameSide C D (EuclidGeom.lineOf A B)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides B A C D i0)).1))
      have p6b : (GeoLib.sameSide B D (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides C A B D (GeoLib.Builtins.interior_symm i0))).1))
      have p7 : (¬ (GeoLib.sameSide B E (EuclidGeom.lineOf A C))) := (GeoLib.Statements.segment_crosses_line_opposite_side B A E C p5 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))
      have p8 : (¬ (GeoLib.sameSide D E (EuclidGeom.lineOf A C))) := (GeoLib.Statements.same_side_opposite_side B D E (EuclidGeom.lineOf A C) p6b p7)
      have p9 : (GeoLib.alternate_interior A C E C A D (EuclidGeom.lineOf A C)) := (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Statements.alternate_interior_on_segment E C A D (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Builtins.not_sameSide_symm p8)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1))))) (GeoLib.Builtins.coll_of_onLine_lineOf h_E_2) (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear A D C E p1).2))))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A D C E p1).1)))))
      have p10 : (¬ (GeoLib.between A E B)) := ((GeoLib.Statements.between_unique_middle E A B (GeoLib.Builtins.between_symm p5))).1
      have p11 : (GeoLib.corresponding B A D B E C (EuclidGeom.lineOf A E)) := (GeoLib.Builtins.corresponding_line_comm (GeoLib.Builtins.corresponding_swap_2 (GeoLib.Builtins.corresponding_swap_1 (GeoLib.Builtins.corresponding_symm (GeoLib.Statements.corresponding_from_position C E B D A B (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_E_2))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_E_2))) (GeoLib.Builtins.sameSide_coll_replace p6 (GeoLib.Builtins.coll_of_onLine_lineOf h_E_2) (GeoLib.Builtins.coll_refl_13 A B) (Ne.symm (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear A D C E p1).2)))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1))))) (GeoLib.Builtins.coll_of_onLine_lineOf h_E_2) (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear A D C E p1).2)))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A D C E p1).2))) (GeoLib.Builtins.not_between_symm p10) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.between_ne_13 p5))) (GeoLib.Builtins.between_symm p5))))))
      have s0 : (GeoLib.eqangle B A D C A D) := (GeoLib.Statements.angle_bisector_property_angle_equal D B A C (EuclidGeom.rayToLine L) (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h4))) (GeoLib.Builtins.isAngleBisectorRay_to_line h1) h3)
      have s1 : (GeoLib.eqangle B A D B E C) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (proof_parallel_property_corresponding_angle D A B C E B (GeoLib.Builtins.para_strict_of_para_onLines_ncoll h3 k0 (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h4)))) h_l_1 h_E_1 (GeoLib.Builtins.para_symm h_l_2) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_E_2)) (GeoLib.Builtins.between_ne_13 p5)))) (GeoLib.Builtins.between_symm i1)))))) (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear A D C E p1).2)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1))))) (GeoLib.Builtins.coll_of_onLine_lineOf h_E_2) (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear A D C E p1).2))))) (GeoLib.Builtins.corresponding_swap_2 (GeoLib.Builtins.corresponding_swap_1 p11)))))
      have s2 : (GeoLib.eqangle A C E C A D) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (proof_parallel_property_alternate_interior_angle E C A D A C (GeoLib.Builtins.para_strict_of_para_onLines_ncoll h_E_1 h_l_1 (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_E_2))))) h3 k0 h_l_2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A D C E p1).2))))) (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1))))) (GeoLib.Builtins.coll_of_onLine_lineOf h_E_2) (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear A D C E p1).2))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear A D C E p1).1))) (GeoLib.Builtins.alternate_interior_line_comm (GeoLib.Builtins.alternate_interior_swap_2 (GeoLib.Builtins.alternate_interior_swap_1 p9))))))
      have s3 : (GeoLib.eqangle A C E A E C) := by
        have h_ray_0 := GeoLib.Builtins.ang_ray_between_right C p5
        refine ⟨(GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1))), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_E_2)))), (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear A D C E p1).2)), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_of_onLine_lineOf h_E_2))))), ?_⟩
        have s0 := GeoLib.Builtins.eqangle_eq s0
        have s1 := GeoLib.Builtins.eqangle_eq s1
        have s2 := GeoLib.Builtins.eqangle_eq s2
        try rw [GeoLib.Builtins.angMeasure_comm C E A] at s0
        try rw [GeoLib.Builtins.angMeasure_comm C E A] at s1
        try rw [GeoLib.Builtins.angMeasure_comm C E A] at s2
        try rw [GeoLib.Builtins.angMeasure_comm C E A] at h_ray_0
        try rw [GeoLib.Builtins.angMeasure_comm C E A]
        try rw [GeoLib.Builtins.angMeasure_comm C E B] at s0
        try rw [GeoLib.Builtins.angMeasure_comm C E B] at s1
        try rw [GeoLib.Builtins.angMeasure_comm C E B] at s2
        try rw [GeoLib.Builtins.angMeasure_comm C E B] at h_ray_0
        try rw [GeoLib.Builtins.angMeasure_comm C E B]
        linear_combination (-1 : ℝ) * s0 + (1 : ℝ) * s1 + (1 : ℝ) * s2 + (-1 : ℝ) * h_ray_0
      have s4 : (GeoLib.cong A C A E) := (proof_isosceles_triangle_judgment_angle_equal A C E s3 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1))))) (GeoLib.Builtins.coll_of_onLine_lineOf h_E_2) (GeoLib.Builtins.ncoll_ne_13 ((GeoLib.Statements.same_side_noncollinear A D C E p1).2)))))
      have r1 : (GeoLib.eqangle A B C A B D) := by
        have h_ray_0 := GeoLib.Builtins.ang_ray_between_left A i1
        refine ⟨(Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))), (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1))), (Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))), (GeoLib.Builtins.between_ne_12 i1), ?_⟩
        linear_combination (-1 : ℝ) * h_ray_0
      have r2 : (GeoLib.eqangle A B C C B E) := by
        have h_ray_0 := GeoLib.Builtins.ang_ray_between_left C p5
        refine ⟨(Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))), (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1))), (Ne.symm (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))), (GeoLib.Builtins.between_ne_13 p5), ?_⟩
        try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_ray_0
        try rw [GeoLib.Builtins.angMeasure_comm C B A]
        linear_combination (1 : ℝ) * h_ray_0
      have r3 : (GeoLib.eqangle A B D C B E) := by
        refine ⟨(Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))), (GeoLib.Builtins.between_ne_12 i1), (Ne.symm (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.isAngleBisector_ncoll (GeoLib.Builtins.isAngleBisectorRay_to_line h1)))), (GeoLib.Builtins.between_ne_13 p5), ?_⟩
        have r1 := GeoLib.Builtins.eqangle_eq r1
        have r2 := GeoLib.Builtins.eqangle_eq r2
        linear_combination (-1 : ℝ) * r1 + (1 : ℝ) * r2
      have s7 : (GeoLib.simtri A B D E B C) := (proof_similar_triangle_judgment_aa A B D E B C s1 (GeoLib.Builtins.eqangle_swap_rhs r3) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 p4)))
      have s8 : (GeoLib.eqratio A B B D B E B C) := (GeoLib.Builtins.eqratio_swap_3 (GeoLib.Builtins.eqratio_alt ((GeoLib.Statements.similar_triangle_property_ratio A B D E B C s7)).1))
      have s10 : (((EuclidGeom.segLen A B) + (EuclidGeom.segLen E A)) = (EuclidGeom.segLen E B)) := by
        have h_raw := (GeoLib.Statements.segment_sum_split B A E (GeoLib.Builtins.between_to_inclusive p5))
        try rw [GeoLib.Builtins.segLen_comm B A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm B A]
        try rw [GeoLib.Builtins.segLen_comm E A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm E A]
        try rw [GeoLib.Builtins.segLen_comm E B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm E B]
        linear_combination h_raw
      have s11 : (((EuclidGeom.segLen B D) + (EuclidGeom.segLen D C)) = (EuclidGeom.segLen B C)) := (GeoLib.Statements.segment_sum_split B D C (GeoLib.Builtins.between_to_inclusive i1))
      have s9 : (GeoLib.eqratio A B A C B D C D) := by
        have h_er_0 : GeoLib.eqratio A B B D B E B C := s8
        unfold GeoLib.eqratio at h_er_0
        unfold GeoLib.eqratio
        have h_ms_0 := s4
        unfold GeoLib.cong at h_ms_0
        have h_ms_1 := s10
        try rw [GeoLib.Builtins.segLen_comm E A] at h_ms_1
        try rw [GeoLib.Builtins.segLen_comm E B] at h_ms_1
        have h_ms_2 := s11
        try rw [GeoLib.Builtins.segLen_comm D C] at h_ms_2
        try rw [← h_ms_0]
        try rw [← h_ms_1]
        try rw [← h_ms_2]
        try rw [← h_ms_0]
        try rw [← h_ms_1]
        try rw [← h_ms_2]
        have h_mc_0 := h_er_0
        try rw [← h_ms_0] at h_mc_0
        try rw [← h_ms_1] at h_mc_0
        try rw [← h_ms_2] at h_mc_0
        try rw [← h_ms_0] at h_mc_0
        try rw [← h_ms_1] at h_mc_0
        try rw [← h_ms_2] at h_mc_0
        linear_combination h_mc_0
      exact s9

theorem proof_power_of_point_tangent {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (T : Pt) (A : Pt) (B : Pt) (O : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.tangent (EuclidGeom.lineOf P T) W T))
    (h3 : (GeoLib.onCircle A W))
    (h4 : (GeoLib.onCircle B W))
    (h5 : (GeoLib.between P A B))
    : (((EuclidGeom.segLen P T) ^ (2 : ℕ)) = ((EuclidGeom.segLen P A) * (EuclidGeom.segLen P B))) := by
    have d1 : (GeoLib.ncoll A P T) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Statements.tangent_secant_noncollinear P A B T O W h1 h2 h3 h4 h5)))
    have s1 : (GeoLib.eqangle A T P P B T) := (proof_tangent_chord_angle P T A B W (GeoLib.Builtins.ncoll_ne_13 d1) (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 d1))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll h5)))) h2 h3 h4 h5)
    have s3 : (GeoLib.simtri A P T T P B) := (GeoLib.Builtins.simtri_swap_12 (GeoLib.Builtins.simtri_swap_23 (proof_similar_triangle_judgment_aa P T A P B T (by
          refine ⟨(Ne.symm (GeoLib.Builtins.tangent_ne h2)), (GeoLib.Builtins.between_ne_12 h5), (Ne.symm (GeoLib.Builtins.between_ne_13 h5)), (GeoLib.Builtins.tangent_ne h2), ?_⟩
          have h_rw2_ := (GeoLib.Builtins.ang_ray_between_left T h5)
          try rw [GeoLib.Builtins.angMeasure_comm T P B] at h_rw2_
          try rw [GeoLib.Builtins.angMeasure_comm T P B]
          try rw [GeoLib.Builtins.angMeasure_comm T P A] at h_rw2_
          try rw [GeoLib.Builtins.angMeasure_comm T P A]
          try rw [h_rw2_]
          try rw [← h_rw2_]
          try rw [GeoLib.Builtins.angMeasure_comm T P A]
          try rw [GeoLib.Builtins.angMeasure_comm T P A]
          try rfl) (GeoLib.Builtins.eqangle_swap_lhs s1) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 d1)))))
    have s4 : (GeoLib.eqratio A P P T P T B P) := (GeoLib.Builtins.eqratio_swap_4 (GeoLib.Builtins.eqratio_swap_2 ((GeoLib.Statements.similar_triangle_property_ratio A P T T P B s3)).1))
    have s5 : (((EuclidGeom.segLen P T) ^ (2 : ℕ)) = ((EuclidGeom.segLen P A) * (EuclidGeom.segLen P B))) := (GeoLib.Builtins.eqratio_sq_eq_mul (GeoLib.Builtins.eqratio_swap_3 (GeoLib.Builtins.eqratio_swap_2 (GeoLib.Builtins.eqratio_symm s4))))
    exact s5

theorem proof_pythagorean_theorem {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : ((EuclidGeom.angMeasure A C B) = (90 : ℝ)))
    : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen C A) ^ (2 : ℕ)))) := by
    obtain ⟨D, h_D_1, h_D_2⟩ := GeoLib.Builtins.exists_foot C A B (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))
    have b1 : (GeoLib.gt (EuclidGeom.angMeasure A B C) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range A B C (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll h1)))).1
    have b2 : (GeoLib.gt (EuclidGeom.angMeasure B A C) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range B A C (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll h1))))).1
    have b3 : ((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C A)) + (EuclidGeom.angMeasure C A B)) = (180 : ℝ)) := (proof_triangle_angle_sum A B C (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll h1)))
    have b4 : (GeoLib.gt (90 : ℝ) (EuclidGeom.angMeasure B A C)) := by
      have h_diff : ((90 : ℝ) - (EuclidGeom.angMeasure B A C)) = ((EuclidGeom.angMeasure A B C) - (0 : ℝ)) := by
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at b3
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h1
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        try rw [GeoLib.Builtins.angMeasure_comm C A B] at b3
        try rw [GeoLib.Builtins.angMeasure_comm C A B] at h1
        try rw [GeoLib.Builtins.angMeasure_comm C A B]
        linear_combination (-1 : ℝ) * b3 + (1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos b1)
    have b5 : (GeoLib.gt (90 : ℝ) (EuclidGeom.angMeasure A B C)) := by
      have h_diff : ((90 : ℝ) - (EuclidGeom.angMeasure A B C)) = ((EuclidGeom.angMeasure B A C) - (0 : ℝ)) := by
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at b3
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h1
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        try rw [GeoLib.Builtins.angMeasure_comm C A B] at b3
        try rw [GeoLib.Builtins.angMeasure_comm C A B] at h1
        try rw [GeoLib.Builtins.angMeasure_comm C A B]
        linear_combination (-1 : ℝ) * b3 + (1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos b2)
    have b6 : (GeoLib.between A D B) := (GeoLib.Statements.foot_between_when_angles_acute A B C D (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll h1)) (GeoLib.Builtins.coll_swap_23 h_D_1) h_D_2 b4 b5)
    have s1 : ((EuclidGeom.angMeasure C D B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 C D B A (GeoLib.Builtins.between_ne_23 b6) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left h_D_2)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h_D_1)))
    have s2 : ((EuclidGeom.angMeasure A D C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 A D C D (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h_D_1)))) (GeoLib.Builtins.perp_symm (GeoLib.Builtins.perp_coll_replace_right h_D_2 h_D_1 (GeoLib.Builtins.coll_refl_13 A B) (Ne.symm (GeoLib.Builtins.between_ne_12 b6)))) (GeoLib.Builtins.coll_refl_23 C D))
    have s3 : (GeoLib.eqangle A C B B D C) := by
      refine ⟨(GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.right_angle_ncoll h1)), (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1)), (Ne.symm (GeoLib.Builtins.between_ne_23 b6)), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h_D_1)))), ?_⟩
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at h1
      try rw [GeoLib.Builtins.angMeasure_comm C D B]
      linear_combination (-1 : ℝ) * s1 + (1 : ℝ) * h1
    have s4 : (GeoLib.simtri A B C C B D) := (GeoLib.Builtins.simtri_swap_12 (GeoLib.Builtins.simtri_swap_23 (proof_similar_triangle_judgment_aa B C A B D C (by
          refine ⟨(GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1)), (Ne.symm (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1))), (GeoLib.Builtins.between_ne_23 b6), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1))), ?_⟩
          have h_rw2_ := (GeoLib.Builtins.ang_ray_between_right C b6)
          try rw [GeoLib.Builtins.angMeasure_comm D B C] at h_rw2_
          try rw [GeoLib.Builtins.angMeasure_comm D B C]
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_rw2_
          try rw [GeoLib.Builtins.angMeasure_comm C B A]
          try rw [h_rw2_]
          try rw [← h_rw2_]
          try rw [GeoLib.Builtins.angMeasure_comm C B A]
          try rw [GeoLib.Builtins.angMeasure_comm C B A]
          try rfl) (GeoLib.Builtins.eqangle_swap_lhs s3) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1)))))))
    have s5 : (GeoLib.eqangle A C B A D C) := by
      refine ⟨(GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.right_angle_ncoll h1)), (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1)), (GeoLib.Builtins.between_ne_12 b6), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h_D_1)))), ?_⟩
      linear_combination (-1 : ℝ) * s2 + (1 : ℝ) * h1
    have s6 : (GeoLib.simtri A B C A C D) := (GeoLib.Builtins.simtri_swap_23 (proof_similar_triangle_judgment_aa A C B A D C (by
          refine ⟨(Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.right_angle_ncoll h1))), (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1)), (Ne.symm (GeoLib.Builtins.between_ne_12 b6)), (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.right_angle_ncoll h1)), ?_⟩
          have h_rw2_ := (GeoLib.Builtins.ang_ray_between_left C b6)
          try rw [GeoLib.Builtins.angMeasure_comm D A C] at h_rw2_
          try rw [GeoLib.Builtins.angMeasure_comm D A C]
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_rw2_
          try rw [GeoLib.Builtins.angMeasure_comm C A B]
          try rw [h_rw2_]
          try rw [← h_rw2_]
          try rw [GeoLib.Builtins.angMeasure_comm C A B]
          try rw [GeoLib.Builtins.angMeasure_comm C A B]
          try rfl) s5 (GeoLib.Builtins.right_angle_ncoll h1)))
    have s7 : (GeoLib.eqratio A B B C B C B D) := (GeoLib.Builtins.eqratio_swap_2 ((GeoLib.Statements.similar_triangle_property_ratio A B C C B D s4)).1)
    have s8 : (GeoLib.eqratio A B A C A C A D) := (GeoLib.Builtins.eqratio_swap_2 (GeoLib.Builtins.eqratio_swap_1 ((GeoLib.Statements.similar_triangle_property_ratio B A C C A D (GeoLib.Builtins.simtri_swap_12 s6))).1))
    have s9 : (((EuclidGeom.segLen B C) ^ (2 : ℕ)) = ((EuclidGeom.segLen A B) * (EuclidGeom.segLen D B))) := by
      have h_er_0 : GeoLib.eqratio A B B C B C B D := s7
      unfold GeoLib.eqratio at h_er_0
      try rw [GeoLib.Builtins.segLen_comm D B] at h_er_0
      try rw [GeoLib.Builtins.segLen_comm D B]
      linear_combination (-1 : ℝ) * h_er_0
    have s10 : (((EuclidGeom.segLen C A) ^ (2 : ℕ)) = ((EuclidGeom.segLen A B) * (EuclidGeom.segLen A D))) := by
      have h_er_0 : GeoLib.eqratio A B A C A C A D := s8
      unfold GeoLib.eqratio at h_er_0
      try rw [GeoLib.Builtins.segLen_comm C A] at h_er_0
      try rw [GeoLib.Builtins.segLen_comm C A]
      linear_combination (-1 : ℝ) * h_er_0
    have s11 : (((EuclidGeom.segLen A D) + (EuclidGeom.segLen D B)) = (EuclidGeom.segLen A B)) := (GeoLib.Statements.segment_sum_split A D B (GeoLib.Builtins.between_to_inclusive b6))
    have s12 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen C A) ^ (2 : ℕ)))) := by
      have h_sub_eq_ := s11
      try rw [GeoLib.Builtins.segLen_comm D B] at h_sub_eq_
      try rw [GeoLib.Builtins.segLen_comm C A]
      try rw [← h_sub_eq_]
      have h_sc_0 := s9
      try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
      try rw [← h_sub_eq_] at h_sc_0
      try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
      have h_sc_1 := s10
      try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_1
      try rw [← h_sub_eq_] at h_sc_1
      try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_1
      try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_1
      try rw [GeoLib.Builtins.segLen_comm C A]
      try rw [GeoLib.Builtins.segLen_comm D B]
      linear_combination -h_sc_0 + -h_sc_1
    exact s12

theorem proof_congruent_triangle_judgment_hsr {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : ((EuclidGeom.angMeasure A C B) = (90 : ℝ)))
    (h2 : ((EuclidGeom.angMeasure D F E) = (90 : ℝ)))
    (h3 : (GeoLib.cong A B D E))
    (h4 : (GeoLib.cong B C E F))
    : (GeoLib.congtri A B C D E F) := by
    have s1 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen C A) ^ (2 : ℕ)))) := (proof_pythagorean_theorem A B C h1)
    have s2 : (((EuclidGeom.segLen D E) ^ (2 : ℕ)) = (((EuclidGeom.segLen E F) ^ (2 : ℕ)) + ((EuclidGeom.segLen F D) ^ (2 : ℕ)))) := (proof_pythagorean_theorem D E F h2)
    have s3 : (GeoLib.cong A C D F) := by
      have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A B = EuclidGeom.segLen D E from h3)
      have h_sq_1 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen B C = EuclidGeom.segLen E F from h4)
      have h_sq_goal : (EuclidGeom.segLen A C) ^ 2 = (EuclidGeom.segLen D F) ^ 2 := by
        try rw [GeoLib.Builtins.segLen_comm C A] at s1
        try rw [GeoLib.Builtins.segLen_comm C A] at s2
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.segLen_comm F D] at s1
        try rw [GeoLib.Builtins.segLen_comm F D] at s2
        try rw [GeoLib.Builtins.segLen_comm F D] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm F D] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm F D]
        linear_combination (-1 : ℝ) * s1 + (1 : ℝ) * s2 + (1 : ℝ) * h_sq_0 + (-1 : ℝ) * h_sq_1
      unfold GeoLib.cong
      exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg A C) (GeoLib.Builtins.segLen_nonneg D F) h_sq_goal
    have a1 : (GeoLib.gt (EuclidGeom.angMeasure A C B) (0 : ℝ)) := by
      have h_diff : ((EuclidGeom.angMeasure A C B) - (0 : ℝ)) = (90 : ℝ) := by
        linear_combination (1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have a2 : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure A C B)) := by
      have h_diff : ((180 : ℝ) - (EuclidGeom.angMeasure A C B)) = (90 : ℝ) := by
        linear_combination (-1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have n1 : (GeoLib.ncoll A B C) := (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Statements.angle_range_noncollinear A C B a1 a2))
    have s4 : (GeoLib.congtri A B C D E F) := (proof_congruent_triangle_judgment_sss A B C D E F (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll h1)) h3 h4 s3)
    exact s4

theorem proof_equidistant_angle_bisector_judgment {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (C : Pt)
    (h1 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B A)) = (EuclidGeom.ptLineDist P (EuclidGeom.lineOf B C))))
    (h2 : (GeoLib.interior P A B C))
    : (GeoLib.eqangle A B P C B P) := by
    have i1 : (GeoLib.sameSide C P (EuclidGeom.lineOf A B)) := (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides A B C P h2)).1)
    have i2 : (GeoLib.sameSide A P (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides C B A P (GeoLib.Builtins.interior_symm h2))).1))
    have i3 : (GeoLib.ncoll A B P) := ((GeoLib.Statements.same_side_noncollinear A B P C (GeoLib.Builtins.sameSide_symm i1))).1
    have i4 : (GeoLib.ncoll B C P) := ((GeoLib.Statements.same_side_noncollinear B C P A (GeoLib.Builtins.sameSide_symm i2))).1
    obtain ⟨Q, h_Q_1, h_Q_2⟩ := GeoLib.Builtins.exists_foot P B A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A B C P i1).2))))
    obtain ⟨R, h_R_1, h_R_2⟩ := GeoLib.Builtins.exists_foot P B C (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear B C A P i2).2)))
    have s1 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B A)) = (EuclidGeom.segLen P Q)) := (GeoLib.Statements.point_line_distance_def P B A Q h_Q_1 h_Q_2)
    have s2 : ((EuclidGeom.ptLineDist P (EuclidGeom.lineOf B C)) = (EuclidGeom.segLen P R)) := (GeoLib.Statements.point_line_distance_def P B C R h_R_1 h_R_2)
    have s3 : (GeoLib.cong P Q P R) := by
      unfold GeoLib.cong at ⊢
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A] at h1
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A] at s1
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A] at s2
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm P B A]
      linear_combination (1 : ℝ) * h1 + (-1 : ℝ) * s1 + (1 : ℝ) * s2
    have s4 : ((EuclidGeom.angMeasure P Q B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 P Q B A (GeoLib.Builtins.equidistant_interior_foot_ne h2 h1 h_Q_2 h_Q_1) (GeoLib.Builtins.perp_line_comm_left h_Q_2) (GeoLib.Builtins.coll_swap_23 h_Q_1))
    have s5 : ((EuclidGeom.angMeasure P R B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 P R B C (GeoLib.Builtins.equidistant_interior_foot_ne (GeoLib.Builtins.interior_symm h2) (Eq.symm h1) h_R_2 h_R_1) (GeoLib.Builtins.perp_line_comm_left h_R_2) (GeoLib.Builtins.coll_swap_23 h_R_1))
    have s6 : (GeoLib.cong B P B P) := GeoLib.Builtins.segment_reflexive B P
    have s7 : (GeoLib.congtri B P Q B P R) := (proof_congruent_triangle_judgment_hsr B P Q B P R (Eq.trans (GeoLib.Builtins.angMeasure_comm B Q P) s4) (Eq.trans (GeoLib.Builtins.angMeasure_comm B R P) s5) s6 s3)
    have s8 : (GeoLib.eqangle P B Q P B R) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 B P Q B P R (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.same_side_noncollinear A B C P i1).2)) (Ne.symm (GeoLib.Builtins.equidistant_interior_foot_ne h2 h1 h_Q_2 h_Q_1)) (GeoLib.Builtins.ncoll_ne_23 ((GeoLib.Statements.same_side_noncollinear A B C P i1).2)) (Ne.symm (GeoLib.Builtins.equidistant_interior_foot_ne (GeoLib.Builtins.interior_symm h2) (Eq.symm h1) h_R_2 h_R_1)) s7)
    have s9 : ((EuclidGeom.angMeasure A B C) = ((EuclidGeom.angMeasure A B P) + (EuclidGeom.angMeasure P B C))) := (GeoLib.Statements.angle_sum_split A B C P h2)
    have s10 : (GeoLib.eqangle A B P C B P) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_of_foot_eqangle_interior h2 s8 h_Q_1 h_Q_2 h_R_1 h_R_2))
    exact s10

theorem proof_equidistant_chords_congruent_forward {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O1 : Pt) (O2 : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (M : Pt) (N : Pt)
    (h4 : (GeoLib.congCircle W1 W2))
    (h5 : (GeoLib.isCentre O1 W1))
    (h6 : (GeoLib.isCentre O2 W2))
    (h7 : (GeoLib.onCircle A W1))
    (h8 : (GeoLib.onCircle B W1))
    (h9 : (GeoLib.onCircle C W2))
    (h10 : (GeoLib.onCircle D W2))
    (h11 : (GeoLib.midp M A B))
    (h12 : (GeoLib.midp N C D))
    (h13 : (GeoLib.coll A B M))
    (h14 : (GeoLib.coll C D N))
    (h15 : (GeoLib.perp (EuclidGeom.lineOf M O1) (EuclidGeom.lineOf A B)))
    (h16 : (GeoLib.perp (EuclidGeom.lineOf N O2) (EuclidGeom.lineOf C D)))
    (h17 : (GeoLib.cong A B C D))
    : ((EuclidGeom.ptLineDist O1 (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist O2 (EuclidGeom.lineOf C D))) := by
    have r1 : (GeoLib.cong A O1 C O2) := (GeoLib.Statements.equal_radius_from_congCircle W1 W2 O1 O2 A C h4 h5 h6 h7 h9)
    have h1 : ((EuclidGeom.segLen A B) = ((EuclidGeom.segLen A M) * (2 : ℝ))) := (((GeoLib.Statements.midpoint_def M A B h11)).2).2
    have h2 : ((EuclidGeom.segLen C D) = ((EuclidGeom.segLen C N) * (2 : ℝ))) := (((GeoLib.Statements.midpoint_def N C D h12)).2).2
    have h3 : (GeoLib.cong A M C N) := by
      unfold GeoLib.cong at ⊢ h17
      linear_combination ((1 : ℝ) / (2 : ℝ)) * h17 + ((-1 : ℝ) / (2 : ℝ)) * h1 + ((1 : ℝ) / (2 : ℝ)) * h2
    have k5 : ((EuclidGeom.angMeasure O1 M A) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 O1 M A B (Ne.symm (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h11 (GeoLib.Builtins.perp_line_ne_right h15)))) h15 (GeoLib.Builtins.midp_coll h11))
    have k6 : ((EuclidGeom.angMeasure O2 N C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 O2 N C D (Ne.symm (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h12 (GeoLib.Builtins.perp_line_ne_right h16)))) h16 (GeoLib.Builtins.midp_coll h12))
    have q1 : (((EuclidGeom.segLen O1 A) ^ (2 : ℕ)) = (((EuclidGeom.segLen M A) ^ (2 : ℕ)) + ((EuclidGeom.segLen O1 M) ^ (2 : ℕ)))) := by
      have h_raw := (proof_pythagorean_theorem O1 A M k5)
      try rw [GeoLib.Builtins.segLen_comm M A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm M A]
      try rw [GeoLib.Builtins.segLen_comm O1 A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O1 A]
      try rw [GeoLib.Builtins.segLen_comm O1 M] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O1 M]
      linear_combination h_raw
    have q2 : (((EuclidGeom.segLen O2 C) ^ (2 : ℕ)) = (((EuclidGeom.segLen N C) ^ (2 : ℕ)) + ((EuclidGeom.segLen O2 N) ^ (2 : ℕ)))) := by
      have h_raw := (proof_pythagorean_theorem O2 C N k6)
      try rw [GeoLib.Builtins.segLen_comm N C] at h_raw
      try rw [GeoLib.Builtins.segLen_comm N C]
      try rw [GeoLib.Builtins.segLen_comm O2 C] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O2 C]
      try rw [GeoLib.Builtins.segLen_comm O2 N] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O2 N]
      linear_combination h_raw
    have d1 : ((EuclidGeom.ptLineDist O1 (EuclidGeom.lineOf A B)) = (EuclidGeom.segLen O1 M)) := (GeoLib.Statements.point_line_distance_def O1 A B M (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h11)) (GeoLib.Builtins.perp_line_comm_left h15))
    have d2 : ((EuclidGeom.ptLineDist O2 (EuclidGeom.lineOf C D)) = (EuclidGeom.segLen O2 N)) := (GeoLib.Statements.point_line_distance_def O2 C D N (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h12)) (GeoLib.Builtins.perp_line_comm_left h16))
    have _derive_0 : ((EuclidGeom.ptLineDist O1 (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist O2 (EuclidGeom.lineOf C D))) := by
      have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A O1 = EuclidGeom.segLen C O2 from r1)
      have h_sq_1 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A M = EuclidGeom.segLen C N from h3)
      have h_sq_2 := GeoLib.Builtins.sq_eq_of_eq d1
      have h_sq_3 := GeoLib.Builtins.sq_eq_of_eq d2
      have h_sq_goal : (EuclidGeom.ptLineDist O1 (EuclidGeom.lineOf A B)) ^ 2 = (EuclidGeom.ptLineDist O2 (EuclidGeom.lineOf C D)) ^ 2 := by
        try rw [GeoLib.Builtins.segLen_comm M A] at q1
        try rw [GeoLib.Builtins.segLen_comm M A] at q2
        try rw [GeoLib.Builtins.segLen_comm M A] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm M A] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm M A] at h_sq_2
        try rw [GeoLib.Builtins.segLen_comm M A] at h_sq_3
        try rw [GeoLib.Builtins.segLen_comm M A]
        try rw [GeoLib.Builtins.segLen_comm N C] at q1
        try rw [GeoLib.Builtins.segLen_comm N C] at q2
        try rw [GeoLib.Builtins.segLen_comm N C] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm N C] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm N C] at h_sq_2
        try rw [GeoLib.Builtins.segLen_comm N C] at h_sq_3
        try rw [GeoLib.Builtins.segLen_comm N C]
        try rw [GeoLib.Builtins.segLen_comm O1 A] at q1
        try rw [GeoLib.Builtins.segLen_comm O1 A] at q2
        try rw [GeoLib.Builtins.segLen_comm O1 A] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O1 A] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O1 A] at h_sq_2
        try rw [GeoLib.Builtins.segLen_comm O1 A] at h_sq_3
        try rw [GeoLib.Builtins.segLen_comm O1 A]
        try rw [GeoLib.Builtins.segLen_comm O1 M] at q1
        try rw [GeoLib.Builtins.segLen_comm O1 M] at q2
        try rw [GeoLib.Builtins.segLen_comm O1 M] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O1 M] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O1 M] at h_sq_2
        try rw [GeoLib.Builtins.segLen_comm O1 M] at h_sq_3
        try rw [GeoLib.Builtins.segLen_comm O1 M]
        try rw [GeoLib.Builtins.segLen_comm O2 C] at q1
        try rw [GeoLib.Builtins.segLen_comm O2 C] at q2
        try rw [GeoLib.Builtins.segLen_comm O2 C] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O2 C] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O2 C] at h_sq_2
        try rw [GeoLib.Builtins.segLen_comm O2 C] at h_sq_3
        try rw [GeoLib.Builtins.segLen_comm O2 C]
        try rw [GeoLib.Builtins.segLen_comm O2 N] at q1
        try rw [GeoLib.Builtins.segLen_comm O2 N] at q2
        try rw [GeoLib.Builtins.segLen_comm O2 N] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O2 N] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O2 N] at h_sq_2
        try rw [GeoLib.Builtins.segLen_comm O2 N] at h_sq_3
        try rw [GeoLib.Builtins.segLen_comm O2 N]
        linear_combination (-1 : ℝ) * q1 + (1 : ℝ) * q2 + (1 : ℝ) * h_sq_0 + (-1 : ℝ) * h_sq_1 + (1 : ℝ) * h_sq_2 + (-1 : ℝ) * h_sq_3
      exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.ptLineDist_nonneg O1 (EuclidGeom.lineOf A B)) (GeoLib.Builtins.ptLineDist_nonneg O2 (EuclidGeom.lineOf C D)) h_sq_goal
    exact _derive_0

theorem proof_equidistant_chords_congruent_reverse {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O1 : Pt) (O2 : Pt) (W1 : EuclidGeom.Circle Pt) (W2 : EuclidGeom.Circle Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (M : Pt) (N : Pt)
    (h3 : (GeoLib.congCircle W1 W2))
    (h4 : (GeoLib.isCentre O1 W1))
    (h5 : (GeoLib.isCentre O2 W2))
    (h6 : (GeoLib.onCircle A W1))
    (h7 : (GeoLib.onCircle B W1))
    (h8 : (GeoLib.onCircle C W2))
    (h9 : (GeoLib.onCircle D W2))
    (h10 : (GeoLib.midp M A B))
    (h11 : (GeoLib.midp N C D))
    (h12 : (GeoLib.coll A B M))
    (h13 : (GeoLib.coll C D N))
    (h14 : (GeoLib.perp (EuclidGeom.lineOf M O1) (EuclidGeom.lineOf A B)))
    (h15 : (GeoLib.perp (EuclidGeom.lineOf N O2) (EuclidGeom.lineOf C D)))
    (h16 : ((EuclidGeom.ptLineDist O1 (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist O2 (EuclidGeom.lineOf C D))))
    : (GeoLib.cong A B C D) := by
    have p0 : (GeoLib.cong A O1 C O2) := (GeoLib.Statements.equal_radius_from_congCircle W1 W2 O1 O2 A C h3 h4 h5 h6 h8)
    have h1 : ((EuclidGeom.segLen A B) = ((EuclidGeom.segLen A M) * (2 : ℝ))) := (((GeoLib.Statements.midpoint_def M A B h10)).2).2
    have h2 : ((EuclidGeom.segLen C D) = ((EuclidGeom.segLen C N) * (2 : ℝ))) := (((GeoLib.Statements.midpoint_def N C D h11)).2).2
    have p9 : ((EuclidGeom.ptLineDist O1 (EuclidGeom.lineOf A B)) = (EuclidGeom.segLen O1 M)) := (GeoLib.Statements.point_line_distance_def O1 A B M (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h10)) (GeoLib.Builtins.perp_line_comm_left h14))
    have p10 : ((EuclidGeom.ptLineDist O2 (EuclidGeom.lineOf C D)) = (EuclidGeom.segLen O2 N)) := (GeoLib.Statements.point_line_distance_def O2 C D N (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h11)) (GeoLib.Builtins.perp_line_comm_left h15))
    have p5 : (GeoLib.cong M O1 N O2) := by
      unfold GeoLib.cong at ⊢
      try rw [GeoLib.Builtins.segLen_comm O1 M] at h16
      try rw [GeoLib.Builtins.segLen_comm O1 M] at p9
      try rw [GeoLib.Builtins.segLen_comm O1 M] at p10
      try rw [GeoLib.Builtins.segLen_comm O1 M]
      try rw [GeoLib.Builtins.segLen_comm O2 N] at h16
      try rw [GeoLib.Builtins.segLen_comm O2 N] at p9
      try rw [GeoLib.Builtins.segLen_comm O2 N] at p10
      try rw [GeoLib.Builtins.segLen_comm O2 N]
      linear_combination (1 : ℝ) * h16 + (-1 : ℝ) * p9 + (1 : ℝ) * p10
    have k5 : ((EuclidGeom.angMeasure O1 M A) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 O1 M A B (Ne.symm (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h10 (GeoLib.Builtins.perp_line_ne_right h14)))) h14 (GeoLib.Builtins.midp_coll h10))
    have k6 : ((EuclidGeom.angMeasure O2 N C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 O2 N C D (Ne.symm (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h11 (GeoLib.Builtins.perp_line_ne_right h15)))) h15 (GeoLib.Builtins.midp_coll h11))
    have p6 : (((EuclidGeom.segLen O1 A) ^ (2 : ℕ)) = (((EuclidGeom.segLen M A) ^ (2 : ℕ)) + ((EuclidGeom.segLen O1 M) ^ (2 : ℕ)))) := by
      have h_raw := (proof_pythagorean_theorem O1 A M k5)
      try rw [GeoLib.Builtins.segLen_comm M A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm M A]
      try rw [GeoLib.Builtins.segLen_comm O1 A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O1 A]
      try rw [GeoLib.Builtins.segLen_comm O1 M] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O1 M]
      linear_combination h_raw
    have p7 : (((EuclidGeom.segLen O2 C) ^ (2 : ℕ)) = (((EuclidGeom.segLen N C) ^ (2 : ℕ)) + ((EuclidGeom.segLen O2 N) ^ (2 : ℕ)))) := by
      have h_raw := (proof_pythagorean_theorem O2 C N k6)
      try rw [GeoLib.Builtins.segLen_comm N C] at h_raw
      try rw [GeoLib.Builtins.segLen_comm N C]
      try rw [GeoLib.Builtins.segLen_comm O2 C] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O2 C]
      try rw [GeoLib.Builtins.segLen_comm O2 N] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O2 N]
      linear_combination h_raw
    have p8 : (GeoLib.cong A M C N) := by
      have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A O1 = EuclidGeom.segLen C O2 from p0)
      have h_sq_1 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen M O1 = EuclidGeom.segLen N O2 from p5)
      have h_sq_goal : (EuclidGeom.segLen A M) ^ 2 = (EuclidGeom.segLen C N) ^ 2 := by
        try rw [GeoLib.Builtins.segLen_comm M A] at p6
        try rw [GeoLib.Builtins.segLen_comm M A] at p7
        try rw [GeoLib.Builtins.segLen_comm M A] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm M A] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm M A]
        try rw [GeoLib.Builtins.segLen_comm N C] at p6
        try rw [GeoLib.Builtins.segLen_comm N C] at p7
        try rw [GeoLib.Builtins.segLen_comm N C] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm N C] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm N C]
        try rw [GeoLib.Builtins.segLen_comm O1 A] at p6
        try rw [GeoLib.Builtins.segLen_comm O1 A] at p7
        try rw [GeoLib.Builtins.segLen_comm O1 A] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O1 A] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O1 A]
        try rw [GeoLib.Builtins.segLen_comm O1 M] at p6
        try rw [GeoLib.Builtins.segLen_comm O1 M] at p7
        try rw [GeoLib.Builtins.segLen_comm O1 M] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O1 M] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O1 M]
        try rw [GeoLib.Builtins.segLen_comm O2 C] at p6
        try rw [GeoLib.Builtins.segLen_comm O2 C] at p7
        try rw [GeoLib.Builtins.segLen_comm O2 C] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O2 C] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O2 C]
        try rw [GeoLib.Builtins.segLen_comm O2 N] at p6
        try rw [GeoLib.Builtins.segLen_comm O2 N] at p7
        try rw [GeoLib.Builtins.segLen_comm O2 N] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O2 N] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O2 N]
        linear_combination (-1 : ℝ) * p6 + (1 : ℝ) * p7 + (1 : ℝ) * h_sq_0 + (-1 : ℝ) * h_sq_1
      unfold GeoLib.cong
      exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg A M) (GeoLib.Builtins.segLen_nonneg C N) h_sq_goal
    have _derive_0 : (GeoLib.cong A B C D) := by
      unfold GeoLib.cong at ⊢ p8
      linear_combination (2 : ℝ) * p8 + (1 : ℝ) * h1 + (-1 : ℝ) * h2
    exact _derive_0

theorem proof_equidistant_chords_forward {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O : Pt) (W : EuclidGeom.Circle Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (M : Pt) (N : Pt)
    (h3 : (GeoLib.isCentre O W))
    (h4 : (GeoLib.onCircle A W))
    (h5 : (GeoLib.onCircle B W))
    (h6 : (GeoLib.onCircle C W))
    (h7 : (GeoLib.onCircle D W))
    (h8 : (GeoLib.midp M A B))
    (h9 : (GeoLib.midp N C D))
    (h10 : (GeoLib.coll A B M))
    (h11 : (GeoLib.coll C D N))
    (h12 : (GeoLib.perp (EuclidGeom.lineOf M O) (EuclidGeom.lineOf A B)))
    (h13 : (GeoLib.perp (EuclidGeom.lineOf N O) (EuclidGeom.lineOf C D)))
    (h14 : (GeoLib.cong A B C D))
    : ((EuclidGeom.ptLineDist O (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist O (EuclidGeom.lineOf C D))) := by
    have p0 : (GeoLib.cong A O C O) := (GeoLib.Statements.circle_radius_cong A C O W h4 h6 h3)
    have h1 : ((EuclidGeom.segLen A B) = ((EuclidGeom.segLen A M) * (2 : ℝ))) := (((GeoLib.Statements.midpoint_def M A B h8)).2).2
    have h2 : ((EuclidGeom.segLen C D) = ((EuclidGeom.segLen C N) * (2 : ℝ))) := (((GeoLib.Statements.midpoint_def N C D h9)).2).2
    have p5 : (GeoLib.cong A M C N) := by
      unfold GeoLib.cong at ⊢ h14
      linear_combination ((1 : ℝ) / (2 : ℝ)) * h14 + ((-1 : ℝ) / (2 : ℝ)) * h1 + ((1 : ℝ) / (2 : ℝ)) * h2
    have k5 : ((EuclidGeom.angMeasure O M A) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 O M A B (Ne.symm (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h8 (GeoLib.Builtins.perp_line_ne_right h12)))) h12 (GeoLib.Builtins.midp_coll h8))
    have k6 : ((EuclidGeom.angMeasure O N C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 O N C D (Ne.symm (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h9 (GeoLib.Builtins.perp_line_ne_right h13)))) h13 (GeoLib.Builtins.midp_coll h9))
    have p6 : (((EuclidGeom.segLen O A) ^ (2 : ℕ)) = (((EuclidGeom.segLen M A) ^ (2 : ℕ)) + ((EuclidGeom.segLen O M) ^ (2 : ℕ)))) := by
      have h_raw := (proof_pythagorean_theorem O A M k5)
      try rw [GeoLib.Builtins.segLen_comm M A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm M A]
      try rw [GeoLib.Builtins.segLen_comm O A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O A]
      try rw [GeoLib.Builtins.segLen_comm O M] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O M]
      linear_combination h_raw
    have p7 : (((EuclidGeom.segLen O C) ^ (2 : ℕ)) = (((EuclidGeom.segLen N C) ^ (2 : ℕ)) + ((EuclidGeom.segLen O N) ^ (2 : ℕ)))) := by
      have h_raw := (proof_pythagorean_theorem O C N k6)
      try rw [GeoLib.Builtins.segLen_comm N C] at h_raw
      try rw [GeoLib.Builtins.segLen_comm N C]
      try rw [GeoLib.Builtins.segLen_comm O C] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O C]
      try rw [GeoLib.Builtins.segLen_comm O N] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O N]
      linear_combination h_raw
    have p8 : (GeoLib.cong M O N O) := by
      have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A O = EuclidGeom.segLen C O from p0)
      have h_sq_1 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A M = EuclidGeom.segLen C N from p5)
      have h_sq_goal : (EuclidGeom.segLen M O) ^ 2 = (EuclidGeom.segLen N O) ^ 2 := by
        try rw [GeoLib.Builtins.segLen_comm M A] at p6
        try rw [GeoLib.Builtins.segLen_comm M A] at p7
        try rw [GeoLib.Builtins.segLen_comm M A] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm M A] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm M A]
        try rw [GeoLib.Builtins.segLen_comm N C] at p6
        try rw [GeoLib.Builtins.segLen_comm N C] at p7
        try rw [GeoLib.Builtins.segLen_comm N C] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm N C] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm N C]
        try rw [GeoLib.Builtins.segLen_comm O A] at p6
        try rw [GeoLib.Builtins.segLen_comm O A] at p7
        try rw [GeoLib.Builtins.segLen_comm O A] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O A] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O A]
        try rw [GeoLib.Builtins.segLen_comm O C] at p6
        try rw [GeoLib.Builtins.segLen_comm O C] at p7
        try rw [GeoLib.Builtins.segLen_comm O C] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O C] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O C]
        try rw [GeoLib.Builtins.segLen_comm O M] at p6
        try rw [GeoLib.Builtins.segLen_comm O M] at p7
        try rw [GeoLib.Builtins.segLen_comm O M] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O M] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O M]
        try rw [GeoLib.Builtins.segLen_comm O N] at p6
        try rw [GeoLib.Builtins.segLen_comm O N] at p7
        try rw [GeoLib.Builtins.segLen_comm O N] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O N] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O N]
        linear_combination (-1 : ℝ) * p6 + (1 : ℝ) * p7 + (1 : ℝ) * h_sq_0 + (-1 : ℝ) * h_sq_1
      unfold GeoLib.cong
      exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg M O) (GeoLib.Builtins.segLen_nonneg N O) h_sq_goal
    have p9 : ((EuclidGeom.ptLineDist O (EuclidGeom.lineOf A B)) = (EuclidGeom.segLen O M)) := (GeoLib.Statements.point_line_distance_def O A B M (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h8)) (GeoLib.Builtins.perp_line_comm_left h12))
    have p10 : ((EuclidGeom.ptLineDist O (EuclidGeom.lineOf C D)) = (EuclidGeom.segLen O N)) := (GeoLib.Statements.point_line_distance_def O C D N (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h9)) (GeoLib.Builtins.perp_line_comm_left h13))
    have _derive_0 : ((EuclidGeom.ptLineDist O (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist O (EuclidGeom.lineOf C D))) := by
      unfold GeoLib.cong at p8
      try rw [GeoLib.Builtins.segLen_comm O M] at p8
      try rw [GeoLib.Builtins.segLen_comm O M] at p9
      try rw [GeoLib.Builtins.segLen_comm O M] at p10
      try rw [GeoLib.Builtins.segLen_comm O M]
      try rw [GeoLib.Builtins.segLen_comm O N] at p8
      try rw [GeoLib.Builtins.segLen_comm O N] at p9
      try rw [GeoLib.Builtins.segLen_comm O N] at p10
      try rw [GeoLib.Builtins.segLen_comm O N]
      linear_combination (1 : ℝ) * p8 + (1 : ℝ) * p9 + (-1 : ℝ) * p10
    exact _derive_0

theorem proof_equidistant_chords_reverse {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O : Pt) (W : EuclidGeom.Circle Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (M : Pt) (N : Pt)
    (h3 : (GeoLib.isCentre O W))
    (h4 : (GeoLib.onCircle A W))
    (h5 : (GeoLib.onCircle B W))
    (h6 : (GeoLib.onCircle C W))
    (h7 : (GeoLib.onCircle D W))
    (h8 : (GeoLib.midp M A B))
    (h9 : (GeoLib.midp N C D))
    (h10 : (GeoLib.coll A B M))
    (h11 : (GeoLib.coll C D N))
    (h12 : (GeoLib.perp (EuclidGeom.lineOf M O) (EuclidGeom.lineOf A B)))
    (h13 : (GeoLib.perp (EuclidGeom.lineOf N O) (EuclidGeom.lineOf C D)))
    (h14 : ((EuclidGeom.ptLineDist O (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist O (EuclidGeom.lineOf C D))))
    : (GeoLib.cong A B C D) := by
    have p0 : (GeoLib.cong A O C O) := (GeoLib.Statements.circle_radius_cong A C O W h4 h6 h3)
    have h1 : ((EuclidGeom.segLen A B) = ((EuclidGeom.segLen A M) * (2 : ℝ))) := (((GeoLib.Statements.midpoint_def M A B h8)).2).2
    have h2 : ((EuclidGeom.segLen C D) = ((EuclidGeom.segLen C N) * (2 : ℝ))) := (((GeoLib.Statements.midpoint_def N C D h9)).2).2
    have p9 : ((EuclidGeom.ptLineDist O (EuclidGeom.lineOf A B)) = (EuclidGeom.segLen O M)) := (GeoLib.Statements.point_line_distance_def O A B M (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h8)) (GeoLib.Builtins.perp_line_comm_left h12))
    have p10 : ((EuclidGeom.ptLineDist O (EuclidGeom.lineOf C D)) = (EuclidGeom.segLen O N)) := (GeoLib.Statements.point_line_distance_def O C D N (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h9)) (GeoLib.Builtins.perp_line_comm_left h13))
    have p5 : (GeoLib.cong M O N O) := by
      unfold GeoLib.cong at ⊢
      try rw [GeoLib.Builtins.segLen_comm O M] at h14
      try rw [GeoLib.Builtins.segLen_comm O M] at p9
      try rw [GeoLib.Builtins.segLen_comm O M] at p10
      try rw [GeoLib.Builtins.segLen_comm O M]
      try rw [GeoLib.Builtins.segLen_comm O N] at h14
      try rw [GeoLib.Builtins.segLen_comm O N] at p9
      try rw [GeoLib.Builtins.segLen_comm O N] at p10
      try rw [GeoLib.Builtins.segLen_comm O N]
      linear_combination (1 : ℝ) * h14 + (-1 : ℝ) * p9 + (1 : ℝ) * p10
    have a1 : ((EuclidGeom.angMeasure O M A) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 O M A B (Ne.symm (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h8 (GeoLib.Builtins.perp_line_ne_right h12)))) h12 (GeoLib.Builtins.midp_coll h8))
    have a2 : ((EuclidGeom.angMeasure O N C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 O N C D (Ne.symm (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h9 (GeoLib.Builtins.perp_line_ne_right h13)))) h13 (GeoLib.Builtins.midp_coll h9))
    have p6 : (((EuclidGeom.segLen O A) ^ (2 : ℕ)) = (((EuclidGeom.segLen M A) ^ (2 : ℕ)) + ((EuclidGeom.segLen O M) ^ (2 : ℕ)))) := by
      have h_raw := (proof_pythagorean_theorem O A M a1)
      try rw [GeoLib.Builtins.segLen_comm M A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm M A]
      try rw [GeoLib.Builtins.segLen_comm O A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O A]
      try rw [GeoLib.Builtins.segLen_comm O M] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O M]
      linear_combination h_raw
    have p7 : (((EuclidGeom.segLen O C) ^ (2 : ℕ)) = (((EuclidGeom.segLen N C) ^ (2 : ℕ)) + ((EuclidGeom.segLen O N) ^ (2 : ℕ)))) := by
      have h_raw := (proof_pythagorean_theorem O C N a2)
      try rw [GeoLib.Builtins.segLen_comm N C] at h_raw
      try rw [GeoLib.Builtins.segLen_comm N C]
      try rw [GeoLib.Builtins.segLen_comm O C] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O C]
      try rw [GeoLib.Builtins.segLen_comm O N] at h_raw
      try rw [GeoLib.Builtins.segLen_comm O N]
      linear_combination h_raw
    have p8 : (GeoLib.cong A M C N) := by
      have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A O = EuclidGeom.segLen C O from p0)
      have h_sq_1 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen M O = EuclidGeom.segLen N O from p5)
      have h_sq_goal : (EuclidGeom.segLen A M) ^ 2 = (EuclidGeom.segLen C N) ^ 2 := by
        try rw [GeoLib.Builtins.segLen_comm M A] at p6
        try rw [GeoLib.Builtins.segLen_comm M A] at p7
        try rw [GeoLib.Builtins.segLen_comm M A] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm M A] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm M A]
        try rw [GeoLib.Builtins.segLen_comm N C] at p6
        try rw [GeoLib.Builtins.segLen_comm N C] at p7
        try rw [GeoLib.Builtins.segLen_comm N C] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm N C] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm N C]
        try rw [GeoLib.Builtins.segLen_comm O A] at p6
        try rw [GeoLib.Builtins.segLen_comm O A] at p7
        try rw [GeoLib.Builtins.segLen_comm O A] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O A] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O A]
        try rw [GeoLib.Builtins.segLen_comm O C] at p6
        try rw [GeoLib.Builtins.segLen_comm O C] at p7
        try rw [GeoLib.Builtins.segLen_comm O C] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O C] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O C]
        try rw [GeoLib.Builtins.segLen_comm O M] at p6
        try rw [GeoLib.Builtins.segLen_comm O M] at p7
        try rw [GeoLib.Builtins.segLen_comm O M] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O M] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O M]
        try rw [GeoLib.Builtins.segLen_comm O N] at p6
        try rw [GeoLib.Builtins.segLen_comm O N] at p7
        try rw [GeoLib.Builtins.segLen_comm O N] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm O N] at h_sq_1
        try rw [GeoLib.Builtins.segLen_comm O N]
        linear_combination (-1 : ℝ) * p6 + (1 : ℝ) * p7 + (1 : ℝ) * h_sq_0 + (-1 : ℝ) * h_sq_1
      unfold GeoLib.cong
      exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg A M) (GeoLib.Builtins.segLen_nonneg C N) h_sq_goal
    have _derive_0 : (GeoLib.cong A B C D) := by
      unfold GeoLib.cong at ⊢ p8
      linear_combination (2 : ℝ) * p8 + (1 : ℝ) * h1 + (-1 : ℝ) * h2
    exact _derive_0

theorem proof_excenter_concurrency {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (F : Pt) (L1 : EuclidGeom.Line Pt) (L2 : EuclidGeom.Line Pt) (E : Pt)
    (hwfd1 : (B ≠ E))
    (h1 : (GeoLib.between B A D))
    (h2 : (GeoLib.isAngleBisector L1 C A D))
    (h3 : (GeoLib.onLine E L1))
    (h4 : (GeoLib.between B C F))
    (h5 : (GeoLib.isAngleBisector L2 A C F))
    (h6 : (GeoLib.onLine E L2))
    : (GeoLib.eqangle A B E C B E) := by
    have n1 : (GeoLib.ncoll A C D) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Statements.angle_bisector_ncoll L1 C A D h2))
    have n2 : (¬ (GeoLib.same_point A B)) := (Ne.symm (GeoLib.Statements.between_left_distinct B A D h1))
    have n3 : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A B (Ne.symm (GeoLib.Builtins.between_ne_12 h1)))
    have n4 : (GeoLib.ncoll A B C) := (proof_collinear_point_off_line B C A A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.isAngleBisector_ncoll h2) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h1))) (Ne.symm (GeoLib.Builtins.between_ne_12 h1))))) (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.between_ne_12 h1))))
    have n5 : (¬ (GeoLib.same_point A C)) := ((GeoLib.Statements.ncoll_distinct A C B (GeoLib.Builtins.ncoll_swap_23 n4))).1
    have n6 : (GeoLib.gt (EuclidGeom.segLen A C) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A C (Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.isAngleBisector_ncoll h2))))
    have q0 : (GeoLib.ncoll A B E) := (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (proof_excenter_off_line A B C D F L1 L2 E h1 h2 h3 h4 h5 h6)))
    have r0 : (GeoLib.ncoll B C E) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (proof_excenter_off_line C B A F D L2 L1 E h4 h5 h6 h1 h2 h3))))
    have p2 : (¬ (GeoLib.same_point A E)) := ((GeoLib.Statements.ncoll_distinct A E B (GeoLib.Builtins.ncoll_swap_23 q0))).1
    have p3 : (GeoLib.gt (EuclidGeom.segLen A E) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A E (GeoLib.Builtins.ncoll_ne_13 q0))
    have p0a : (¬ (GeoLib.same_point C E)) := ((GeoLib.Statements.ncoll_distinct C E B (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 r0)))).1
    have p0 : (GeoLib.gt (EuclidGeom.segLen C E) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length C E (GeoLib.Builtins.ncoll_ne_23 r0))
    obtain ⟨Q, h_Q_1, h_Q_2⟩ := GeoLib.Builtins.exists_foot E A B (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 q0))
    obtain ⟨R, h_R_1, h_R_2⟩ := GeoLib.Builtins.exists_foot E B C (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 r0))
    by_cases h_pc_0 : (GeoLib.same_point B Q)
    · by_cases h_pc_1 : (GeoLib.same_point B R)
      · have c_qb_rb : ((GeoLib.same_point B Q) ∧ (GeoLib.same_point B R)) := ⟨h_pc_0, h_pc_1⟩
        have qb1 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B E)) := by
          have h_sub := (GeoLib.Builtins.perp_symm h_Q_2)
          have h_eq_ := c_qb_rb.1
          unfold GeoLib.same_point at h_eq_
          first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
        have qb2 : (GeoLib.perp (EuclidGeom.lineOf B C) (EuclidGeom.lineOf B E)) := by
          have h_sub := (GeoLib.Builtins.perp_symm h_R_2)
          have h_eq_ := c_qb_rb.2
          unfold GeoLib.same_point at h_eq_
          first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
        have qb3 : (GeoLib.coll A B C) := (GeoLib.Builtins.coll_swap_12 (GeoLib.Statements.perpendicular_unique B A C (EuclidGeom.lineOf B E) (GeoLib.Builtins.perp_line_comm_left qb1) qb2))
        exact False.elim (n4 qb3)
      · have c_qb : ((GeoLib.same_point B Q) ∧ (¬ (GeoLib.same_point B R))) := ⟨h_pc_0, h_pc_1⟩
        have qbs1 : ((EuclidGeom.ptLineDist E (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist E (EuclidGeom.lineOf A C))) := (proof_external_angle_bisector_equidistant E B A C D L1 h1 h2 h3 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 q0)))
        have qbs2 : ((EuclidGeom.ptLineDist E (EuclidGeom.lineOf C B)) = (EuclidGeom.ptLineDist E (EuclidGeom.lineOf C A))) := (proof_external_angle_bisector_equidistant E B C A F L2 h4 h5 h6 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 r0)))
        have qbs3 : ((EuclidGeom.ptLineDist E (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist E (EuclidGeom.lineOf B C))) := by
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C A] at qbs1
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C A] at qbs2
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C A]
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C B] at qbs1
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C B] at qbs2
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C B]
          linear_combination (1 : ℝ) * qbs1 + (-1 : ℝ) * qbs2
        have qbs4 : ((EuclidGeom.ptLineDist E (EuclidGeom.lineOf A B)) = (EuclidGeom.segLen E Q)) := (GeoLib.Statements.point_line_distance_def E A B Q h_Q_1 h_Q_2)
        have qbs5 : ((EuclidGeom.ptLineDist E (EuclidGeom.lineOf B C)) = (EuclidGeom.segLen E R)) := (GeoLib.Statements.point_line_distance_def E B C R h_R_1 h_R_2)
        have qbs6 : (GeoLib.cong E Q E R) := by
          unfold GeoLib.cong at ⊢
          linear_combination (1 : ℝ) * qbs3 + (-1 : ℝ) * qbs4 + (1 : ℝ) * qbs5
        have qr4 : (GeoLib.gt (EuclidGeom.segLen B R) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B R c_qb.2)
        have qr1 : ((EuclidGeom.angMeasure E R B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 E R B C (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne qr4)) (GeoLib.Builtins.perp_line_comm_left h_R_2) (GeoLib.Builtins.coll_swap_23 h_R_1))
        have qr2 : (((EuclidGeom.segLen E B) ^ (2 : ℕ)) = (((EuclidGeom.segLen E R) ^ (2 : ℕ)) + ((EuclidGeom.segLen R B) ^ (2 : ℕ)))) := by
          have h_raw := (proof_pythagorean_theorem E B R qr1)
          try rw [GeoLib.Builtins.segLen_comm E B] at h_raw
          try rw [GeoLib.Builtins.segLen_comm E B]
          try rw [GeoLib.Builtins.segLen_comm R B] at h_raw
          try rw [GeoLib.Builtins.segLen_comm R B]
          try rw [GeoLib.Builtins.segLen_comm R E] at h_raw
          try rw [GeoLib.Builtins.segLen_comm R E]
          linear_combination h_raw
        have qr3 : (GeoLib.cong B E E Q) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.length_same_point_extend B Q E c_qb.1))
        have qr4a : ((EuclidGeom.segLen Q B) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length Q B (Eq.symm c_qb.1))
        have qr5 : (((EuclidGeom.segLen R B) ^ (2 : ℕ)) = ((EuclidGeom.segLen Q B) ^ (2 : ℕ))) := by
          have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen E Q = EuclidGeom.segLen E R from qbs6)
          have h_sq_1 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen B E = EuclidGeom.segLen E Q from qr3)
          have h_sq_2 := GeoLib.Builtins.sq_eq_of_eq qr4a
          try rw [GeoLib.Builtins.segLen_comm E B] at qr2
          try rw [GeoLib.Builtins.segLen_comm E B] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm E B] at h_sq_1
          try rw [GeoLib.Builtins.segLen_comm E B] at h_sq_2
          try rw [GeoLib.Builtins.segLen_comm E B]
          try rw [GeoLib.Builtins.segLen_comm Q B] at qr2
          try rw [GeoLib.Builtins.segLen_comm Q B] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm Q B] at h_sq_1
          try rw [GeoLib.Builtins.segLen_comm Q B] at h_sq_2
          try rw [GeoLib.Builtins.segLen_comm Q B]
          try rw [GeoLib.Builtins.segLen_comm R B] at qr2
          try rw [GeoLib.Builtins.segLen_comm R B] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm R B] at h_sq_1
          try rw [GeoLib.Builtins.segLen_comm R B] at h_sq_2
          try rw [GeoLib.Builtins.segLen_comm R B]
          linear_combination (-1 : ℝ) * qr2 + (1 : ℝ) * h_sq_0 + (1 : ℝ) * h_sq_1 + (-1 : ℝ) * h_sq_2
        have qr6 : (GeoLib.cong B Q B R) := by
          have h_sq_goal : (EuclidGeom.segLen B Q) ^ 2 = (EuclidGeom.segLen B R) ^ 2 := by
            try rw [GeoLib.Builtins.segLen_comm Q B] at qr5
            try rw [GeoLib.Builtins.segLen_comm Q B]
            try rw [GeoLib.Builtins.segLen_comm R B] at qr5
            try rw [GeoLib.Builtins.segLen_comm R B]
            linear_combination (-1 : ℝ) * qr5
          unfold GeoLib.cong
          exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg B Q) (GeoLib.Builtins.segLen_nonneg B R) h_sq_goal
        have qr6b : ((EuclidGeom.segLen R B) = (0 : ℝ)) := by
          unfold GeoLib.cong at qr6
          try rw [GeoLib.Builtins.segLen_comm Q B] at qr6
          try rw [GeoLib.Builtins.segLen_comm Q B] at qr4a
          try rw [GeoLib.Builtins.segLen_comm Q B]
          try rw [GeoLib.Builtins.segLen_comm R B] at qr6
          try rw [GeoLib.Builtins.segLen_comm R B] at qr4a
          try rw [GeoLib.Builtins.segLen_comm R B]
          linear_combination (-1 : ℝ) * qr6 + (1 : ℝ) * qr4a
        exact False.elim (by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos qr4
        have h_z_ : ((EuclidGeom.segLen B R) - (0 : ℝ)) = (0 : ℝ) := by
          try rw [GeoLib.Builtins.segLen_comm R B] at qr6b
          try rw [GeoLib.Builtins.segLen_comm R B]
          linear_combination (1 : ℝ) * qr6b
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)
    · by_cases h_pc_2 : (GeoLib.same_point B R)
      · have c_rb : ((¬ (GeoLib.same_point B Q)) ∧ (GeoLib.same_point B R)) := ⟨h_pc_0, h_pc_2⟩
        have rbs1 : ((EuclidGeom.ptLineDist E (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist E (EuclidGeom.lineOf A C))) := (proof_external_angle_bisector_equidistant E B A C D L1 h1 h2 h3 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 q0)))
        have rbs2 : ((EuclidGeom.ptLineDist E (EuclidGeom.lineOf C B)) = (EuclidGeom.ptLineDist E (EuclidGeom.lineOf C A))) := (proof_external_angle_bisector_equidistant E B C A F L2 h4 h5 h6 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 r0)))
        have rbs3 : ((EuclidGeom.ptLineDist E (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist E (EuclidGeom.lineOf B C))) := by
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C A] at rbs1
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C A] at rbs2
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C A]
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C B] at rbs1
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C B] at rbs2
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C B]
          linear_combination (1 : ℝ) * rbs1 + (-1 : ℝ) * rbs2
        have rbs4 : ((EuclidGeom.ptLineDist E (EuclidGeom.lineOf A B)) = (EuclidGeom.segLen E Q)) := (GeoLib.Statements.point_line_distance_def E A B Q h_Q_1 h_Q_2)
        have rbs5 : ((EuclidGeom.ptLineDist E (EuclidGeom.lineOf B C)) = (EuclidGeom.segLen E R)) := (GeoLib.Statements.point_line_distance_def E B C R h_R_1 h_R_2)
        have rbs6 : (GeoLib.cong E Q E R) := by
          unfold GeoLib.cong at ⊢
          linear_combination (1 : ℝ) * rbs3 + (-1 : ℝ) * rbs4 + (1 : ℝ) * rbs5
        have rq3b : (GeoLib.gt (EuclidGeom.segLen B Q) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B Q c_rb.1)
        have rq1 : ((EuclidGeom.angMeasure E Q B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 E Q B A (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne rq3b)) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left h_Q_2)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h_Q_1)))
        have rq2 : (((EuclidGeom.segLen E B) ^ (2 : ℕ)) = (((EuclidGeom.segLen E Q) ^ (2 : ℕ)) + ((EuclidGeom.segLen Q B) ^ (2 : ℕ)))) := by
          have h_raw := (proof_pythagorean_theorem E B Q rq1)
          try rw [GeoLib.Builtins.segLen_comm E B] at h_raw
          try rw [GeoLib.Builtins.segLen_comm E B]
          try rw [GeoLib.Builtins.segLen_comm Q B] at h_raw
          try rw [GeoLib.Builtins.segLen_comm Q B]
          try rw [GeoLib.Builtins.segLen_comm Q E] at h_raw
          try rw [GeoLib.Builtins.segLen_comm Q E]
          linear_combination h_raw
        have rq3 : (GeoLib.cong B E E R) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.length_same_point_extend B R E c_rb.2))
        have rq3a : ((EuclidGeom.segLen R B) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length R B (Eq.symm c_rb.2))
        have rq4 : (((EuclidGeom.segLen Q B) ^ (2 : ℕ)) = ((EuclidGeom.segLen R B) ^ (2 : ℕ))) := by
          have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen E Q = EuclidGeom.segLen E R from rbs6)
          have h_sq_1 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen B E = EuclidGeom.segLen E R from rq3)
          have h_sq_2 := GeoLib.Builtins.sq_eq_of_eq rq3a
          try rw [GeoLib.Builtins.segLen_comm E B] at rq2
          try rw [GeoLib.Builtins.segLen_comm E B] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm E B] at h_sq_1
          try rw [GeoLib.Builtins.segLen_comm E B] at h_sq_2
          try rw [GeoLib.Builtins.segLen_comm E B]
          try rw [GeoLib.Builtins.segLen_comm Q B] at rq2
          try rw [GeoLib.Builtins.segLen_comm Q B] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm Q B] at h_sq_1
          try rw [GeoLib.Builtins.segLen_comm Q B] at h_sq_2
          try rw [GeoLib.Builtins.segLen_comm Q B]
          try rw [GeoLib.Builtins.segLen_comm R B] at rq2
          try rw [GeoLib.Builtins.segLen_comm R B] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm R B] at h_sq_1
          try rw [GeoLib.Builtins.segLen_comm R B] at h_sq_2
          try rw [GeoLib.Builtins.segLen_comm R B]
          linear_combination (-1 : ℝ) * rq2 + (-1 : ℝ) * h_sq_0 + (1 : ℝ) * h_sq_1 + (-1 : ℝ) * h_sq_2
        have rq5 : (GeoLib.cong B Q B R) := by
          have h_sq_goal : (EuclidGeom.segLen B Q) ^ 2 = (EuclidGeom.segLen B R) ^ 2 := by
            try rw [GeoLib.Builtins.segLen_comm Q B] at rq4
            try rw [GeoLib.Builtins.segLen_comm Q B]
            try rw [GeoLib.Builtins.segLen_comm R B] at rq4
            try rw [GeoLib.Builtins.segLen_comm R B]
            linear_combination (1 : ℝ) * rq4
          unfold GeoLib.cong
          exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg B Q) (GeoLib.Builtins.segLen_nonneg B R) h_sq_goal
        have rq5b : ((EuclidGeom.segLen Q B) = (0 : ℝ)) := by
          unfold GeoLib.cong at rq5
          try rw [GeoLib.Builtins.segLen_comm Q B] at rq5
          try rw [GeoLib.Builtins.segLen_comm Q B] at rq3a
          try rw [GeoLib.Builtins.segLen_comm Q B]
          try rw [GeoLib.Builtins.segLen_comm R B] at rq5
          try rw [GeoLib.Builtins.segLen_comm R B] at rq3a
          try rw [GeoLib.Builtins.segLen_comm R B]
          linear_combination (1 : ℝ) * rq5 + (1 : ℝ) * rq3a
        exact False.elim (by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos rq3b
        have h_z_ : ((EuclidGeom.segLen B Q) - (0 : ℝ)) = (0 : ℝ) := by
          try rw [GeoLib.Builtins.segLen_comm Q B] at rq5b
          try rw [GeoLib.Builtins.segLen_comm Q B]
          linear_combination (1 : ℝ) * rq5b
        exact GeoLib.Builtins.pos_eq_zero_false h_pos_ h_z_)
      · have c2 : ((¬ (GeoLib.same_point B Q)) ∧ (¬ (GeoLib.same_point B R))) := ⟨h_pc_0, h_pc_2⟩
        have p1 : (GeoLib.ncoll A C E) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (proof_angle_bisector_point_off_side E A C F L2 h5 h6 (Ne.symm (GeoLib.Builtins.ncoll_ne_23 r0))))))
        have p4 : (GeoLib.ncoll A D E) := (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (proof_angle_bisector_point_off_side E D A C L1 (GeoLib.Builtins.isAngleBisector_symm h2) h3 (Ne.symm (GeoLib.Builtins.ncoll_ne_13 q0)))))
        have p5 : (GeoLib.ncoll C E F) := (GeoLib.Builtins.ncoll_swap_12 (proof_angle_bisector_point_off_side E F C A L2 (GeoLib.Builtins.isAngleBisector_symm h5) h6 (Ne.symm (GeoLib.Builtins.ncoll_ne_23 r0))))
        have a1 : (((EuclidGeom.angMeasure B A E) + (EuclidGeom.angMeasure E A D)) = (180 : ℝ)) := (GeoLib.Statements.straight_angle B A D E h1 (GeoLib.Builtins.ncoll_swap_12 q0))
        have a2 : (GeoLib.eqangle C A E D A E) := (GeoLib.Statements.angle_bisector_property_angle_equal E C A D L1 (GeoLib.Builtins.ncoll_ne_13 q0) h2 h3)
        have a3 : (((EuclidGeom.angMeasure B A E) + (EuclidGeom.angMeasure E A C)) = (180 : ℝ)) := by
          have a2 := GeoLib.Builtins.eqangle_eq a2
          try rw [GeoLib.Builtins.angMeasure_comm E A C] at a1
          try rw [GeoLib.Builtins.angMeasure_comm E A C] at a2
          try rw [GeoLib.Builtins.angMeasure_comm E A C]
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at a1
          try rw [GeoLib.Builtins.angMeasure_comm E A D] at a2
          try rw [GeoLib.Builtins.angMeasure_comm E A D]
          linear_combination (1 : ℝ) * a1 + (1 : ℝ) * a2
        have a4 : (((EuclidGeom.angMeasure B C E) + (EuclidGeom.angMeasure E C F)) = (180 : ℝ)) := (GeoLib.Statements.straight_angle B C F E h4 r0)
        have a5 : (GeoLib.eqangle A C E E C F) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Statements.angle_bisector_property_angle_equal E A C F L2 (GeoLib.Builtins.ncoll_ne_23 r0) h5 h6))
        have a6 : (((EuclidGeom.angMeasure A C E) + (EuclidGeom.angMeasure E C B)) = (180 : ℝ)) := by
          have a5 := GeoLib.Builtins.eqangle_eq a5
          try rw [GeoLib.Builtins.angMeasure_comm E C B] at a4
          try rw [GeoLib.Builtins.angMeasure_comm E C B] at a5
          try rw [GeoLib.Builtins.angMeasure_comm E C B]
          linear_combination (1 : ℝ) * a4 + (1 : ℝ) * a5
        have s1 : ((EuclidGeom.ptLineDist E (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist E (EuclidGeom.lineOf A C))) := (proof_external_angle_bisector_equidistant E B A C D L1 h1 h2 h3 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 q0)))
        have s2 : ((EuclidGeom.ptLineDist E (EuclidGeom.lineOf C B)) = (EuclidGeom.ptLineDist E (EuclidGeom.lineOf C A))) := (proof_external_angle_bisector_equidistant E B C A F L2 h4 h5 h6 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 r0)))
        have s3 : ((EuclidGeom.ptLineDist E (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist E (EuclidGeom.lineOf B C))) := by
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C A] at s1
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C A] at s2
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C A]
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C B] at s1
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C B] at s2
          try rw [GeoLib.Builtins.ptLineDist_lineOf_comm E C B]
          linear_combination (1 : ℝ) * s1 + (-1 : ℝ) * s2
        have s4 : ((EuclidGeom.ptLineDist E (EuclidGeom.lineOf A B)) = (EuclidGeom.segLen E Q)) := (GeoLib.Statements.point_line_distance_def E A B Q h_Q_1 h_Q_2)
        have s5 : ((EuclidGeom.ptLineDist E (EuclidGeom.lineOf B C)) = (EuclidGeom.segLen E R)) := (GeoLib.Statements.point_line_distance_def E B C R h_R_1 h_R_2)
        have s6 : (GeoLib.cong E Q E R) := by
          unfold GeoLib.cong at ⊢
          linear_combination (1 : ℝ) * s3 + (-1 : ℝ) * s4 + (1 : ℝ) * s5
        have qb_pos : (GeoLib.gt (EuclidGeom.segLen B Q) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B Q c2.1)
        have rb_pos : (GeoLib.gt (EuclidGeom.segLen B R) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B R c2.2)
        have s7 : ((EuclidGeom.angMeasure E Q B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 E Q B A (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne qb_pos)) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left h_Q_2)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h_Q_1)))
        have s8 : ((EuclidGeom.angMeasure E R B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 E R B C (Ne.symm (GeoLib.Builtins.gt_segLen_zero_ne rb_pos)) (GeoLib.Builtins.perp_line_comm_left h_R_2) (GeoLib.Builtins.coll_swap_23 h_R_1))
        have s9 : (GeoLib.cong B E B E) := GeoLib.Builtins.segment_reflexive B E
        have s10 : (GeoLib.congtri B E Q B E R) := (proof_congruent_triangle_judgment_hsr B E Q B E R (Eq.trans (GeoLib.Builtins.angMeasure_comm B Q E) s7) (Eq.trans (GeoLib.Builtins.angMeasure_comm B R E) s8) s9 s6)
        have s11 : (GeoLib.eqangle E B Q E B R) := (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 B E Q B E R hwfd1 (GeoLib.Builtins.gt_segLen_zero_ne qb_pos) hwfd1 (GeoLib.Builtins.gt_segLen_zero_ne rb_pos) s10)
        have s12 : ((((EuclidGeom.angMeasure A E B) + (EuclidGeom.angMeasure B A E)) + (EuclidGeom.angMeasure E B A)) = (180 : ℝ)) := by
          have h_raw := (proof_triangle_angle_sum B E A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 q0)))
          try rw [GeoLib.Builtins.angMeasure_comm B E A] at h_raw
          try rw [GeoLib.Builtins.angMeasure_comm B E A]
          try rw [GeoLib.Builtins.angMeasure_comm E A B] at h_raw
          try rw [GeoLib.Builtins.angMeasure_comm E A B]
          try rw [GeoLib.Builtins.angMeasure_comm E B A] at h_raw
          try rw [GeoLib.Builtins.angMeasure_comm E B A]
          linear_combination h_raw
        have s13 : ((((EuclidGeom.angMeasure A C E) + (EuclidGeom.angMeasure C E A)) + (EuclidGeom.angMeasure E A C)) = (180 : ℝ)) := (proof_triangle_angle_sum A C E p1)
        have s14 : ((((EuclidGeom.angMeasure B E C) + (EuclidGeom.angMeasure C B E)) + (EuclidGeom.angMeasure E C B)) = (180 : ℝ)) := by
          have h_raw := (proof_triangle_angle_sum C E B (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 r0)))
          try rw [GeoLib.Builtins.angMeasure_comm C E B] at h_raw
          try rw [GeoLib.Builtins.angMeasure_comm C E B]
          try rw [GeoLib.Builtins.angMeasure_comm E B C] at h_raw
          try rw [GeoLib.Builtins.angMeasure_comm E B C]
          try rw [GeoLib.Builtins.angMeasure_comm E C B] at h_raw
          try rw [GeoLib.Builtins.angMeasure_comm E C B]
          linear_combination h_raw
        have s15 : (GeoLib.gt (EuclidGeom.angMeasure A E B) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range A E B (GeoLib.Builtins.ncoll_swap_23 q0))).1
        have s15b : (GeoLib.gt (EuclidGeom.angMeasure A E C) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range A E C (GeoLib.Builtins.ncoll_swap_23 p1))).1
        have s15c : (GeoLib.gt (EuclidGeom.angMeasure B E C) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range B E C (GeoLib.Builtins.ncoll_swap_23 r0))).1
        have s15_lt : (GeoLib.gt (180 : ℝ) ((EuclidGeom.angMeasure A B E) + (EuclidGeom.angMeasure C B E))) := by
          have h_diff : ((180 : ℝ) - ((EuclidGeom.angMeasure A B E) + (EuclidGeom.angMeasure C B E))) = (((EuclidGeom.angMeasure A E B) - (0 : ℝ)) + ((EuclidGeom.angMeasure A E C) - (0 : ℝ)) + ((EuclidGeom.angMeasure B E C) - (0 : ℝ))) := by
            try rw [GeoLib.Builtins.angMeasure_comm C E A] at a3
            try rw [GeoLib.Builtins.angMeasure_comm C E A] at a6
            try rw [GeoLib.Builtins.angMeasure_comm C E A] at s12
            try rw [GeoLib.Builtins.angMeasure_comm C E A] at s13
            try rw [GeoLib.Builtins.angMeasure_comm C E A] at s14
            try rw [GeoLib.Builtins.angMeasure_comm C E A]
            try rw [GeoLib.Builtins.angMeasure_comm E A C] at a3
            try rw [GeoLib.Builtins.angMeasure_comm E A C] at a6
            try rw [GeoLib.Builtins.angMeasure_comm E A C] at s12
            try rw [GeoLib.Builtins.angMeasure_comm E A C] at s13
            try rw [GeoLib.Builtins.angMeasure_comm E A C] at s14
            try rw [GeoLib.Builtins.angMeasure_comm E A C]
            try rw [GeoLib.Builtins.angMeasure_comm E B A] at a3
            try rw [GeoLib.Builtins.angMeasure_comm E B A] at a6
            try rw [GeoLib.Builtins.angMeasure_comm E B A] at s12
            try rw [GeoLib.Builtins.angMeasure_comm E B A] at s13
            try rw [GeoLib.Builtins.angMeasure_comm E B A] at s14
            try rw [GeoLib.Builtins.angMeasure_comm E B A]
            try rw [GeoLib.Builtins.angMeasure_comm E C B] at a3
            try rw [GeoLib.Builtins.angMeasure_comm E C B] at a6
            try rw [GeoLib.Builtins.angMeasure_comm E C B] at s12
            try rw [GeoLib.Builtins.angMeasure_comm E C B] at s13
            try rw [GeoLib.Builtins.angMeasure_comm E C B] at s14
            try rw [GeoLib.Builtins.angMeasure_comm E C B]
            linear_combination (1 : ℝ) * a3 + (1 : ℝ) * a6 + (-1 : ℝ) * s12 + (-1 : ℝ) * s13 + (-1 : ℝ) * s14
          exact GeoLib.Builtins.gt_of_linear_pos h_diff (add_pos (add_pos (GeoLib.Builtins.gt_sub_pos s15) (GeoLib.Builtins.gt_sub_pos s15b)) (GeoLib.Builtins.gt_sub_pos s15c))
        have s16 : (GeoLib.eqangle A B E C B E) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_of_foot_eqangle_sum_lt s11 h_Q_1 (GeoLib.Builtins.coll_swap_12 h_R_1) (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 n4))) (GeoLib.Builtins.coll_swap_12 h_Q_1) (GeoLib.Builtins.gt_segLen_zero_ne qb_pos)))))) (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne n4 h_R_1 (GeoLib.Builtins.gt_segLen_zero_ne rb_pos)))))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 q0))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 r0)) (by have h_lt_ := s15_lt; try rw [GeoLib.Builtins.angMeasure_comm C B E] at h_lt_; exact h_lt_)))
        exact s16

theorem proof_external_tangent_congruence {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (S : Pt) (R : Pt) (T : Pt) (W : EuclidGeom.Circle Pt)
    (h3 : (GeoLib.tangent (EuclidGeom.lineOf R S) W R))
    (h4 : (GeoLib.tangent (EuclidGeom.lineOf S T) W T))
    : (GeoLib.cong R S S T) := by
    obtain ⟨O, h_O⟩ := GeoLib.Builtins.exists_circle_centre W
    have t1 : (GeoLib.onCircle R W) := (GeoLib.Statements.tangent_def (EuclidGeom.lineOf R S) W R h3)
    have t2 : (GeoLib.onCircle T W) := (GeoLib.Statements.tangent_def (EuclidGeom.lineOf S T) W T h4)
    have r1 : (GeoLib.perp (EuclidGeom.lineOf O R) (EuclidGeom.lineOf R S)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.tangent_property_perp_radius (EuclidGeom.lineOf R S) W R O (Ne.symm (GeoLib.Builtins.onCircle_ne_centre t1 h_O)) h3 h_O))
    have r2 : (GeoLib.perp (EuclidGeom.lineOf O T) (EuclidGeom.lineOf S T)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.tangent_property_perp_radius (EuclidGeom.lineOf S T) W T O (Ne.symm (GeoLib.Builtins.onCircle_ne_centre t2 h_O)) h4 h_O))
    have a1 : ((EuclidGeom.angMeasure S R O) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 S R O R (GeoLib.Builtins.onCircle_ne_centre t1 h_O) (GeoLib.Builtins.perp_symm r1) (GeoLib.Builtins.coll_refl_23 O R))
    have a2 : ((EuclidGeom.angMeasure S T O) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 S T O T (GeoLib.Builtins.onCircle_ne_centre t2 h_O) (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm r2)) (GeoLib.Builtins.coll_refl_23 O T))
    have h1 : (GeoLib.cong O R O T) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Statements.circle_radius_cong R T O W t1 t2 h_O)))
    have h2 : (GeoLib.cong O S O S) := GeoLib.Builtins.segment_reflexive O S
    have c1 : (GeoLib.congtri O R S O T S) := (GeoLib.Builtins.congtri_swap_23 (GeoLib.Builtins.congtri_swap_12 (proof_congruent_triangle_judgment_hsr S O R S O T a1 a2 (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs h2)) h1)))
    have c2 : (GeoLib.cong R S S T) := (GeoLib.Builtins.cong_swap_rhs ((GeoLib.Statements.congruent_triangle_property_line_equal R S O T S O (GeoLib.Builtins.congtri_swap_23 (GeoLib.Builtins.congtri_swap_12 c1)))).1)
    exact c2

theorem proof_circumscribed_angle_supplementary_central_angle {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (O : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle B W))
    (h4 : (¬ (GeoLib.same_point A B)))
    (h5 : (GeoLib.outCircle P W))
    (h6 : (GeoLib.tangent (EuclidGeom.lineOf A P) W A))
    (h7 : (GeoLib.tangent (EuclidGeom.lineOf B P) W B))
    : (((EuclidGeom.angMeasure A O B) + (EuclidGeom.angMeasure A P B)) = (180 : ℝ)) := by
    obtain ⟨M, h_M⟩ := GeoLib.Builtins.exists_midpoint A B
    have s0 : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A B h4)
    have s1 : (GeoLib.cong A O B O) := (GeoLib.Statements.circle_radius_cong A B O W h2 h3 h1)
    have s2 : (GeoLib.cong A P B P) := (GeoLib.Builtins.cong_swap_rhs (proof_external_tangent_congruence P A B W h6 (GeoLib.Builtins.tangent_lineOf_comm h7)))
    have s3 : (GeoLib.coll M O P) := (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (proof_equidistant_pair_midpoint_collinear A B O P M s1 s2 h_M (GeoLib.Builtins.ne_gt_segLen_zero h4))))
    have s4 : (GeoLib.perp (EuclidGeom.lineOf A O) (EuclidGeom.lineOf A P)) := (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm (GeoLib.Statements.tangent_property_perp_radius (EuclidGeom.lineOf A P) W A O (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h2 h1)) h6 h1)))
    have s5 : ((EuclidGeom.angMeasure P A O) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 P A O A (GeoLib.Builtins.onCircle_ne_centre h2 h1) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm s4)) (GeoLib.Builtins.coll_refl_23 O A))
    have s6 : (GeoLib.gt (EuclidGeom.angMeasure O A P) (0 : ℝ)) := by
      have h_diff : ((EuclidGeom.angMeasure O A P) - (0 : ℝ)) = (90 : ℝ) := by
        try rw [GeoLib.Builtins.angMeasure_comm P A O] at s5
        try rw [GeoLib.Builtins.angMeasure_comm P A O]
        linear_combination (1 : ℝ) * s5
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have s7 : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure O A P)) := by
      have h_diff : ((180 : ℝ) - (EuclidGeom.angMeasure O A P)) = (90 : ℝ) := by
        try rw [GeoLib.Builtins.angMeasure_comm P A O] at s5
        try rw [GeoLib.Builtins.angMeasure_comm P A O]
        linear_combination (-1 : ℝ) * s5
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have s8 : (GeoLib.ncoll A O P) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Statements.angle_range_noncollinear O A P s6 s7))
    have s9 : (¬ (GeoLib.same_point O P)) := ((GeoLib.Statements.ncoll_distinct O P A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll s5))))).1
    have sa : (GeoLib.gt (EuclidGeom.segLen O P) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length O P (Ne.symm (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll s5))))
    have sb : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf O P)) := (GeoLib.Builtins.perp_symm (proof_equidistant_pair_perp O P A B (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs s1)) (GeoLib.Builtins.cong_swap_rhs s2) (GeoLib.Builtins.ne_gt_segLen_zero h4) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll s5))))))
    have sc : (((EuclidGeom.angMeasure A P O) + (EuclidGeom.angMeasure P O A)) = (90 : ℝ)) := by
      have h_raw := (proof_right_triangle_acute_complementary O P A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll s5))) (Eq.trans (GeoLib.Builtins.angMeasure_comm O A P) s5))
      try rw [GeoLib.Builtins.angMeasure_comm O P A] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm O P A]
      try rw [GeoLib.Builtins.angMeasure_comm P O A] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm P O A]
      linear_combination h_raw
    have sd : (GeoLib.gt (EuclidGeom.angMeasure A P O) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range A P O (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll s5)))).1
    have se : (GeoLib.gt (EuclidGeom.angMeasure A O P) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range A O P (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll s5))))).1
    have sf : (GeoLib.gt (90 : ℝ) (EuclidGeom.angMeasure A P O)) := by
      have h_diff : ((90 : ℝ) - (EuclidGeom.angMeasure A P O)) = ((EuclidGeom.angMeasure A O P) - (0 : ℝ)) := by
        try rw [GeoLib.Builtins.angMeasure_comm P O A] at sc
        try rw [GeoLib.Builtins.angMeasure_comm P O A]
        linear_combination (-1 : ℝ) * sc
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos se)
    have sg : (GeoLib.gt (90 : ℝ) (EuclidGeom.angMeasure A O P)) := by
      have h_diff : ((90 : ℝ) - (EuclidGeom.angMeasure A O P)) = ((EuclidGeom.angMeasure A P O) - (0 : ℝ)) := by
        try rw [GeoLib.Builtins.angMeasure_comm P O A] at sc
        try rw [GeoLib.Builtins.angMeasure_comm P O A]
        linear_combination (-1 : ℝ) * sc
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos sd)
    have sh : (GeoLib.perp (EuclidGeom.lineOf A M) (EuclidGeom.lineOf O P)) := (GeoLib.Statements.perp_line_extend A B M P O (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h_M h4)) sb (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h_M)))
    have si : (GeoLib.between O M P) := (GeoLib.Statements.foot_between_when_angles_acute O P A M (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll s5))) (GeoLib.Builtins.coll_swap_12 s3) sh (GeoLib.Builtins.gt_rhs_ang_comm sg) (GeoLib.Builtins.gt_rhs_ang_comm sf))
    have sj : (GeoLib.between A M B) := (GeoLib.Statements.midpoint_between M A B h_M (GeoLib.Builtins.ne_gt_segLen_zero h4))
    have sk : (¬ (GeoLib.sameSide_inclusive O P (EuclidGeom.lineOf A B))) := ((GeoLib.Statements.perpendicular_crossing_strict_opposite O P A B M si (GeoLib.Builtins.midp_between_of_ne h_M h4) (GeoLib.Builtins.perp_symm sb))).1
    have sl : (¬ (GeoLib.sameSide_inclusive A B (EuclidGeom.lineOf O P))) := ((GeoLib.Statements.perpendicular_crossing_strict_opposite A B O P M (GeoLib.Builtins.midp_between_of_ne h_M h4) si sb)).1
    have t1 : (GeoLib.perp (EuclidGeom.lineOf B O) (EuclidGeom.lineOf B P)) := (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm (GeoLib.Statements.tangent_property_perp_radius (EuclidGeom.lineOf B P) W B O (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h3 h1)) h7 h1)))
    have t2 : ((EuclidGeom.angMeasure P B O) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 P B O B (GeoLib.Builtins.onCircle_ne_centre h3 h1) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm t1)) (GeoLib.Builtins.coll_refl_23 O B))
    have q1 : (((((EuclidGeom.angMeasure A P B) + (EuclidGeom.angMeasure B O A)) + (EuclidGeom.angMeasure O A P)) + (EuclidGeom.angMeasure P B O)) = (360 : ℝ)) := by
      have h_raw := (proof_quadrilateral_angle_sum O A P B (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h2 h1)) (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h3 h1)) (Ne.symm (GeoLib.Builtins.tangent_ne (GeoLib.Builtins.tangent_lineOf_comm h6))) (GeoLib.Builtins.tangent_ne (GeoLib.Builtins.tangent_lineOf_comm h7)) sk sl)
      try rw [GeoLib.Builtins.angMeasure_comm B O A] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm B O A]
      try rw [GeoLib.Builtins.angMeasure_comm P B O] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm P B O]
      linear_combination h_raw
    have sm : (((EuclidGeom.angMeasure A O B) + (EuclidGeom.angMeasure A P B)) = (180 : ℝ)) := by
      try rw [GeoLib.Builtins.angMeasure_comm B O A] at s5
      try rw [GeoLib.Builtins.angMeasure_comm B O A] at t2
      try rw [GeoLib.Builtins.angMeasure_comm B O A] at q1
      try rw [GeoLib.Builtins.angMeasure_comm B O A]
      try rw [GeoLib.Builtins.angMeasure_comm P A O] at s5
      try rw [GeoLib.Builtins.angMeasure_comm P A O] at t2
      try rw [GeoLib.Builtins.angMeasure_comm P A O] at q1
      try rw [GeoLib.Builtins.angMeasure_comm P A O]
      try rw [GeoLib.Builtins.angMeasure_comm P B O] at s5
      try rw [GeoLib.Builtins.angMeasure_comm P B O] at t2
      try rw [GeoLib.Builtins.angMeasure_comm P B O] at q1
      try rw [GeoLib.Builtins.angMeasure_comm P B O]
      linear_combination (-1 : ℝ) * s5 + (-1 : ℝ) * t2 + (1 : ℝ) * q1
    exact sm

theorem proof_external_tangents_angle_difference {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.outCircle P W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle B W))
    (h4 : (GeoLib.tangent (EuclidGeom.lineOf A P) W A))
    (h5 : (GeoLib.tangent (EuclidGeom.lineOf B P) W B))
    (h6 : (GeoLib.gt (180 : ℝ) (EuclidGeom.arcMeasure W A B)))
    (h7 : (GeoLib.gt (EuclidGeom.arcMeasure W B A) (180 : ℝ)))
    : (((EuclidGeom.angMeasure A P B) * (2 : ℝ)) = ((EuclidGeom.arcMeasure W B A) + (-(EuclidGeom.arcMeasure W A B)))) := by
    obtain ⟨O, h_ctr_W⟩ := GeoLib.Builtins.exists_circle_centre W
    have s1 : (¬ (GeoLib.same_point A B)) := (Ne.symm (GeoLib.Statements.major_arc_distinct B A W h7))
    have s2 : (((EuclidGeom.angMeasure A O B) + (EuclidGeom.angMeasure A P B)) = (180 : ℝ)) := (proof_circumscribed_angle_supplementary_central_angle P A B O W h_ctr_W h2 h3 s1 h1 h4 h5)
    have s3 : (((EuclidGeom.arcMeasure W A B) + (EuclidGeom.arcMeasure W B A)) = (360 : ℝ)) := (GeoLib.Statements.arc_complement A B W h2 h3 s1)
    have s4 : ((EuclidGeom.arcMeasure W A B) = (EuclidGeom.angMeasure A O B)) := (GeoLib.Statements.minor_arc_central_angle A B O W h_ctr_W h2 h3 h6)
    have s5 : (((EuclidGeom.angMeasure A P B) * (2 : ℝ)) = ((EuclidGeom.arcMeasure W B A) + (-(EuclidGeom.arcMeasure W A B)))) := by
      linear_combination (2 : ℝ) * s2 + (-1 : ℝ) * s3 + (2 : ℝ) * s4
    exact s5

theorem proof_heron_formula {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    : ((((EuclidGeom.triArea A B C) ^ (2 : ℕ)) * (16 : ℝ)) = ((((((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) + (EuclidGeom.segLen C A)) * (((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) + (-(EuclidGeom.segLen C A)))) * (((EuclidGeom.segLen A B) + (EuclidGeom.segLen C A)) + (-(EuclidGeom.segLen B C)))) * (((EuclidGeom.segLen B C) + (EuclidGeom.segLen C A)) + (-(EuclidGeom.segLen A B))))) := by
    let L : EuclidGeom.Line Pt := EuclidGeom.lineOf B C
    have h_L_1 : GeoLib.onLine B L := GeoLib.Builtins.onLine_lineOf_left (GeoLib.Builtins.ncoll_ne_23 h1)
    have h_L_2 : GeoLib.onLine C L := GeoLib.Builtins.onLine_lineOf_right (GeoLib.Builtins.ncoll_ne_23 h1)
    obtain ⟨D, h_D_1, h_D_2⟩ := GeoLib.Builtins.exists_foot_line A L (GeoLib.Builtins.validLine_of_onLine h_L_1) (GeoLib.Builtins.not_onLine_lineOf_of_ncoll h1)
    rcases GeoLib.Builtins.coll_five_positions (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1) (GeoLib.Builtins.ncoll_ne_23 h1) with c1 | c2 | c3 | c4 | c5
    · have u1 : ((EuclidGeom.angMeasure A D B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D B (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_1 (GeoLib.Builtins.between_ne_23 c1))
      have u2 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D B) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A B D u1)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination h_raw
      have u3 : ((EuclidGeom.angMeasure A D C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D C (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_2 (GeoLib.Builtins.between_ne_13 c1))
      have u4 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D C) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A C D u3)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have u5 : (((EuclidGeom.segLen B C) + (EuclidGeom.segLen D B)) = (EuclidGeom.segLen D C)) := by
        have h_raw := (GeoLib.Statements.segment_sum_split C B D (GeoLib.Builtins.between_to_inclusive c1))
        try rw [GeoLib.Builtins.segLen_comm C B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm C B]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have u6 : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A D) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := (proof_triangle_area_base_height A B C D (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1) h_D_2)
      have u7 : ((((EuclidGeom.triArea A B C) ^ (2 : ℕ)) * (16 : ℝ)) = ((((((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) + (EuclidGeom.segLen C A)) * (((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) + (-(EuclidGeom.segLen C A)))) * (((EuclidGeom.segLen A B) + (EuclidGeom.segLen C A)) + (-(EuclidGeom.segLen B C)))) * (((EuclidGeom.segLen B C) + (EuclidGeom.segLen C A)) + (-(EuclidGeom.segLen A B))))) := by
        have h_sub_eq_ := u5
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [← h_sub_eq_]
        have h_sc_0 := u2
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        try rw [← h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        have h_sc_1 := u4
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_1
        try rw [← h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_1
        have h_sc_2 := u6
        try rw [← h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm C A]
        linear_combination (((EuclidGeom.segLen A B) * (EuclidGeom.segLen A B)) + (-3 * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen B C))) + (-2 * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen B D))) + (-((EuclidGeom.segLen A C) * (EuclidGeom.segLen A C)))) * h_sc_0 + ((-((EuclidGeom.segLen A B) * (EuclidGeom.segLen A B))) + (-((EuclidGeom.segLen B C) * (EuclidGeom.segLen B C))) + (2 * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen B D))) + ((EuclidGeom.segLen A C) * (EuclidGeom.segLen A C))) * h_sc_1 + ((16 * (EuclidGeom.triArea A B C)) + (8 * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen A D)))) * h_sc_2
      exact u7
    · have v1 : ((EuclidGeom.segLen D B) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length D B (Eq.symm c2))
      have v2 : (GeoLib.cong A B A D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Statements.length_same_point_extend B D A c2)))
      have v2a : (¬ (GeoLib.same_point B C)) := ((GeoLib.Statements.ncoll_distinct B C A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)))).1
      have v3 : ((EuclidGeom.angMeasure A D C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D C (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_2 (Ne.symm (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm c2) (GeoLib.Builtins.ncoll_ne_23 h1))))
      have v4 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D C) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A C D v3)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have v5 : (GeoLib.cong B C C D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.length_same_point_extend B D C c2))
      have v6 : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A D) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := (proof_triangle_area_base_height A B C D (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1) h_D_2)
      have v7 : ((((EuclidGeom.triArea A B C) ^ (2 : ℕ)) * (16 : ℝ)) = ((((((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) + (EuclidGeom.segLen C A)) * (((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) + (-(EuclidGeom.segLen C A)))) * (((EuclidGeom.segLen A B) + (EuclidGeom.segLen C A)) + (-(EuclidGeom.segLen B C)))) * (((EuclidGeom.segLen B C) + (EuclidGeom.segLen C A)) + (-(EuclidGeom.segLen A B))))) := by
        have h_ms_0 := v1
        try rw [GeoLib.Builtins.segLen_comm D B] at h_ms_0
        have h_ms_1 := v2
        unfold GeoLib.cong at h_ms_1
        have h_ms_2 := v5
        unfold GeoLib.cong at h_ms_2
        have h_ms_3 := v6
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [h_ms_0]
        try rw [← h_ms_1]
        try rw [← h_ms_2]
        try rw [h_ms_3]
        try rw [h_ms_0]
        try rw [← h_ms_1]
        try rw [← h_ms_2]
        try rw [h_ms_3]
        have h_mc_0 := v4
        try rw [GeoLib.Builtins.segLen_comm D C] at h_mc_0
        try rw [h_ms_0] at h_mc_0
        try rw [← h_ms_1] at h_mc_0
        try rw [← h_ms_2] at h_mc_0
        try rw [h_ms_3] at h_mc_0
        try rw [h_ms_0] at h_mc_0
        try rw [← h_ms_1] at h_mc_0
        try rw [← h_ms_2] at h_mc_0
        try rw [h_ms_3] at h_mc_0
        linear_combination ((-((EuclidGeom.segLen A B) * (EuclidGeom.segLen A B))) + (-((EuclidGeom.segLen B C) * (EuclidGeom.segLen B C))) + ((EuclidGeom.segLen A C) * (EuclidGeom.segLen A C))) * h_mc_0
      exact v7
    · have w1 : ((EuclidGeom.angMeasure A D B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D B (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_1 (GeoLib.Builtins.between_ne_12 c3))
      have w2 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D B) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A B D w1)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination h_raw
      have w3 : ((EuclidGeom.angMeasure A D C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D C (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_2 (Ne.symm (GeoLib.Builtins.between_ne_23 c3)))
      have w4 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D C) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A C D w3)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have w5 : (((EuclidGeom.segLen B D) + (EuclidGeom.segLen D C)) = (EuclidGeom.segLen B C)) := (GeoLib.Statements.segment_sum_split B D C (GeoLib.Builtins.between_to_inclusive c3))
      have w6 : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A D) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := (proof_triangle_area_base_height A B C D (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1) h_D_2)
      have w7 : ((((EuclidGeom.triArea A B C) ^ (2 : ℕ)) * (16 : ℝ)) = ((((((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) + (EuclidGeom.segLen C A)) * (((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) + (-(EuclidGeom.segLen C A)))) * (((EuclidGeom.segLen A B) + (EuclidGeom.segLen C A)) + (-(EuclidGeom.segLen B C)))) * (((EuclidGeom.segLen B C) + (EuclidGeom.segLen C A)) + (-(EuclidGeom.segLen A B))))) := by
        have h_sub_eq_ := w5
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [← h_sub_eq_]
        have h_sc_0 := w2
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        try rw [← h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        have h_sc_1 := w4
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_1
        try rw [← h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_1
        have h_sc_2 := w6
        try rw [← h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination (((EuclidGeom.segLen A B) * (EuclidGeom.segLen A B)) + (-((EuclidGeom.segLen B D) * (EuclidGeom.segLen B D))) + (-4 * ((EuclidGeom.segLen B D) * (EuclidGeom.segLen C D))) + (-3 * ((EuclidGeom.segLen C D) * (EuclidGeom.segLen C D))) + (-((EuclidGeom.segLen A C) * (EuclidGeom.segLen A C)))) * h_sc_0 + ((-((EuclidGeom.segLen A B) * (EuclidGeom.segLen A B))) + (-3 * ((EuclidGeom.segLen B D) * (EuclidGeom.segLen B D))) + (-4 * ((EuclidGeom.segLen B D) * (EuclidGeom.segLen C D))) + (-((EuclidGeom.segLen C D) * (EuclidGeom.segLen C D))) + ((EuclidGeom.segLen A C) * (EuclidGeom.segLen A C))) * h_sc_1 + ((16 * (EuclidGeom.triArea A B C)) + (8 * ((EuclidGeom.segLen B D) * (EuclidGeom.segLen A D))) + (8 * ((EuclidGeom.segLen C D) * (EuclidGeom.segLen A D)))) * h_sc_2
      exact w7
    · have x1 : ((EuclidGeom.segLen D C) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length D C (Eq.symm c4))
      have x2 : (GeoLib.cong A C A D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Statements.length_same_point_extend C D A c4)))
      have x2a : (¬ (GeoLib.same_point B C)) := ((GeoLib.Statements.ncoll_distinct B C A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)))).1
      have x3 : ((EuclidGeom.angMeasure A D B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D B (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_1 (Ne.symm (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm c4) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)))))
      have x4 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D B) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A B D x3)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination h_raw
      have x5 : (GeoLib.cong B C B D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Statements.length_same_point_extend C D B c4)))
      have x6 : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A D) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := (proof_triangle_area_base_height A B C D (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1) h_D_2)
      have x7 : ((((EuclidGeom.triArea A B C) ^ (2 : ℕ)) * (16 : ℝ)) = ((((((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) + (EuclidGeom.segLen C A)) * (((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) + (-(EuclidGeom.segLen C A)))) * (((EuclidGeom.segLen A B) + (EuclidGeom.segLen C A)) + (-(EuclidGeom.segLen B C)))) * (((EuclidGeom.segLen B C) + (EuclidGeom.segLen C A)) + (-(EuclidGeom.segLen A B))))) := by
        have h_ms_0 := x1
        try rw [GeoLib.Builtins.segLen_comm D C] at h_ms_0
        have h_ms_1 := x2
        unfold GeoLib.cong at h_ms_1
        have h_ms_2 := x5
        unfold GeoLib.cong at h_ms_2
        have h_ms_3 := x6
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [h_ms_0]
        try rw [← h_ms_1]
        try rw [← h_ms_2]
        try rw [h_ms_3]
        try rw [h_ms_0]
        try rw [← h_ms_1]
        try rw [← h_ms_2]
        try rw [h_ms_3]
        have h_mc_0 := x4
        try rw [GeoLib.Builtins.segLen_comm D B] at h_mc_0
        try rw [h_ms_0] at h_mc_0
        try rw [← h_ms_1] at h_mc_0
        try rw [← h_ms_2] at h_mc_0
        try rw [h_ms_3] at h_mc_0
        try rw [h_ms_0] at h_mc_0
        try rw [← h_ms_1] at h_mc_0
        try rw [← h_ms_2] at h_mc_0
        try rw [h_ms_3] at h_mc_0
        linear_combination ((-((EuclidGeom.segLen A C) * (EuclidGeom.segLen A C))) + (-((EuclidGeom.segLen B C) * (EuclidGeom.segLen B C))) + ((EuclidGeom.segLen A B) * (EuclidGeom.segLen A B))) * h_mc_0
      exact x7
    · have y1 : ((EuclidGeom.angMeasure A D B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D B (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_1 (GeoLib.Builtins.between_ne_13 c5))
      have y2 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D B) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A B D y1)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination h_raw
      have y3 : ((EuclidGeom.angMeasure A D C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D C (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_2 (GeoLib.Builtins.between_ne_23 c5))
      have y4 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D C) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A C D y3)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have y5 : (((EuclidGeom.segLen B C) + (EuclidGeom.segLen C D)) = (EuclidGeom.segLen B D)) := (GeoLib.Statements.segment_sum_split B C D (GeoLib.Builtins.between_to_inclusive c5))
      have y6 : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A D) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := (proof_triangle_area_base_height A B C D (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1) h_D_2)
      have y7 : ((((EuclidGeom.triArea A B C) ^ (2 : ℕ)) * (16 : ℝ)) = ((((((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) + (EuclidGeom.segLen C A)) * (((EuclidGeom.segLen A B) + (EuclidGeom.segLen B C)) + (-(EuclidGeom.segLen C A)))) * (((EuclidGeom.segLen A B) + (EuclidGeom.segLen C A)) + (-(EuclidGeom.segLen B C)))) * (((EuclidGeom.segLen B C) + (EuclidGeom.segLen C A)) + (-(EuclidGeom.segLen A B))))) := by
        have h_sub_eq_ := y5
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [← h_sub_eq_]
        have h_sc_0 := y2
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        try rw [← h_sub_eq_] at h_sc_0
        have h_sc_1 := y4
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_1
        try rw [← h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_1
        have h_sc_2 := y6
        try rw [← h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm C A]
        linear_combination (((EuclidGeom.segLen A B) * (EuclidGeom.segLen A B)) + (-((EuclidGeom.segLen B C) * (EuclidGeom.segLen B C))) + (2 * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen C D))) + (-((EuclidGeom.segLen A C) * (EuclidGeom.segLen A C)))) * h_sc_0 + ((-((EuclidGeom.segLen A B) * (EuclidGeom.segLen A B))) + (-3 * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen B C))) + (-2 * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen C D))) + ((EuclidGeom.segLen A C) * (EuclidGeom.segLen A C))) * h_sc_1 + ((16 * (EuclidGeom.triArea A B C)) + (8 * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen A D)))) * h_sc_2
      exact y7

theorem proof_incenter_concurrency {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (I : Pt) (L3 : EuclidGeom.Line Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : ((EuclidGeom.ptLineDist I (EuclidGeom.lineOf A B)) = (EuclidGeom.ptLineDist I (EuclidGeom.lineOf B C))))
    (h3 : ((EuclidGeom.ptLineDist I (EuclidGeom.lineOf B C)) = (EuclidGeom.ptLineDist I (EuclidGeom.lineOf C A))))
    (h4 : (GeoLib.interior I B A C))
    (h5 : (GeoLib.isAngleBisector L3 B A C))
    : (GeoLib.onLine I L3) := by
    obtain ⟨Q, h_Q_1, h_Q_2⟩ := GeoLib.Builtins.exists_point_on_line_ne L3 A (GeoLib.Builtins.validLine_of_isAngleBisector h5)
    have s0 : (GeoLib.onLine A L3) := (GeoLib.Statements.angle_bisector_def L3 B A C h5)
    have s1 : ((EuclidGeom.ptLineDist I (EuclidGeom.lineOf C A)) = (EuclidGeom.ptLineDist I (EuclidGeom.lineOf A B))) := by
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm I C A] at h2
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm I C A] at h3
      try rw [GeoLib.Builtins.ptLineDist_lineOf_comm I C A]
      linear_combination (-1 : ℝ) * h2 + (-1 : ℝ) * h3
    have s2 : (GeoLib.eqangle B A I C A I) := (GeoLib.Builtins.eqangle_symm (proof_equidistant_angle_bisector_judgment I C A B (Eq.trans (GeoLib.Builtins.ptLineDist_lineOf_comm I A C) s1) (GeoLib.Builtins.interior_symm h4)))
    have s3 : (GeoLib.eqangle B A Q C A Q) := (GeoLib.Statements.angle_bisector_property_angle_equal Q B A C L3 (Ne.symm h_Q_2) h5 h_Q_1)
    have s4 : (GeoLib.coll A I Q) := (GeoLib.Statements.angle_bisector_ray_unique B A C I Q s2 s3 (GeoLib.Builtins.ncoll_swap_12 h1))
    have s5 : (GeoLib.onLine I L3) := (GeoLib.Statements.line_membership_from_collinear L3 A Q I s0 h_Q_1 (GeoLib.Builtins.coll_swap_23 s4) (Ne.symm h_Q_2))
    exact s5

theorem proof_isosceles_altitude_bisects_base {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.cong A B A C))
    (h2 : (GeoLib.ncoll A B C))
    (h3 : (GeoLib.coll B C D))
    (h4 : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B C)))
    : (GeoLib.midp D B C) := by
    have n1 : (¬ (GeoLib.same_point B C)) := ((GeoLib.Statements.ncoll_distinct B C A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h2)))).1
    have n2 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B C (GeoLib.Builtins.ncoll_ne_23 h2))
    rcases GeoLib.Builtins.coll_five_positions h3 (GeoLib.Builtins.ncoll_ne_23 h2) with c1 | c2 | c3 | c4 | c5
    · have u1 : ((EuclidGeom.angMeasure A D B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 A D B C (Ne.symm (GeoLib.Builtins.between_ne_23 c1)) (GeoLib.Builtins.perp_line_comm_left h4) (GeoLib.Builtins.coll_swap_23 h3))
      have u2 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D B) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A B D u1)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination h_raw
      have u3 : ((EuclidGeom.angMeasure A D C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 A D C B (Ne.symm (GeoLib.Builtins.between_ne_13 c1)) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left h4)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h3)))
      have u4 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D C) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A C D u3)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have u5 : (GeoLib.cong B D C D) := by
        have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A B = EuclidGeom.segLen A C from h1)
        have h_sq_goal : (EuclidGeom.segLen B D) ^ 2 = (EuclidGeom.segLen C D) ^ 2 := by
          try rw [GeoLib.Builtins.segLen_comm D B] at u2
          try rw [GeoLib.Builtins.segLen_comm D B] at u4
          try rw [GeoLib.Builtins.segLen_comm D B] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm D B]
          try rw [GeoLib.Builtins.segLen_comm D C] at u2
          try rw [GeoLib.Builtins.segLen_comm D C] at u4
          try rw [GeoLib.Builtins.segLen_comm D C] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm D C]
          linear_combination (-1 : ℝ) * u2 + (1 : ℝ) * u4 + (1 : ℝ) * h_sq_0
        unfold GeoLib.cong
        exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg B D) (GeoLib.Builtins.segLen_nonneg C D) h_sq_goal
      have u6 : (((EuclidGeom.segLen B C) + (EuclidGeom.segLen D B)) = (EuclidGeom.segLen D C)) := by
        have h_raw := (GeoLib.Statements.segment_sum_split C B D (GeoLib.Builtins.between_to_inclusive c1))
        try rw [GeoLib.Builtins.segLen_comm C B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm C B]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have u7 : ((EuclidGeom.segLen B C) = (0 : ℝ)) := by
        unfold GeoLib.cong at u5
        try rw [GeoLib.Builtins.segLen_comm D B] at u5
        try rw [GeoLib.Builtins.segLen_comm D B] at u6
        try rw [GeoLib.Builtins.segLen_comm D B]
        try rw [GeoLib.Builtins.segLen_comm D C] at u5
        try rw [GeoLib.Builtins.segLen_comm D C] at u6
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination (-1 : ℝ) * u5 + (1 : ℝ) * u6
      exact False.elim (GeoLib.Builtins.gt_eq_false (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h2)) u7)
    · have v1 : (GeoLib.cong A B A D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Statements.length_same_point_extend B D A c2)))
      have v2 : ((EuclidGeom.angMeasure A D C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 A D C B (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm c2) (GeoLib.Builtins.ncoll_ne_23 h2)) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left h4)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h3)))
      have v3 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D C) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A C D v2)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have v4 : (GeoLib.cong B C C D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.length_same_point_extend B D C c2))
      have v0 : ((EuclidGeom.segLen D B) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length D B (Eq.symm c2))
      have v5 : (GeoLib.cong B D C D) := by
        have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq v0
        have h_sq_1 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A B = EuclidGeom.segLen A D from v1)
        have h_sq_2 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A B = EuclidGeom.segLen A C from h1)
        have h_sq_goal : (EuclidGeom.segLen B D) ^ 2 = (EuclidGeom.segLen C D) ^ 2 := by
          try rw [GeoLib.Builtins.segLen_comm D B] at v3
          try rw [GeoLib.Builtins.segLen_comm D B] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm D B] at h_sq_1
          try rw [GeoLib.Builtins.segLen_comm D B] at h_sq_2
          try rw [GeoLib.Builtins.segLen_comm D B]
          try rw [GeoLib.Builtins.segLen_comm D C] at v3
          try rw [GeoLib.Builtins.segLen_comm D C] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm D C] at h_sq_1
          try rw [GeoLib.Builtins.segLen_comm D C] at h_sq_2
          try rw [GeoLib.Builtins.segLen_comm D C]
          linear_combination (1 : ℝ) * v3 + (1 : ℝ) * h_sq_0 + (-1 : ℝ) * h_sq_1 + (1 : ℝ) * h_sq_2
        unfold GeoLib.cong
        exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg B D) (GeoLib.Builtins.segLen_nonneg C D) h_sq_goal
      have v6 : ((EuclidGeom.segLen B C) = (0 : ℝ)) := by
        unfold GeoLib.cong at v4 v5
        try rw [GeoLib.Builtins.segLen_comm D B] at v0
        try rw [GeoLib.Builtins.segLen_comm D B] at v4
        try rw [GeoLib.Builtins.segLen_comm D B] at v5
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination (1 : ℝ) * v0 + (1 : ℝ) * v4 + (-1 : ℝ) * v5
      exact False.elim (GeoLib.Builtins.gt_eq_false (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h2)) v6)
    · have w1 : ((EuclidGeom.angMeasure A D B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 A D B C (Ne.symm (GeoLib.Builtins.between_ne_12 c3)) (GeoLib.Builtins.perp_line_comm_left h4) (GeoLib.Builtins.coll_swap_23 h3))
      have w2 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D B) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A B D w1)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination h_raw
      have w3 : ((EuclidGeom.angMeasure A D C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 A D C B (GeoLib.Builtins.between_ne_23 c3) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left h4)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h3)))
      have w4 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D C) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A C D w3)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have w5 : (GeoLib.cong B D C D) := by
        have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A B = EuclidGeom.segLen A C from h1)
        have h_sq_goal : (EuclidGeom.segLen B D) ^ 2 = (EuclidGeom.segLen C D) ^ 2 := by
          try rw [GeoLib.Builtins.segLen_comm D B] at w2
          try rw [GeoLib.Builtins.segLen_comm D B] at w4
          try rw [GeoLib.Builtins.segLen_comm D B] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm D B]
          try rw [GeoLib.Builtins.segLen_comm D C] at w2
          try rw [GeoLib.Builtins.segLen_comm D C] at w4
          try rw [GeoLib.Builtins.segLen_comm D C] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm D C]
          linear_combination (-1 : ℝ) * w2 + (1 : ℝ) * w4 + (1 : ℝ) * h_sq_0
        unfold GeoLib.cong
        exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg B D) (GeoLib.Builtins.segLen_nonneg C D) h_sq_goal
      have w6 : (GeoLib.midp D B C) := (proof_midpoint_judgment_coll D B C (GeoLib.Builtins.coll_swap_23 h3) w5 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h2)))
      exact w6
    · have x1 : (GeoLib.cong A C A D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Statements.length_same_point_extend C D A c4)))
      have x2 : ((EuclidGeom.angMeasure A D B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 A D B C (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm c4) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h2))) (GeoLib.Builtins.perp_line_comm_left h4) (GeoLib.Builtins.coll_swap_23 h3))
      have x3 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D B) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A B D x2)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination h_raw
      have x4 : (GeoLib.cong B C B D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Statements.length_same_point_extend C D B c4)))
      have x0 : ((EuclidGeom.segLen D C) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length D C (Eq.symm c4))
      have x5 : (GeoLib.cong B D C D) := by
        have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq x0
        have h_sq_1 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A C = EuclidGeom.segLen A D from x1)
        have h_sq_2 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A B = EuclidGeom.segLen A C from h1)
        have h_sq_goal : (EuclidGeom.segLen B D) ^ 2 = (EuclidGeom.segLen C D) ^ 2 := by
          try rw [GeoLib.Builtins.segLen_comm D B] at x3
          try rw [GeoLib.Builtins.segLen_comm D B] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm D B] at h_sq_1
          try rw [GeoLib.Builtins.segLen_comm D B] at h_sq_2
          try rw [GeoLib.Builtins.segLen_comm D B]
          try rw [GeoLib.Builtins.segLen_comm D C] at x3
          try rw [GeoLib.Builtins.segLen_comm D C] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm D C] at h_sq_1
          try rw [GeoLib.Builtins.segLen_comm D C] at h_sq_2
          try rw [GeoLib.Builtins.segLen_comm D C]
          linear_combination (-1 : ℝ) * x3 + (-1 : ℝ) * h_sq_0 + (1 : ℝ) * h_sq_1 + (1 : ℝ) * h_sq_2
        unfold GeoLib.cong
        exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg B D) (GeoLib.Builtins.segLen_nonneg C D) h_sq_goal
      have x6 : ((EuclidGeom.segLen B C) = (0 : ℝ)) := by
        unfold GeoLib.cong at x4 x5
        try rw [GeoLib.Builtins.segLen_comm D C] at x0
        try rw [GeoLib.Builtins.segLen_comm D C] at x4
        try rw [GeoLib.Builtins.segLen_comm D C] at x5
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination (1 : ℝ) * x0 + (1 : ℝ) * x4 + (1 : ℝ) * x5
      exact False.elim (GeoLib.Builtins.gt_eq_false (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h2)) x6)
    · have y1 : ((EuclidGeom.angMeasure A D B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 A D B C (Ne.symm (GeoLib.Builtins.between_ne_13 c5)) (GeoLib.Builtins.perp_line_comm_left h4) (GeoLib.Builtins.coll_swap_23 h3))
      have y2 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D B) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A B D y1)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination h_raw
      have y3 : ((EuclidGeom.angMeasure A D C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 A D C B (Ne.symm (GeoLib.Builtins.between_ne_23 c5)) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left h4)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h3)))
      have y4 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D C) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A C D y3)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have y5 : (GeoLib.cong B D C D) := by
        have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A B = EuclidGeom.segLen A C from h1)
        have h_sq_goal : (EuclidGeom.segLen B D) ^ 2 = (EuclidGeom.segLen C D) ^ 2 := by
          try rw [GeoLib.Builtins.segLen_comm D B] at y2
          try rw [GeoLib.Builtins.segLen_comm D B] at y4
          try rw [GeoLib.Builtins.segLen_comm D B] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm D B]
          try rw [GeoLib.Builtins.segLen_comm D C] at y2
          try rw [GeoLib.Builtins.segLen_comm D C] at y4
          try rw [GeoLib.Builtins.segLen_comm D C] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm D C]
          linear_combination (-1 : ℝ) * y2 + (1 : ℝ) * y4 + (1 : ℝ) * h_sq_0
        unfold GeoLib.cong
        exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg B D) (GeoLib.Builtins.segLen_nonneg C D) h_sq_goal
      have y6 : (((EuclidGeom.segLen B C) + (EuclidGeom.segLen C D)) = (EuclidGeom.segLen B D)) := (GeoLib.Statements.segment_sum_split B C D (GeoLib.Builtins.between_to_inclusive c5))
      have y7 : ((EuclidGeom.segLen B C) = (0 : ℝ)) := by
        unfold GeoLib.cong at y5
        linear_combination (1 : ℝ) * y5 + (1 : ℝ) * y6
      exact False.elim (GeoLib.Builtins.gt_eq_false (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h2)) y7)

theorem proof_chord_perpendicular_bisects_offcenter {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O : Pt) (W : EuclidGeom.Circle Pt) (D : Pt) (F : Pt) (X : Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle D W))
    (h3 : (GeoLib.onCircle F W))
    (h4 : (GeoLib.ncoll O D F))
    (h5 : (GeoLib.coll D X F))
    (h6 : (GeoLib.perp (EuclidGeom.lineOf O X) (EuclidGeom.lineOf D F)))
    (h7 : (GeoLib.gt (EuclidGeom.segLen D F) (0 : ℝ)))
    : (GeoLib.midp X D F) := by
    have s1 : (GeoLib.cong D O F O) := (GeoLib.Statements.circle_radius_cong D F O W h2 h3 h1)
    have s2 : (GeoLib.midp X D F) := (proof_isosceles_altitude_bisects_base O D F X (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs s1)) h4 (GeoLib.Builtins.coll_swap_23 h5) h6)
    exact s2

theorem proof_diameter_perpendicular_chord_bisects_chord {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (O : Pt) (W : EuclidGeom.Circle Pt) (A : Pt) (B : Pt) (L : EuclidGeom.Line Pt) (H : Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle B W))
    (h4 : (¬ (GeoLib.same_point A B)))
    (h5 : (GeoLib.onLine O L))
    (h6 : (GeoLib.perp L (EuclidGeom.lineOf A B)))
    (h7 : (GeoLib.coll A H B))
    (h8 : (GeoLib.onLine H L))
    : (GeoLib.midp H A B) := by
    let M : EuclidGeom.Line Pt := EuclidGeom.lineOf A B
    have h_M_1 : GeoLib.onLine A M := GeoLib.Builtins.onLine_lineOf_left h4
    have h_M_2 : GeoLib.onLine B M := GeoLib.Builtins.onLine_lineOf_right h4
    have s1 : (GeoLib.cong A O B O) := (GeoLib.Statements.circle_radius_cong A B O W h2 h3 h1)
    have s1a : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A B h4)
    by_cases h_em : (GeoLib.coll A B O)
    · have c1 := h_em
      have s2 : (GeoLib.midp O A B) := (proof_circle_center_chord_midpoint O W A B h1 h2 h3 (GeoLib.Builtins.coll_swap_23 c1) (GeoLib.Builtins.ne_gt_segLen_zero h4))
      have s3 : (GeoLib.onLine O M) := (GeoLib.Statements.line_membership_from_collinear M A B O h_M_1 h_M_2 c1 h4)
      have s3a : (GeoLib.onLine H M) := (GeoLib.Statements.line_membership_from_collinear M A B H h_M_1 h_M_2 (GeoLib.Builtins.coll_swap_23 h7) h4)
      have s4 : (GeoLib.same_point H O) := (GeoLib.Statements.perpendicular_lines_intersection_unique L M H O h6 h8 s3a h5 s3)
      have s5 : (GeoLib.midp H A B) := by
        have h_sub := s2
        have h_eq_ := s4
        unfold GeoLib.same_point at h_eq_
        first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
      exact s5
    · have c2 := h_em
      have s6 : (GeoLib.perp M (EuclidGeom.lineOf H O)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_line_segment L M H O (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 c2))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h7))))) h8 h5 h6))
      have s7 : (GeoLib.midp H A B) := (proof_isosceles_altitude_bisects_base O A B H (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs s1)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 c2)) (GeoLib.Builtins.coll_swap_23 h7) (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm s6)))
      exact s7

theorem proof_isosceles_altitude_bisects_apex {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.cong A B A C))
    (h2 : (GeoLib.ncoll A B C))
    (h3 : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf B C)))
    : (GeoLib.eqangle B A D C A D) := by
    obtain ⟨H, h_H_1, h_H_2⟩ := GeoLib.Builtins.exists_foot A B C h2
    have s1 : (GeoLib.midp H B C) := (proof_isosceles_altitude_bisects_base A B C H h1 h2 h_H_1 h_H_2)
    have s2 : (GeoLib.eqangle B A H C A H) := (proof_isosceles_median_bisects_apex A B C H (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 h2) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h_H_1))) h1 h2 s1)
    have s3 : (GeoLib.coll A D H) := (GeoLib.Statements.perpendicular_unique A D H (EuclidGeom.lineOf B C) h3 h_H_2)
    have s4 : (GeoLib.eqangle B A D C A D) := by
      have h_coll_eq_0 := GeoLib.Builtins.eqangle_coll_both_sides s2 s3 (GeoLib.Builtins.perp_line_ne_left h3) (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 h2) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h_H_1)))
      refine ⟨(Ne.symm (GeoLib.Builtins.ncoll_ne_12 h2)), (GeoLib.Builtins.perp_line_ne_left h3), (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h2)), (GeoLib.Builtins.perp_line_ne_left h3), ?_⟩
      have h_coll_eq_0 := GeoLib.Builtins.eqangle_eq h_coll_eq_0
      linear_combination (1 : ℝ) * h_coll_eq_0
    exact s4

theorem proof_law_of_cosines {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = ((((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen C A) ^ (2 : ℕ))) + (-((((GeoLib.cosDeg (EuclidGeom.angMeasure B C A)) * (EuclidGeom.segLen B C)) * (EuclidGeom.segLen C A)) * (2 : ℝ))))) := by
    let L : EuclidGeom.Line Pt := EuclidGeom.lineOf B C
    have h_L_1 : GeoLib.onLine B L := GeoLib.Builtins.onLine_lineOf_left (GeoLib.Builtins.ncoll_ne_23 h1)
    have h_L_2 : GeoLib.onLine C L := GeoLib.Builtins.onLine_lineOf_right (GeoLib.Builtins.ncoll_ne_23 h1)
    obtain ⟨D, h_D_1, h_D_2⟩ := GeoLib.Builtins.exists_foot_line A L (GeoLib.Builtins.validLine_of_onLine h_L_1) (GeoLib.Builtins.not_onLine_lineOf_of_ncoll h1)
    rcases GeoLib.Builtins.coll_five_positions (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1) (GeoLib.Builtins.ncoll_ne_23 h1) with c1 | c2 | c3 | c4 | c5
    · have a0 : ((EuclidGeom.angMeasure A D B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D B (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_1 (GeoLib.Builtins.between_ne_23 c1))
      have a1 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D B) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A B D a0)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination h_raw
      have a0b : ((EuclidGeom.angMeasure A D C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D C (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_2 (GeoLib.Builtins.between_ne_13 c1))
      have a2 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D C) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A C D a0b)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have a3 : (((EuclidGeom.segLen B C) + (EuclidGeom.segLen D B)) = (EuclidGeom.segLen D C)) := by
        have h_raw := (GeoLib.Statements.segment_sum_split C B D (GeoLib.Builtins.between_to_inclusive c1))
        try rw [GeoLib.Builtins.segLen_comm C B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm C B]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have a4 : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_line_segment L (EuclidGeom.lineOf A D) C D (GeoLib.Builtins.between_ne_13 c1) h_L_2 h_D_1 (GeoLib.Builtins.perp_symm h_D_2)))
      have a5 : (((GeoLib.cosDeg (EuclidGeom.angMeasure D C A)) * (EuclidGeom.segLen C A)) = (EuclidGeom.segLen C D)) := (GeoLib.Statements.trig_right_triangle_def_c1 C D A (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h1)) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm a4)))
      have a6 : (GeoLib.eqangle A C B A C D) := by
        have h_ray_0 := GeoLib.Builtins.ang_ray_between_left A c1
        refine ⟨(GeoLib.Builtins.ncoll_ne_13 h1), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)), (GeoLib.Builtins.ncoll_ne_13 h1), (GeoLib.Builtins.between_ne_13 c1), ?_⟩
        linear_combination (1 : ℝ) * h_ray_0
      have a7 : ((GeoLib.cosDeg (EuclidGeom.angMeasure D C A)) = (GeoLib.cosDeg (EuclidGeom.angMeasure B C A))) := ((GeoLib.Statements.trig_eqangle_def D C A B C A (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_symm a6))))).2
      have a8 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = ((((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen C A) ^ (2 : ℕ))) + (-((((GeoLib.cosDeg (EuclidGeom.angMeasure B C A)) * (EuclidGeom.segLen B C)) * (EuclidGeom.segLen C A)) * (2 : ℝ))))) := by
        have h_sub_eq_ := a3
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        try rw [← h_sub_eq_]
        have h_sc_0 := a1
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        try rw [← h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        have h_sc_1 := a2
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_1
        try rw [← h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_1
        have h_sc_2 := a5
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_2
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_2
        try rw [← h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_2
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_2
        have h_sc_3 := a7
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sc_3
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_3
        try rw [← h_sub_eq_] at h_sc_3
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sc_3
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_3
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        linear_combination ((1 : ℝ)) * h_sc_0 + ((-1 : ℝ)) * h_sc_1 + ((2 * (EuclidGeom.segLen B C))) * h_sc_2 + ((-2 * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen A C)))) * h_sc_3
      exact a8
    · have b1 : (GeoLib.cong A B A D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Statements.length_same_point_extend B D A c2)))
      have b0 : (¬ (GeoLib.same_point B C)) := ((GeoLib.Statements.ncoll_distinct B C A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)))).1
      have b0b : ((EuclidGeom.angMeasure A D C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D C (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_2 (Ne.symm (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm c2) (GeoLib.Builtins.ncoll_ne_23 h1))))
      have b2 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D C) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A C D b0b)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have b3 : ((EuclidGeom.segLen D B) = (0 : ℝ)) := (GeoLib.Statements.same_point_zero_length D B (Eq.symm c2))
      have b3b : (GeoLib.cong B C C D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.length_same_point_extend B D C c2))
      have b4 : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_line_segment L (EuclidGeom.lineOf A D) C D (Ne.symm (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm c2) (GeoLib.Builtins.ncoll_ne_23 h1))) h_L_2 h_D_1 (GeoLib.Builtins.perp_symm h_D_2)))
      have b5 : (((GeoLib.cosDeg (EuclidGeom.angMeasure D C A)) * (EuclidGeom.segLen C A)) = (EuclidGeom.segLen C D)) := (GeoLib.Statements.trig_right_triangle_def_c1 C D A (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h1)) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm b4)))
      have b6 : (GeoLib.eqangle A C B A C D) := (GeoLib.Statements.angle_same_point_extend B D C A (GeoLib.Builtins.ncoll_ne_13 h1) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)) (Ne.symm (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm c2) (GeoLib.Builtins.ncoll_ne_23 h1))) c2)
      have b7 : ((GeoLib.cosDeg (EuclidGeom.angMeasure D C A)) = (GeoLib.cosDeg (EuclidGeom.angMeasure B C A))) := ((GeoLib.Statements.trig_eqangle_def D C A B C A (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_symm b6))))).2
      have b8 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = ((((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen C A) ^ (2 : ℕ))) + (-((((GeoLib.cosDeg (EuclidGeom.angMeasure B C A)) * (EuclidGeom.segLen B C)) * (EuclidGeom.segLen C A)) * (2 : ℝ))))) := by
        have h_sub_eq_ := b1
        unfold GeoLib.cong at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        try rw [h_sub_eq_]
        have h_sc_0 := b2
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_0
        have h_sc_1 := b3b
        unfold GeoLib.cong at h_sc_1
        try rw [h_sub_eq_] at h_sc_1
        have h_sc_2 := b5
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_2
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_2
        try rw [h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_2
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_2
        have h_sc_3 := b7
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sc_3
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_3
        try rw [h_sub_eq_] at h_sc_3
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sc_3
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_3
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        linear_combination ((-1 : ℝ)) * h_sc_0 + ((-(EuclidGeom.segLen B C)) + (EuclidGeom.segLen C D)) * h_sc_1 + ((2 * (EuclidGeom.segLen B C))) * h_sc_2 + ((-2 * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen A C)))) * h_sc_3
      exact b8
    · have d0 : ((EuclidGeom.angMeasure A D B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D B (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_1 (GeoLib.Builtins.between_ne_12 c3))
      have d1 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D B) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A B D d0)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination h_raw
      have d0b : ((EuclidGeom.angMeasure A D C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D C (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_2 (Ne.symm (GeoLib.Builtins.between_ne_23 c3)))
      have d2 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D C) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A C D d0b)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have d3 : (((EuclidGeom.segLen B D) + (EuclidGeom.segLen D C)) = (EuclidGeom.segLen B C)) := (GeoLib.Statements.segment_sum_split B D C (GeoLib.Builtins.between_to_inclusive c3))
      have d4 : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_line_segment L (EuclidGeom.lineOf A D) C D (Ne.symm (GeoLib.Builtins.between_ne_23 c3)) h_L_2 h_D_1 (GeoLib.Builtins.perp_symm h_D_2)))
      have d5 : (((GeoLib.cosDeg (EuclidGeom.angMeasure D C A)) * (EuclidGeom.segLen C A)) = (EuclidGeom.segLen C D)) := (GeoLib.Statements.trig_right_triangle_def_c1 C D A (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h1)) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm d4)))
      have d6 : (GeoLib.eqangle A C B A C D) := by
        have h_ray_0 := GeoLib.Builtins.ang_ray_between_right A c3
        refine ⟨(GeoLib.Builtins.ncoll_ne_13 h1), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)), (GeoLib.Builtins.ncoll_ne_13 h1), (Ne.symm (GeoLib.Builtins.between_ne_23 c3)), ?_⟩
        linear_combination (-1 : ℝ) * h_ray_0
      have d7 : ((GeoLib.cosDeg (EuclidGeom.angMeasure D C A)) = (GeoLib.cosDeg (EuclidGeom.angMeasure B C A))) := ((GeoLib.Statements.trig_eqangle_def D C A B C A (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_symm d6))))).2
      have d8 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = ((((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen C A) ^ (2 : ℕ))) + (-((((GeoLib.cosDeg (EuclidGeom.angMeasure B C A)) * (EuclidGeom.segLen B C)) * (EuclidGeom.segLen C A)) * (2 : ℝ))))) := by
        have h_sub_eq_ := d3
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        try rw [← h_sub_eq_]
        have h_sc_0 := d1
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        try rw [← h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        have h_sc_1 := d2
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_1
        try rw [← h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_1
        have h_sc_2 := d5
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_2
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_2
        try rw [← h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_2
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_2
        have h_sc_3 := d7
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sc_3
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_3
        try rw [← h_sub_eq_] at h_sc_3
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sc_3
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_3
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.segLen_comm D C]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        linear_combination ((1 : ℝ)) * h_sc_0 + ((-1 : ℝ)) * h_sc_1 + ((2 * (EuclidGeom.segLen B D)) + (2 * (EuclidGeom.segLen C D))) * h_sc_2 + ((-2 * ((EuclidGeom.segLen B D) * (EuclidGeom.segLen A C))) + (-2 * ((EuclidGeom.segLen C D) * (EuclidGeom.segLen A C)))) * h_sc_3
      exact d8
    · have e0 : (¬ (GeoLib.same_point B C)) := ((GeoLib.Statements.ncoll_distinct B C A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)))).1
      have e0b : ((EuclidGeom.angMeasure A D B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D B (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_1 (Ne.symm (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm c4) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)))))
      have e1 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D B) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A B D e0b)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination h_raw
      have e2 : (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_same_point_extend (EuclidGeom.lineOf B C) A D C (GeoLib.Builtins.ncoll_ne_13 h1) (Eq.symm c4) (GeoLib.Builtins.perp_symm h_D_2)))
      have e3 : ((GeoLib.cosDeg (EuclidGeom.angMeasure B C A)) = (0 : ℝ)) := ((GeoLib.Statements.trig_right_angle_def B C A (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm e2)))).1
      have e4 : (GeoLib.cong A C A D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Statements.length_same_point_extend C D A c4)))
      have e5 : (GeoLib.cong B C B D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Statements.length_same_point_extend C D B c4)))
      have e6 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = ((((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen C A) ^ (2 : ℕ))) + (-((((GeoLib.cosDeg (EuclidGeom.angMeasure B C A)) * (EuclidGeom.segLen B C)) * (EuclidGeom.segLen C A)) * (2 : ℝ))))) := by
        have h_sub_eq_ := e3
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        try rw [h_sub_eq_]
        have h_sc_0 := e1
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        have h_sc_1 := e4
        unfold GeoLib.cong at h_sc_1
        try rw [h_sub_eq_] at h_sc_1
        have h_sc_2 := e5
        unfold GeoLib.cong at h_sc_2
        try rw [h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm C A]
        linear_combination ((1 : ℝ)) * h_sc_0 + ((-(EuclidGeom.segLen A C)) + (-(EuclidGeom.segLen A D))) * h_sc_1 + ((-(EuclidGeom.segLen B C)) + (-(EuclidGeom.segLen B D))) * h_sc_2
      exact e6
    · have f0 : ((EuclidGeom.angMeasure A D B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D B (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_1 (GeoLib.Builtins.between_ne_13 c5))
      have f1 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D B) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A B D f0)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination h_raw
      have f0b : ((EuclidGeom.angMeasure A D C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line A D C (EuclidGeom.lineOf B C) (GeoLib.Builtins.perp_line_comm_left h_D_2) h_D_1 h_L_2 (GeoLib.Builtins.between_ne_23 c5))
      have f2 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D C) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem A C D f0b)
        try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D A]
        try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination h_raw
      have f3 : (((EuclidGeom.segLen B C) + (EuclidGeom.segLen C D)) = (EuclidGeom.segLen B D)) := (GeoLib.Statements.segment_sum_split B C D (GeoLib.Builtins.between_to_inclusive c5))
      have f4 : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_line_segment L (EuclidGeom.lineOf A D) C D (GeoLib.Builtins.between_ne_23 c5) h_L_2 h_D_1 (GeoLib.Builtins.perp_symm h_D_2)))
      have f5 : (((GeoLib.cosDeg (EuclidGeom.angMeasure D C A)) * (EuclidGeom.segLen C A)) = (EuclidGeom.segLen C D)) := (GeoLib.Statements.trig_right_triangle_def_c1 C D A (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h1)) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm f4)))
      have f6 : ((GeoLib.cosDeg (EuclidGeom.angMeasure A C B)) = (-(GeoLib.cosDeg (EuclidGeom.angMeasure A C D)))) := (GeoLib.Statements.trig_supplementary_def_c2 A C B D (GeoLib.Builtins.ncoll_ne_13 h1) c5)
      have f7 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = ((((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen C A) ^ (2 : ℕ))) + (-((((GeoLib.cosDeg (EuclidGeom.angMeasure B C A)) * (EuclidGeom.segLen B C)) * (EuclidGeom.segLen C A)) * (2 : ℝ))))) := by
        have h_sub_eq_ := f3
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        try rw [← h_sub_eq_]
        have h_sc_0 := f1
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        try rw [← h_sub_eq_] at h_sc_0
        have h_sc_1 := f2
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_1
        try rw [← h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_1
        have h_sc_2 := f5
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_2
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_2
        try rw [← h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_2
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_2
        have h_sc_3 := f6
        try rw [← h_sub_eq_] at h_sc_3
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        linear_combination ((1 : ℝ)) * h_sc_0 + ((-1 : ℝ)) * h_sc_1 + ((-2 * (EuclidGeom.segLen B C))) * h_sc_2 + ((2 * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen A C)))) * h_sc_3
      exact f7

theorem proof_apollonius_theorem {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (M : Pt)
    (h1 : (GeoLib.midp M B C))
    (h2 : (GeoLib.ncoll A B C))
    : ((((EuclidGeom.segLen A B) ^ (2 : ℕ)) + ((EuclidGeom.segLen A C) ^ (2 : ℕ))) = ((((EuclidGeom.segLen A M) ^ (2 : ℕ)) * (2 : ℝ)) + (((EuclidGeom.segLen B M) ^ (2 : ℕ)) * (2 : ℝ)))) := by
    have s1 : (¬ (GeoLib.same_point B C)) := ((GeoLib.Statements.ncoll_distinct B C A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h2)))).1
    have s2 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B C (GeoLib.Builtins.ncoll_ne_23 h2))
    have s3 : (GeoLib.between B M C) := (GeoLib.Statements.midpoint_between M B C h1 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h2)))
    have s4 : (GeoLib.cong B M C M) := ((GeoLib.Statements.midpoint_def M B C h1)).1
    have s4b : (GeoLib.coll B C M) := (GeoLib.Builtins.coll_swap_23 (((GeoLib.Statements.midpoint_def M B C h1)).2).1)
    have s4c : ((EuclidGeom.segLen B C) = ((EuclidGeom.segLen B M) * (2 : ℝ))) := (((GeoLib.Statements.midpoint_def M B C h1)).2).2
    have s5 : (GeoLib.gt (EuclidGeom.segLen B M) (0 : ℝ)) := by
      have h_diff : ((EuclidGeom.segLen B M) - (0 : ℝ)) = ((((1 : ℝ) / (2 : ℝ)) * ((EuclidGeom.segLen B C) - (0 : ℝ)))) := by
        linear_combination ((-1 : ℝ) / (2 : ℝ)) * s4c
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (mul_pos (by norm_num : (1 : ℝ) / (2 : ℝ) > 0) (GeoLib.Builtins.gt_sub_pos s2))
    have s6 : (GeoLib.gt (EuclidGeom.segLen C M) (0 : ℝ)) := by
      have h_diff : ((EuclidGeom.segLen C M) - (0 : ℝ)) = ((EuclidGeom.segLen B M) - (0 : ℝ)) := by
        unfold GeoLib.cong at s4
        linear_combination (-1 : ℝ) * s4
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos s5)
    have s7 : (GeoLib.ncoll A B M) := (proof_collinear_point_off_line B M A A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left h2 s3))) (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h2)))
    have s8 : (GeoLib.ncoll A C M) := (proof_collinear_point_off_line C M A A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_23 h2) (GeoLib.Builtins.between_symm s3)))) (GeoLib.Builtins.coll_refl_13 A C) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 h2)))
    have s9 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = ((((EuclidGeom.segLen B M) ^ (2 : ℕ)) + ((EuclidGeom.segLen M A) ^ (2 : ℕ))) + (-((((GeoLib.cosDeg (EuclidGeom.angMeasure B M A)) * (EuclidGeom.segLen B M)) * (EuclidGeom.segLen M A)) * (2 : ℝ))))) := (proof_law_of_cosines A B M s7)
    have s10 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = ((((EuclidGeom.segLen C M) ^ (2 : ℕ)) + ((EuclidGeom.segLen M A) ^ (2 : ℕ))) + (-((((GeoLib.cosDeg (EuclidGeom.angMeasure C M A)) * (EuclidGeom.segLen C M)) * (EuclidGeom.segLen M A)) * (2 : ℝ))))) := (proof_law_of_cosines A C M s8)
    have s11 : ((GeoLib.cosDeg (EuclidGeom.angMeasure A M B)) = (-(GeoLib.cosDeg (EuclidGeom.angMeasure A M C)))) := (GeoLib.Statements.trig_supplementary_def_c2 A M B C (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 h2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h1))))) s3)
    have s12 : ((((EuclidGeom.segLen A B) ^ (2 : ℕ)) + ((EuclidGeom.segLen A C) ^ (2 : ℕ))) = ((((EuclidGeom.segLen A M) ^ (2 : ℕ)) * (2 : ℝ)) + (((EuclidGeom.segLen B M) ^ (2 : ℕ)) * (2 : ℝ)))) := by
      have h_sub_eq_ := s11
      try rw [h_sub_eq_]
      have h_sc_0 := s9
      try rw [GeoLib.Builtins.segLen_comm M A] at h_sc_0
      try rw [GeoLib.Builtins.angMeasure_comm B M A] at h_sc_0
      try rw [h_sub_eq_] at h_sc_0
      try rw [GeoLib.Builtins.segLen_comm M A] at h_sc_0
      have h_sc_1 := s10
      try rw [GeoLib.Builtins.segLen_comm M A] at h_sc_1
      try rw [GeoLib.Builtins.angMeasure_comm C M A] at h_sc_1
      try rw [h_sub_eq_] at h_sc_1
      try rw [GeoLib.Builtins.segLen_comm M A] at h_sc_1
      try rw [GeoLib.Builtins.angMeasure_comm C M A] at h_sc_1
      have h_sc_2 := s4
      unfold GeoLib.cong at h_sc_2
      try rw [h_sub_eq_] at h_sc_2
      linear_combination ((1 : ℝ)) * h_sc_0 + ((1 : ℝ)) * h_sc_1 + ((-(EuclidGeom.segLen B M)) + (-(EuclidGeom.segLen C M)) + (2 * ((EuclidGeom.segLen A M) * (GeoLib.cosDeg (EuclidGeom.angMeasure A M C))))) * h_sc_2
    exact s12

theorem proof_orthocenter_concurrency {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (H : Pt)
    (hwfd1 : (C ≠ H))
    (h3 : (GeoLib.ncoll A B C))
    (h4 : (GeoLib.perp (EuclidGeom.lineOf A H) (EuclidGeom.lineOf B C)))
    (h5 : (GeoLib.perp (EuclidGeom.lineOf B H) (EuclidGeom.lineOf A C)))
    (h6 : (¬ (GeoLib.same_point A H)))
    (h7 : (¬ (GeoLib.same_point B H)))
    : (GeoLib.perp (EuclidGeom.lineOf C H) (EuclidGeom.lineOf A B)) := by
    obtain ⟨Ma, h_Ma⟩ := GeoLib.Builtins.exists_midpoint B C
    obtain ⟨Mb, h_Mb⟩ := GeoLib.Builtins.exists_midpoint C A
    obtain ⟨Mc, h_Mc⟩ := GeoLib.Builtins.exists_midpoint A B
    obtain ⟨P, h_P⟩ := GeoLib.Builtins.exists_reflect_point A Ma
    obtain ⟨Q, h_Q⟩ := GeoLib.Builtins.exists_reflect_point B Mb
    obtain ⟨R, h_R⟩ := GeoLib.Builtins.exists_reflect_point C Mc
    have k1 : (GeoLib.parallelogram A B P C) := (proof_parallelogram_judgment_diagonal_bisect A B P C Ma h_P h_Ma (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left h3 (GeoLib.Builtins.midp_between_of_ne h_Ma (GeoLib.Builtins.ncoll_ne_23 h3)))) (GeoLib.Builtins.midp_coll h_P) (GeoLib.Builtins.midp_ne_of_ne_left h_P (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left h3 (GeoLib.Builtins.midp_between_of_ne h_Ma (GeoLib.Builtins.ncoll_ne_23 h3)))))))))
    have k2 : (GeoLib.parallelogram A B C Q) := (proof_parallelogram_judgment_diagonal_bisect A B C Q Mb (GeoLib.Builtins.midp_symm h_Mb) h_Q h3)
    have k3 : (GeoLib.parallelogram A C B R) := (proof_parallelogram_judgment_diagonal_bisect A C B R Mc h_Mc h_R (GeoLib.Builtins.ncoll_swap_23 h3))
    have e1 : (GeoLib.cong A B C P) := (GeoLib.Builtins.cong_swap_rhs ((proof_parallelogram_property_opposite_cong A B P C k1)).1)
    have e2 : (GeoLib.cong A C B P) := (GeoLib.Builtins.cong_swap_rhs ((proof_parallelogram_property_opposite_cong A C P B (GeoLib.Builtins.parallelogram_rev k1))).1)
    have e3 : (GeoLib.cong A Q B C) := (GeoLib.Builtins.cong_swap_rhs ((proof_parallelogram_property_opposite_cong A Q C B (GeoLib.Builtins.parallelogram_rev k2))).1)
    have e4 : (GeoLib.cong A B C Q) := ((proof_parallelogram_property_opposite_cong A B C Q k2)).1
    have e5 : (GeoLib.cong A C B R) := ((proof_parallelogram_property_opposite_cong A C B R k3)).1
    have e6 : (GeoLib.cong A R B C) := ((proof_parallelogram_property_opposite_cong A R B C (GeoLib.Builtins.parallelogram_rev k3))).1
    have f1 : (GeoLib.para_strict (EuclidGeom.lineOf A Q) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Statements.parallelogram_def_c1 A Q C B (GeoLib.Builtins.quad_ne_12_parallelogram (GeoLib.Builtins.parallelogram_rev k2)) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h3)) (GeoLib.Builtins.parallelogram_rev k2)))
    have f2 : (GeoLib.para_strict (EuclidGeom.lineOf A R) (EuclidGeom.lineOf B C)) := (GeoLib.Statements.parallelogram_def_c1 A R B C (GeoLib.Builtins.quad_ne_12_parallelogram (GeoLib.Builtins.parallelogram_rev k3)) (GeoLib.Builtins.ncoll_ne_23 h3) (GeoLib.Builtins.parallelogram_rev k3))
    have f3 : (GeoLib.para_strict (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B P)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Statements.parallelogram_def_c1 A C P B (GeoLib.Builtins.ncoll_ne_13 h3) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 k1))) (GeoLib.Builtins.parallelogram_rev k1)))
    have f4 : (GeoLib.para_strict (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B R)) := (GeoLib.Statements.parallelogram_def_c1 A C B R (GeoLib.Builtins.ncoll_ne_13 h3) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle k3))) k3)
    have f5 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C P)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Statements.parallelogram_def_c1 A B P C (GeoLib.Builtins.ncoll_ne_12 h3) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle k1))) k1))
    have f6 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C Q)) := (GeoLib.Statements.parallelogram_def_c1 A B C Q (GeoLib.Builtins.ncoll_ne_12 h3) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle k2))) k2)
    have q1 : (GeoLib.coll A Q R) := (GeoLib.Statements.parallel_unique A Q R (EuclidGeom.lineOf B C) f1 f2)
    have q2 : (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf Q R)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Statements.para_line_extend B C Q A R (GeoLib.Builtins.ne_of_para_strict_coll_intersect f6 (GeoLib.Builtins.midp_coll h_Mc) (GeoLib.Builtins.midp_coll h_R)) (GeoLib.Builtins.para_strict_symm f1) (GeoLib.Builtins.coll_swap_12 q1)))
    have q3 : (GeoLib.perp (EuclidGeom.lineOf A H) (EuclidGeom.lineOf Q R)) := (GeoLib.Statements.perp_parallel_transfer B C Q R A H (GeoLib.Builtins.para_strict_to_general q2) h4)
    have r1 : (GeoLib.coll B P R) := (GeoLib.Statements.parallel_unique B P R (EuclidGeom.lineOf A C) (GeoLib.Builtins.para_strict_symm f3) (GeoLib.Builtins.para_strict_symm f4))
    have r2 : (GeoLib.para_strict (EuclidGeom.lineOf A C) (EuclidGeom.lineOf P R)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Statements.para_line_extend A C P B R (GeoLib.Builtins.ne_of_para_strict_coll_intersect f5 (GeoLib.Builtins.midp_coll h_Mc) (GeoLib.Builtins.midp_coll h_R)) f3 (GeoLib.Builtins.coll_swap_12 r1)))
    have r3 : (GeoLib.perp (EuclidGeom.lineOf B H) (EuclidGeom.lineOf P R)) := (GeoLib.Statements.perp_parallel_transfer A C P R B H (GeoLib.Builtins.para_strict_to_general r2) h5)
    have h1 : (GeoLib.coll C P Q) := (GeoLib.Statements.parallel_unique C P Q (EuclidGeom.lineOf A B) (GeoLib.Builtins.para_strict_symm f5) (GeoLib.Builtins.para_strict_symm f6))
    have h2 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf P Q)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Statements.para_line_extend A B P C Q (GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear Q R B C (GeoLib.Builtins.para_strict_symm q2)).1) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 r1)))) f5 (GeoLib.Builtins.coll_swap_12 h1)))
    have y1 : (GeoLib.cong C P C Q) := by
      unfold GeoLib.cong at ⊢ e1 e4
      linear_combination (-1 : ℝ) * e1 + (1 : ℝ) * e4
    have m1 : (GeoLib.gt (EuclidGeom.segLen C H) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length C H hwfd1)
    by_cases h_em : (GeoLib.same_point P Q)
    · have c1 := h_em
      have u1 : (GeoLib.coll A Ma Q) := (GeoLib.Statements.coll_same_point_extend A Ma Q P (GeoLib.Builtins.midp_coll h_P) (Eq.symm c1))
      have u2 : (GeoLib.para_strict (EuclidGeom.lineOf A Ma) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm (GeoLib.Statements.para_line_extend B C A Q Ma (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 h3) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_Ma)))))) (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_symm f1)) (GeoLib.Builtins.coll_swap_23 u1))))
      have u3 : (GeoLib.ncoll B C Ma) := ((GeoLib.Statements.para_strict_noncollinear B C Ma A (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_symm u2)))).1
      have u4 : (GeoLib.coll B C Ma) := (GeoLib.Builtins.coll_swap_23 (((GeoLib.Statements.midpoint_def Ma B C h_Ma)).2).1)
      exact False.elim (((GeoLib.Statements.para_strict_noncollinear B C A Ma (GeoLib.Builtins.para_strict_symm u2)).2) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h_Ma)))
    · have c2 := h_em
      have c2a1 : ((EuclidGeom.angMeasure H A Q) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 H A Q R (GeoLib.Builtins.quad_ne_12_parallelogram (GeoLib.Builtins.parallelogram_rev k2)) q3 (GeoLib.Builtins.coll_swap_12 q1))
      have c2a2 : ((EuclidGeom.angMeasure H A R) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 H A R Q (GeoLib.Builtins.quad_ne_12_parallelogram (GeoLib.Builtins.parallelogram_rev k3)) (GeoLib.Builtins.perp_line_comm_right q3) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 q1)))
      have c2a3 : (((EuclidGeom.segLen H Q) ^ (2 : ℕ)) = (((EuclidGeom.segLen A H) ^ (2 : ℕ)) + ((EuclidGeom.segLen Q A) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem H Q A c2a1)
        try rw [GeoLib.Builtins.segLen_comm Q A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm Q A]
        linear_combination h_raw
      have c2a4 : (((EuclidGeom.segLen H R) ^ (2 : ℕ)) = (((EuclidGeom.segLen A H) ^ (2 : ℕ)) + ((EuclidGeom.segLen R A) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem H R A c2a2)
        try rw [GeoLib.Builtins.segLen_comm R A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm R A]
        linear_combination h_raw
      have c2a5 : (GeoLib.cong H Q H R) := by
        have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A Q = EuclidGeom.segLen B C from e3)
        have h_sq_1 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A R = EuclidGeom.segLen B C from e6)
        have h_sq_goal : (EuclidGeom.segLen H Q) ^ 2 = (EuclidGeom.segLen H R) ^ 2 := by
          try rw [GeoLib.Builtins.segLen_comm Q A] at c2a3
          try rw [GeoLib.Builtins.segLen_comm Q A] at c2a4
          try rw [GeoLib.Builtins.segLen_comm Q A] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm Q A] at h_sq_1
          try rw [GeoLib.Builtins.segLen_comm Q A]
          try rw [GeoLib.Builtins.segLen_comm R A] at c2a3
          try rw [GeoLib.Builtins.segLen_comm R A] at c2a4
          try rw [GeoLib.Builtins.segLen_comm R A] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm R A] at h_sq_1
          try rw [GeoLib.Builtins.segLen_comm R A]
          linear_combination (1 : ℝ) * c2a3 + (-1 : ℝ) * c2a4 + (1 : ℝ) * h_sq_0 + (-1 : ℝ) * h_sq_1
        unfold GeoLib.cong
        exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg H Q) (GeoLib.Builtins.segLen_nonneg H R) h_sq_goal
      have c2b1 : ((EuclidGeom.angMeasure H B R) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 H B R P (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle k3))) (GeoLib.Builtins.perp_line_comm_right r3) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 r1)))
      have c2b2 : ((EuclidGeom.angMeasure H B P) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 H B P R (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 k1)) r3 (GeoLib.Builtins.coll_swap_12 r1))
      have c2b3 : (((EuclidGeom.segLen H R) ^ (2 : ℕ)) = (((EuclidGeom.segLen B H) ^ (2 : ℕ)) + ((EuclidGeom.segLen R B) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem H R B c2b1)
        try rw [GeoLib.Builtins.segLen_comm R B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm R B]
        linear_combination h_raw
      have c2b4 : (((EuclidGeom.segLen H P) ^ (2 : ℕ)) = (((EuclidGeom.segLen B H) ^ (2 : ℕ)) + ((EuclidGeom.segLen P B) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem H P B c2b2)
        try rw [GeoLib.Builtins.segLen_comm P B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm P B]
        linear_combination h_raw
      have c2b5 : (GeoLib.cong H P H R) := by
        have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A C = EuclidGeom.segLen B R from e5)
        have h_sq_1 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A C = EuclidGeom.segLen B P from e2)
        have h_sq_goal : (EuclidGeom.segLen H P) ^ 2 = (EuclidGeom.segLen H R) ^ 2 := by
          try rw [GeoLib.Builtins.segLen_comm P B] at c2b3
          try rw [GeoLib.Builtins.segLen_comm P B] at c2b4
          try rw [GeoLib.Builtins.segLen_comm P B] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm P B] at h_sq_1
          try rw [GeoLib.Builtins.segLen_comm P B]
          try rw [GeoLib.Builtins.segLen_comm R B] at c2b3
          try rw [GeoLib.Builtins.segLen_comm R B] at c2b4
          try rw [GeoLib.Builtins.segLen_comm R B] at h_sq_0
          try rw [GeoLib.Builtins.segLen_comm R B] at h_sq_1
          try rw [GeoLib.Builtins.segLen_comm R B]
          linear_combination (-1 : ℝ) * c2b3 + (1 : ℝ) * c2b4 + (1 : ℝ) * h_sq_0 + (-1 : ℝ) * h_sq_1
        unfold GeoLib.cong
        exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg H P) (GeoLib.Builtins.segLen_nonneg H R) h_sq_goal
      have c2x : (GeoLib.cong H P H Q) := by
        unfold GeoLib.cong at ⊢ c2a5 c2b5
        linear_combination (-1 : ℝ) * c2a5 + (1 : ℝ) * c2b5
      have c2y : (GeoLib.gt (EuclidGeom.segLen P Q) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length P Q (Ne.symm (GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear Q R B C (GeoLib.Builtins.para_strict_symm q2)).1) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 r1))))))
      have c2z : (GeoLib.perp (EuclidGeom.lineOf C H) (EuclidGeom.lineOf P Q)) := (proof_equidistant_pair_perp C H P Q y1 (GeoLib.Builtins.cong_swap_lhs c2x) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne ((GeoLib.Statements.para_strict_noncollinear Q R B C (GeoLib.Builtins.para_strict_symm q2)).1) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 r1)))))) (GeoLib.Builtins.ne_gt_segLen_zero hwfd1))
      have c2w : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C H)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_parallel_transfer P Q A B C H (GeoLib.Builtins.para_strict_to_general (GeoLib.Builtins.para_strict_symm h2)) c2z))
      exact (GeoLib.Builtins.perp_symm c2w)

theorem proof_parallelogram_law {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.parallelogram A B C D))
    : ((((((EuclidGeom.segLen A B) ^ (2 : ℕ)) + ((EuclidGeom.segLen B C) ^ (2 : ℕ))) + ((EuclidGeom.segLen C D) ^ (2 : ℕ))) + ((EuclidGeom.segLen D A) ^ (2 : ℕ))) = (((EuclidGeom.segLen A C) ^ (2 : ℕ)) + ((EuclidGeom.segLen B D) ^ (2 : ℕ)))) := by
    have q1 : (¬ (GeoLib.sameSide B D (EuclidGeom.lineOf A C))) := (GeoLib.Statements.parallelogram_diagonal_opposite_side A B C D (GeoLib.Builtins.quad_ne_13_parallelogram h1) h1)
    have q2 : (¬ (GeoLib.para_strict (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B D))) := (proof_opposite_sides_not_parallel B D A C (GeoLib.Builtins.quad_ne_13_parallelogram (GeoLib.Builtins.parallelogram_cycle h1)) (GeoLib.Builtins.quad_ne_13_parallelogram h1) q1)
    obtain ⟨M, h_M_1, h_M_2⟩ := GeoLib.Builtins.exists_intersection_lines (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B D) (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.quad_ne_13_parallelogram h1)) (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.quad_ne_13_parallelogram (GeoLib.Builtins.parallelogram_cycle h1))) (GeoLib.Builtins.not_para_of_not_para_strict_ncoll q2 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1)))
    have s1 : (GeoLib.midp M A C) := ((proof_parallelogram_property_diagonal_bisect A B C D M h1 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_M_1)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_M_2)))).1
    have s2 : (GeoLib.midp M B D) := ((proof_parallelogram_property_diagonal_bisect B A D C M (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle h1)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_M_2)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_M_1)))).1
    have s3 : ((((EuclidGeom.segLen B A) ^ (2 : ℕ)) + ((EuclidGeom.segLen B C) ^ (2 : ℕ))) = ((((EuclidGeom.segLen A M) ^ (2 : ℕ)) * (2 : ℝ)) + (((EuclidGeom.segLen B M) ^ (2 : ℕ)) * (2 : ℝ)))) := by
      have h_raw := (proof_apollonius_theorem B A C M s1 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 h1)))
      try rw [GeoLib.Builtins.segLen_comm B A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm B A]
      linear_combination h_raw
    have s4 : ((((EuclidGeom.segLen D A) ^ (2 : ℕ)) + ((EuclidGeom.segLen D C) ^ (2 : ℕ))) = ((((EuclidGeom.segLen A M) ^ (2 : ℕ)) * (2 : ℝ)) + (((EuclidGeom.segLen D M) ^ (2 : ℕ)) * (2 : ℝ)))) := by
      have h_raw := (proof_apollonius_theorem D A C M s1 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev h1))))
      try rw [GeoLib.Builtins.segLen_comm D A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm D A]
      try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
      try rw [GeoLib.Builtins.segLen_comm D C]
      linear_combination h_raw
    have s5 : ((EuclidGeom.segLen A C) = ((EuclidGeom.segLen A M) * (2 : ℝ))) := (((GeoLib.Statements.midpoint_def M A C s1)).2).2
    have s6 : ((EuclidGeom.segLen B D) = ((EuclidGeom.segLen B M) * (2 : ℝ))) := (((GeoLib.Statements.midpoint_def M B D s2)).2).2
    have s7 : (GeoLib.cong B M D M) := ((GeoLib.Statements.midpoint_def M B D s2)).1
    have s8 : ((((((EuclidGeom.segLen A B) ^ (2 : ℕ)) + ((EuclidGeom.segLen B C) ^ (2 : ℕ))) + ((EuclidGeom.segLen C D) ^ (2 : ℕ))) + ((EuclidGeom.segLen D A) ^ (2 : ℕ))) = (((EuclidGeom.segLen A C) ^ (2 : ℕ)) + ((EuclidGeom.segLen B D) ^ (2 : ℕ)))) := by
      have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq s5
      have h_sq_1 := GeoLib.Builtins.sq_eq_of_eq s6
      have h_sq_2 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen B M = EuclidGeom.segLen D M from s7)
      try rw [GeoLib.Builtins.segLen_comm B A] at s3
      try rw [GeoLib.Builtins.segLen_comm B A] at s4
      try rw [GeoLib.Builtins.segLen_comm B A] at h_sq_0
      try rw [GeoLib.Builtins.segLen_comm B A] at h_sq_1
      try rw [GeoLib.Builtins.segLen_comm B A] at h_sq_2
      try rw [GeoLib.Builtins.segLen_comm B A]
      try rw [GeoLib.Builtins.segLen_comm D A] at s3
      try rw [GeoLib.Builtins.segLen_comm D A] at s4
      try rw [GeoLib.Builtins.segLen_comm D A] at h_sq_0
      try rw [GeoLib.Builtins.segLen_comm D A] at h_sq_1
      try rw [GeoLib.Builtins.segLen_comm D A] at h_sq_2
      try rw [GeoLib.Builtins.segLen_comm D A]
      try rw [GeoLib.Builtins.segLen_comm D C] at s3
      try rw [GeoLib.Builtins.segLen_comm D C] at s4
      try rw [GeoLib.Builtins.segLen_comm D C] at h_sq_0
      try rw [GeoLib.Builtins.segLen_comm D C] at h_sq_1
      try rw [GeoLib.Builtins.segLen_comm D C] at h_sq_2
      try rw [GeoLib.Builtins.segLen_comm D C]
      linear_combination (1 : ℝ) * s3 + (1 : ℝ) * s4 + (-1 : ℝ) * h_sq_0 + (-1 : ℝ) * h_sq_1 + (-2 : ℝ) * h_sq_2
    exact s8

theorem proof_power_of_point_formula {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (O : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle B W))
    (h4 : (GeoLib.coll P A B))
    (h5 : (GeoLib.between P A B))
    : (((EuclidGeom.segLen P A) * (EuclidGeom.segLen P B)) = (((EuclidGeom.segLen O P) ^ (2 : ℕ)) + (-((EuclidGeom.segLen O A) ^ (2 : ℕ))))) := by
    have r1 : (GeoLib.cong A O B O) := (GeoLib.Statements.circle_radius_cong A B O W h2 h3 h1)
    have d0 : (¬ (GeoLib.same_point A B)) := (GeoLib.Statements.between_right_distinct P A B h5)
    have d1 : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A B (GeoLib.Builtins.between_ne_23 h5))
    by_cases h_em : (GeoLib.coll A B O)
    · have c2 := h_em
      have n1 : (GeoLib.midp O A B) := (proof_midpoint_judgment_coll O A B (GeoLib.Builtins.coll_swap_23 c2) r1 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_23 h5)))
      have n2 : (GeoLib.between A O B) := (GeoLib.Statements.midpoint_between O A B n1 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_23 h5)))
      have n3 : (GeoLib.between O A P) := ((GeoLib.Statements.between_exchange B O A P (GeoLib.Builtins.between_symm (GeoLib.Builtins.midp_between_of_ne n1 (GeoLib.Builtins.between_ne_23 h5))) (GeoLib.Builtins.between_symm h5))).1
      have u1 : (((EuclidGeom.segLen A O) + (EuclidGeom.segLen P A)) = (EuclidGeom.segLen P O)) := by
        have h_raw := (GeoLib.Statements.segment_sum_split O A P (GeoLib.Builtins.between_to_inclusive n3))
        try rw [GeoLib.Builtins.segLen_comm O A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm O A]
        try rw [GeoLib.Builtins.segLen_comm P A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm P A]
        try rw [GeoLib.Builtins.segLen_comm P O] at h_raw
        try rw [GeoLib.Builtins.segLen_comm P O]
        linear_combination h_raw
      have u2 : (((EuclidGeom.segLen A B) + (EuclidGeom.segLen P A)) = (EuclidGeom.segLen P B)) := by
        have h_raw := (GeoLib.Statements.segment_sum_split B A P (GeoLib.Builtins.between_to_inclusive (GeoLib.Builtins.between_symm h5)))
        try rw [GeoLib.Builtins.segLen_comm B A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm B A]
        try rw [GeoLib.Builtins.segLen_comm P A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm P A]
        try rw [GeoLib.Builtins.segLen_comm P B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm P B]
        linear_combination h_raw
      have u3 : (((EuclidGeom.segLen A O) + (EuclidGeom.segLen O B)) = (EuclidGeom.segLen A B)) := (GeoLib.Statements.segment_sum_split A O B (GeoLib.Builtins.between_to_inclusive (GeoLib.Builtins.midp_between_of_ne n1 (GeoLib.Builtins.between_ne_23 h5))))
      have u4 : (GeoLib.cong A O B O) := by
        have h_mc_0 := GeoLib.Builtins.midp_cong n1
        unfold GeoLib.cong at ⊢ h_mc_0
        try rw [GeoLib.Builtins.segLen_comm O B] at h_mc_0
        try rw [GeoLib.Builtins.segLen_comm O B]
        linear_combination (1 : ℝ) * h_mc_0
      have e2 : (((EuclidGeom.segLen P A) * (EuclidGeom.segLen P B)) = (((EuclidGeom.segLen O P) ^ (2 : ℕ)) + (-((EuclidGeom.segLen O A) ^ (2 : ℕ))))) := by
        have h_sub_eq_ := u1
        try rw [GeoLib.Builtins.segLen_comm P A] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm P O] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm O A]
        try rw [GeoLib.Builtins.segLen_comm P A]
        try rw [GeoLib.Builtins.segLen_comm P B]
        try rw [← h_sub_eq_]
        have h_sc_0 := u2
        try rw [GeoLib.Builtins.segLen_comm P A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm P B] at h_sc_0
        try rw [← h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm P A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm P B] at h_sc_0
        have h_sc_1 := u3
        try rw [GeoLib.Builtins.segLen_comm O B] at h_sc_1
        try rw [← h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm O B] at h_sc_1
        have h_sc_2 := u4
        unfold GeoLib.cong at h_sc_2
        try rw [← h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm O A]
        try rw [GeoLib.Builtins.segLen_comm P A]
        try rw [GeoLib.Builtins.segLen_comm P B]
        linear_combination ((-(EuclidGeom.segLen A P))) * h_sc_0 + ((-(EuclidGeom.segLen A P))) * h_sc_1 + ((-(EuclidGeom.segLen A P))) * h_sc_2
      exact e2
    · have c1 := h_em
      let L : EuclidGeom.Line Pt := EuclidGeom.lineOf A B
      have h_L_1 : GeoLib.onLine A L := GeoLib.Builtins.onLine_lineOf_left (GeoLib.Builtins.between_ne_23 h5)
      have h_L_2 : GeoLib.onLine B L := GeoLib.Builtins.onLine_lineOf_right (GeoLib.Builtins.between_ne_23 h5)
      obtain ⟨M, h_M_1, h_M_2⟩ := GeoLib.Builtins.exists_foot_line O L (GeoLib.Builtins.validLine_of_onLine h_L_1) (GeoLib.Builtins.not_onLine_lineOf_of_ncoll (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 c1)))
      have m1 : (GeoLib.midp M A B) := (proof_isosceles_altitude_bisects_base O A B M (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs r1)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 c1)) (GeoLib.Builtins.coll_of_onLine_lineOf h_M_1) h_M_2)
      have b1 : (GeoLib.between A M B) := (GeoLib.Statements.midpoint_between M A B m1 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_23 h5)))
      have b2 : (GeoLib.between M A P) := ((GeoLib.Statements.between_exchange B M A P (GeoLib.Builtins.between_symm (GeoLib.Builtins.midp_between_of_ne m1 (GeoLib.Builtins.between_ne_23 h5))) (GeoLib.Builtins.between_symm h5))).1
      have o1 : (GeoLib.onLine P L) := (GeoLib.Statements.line_membership_from_collinear L A B P h_L_1 h_L_2 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h4)) (GeoLib.Builtins.between_ne_23 h5))
      have z1 : (¬ (GeoLib.same_point M P)) := (GeoLib.Statements.between_endpoints_distinct M A P b2)
      have z2 : (¬ (GeoLib.same_point A M)) := (GeoLib.Statements.between_left_distinct A M B (GeoLib.Builtins.midp_between_of_ne m1 (GeoLib.Builtins.between_ne_23 h5)))
      have z3 : ((EuclidGeom.angMeasure O M P) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line O M P L (GeoLib.Builtins.perp_line_comm_left h_M_2) h_M_1 o1 (Ne.symm (GeoLib.Builtins.between_ne_13 b2)))
      have z4 : ((EuclidGeom.angMeasure O M A) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_line O M A L (GeoLib.Builtins.perp_line_comm_left h_M_2) h_M_1 h_L_1 (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne m1 (GeoLib.Builtins.between_ne_23 h5))))
      have y1 : (((EuclidGeom.segLen O P) ^ (2 : ℕ)) = (((EuclidGeom.segLen M P) ^ (2 : ℕ)) + ((EuclidGeom.segLen O M) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem O P M z3)
        try rw [GeoLib.Builtins.segLen_comm O M] at h_raw
        try rw [GeoLib.Builtins.segLen_comm O M]
        try rw [GeoLib.Builtins.segLen_comm P M] at h_raw
        try rw [GeoLib.Builtins.segLen_comm P M]
        linear_combination h_raw
      have y2 : (((EuclidGeom.segLen O A) ^ (2 : ℕ)) = (((EuclidGeom.segLen M A) ^ (2 : ℕ)) + ((EuclidGeom.segLen O M) ^ (2 : ℕ)))) := by
        have h_raw := (proof_pythagorean_theorem O A M z4)
        try rw [GeoLib.Builtins.segLen_comm M A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm M A]
        try rw [GeoLib.Builtins.segLen_comm O A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm O A]
        try rw [GeoLib.Builtins.segLen_comm O M] at h_raw
        try rw [GeoLib.Builtins.segLen_comm O M]
        linear_combination h_raw
      have t1 : (((EuclidGeom.segLen A M) + (EuclidGeom.segLen P A)) = (EuclidGeom.segLen P M)) := by
        have h_raw := (GeoLib.Statements.segment_sum_split M A P (GeoLib.Builtins.between_to_inclusive b2))
        try rw [GeoLib.Builtins.segLen_comm M A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm M A]
        try rw [GeoLib.Builtins.segLen_comm P A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm P A]
        try rw [GeoLib.Builtins.segLen_comm P M] at h_raw
        try rw [GeoLib.Builtins.segLen_comm P M]
        linear_combination h_raw
      have t2 : (((EuclidGeom.segLen A M) + (EuclidGeom.segLen M B)) = (EuclidGeom.segLen A B)) := (GeoLib.Statements.segment_sum_split A M B (GeoLib.Builtins.between_to_inclusive (GeoLib.Builtins.midp_between_of_ne m1 (GeoLib.Builtins.between_ne_23 h5))))
      have t3 : (((EuclidGeom.segLen A B) + (EuclidGeom.segLen P A)) = (EuclidGeom.segLen P B)) := by
        have h_raw := (GeoLib.Statements.segment_sum_split B A P (GeoLib.Builtins.between_to_inclusive (GeoLib.Builtins.between_symm h5)))
        try rw [GeoLib.Builtins.segLen_comm B A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm B A]
        try rw [GeoLib.Builtins.segLen_comm P A] at h_raw
        try rw [GeoLib.Builtins.segLen_comm P A]
        try rw [GeoLib.Builtins.segLen_comm P B] at h_raw
        try rw [GeoLib.Builtins.segLen_comm P B]
        linear_combination h_raw
      have t4 : (GeoLib.cong A M B M) := by
        have h_mc_0 := GeoLib.Builtins.midp_cong m1
        unfold GeoLib.cong at ⊢ h_mc_0
        try rw [GeoLib.Builtins.segLen_comm M B] at h_mc_0
        try rw [GeoLib.Builtins.segLen_comm M B]
        linear_combination (1 : ℝ) * h_mc_0
      have e1 : (((EuclidGeom.segLen P A) * (EuclidGeom.segLen P B)) = (((EuclidGeom.segLen O P) ^ (2 : ℕ)) + (-((EuclidGeom.segLen O A) ^ (2 : ℕ))))) := by
        have h_sub_eq_ := t1
        try rw [GeoLib.Builtins.segLen_comm P A] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm P M] at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm O A]
        try rw [GeoLib.Builtins.segLen_comm P A]
        try rw [GeoLib.Builtins.segLen_comm P B]
        try rw [← h_sub_eq_]
        have h_sc_0 := y1
        try rw [GeoLib.Builtins.segLen_comm O M] at h_sc_0
        try rw [← h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm O M] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm P A] at h_sc_0
        have h_sc_1 := y2
        try rw [GeoLib.Builtins.segLen_comm M A] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm O A] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm O M] at h_sc_1
        try rw [← h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm M A] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm O A] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm O M] at h_sc_1
        have h_sc_2 := t2
        try rw [GeoLib.Builtins.segLen_comm M B] at h_sc_2
        try rw [← h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm M B] at h_sc_2
        have h_sc_3 := t3
        try rw [GeoLib.Builtins.segLen_comm P A] at h_sc_3
        try rw [GeoLib.Builtins.segLen_comm P B] at h_sc_3
        try rw [← h_sub_eq_] at h_sc_3
        try rw [GeoLib.Builtins.segLen_comm P A] at h_sc_3
        try rw [GeoLib.Builtins.segLen_comm P B] at h_sc_3
        have h_sc_4 := t4
        unfold GeoLib.cong at h_sc_4
        try rw [← h_sub_eq_] at h_sc_4
        try rw [GeoLib.Builtins.segLen_comm O A]
        try rw [GeoLib.Builtins.segLen_comm P A]
        try rw [GeoLib.Builtins.segLen_comm P B]
        linear_combination ((-1 : ℝ)) * h_sc_0 + ((1 : ℝ)) * h_sc_1 + ((-(EuclidGeom.segLen A P))) * h_sc_2 + ((-(EuclidGeom.segLen A P))) * h_sc_3 + ((-(EuclidGeom.segLen A P))) * h_sc_4
      exact e1

theorem proof_power_of_point_secant {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (O : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle B W))
    (h4 : (GeoLib.onCircle C W))
    (h5 : (GeoLib.onCircle D W))
    (h6 : (GeoLib.coll P A B))
    (h7 : (GeoLib.coll P C D))
    (h8 : (GeoLib.between P A B))
    (h9 : (GeoLib.between P C D))
    : (((EuclidGeom.segLen P A) * (EuclidGeom.segLen P B)) = ((EuclidGeom.segLen P C) * (EuclidGeom.segLen P D))) := by
    have f1 : (((EuclidGeom.segLen P A) * (EuclidGeom.segLen P B)) = (((EuclidGeom.segLen O P) ^ (2 : ℕ)) + (-((EuclidGeom.segLen O A) ^ (2 : ℕ))))) := (proof_power_of_point_formula P A B O W h1 h2 h3 h6 h8)
    have f2 : (((EuclidGeom.segLen P C) * (EuclidGeom.segLen P D)) = (((EuclidGeom.segLen O P) ^ (2 : ℕ)) + (-((EuclidGeom.segLen O C) ^ (2 : ℕ))))) := (proof_power_of_point_formula P C D O W h1 h4 h5 h7 h9)
    have f3 : (GeoLib.cong A O C O) := (GeoLib.Statements.circle_radius_cong A C O W h2 h4 h1)
    have f4 : (((EuclidGeom.segLen P A) * (EuclidGeom.segLen P B)) = ((EuclidGeom.segLen P C) * (EuclidGeom.segLen P D))) := by
      have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A O = EuclidGeom.segLen C O from f3)
      try rw [GeoLib.Builtins.segLen_comm O A] at f1
      try rw [GeoLib.Builtins.segLen_comm O A] at f2
      try rw [GeoLib.Builtins.segLen_comm O A] at h_sq_0
      try rw [GeoLib.Builtins.segLen_comm O A]
      try rw [GeoLib.Builtins.segLen_comm O C] at f1
      try rw [GeoLib.Builtins.segLen_comm O C] at f2
      try rw [GeoLib.Builtins.segLen_comm O C] at h_sq_0
      try rw [GeoLib.Builtins.segLen_comm O C]
      try rw [GeoLib.Builtins.segLen_comm P A] at f1
      try rw [GeoLib.Builtins.segLen_comm P A] at f2
      try rw [GeoLib.Builtins.segLen_comm P A] at h_sq_0
      try rw [GeoLib.Builtins.segLen_comm P A]
      try rw [GeoLib.Builtins.segLen_comm P B] at f1
      try rw [GeoLib.Builtins.segLen_comm P B] at f2
      try rw [GeoLib.Builtins.segLen_comm P B] at h_sq_0
      try rw [GeoLib.Builtins.segLen_comm P B]
      try rw [GeoLib.Builtins.segLen_comm P C] at f1
      try rw [GeoLib.Builtins.segLen_comm P C] at f2
      try rw [GeoLib.Builtins.segLen_comm P C] at h_sq_0
      try rw [GeoLib.Builtins.segLen_comm P C]
      try rw [GeoLib.Builtins.segLen_comm P D] at f1
      try rw [GeoLib.Builtins.segLen_comm P D] at f2
      try rw [GeoLib.Builtins.segLen_comm P D] at h_sq_0
      try rw [GeoLib.Builtins.segLen_comm P D]
      linear_combination (1 : ℝ) * f1 + (-1 : ℝ) * f2 + (-1 : ℝ) * h_sq_0
    exact f4

theorem proof_pythagorean_converse {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen C A) ^ (2 : ℕ)))))
    : ((EuclidGeom.angMeasure A C B) = (90 : ℝ)) := by
    obtain ⟨k, h_k_1, h_k_2⟩ := GeoLib.Builtins.exists_perp_through C (EuclidGeom.lineOf C B) (GeoLib.Builtins.validLine_lineOf (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)))
    obtain ⟨Wc, h_Wc_1, h_Wc_2⟩ := GeoLib.Builtins.exists_circle_center_point C A (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h1))
    have p1 : (GeoLib.inCircle C Wc) := (GeoLib.Statements.circle_center_inside C Wc h_Wc_1)
    obtain ⟨D, h_D_1, h_D_2⟩ := GeoLib.Builtins.exists_intersection_line_circle k Wc C h_k_1 p1
    have p0 : (¬ (GeoLib.same_point C D)) := (GeoLib.Statements.circle_interior_boundary_distinct Wc C D p1 h_D_2)
    have p2 : (GeoLib.perp (EuclidGeom.lineOf B C) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_line_segment k (EuclidGeom.lineOf B C) C D (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h_D_2 h_Wc_1)) h_k_1 h_D_1 (GeoLib.Builtins.perp_line_comm_right h_k_2)))
    have p3 : ((EuclidGeom.angMeasure D C B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 D C B C (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)) (GeoLib.Builtins.perp_symm p2) (GeoLib.Builtins.coll_refl_23 B C))
    have p4 : (GeoLib.cong A C C D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.circle_radius_cong A D C Wc h_Wc_2 h_D_2 h_Wc_1))
    have s2 : (((EuclidGeom.segLen D B) ^ (2 : ℕ)) = (((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen C D) ^ (2 : ℕ)))) := (proof_pythagorean_theorem D B C p3)
    have s3 : (GeoLib.cong A B B D) := by
      have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A C = EuclidGeom.segLen C D from p4)
      have h_sq_goal : (EuclidGeom.segLen A B) ^ 2 = (EuclidGeom.segLen B D) ^ 2 := by
        try rw [GeoLib.Builtins.segLen_comm C A] at h2
        try rw [GeoLib.Builtins.segLen_comm C A] at s2
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.segLen_comm D B] at h2
        try rw [GeoLib.Builtins.segLen_comm D B] at s2
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sq_0
        try rw [GeoLib.Builtins.segLen_comm D B]
        linear_combination (1 : ℝ) * h2 + (-1 : ℝ) * s2 + (1 : ℝ) * h_sq_0
      unfold GeoLib.cong
      exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg A B) (GeoLib.Builtins.segLen_nonneg B D) h_sq_goal
    have r1 : (GeoLib.cong B C B C) := by
      unfold GeoLib.cong at ⊢
      first | done | linear_combination
    have s4 : (GeoLib.congtri A B C D B C) := (GeoLib.Builtins.congtri_symm (proof_congruent_triangle_judgment_sss D B C A B C (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll p3)) (GeoLib.Builtins.cong_swap_lhs (GeoLib.Builtins.cong_symm s3)) r1 (GeoLib.Builtins.cong_swap_lhs (GeoLib.Builtins.cong_symm p4))))
    have s5 : (GeoLib.eqangle A C B B C D) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Statements.congruent_triangle_property_angle_equal_c1 C A B C D B (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h1)) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)) (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h_D_2 h_Wc_1)) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)) (GeoLib.Builtins.congtri_swap_12 (GeoLib.Builtins.congtri_swap_23 s4))))
    have s6 : ((EuclidGeom.angMeasure A C B) = (90 : ℝ)) := by
      have s5 := GeoLib.Builtins.eqangle_eq s5
      try rw [GeoLib.Builtins.angMeasure_comm D C B] at p3
      try rw [GeoLib.Builtins.angMeasure_comm D C B] at s5
      try rw [GeoLib.Builtins.angMeasure_comm D C B]
      linear_combination (1 : ℝ) * p3 + (1 : ℝ) * s5
    exact s6

theorem proof_pythagorean_inequality_acute {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.gt (((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen A C) ^ (2 : ℕ))) ((EuclidGeom.segLen A B) ^ (2 : ℕ))))
    : (GeoLib.gt (90 : ℝ) (EuclidGeom.angMeasure A C B)) := by
    obtain ⟨k, h_k_1, h_k_2⟩ := GeoLib.Builtins.exists_perp_through C (EuclidGeom.lineOf C B) (GeoLib.Builtins.validLine_lineOf (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)))
    obtain ⟨Wc, h_Wc_1, h_Wc_2⟩ := GeoLib.Builtins.exists_circle_center_point C A (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h1))
    have p1 : (GeoLib.inCircle C Wc) := (GeoLib.Statements.circle_center_inside C Wc h_Wc_1)
    obtain ⟨D, h_D_1, h_D_2⟩ := GeoLib.Builtins.exists_intersection_line_circle k Wc C h_k_1 p1
    have p0 : (¬ (GeoLib.same_point C D)) := (GeoLib.Statements.circle_interior_boundary_distinct Wc C D p1 h_D_2)
    have p2 : (GeoLib.perp (EuclidGeom.lineOf B C) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_line_segment k (EuclidGeom.lineOf B C) C D (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h_D_2 h_Wc_1)) h_k_1 h_D_1 (GeoLib.Builtins.perp_line_comm_right h_k_2)))
    have p3 : ((EuclidGeom.angMeasure D C B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 D C B C (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)) (GeoLib.Builtins.perp_symm p2) (GeoLib.Builtins.coll_refl_23 B C))
    have p4 : (GeoLib.cong A C C D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.circle_radius_cong A D C Wc h_Wc_2 h_D_2 h_Wc_1))
    have s2 : (((EuclidGeom.segLen D B) ^ (2 : ℕ)) = (((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen C D) ^ (2 : ℕ)))) := (proof_pythagorean_theorem D B C p3)
    have s3 : (GeoLib.gt (EuclidGeom.segLen B D) (EuclidGeom.segLen A B)) := by
      have h_sq_diff_ : (((EuclidGeom.segLen B D) ^ (2 : ℕ))) + (-1 : ℝ) * (((EuclidGeom.segLen A B) ^ (2 : ℕ))) = ((((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen A C) ^ (2 : ℕ)))) + (-1 : ℝ) * (((EuclidGeom.segLen A B) ^ (2 : ℕ))) := by
        have h_sub_eq_ := p4
        unfold GeoLib.cong at h_sub_eq_
        try rw [h_sub_eq_]
        have h_sc_0 := s2
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        linear_combination h_sc_0
      have h_sq_gt_ : GeoLib.gt (((EuclidGeom.segLen B D) ^ (2 : ℕ))) (((EuclidGeom.segLen A B) ^ (2 : ℕ))) := by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos h2
        exact GeoLib.Builtins.gt_of_linear_pos (by linear_combination h_sq_diff_) h_pos_
      exact GeoLib.Builtins.segLen_gt_of_sq_gt h_sq_gt_
    have r1 : (GeoLib.cong B C B C) := GeoLib.Builtins.segment_reflexive B C
    have s4 : (GeoLib.gt (EuclidGeom.angMeasure B C D) (EuclidGeom.angMeasure A C B)) := by
      have h_ci_0 := (proof_hinge_theorem_converse B C A B C D r1 (GeoLib.Builtins.cong_swap_lhs p4) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll p3)))) (GeoLib.Builtins.gt_rhs_segLen_comm s3))
      have h_diff : ((EuclidGeom.angMeasure B C D) - (EuclidGeom.angMeasure A C B)) = ((EuclidGeom.angMeasure B C D) - (EuclidGeom.angMeasure B C A)) := by
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        first | done | linear_combination
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos h_ci_0)
    have s5 : (GeoLib.gt (90 : ℝ) (EuclidGeom.angMeasure A C B)) := by
      have h_diff : ((90 : ℝ) - (EuclidGeom.angMeasure A C B)) = ((EuclidGeom.angMeasure B C D) - (EuclidGeom.angMeasure A C B)) := by
        try rw [GeoLib.Builtins.angMeasure_comm D C B] at p3
        try rw [GeoLib.Builtins.angMeasure_comm D C B]
        linear_combination (-1 : ℝ) * p3
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos s4)
    exact s5

theorem proof_pythagorean_inequality_obtuse {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.gt ((EuclidGeom.segLen A B) ^ (2 : ℕ)) (((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen A C) ^ (2 : ℕ)))))
    : (GeoLib.gt (EuclidGeom.angMeasure A C B) (90 : ℝ)) := by
    obtain ⟨k, h_k_1, h_k_2⟩ := GeoLib.Builtins.exists_perp_through C (EuclidGeom.lineOf C B) (GeoLib.Builtins.validLine_lineOf (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)))
    obtain ⟨Wc, h_Wc_1, h_Wc_2⟩ := GeoLib.Builtins.exists_circle_center_point C A (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h1))
    have p1 : (GeoLib.inCircle C Wc) := (GeoLib.Statements.circle_center_inside C Wc h_Wc_1)
    obtain ⟨D, h_D_1, h_D_2⟩ := GeoLib.Builtins.exists_intersection_line_circle k Wc C h_k_1 p1
    have p0 : (¬ (GeoLib.same_point C D)) := (GeoLib.Statements.circle_interior_boundary_distinct Wc C D p1 h_D_2)
    have p2 : (GeoLib.perp (EuclidGeom.lineOf B C) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_line_segment k (EuclidGeom.lineOf B C) C D (Ne.symm (GeoLib.Builtins.onCircle_ne_centre h_D_2 h_Wc_1)) h_k_1 h_D_1 (GeoLib.Builtins.perp_line_comm_right h_k_2)))
    have p3 : ((EuclidGeom.angMeasure D C B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 D C B C (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)) (GeoLib.Builtins.perp_symm p2) (GeoLib.Builtins.coll_refl_23 B C))
    have p4 : (GeoLib.cong A C C D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Statements.circle_radius_cong A D C Wc h_Wc_2 h_D_2 h_Wc_1))
    have s2 : (((EuclidGeom.segLen D B) ^ (2 : ℕ)) = (((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen C D) ^ (2 : ℕ)))) := (proof_pythagorean_theorem D B C p3)
    have s3 : (GeoLib.gt (EuclidGeom.segLen A B) (EuclidGeom.segLen B D)) := by
      have h_sq_diff_ : (((EuclidGeom.segLen A B) ^ (2 : ℕ))) + (-1 : ℝ) * (((EuclidGeom.segLen B D) ^ (2 : ℕ))) = (((EuclidGeom.segLen A B) ^ (2 : ℕ))) + (-1 : ℝ) * ((((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen A C) ^ (2 : ℕ)))) := by
        have h_sub_eq_ := p4
        unfold GeoLib.cong at h_sub_eq_
        try rw [h_sub_eq_]
        have h_sc_0 := s2
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D B] at h_sc_0
        linear_combination -h_sc_0
      have h_sq_gt_ : GeoLib.gt (((EuclidGeom.segLen A B) ^ (2 : ℕ))) (((EuclidGeom.segLen B D) ^ (2 : ℕ))) := by
        have h_pos_ := GeoLib.Builtins.gt_sub_pos h2
        exact GeoLib.Builtins.gt_of_linear_pos (by linear_combination h_sq_diff_) h_pos_
      exact GeoLib.Builtins.segLen_gt_of_sq_gt h_sq_gt_
    have r1 : (GeoLib.cong B C B C) := GeoLib.Builtins.segment_reflexive B C
    have s4 : (GeoLib.gt (EuclidGeom.angMeasure A C B) (EuclidGeom.angMeasure B C D)) := by
      have h_ci_0 := (proof_hinge_theorem_converse D C B A C B (GeoLib.Builtins.cong_swap_lhs (GeoLib.Builtins.cong_symm p4)) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs r1)) (GeoLib.Builtins.right_angle_ncoll p3) (GeoLib.Builtins.ncoll_swap_23 h1) (GeoLib.Builtins.gt_rhs_segLen_comm s3))
      have h_diff : ((EuclidGeom.angMeasure A C B) - (EuclidGeom.angMeasure B C D)) = ((EuclidGeom.angMeasure A C B) - (EuclidGeom.angMeasure D C B)) := by
        try rw [GeoLib.Builtins.angMeasure_comm D C B]
        first | done | linear_combination
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos h_ci_0)
    have s5 : (GeoLib.gt (EuclidGeom.angMeasure A C B) (90 : ℝ)) := by
      have h_diff : ((EuclidGeom.angMeasure A C B) - (90 : ℝ)) = ((EuclidGeom.angMeasure A C B) - (EuclidGeom.angMeasure B C D)) := by
        try rw [GeoLib.Builtins.angMeasure_comm D C B] at p3
        try rw [GeoLib.Builtins.angMeasure_comm D C B]
        linear_combination (1 : ℝ) * p3
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos s4)
    exact s5

theorem proof_rectangle_diagonals_congruent {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.parallelogram A B C D))
    (h2 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)))
    (h3 : (GeoLib.ncoll A B C))
    (h4 : (GeoLib.ncoll B C D))
    : (GeoLib.cong A C B D) := by
    have a1 : ((EuclidGeom.angMeasure A B C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 A B C B (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 h1)) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left h2)) (GeoLib.Builtins.coll_refl_23 C B))
    have s1 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A B) ^ (2 : ℕ)) + ((EuclidGeom.segLen B C) ^ (2 : ℕ)))) := by
      have h_raw := (proof_pythagorean_theorem A C B a1)
      try rw [GeoLib.Builtins.segLen_comm B A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm B A]
      try rw [GeoLib.Builtins.segLen_comm C B] at h_raw
      try rw [GeoLib.Builtins.segLen_comm C B]
      linear_combination h_raw
    have p1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf C D)) := (GeoLib.Statements.parallelogram_def_c1 A B C D (GeoLib.Builtins.quad_ne_12_parallelogram h1) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle h1))) h1)
    have p2 : (GeoLib.perp (EuclidGeom.lineOf B C) (EuclidGeom.lineOf C D)) := (GeoLib.Statements.perp_parallel_transfer A B C D B C (GeoLib.Builtins.para_strict_to_general p1) (GeoLib.Builtins.perp_symm h2))
    have a2 : ((EuclidGeom.angMeasure B C D) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 B C D C (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle h1))) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left p2)) (GeoLib.Builtins.coll_refl_23 D C))
    have s4 : (((EuclidGeom.segLen B D) ^ (2 : ℕ)) = (((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen C D) ^ (2 : ℕ)))) := by
      have h_raw := (proof_pythagorean_theorem B D C a2)
      try rw [GeoLib.Builtins.segLen_comm C B] at h_raw
      try rw [GeoLib.Builtins.segLen_comm C B]
      try rw [GeoLib.Builtins.segLen_comm D C] at h_raw
      try rw [GeoLib.Builtins.segLen_comm D C]
      linear_combination h_raw
    have s5 : (GeoLib.cong A B C D) := ((proof_parallelogram_property_opposite_cong A B C D h1)).1
    have s6 : (GeoLib.cong A C B D) := by
      have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A B = EuclidGeom.segLen C D from s5)
      have h_sq_goal : (EuclidGeom.segLen A C) ^ 2 = (EuclidGeom.segLen B D) ^ 2 := by
        linear_combination (1 : ℝ) * s1 + (-1 : ℝ) * s4 + (1 : ℝ) * h_sq_0
      unfold GeoLib.cong
      exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg A C) (GeoLib.Builtins.segLen_nonneg B D) h_sq_goal
    exact s6

theorem proof_right_triangle_altitude_similar {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : ((EuclidGeom.angMeasure A C B) = (90 : ℝ)))
    (h2 : (GeoLib.coll A D B))
    (h3 : (GeoLib.perp (EuclidGeom.lineOf C D) (EuclidGeom.lineOf A B)))
    : ((GeoLib.simtri C B D A B C) ∧ (GeoLib.simtri A C D A B C) ∧ (GeoLib.simtri C B D A C D)) := by
    have b1 : (GeoLib.gt (EuclidGeom.angMeasure A B C) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range A B C (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll h1)))).1
    have b2 : (GeoLib.gt (EuclidGeom.angMeasure B A C) (0 : ℝ)) := ((GeoLib.Statements.noncollinear_angle_range B A C (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll h1))))).1
    have b3 : ((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C A)) + (EuclidGeom.angMeasure C A B)) = (180 : ℝ)) := (proof_triangle_angle_sum A B C (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll h1)))
    have b4 : (GeoLib.gt (90 : ℝ) (EuclidGeom.angMeasure B A C)) := by
      have h_diff : ((90 : ℝ) - (EuclidGeom.angMeasure B A C)) = ((EuclidGeom.angMeasure A B C) - (0 : ℝ)) := by
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at b3
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h1
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        try rw [GeoLib.Builtins.angMeasure_comm C A B] at b3
        try rw [GeoLib.Builtins.angMeasure_comm C A B] at h1
        try rw [GeoLib.Builtins.angMeasure_comm C A B]
        linear_combination (-1 : ℝ) * b3 + (1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos b1)
    have b5 : (GeoLib.gt (90 : ℝ) (EuclidGeom.angMeasure A B C)) := by
      have h_diff : ((90 : ℝ) - (EuclidGeom.angMeasure A B C)) = ((EuclidGeom.angMeasure B A C) - (0 : ℝ)) := by
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at b3
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h1
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        try rw [GeoLib.Builtins.angMeasure_comm C A B] at b3
        try rw [GeoLib.Builtins.angMeasure_comm C A B] at h1
        try rw [GeoLib.Builtins.angMeasure_comm C A B]
        linear_combination (-1 : ℝ) * b3 + (1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos b2)
    have b6 : (GeoLib.between A D B) := (GeoLib.Statements.foot_between_when_angles_acute A B C D (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.right_angle_ncoll h1)) h2 h3 b4 b5)
    have s1 : ((EuclidGeom.angMeasure C D B) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 C D B A (GeoLib.Builtins.between_ne_23 b6) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left h3)) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h2))))
    have s2 : ((EuclidGeom.angMeasure A D C) = (90 : ℝ)) := (GeoLib.Statements.perpendicular_property_angle_c1 A D C D (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h2))))) (GeoLib.Builtins.perp_symm (GeoLib.Builtins.perp_coll_replace_right h3 (GeoLib.Builtins.coll_swap_23 h2) (GeoLib.Builtins.coll_refl_13 A B) (Ne.symm (GeoLib.Builtins.between_ne_12 b6)))) (GeoLib.Builtins.coll_refl_23 C D))
    have s3 : (GeoLib.eqangle A C B B D C) := by
      refine ⟨(GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.right_angle_ncoll h1)), (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1)), (Ne.symm (GeoLib.Builtins.between_ne_23 b6)), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h2))))), ?_⟩
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at h1
      try rw [GeoLib.Builtins.angMeasure_comm C D B]
      linear_combination (-1 : ℝ) * s1 + (1 : ℝ) * h1
    have s4 : (GeoLib.simtri A B C C B D) := (GeoLib.Builtins.simtri_swap_12 (GeoLib.Builtins.simtri_swap_23 (proof_similar_triangle_judgment_aa B C A B D C (by
          refine ⟨(GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1)), (Ne.symm (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1))), (GeoLib.Builtins.between_ne_23 b6), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1))), ?_⟩
          have h_rw2_ := (GeoLib.Builtins.ang_ray_between_right C b6)
          try rw [GeoLib.Builtins.angMeasure_comm D B C] at h_rw2_
          try rw [GeoLib.Builtins.angMeasure_comm D B C]
          try rw [GeoLib.Builtins.angMeasure_comm C B A] at h_rw2_
          try rw [GeoLib.Builtins.angMeasure_comm C B A]
          try rw [h_rw2_]
          try rw [← h_rw2_]
          try rw [GeoLib.Builtins.angMeasure_comm C B A]
          try rw [GeoLib.Builtins.angMeasure_comm C B A]
          try rfl) (GeoLib.Builtins.eqangle_swap_lhs s3) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1)))))))
    have s5 : (GeoLib.eqangle A C B A D C) := by
      refine ⟨(GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.right_angle_ncoll h1)), (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1)), (GeoLib.Builtins.between_ne_12 b6), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h2))))), ?_⟩
      linear_combination (-1 : ℝ) * s2 + (1 : ℝ) * h1
    have s6 : (GeoLib.simtri A B C A C D) := (GeoLib.Builtins.simtri_swap_23 (proof_similar_triangle_judgment_aa A C B A D C (by
          refine ⟨(Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.right_angle_ncoll h1))), (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1)), (Ne.symm (GeoLib.Builtins.between_ne_12 b6)), (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.right_angle_ncoll h1)), ?_⟩
          have h_rw2_ := (GeoLib.Builtins.ang_ray_between_left C b6)
          try rw [GeoLib.Builtins.angMeasure_comm D A C] at h_rw2_
          try rw [GeoLib.Builtins.angMeasure_comm D A C]
          try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_rw2_
          try rw [GeoLib.Builtins.angMeasure_comm C A B]
          try rw [h_rw2_]
          try rw [← h_rw2_]
          try rw [GeoLib.Builtins.angMeasure_comm C A B]
          try rw [GeoLib.Builtins.angMeasure_comm C A B]
          try rfl) s5 (GeoLib.Builtins.right_angle_ncoll h1)))
    have s7 : (GeoLib.eqangle A D C B D C) := by
      refine ⟨(GeoLib.Builtins.between_ne_12 b6), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h2))))), (Ne.symm (GeoLib.Builtins.between_ne_23 b6)), (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h2))))), ?_⟩
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm C D B] at s2
      try rw [GeoLib.Builtins.angMeasure_comm C D B]
      linear_combination (-1 : ℝ) * s1 + (1 : ℝ) * s2
    have s8 : (GeoLib.eqangle B A C B C D) := (GeoLib.Statements.similar_triangle_property_angle_equal_c1 A B C C B D (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1)) (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.right_angle_ncoll h1)) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1)) (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h2)))) s4)
    have s9 : (GeoLib.eqangle B C D C A D) := by
      have h_ray_0 := GeoLib.Builtins.ang_ray_between_left C b6
      refine ⟨(Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1))), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h2)))), (Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.right_angle_ncoll h1))), (GeoLib.Builtins.between_ne_12 b6), ?_⟩
      have s8 := GeoLib.Builtins.eqangle_eq s8
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s8
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      linear_combination (-1 : ℝ) * s8 + (-1 : ℝ) * h_ray_0
    have s10 : (GeoLib.simtri A C D C B D) := (GeoLib.Builtins.simtri_swap_23 (proof_similar_triangle_judgment_aa A D C C D B (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_symm s9))) (GeoLib.Builtins.eqangle_swap_rhs s7) (GeoLib.Builtins.right_angle_ncoll s2)))
    exact ⟨(GeoLib.Builtins.simtri_symm s4), (GeoLib.Builtins.simtri_symm s6), (GeoLib.Builtins.simtri_symm s10)⟩

theorem proof_right_triangle_altitude_geometric_mean {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : ((EuclidGeom.angMeasure A C B) = (90 : ℝ)))
    (h2 : (GeoLib.coll A D B))
    (h3 : (GeoLib.perp (EuclidGeom.lineOf C D) (EuclidGeom.lineOf A B)))
    : (((EuclidGeom.segLen C D) ^ (2 : ℕ)) = ((EuclidGeom.segLen A D) * (EuclidGeom.segLen B D))) := by
    have s1 : (GeoLib.simtri A C D C B D) := (GeoLib.Builtins.simtri_symm (((proof_right_triangle_altitude_similar A B C D h1 h2 h3)).2).2)
    have s2 : (GeoLib.eqratio A D C D C D B D) := (GeoLib.Builtins.eqratio_swap_4 (GeoLib.Builtins.eqratio_swap_3 ((GeoLib.Statements.similar_triangle_property_ratio A D C C D B (GeoLib.Builtins.simtri_swap_23 s1))).1))
    have s3 : (((EuclidGeom.segLen C D) ^ (2 : ℕ)) = ((EuclidGeom.segLen A D) * (EuclidGeom.segLen B D))) := by
      have h_er_0 : GeoLib.eqratio A D C D C D B D := s2
      unfold GeoLib.eqratio at h_er_0
      linear_combination (-1 : ℝ) * h_er_0
    exact s3

theorem proof_right_triangle_hypotenuse_midpoint {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (M : Pt)
    (h1 : ((EuclidGeom.angMeasure A C B) = (90 : ℝ)))
    (h2 : (GeoLib.midp M A B))
    : (GeoLib.cong A M C M) := by
    have s1 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen B C) ^ (2 : ℕ)) + ((EuclidGeom.segLen C A) ^ (2 : ℕ)))) := (proof_pythagorean_theorem A B C h1)
    have s2 : ((((EuclidGeom.segLen C A) ^ (2 : ℕ)) + ((EuclidGeom.segLen C B) ^ (2 : ℕ))) = ((((EuclidGeom.segLen A M) ^ (2 : ℕ)) * (2 : ℝ)) + (((EuclidGeom.segLen C M) ^ (2 : ℕ)) * (2 : ℝ)))) := by
      have h_raw := (proof_apollonius_theorem C A B M h2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1)))
      try rw [GeoLib.Builtins.segLen_comm C A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm C A]
      try rw [GeoLib.Builtins.segLen_comm C B] at h_raw
      try rw [GeoLib.Builtins.segLen_comm C B]
      linear_combination h_raw
    have s3 : ((EuclidGeom.segLen A B) = ((EuclidGeom.segLen A M) * (2 : ℝ))) := (((GeoLib.Statements.midpoint_def M A B h2)).2).2
    have s4 : (((EuclidGeom.segLen M A) ^ (2 : ℕ)) = ((EuclidGeom.segLen M C) ^ (2 : ℕ))) := by
      have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq s3
      try rw [GeoLib.Builtins.segLen_comm C A] at s1
      try rw [GeoLib.Builtins.segLen_comm C A] at s2
      try rw [GeoLib.Builtins.segLen_comm C A] at h_sq_0
      try rw [GeoLib.Builtins.segLen_comm C A]
      try rw [GeoLib.Builtins.segLen_comm C B] at s1
      try rw [GeoLib.Builtins.segLen_comm C B] at s2
      try rw [GeoLib.Builtins.segLen_comm C B] at h_sq_0
      try rw [GeoLib.Builtins.segLen_comm C B]
      try rw [GeoLib.Builtins.segLen_comm M A] at s1
      try rw [GeoLib.Builtins.segLen_comm M A] at s2
      try rw [GeoLib.Builtins.segLen_comm M A] at h_sq_0
      try rw [GeoLib.Builtins.segLen_comm M A]
      try rw [GeoLib.Builtins.segLen_comm M C] at s1
      try rw [GeoLib.Builtins.segLen_comm M C] at s2
      try rw [GeoLib.Builtins.segLen_comm M C] at h_sq_0
      try rw [GeoLib.Builtins.segLen_comm M C]
      linear_combination ((1 : ℝ) / (2 : ℝ)) * s1 + ((1 : ℝ) / (2 : ℝ)) * s2 + ((-1 : ℝ) / (2 : ℝ)) * h_sq_0
    have s5 : (GeoLib.cong A M C M) := by
      have h_sq_goal : (EuclidGeom.segLen A M) ^ 2 = (EuclidGeom.segLen C M) ^ 2 := by
        try rw [GeoLib.Builtins.segLen_comm M A] at s4
        try rw [GeoLib.Builtins.segLen_comm M A]
        try rw [GeoLib.Builtins.segLen_comm M C] at s4
        try rw [GeoLib.Builtins.segLen_comm M C]
        linear_combination (1 : ℝ) * s4
      unfold GeoLib.cong
      exact GeoLib.Builtins.eq_of_sq_eq_nonneg (GeoLib.Builtins.segLen_nonneg A M) (GeoLib.Builtins.segLen_nonneg C M) h_sq_goal
    exact s5

theorem proof_right_angle_circle_center_midpoint {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (O : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle B W))
    (h4 : (GeoLib.onCircle C W))
    (h5 : ((EuclidGeom.angMeasure A C B) = (90 : ℝ)))
    : (GeoLib.midp O A B) := by
    obtain ⟨M, h_M⟩ := GeoLib.Builtins.exists_midpoint A B
    have s1 : (GeoLib.cong A O B O) := (GeoLib.Statements.circle_radius_cong A B O W h2 h3 h1)
    have s2 : (GeoLib.cong A O C O) := (GeoLib.Statements.circle_radius_cong A C O W h2 h4 h1)
    have s3 : (GeoLib.cong A M B M) := ((GeoLib.Statements.midpoint_def M A B h_M)).1
    have s4 : (GeoLib.cong A M C M) := (proof_right_triangle_hypotenuse_midpoint A B C M h5 h_M)
    have s5 : (GeoLib.same_point M O) := (proof_equidistant_three_points_unique A C B M O (GeoLib.Builtins.right_angle_ncoll h5) s4 s3 s2 s1)
    have s6 : (GeoLib.midp O A B) := by
      have h_sub := h_M
      have h_eq_ := s5
      unfold GeoLib.same_point at h_eq_
      first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
    exact s6

theorem proof_right_triangle_circumcenter_midpoint {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (O : Pt)
    (h1 : ((EuclidGeom.angMeasure A C B) = (90 : ℝ)))
    (h2 : (GeoLib.isCircumcenter O A B C))
    : (GeoLib.midp O A B) := by
    obtain ⟨M, h_M⟩ := GeoLib.Builtins.exists_midpoint A B
    have s1 : (GeoLib.cong A M B M) := ((GeoLib.Statements.midpoint_def M A B h_M)).1
    have s2 : (GeoLib.cong A M C M) := (proof_right_triangle_hypotenuse_midpoint A B C M h1 h_M)
    have s3 : (GeoLib.cong A O B O) := (((GeoLib.Statements.circumcenter_def O A B C h2)).2).1
    have s4 : (GeoLib.cong A O C O) := (((GeoLib.Statements.circumcenter_def O A B C h2)).2).2
    have s5 : (GeoLib.same_point M O) := (proof_equidistant_three_points_unique A C B M O (GeoLib.Builtins.right_angle_ncoll h1) s2 s1 s4 s3)
    have s6 : (GeoLib.midp O A B) := by
      have h_sub := h_M
      have h_eq_ := s5
      unfold GeoLib.same_point at h_eq_
      first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
    exact s6

theorem proof_right_triangle_leg_geometric_mean {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : ((EuclidGeom.angMeasure A C B) = (90 : ℝ)))
    (h2 : (GeoLib.coll A D B))
    (h3 : (GeoLib.perp (EuclidGeom.lineOf C D) (EuclidGeom.lineOf A B)))
    : ((((EuclidGeom.segLen B C) ^ (2 : ℕ)) = ((EuclidGeom.segLen A B) * (EuclidGeom.segLen B D))) ∧ (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = ((EuclidGeom.segLen A B) * (EuclidGeom.segLen A D)))) := by
    have s1 : (GeoLib.simtri A B C C B D) := (GeoLib.Builtins.simtri_symm ((proof_right_triangle_altitude_similar A B C D h1 h2 h3)).1)
    have s2 : (GeoLib.simtri A B C A C D) := (GeoLib.Builtins.simtri_swap_12 (GeoLib.Builtins.simtri_symm ((proof_right_triangle_altitude_similar B A C D (Eq.trans (GeoLib.Builtins.angMeasure_comm B C A) h1) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h2))) (GeoLib.Builtins.perp_line_comm_right h3))).1))
    have s3 : (GeoLib.eqratio A B B C B C B D) := (GeoLib.Builtins.eqratio_swap_2 ((GeoLib.Statements.similar_triangle_property_ratio A B C C B D s1)).1)
    have s4 : (GeoLib.eqratio A B A C A C A D) := (GeoLib.Builtins.eqratio_swap_2 (GeoLib.Builtins.eqratio_swap_1 ((GeoLib.Statements.similar_triangle_property_ratio B A C C A D (GeoLib.Builtins.simtri_swap_12 s2))).1))
    have s5 : (((EuclidGeom.segLen B C) ^ (2 : ℕ)) = ((EuclidGeom.segLen A B) * (EuclidGeom.segLen B D))) := by
      have h_er_0 : GeoLib.eqratio A B B C B C B D := s3
      unfold GeoLib.eqratio at h_er_0
      linear_combination (-1 : ℝ) * h_er_0
    have s6 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = ((EuclidGeom.segLen A B) * (EuclidGeom.segLen A D))) := by
      have h_er_0 : GeoLib.eqratio A B A C A C A D := s4
      unfold GeoLib.eqratio at h_er_0
      linear_combination (-1 : ℝ) * h_er_0
    exact ⟨s5, s6⟩

theorem proof_similar_triangle_judgment_sas {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.eqratio A B D E A C D F))
    (h2 : (GeoLib.eqangle B A C E D F))
    (h3 : (GeoLib.ncoll A B C))
    : (GeoLib.simtri A B C D E F) := by
    rcases GeoLib.Builtins.segLen_trichotomy A B D E with c1 | c2 | c3
    · have u1 : (GeoLib.cong A C D F) := by
        have h_er_0 : GeoLib.eqratio A B D E A C D F := h1
        unfold GeoLib.eqratio at h_er_0
        have h_cg_ : GeoLib.cong A B D E := by
          unfold GeoLib.cong at ⊢ c1
          linear_combination (1 : ℝ) * c1
        have h_res_ := GeoLib.Builtins.eq_of_eqratio_cong_left h1 h_cg_ (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h2))
        first | exact h_res_ | exact h_res_.symm
      have u2 : (GeoLib.congtri A B C D E F) := (GeoLib.Statements.congruent_triangle_judgment_sas A B C D E F h3 c1 h2 u1)
      have u3 : (GeoLib.simtri A B C D E F) := GeoLib.Builtins.congtri_simtri u2
      exact u3
    · obtain ⟨P, h_P_1, h_P_2, h_P_3⟩ := GeoLib.Builtins.exists_point_on_ray_len A B D E (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h2)) (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h2))
      obtain ⟨Q, h_Q_1, h_Q_2, h_Q_3⟩ := GeoLib.Builtins.exists_point_on_ray_len A C D F (GeoLib.Builtins.eqangle_ne_23 h2) (GeoLib.Builtins.eqangle_ne_56 h2)
      have s0a : (GeoLib.gt (EuclidGeom.segLen A B) (EuclidGeom.segLen A P)) := by
        have h_ci_0 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_P_1))
        have h_ci_1 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_P_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h2))))
        have h_diff : ((EuclidGeom.segLen A B) - (EuclidGeom.segLen A P)) = ((EuclidGeom.segLen A B) - (EuclidGeom.segLen D E)) := by
          unfold GeoLib.cong at h_P_2
          linear_combination (-1 : ℝ) * h_P_2
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos c2)
      have s0b : (GeoLib.between A P B) := (GeoLib.Statements.ray_shorter_between A P B (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B P h_P_1).1)) (GeoLib.Builtins.not_between_of_onRay h_P_1) s0a (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_P_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h2)))))
      have s0f : (GeoLib.gt (EuclidGeom.segLen D F) (0 : ℝ)) := by
        have h_ci_0 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_Q_1))
        have h_ci_1 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_Q_2 (GeoLib.Builtins.eqangle_ne_56 h2)))
        have h_diff : ((EuclidGeom.segLen D F) - (0 : ℝ)) = ((EuclidGeom.segLen A Q) - (0 : ℝ)) := by
          unfold GeoLib.cong at h_Q_2
          linear_combination (-1 : ℝ) * h_Q_2
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos h_ci_1)
      have s0e : (GeoLib.gt (EuclidGeom.segLen A C) (EuclidGeom.segLen D F)) := (GeoLib.Statements.eqratio_gt_transfer A B D E A C D F h1 c2 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.eqangle_ne_56 h2)))
      have s0c : (GeoLib.gt (EuclidGeom.segLen A C) (EuclidGeom.segLen A Q)) := by
        have h_ci_0 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_Q_1))
        have h_ci_1 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_Q_2 (GeoLib.Builtins.eqangle_ne_56 h2)))
        have h_diff : ((EuclidGeom.segLen A C) - (EuclidGeom.segLen A Q)) = ((EuclidGeom.segLen A C) - (EuclidGeom.segLen D F)) := by
          unfold GeoLib.cong at h_Q_2
          linear_combination (-1 : ℝ) * h_Q_2
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos s0e)
      have s0d : (GeoLib.between A Q C) := (GeoLib.Statements.ray_shorter_between A Q C (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A C Q h_Q_1).1)) (GeoLib.Builtins.not_between_of_onRay h_Q_1) s0c (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_Q_2 (GeoLib.Builtins.eqangle_ne_56 h2))))
      have s1 : (GeoLib.eqangle B A C P A Q) := ((GeoLib.Builtins.eqangle_onRay_both h_P_1 (Ne.symm (GeoLib.Builtins.cong_ne_left h_P_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h2)))) h_Q_1 (Ne.symm (GeoLib.Builtins.cong_ne_left h_Q_2 (GeoLib.Builtins.eqangle_ne_56 h2))) (GeoLib.Builtins.eqangle_ne_12 h2) (Ne.symm (GeoLib.Builtins.eqangle_ne_23 h2))).symm)
      have s2 : (GeoLib.eqangle E D F P A Q) := by
        refine ⟨(GeoLib.Builtins.eqangle_ne_45 h2), (GeoLib.Builtins.eqangle_ne_56 h2), (Ne.symm (GeoLib.Builtins.cong_ne_left h_P_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h2)))), (GeoLib.Builtins.cong_ne_left h_Q_2 (GeoLib.Builtins.eqangle_ne_56 h2)), ?_⟩
        have s1 := GeoLib.Builtins.eqangle_eq s1
        have h2 := GeoLib.Builtins.eqangle_eq h2
        linear_combination (1 : ℝ) * s1 + (-1 : ℝ) * h2
      have s3 : (GeoLib.congtri A P Q D E F) := (GeoLib.Statements.congruent_triangle_judgment_sas A P Q D E F (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 h3) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A C Q h_Q_1).1))) (GeoLib.Builtins.cong_ne_left h_Q_2 (GeoLib.Builtins.eqangle_ne_56 h2)))))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B P h_P_1).1))) (GeoLib.Builtins.cong_ne_left h_P_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h2)))))) h_P_2 (GeoLib.Builtins.eqangle_symm s2) h_Q_2)
      have s3a : (((EuclidGeom.segLen A P) + (EuclidGeom.segLen P B)) = (EuclidGeom.segLen A B)) := (GeoLib.Statements.segment_sum_split A P B (GeoLib.Builtins.between_to_inclusive s0b))
      have s3b : (((EuclidGeom.segLen A Q) + (EuclidGeom.segLen Q C)) = (EuclidGeom.segLen A C)) := (GeoLib.Statements.segment_sum_split A Q C (GeoLib.Builtins.between_to_inclusive s0d))
      have s4 : (GeoLib.eqratio A P A Q B P C Q) := by
        have h_er_0 : GeoLib.eqratio A B D E A C D F := h1
        unfold GeoLib.eqratio at h_er_0
        have h_ci_2 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_P_1))
        have h_ci_3 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_P_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h2))))
        have h_ci_4 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_Q_1))
        have h_ci_5 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_Q_2 (GeoLib.Builtins.eqangle_ne_56 h2)))
        unfold GeoLib.eqratio
        have h_ms_0 := h_P_2
        unfold GeoLib.cong at h_ms_0
        have h_ms_1 := h_Q_2
        unfold GeoLib.cong at h_ms_1
        have h_ms_2 := s3a
        try rw [GeoLib.Builtins.segLen_comm P B] at h_ms_2
        have h_ms_3 := s3b
        try rw [GeoLib.Builtins.segLen_comm Q C] at h_ms_3
        try rw [← h_ms_0]
        try rw [← h_ms_1]
        try rw [← h_ms_2]
        try rw [← h_ms_3]
        try rw [← h_ms_0]
        try rw [← h_ms_1]
        try rw [← h_ms_2]
        try rw [← h_ms_3]
        have h_mc_0 := h_er_0
        try rw [← h_ms_0] at h_mc_0
        try rw [← h_ms_1] at h_mc_0
        try rw [← h_ms_2] at h_mc_0
        try rw [← h_ms_3] at h_mc_0
        try rw [← h_ms_0] at h_mc_0
        try rw [← h_ms_1] at h_mc_0
        try rw [← h_ms_2] at h_mc_0
        try rw [← h_ms_3] at h_mc_0
        linear_combination -h_mc_0
      have s5 : (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf P Q)) := (GeoLib.Builtins.para_strict_symm (proof_parallel_judgment_ratio_segments A B C P Q (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.congtri_ncoll_left s3)) s0b s0d (GeoLib.Builtins.eqratio_alt s4) h3))
      have s6 : (GeoLib.simtri A B C A P Q) := (proof_parallel_cut_triangle_similar A B C P Q (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B P h_P_1).1)) (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A C Q h_Q_1).1)) (GeoLib.Builtins.para_strict_symm s5) h3)
      have s7 : (GeoLib.simtri A B C D E F) := GeoLib.Builtins.simtri_trans s6 (GeoLib.Builtins.congtri_simtri s3)
      exact s7
    · obtain ⟨P2, h_P2_1, h_P2_2, h_P2_3⟩ := GeoLib.Builtins.exists_point_on_ray_len D E A B (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h2)) (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h2))
      obtain ⟨Q2, h_Q2_1, h_Q2_2, h_Q2_3⟩ := GeoLib.Builtins.exists_point_on_ray_len D F A C (GeoLib.Builtins.eqangle_ne_56 h2) (GeoLib.Builtins.eqangle_ne_23 h2)
      have v0a : (GeoLib.gt (EuclidGeom.segLen D E) (EuclidGeom.segLen D P2)) := by
        have h_ci_0 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_P2_1))
        have h_ci_1 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_P2_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h2))))
        have h_ci_2 := (GeoLib.Builtins.cong_symm h_P2_2)
        have h_diff : ((EuclidGeom.segLen D E) - (EuclidGeom.segLen D P2)) = ((EuclidGeom.segLen D E) - (EuclidGeom.segLen A B)) := by
          unfold GeoLib.cong at h_ci_2
          linear_combination (1 : ℝ) * h_ci_2
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos c3)
      have v0b : (GeoLib.between D P2 E) := (GeoLib.Statements.ray_shorter_between D P2 E (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward D E P2 h_P2_1).1)) (GeoLib.Builtins.not_between_of_onRay h_P2_1) v0a (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_P2_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h2)))))
      have v0e : (GeoLib.gt (EuclidGeom.segLen D F) (EuclidGeom.segLen A C)) := (GeoLib.Statements.eqratio_gt_transfer D E A B D F A C (GeoLib.Builtins.eqratio_flip h1) c3 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.eqangle_ne_23 h2)))
      have v0c : (GeoLib.gt (EuclidGeom.segLen D F) (EuclidGeom.segLen D Q2)) := by
        have h_ci_0 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_Q2_1))
        have h_ci_1 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_Q2_2 (GeoLib.Builtins.eqangle_ne_23 h2)))
        have h_ci_2 := (GeoLib.Builtins.cong_symm h_Q2_2)
        have h_diff : ((EuclidGeom.segLen D F) - (EuclidGeom.segLen D Q2)) = ((EuclidGeom.segLen D F) - (EuclidGeom.segLen A C)) := by
          unfold GeoLib.cong at h_ci_2
          linear_combination (1 : ℝ) * h_ci_2
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos v0e)
      have v0d : (GeoLib.between D Q2 F) := (GeoLib.Statements.ray_shorter_between D Q2 F (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward D F Q2 h_Q2_1).1)) (GeoLib.Builtins.not_between_of_onRay h_Q2_1) v0c (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_Q2_2 (GeoLib.Builtins.eqangle_ne_23 h2))))
      have v1 : (GeoLib.eqangle E D F P2 D Q2) := ((GeoLib.Builtins.eqangle_onRay_both h_P2_1 (Ne.symm (GeoLib.Builtins.cong_ne_left h_P2_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h2)))) h_Q2_1 (Ne.symm (GeoLib.Builtins.cong_ne_left h_Q2_2 (GeoLib.Builtins.eqangle_ne_23 h2))) (GeoLib.Builtins.eqangle_ne_45 h2) (Ne.symm (GeoLib.Builtins.eqangle_ne_56 h2))).symm)
      have v2 : (GeoLib.eqangle B A C P2 D Q2) := by
        refine ⟨(GeoLib.Builtins.eqangle_ne_12 h2), (GeoLib.Builtins.eqangle_ne_23 h2), (Ne.symm (GeoLib.Builtins.cong_ne_left h_P2_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h2)))), (GeoLib.Builtins.cong_ne_left h_Q2_2 (GeoLib.Builtins.eqangle_ne_23 h2)), ?_⟩
        have v1 := GeoLib.Builtins.eqangle_eq v1
        have h2 := GeoLib.Builtins.eqangle_eq h2
        linear_combination (1 : ℝ) * v1 + (1 : ℝ) * h2
      have v3 : (GeoLib.congtri A B C D P2 Q2) := (GeoLib.Statements.congruent_triangle_judgment_sas A B C D P2 Q2 h3 (GeoLib.Builtins.cong_symm h_P2_2) v2 (GeoLib.Builtins.cong_symm h_Q2_2))
      have v3a : (((EuclidGeom.segLen D P2) + (EuclidGeom.segLen P2 E)) = (EuclidGeom.segLen D E)) := (GeoLib.Statements.segment_sum_split D P2 E (GeoLib.Builtins.between_to_inclusive v0b))
      have v3b : (((EuclidGeom.segLen D Q2) + (EuclidGeom.segLen Q2 F)) = (EuclidGeom.segLen D F)) := (GeoLib.Statements.segment_sum_split D Q2 F (GeoLib.Builtins.between_to_inclusive v0d))
      have v4 : (GeoLib.eqratio D P2 D Q2 E P2 F Q2) := by
        have h_er_0 : GeoLib.eqratio A B D E A C D F := h1
        unfold GeoLib.eqratio at h_er_0
        have h_ci_2 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_P2_1))
        have h_ci_3 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_P2_2 (Ne.symm (GeoLib.Builtins.eqangle_ne_12 h2))))
        have h_ci_4 := (GeoLib.Builtins.cong_symm h_P2_2)
        have h_ci_5 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_Q2_1))
        have h_ci_6 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_Q2_2 (GeoLib.Builtins.eqangle_ne_23 h2)))
        have h_ci_7 := (GeoLib.Builtins.cong_symm h_Q2_2)
        unfold GeoLib.eqratio
        have h_ms_0 := h_ci_4
        unfold GeoLib.cong at h_ms_0
        have h_ms_1 := h_ci_7
        unfold GeoLib.cong at h_ms_1
        have h_ms_2 := v3a
        try rw [GeoLib.Builtins.segLen_comm P2 E] at h_ms_2
        have h_ms_3 := v3b
        try rw [GeoLib.Builtins.segLen_comm Q2 F] at h_ms_3
        try rw [h_ms_0]
        try rw [h_ms_1]
        try rw [← h_ms_2]
        try rw [← h_ms_3]
        try rw [h_ms_0]
        try rw [h_ms_1]
        try rw [← h_ms_2]
        try rw [← h_ms_3]
        have h_mc_0 := h_er_0
        try rw [h_ms_0] at h_mc_0
        try rw [h_ms_1] at h_mc_0
        try rw [← h_ms_2] at h_mc_0
        try rw [← h_ms_3] at h_mc_0
        try rw [h_ms_0] at h_mc_0
        try rw [h_ms_1] at h_mc_0
        try rw [← h_ms_2] at h_mc_0
        try rw [← h_ms_3] at h_mc_0
        linear_combination h_mc_0
      have v5 : (GeoLib.para_strict (EuclidGeom.lineOf E F) (EuclidGeom.lineOf P2 Q2)) := (GeoLib.Builtins.para_strict_symm (proof_parallel_judgment_ratio_segments D E F P2 Q2 (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.congtri_ncoll_right v3)) v0b v0d (GeoLib.Builtins.eqratio_alt v4) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.congtri_ncoll_right v3)) (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward D F Q2 h_Q2_1).1)) (GeoLib.Builtins.eqangle_ne_56 h2))))) (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward D E P2 h_P2_1).1)) (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h2)))))))
      have v6 : (GeoLib.simtri D E F D P2 Q2) := (proof_parallel_cut_triangle_similar D E F P2 Q2 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward D E P2 h_P2_1).1)) (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward D F Q2 h_Q2_1).1)) (GeoLib.Builtins.para_strict_symm v5) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.congtri_ncoll_right v3)) (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward D F Q2 h_Q2_1).1)) (GeoLib.Builtins.eqangle_ne_56 h2))))) (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward D E P2 h_P2_1).1)) (Ne.symm (GeoLib.Builtins.eqangle_ne_45 h2))))))
      have v7 : (GeoLib.simtri A B C D E F) := GeoLib.Builtins.simtri_trans (GeoLib.Builtins.congtri_simtri v3) (GeoLib.Builtins.simtri_symm v6)
      exact v7

theorem proof_similar_triangle_judgment_sss {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt)
    (h1 : (GeoLib.eqratio A B D E B C E F))
    (h2 : (GeoLib.eqratio B C E F A C D F))
    (h3 : (GeoLib.ncoll A B C))
    (h4 : (GeoLib.gt (EuclidGeom.segLen D E) (0 : ℝ)))
    : (GeoLib.simtri A B C D E F) := by
    rcases GeoLib.Builtins.segLen_trichotomy A B D E with c1 | c2 | c3
    · have u1 : (GeoLib.cong B C E F) := by
        have h_er_0 : GeoLib.eqratio A B D E B C E F := h1
        unfold GeoLib.eqratio at h_er_0
        have h_cg_ : GeoLib.cong A B D E := by
          unfold GeoLib.cong at ⊢ c1
          linear_combination (1 : ℝ) * c1
        have h_res_ := GeoLib.Builtins.eq_of_eqratio_cong_left h1 h_cg_ (GeoLib.Builtins.gt_segLen_zero_ne h4)
        first | exact h_res_ | exact h_res_.symm
      have u2 : (GeoLib.cong A C D F) := by
        have h_er_0 : GeoLib.eqratio B C E F A C D F := h2
        unfold GeoLib.eqratio at h_er_0
        have h_cg_ : GeoLib.cong B C E F := by
          unfold GeoLib.cong at ⊢ u1
          linear_combination (1 : ℝ) * u1
        have h_res_ := GeoLib.Builtins.eq_of_eqratio_cong_left h2 h_cg_ (GeoLib.Builtins.cong_ne_right u1 (GeoLib.Builtins.ncoll_ne_23 h3))
        first | exact h_res_ | exact h_res_.symm
      have u3 : (GeoLib.congtri A B C D E F) := (proof_congruent_triangle_judgment_sss A B C D E F h3 c1 u1 u2)
      have u4 : (GeoLib.simtri A B C D E F) := GeoLib.Builtins.congtri_simtri u3
      exact u4
    · obtain ⟨G, h_G_1, h_G_2, h_G_3⟩ := GeoLib.Builtins.exists_point_on_ray_len A B D E (GeoLib.Builtins.ncoll_ne_12 h3) (GeoLib.Builtins.gt_segLen_zero_ne h4)
      obtain ⟨pl, h_pl_1, h_pl_2⟩ := GeoLib.Builtins.exists_parallel_through G (EuclidGeom.lineOf B C) (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.ncoll_ne_23 h3))
      have k1 : (¬ (GeoLib.para (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B C))) := (GeoLib.Builtins.not_para_line_comm_right (GeoLib.Builtins.not_para_line_comm_left (proof_triangle_sides_not_parallel C A B (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h3)))))
      obtain ⟨H, h_H_1, h_H_2⟩ := GeoLib.Builtins.exists_intersection_lines (EuclidGeom.lineOf A C) pl (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.ncoll_ne_13 h3)) (GeoLib.Builtins.validLine_of_onLine h_pl_1) (GeoLib.Builtins.not_para_lineOf_comm_left (GeoLib.Builtins.not_para_of_para_ncoll h_pl_2 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3))))
      have s0a : (GeoLib.gt (EuclidGeom.segLen A B) (EuclidGeom.segLen A G)) := by
        have h_ci_0 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_G_1))
        have h_ci_1 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_G_2 (GeoLib.Builtins.gt_segLen_zero_ne h4)))
        have h_diff : ((EuclidGeom.segLen A B) - (EuclidGeom.segLen A G)) = ((EuclidGeom.segLen A B) - (EuclidGeom.segLen D E)) := by
          unfold GeoLib.cong at h_G_2
          linear_combination (-1 : ℝ) * h_G_2
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos c2)
      have s0b : (GeoLib.between A G B) := (GeoLib.Statements.ray_shorter_between A G B (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B G h_G_1).1)) (GeoLib.Builtins.not_between_of_onRay h_G_1) s0a (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_G_2 (GeoLib.Builtins.gt_segLen_zero_ne h4))))
      have x0 : (¬ (GeoLib.same_point B G)) := (Ne.symm (GeoLib.Statements.between_right_distinct A G B s0b))
      have x1 : (GeoLib.gt (EuclidGeom.segLen B G) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B G (Ne.symm (GeoLib.Builtins.between_ne_23 s0b)))
      have t1 : (GeoLib.simtri A B C A G H) := (proof_parallel_cut_triangle_similar A B C G H (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B G h_G_1).1)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_H_1)) (GeoLib.Builtins.para_strict_of_para_lineOf_ncoll h_pl_1 h_H_2 (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h3)) s0b)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_H_1))) h_pl_2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3))) (GeoLib.Builtins.between_symm s0b)))))) h3)
      have t2 : (GeoLib.cong A H D F) := by
        have h_sr_0 := GeoLib.Statements.similar_triangle_property_ratio A B C A G H t1
        have h_sr_0_0 := h_sr_0.1
        unfold GeoLib.eqratio at h_sr_0_0
        have h_sr_0_1 := h_sr_0.2.1
        unfold GeoLib.eqratio at h_sr_0_1
        have h_sr_0_2 := h_sr_0.2.2
        unfold GeoLib.eqratio at h_sr_0_2
        have h_er_7 : GeoLib.eqratio A B D E B C E F := h1
        unfold GeoLib.eqratio at h_er_7
        have h_er_9 : GeoLib.eqratio B C E F A C D F := h2
        unfold GeoLib.eqratio at h_er_9
        have h_ci_11 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_G_1))
        have h_ci_12 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_G_2 (GeoLib.Builtins.gt_segLen_zero_ne h4)))
        have h_pnz_13_eq := h_er_7
        have h_pnz_13_c := (_root_.ne_of_gt h4)
        have h_pnz_13_d := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h3)))
        have h_pnz_13_mul := mul_ne_zero h_pnz_13_c h_pnz_13_d
        rw [← h_pnz_13_eq] at h_pnz_13_mul
        have h_pnz_18_eq := h_er_9
        have h_pnz_18_c := (right_ne_zero_of_mul h_pnz_13_mul)
        have h_pnz_18_d := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 h3)))
        have h_pnz_18_mul := mul_ne_zero h_pnz_18_c h_pnz_18_d
        rw [← h_pnz_18_eq] at h_pnz_18_mul
        have h_erc_23 : ((EuclidGeom.segLen A B) * (EuclidGeom.segLen D F)) = ((EuclidGeom.segLen D E) * (EuclidGeom.segLen A C)) := by
          have h_e1_ := h_er_7
          have h_e2_ := h_er_9
          have h_nf1_ := (right_ne_zero_of_mul h_pnz_13_mul)
          have h_nf2_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h3)))
          have h_prod_ := congrArg₂ (· * ·) h_e1_ h_e2_
          apply mul_left_cancel₀ h_nf1_
          apply mul_left_cancel₀ h_nf2_
          linear_combination h_prod_
        unfold GeoLib.cong
        apply mul_left_cancel₀ (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h3)))
        have h_sub_eq_ := h_G_2
        unfold GeoLib.cong at h_sub_eq_
        try rw [h_sub_eq_]
        have h_sc_0 := h_sr_0_2
        try rw [h_sub_eq_] at h_sc_0
        have h_sc_1 := h_erc_23
        try rw [h_sub_eq_] at h_sc_1
        linear_combination -h_sc_0 + -h_sc_1
      have t3 : (GeoLib.cong E F G H) := by
        have h_sr_0 := GeoLib.Statements.similar_triangle_property_ratio A B C A G H t1
        have h_sr_0_0 := h_sr_0.1
        unfold GeoLib.eqratio at h_sr_0_0
        have h_sr_0_1 := h_sr_0.2.1
        unfold GeoLib.eqratio at h_sr_0_1
        have h_sr_0_2 := h_sr_0.2.2
        unfold GeoLib.eqratio at h_sr_0_2
        have h_er_7 : GeoLib.eqratio A B D E B C E F := h1
        unfold GeoLib.eqratio at h_er_7
        have h_er_9 : GeoLib.eqratio B C E F A C D F := h2
        unfold GeoLib.eqratio at h_er_9
        have h_ci_11 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_G_1))
        have h_ci_12 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_G_2 (GeoLib.Builtins.gt_segLen_zero_ne h4)))
        have h_pnz_13_eq := h_er_7
        have h_pnz_13_c := (_root_.ne_of_gt h4)
        have h_pnz_13_d := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h3)))
        have h_pnz_13_mul := mul_ne_zero h_pnz_13_c h_pnz_13_d
        rw [← h_pnz_13_eq] at h_pnz_13_mul
        have h_erc_18 : ((EuclidGeom.segLen A B) * (EuclidGeom.segLen D F)) = ((EuclidGeom.segLen D E) * (EuclidGeom.segLen A C)) := by
          have h_e1_ := h_er_7
          have h_e2_ := h_er_9
          have h_nf1_ := (right_ne_zero_of_mul h_pnz_13_mul)
          have h_nf2_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h3)))
          have h_prod_ := congrArg₂ (· * ·) h_e1_ h_e2_
          apply mul_left_cancel₀ h_nf1_
          apply mul_left_cancel₀ h_nf2_
          linear_combination h_prod_
        unfold GeoLib.cong
        apply mul_left_cancel₀ (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h3)))
        have h_sub_eq_ := h_G_2
        unfold GeoLib.cong at h_sub_eq_
        try rw [h_sub_eq_]
        have h_sc_0 := h_sr_0_0
        try rw [h_sub_eq_] at h_sc_0
        have h_sc_1 := h_er_7
        try rw [h_sub_eq_] at h_sc_1
        linear_combination -h_sc_0 + h_sc_1
      have t4 : (GeoLib.congtri A G H D E F) := (proof_congruent_triangle_judgment_sss A G H D E F (GeoLib.Builtins.simtri_ncoll_right t1) h_G_2 (GeoLib.Builtins.cong_symm t3) t2)
      have t5 : (GeoLib.simtri A B C D E F) := GeoLib.Builtins.simtri_trans t1 (GeoLib.Builtins.congtri_simtri t4)
      exact t5
    · obtain ⟨G2, h_G2_1, h_G2_2, h_G2_3⟩ := GeoLib.Builtins.exists_point_on_ray_len A B D E (GeoLib.Builtins.ncoll_ne_12 h3) (GeoLib.Builtins.gt_segLen_zero_ne h4)
      obtain ⟨pl2, h_pl2_1, h_pl2_2⟩ := GeoLib.Builtins.exists_parallel_through G2 (EuclidGeom.lineOf B C) (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.ncoll_ne_23 h3))
      have k2 : (¬ (GeoLib.para (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B C))) := (GeoLib.Builtins.not_para_line_comm_right (GeoLib.Builtins.not_para_line_comm_left (proof_triangle_sides_not_parallel C A B (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h3)))))
      obtain ⟨H2, h_H2_1, h_H2_2⟩ := GeoLib.Builtins.exists_intersection_lines (EuclidGeom.lineOf A C) pl2 (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.ncoll_ne_13 h3)) (GeoLib.Builtins.validLine_of_onLine h_pl2_1) (GeoLib.Builtins.not_para_lineOf_comm_left (GeoLib.Builtins.not_para_of_para_ncoll h_pl2_2 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3))))
      have v0a : (GeoLib.gt (EuclidGeom.segLen A G2) (EuclidGeom.segLen A B)) := by
        have h_ci_0 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_G2_1))
        have h_ci_1 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_G2_2 (GeoLib.Builtins.gt_segLen_zero_ne h4)))
        have h_diff : ((EuclidGeom.segLen A G2) - (EuclidGeom.segLen A B)) = ((EuclidGeom.segLen D E) - (EuclidGeom.segLen A B)) := by
          unfold GeoLib.cong at h_G2_2
          linear_combination (1 : ℝ) * h_G2_2
        exact GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos c3)
      have v0b : (GeoLib.between A B G2) := (GeoLib.Statements.ray_shorter_between A B G2 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B G2 h_G2_1).1))) (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_G2_1)) v0a (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h3)))
      have y0 : (¬ (GeoLib.same_point B G2)) := (GeoLib.Statements.between_right_distinct A B G2 v0b)
      have y1 : (GeoLib.gt (EuclidGeom.segLen B G2) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B G2 (GeoLib.Builtins.between_ne_23 v0b))
      have w1 : (GeoLib.simtri A B C A G2 H2) := (proof_parallel_cut_triangle_similar A B C G2 H2 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B G2 h_G2_1).1)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_H2_1)) (GeoLib.Builtins.para_strict_of_para_lineOf_ncoll h_pl2_1 h_H2_2 (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h3)) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B G2 h_G2_1).1))) (GeoLib.Builtins.cong_ne_left h_G2_2 (GeoLib.Builtins.gt_segLen_zero_ne h4)))))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_of_onLine_lineOf h_H2_1))) h_pl2_2 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 ((GeoLib.Statements.onRay_collinear_forward A B G2 h_G2_1).1)))) (GeoLib.Builtins.between_ne_23 v0b)))))) h3)
      have w2 : (GeoLib.cong A H2 D F) := by
        have h_sr_0 := GeoLib.Statements.similar_triangle_property_ratio A B C A G2 H2 w1
        have h_sr_0_0 := h_sr_0.1
        unfold GeoLib.eqratio at h_sr_0_0
        have h_sr_0_1 := h_sr_0.2.1
        unfold GeoLib.eqratio at h_sr_0_1
        have h_sr_0_2 := h_sr_0.2.2
        unfold GeoLib.eqratio at h_sr_0_2
        have h_er_7 : GeoLib.eqratio A B D E B C E F := h1
        unfold GeoLib.eqratio at h_er_7
        have h_er_9 : GeoLib.eqratio B C E F A C D F := h2
        unfold GeoLib.eqratio at h_er_9
        have h_ci_11 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_G2_1))
        have h_ci_12 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_G2_2 (GeoLib.Builtins.gt_segLen_zero_ne h4)))
        have h_pnz_13_eq := h_er_7
        have h_pnz_13_c := (_root_.ne_of_gt h4)
        have h_pnz_13_d := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h3)))
        have h_pnz_13_mul := mul_ne_zero h_pnz_13_c h_pnz_13_d
        rw [← h_pnz_13_eq] at h_pnz_13_mul
        have h_pnz_18_eq := h_er_9
        have h_pnz_18_c := (right_ne_zero_of_mul h_pnz_13_mul)
        have h_pnz_18_d := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 h3)))
        have h_pnz_18_mul := mul_ne_zero h_pnz_18_c h_pnz_18_d
        rw [← h_pnz_18_eq] at h_pnz_18_mul
        have h_erc_23 : ((EuclidGeom.segLen A B) * (EuclidGeom.segLen D F)) = ((EuclidGeom.segLen D E) * (EuclidGeom.segLen A C)) := by
          have h_e1_ := h_er_7
          have h_e2_ := h_er_9
          have h_nf1_ := (right_ne_zero_of_mul h_pnz_13_mul)
          have h_nf2_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h3)))
          have h_prod_ := congrArg₂ (· * ·) h_e1_ h_e2_
          apply mul_left_cancel₀ h_nf1_
          apply mul_left_cancel₀ h_nf2_
          linear_combination h_prod_
        unfold GeoLib.cong
        apply mul_left_cancel₀ (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h3)))
        have h_sub_eq_ := h_G2_2
        unfold GeoLib.cong at h_sub_eq_
        try rw [h_sub_eq_]
        have h_sc_0 := h_sr_0_2
        try rw [h_sub_eq_] at h_sc_0
        have h_sc_1 := h_erc_23
        try rw [h_sub_eq_] at h_sc_1
        linear_combination -h_sc_0 + -h_sc_1
      have w3 : (GeoLib.cong E F G2 H2) := by
        have h_sr_0 := GeoLib.Statements.similar_triangle_property_ratio A B C A G2 H2 w1
        have h_sr_0_0 := h_sr_0.1
        unfold GeoLib.eqratio at h_sr_0_0
        have h_sr_0_1 := h_sr_0.2.1
        unfold GeoLib.eqratio at h_sr_0_1
        have h_sr_0_2 := h_sr_0.2.2
        unfold GeoLib.eqratio at h_sr_0_2
        have h_er_7 : GeoLib.eqratio A B D E B C E F := h1
        unfold GeoLib.eqratio at h_er_7
        have h_er_9 : GeoLib.eqratio B C E F A C D F := h2
        unfold GeoLib.eqratio at h_er_9
        have h_ci_11 := (GeoLib.Builtins.not_between_symm (GeoLib.Builtins.not_between_of_onRay h_G2_1))
        have h_ci_12 := (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.cong_ne_left h_G2_2 (GeoLib.Builtins.gt_segLen_zero_ne h4)))
        have h_pnz_13_eq := h_er_7
        have h_pnz_13_c := (_root_.ne_of_gt h4)
        have h_pnz_13_d := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h3)))
        have h_pnz_13_mul := mul_ne_zero h_pnz_13_c h_pnz_13_d
        rw [← h_pnz_13_eq] at h_pnz_13_mul
        have h_erc_18 : ((EuclidGeom.segLen A B) * (EuclidGeom.segLen D F)) = ((EuclidGeom.segLen D E) * (EuclidGeom.segLen A C)) := by
          have h_e1_ := h_er_7
          have h_e2_ := h_er_9
          have h_nf1_ := (right_ne_zero_of_mul h_pnz_13_mul)
          have h_nf2_ := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h3)))
          have h_prod_ := congrArg₂ (· * ·) h_e1_ h_e2_
          apply mul_left_cancel₀ h_nf1_
          apply mul_left_cancel₀ h_nf2_
          linear_combination h_prod_
        unfold GeoLib.cong
        apply mul_left_cancel₀ (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h3)))
        have h_sub_eq_ := h_G2_2
        unfold GeoLib.cong at h_sub_eq_
        try rw [h_sub_eq_]
        have h_sc_0 := h_sr_0_0
        try rw [h_sub_eq_] at h_sc_0
        have h_sc_1 := h_er_7
        try rw [h_sub_eq_] at h_sc_1
        linear_combination -h_sc_0 + h_sc_1
      have w4 : (GeoLib.congtri A G2 H2 D E F) := (proof_congruent_triangle_judgment_sss A G2 H2 D E F (GeoLib.Builtins.simtri_ncoll_right w1) h_G2_2 (GeoLib.Builtins.cong_symm w3) w2)
      have w5 : (GeoLib.simtri A B C D E F) := GeoLib.Builtins.simtri_trans w1 (GeoLib.Builtins.congtri_simtri w4)
      exact w5

theorem proof_stewart_theorem {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt)
    (h1 : (GeoLib.between B D C))
    : (((((EuclidGeom.segLen A B) ^ (2 : ℕ)) * (EuclidGeom.segLen D C)) + (((EuclidGeom.segLen A C) ^ (2 : ℕ)) * (EuclidGeom.segLen B D))) = ((((EuclidGeom.segLen B D) * (EuclidGeom.segLen D C)) + ((EuclidGeom.segLen A D) ^ (2 : ℕ))) * (EuclidGeom.segLen B C))) := by
    by_cases h_em : (GeoLib.coll A B C)
    · have c1 := h_em
      have a1 : (((((EuclidGeom.segLen A B) ^ (2 : ℕ)) * (EuclidGeom.segLen D C)) + (((EuclidGeom.segLen A C) ^ (2 : ℕ)) * (EuclidGeom.segLen B D))) = ((((EuclidGeom.segLen B D) * (EuclidGeom.segLen D C)) + ((EuclidGeom.segLen A D) ^ (2 : ℕ))) * (EuclidGeom.segLen B C))) := (proof_stewart_collinear A B C D h1 c1)
      exact a1
    · have c2 := h_em
      have s1 : (¬ (GeoLib.same_point B D)) := (GeoLib.Statements.between_left_distinct B D C h1)
      have s2 : (GeoLib.gt (EuclidGeom.segLen B D) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B D (GeoLib.Builtins.between_ne_12 h1))
      have s3 : (¬ (GeoLib.same_point C D)) := (Ne.symm (GeoLib.Statements.between_right_distinct B D C h1))
      have s4 : (GeoLib.gt (EuclidGeom.segLen C D) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length C D (Ne.symm (GeoLib.Builtins.between_ne_23 h1)))
      have s5 : (GeoLib.ncoll A B D) := (proof_collinear_point_off_line B D A A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left c2 h1))) (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 c2)))
      have s6 : (GeoLib.ncoll A C D) := (proof_collinear_point_off_line C D A A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_23 c2) (GeoLib.Builtins.between_symm h1)))) (GeoLib.Builtins.coll_refl_13 A C) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 c2)))
      have s7 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = ((((EuclidGeom.segLen B D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D A) ^ (2 : ℕ))) + (-((((GeoLib.cosDeg (EuclidGeom.angMeasure B D A)) * (EuclidGeom.segLen B D)) * (EuclidGeom.segLen D A)) * (2 : ℝ))))) := (proof_law_of_cosines A B D s5)
      have s8 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = ((((EuclidGeom.segLen C D) ^ (2 : ℕ)) + ((EuclidGeom.segLen D A) ^ (2 : ℕ))) + (-((((GeoLib.cosDeg (EuclidGeom.angMeasure C D A)) * (EuclidGeom.segLen C D)) * (EuclidGeom.segLen D A)) * (2 : ℝ))))) := (proof_law_of_cosines A C D s6)
      have s9 : ((GeoLib.cosDeg (EuclidGeom.angMeasure A D B)) = (-(GeoLib.cosDeg (EuclidGeom.angMeasure A D C)))) := (GeoLib.Statements.trig_supplementary_def_c2 A D B C (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 c2) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll h1))))) h1)
      have s10 : (((EuclidGeom.segLen B D) + (EuclidGeom.segLen D C)) = (EuclidGeom.segLen B C)) := (GeoLib.Statements.segment_sum_split B D C (GeoLib.Builtins.between_to_inclusive h1))
      have s11 : (((((EuclidGeom.segLen A B) ^ (2 : ℕ)) * (EuclidGeom.segLen D C)) + (((EuclidGeom.segLen A C) ^ (2 : ℕ)) * (EuclidGeom.segLen B D))) = ((((EuclidGeom.segLen B D) * (EuclidGeom.segLen D C)) + ((EuclidGeom.segLen A D) ^ (2 : ℕ))) * (EuclidGeom.segLen B C))) := by
        have h_sub_eq_ := s9
        try rw [GeoLib.Builtins.segLen_comm D C]
        try rw [h_sub_eq_]
        have h_sc_0 := s7
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        try rw [GeoLib.Builtins.angMeasure_comm B D A] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        have h_sc_1 := s8
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_1
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at h_sc_1
        try rw [h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_1
        try rw [GeoLib.Builtins.angMeasure_comm C D A] at h_sc_1
        have h_sc_2 := s10
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_2
        try rw [h_sub_eq_] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm D C] at h_sc_2
        try rw [GeoLib.Builtins.segLen_comm D C]
        linear_combination ((EuclidGeom.segLen C D)) * h_sc_0 + ((EuclidGeom.segLen B D)) * h_sc_1 + (((EuclidGeom.segLen C D) * (EuclidGeom.segLen B D)) + ((EuclidGeom.segLen A D) * (EuclidGeom.segLen A D))) * h_sc_2
      exact s11

theorem proof_power_of_point_secant_interior {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (A : Pt) (B : Pt) (C : Pt) (D : Pt) (O : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle A W))
    (h3 : (GeoLib.onCircle B W))
    (h4 : (GeoLib.onCircle C W))
    (h5 : (GeoLib.onCircle D W))
    (h6 : (GeoLib.coll P A B))
    (h7 : (GeoLib.coll P C D))
    (h8 : (GeoLib.between A P B))
    (h9 : (GeoLib.between C P D))
    : (((EuclidGeom.segLen P A) * (EuclidGeom.segLen P B)) = ((EuclidGeom.segLen P C) * (EuclidGeom.segLen P D))) := by
    have w1 : (((((EuclidGeom.segLen O A) ^ (2 : ℕ)) * (EuclidGeom.segLen P B)) + (((EuclidGeom.segLen O B) ^ (2 : ℕ)) * (EuclidGeom.segLen A P))) = ((((EuclidGeom.segLen A P) * (EuclidGeom.segLen P B)) + ((EuclidGeom.segLen O P) ^ (2 : ℕ))) * (EuclidGeom.segLen A B))) := (proof_stewart_theorem O A B P h8)
    have w2 : (((((EuclidGeom.segLen O C) ^ (2 : ℕ)) * (EuclidGeom.segLen P D)) + (((EuclidGeom.segLen O D) ^ (2 : ℕ)) * (EuclidGeom.segLen C P))) = ((((EuclidGeom.segLen C P) * (EuclidGeom.segLen P D)) + ((EuclidGeom.segLen O P) ^ (2 : ℕ))) * (EuclidGeom.segLen C D))) := (proof_stewart_theorem O C D P h9)
    have r1 : (GeoLib.cong A O B O) := (GeoLib.Statements.circle_radius_cong A B O W h2 h3 h1)
    have r2 : (GeoLib.cong C O D O) := (GeoLib.Statements.circle_radius_cong C D O W h4 h5 h1)
    have r3 : (GeoLib.cong A O C O) := (GeoLib.Statements.circle_radius_cong A C O W h2 h4 h1)
    have t1 : (((EuclidGeom.segLen A P) + (EuclidGeom.segLen P B)) = (EuclidGeom.segLen A B)) := (GeoLib.Statements.segment_sum_split A P B (GeoLib.Builtins.between_to_inclusive h8))
    have t2 : (((EuclidGeom.segLen C P) + (EuclidGeom.segLen P D)) = (EuclidGeom.segLen C D)) := (GeoLib.Statements.segment_sum_split C P D (GeoLib.Builtins.between_to_inclusive h9))
    have d1 : (¬ (GeoLib.same_point A B)) := (GeoLib.Statements.between_endpoints_distinct A P B h8)
    have d2 : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A B (GeoLib.Builtins.between_ne_13 h8))
    have d3 : (¬ (GeoLib.same_point C D)) := (GeoLib.Statements.between_endpoints_distinct C P D h9)
    have d4 : (GeoLib.gt (EuclidGeom.segLen C D) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length C D (GeoLib.Builtins.between_ne_13 h9))
    have e1 : (((EuclidGeom.segLen P A) * (EuclidGeom.segLen P B)) = ((EuclidGeom.segLen P C) * (EuclidGeom.segLen P D))) := by
      have h_w1_ := w1
      have h_w2_ := w2
      have h_r1_ := r1
      unfold GeoLib.cong at h_r1_
      have h_r2_ := r2
      unfold GeoLib.cong at h_r2_
      have h_r3_ := r3
      unfold GeoLib.cong at h_r3_
      have h_t1_ := t1
      have h_t2_ := t2
      have h_ab_ := (_root_.ne_of_gt d2)
      have h_cd_ := (_root_.ne_of_gt d4)
      try rw [GeoLib.Builtins.segLen_comm O A] at h_w1_
      try rw [GeoLib.Builtins.segLen_comm O A] at h_w2_
      try rw [GeoLib.Builtins.segLen_comm O A] at h_r1_
      try rw [GeoLib.Builtins.segLen_comm O A] at h_r2_
      try rw [GeoLib.Builtins.segLen_comm O A] at h_r3_
      try rw [GeoLib.Builtins.segLen_comm O A] at h_t1_
      try rw [GeoLib.Builtins.segLen_comm O A] at h_t2_
      try rw [GeoLib.Builtins.segLen_comm O A] at h_ab_
      try rw [GeoLib.Builtins.segLen_comm O A] at h_cd_
      try rw [GeoLib.Builtins.segLen_comm O A]
      try rw [GeoLib.Builtins.segLen_comm O B] at h_w1_
      try rw [GeoLib.Builtins.segLen_comm O B] at h_w2_
      try rw [GeoLib.Builtins.segLen_comm O B] at h_r1_
      try rw [GeoLib.Builtins.segLen_comm O B] at h_r2_
      try rw [GeoLib.Builtins.segLen_comm O B] at h_r3_
      try rw [GeoLib.Builtins.segLen_comm O B] at h_t1_
      try rw [GeoLib.Builtins.segLen_comm O B] at h_t2_
      try rw [GeoLib.Builtins.segLen_comm O B] at h_ab_
      try rw [GeoLib.Builtins.segLen_comm O B] at h_cd_
      try rw [GeoLib.Builtins.segLen_comm O B]
      try rw [GeoLib.Builtins.segLen_comm O C] at h_w1_
      try rw [GeoLib.Builtins.segLen_comm O C] at h_w2_
      try rw [GeoLib.Builtins.segLen_comm O C] at h_r1_
      try rw [GeoLib.Builtins.segLen_comm O C] at h_r2_
      try rw [GeoLib.Builtins.segLen_comm O C] at h_r3_
      try rw [GeoLib.Builtins.segLen_comm O C] at h_t1_
      try rw [GeoLib.Builtins.segLen_comm O C] at h_t2_
      try rw [GeoLib.Builtins.segLen_comm O C] at h_ab_
      try rw [GeoLib.Builtins.segLen_comm O C] at h_cd_
      try rw [GeoLib.Builtins.segLen_comm O C]
      try rw [GeoLib.Builtins.segLen_comm O D] at h_w1_
      try rw [GeoLib.Builtins.segLen_comm O D] at h_w2_
      try rw [GeoLib.Builtins.segLen_comm O D] at h_r1_
      try rw [GeoLib.Builtins.segLen_comm O D] at h_r2_
      try rw [GeoLib.Builtins.segLen_comm O D] at h_r3_
      try rw [GeoLib.Builtins.segLen_comm O D] at h_t1_
      try rw [GeoLib.Builtins.segLen_comm O D] at h_t2_
      try rw [GeoLib.Builtins.segLen_comm O D] at h_ab_
      try rw [GeoLib.Builtins.segLen_comm O D] at h_cd_
      try rw [GeoLib.Builtins.segLen_comm O D]
      try rw [GeoLib.Builtins.segLen_comm P A] at h_w1_
      try rw [GeoLib.Builtins.segLen_comm P A] at h_w2_
      try rw [GeoLib.Builtins.segLen_comm P A] at h_r1_
      try rw [GeoLib.Builtins.segLen_comm P A] at h_r2_
      try rw [GeoLib.Builtins.segLen_comm P A] at h_r3_
      try rw [GeoLib.Builtins.segLen_comm P A] at h_t1_
      try rw [GeoLib.Builtins.segLen_comm P A] at h_t2_
      try rw [GeoLib.Builtins.segLen_comm P A] at h_ab_
      try rw [GeoLib.Builtins.segLen_comm P A] at h_cd_
      try rw [GeoLib.Builtins.segLen_comm P A]
      try rw [GeoLib.Builtins.segLen_comm P B] at h_w1_
      try rw [GeoLib.Builtins.segLen_comm P B] at h_w2_
      try rw [GeoLib.Builtins.segLen_comm P B] at h_r1_
      try rw [GeoLib.Builtins.segLen_comm P B] at h_r2_
      try rw [GeoLib.Builtins.segLen_comm P B] at h_r3_
      try rw [GeoLib.Builtins.segLen_comm P B] at h_t1_
      try rw [GeoLib.Builtins.segLen_comm P B] at h_t2_
      try rw [GeoLib.Builtins.segLen_comm P B] at h_ab_
      try rw [GeoLib.Builtins.segLen_comm P B] at h_cd_
      try rw [GeoLib.Builtins.segLen_comm P B]
      try rw [GeoLib.Builtins.segLen_comm P C] at h_w1_
      try rw [GeoLib.Builtins.segLen_comm P C] at h_w2_
      try rw [GeoLib.Builtins.segLen_comm P C] at h_r1_
      try rw [GeoLib.Builtins.segLen_comm P C] at h_r2_
      try rw [GeoLib.Builtins.segLen_comm P C] at h_r3_
      try rw [GeoLib.Builtins.segLen_comm P C] at h_t1_
      try rw [GeoLib.Builtins.segLen_comm P C] at h_t2_
      try rw [GeoLib.Builtins.segLen_comm P C] at h_ab_
      try rw [GeoLib.Builtins.segLen_comm P C] at h_cd_
      try rw [GeoLib.Builtins.segLen_comm P C]
      try rw [GeoLib.Builtins.segLen_comm P D] at h_w1_
      try rw [GeoLib.Builtins.segLen_comm P D] at h_w2_
      try rw [GeoLib.Builtins.segLen_comm P D] at h_r1_
      try rw [GeoLib.Builtins.segLen_comm P D] at h_r2_
      try rw [GeoLib.Builtins.segLen_comm P D] at h_r3_
      try rw [GeoLib.Builtins.segLen_comm P D] at h_t1_
      try rw [GeoLib.Builtins.segLen_comm P D] at h_t2_
      try rw [GeoLib.Builtins.segLen_comm P D] at h_ab_
      try rw [GeoLib.Builtins.segLen_comm P D] at h_cd_
      try rw [GeoLib.Builtins.segLen_comm P D]
      have h_eq1_ : ((EuclidGeom.segLen A O)) ^ (2 : ℕ) = ((EuclidGeom.segLen O P)) ^ (2 : ℕ) + (((EuclidGeom.segLen A P) * (EuclidGeom.segLen B P))) := by
        apply mul_left_cancel₀ h_ab_
        try rw [← h_r1_] at h_w1_
        try rw [← h_t1_] at h_w1_ ⊢
        linear_combination h_w1_
      have h_eq2_ : ((EuclidGeom.segLen A O)) ^ (2 : ℕ) = ((EuclidGeom.segLen O P)) ^ (2 : ℕ) + (((EuclidGeom.segLen C P) * (EuclidGeom.segLen D P))) := by
        apply mul_left_cancel₀ h_cd_
        try rw [← h_r2_] at h_w2_
        try rw [← h_r3_] at h_w2_
        try rw [← h_t2_] at h_w2_ ⊢
        linear_combination h_w2_
      linear_combination h_eq2_ - h_eq1_
    exact e1

theorem proof_power_of_point_bisected_chord {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (P : Pt) (T : Pt) (S : Pt) (A : Pt) (B : Pt) (O : Pt) (W : EuclidGeom.Circle Pt)
    (h1 : (GeoLib.isCentre O W))
    (h2 : (GeoLib.onCircle T W))
    (h3 : (GeoLib.onCircle S W))
    (h4 : (GeoLib.onCircle A W))
    (h5 : (GeoLib.onCircle B W))
    (h6 : (GeoLib.midp P T S))
    (h7 : (GeoLib.coll P A B))
    (h8 : (GeoLib.between A P B))
    : (((EuclidGeom.segLen P T) ^ (2 : ℕ)) = ((EuclidGeom.segLen P A) * (EuclidGeom.segLen P B))) := by
    by_cases h_em : (GeoLib.same_point S T)
    · have c2 := h_em
      have q3 : (GeoLib.midp P T T) := by
        have h_sub := h6
        have h_eq_ := c2
        unfold GeoLib.same_point at h_eq_
        first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
      have q4 : (GeoLib.same_point P T) := (GeoLib.Statements.midpoint_same_endpoint P T q3)
      have q5 : (GeoLib.onCircle P W) := by
        have h_sub := h2
        have h_eq_ := q4
        unfold GeoLib.same_point at h_eq_
        first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
      have q6 : (¬ (GeoLib.same_point A B)) := (GeoLib.Statements.between_endpoints_distinct A P B h8)
      have q7 : (¬ (GeoLib.same_point A P)) := (GeoLib.Statements.between_left_distinct A P B h8)
      have q8 : (¬ (GeoLib.same_point B P)) := (Ne.symm (GeoLib.Statements.between_right_distinct A P B h8))
      have q9 : ((GeoLib.same_point A P) ∨ (GeoLib.same_point B P)) := (GeoLib.Statements.line_circle_two_points W A B P (GeoLib.Builtins.between_ne_13 h8) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 h7)) h4 h5 q5)
      exact False.elim (Or.elim q9 (fun _oc0 => (GeoLib.Builtins.between_ne_12 h8) _oc0) (fun _oc0r => (Ne.symm (GeoLib.Builtins.between_ne_23 h8)) _oc0r))
    · have c1 := h_em
      have q1 : (GeoLib.inCircle P W) := (GeoLib.Statements.onc2_mid_incircle O W S T P h1 c1 h3 h2 (GeoLib.Builtins.midp_symm h6))
      have q2 : (GeoLib.between S P T) := (GeoLib.Statements.col_inc_onc2_between W S T P c1 h3 h2 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h6))) q1)
      have s1 : (((EuclidGeom.segLen P S) * (EuclidGeom.segLen P T)) = ((EuclidGeom.segLen P A) * (EuclidGeom.segLen P B))) := (proof_power_of_point_secant_interior P S T A B O W h1 h3 h2 h4 h5 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h6))) h7 (GeoLib.Builtins.between_symm (GeoLib.Builtins.midp_between_of_ne h6 (Ne.symm c1))) h8)
      have s2 : (GeoLib.cong P S P T) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs ((GeoLib.Statements.midpoint_def P S T (GeoLib.Builtins.midp_symm h6))).1))
      have s3 : (((EuclidGeom.segLen P T) ^ (2 : ℕ)) = ((EuclidGeom.segLen P A) * (EuclidGeom.segLen P B))) := by
        have h_sub_eq_ := s2
        unfold GeoLib.cong at h_sub_eq_
        try rw [GeoLib.Builtins.segLen_comm P A]
        try rw [GeoLib.Builtins.segLen_comm P B]
        try rw [h_sub_eq_]
        have h_sc_0 := s1
        try rw [GeoLib.Builtins.segLen_comm P A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm P B] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm P A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm P B] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm P A]
        try rw [GeoLib.Builtins.segLen_comm P B]
        linear_combination h_sc_0
      exact s3

theorem proof_triangle_30_60_90 {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : ((EuclidGeom.angMeasure A B C) = (90 : ℝ)))
    (h2 : ((EuclidGeom.angMeasure B A C) = (30 : ℝ)))
    : (((EuclidGeom.segLen A C) = ((EuclidGeom.segLen B C) * (2 : ℝ))) ∧ (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen B C) ^ (2 : ℕ)) * (3 : ℝ)))) := by
    obtain ⟨M, h_M⟩ := GeoLib.Builtins.exists_midpoint A C
    have a0 : (GeoLib.gt (EuclidGeom.angMeasure A B C) (0 : ℝ)) := by
      have h_diff : ((EuclidGeom.angMeasure A B C) - (0 : ℝ)) = (90 : ℝ) := by
        linear_combination (1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have a1 : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure A B C)) := by
      have h_diff : ((180 : ℝ) - (EuclidGeom.angMeasure A B C)) = (90 : ℝ) := by
        linear_combination (-1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have s0 : (GeoLib.ncoll A B C) := (GeoLib.Statements.angle_range_noncollinear A B C a0 a1)
    have s1 : ((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C A)) + (EuclidGeom.angMeasure C A B)) = (180 : ℝ)) := (proof_triangle_angle_sum A B C (GeoLib.Builtins.right_angle_ncoll h1))
    have s2 : ((EuclidGeom.angMeasure B C A) = (60 : ℝ)) := by
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h1
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h2
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s1
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h1
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h2
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      linear_combination (-1 : ℝ) * h1 + (-1 : ℝ) * h2 + (1 : ℝ) * s1
    have s3 : (GeoLib.cong A M B M) := (proof_right_triangle_hypotenuse_midpoint A C B M h1 h_M)
    have s4 : (GeoLib.cong A M C M) := ((GeoLib.Statements.midpoint_def M A C h_M)).1
    have s5 : (GeoLib.between A M C) := (GeoLib.Statements.midpoint_between M A C h_M (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1))))
    have s6 : (GeoLib.cong B M C M) := by
      unfold GeoLib.cong at ⊢ s3 s4
      linear_combination (-1 : ℝ) * s3 + (1 : ℝ) * s4
    have s7 : (GeoLib.eqangle B C M C B M) := (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (proof_isosceles_triangle_property_angle_equal M C B (GeoLib.Builtins.between_ne_23 (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1)))) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1))) (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Builtins.cong_symm s6))))))
    have s8 : (GeoLib.eqangle A C B B C M) := by
      have h_ray_0 := GeoLib.Builtins.ang_ray_between_right B s5
      refine ⟨(GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1)), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1))), (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1)), (Ne.symm (GeoLib.Builtins.between_ne_23 (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1))))), ?_⟩
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_ray_0
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      linear_combination (-1 : ℝ) * h_ray_0
    have s9 : ((EuclidGeom.angMeasure M C B) = (60 : ℝ)) := by
      have s8 := GeoLib.Builtins.eqangle_eq s8
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s8
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s2
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      try rw [GeoLib.Builtins.angMeasure_comm M C B] at s8
      try rw [GeoLib.Builtins.angMeasure_comm M C B] at s2
      try rw [GeoLib.Builtins.angMeasure_comm M C B]
      linear_combination (-1 : ℝ) * s8 + (1 : ℝ) * s2
    have s10 : ((EuclidGeom.angMeasure M B C) = (60 : ℝ)) := by
      have s7 := GeoLib.Builtins.eqangle_eq s7
      try rw [GeoLib.Builtins.angMeasure_comm M B C] at s7
      try rw [GeoLib.Builtins.angMeasure_comm M B C] at s9
      try rw [GeoLib.Builtins.angMeasure_comm M B C]
      try rw [GeoLib.Builtins.angMeasure_comm M C B] at s7
      try rw [GeoLib.Builtins.angMeasure_comm M C B] at s9
      try rw [GeoLib.Builtins.angMeasure_comm M C B]
      linear_combination (-1 : ℝ) * s7 + (1 : ℝ) * s9
    have b0 : (GeoLib.gt (EuclidGeom.angMeasure C B M) (0 : ℝ)) := by
      have h_diff : ((EuclidGeom.angMeasure C B M) - (0 : ℝ)) = (60 : ℝ) := by
        try rw [GeoLib.Builtins.angMeasure_comm M B C] at s10
        try rw [GeoLib.Builtins.angMeasure_comm M B C]
        linear_combination (1 : ℝ) * s10
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (60 : ℝ) > 0)
    have b1 : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure C B M)) := by
      have h_diff : ((180 : ℝ) - (EuclidGeom.angMeasure C B M)) = (120 : ℝ) := by
        try rw [GeoLib.Builtins.angMeasure_comm M B C] at s10
        try rw [GeoLib.Builtins.angMeasure_comm M B C]
        linear_combination (-1 : ℝ) * s10
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (120 : ℝ) > 0)
    have s11 : (GeoLib.ncoll B C M) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Statements.angle_range_noncollinear C B M b0 b1))
    have s12 : ((((EuclidGeom.angMeasure B C M) + (EuclidGeom.angMeasure C M B)) + (EuclidGeom.angMeasure M B C)) = (180 : ℝ)) := (proof_triangle_angle_sum B C M s11)
    have s13 : ((EuclidGeom.angMeasure C M B) = (60 : ℝ)) := by
      try rw [GeoLib.Builtins.angMeasure_comm C M B] at s9
      try rw [GeoLib.Builtins.angMeasure_comm C M B] at s10
      try rw [GeoLib.Builtins.angMeasure_comm C M B] at s12
      try rw [GeoLib.Builtins.angMeasure_comm C M B]
      try rw [GeoLib.Builtins.angMeasure_comm M B C] at s9
      try rw [GeoLib.Builtins.angMeasure_comm M B C] at s10
      try rw [GeoLib.Builtins.angMeasure_comm M B C] at s12
      try rw [GeoLib.Builtins.angMeasure_comm M B C]
      try rw [GeoLib.Builtins.angMeasure_comm M C B] at s9
      try rw [GeoLib.Builtins.angMeasure_comm M C B] at s10
      try rw [GeoLib.Builtins.angMeasure_comm M C B] at s12
      try rw [GeoLib.Builtins.angMeasure_comm M C B]
      linear_combination (-1 : ℝ) * s9 + (-1 : ℝ) * s10 + (1 : ℝ) * s12
    have s14 : (GeoLib.eqangle B M C C B M) := by
      refine ⟨(GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M))))), (GeoLib.Builtins.between_ne_23 (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1)))), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1))), (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_M))))), ?_⟩
      try rw [GeoLib.Builtins.angMeasure_comm C M B] at s10
      try rw [GeoLib.Builtins.angMeasure_comm C M B] at s13
      try rw [GeoLib.Builtins.angMeasure_comm C M B]
      try rw [GeoLib.Builtins.angMeasure_comm M B C] at s10
      try rw [GeoLib.Builtins.angMeasure_comm M B C] at s13
      try rw [GeoLib.Builtins.angMeasure_comm M B C]
      linear_combination (-1 : ℝ) * s10 + (1 : ℝ) * s13
    have s15 : (GeoLib.cong B C C M) := (GeoLib.Builtins.cong_swap_lhs (proof_equiangular_triangle_equilateral C B M (GeoLib.Builtins.ncoll_swap_12 s11) (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_symm s14))))
    have s16 : (((EuclidGeom.segLen A M) + (EuclidGeom.segLen M C)) = (EuclidGeom.segLen A C)) := (GeoLib.Statements.segment_sum_split A M C (GeoLib.Builtins.between_to_inclusive (GeoLib.Builtins.midp_between_of_ne h_M (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1)))))
    have s17 : ((EuclidGeom.segLen A C) = ((EuclidGeom.segLen B C) * (2 : ℝ))) := by
      unfold GeoLib.cong at s4 s15
      try rw [GeoLib.Builtins.segLen_comm M C] at s4
      try rw [GeoLib.Builtins.segLen_comm M C] at s15
      try rw [GeoLib.Builtins.segLen_comm M C] at s16
      try rw [GeoLib.Builtins.segLen_comm M C]
      linear_combination (1 : ℝ) * s4 + (-2 : ℝ) * s15 + (-1 : ℝ) * s16
    have s18 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen B A) ^ (2 : ℕ)) + ((EuclidGeom.segLen C B) ^ (2 : ℕ)))) := by
      have h_raw := (proof_pythagorean_theorem A C B h1)
      try rw [GeoLib.Builtins.segLen_comm B A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm B A]
      try rw [GeoLib.Builtins.segLen_comm C B] at h_raw
      try rw [GeoLib.Builtins.segLen_comm C B]
      linear_combination h_raw
    have s19 : (((EuclidGeom.segLen A B) ^ (2 : ℕ)) = (((EuclidGeom.segLen B C) ^ (2 : ℕ)) * (3 : ℝ))) := by
      have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq s17
      try rw [GeoLib.Builtins.segLen_comm B A] at s18
      try rw [GeoLib.Builtins.segLen_comm B A] at h_sq_0
      try rw [GeoLib.Builtins.segLen_comm B A]
      try rw [GeoLib.Builtins.segLen_comm C B] at s18
      try rw [GeoLib.Builtins.segLen_comm C B] at h_sq_0
      try rw [GeoLib.Builtins.segLen_comm C B]
      linear_combination (-1 : ℝ) * s18 + (1 : ℝ) * h_sq_0
    exact ⟨s17, s19⟩

theorem proof_triangle_45_45_90 {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : ((EuclidGeom.angMeasure A B C) = (90 : ℝ)))
    (h2 : ((EuclidGeom.angMeasure B A C) = (45 : ℝ)))
    : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A B) ^ (2 : ℕ)) * (2 : ℝ))) := by
    have a0 : (GeoLib.gt (EuclidGeom.angMeasure A B C) (0 : ℝ)) := by
      have h_diff : ((EuclidGeom.angMeasure A B C) - (0 : ℝ)) = (90 : ℝ) := by
        linear_combination (1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have a1 : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure A B C)) := by
      have h_diff : ((180 : ℝ) - (EuclidGeom.angMeasure A B C)) = (90 : ℝ) := by
        linear_combination (-1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have s0 : (GeoLib.ncoll A B C) := (GeoLib.Statements.angle_range_noncollinear A B C a0 a1)
    have s1 : ((((EuclidGeom.angMeasure A B C) + (EuclidGeom.angMeasure B C A)) + (EuclidGeom.angMeasure C A B)) = (180 : ℝ)) := (proof_triangle_angle_sum A B C (GeoLib.Builtins.right_angle_ncoll h1))
    have s2 : ((EuclidGeom.angMeasure B C A) = (45 : ℝ)) := by
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h1
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h2
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s1
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h1
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h2
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s1
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      linear_combination (-1 : ℝ) * h1 + (-1 : ℝ) * h2 + (1 : ℝ) * s1
    have s3 : (GeoLib.eqangle A C B B A C) := by
      refine ⟨(GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1)), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1))), (Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.right_angle_ncoll h1))), (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1)), ?_⟩
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h2
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s2
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      linear_combination (-1 : ℝ) * h2 + (1 : ℝ) * s2
    have s4 : (GeoLib.cong A B B C) := (GeoLib.Builtins.cong_swap_lhs (proof_isosceles_triangle_judgment_angle_equal B A C (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_symm s3)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))))
    have s5 : (GeoLib.cong A B B C) := by
      unfold GeoLib.cong at ⊢ s4
      linear_combination (1 : ℝ) * s4
    have s6 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A B) ^ (2 : ℕ)) + ((EuclidGeom.segLen B C) ^ (2 : ℕ)))) := by
      have h_raw := (proof_pythagorean_theorem A C B h1)
      try rw [GeoLib.Builtins.segLen_comm B A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm B A]
      try rw [GeoLib.Builtins.segLen_comm C B] at h_raw
      try rw [GeoLib.Builtins.segLen_comm C B]
      linear_combination h_raw
    have s7 : (((EuclidGeom.segLen A C) ^ (2 : ℕ)) = (((EuclidGeom.segLen A B) ^ (2 : ℕ)) * (2 : ℝ))) := by
      have h_sq_0 := GeoLib.Builtins.sq_eq_of_eq (show EuclidGeom.segLen A B = EuclidGeom.segLen B C from s5)
      linear_combination (1 : ℝ) * s6 + (-1 : ℝ) * h_sq_0
    exact s7

theorem proof_triangle_area_ratio_common_angle {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt)
    (h1 : (GeoLib.coll A B D))
    (h2 : (GeoLib.coll B C E))
    (h3 : (GeoLib.ncoll D B E))
    (h4 : (GeoLib.ncoll A B C))
    : (((EuclidGeom.triArea A B C) / (EuclidGeom.triArea D B E)) = (((EuclidGeom.segLen B A) * (EuclidGeom.segLen B C)) / ((EuclidGeom.segLen B D) * (EuclidGeom.segLen B E)))) := by
    have z1 : (¬ (GeoLib.same_point B C)) := ((GeoLib.Statements.ncoll_distinct B C A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h4)))).1
    have z2 : (¬ (GeoLib.same_point B D)) := ((GeoLib.Statements.ncoll_distinct B D E (GeoLib.Builtins.ncoll_swap_12 h3))).1
    have z3 : (¬ (GeoLib.same_point B E)) := ((GeoLib.Statements.ncoll_distinct B E D (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3)))).1
    have n1 : (GeoLib.ncoll B C D) := (proof_collinear_point_off_line C D B B (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne h3 (GeoLib.Builtins.coll_swap_23 h2) (GeoLib.Builtins.ncoll_ne_23 h4)))) (GeoLib.Builtins.coll_refl_13 B C) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h4)))
    obtain ⟨H1, h_H1_1, h_H1_2⟩ := GeoLib.Builtins.exists_foot C B D (GeoLib.Builtins.ncoll_swap_12 n1)
    have ar1 : ((EuclidGeom.triArea C B D) = (((EuclidGeom.segLen B D) * (EuclidGeom.segLen C H1)) / (2 : ℝ))) := by
      have h_raw := (proof_triangle_area_base_height C B D H1 h_H1_1 h_H1_2)
      try rw [GeoLib.Builtins.triArea_swap_12 C B D] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_12 C B D]
      linear_combination h_raw
    have ar1p : (((EuclidGeom.triArea C B D) * (2 : ℝ)) = ((EuclidGeom.segLen B D) * (EuclidGeom.segLen C H1))) := by
      try rw [GeoLib.Builtins.triArea_swap_12 C B D] at ar1
      try rw [GeoLib.Builtins.triArea_swap_12 C B D]
      linear_combination (2 : ℝ) * ar1
    obtain ⟨H2, h_H2_1, h_H2_2⟩ := GeoLib.Builtins.exists_foot D B E h3
    have ar2 : ((EuclidGeom.triArea D B E) = (((EuclidGeom.segLen B E) * (EuclidGeom.segLen D H2)) / (2 : ℝ))) := by
      have h_raw := (proof_triangle_area_base_height D B E H2 h_H2_1 h_H2_2)
      try rw [GeoLib.Builtins.triArea_swap_12 D B E] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_12 D B E]
      linear_combination h_raw
    have ar2p : (((EuclidGeom.triArea D B E) * (2 : ℝ)) = ((EuclidGeom.segLen B E) * (EuclidGeom.segLen D H2))) := by
      try rw [GeoLib.Builtins.triArea_swap_12 D B E] at ar2
      try rw [GeoLib.Builtins.triArea_swap_12 D B E]
      linear_combination (2 : ℝ) * ar2
    have r1 : (((EuclidGeom.triArea A B C) / (EuclidGeom.triArea D B C)) = ((EuclidGeom.segLen A B) / (EuclidGeom.segLen B D))) := (proof_triangle_area_ratio_shared_base A D B C h1 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 n1)))
    have r2 : (((EuclidGeom.triArea C B D) / (EuclidGeom.triArea E B D)) = ((EuclidGeom.segLen C B) / (EuclidGeom.segLen B E))) := (proof_triangle_area_ratio_shared_base C E B D (GeoLib.Builtins.coll_swap_12 h2) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h3))))
    have r3 : (((EuclidGeom.triArea A B C) / (EuclidGeom.triArea D B E)) = (((EuclidGeom.segLen B A) * (EuclidGeom.segLen B C)) / ((EuclidGeom.segLen B D) * (EuclidGeom.segLen B E)))) := by
      have h_ci_0 := (GeoLib.Builtins.perp_symm h_H1_2)
      have h_ci_1 := (GeoLib.Builtins.perp_symm h_H2_2)
      have h_pnz_2_eq := ar1p
      have h_pnz_2_c := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_12 h3))))
      have h_pnz_2_d := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 n1) (GeoLib.Builtins.coll_swap_23 h_H1_1))))
      have h_pnz_2_mul := mul_ne_zero h_pnz_2_c h_pnz_2_d
      rw [← h_pnz_2_eq] at h_pnz_2_mul
      have h_pnz_7_eq := ar2p
      have h_pnz_7_c := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h3)))
      have h_pnz_7_d := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_coll_ne h3 (GeoLib.Builtins.coll_swap_23 h_H2_1))))
      have h_pnz_7_mul := mul_ne_zero h_pnz_7_c h_pnz_7_d
      rw [← h_pnz_7_eq] at h_pnz_7_mul
      have h_clr_0_d1 := (left_ne_zero_of_mul h_pnz_2_mul)
      have h_clr_0_d2 := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_12 h3))))
      try rw [GeoLib.Builtins.triArea_swap_12 C B D] at h_clr_0_d1
      have h_clr_0_src := r1
      try rw [GeoLib.Builtins.triArea_swap_12 D B C] at h_clr_0_src
      try rw [GeoLib.Builtins.triArea_swap_23 B D C] at h_clr_0_src
      have h_clr_0 := (div_eq_div_iff h_clr_0_d1 h_clr_0_d2).mp h_clr_0_src
      have h_clr_7_d1 := (left_ne_zero_of_mul h_pnz_7_mul)
      have h_clr_7_d2 := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h3)))
      try rw [GeoLib.Builtins.triArea_swap_12 D B E] at h_clr_7_d1
      have h_clr_7_src := r2
      try rw [GeoLib.Builtins.segLen_comm C B] at h_clr_7_src
      try rw [GeoLib.Builtins.triArea_swap_12 C B D] at h_clr_7_src
      try rw [GeoLib.Builtins.triArea_swap_12 E B D] at h_clr_7_src
      try rw [GeoLib.Builtins.triArea_swap_23 B E D] at h_clr_7_src
      have h_clr_7 := (div_eq_div_iff h_clr_7_d1 h_clr_7_d2).mp h_clr_7_src
      have h_nz_b_ := (left_ne_zero_of_mul h_pnz_7_mul)
      have h_nz_d_ := (mul_ne_zero (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_ne_12 h3)))) (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h3))))
      try rw [GeoLib.Builtins.triArea_swap_12 D B E] at h_nz_b_
      try rw [GeoLib.Builtins.segLen_comm B A]
      try rw [GeoLib.Builtins.triArea_swap_12 D B E]
      rw [div_eq_div_iff h_nz_b_ h_nz_d_]
      try rw [GeoLib.Builtins.segLen_comm B A] at h_clr_0
      try rw [GeoLib.Builtins.segLen_comm B A] at h_clr_7
      try rw [GeoLib.Builtins.segLen_comm B A]
      try rw [GeoLib.Builtins.segLen_comm C B] at h_clr_0
      try rw [GeoLib.Builtins.segLen_comm C B] at h_clr_7
      try rw [GeoLib.Builtins.segLen_comm C B]
      try rw [GeoLib.Builtins.triArea_swap_12 C B D] at h_clr_0
      try rw [GeoLib.Builtins.triArea_swap_12 C B D] at h_clr_7
      try rw [GeoLib.Builtins.triArea_swap_12 C B D]
      try rw [GeoLib.Builtins.triArea_swap_12 D B C] at h_clr_0
      try rw [GeoLib.Builtins.triArea_swap_12 D B C] at h_clr_7
      try rw [GeoLib.Builtins.triArea_swap_12 D B C]
      try rw [GeoLib.Builtins.triArea_swap_23 B D C] at h_clr_0
      try rw [GeoLib.Builtins.triArea_swap_23 B D C] at h_clr_7
      try rw [GeoLib.Builtins.triArea_swap_23 B D C]
      try rw [GeoLib.Builtins.triArea_swap_12 D B E] at h_clr_0
      try rw [GeoLib.Builtins.triArea_swap_12 D B E] at h_clr_7
      try rw [GeoLib.Builtins.triArea_swap_12 D B E]
      try rw [GeoLib.Builtins.triArea_swap_12 E B D] at h_clr_0
      try rw [GeoLib.Builtins.triArea_swap_12 E B D] at h_clr_7
      try rw [GeoLib.Builtins.triArea_swap_12 E B D]
      try rw [GeoLib.Builtins.triArea_swap_23 B E D] at h_clr_0
      try rw [GeoLib.Builtins.triArea_swap_23 B E D] at h_clr_7
      try rw [GeoLib.Builtins.triArea_swap_23 B E D]
      linear_combination ((EuclidGeom.segLen B E)) * h_clr_0 + ((EuclidGeom.segLen A B)) * h_clr_7
    exact r3

theorem proof_triangle_area_sas {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    : ((EuclidGeom.triArea A B C) = ((((EuclidGeom.segLen B C) * (EuclidGeom.segLen C A)) * (GeoLib.sinDeg (EuclidGeom.angMeasure B C A))) / (2 : ℝ))) := by
    let L : EuclidGeom.Line Pt := EuclidGeom.lineOf B C
    have h_L_1 : GeoLib.onLine B L := GeoLib.Builtins.onLine_lineOf_left (GeoLib.Builtins.ncoll_ne_23 h1)
    have h_L_2 : GeoLib.onLine C L := GeoLib.Builtins.onLine_lineOf_right (GeoLib.Builtins.ncoll_ne_23 h1)
    obtain ⟨D, h_D_1, h_D_2⟩ := GeoLib.Builtins.exists_foot_line A L (GeoLib.Builtins.validLine_of_onLine h_L_1) (GeoLib.Builtins.not_onLine_lineOf_of_ncoll h1)
    rcases GeoLib.Builtins.coll_five_positions (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1) (GeoLib.Builtins.ncoll_ne_23 h1) with c1 | c2 | c3 | c4 | c5
    · have a1 : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A D) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := (proof_triangle_area_base_height A B C D (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1) h_D_2)
      have a2 : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_line_segment L (EuclidGeom.lineOf A D) C D (GeoLib.Builtins.between_ne_13 c1) h_L_2 h_D_1 (GeoLib.Builtins.perp_symm h_D_2)))
      have a3 : (((EuclidGeom.segLen C A) * (GeoLib.sinDeg (EuclidGeom.angMeasure D C A))) = (EuclidGeom.segLen D A)) := (GeoLib.Statements.trig_right_triangle_def_c2 C D A (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h1)) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm a2)))
      have a4 : (GeoLib.eqangle A C B A C D) := by
        have h_ray_0 := GeoLib.Builtins.ang_ray_between_left A c1
        refine ⟨(GeoLib.Builtins.ncoll_ne_13 h1), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)), (GeoLib.Builtins.ncoll_ne_13 h1), (GeoLib.Builtins.between_ne_13 c1), ?_⟩
        linear_combination (1 : ℝ) * h_ray_0
      have a5 : ((GeoLib.sinDeg (EuclidGeom.angMeasure D C A)) = (GeoLib.sinDeg (EuclidGeom.angMeasure B C A))) := ((GeoLib.Statements.trig_eqangle_def D C A B C A (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_symm a4))))).1
      have a6 : ((EuclidGeom.triArea A B C) = ((((EuclidGeom.segLen B C) * (EuclidGeom.segLen C A)) * (GeoLib.sinDeg (EuclidGeom.angMeasure B C A))) / (2 : ℝ))) := by
        have h_sub_eq_ := a1
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        try rw [h_sub_eq_]
        have h_sc_0 := a3
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_0
        have h_sc_1 := a5
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sc_1
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_1
        try rw [h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sc_1
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        linear_combination (((-1 / 2 : ℝ) * (EuclidGeom.segLen B C))) * h_sc_0 + (((1 / 2 : ℝ) * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen A C)))) * h_sc_1
      exact a6
    · have b1 : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A D) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := (proof_triangle_area_base_height A B C D (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1) h_D_2)
      have b2 : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_line_segment L (EuclidGeom.lineOf A D) C D (Ne.symm (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm c2) (GeoLib.Builtins.ncoll_ne_23 h1))) h_L_2 h_D_1 (GeoLib.Builtins.perp_symm h_D_2)))
      have b3 : (((EuclidGeom.segLen C A) * (GeoLib.sinDeg (EuclidGeom.angMeasure D C A))) = (EuclidGeom.segLen D A)) := (GeoLib.Statements.trig_right_triangle_def_c2 C D A (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h1)) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm b2)))
      have b4 : (GeoLib.eqangle A C B A C D) := (GeoLib.Statements.angle_same_point_extend B D C A (GeoLib.Builtins.ncoll_ne_13 h1) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)) (Ne.symm (GeoLib.Builtins.ne_of_same_point_ne (GeoLib.Builtins.same_point_symm c2) (GeoLib.Builtins.ncoll_ne_23 h1))) c2)
      have b5 : ((GeoLib.sinDeg (EuclidGeom.angMeasure D C A)) = (GeoLib.sinDeg (EuclidGeom.angMeasure B C A))) := ((GeoLib.Statements.trig_eqangle_def D C A B C A (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_symm b4))))).1
      have b6 : ((EuclidGeom.triArea A B C) = ((((EuclidGeom.segLen B C) * (EuclidGeom.segLen C A)) * (GeoLib.sinDeg (EuclidGeom.angMeasure B C A))) / (2 : ℝ))) := by
        have h_sub_eq_ := b1
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        try rw [h_sub_eq_]
        have h_sc_0 := b3
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_0
        have h_sc_1 := b5
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sc_1
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_1
        try rw [h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sc_1
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        linear_combination (((-1 / 2 : ℝ) * (EuclidGeom.segLen B C))) * h_sc_0 + (((1 / 2 : ℝ) * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen A C)))) * h_sc_1
      exact b6
    · have d1 : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A D) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := (proof_triangle_area_base_height A B C D (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1) h_D_2)
      have d2 : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_line_segment L (EuclidGeom.lineOf A D) C D (Ne.symm (GeoLib.Builtins.between_ne_23 c3)) h_L_2 h_D_1 (GeoLib.Builtins.perp_symm h_D_2)))
      have d3 : (((EuclidGeom.segLen C A) * (GeoLib.sinDeg (EuclidGeom.angMeasure D C A))) = (EuclidGeom.segLen D A)) := (GeoLib.Statements.trig_right_triangle_def_c2 C D A (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h1)) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm d2)))
      have d4 : (GeoLib.eqangle A C B A C D) := by
        have h_ray_0 := GeoLib.Builtins.ang_ray_between_right A c3
        refine ⟨(GeoLib.Builtins.ncoll_ne_13 h1), (Ne.symm (GeoLib.Builtins.ncoll_ne_23 h1)), (GeoLib.Builtins.ncoll_ne_13 h1), (Ne.symm (GeoLib.Builtins.between_ne_23 c3)), ?_⟩
        linear_combination (-1 : ℝ) * h_ray_0
      have d5 : ((GeoLib.sinDeg (EuclidGeom.angMeasure D C A)) = (GeoLib.sinDeg (EuclidGeom.angMeasure B C A))) := ((GeoLib.Statements.trig_eqangle_def D C A B C A (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs (GeoLib.Builtins.eqangle_symm d4))))).1
      have d6 : ((EuclidGeom.triArea A B C) = ((((EuclidGeom.segLen B C) * (EuclidGeom.segLen C A)) * (GeoLib.sinDeg (EuclidGeom.angMeasure B C A))) / (2 : ℝ))) := by
        have h_sub_eq_ := d1
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        try rw [h_sub_eq_]
        have h_sc_0 := d3
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_0
        have h_sc_1 := d5
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sc_1
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_1
        try rw [h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sc_1
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        linear_combination (((-1 / 2 : ℝ) * (EuclidGeom.segLen B C))) * h_sc_0 + (((1 / 2 : ℝ) * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen A C)))) * h_sc_1
      exact d6
    · have e1 : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A D) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := (proof_triangle_area_base_height A B C D (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1) h_D_2)
      have e2 : (GeoLib.perp (EuclidGeom.lineOf A C) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perp_same_point_extend (EuclidGeom.lineOf B C) A D C (GeoLib.Builtins.ncoll_ne_13 h1) (Eq.symm c4) (GeoLib.Builtins.perp_symm h_D_2)))
      have e3 : ((GeoLib.sinDeg (EuclidGeom.angMeasure B C A)) = (1 : ℝ)) := ((GeoLib.Statements.trig_right_angle_def B C A (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm e2)))).2
      have e4 : (GeoLib.cong A C A D) := (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs (GeoLib.Statements.length_same_point_extend C D A c4)))
      have e5 : ((EuclidGeom.triArea A B C) = ((((EuclidGeom.segLen B C) * (EuclidGeom.segLen C A)) * (GeoLib.sinDeg (EuclidGeom.angMeasure B C A))) / (2 : ℝ))) := by
        have h_sub_eq_ := e1
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        try rw [h_sub_eq_]
        have h_sc_0 := e3
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sc_0
        have h_sc_1 := e4
        unfold GeoLib.cong at h_sc_1
        try rw [h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        linear_combination (((-1 / 2 : ℝ) * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen A C)))) * h_sc_0 + (((-1 / 2 : ℝ) * (EuclidGeom.segLen B C))) * h_sc_1
      exact e5
    · have f1 : ((EuclidGeom.triArea A B C) = (((EuclidGeom.segLen A D) * (EuclidGeom.segLen B C)) / (2 : ℝ))) := (proof_triangle_area_base_height A B C D (GeoLib.Builtins.coll_of_onLine_lineOf h_D_1) h_D_2)
      have f2 : (GeoLib.perp (EuclidGeom.lineOf A D) (EuclidGeom.lineOf C D)) := (GeoLib.Builtins.perp_symm (GeoLib.Statements.perpendicular_line_segment L (EuclidGeom.lineOf A D) C D (GeoLib.Builtins.between_ne_23 c5) h_L_2 h_D_1 (GeoLib.Builtins.perp_symm h_D_2)))
      have f3 : (((EuclidGeom.segLen C A) * (GeoLib.sinDeg (EuclidGeom.angMeasure D C A))) = (EuclidGeom.segLen D A)) := (GeoLib.Statements.trig_right_triangle_def_c2 C D A (Ne.symm (GeoLib.Builtins.ncoll_ne_13 h1)) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_symm f2)))
      have f4 : ((GeoLib.sinDeg (EuclidGeom.angMeasure A C B)) = (GeoLib.sinDeg (EuclidGeom.angMeasure A C D))) := (GeoLib.Statements.trig_supplementary_def_c1 A C B D (GeoLib.Builtins.ncoll_ne_13 h1) c5)
      have f5 : ((EuclidGeom.triArea A B C) = ((((EuclidGeom.segLen B C) * (EuclidGeom.segLen C A)) * (GeoLib.sinDeg (EuclidGeom.angMeasure B C A))) / (2 : ℝ))) := by
        have h_sub_eq_ := f1
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        try rw [h_sub_eq_]
        have h_sc_0 := f3
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_0
        try rw [h_sub_eq_] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm C A] at h_sc_0
        try rw [GeoLib.Builtins.segLen_comm D A] at h_sc_0
        try rw [GeoLib.Builtins.angMeasure_comm D C A] at h_sc_0
        have h_sc_1 := f4
        try rw [h_sub_eq_] at h_sc_1
        try rw [GeoLib.Builtins.segLen_comm C A]
        try rw [GeoLib.Builtins.angMeasure_comm B C A]
        linear_combination (((-1 / 2 : ℝ) * (EuclidGeom.segLen B C))) * h_sc_0 + (((-1 / 2 : ℝ) * ((EuclidGeom.segLen B C) * (EuclidGeom.segLen A C)))) * h_sc_1
      exact f5

theorem proof_law_of_sines {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    : ((((EuclidGeom.segLen B C) * (GeoLib.sinDeg (EuclidGeom.angMeasure A B C))) = ((EuclidGeom.segLen C A) * (GeoLib.sinDeg (EuclidGeom.angMeasure B A C)))) ∧ (((EuclidGeom.segLen C A) * (GeoLib.sinDeg (EuclidGeom.angMeasure A C B))) = ((EuclidGeom.segLen A B) * (GeoLib.sinDeg (EuclidGeom.angMeasure A B C))))) := by
    have s1 : ((EuclidGeom.triArea A B C) = ((((EuclidGeom.segLen B C) * (EuclidGeom.segLen C A)) * (GeoLib.sinDeg (EuclidGeom.angMeasure B C A))) / (2 : ℝ))) := (proof_triangle_area_sas A B C h1)
    have s2 : ((EuclidGeom.triArea B C A) = ((((EuclidGeom.segLen A B) * (EuclidGeom.segLen C A)) * (GeoLib.sinDeg (EuclidGeom.angMeasure C A B))) / (2 : ℝ))) := by
      have h_raw := (proof_triangle_area_sas B C A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)))
      try rw [GeoLib.Builtins.segLen_comm C A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm C A]
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      try rw [GeoLib.Builtins.triArea_swap_23 B C A] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_23 B C A]
      try rw [GeoLib.Builtins.triArea_swap_12 B A C] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_12 B A C]
      linear_combination h_raw
    have s3 : ((EuclidGeom.triArea C A B) = ((((EuclidGeom.segLen A B) * (EuclidGeom.segLen B C)) * (GeoLib.sinDeg (EuclidGeom.angMeasure A B C))) / (2 : ℝ))) := (proof_triangle_area_sas C A B (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h1)))
    have s4 : (((EuclidGeom.segLen B C) * (GeoLib.sinDeg (EuclidGeom.angMeasure A B C))) = ((EuclidGeom.segLen C A) * (GeoLib.sinDeg (EuclidGeom.angMeasure B A C)))) := by
      apply mul_left_cancel₀ (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h1)))
      try rw [GeoLib.Builtins.segLen_comm C A] at s2
      try rw [GeoLib.Builtins.segLen_comm C A] at s3
      try rw [GeoLib.Builtins.segLen_comm C A]
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s2
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s3
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      try rw [GeoLib.Builtins.triArea_swap_23 B C A] at s2
      try rw [GeoLib.Builtins.triArea_swap_23 B C A] at s3
      try rw [GeoLib.Builtins.triArea_swap_23 B C A]
      try rw [GeoLib.Builtins.triArea_swap_12 B A C] at s2
      try rw [GeoLib.Builtins.triArea_swap_12 B A C] at s3
      try rw [GeoLib.Builtins.triArea_swap_12 B A C]
      try rw [GeoLib.Builtins.triArea_swap_12 C A B] at s2
      try rw [GeoLib.Builtins.triArea_swap_12 C A B] at s3
      try rw [GeoLib.Builtins.triArea_swap_12 C A B]
      try rw [GeoLib.Builtins.triArea_swap_23 A C B] at s2
      try rw [GeoLib.Builtins.triArea_swap_23 A C B] at s3
      try rw [GeoLib.Builtins.triArea_swap_23 A C B]
      linear_combination (2 : ℝ) * s2 + (-2 : ℝ) * s3
    have s5 : (((EuclidGeom.segLen C A) * (GeoLib.sinDeg (EuclidGeom.angMeasure A C B))) = ((EuclidGeom.segLen A B) * (GeoLib.sinDeg (EuclidGeom.angMeasure A B C)))) := by
      apply mul_left_cancel₀ (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h1)))
      try rw [GeoLib.Builtins.segLen_comm C A] at s1
      try rw [GeoLib.Builtins.segLen_comm C A] at s3
      try rw [GeoLib.Builtins.segLen_comm C A]
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s1
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s3
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      try rw [GeoLib.Builtins.triArea_swap_12 C A B] at s1
      try rw [GeoLib.Builtins.triArea_swap_12 C A B] at s3
      try rw [GeoLib.Builtins.triArea_swap_12 C A B]
      try rw [GeoLib.Builtins.triArea_swap_23 A C B] at s1
      try rw [GeoLib.Builtins.triArea_swap_23 A C B] at s3
      try rw [GeoLib.Builtins.triArea_swap_23 A C B]
      linear_combination (-2 : ℝ) * s1 + (2 : ℝ) * s3
    exact ⟨s4, s5⟩

theorem proof_similar_triangle_area_ratio {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (K : Pt) (L : Pt) (M : Pt) (P : Pt) (Q : Pt) (R : Pt)
    (hwfd1 : (K ≠ L))
    (hwfd2 : (K ≠ M))
    (hwfd3 : (L ≠ M))
    (h1 : (GeoLib.simtri K L M P Q R))
    : ((((EuclidGeom.triArea P Q R) / (EuclidGeom.triArea K L M)) = (((EuclidGeom.segLen P Q) / (EuclidGeom.segLen K L)) ^ (2 : ℕ))) ∧ (((EuclidGeom.triArea P Q R) / (EuclidGeom.triArea K L M)) = (((EuclidGeom.segLen Q R) / (EuclidGeom.segLen L M)) ^ (2 : ℕ))) ∧ (((EuclidGeom.triArea P Q R) / (EuclidGeom.triArea K L M)) = (((EuclidGeom.segLen R P) / (EuclidGeom.segLen M K)) ^ (2 : ℕ)))) := by
    have c1_n3 : (GeoLib.ncoll K L M) := ((GeoLib.Statements.simtri_noncollinear K L M P Q R h1)).1
    have c1_n4 : (GeoLib.ncoll P Q R) := ((GeoLib.Statements.simtri_noncollinear P Q R K L M (GeoLib.Builtins.simtri_symm h1))).1
    have c1_n0 : (¬ (GeoLib.same_point K L)) := ((GeoLib.Statements.ncoll_distinct K L M (GeoLib.Builtins.simtri_ncoll_left h1))).1
    have c1_n1 : (¬ (GeoLib.same_point L M)) := ((GeoLib.Statements.ncoll_distinct L M K (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.simtri_ncoll_left h1))))).1
    have c1_n2 : (¬ (GeoLib.same_point K M)) := ((GeoLib.Statements.ncoll_distinct K M L (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.simtri_ncoll_left h1)))).1
    have c1_p0 : (GeoLib.gt (EuclidGeom.segLen K L) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length K L hwfd1)
    have c1_p1 : (GeoLib.gt (EuclidGeom.segLen L M) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length L M hwfd3)
    have c1_p2 : (GeoLib.gt (EuclidGeom.segLen K M) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length K M hwfd2)
    have c1_s6 : (GeoLib.eqratio K L K M P Q P R) := (GeoLib.Builtins.eqratio_swap_3 (GeoLib.Builtins.eqratio_swap_1 (GeoLib.Builtins.eqratio_alt ((GeoLib.Statements.similar_triangle_property_ratio L K M Q P R (GeoLib.Builtins.simtri_swap_12 h1))).1)))
    have c1_s5 : (GeoLib.eqangle L K M Q P R) := (GeoLib.Statements.similar_triangle_property_angle_equal_c1 K L M P Q R hwfd1 hwfd2 (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.simtri_ncoll_right h1)) (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.simtri_ncoll_right h1)) h1)
    have c1_a1 : ((EuclidGeom.triArea K L M) = ((((EuclidGeom.segLen K L) * (EuclidGeom.segLen K M)) * (GeoLib.sinDeg (EuclidGeom.angMeasure L K M))) / (2 : ℝ))) := by
      have h_raw := (proof_triangle_area_sas L M K (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.simtri_ncoll_left h1))))
      try rw [GeoLib.Builtins.segLen_comm M K] at h_raw
      try rw [GeoLib.Builtins.segLen_comm M K]
      try rw [GeoLib.Builtins.angMeasure_comm M K L] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm M K L]
      try rw [GeoLib.Builtins.triArea_swap_23 L M K] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_23 L M K]
      try rw [GeoLib.Builtins.triArea_swap_12 L K M] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_12 L K M]
      linear_combination h_raw
    have c1_a2 : ((EuclidGeom.triArea P Q R) = ((((EuclidGeom.segLen P Q) * (EuclidGeom.segLen P R)) * (GeoLib.sinDeg (EuclidGeom.angMeasure Q P R))) / (2 : ℝ))) := by
      have h_raw := (proof_triangle_area_sas Q R P (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.simtri_ncoll_right h1))))
      try rw [GeoLib.Builtins.segLen_comm R P] at h_raw
      try rw [GeoLib.Builtins.segLen_comm R P]
      try rw [GeoLib.Builtins.angMeasure_comm R P Q] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm R P Q]
      try rw [GeoLib.Builtins.triArea_swap_23 Q R P] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_23 Q R P]
      try rw [GeoLib.Builtins.triArea_swap_12 Q P R] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_12 Q P R]
      linear_combination h_raw
    have c1_tr : ((GeoLib.sinDeg (EuclidGeom.angMeasure L K M)) = (GeoLib.sinDeg (EuclidGeom.angMeasure Q P R))) := ((GeoLib.Statements.trig_eqangle_def L K M Q P R c1_s5)).1
    have c1_c3 : (((EuclidGeom.segLen K M) * (EuclidGeom.segLen P Q)) = ((EuclidGeom.segLen K L) * (EuclidGeom.segLen P R))) := by
      have h_er_0 : GeoLib.eqratio K L K M P Q P R := c1_s6
      unfold GeoLib.eqratio at h_er_0
      linear_combination (-1 : ℝ) * h_er_0
    have c1_t0 : (¬ ((EuclidGeom.segLen K L) = (0 : ℝ))) := by
      have h_diff : ((EuclidGeom.segLen K L) - (0 : ℝ)) = ((EuclidGeom.segLen K L) - (0 : ℝ)) := by
        first | done | linear_combination
      have h_gt_ := GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos c1_p0)
      exact sub_ne_zero.mp (GeoLib.Builtins.ne_zero_of_gt_zero (GeoLib.Builtins.gt_sub_pos h_gt_))
    have c1_t2 : (¬ ((EuclidGeom.segLen K M) = (0 : ℝ))) := by
      have h_diff : ((EuclidGeom.segLen K M) - (0 : ℝ)) = ((EuclidGeom.segLen K M) - (0 : ℝ)) := by
        first | done | linear_combination
      have h_gt_ := GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos c1_p2)
      exact sub_ne_zero.mp (GeoLib.Builtins.ne_zero_of_gt_zero (GeoLib.Builtins.gt_sub_pos h_gt_))
    have c1_snz : (¬ ((GeoLib.sinDeg (EuclidGeom.angMeasure L K M)) = (0 : ℝ))) := (GeoLib.Statements.trig_sin_nonzero_def L K M (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.simtri_ncoll_left h1)))
    have c1_anz : (¬ ((EuclidGeom.triArea K L M) = (0 : ℝ))) := by
      rw [c1_a1]
      exact (div_ne_zero (mul_ne_zero (mul_ne_zero c1_t0 c1_t2) c1_snz) (by norm_num : (2 : ℝ) ≠ 0))
    have c1_goal : (((EuclidGeom.triArea P Q R) / (EuclidGeom.triArea K L M)) = (((EuclidGeom.segLen P Q) / (EuclidGeom.segLen K L)) ^ (2 : ℕ))) := by
      have h_a1_ := c1_a1
      have h_a2_ := c1_a2
      have h_s_ := c1_tr
      have h_r_ := c1_c3
      have h_b1_ := c1_t0
      have h_az_ := c1_anz
      rw [div_pow, div_eq_div_iff h_az_ (pow_ne_zero 2 h_b1_), h_a1_, h_a2_]
      first | rw [h_s_] | rw [← h_s_]
      first | linear_combination (-((EuclidGeom.segLen P Q) * (EuclidGeom.segLen K L) * (GeoLib.sinDeg (EuclidGeom.angMeasure Q P R)) / 2)) * h_r_ | linear_combination ((EuclidGeom.segLen P Q) * (EuclidGeom.segLen K L) * (GeoLib.sinDeg (EuclidGeom.angMeasure Q P R)) / 2) * h_r_
    have c2_s0 : (GeoLib.ncoll K L M) := ((GeoLib.Statements.simtri_noncollinear K L M P Q R h1)).1
    have c2_s1 : (GeoLib.ncoll P Q R) := ((GeoLib.Statements.simtri_noncollinear P Q R K L M (GeoLib.Builtins.simtri_symm h1))).1
    have c2_s2 : ((EuclidGeom.triArea K L M) = ((((EuclidGeom.segLen L M) * (EuclidGeom.segLen M K)) * (GeoLib.sinDeg (EuclidGeom.angMeasure L M K))) / (2 : ℝ))) := (proof_triangle_area_sas K L M (GeoLib.Builtins.simtri_ncoll_left h1))
    have c2_s3 : ((EuclidGeom.triArea P Q R) = ((((EuclidGeom.segLen Q R) * (EuclidGeom.segLen R P)) * (GeoLib.sinDeg (EuclidGeom.angMeasure Q R P))) / (2 : ℝ))) := (proof_triangle_area_sas P Q R (GeoLib.Builtins.simtri_ncoll_right h1))
    have c2_s4 : (GeoLib.eqangle K M L P R Q) := (GeoLib.Statements.similar_triangle_property_angle_equal_c1 M K L R P Q (Ne.symm hwfd2) (Ne.symm hwfd3) (Ne.symm (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.simtri_ncoll_right h1))) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.simtri_ncoll_right h1))) (GeoLib.Builtins.simtri_swap_12 (GeoLib.Builtins.simtri_swap_23 h1)))
    have c2_s5 : ((GeoLib.sinDeg (EuclidGeom.angMeasure L M K)) = (GeoLib.sinDeg (EuclidGeom.angMeasure Q R P))) := ((GeoLib.Statements.trig_eqangle_def L M K Q R P (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs c2_s4)))).1
    have c2_s6 : (GeoLib.eqratio K M L M P R Q R) := (GeoLib.Builtins.eqratio_swap_4 (GeoLib.Builtins.eqratio_swap_2 (GeoLib.Builtins.eqratio_alt ((GeoLib.Statements.similar_triangle_property_ratio K M L P R Q (GeoLib.Builtins.simtri_swap_23 h1))).1)))
    have c2_s7 : (((EuclidGeom.segLen L M) * (EuclidGeom.segLen R P)) = ((EuclidGeom.segLen M K) * (EuclidGeom.segLen Q R))) := by
      have h_er_0 : GeoLib.eqratio K M L M P R Q R := c2_s6
      unfold GeoLib.eqratio at h_er_0
      try rw [GeoLib.Builtins.segLen_comm M K] at h_er_0
      try rw [GeoLib.Builtins.segLen_comm M K]
      try rw [GeoLib.Builtins.segLen_comm R P] at h_er_0
      try rw [GeoLib.Builtins.segLen_comm R P]
      linear_combination (-1 : ℝ) * h_er_0
    have c2_s8 : (¬ (GeoLib.same_point L M)) := ((GeoLib.Statements.ncoll_distinct L M K (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.simtri_ncoll_left h1))))).1
    have c2_s9 : (¬ (GeoLib.same_point K M)) := ((GeoLib.Statements.ncoll_distinct K M L (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.simtri_ncoll_left h1)))).1
    have c2_s10 : (¬ (GeoLib.same_point K L)) := ((GeoLib.Statements.ncoll_distinct K L M (GeoLib.Builtins.simtri_ncoll_left h1))).1
    have c2_s11 : (GeoLib.gt (EuclidGeom.segLen L M) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length L M hwfd3)
    have c2_s12 : (¬ ((EuclidGeom.segLen L M) = (0 : ℝ))) := by
      have h_diff : ((EuclidGeom.segLen L M) - (0 : ℝ)) = ((EuclidGeom.segLen L M) - (0 : ℝ)) := by
        first | done | linear_combination
      have h_gt_ := GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos c2_s11)
      exact sub_ne_zero.mp (GeoLib.Builtins.ne_zero_of_gt_zero (GeoLib.Builtins.gt_sub_pos h_gt_))
    have c2_s13 : (GeoLib.gt (EuclidGeom.segLen K M) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length K M hwfd2)
    have c2_s14 : (¬ ((EuclidGeom.segLen M K) = (0 : ℝ))) := by
      have h_diff : ((EuclidGeom.segLen M K) - (0 : ℝ)) = ((EuclidGeom.segLen K M) - (0 : ℝ)) := by
        try rw [GeoLib.Builtins.segLen_comm M K]
        first | done | linear_combination
      have h_gt_ := GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos c2_s13)
      exact sub_ne_zero.mp (GeoLib.Builtins.ne_zero_of_gt_zero (GeoLib.Builtins.gt_sub_pos h_gt_))
    have c2_s15 : (¬ ((GeoLib.sinDeg (EuclidGeom.angMeasure L M K)) = (0 : ℝ))) := (GeoLib.Statements.trig_sin_nonzero_def L M K (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.simtri_ncoll_left h1))))
    have c2_s16 : (¬ ((EuclidGeom.triArea K L M) = (0 : ℝ))) := by
      rw [c2_s2]
      exact (div_ne_zero (mul_ne_zero (mul_ne_zero c2_s12 c2_s14) c2_s15) (by norm_num : (2 : ℝ) ≠ 0))
    have c2_s17 : (((EuclidGeom.triArea P Q R) / (EuclidGeom.triArea K L M)) = (((EuclidGeom.segLen Q R) / (EuclidGeom.segLen L M)) ^ (2 : ℕ))) := by
      have h_a1_ := c2_s2
      have h_a2_ := c2_s3
      have h_s_ := c2_s5
      have h_r_ := c2_s7
      have h_b1_ := c2_s12
      have h_az_ := c2_s16
      have h_r_ := h_r_.symm
      try rw [GeoLib.Builtins.segLen_comm M K] at h_a1_
      try rw [GeoLib.Builtins.segLen_comm M K] at h_a2_
      try rw [GeoLib.Builtins.segLen_comm M K] at h_r_
      try rw [GeoLib.Builtins.segLen_comm M K] at h_b1_
      try rw [GeoLib.Builtins.segLen_comm M K]
      try rw [GeoLib.Builtins.segLen_comm R P] at h_a1_
      try rw [GeoLib.Builtins.segLen_comm R P] at h_a2_
      try rw [GeoLib.Builtins.segLen_comm R P] at h_r_
      try rw [GeoLib.Builtins.segLen_comm R P] at h_b1_
      try rw [GeoLib.Builtins.segLen_comm R P]
      try rw [GeoLib.Builtins.angMeasure_comm L M K] at h_a1_
      try rw [GeoLib.Builtins.angMeasure_comm L M K] at h_a2_
      try rw [GeoLib.Builtins.angMeasure_comm L M K] at h_s_
      try rw [GeoLib.Builtins.angMeasure_comm Q R P] at h_a1_
      try rw [GeoLib.Builtins.angMeasure_comm Q R P] at h_a2_
      try rw [GeoLib.Builtins.angMeasure_comm Q R P] at h_s_
      rw [div_pow, div_eq_div_iff h_az_ (pow_ne_zero 2 h_b1_), h_a1_, h_a2_]
      first | rw [h_s_] | rw [← h_s_]
      first | linear_combination (-((EuclidGeom.segLen Q R) * (EuclidGeom.segLen L M) * (GeoLib.sinDeg (EuclidGeom.angMeasure P R Q)) / 2)) * h_r_ | linear_combination ((EuclidGeom.segLen Q R) * (EuclidGeom.segLen L M) * (GeoLib.sinDeg (EuclidGeom.angMeasure P R Q)) / 2) * h_r_
    have c3_n3 : (GeoLib.ncoll K L M) := ((GeoLib.Statements.simtri_noncollinear K L M P Q R h1)).1
    have c3_n4 : (GeoLib.ncoll P Q R) := ((GeoLib.Statements.simtri_noncollinear P Q R K L M (GeoLib.Builtins.simtri_symm h1))).1
    have c3_n0 : (¬ (GeoLib.same_point K L)) := ((GeoLib.Statements.ncoll_distinct K L M (GeoLib.Builtins.simtri_ncoll_left h1))).1
    have c3_n1 : (¬ (GeoLib.same_point L M)) := ((GeoLib.Statements.ncoll_distinct L M K (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.simtri_ncoll_left h1))))).1
    have c3_n2 : (¬ (GeoLib.same_point K M)) := ((GeoLib.Statements.ncoll_distinct K M L (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.simtri_ncoll_left h1)))).1
    have c3_p0 : (GeoLib.gt (EuclidGeom.segLen K L) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length K L hwfd1)
    have c3_p1 : (GeoLib.gt (EuclidGeom.segLen L M) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length L M hwfd3)
    have c3_p2 : (GeoLib.gt (EuclidGeom.segLen K M) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length K M hwfd2)
    have c3_s1 : (GeoLib.eqratio K M L M P R Q R) := (GeoLib.Builtins.eqratio_swap_4 (GeoLib.Builtins.eqratio_swap_2 (GeoLib.Builtins.eqratio_alt ((GeoLib.Statements.similar_triangle_property_ratio K M L P R Q (GeoLib.Builtins.simtri_swap_23 h1))).1)))
    have c3_c2 : (((EuclidGeom.segLen L M) * (EuclidGeom.segLen R P)) = ((EuclidGeom.segLen M K) * (EuclidGeom.segLen Q R))) := by
      have h_er_0 : GeoLib.eqratio K M L M P R Q R := c3_s1
      unfold GeoLib.eqratio at h_er_0
      try rw [GeoLib.Builtins.segLen_comm M K] at h_er_0
      try rw [GeoLib.Builtins.segLen_comm M K]
      try rw [GeoLib.Builtins.segLen_comm R P] at h_er_0
      try rw [GeoLib.Builtins.segLen_comm R P]
      linear_combination (-1 : ℝ) * h_er_0
    have c3_a1 : (GeoLib.eqangle K M L P R Q) := (GeoLib.Statements.similar_triangle_property_angle_equal_c1 M K L R P Q (Ne.symm hwfd2) (Ne.symm hwfd3) (Ne.symm (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.simtri_ncoll_right h1))) (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.simtri_ncoll_right h1))) (GeoLib.Builtins.simtri_swap_12 (GeoLib.Builtins.simtri_swap_23 h1)))
    have c3_t1 : ((GeoLib.sinDeg (EuclidGeom.angMeasure L M K)) = (GeoLib.sinDeg (EuclidGeom.angMeasure Q R P))) := ((GeoLib.Statements.trig_eqangle_def L M K Q R P (GeoLib.Builtins.eqangle_swap_rhs (GeoLib.Builtins.eqangle_swap_lhs c2_s4)))).1
    have c3_ar1 : ((EuclidGeom.triArea K L M) = ((((EuclidGeom.segLen L M) * (EuclidGeom.segLen M K)) * (GeoLib.sinDeg (EuclidGeom.angMeasure L M K))) / (2 : ℝ))) := (proof_triangle_area_sas K L M (GeoLib.Builtins.simtri_ncoll_left h1))
    have c3_ar2 : ((EuclidGeom.triArea P Q R) = ((((EuclidGeom.segLen Q R) * (EuclidGeom.segLen R P)) * (GeoLib.sinDeg (EuclidGeom.angMeasure Q R P))) / (2 : ℝ))) := (proof_triangle_area_sas P Q R (GeoLib.Builtins.simtri_ncoll_right h1))
    have c3_ar_nz : (¬ ((EuclidGeom.triArea K L M) = (0 : ℝ))) := by
      rw [c3_ar1]
      exact (div_ne_zero (mul_ne_zero (mul_ne_zero (_root_.ne_of_gt c3_p1) (by rw [GeoLib.Builtins.segLen_comm M K]; exact (_root_.ne_of_gt c3_p2))) (GeoLib.Statements.trig_sin_nonzero_def L M K (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.simtri_ncoll_left h1))))) (by norm_num : (2 : ℝ) ≠ 0))
    have c3_target : (((EuclidGeom.triArea P Q R) / (EuclidGeom.triArea K L M)) = (((EuclidGeom.segLen R P) / (EuclidGeom.segLen M K)) ^ (2 : ℕ))) := by
      have h_a1_ := c3_ar1
      have h_a2_ := c3_ar2
      have h_s_ := c3_t1
      have h_r_ := c3_c2
      have h_b1_ := (_root_.ne_of_gt c3_p2)
      have h_az_ := c3_ar_nz
      try rw [GeoLib.Builtins.segLen_comm M K] at h_a1_
      try rw [GeoLib.Builtins.segLen_comm M K] at h_a2_
      try rw [GeoLib.Builtins.segLen_comm M K] at h_r_
      try rw [GeoLib.Builtins.segLen_comm M K] at h_b1_
      try rw [GeoLib.Builtins.segLen_comm M K]
      try rw [GeoLib.Builtins.segLen_comm R P] at h_a1_
      try rw [GeoLib.Builtins.segLen_comm R P] at h_a2_
      try rw [GeoLib.Builtins.segLen_comm R P] at h_r_
      try rw [GeoLib.Builtins.segLen_comm R P] at h_b1_
      try rw [GeoLib.Builtins.segLen_comm R P]
      try rw [GeoLib.Builtins.angMeasure_comm L M K] at h_a1_
      try rw [GeoLib.Builtins.angMeasure_comm L M K] at h_a2_
      try rw [GeoLib.Builtins.angMeasure_comm L M K] at h_s_
      try rw [GeoLib.Builtins.angMeasure_comm Q R P] at h_a1_
      try rw [GeoLib.Builtins.angMeasure_comm Q R P] at h_a2_
      try rw [GeoLib.Builtins.angMeasure_comm Q R P] at h_s_
      rw [div_pow, div_eq_div_iff h_az_ (pow_ne_zero 2 h_b1_), h_a1_, h_a2_]
      first | rw [h_s_] | rw [← h_s_]
      first | linear_combination (-((EuclidGeom.segLen P R) * (EuclidGeom.segLen K M) * (GeoLib.sinDeg (EuclidGeom.angMeasure P R Q)) / 2)) * h_r_ | linear_combination ((EuclidGeom.segLen P R) * (EuclidGeom.segLen K M) * (GeoLib.sinDeg (EuclidGeom.angMeasure P R Q)) / 2) * h_r_
    exact ⟨c1_goal, c2_s17, c3_target⟩

theorem proof_triangle_area_asa {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : (GeoLib.ncoll A B C))
    : ((EuclidGeom.triArea A B C) = (((((EuclidGeom.segLen B C) ^ (2 : ℕ)) * (GeoLib.sinDeg (EuclidGeom.angMeasure A B C))) * (GeoLib.sinDeg (EuclidGeom.angMeasure A C B))) / ((2 : ℝ) * (GeoLib.sinDeg (EuclidGeom.angMeasure B A C))))) := by
    have s1 : ((EuclidGeom.triArea A B C) = ((((EuclidGeom.segLen B C) * (EuclidGeom.segLen C A)) * (GeoLib.sinDeg (EuclidGeom.angMeasure B C A))) / (2 : ℝ))) := (proof_triangle_area_sas A B C h1)
    have s2 : ((EuclidGeom.triArea C A B) = ((((EuclidGeom.segLen A B) * (EuclidGeom.segLen B C)) * (GeoLib.sinDeg (EuclidGeom.angMeasure A B C))) / (2 : ℝ))) := (proof_triangle_area_sas C A B (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h1)))
    have s3 : ((EuclidGeom.triArea B C A) = ((((EuclidGeom.segLen A B) * (EuclidGeom.segLen C A)) * (GeoLib.sinDeg (EuclidGeom.angMeasure C A B))) / (2 : ℝ))) := by
      have h_raw := (proof_triangle_area_sas B C A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)))
      try rw [GeoLib.Builtins.segLen_comm C A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm C A]
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      try rw [GeoLib.Builtins.triArea_swap_23 B C A] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_23 B C A]
      try rw [GeoLib.Builtins.triArea_swap_12 B A C] at h_raw
      try rw [GeoLib.Builtins.triArea_swap_12 B A C]
      linear_combination h_raw
    have p1 : (¬ ((GeoLib.sinDeg (EuclidGeom.angMeasure B A C)) = (0 : ℝ))) := (GeoLib.Statements.trig_sin_nonzero_def B A C (GeoLib.Builtins.ncoll_swap_12 h1))
    have s4 : (((EuclidGeom.segLen B C) * (GeoLib.sinDeg (EuclidGeom.angMeasure A B C))) = ((EuclidGeom.segLen C A) * (GeoLib.sinDeg (EuclidGeom.angMeasure B A C)))) := by
      apply mul_left_cancel₀ (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h1)))
      try rw [GeoLib.Builtins.segLen_comm C A] at s2
      try rw [GeoLib.Builtins.segLen_comm C A] at s3
      try rw [GeoLib.Builtins.segLen_comm C A]
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s2
      try rw [GeoLib.Builtins.angMeasure_comm C A B] at s3
      try rw [GeoLib.Builtins.angMeasure_comm C A B]
      try rw [GeoLib.Builtins.triArea_swap_23 B C A] at s2
      try rw [GeoLib.Builtins.triArea_swap_23 B C A] at s3
      try rw [GeoLib.Builtins.triArea_swap_23 B C A]
      try rw [GeoLib.Builtins.triArea_swap_12 B A C] at s2
      try rw [GeoLib.Builtins.triArea_swap_12 B A C] at s3
      try rw [GeoLib.Builtins.triArea_swap_12 B A C]
      try rw [GeoLib.Builtins.triArea_swap_12 C A B] at s2
      try rw [GeoLib.Builtins.triArea_swap_12 C A B] at s3
      try rw [GeoLib.Builtins.triArea_swap_12 C A B]
      try rw [GeoLib.Builtins.triArea_swap_23 A C B] at s2
      try rw [GeoLib.Builtins.triArea_swap_23 A C B] at s3
      try rw [GeoLib.Builtins.triArea_swap_23 A C B]
      linear_combination (-2 : ℝ) * s2 + (2 : ℝ) * s3
    have s5 : ((EuclidGeom.triArea A B C) = (((((EuclidGeom.segLen B C) ^ (2 : ℕ)) * (GeoLib.sinDeg (EuclidGeom.angMeasure A B C))) * (GeoLib.sinDeg (EuclidGeom.angMeasure A C B))) / ((2 : ℝ) * (GeoLib.sinDeg (EuclidGeom.angMeasure B A C))))) := by
      have h_pnz_0_eq := s4
      have h_pnz_0_c := (_root_.ne_of_gt (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 h1)))
      have h_pnz_0_d := p1
      try rw [GeoLib.Builtins.segLen_comm C A] at h_pnz_0_eq
      try rw [GeoLib.Builtins.segLen_comm C A] at h_pnz_0_c
      try rw [GeoLib.Builtins.segLen_comm C A] at h_pnz_0_d
      have h_pnz_0_mul := mul_ne_zero h_pnz_0_c h_pnz_0_d
      rw [← h_pnz_0_eq] at h_pnz_0_mul
      have h_nz_d_ := (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) p1)
      rw [eq_div_iff h_nz_d_]
      try rw [GeoLib.Builtins.segLen_comm C A] at s1
      try rw [GeoLib.Builtins.segLen_comm C A] at s4
      try rw [GeoLib.Builtins.segLen_comm C A]
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s1
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at s4
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      linear_combination ((2 * (GeoLib.sinDeg (EuclidGeom.angMeasure B A C)))) * s1 + ((-((EuclidGeom.segLen B C) * (GeoLib.sinDeg (EuclidGeom.angMeasure A C B))))) * s4
    exact s5

theorem proof_triangle_midsegment {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt) (Q : Pt)
    (hwfd1 : (P ≠ Q))
    (h1 : (GeoLib.midp P A B))
    (h2 : (GeoLib.midp Q A C))
    (h3 : (GeoLib.ncoll A B C))
    : ((GeoLib.para_strict (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf B C)) ∧ ((EuclidGeom.segLen P Q) = ((EuclidGeom.segLen B C) / (2 : ℝ)))) := by
    obtain ⟨T, h_T⟩ := GeoLib.Builtins.exists_reflect_point P Q
    have s1 : (GeoLib.parallelogram A P C T) := (proof_parallelogram_judgment_diagonal_bisect A P C T Q h2 h_T (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h3)) (GeoLib.Builtins.midp_between_of_ne h1 (GeoLib.Builtins.ncoll_ne_12 h3))))))
    have s2 : (GeoLib.para_strict (EuclidGeom.lineOf A P) (EuclidGeom.lineOf C T)) := (GeoLib.Statements.parallelogram_def_c1 A P C T (GeoLib.Builtins.quad_ne_12_parallelogram s1) (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle s1))) s1)
    have s3 : (GeoLib.cong A P C T) := ((proof_parallelogram_property_opposite_cong A P C T s1)).1
    have s4 : (GeoLib.cong A P B P) := ((GeoLib.Statements.midpoint_def P A B h1)).1
    have s5 : (GeoLib.cong B P C T) := by
      unfold GeoLib.cong at ⊢ s3 s4
      linear_combination (1 : ℝ) * s3 + (-1 : ℝ) * s4
    have s6 : (GeoLib.para_strict (EuclidGeom.lineOf B P) (EuclidGeom.lineOf C T)) := (GeoLib.Builtins.para_strict_symm (GeoLib.Builtins.para_strict_coll_replace_right (GeoLib.Builtins.para_strict_symm s2) (GeoLib.Builtins.midp_coll h1) (GeoLib.Builtins.coll_refl_23 A P) (GeoLib.Builtins.cong_ne_right s4 (GeoLib.Builtins.quad_ne_12_parallelogram s1))))
    have o1 : (¬ (GeoLib.sameSide A B (EuclidGeom.lineOf P T))) := (GeoLib.Statements.segment_crosses_line_opposite_side A P B T (GeoLib.Builtins.midp_between_of_ne h1 (GeoLib.Builtins.ncoll_ne_12 h3)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle s1)))))
    have o2 : (¬ (GeoLib.sameSide A C (EuclidGeom.lineOf P Q))) := (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Statements.segment_crosses_line_opposite_side A Q C P (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.ncoll_ne_13 h3)) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 h3) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h2)) (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle s1))))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_T))))))))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h1)) (GeoLib.Builtins.quad_ne_12_parallelogram s1)))))
    have o3 : (¬ (GeoLib.sameSide A C (EuclidGeom.lineOf P T))) := (GeoLib.Statements.opposite_side_line_extend A C P Q T hwfd1 o2 (GeoLib.Builtins.midp_coll h_T) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.quad_ne_13_parallelogram (GeoLib.Builtins.parallelogram_cycle s1))))
    have o4 : (GeoLib.sameSide B C (EuclidGeom.lineOf P T)) := (GeoLib.Statements.plane_separation_two_classes A B C P T (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle s1)))) ((GeoLib.Statements.para_strict_noncollinear B P C T s6).2) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.parallelogram_ncoll_123 (GeoLib.Builtins.parallelogram_cycle s1))) o1 o3)
    have s7 : (GeoLib.parallelogram B C T P) := (GeoLib.Builtins.parallelogram_rev (proof_parallelogram_judgment_one_pair_cong_para B P T C (GeoLib.Builtins.cong_swap_rhs s5) (GeoLib.Builtins.para_strict_line_comm_right s6) o4))
    have s8 : (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf P T)) := (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Statements.parallelogram_def_c1 B C T P (GeoLib.Builtins.ncoll_ne_23 h3) (Ne.symm (GeoLib.Builtins.quad_ne_13_parallelogram (GeoLib.Builtins.parallelogram_cycle s1))) s7))
    have s9 : (GeoLib.cong B C P T) := (GeoLib.Builtins.cong_swap_rhs ((proof_parallelogram_property_opposite_cong B C T P s7)).1)
    have s10 : (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf P Q)) := (GeoLib.Builtins.para_strict_coll_replace_right s8 (GeoLib.Builtins.coll_refl_13 P T) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h_T)) hwfd1)
    have s11 : ((EuclidGeom.segLen P T) = ((EuclidGeom.segLen P Q) * (2 : ℝ))) := (((GeoLib.Statements.midpoint_def Q P T h_T)).2).2
    have s12 : ((EuclidGeom.segLen P Q) = ((EuclidGeom.segLen B C) / (2 : ℝ))) := by
      unfold GeoLib.cong at s9
      linear_combination ((-1 : ℝ) / (2 : ℝ)) * s9 + ((-1 : ℝ) / (2 : ℝ)) * s11
    exact ⟨(GeoLib.Builtins.para_strict_symm s10), s12⟩

theorem proof_median_trisect {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (G : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.midp D B C))
    (h3 : (GeoLib.midp E A C))
    (h4 : (GeoLib.coll A D G))
    (h5 : (GeoLib.coll B E G))
    : (((EuclidGeom.segLen A G) = ((EuclidGeom.segLen G D) * (2 : ℝ))) ∧ ((EuclidGeom.segLen B G) = ((EuclidGeom.segLen G E) * (2 : ℝ)))) := by
    obtain ⟨P, h_P⟩ := GeoLib.Builtins.exists_midpoint G A
    obtain ⟨Q, h_Q⟩ := GeoLib.Builtins.exists_midpoint G B
    have p1 : (¬ (GeoLib.sameSide A C (EuclidGeom.lineOf B E))) := (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Statements.segment_crosses_line_opposite_side A E C B (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.ncoll_ne_13 h1)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 h1) (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.ncoll_ne_13 h1)))))))
    have p2 : (GeoLib.interior D B E C) := (GeoLib.Statements.interior_from_segment_point E B C D (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)) (GeoLib.Builtins.between_symm (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.ncoll_ne_13 h1)))))) (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.ncoll_ne_23 h1)))
    have p3 : (GeoLib.sameSide C D (EuclidGeom.lineOf B E)) := (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides B E C D p2)).1)
    have p4 : (¬ (GeoLib.sameSide A D (EuclidGeom.lineOf B E))) := (GeoLib.Builtins.not_sameSide_symm (GeoLib.Statements.same_side_opposite_side C D A (EuclidGeom.lineOf B E) p3 (GeoLib.Builtins.not_sameSide_symm p1)))
    have p5 : (¬ (GeoLib.sameSide_inclusive A D (EuclidGeom.lineOf B E))) := (GeoLib.Statements.opposite_side_strict A D B E p4 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 h1) (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.ncoll_ne_13 h1)))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear B E C D p3).2))))
    have p6 : (GeoLib.between A G D) := (GeoLib.Statements.opposite_side_crossing_between A D B E G p5 h5 h4)
    have q1 : (¬ (GeoLib.sameSide B C (EuclidGeom.lineOf A D))) := (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Statements.segment_crosses_line_opposite_side B D C A (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.ncoll_ne_23 h1)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left h1 (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.ncoll_ne_23 h1)))))))
    have q2 : (GeoLib.interior E A D C) := (GeoLib.Statements.interior_from_segment_point D A C E (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_23 h1) (GeoLib.Builtins.between_symm (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.ncoll_ne_23 h1)))))) (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.ncoll_ne_13 h1)))
    have q3 : (GeoLib.sameSide C E (EuclidGeom.lineOf A D)) := (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides A D C E q2)).1)
    have q4 : (¬ (GeoLib.sameSide B E (EuclidGeom.lineOf A D))) := (GeoLib.Builtins.not_sameSide_symm (GeoLib.Statements.same_side_opposite_side C E B (EuclidGeom.lineOf A D) q3 (GeoLib.Builtins.not_sameSide_symm q1)))
    have q5 : (¬ (GeoLib.sameSide_inclusive B E (EuclidGeom.lineOf A D))) := (GeoLib.Statements.opposite_side_strict B E A D q4 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left h1 (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.ncoll_ne_23 h1)))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear A D C E q3).2))))
    have q6 : (GeoLib.between B G E) := (GeoLib.Statements.opposite_side_crossing_between B E A D G q5 h4 h5)
    have r1 : (GeoLib.between D G P) := (GeoLib.Builtins.between_symm ((GeoLib.Statements.between_exchange A P G D (GeoLib.Builtins.between_symm (GeoLib.Builtins.midp_between_of_ne h_P (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 p5) (GeoLib.Builtins.coll_swap_23 h5))))) p6)).1)
    have r2 : (GeoLib.between E G Q) := (GeoLib.Builtins.between_symm ((GeoLib.Statements.between_exchange B Q G E (GeoLib.Builtins.between_symm (GeoLib.Builtins.midp_between_of_ne h_Q (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 q5) (GeoLib.Builtins.coll_swap_23 h4))))) q6)).1)
    have n0 : (GeoLib.ncoll A B G) := (proof_collinear_point_off_line B G A A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 p5) q6))) (GeoLib.Builtins.coll_refl_13 A B) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h1)))
    have m1 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf D E)) := (GeoLib.Builtins.para_strict_line_comm_left (GeoLib.Builtins.para_strict_symm ((proof_triangle_midsegment C B A D E (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear B E C D p3).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h2)))))) (GeoLib.Builtins.midp_symm h2) (GeoLib.Builtins.midp_symm h3) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1))))).1))
    have m2 : ((EuclidGeom.segLen D E) = ((EuclidGeom.segLen B A) / (2 : ℝ))) := ((proof_triangle_midsegment C B A D E (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear B E C D p3).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h2)))))) (GeoLib.Builtins.midp_symm h2) (GeoLib.Builtins.midp_symm h3) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1))))).2
    have m3 : (GeoLib.para_strict (EuclidGeom.lineOf A B) (EuclidGeom.lineOf P Q)) := (GeoLib.Builtins.para_strict_symm ((proof_triangle_midsegment G A B P Q (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_23 n0) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h_Q)) (GeoLib.Builtins.between_ne_23 r2))))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h4)) (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear B E C D p3).2))) (GeoLib.Builtins.coll_swap_23 h5))))) (GeoLib.Builtins.between_coll r1) (GeoLib.Builtins.between_ne_13 r1))))) h_P h_Q (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 n0)))).1)
    have m4 : ((EuclidGeom.segLen Q P) = ((EuclidGeom.segLen B A) / (2 : ℝ))) := ((proof_triangle_midsegment G B A Q P (Ne.symm (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_23 n0) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h_Q)) (GeoLib.Builtins.between_ne_23 r2))))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 h4)) (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear B E C D p3).2))) (GeoLib.Builtins.coll_swap_23 h5))))) (GeoLib.Builtins.between_coll r1) (GeoLib.Builtins.between_ne_13 r1)))))) h_Q h_P (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 n0))))).2
    have n1 : (GeoLib.ncoll A P Q) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear P Q A B (GeoLib.Builtins.para_strict_symm m3))).1))
    have n2 : (GeoLib.ncoll B D E) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E B A (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_symm m1)))).1))
    have na : (GeoLib.ncoll A D E) := (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear D E A B (GeoLib.Builtins.para_strict_symm m1))).1))
    have n3 : (GeoLib.ncoll D P Q) := (proof_collinear_point_off_line P Q G D (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_23 n0) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h_Q)) (GeoLib.Builtins.between_ne_23 r2))))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h_P)) (GeoLib.Builtins.between_ne_23 r1)))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll r1))) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_13 r1)))
    have n4 : (GeoLib.ncoll D E Q) := (proof_collinear_point_off_line E Q D D (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear B E C D p3).2)))) (GeoLib.Builtins.coll_trans_ne (GeoLib.Builtins.coll_swap_12 h5) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h_Q))) (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 q5) (GeoLib.Builtins.coll_swap_23 h4))) (GeoLib.Builtins.between_ne_13 r2)))) (GeoLib.Builtins.coll_refl_13 D E) (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear B E C D p3).1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h2))))))))
    have t1 : (GeoLib.para_strict (EuclidGeom.lineOf D E) (EuclidGeom.lineOf P Q)) := (proof_parallel_transitive D E P Q A B (GeoLib.Builtins.para_strict_symm m1) (GeoLib.Builtins.para_strict_symm m3) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 ((GeoLib.Statements.same_side_noncollinear A D C E q3).2)))) (GeoLib.Builtins.coll_trans_ne (GeoLib.Builtins.coll_swap_12 h4) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h_P))) (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.not_sameSide_inclusive_ncoll_1 p5) (GeoLib.Builtins.coll_swap_23 h5))) (GeoLib.Builtins.between_ne_13 r1))) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 n3)))
    have c1 : (GeoLib.cong D E P Q) := by
      unfold GeoLib.cong at ⊢
      try rw [GeoLib.Builtins.segLen_comm B A] at m2
      try rw [GeoLib.Builtins.segLen_comm B A] at m4
      try rw [GeoLib.Builtins.segLen_comm B A]
      try rw [GeoLib.Builtins.segLen_comm Q P] at m2
      try rw [GeoLib.Builtins.segLen_comm Q P] at m4
      try rw [GeoLib.Builtins.segLen_comm Q P]
      linear_combination (1 : ℝ) * m2 + (-1 : ℝ) * m4
    have u1 : (¬ (GeoLib.between E Q G)) := (GeoLib.Builtins.not_between_symm ((GeoLib.Statements.between_unique_middle Q G E (GeoLib.Builtins.between_symm r2))).1)
    have u2 : (¬ (GeoLib.between G D P)) := ((GeoLib.Statements.between_unique_middle D G P r1)).1
    have u3 : (GeoLib.sameSide E G (EuclidGeom.lineOf D Q)) := (GeoLib.Builtins.sameSide_line_comm (GeoLib.Statements.out_same_side Q D E G (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.between_coll r2)) u1 (GeoLib.Builtins.ne_gt_segLen_zero (Ne.symm (GeoLib.Builtins.between_ne_23 r2))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 n4))))
    have u4 : (GeoLib.sameSide G P (EuclidGeom.lineOf D Q)) := (GeoLib.Statements.out_same_side D Q G P (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.between_coll r1)) u2 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.between_ne_13 r1)) ((GeoLib.Statements.same_side_noncollinear D Q E G u3).2))
    have u5 : (GeoLib.sameSide E P (EuclidGeom.lineOf D Q)) := (GeoLib.Statements.same_side_transitive G E P (EuclidGeom.lineOf D Q) (GeoLib.Builtins.sameSide_symm u3) u4)
    have t3 : (GeoLib.parallelogram D E P Q) := (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle (proof_parallelogram_judgment_one_pair_cong_para E D Q P (GeoLib.Builtins.cong_swap_rhs (GeoLib.Builtins.cong_swap_lhs c1)) (GeoLib.Builtins.para_strict_line_comm_right (GeoLib.Builtins.para_strict_line_comm_left t1)) u5)))
    have s5 : (GeoLib.midp G D P) := ((proof_parallelogram_property_diagonal_bisect D E P Q G t3 (GeoLib.Builtins.between_coll r1) (GeoLib.Builtins.between_coll r2))).1
    have s6 : (GeoLib.midp G E Q) := ((proof_parallelogram_property_diagonal_bisect E D Q P G (GeoLib.Builtins.parallelogram_rev (GeoLib.Builtins.parallelogram_cycle t3)) (GeoLib.Builtins.between_coll r2) (GeoLib.Builtins.between_coll r1))).1
    have s7 : (GeoLib.cong D G G P) := (GeoLib.Builtins.cong_swap_rhs ((GeoLib.Statements.midpoint_def G D P s5)).1)
    have s8 : (GeoLib.cong E G G Q) := (GeoLib.Builtins.cong_swap_rhs ((GeoLib.Statements.midpoint_def G E Q s6)).1)
    have s9 : ((EuclidGeom.segLen G A) = ((EuclidGeom.segLen G P) * (2 : ℝ))) := (((GeoLib.Statements.midpoint_def P G A h_P)).2).2
    have s10 : ((EuclidGeom.segLen G B) = ((EuclidGeom.segLen G Q) * (2 : ℝ))) := (((GeoLib.Statements.midpoint_def Q G B h_Q)).2).2
    have s11 : ((EuclidGeom.segLen A G) = ((EuclidGeom.segLen G D) * (2 : ℝ))) := by
      unfold GeoLib.cong at s7
      try rw [GeoLib.Builtins.segLen_comm G A] at s7
      try rw [GeoLib.Builtins.segLen_comm G A] at s9
      try rw [GeoLib.Builtins.segLen_comm G A]
      try rw [GeoLib.Builtins.segLen_comm G D] at s7
      try rw [GeoLib.Builtins.segLen_comm G D] at s9
      try rw [GeoLib.Builtins.segLen_comm G D]
      linear_combination (-2 : ℝ) * s7 + (1 : ℝ) * s9
    have s12 : ((EuclidGeom.segLen B G) = ((EuclidGeom.segLen G E) * (2 : ℝ))) := by
      unfold GeoLib.cong at s8
      try rw [GeoLib.Builtins.segLen_comm G B] at s8
      try rw [GeoLib.Builtins.segLen_comm G B] at s10
      try rw [GeoLib.Builtins.segLen_comm G B]
      try rw [GeoLib.Builtins.segLen_comm G E] at s8
      try rw [GeoLib.Builtins.segLen_comm G E] at s10
      try rw [GeoLib.Builtins.segLen_comm G E]
      linear_combination (-2 : ℝ) * s8 + (1 : ℝ) * s10
    exact ⟨s11, s12⟩

theorem proof_centroid_concurrency {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (D : Pt) (E : Pt) (F : Pt) (G : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.midp D B C))
    (h3 : (GeoLib.midp E A C))
    (h4 : (GeoLib.midp F A B))
    (h5 : (GeoLib.coll A D G))
    (h6 : (GeoLib.coll B E G))
    : (GeoLib.coll C F G) := by
    have k0 : (¬ (GeoLib.same_point B C)) := ((GeoLib.Statements.ncoll_distinct B C A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)))).1
    have k9 : (¬ (GeoLib.same_point A B)) := ((GeoLib.Statements.ncoll_distinct A B C h1)).1
    have k1 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B C (GeoLib.Builtins.ncoll_ne_23 h1))
    have k2 : (GeoLib.gt (EuclidGeom.segLen A B) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length A B (GeoLib.Builtins.ncoll_ne_12 h1))
    have k3 : (GeoLib.between B D C) := (GeoLib.Statements.midpoint_between D B C h2 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_23 h1)))
    have k4 : (GeoLib.between A F B) := (GeoLib.Statements.midpoint_between F A B h4 (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_12 h1)))
    have k5 : (¬ (GeoLib.para_strict (EuclidGeom.lineOf A D) (EuclidGeom.lineOf C F))) := (GeoLib.Statements.two_interior_cevians_not_parallel A C B D F (GeoLib.Builtins.ncoll_swap_23 h1) (GeoLib.Builtins.between_symm (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.ncoll_ne_23 h1))) (GeoLib.Builtins.between_symm (GeoLib.Builtins.midp_between_of_ne h4 (GeoLib.Builtins.ncoll_ne_12 h1))))
    obtain ⟨Gp, h_Gp_1, h_Gp_2⟩ := GeoLib.Builtins.exists_intersection_lines (EuclidGeom.lineOf A D) (EuclidGeom.lineOf C F) (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_23 h1) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h2)))))) (GeoLib.Builtins.validLine_lineOf (GeoLib.Builtins.ncoll_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1))) (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h4)))))) (GeoLib.Builtins.not_para_of_not_para_strict_ncoll k5 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_23 h1) (GeoLib.Builtins.between_symm (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.ncoll_ne_23 h1))))))
    have s1 : ((EuclidGeom.segLen A G) = ((EuclidGeom.segLen G D) * (2 : ℝ))) := ((proof_median_trisect A B C D E G h1 h2 h3 h5 h6)).1
    have s2 : ((EuclidGeom.segLen A Gp) = ((EuclidGeom.segLen Gp D) * (2 : ℝ))) := ((proof_median_trisect A C B D F Gp (GeoLib.Builtins.ncoll_swap_23 h1) (GeoLib.Builtins.midp_symm h2) h4 (GeoLib.Builtins.coll_of_onLine_lineOf h_Gp_1) (GeoLib.Builtins.coll_of_onLine_lineOf h_Gp_2))).1
    have s3 : (GeoLib.eqratio A G A Gp D G D Gp) := by
      unfold GeoLib.eqratio
      have h_ms_0 := s1
      try rw [GeoLib.Builtins.segLen_comm G D] at h_ms_0
      have h_ms_1 := s2
      try rw [GeoLib.Builtins.segLen_comm Gp D] at h_ms_1
      try rw [h_ms_0]
      try rw [h_ms_1]
      try rw [h_ms_0]
      try rw [h_ms_1]
      first | done | linear_combination
    have p1 : (¬ (GeoLib.sameSide A C (EuclidGeom.lineOf B E))) := (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Statements.segment_crosses_line_opposite_side A E C B (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.ncoll_ne_13 h1)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 h1) (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.ncoll_ne_13 h1)))))))
    have p2 : (GeoLib.interior D B E C) := (GeoLib.Statements.interior_from_segment_point E B C D (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1)) (GeoLib.Builtins.between_symm (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.ncoll_ne_13 h1)))))) (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.ncoll_ne_23 h1)))
    have p3 : (GeoLib.sameSide C D (EuclidGeom.lineOf B E)) := (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides B E C D p2)).1)
    have p4 : (¬ (GeoLib.sameSide A D (EuclidGeom.lineOf B E))) := (GeoLib.Builtins.not_sameSide_symm (GeoLib.Statements.same_side_opposite_side C D A (EuclidGeom.lineOf B E) p3 (GeoLib.Builtins.not_sameSide_symm p1)))
    have p5 : (¬ (GeoLib.sameSide_inclusive A D (EuclidGeom.lineOf B E))) := (GeoLib.Statements.opposite_side_strict A D B E p4 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 h1) (GeoLib.Builtins.midp_between_of_ne h3 (GeoLib.Builtins.ncoll_ne_13 h1)))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear B E C D p3).2))))
    have d6 : (GeoLib.between A G D) := (GeoLib.Statements.opposite_side_crossing_between A D B E G p5 h6 h5)
    have q1 : (¬ (GeoLib.sameSide A B (EuclidGeom.lineOf C F))) := (GeoLib.Builtins.not_sameSide_line_comm (GeoLib.Statements.segment_crosses_line_opposite_side A F B C (GeoLib.Builtins.midp_between_of_ne h4 (GeoLib.Builtins.ncoll_ne_12 h1)) (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h1)) (GeoLib.Builtins.midp_between_of_ne h4 (GeoLib.Builtins.ncoll_ne_12 h1)))))))
    have q2 : (GeoLib.interior D B F C) := (GeoLib.Statements.interior_from_segment_point F B C D (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 h1))) (GeoLib.Builtins.between_symm (GeoLib.Builtins.midp_between_of_ne h4 (GeoLib.Builtins.ncoll_ne_12 h1))))))) (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.ncoll_ne_23 h1)))
    have q3 : (GeoLib.sameSide B D (EuclidGeom.lineOf C F)) := (GeoLib.Builtins.sameSide_symm ((GeoLib.Statements.interior_sides C F B D (GeoLib.Builtins.interior_symm q2))).1)
    have q4 : (¬ (GeoLib.sameSide A D (EuclidGeom.lineOf C F))) := (GeoLib.Builtins.not_sameSide_symm (GeoLib.Statements.same_side_opposite_side B D A (EuclidGeom.lineOf C F) q3 (GeoLib.Builtins.not_sameSide_symm q1)))
    have q5 : (¬ (GeoLib.sameSide_inclusive A D (EuclidGeom.lineOf C F))) := (GeoLib.Statements.opposite_side_strict A D C F q4 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_between_left (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 h1)) (GeoLib.Builtins.midp_between_of_ne h4 (GeoLib.Builtins.ncoll_ne_12 h1)))) (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.same_side_noncollinear C F B D q3).2))))
    have d7 : (GeoLib.between A Gp D) := (GeoLib.Statements.opposite_side_crossing_between A D C F Gp q5 (GeoLib.Builtins.coll_of_onLine_lineOf h_Gp_2) (GeoLib.Builtins.coll_of_onLine_lineOf h_Gp_1))
    have s6 : (GeoLib.same_point G Gp) := (GeoLib.Statements.segment_ratio_point_unique A D G Gp d6 d7 (GeoLib.Builtins.eqratio_alt s3))
    have s7 : (GeoLib.coll C F G) := (GeoLib.Statements.coll_same_point_extend C F G Gp (GeoLib.Builtins.coll_of_onLine_lineOf h_Gp_2) s6)
    exact s7

theorem proof_midsegment_converse {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt) (P : Pt) (Q : Pt)
    (h1 : (GeoLib.ncoll A B C))
    (h2 : (GeoLib.midp P A B))
    (h3 : (GeoLib.para_strict (EuclidGeom.lineOf P Q) (EuclidGeom.lineOf B C)))
    (h4 : (GeoLib.coll A Q C))
    : (GeoLib.midp Q A C) := by
    obtain ⟨Q_prime, h_Q_prime⟩ := GeoLib.Builtins.exists_midpoint A C
    let LAC : EuclidGeom.Line Pt := EuclidGeom.lineOf A C
    have h_LAC_1 : GeoLib.onLine A LAC := GeoLib.Builtins.onLine_lineOf_left (GeoLib.Builtins.ncoll_ne_13 h1)
    have h_LAC_2 : GeoLib.onLine C LAC := GeoLib.Builtins.onLine_lineOf_right (GeoLib.Builtins.ncoll_ne_13 h1)
    have s1 : (GeoLib.para_strict (EuclidGeom.lineOf B C) (EuclidGeom.lineOf P Q_prime)) := (GeoLib.Builtins.para_strict_symm ((proof_triangle_midsegment A B C P Q_prime (GeoLib.Builtins.ncoll_ne_12 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_transfer_coll_ne (GeoLib.Builtins.ncoll_swap_12 h1) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h_Q_prime)) (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h_Q_prime (GeoLib.Builtins.ncoll_ne_13 h1))))))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h2)) (GeoLib.Builtins.between_ne_12 (GeoLib.Builtins.midp_between_of_ne h2 (GeoLib.Builtins.ncoll_ne_12 h1))))))) h2 h_Q_prime h1)).1)
    have s2 : (GeoLib.coll P Q Q_prime) := (GeoLib.Statements.parallel_unique P Q Q_prime (EuclidGeom.lineOf B C) h3 (GeoLib.Builtins.para_strict_symm s1))
    have s3 : (GeoLib.ncoll A C P) := (proof_collinear_point_off_line C P Q_prime A (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.ncoll_swap_23 ((GeoLib.Statements.para_strict_noncollinear P Q_prime B C (GeoLib.Builtins.para_strict_symm s1)).2))) (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 (GeoLib.Builtins.midp_coll h_Q_prime))) (GeoLib.Builtins.ne_gt_segLen_zero (GeoLib.Builtins.ncoll_ne_13 h1)))
    have dAC : (¬ (GeoLib.same_point A C)) := ((GeoLib.Statements.ncoll_distinct A C B (GeoLib.Builtins.ncoll_swap_23 h1))).1
    have s4 : (GeoLib.coll A C Q_prime) := (GeoLib.Builtins.coll_swap_23 (((GeoLib.Statements.midpoint_def Q_prime A C h_Q_prime)).2).1)
    have s5 : (GeoLib.onLine Q LAC) := (GeoLib.Statements.line_membership_from_collinear LAC A C Q h_LAC_1 h_LAC_2 (GeoLib.Builtins.coll_swap_23 h4) (GeoLib.Builtins.ncoll_ne_13 h1))
    have s6 : (GeoLib.onLine Q_prime LAC) := (GeoLib.Statements.line_membership_from_collinear LAC A C Q_prime h_LAC_1 h_LAC_2 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.midp_coll h_Q_prime)) (GeoLib.Builtins.ncoll_ne_13 h1))
    by_cases h_em : (GeoLib.same_point Q Q_prime)
    · have c1 := h_em
      have c1_s7 : (GeoLib.midp Q A C) := by
        have h_sub := h_Q_prime
        have h_eq_ := c1
        unfold GeoLib.same_point at h_eq_
        first | (rw [h_eq_] at h_sub; exact h_sub) | (rw [← h_eq_] at h_sub; exact h_sub) | (rw [h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub) | (rw [← h_eq_] at h_sub; exact GeoLib.Builtins.perp_line_comm_right h_sub)
      exact c1_s7
    · have c2 := h_em
      have c2_s7 : (GeoLib.onLine P LAC) := (GeoLib.Statements.line_membership_from_collinear LAC Q Q_prime P s5 s6 (GeoLib.Builtins.coll_swap_23 (GeoLib.Builtins.coll_swap_12 s2)) c2)
      have c2_s8 : (GeoLib.coll A C P) := (GeoLib.Statements.line_membership_collinear LAC A C P h_LAC_1 h_LAC_2 c2_s7 (GeoLib.Builtins.ncoll_ne_13 h1))
      exact False.elim (s3 (GeoLib.Builtins.coll_of_onLine_lineOf c2_s7))

theorem proof_trig_special_30_60 {Pt : Type} [EuclidGeom Pt] [EuclidGeomAxioms Pt] (A : Pt) (B : Pt) (C : Pt)
    (h1 : ((EuclidGeom.angMeasure A B C) = (90 : ℝ)))
    (h2 : ((EuclidGeom.angMeasure B A C) = (30 : ℝ)))
    : (((GeoLib.sinDeg (EuclidGeom.angMeasure B A C)) = ((1 : ℝ) / (2 : ℝ))) ∧ ((GeoLib.cosDeg (EuclidGeom.angMeasure B C A)) = ((1 : ℝ) / (2 : ℝ)))) := by
    have n0a : (GeoLib.gt (EuclidGeom.angMeasure A B C) (0 : ℝ)) := by
      have h_diff : ((EuclidGeom.angMeasure A B C) - (0 : ℝ)) = (90 : ℝ) := by
        linear_combination (1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have n0b : (GeoLib.gt (180 : ℝ) (EuclidGeom.angMeasure A B C)) := by
      have h_diff : ((180 : ℝ) - (EuclidGeom.angMeasure A B C)) = (90 : ℝ) := by
        linear_combination (-1 : ℝ) * h1
      exact GeoLib.Builtins.gt_of_linear_pos h_diff (by norm_num : (90 : ℝ) > 0)
    have n0 : (GeoLib.ncoll A B C) := (GeoLib.Statements.angle_range_noncollinear A B C n0a n0b)
    have n1 : (¬ (GeoLib.same_point B C)) := ((GeoLib.Statements.ncoll_distinct B C A (GeoLib.Builtins.ncoll_swap_23 (GeoLib.Builtins.ncoll_swap_12 (GeoLib.Builtins.right_angle_ncoll h1))))).1
    have n2 : (GeoLib.gt (EuclidGeom.segLen B C) (0 : ℝ)) := (GeoLib.Statements.distinct_points_positive_length B C (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1)))
    have n3 : (¬ ((EuclidGeom.segLen B C) = (0 : ℝ))) := by
      have h_diff : ((EuclidGeom.segLen B C) - (0 : ℝ)) = ((EuclidGeom.segLen B C) - (0 : ℝ)) := by
        first | done | linear_combination
      have h_gt_ := GeoLib.Builtins.gt_of_linear_pos h_diff (GeoLib.Builtins.gt_sub_pos n2)
      exact sub_ne_zero.mp (GeoLib.Builtins.ne_zero_of_gt_zero (GeoLib.Builtins.gt_sub_pos h_gt_))
    have c1_s0 : ((EuclidGeom.segLen A C) = ((EuclidGeom.segLen B C) * (2 : ℝ))) := ((proof_triangle_30_60_90 A B C h1 h2)).1
    have c1_s1 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left (GeoLib.Statements.perpendicular_judgment_angle A B C B (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1))) h1 (GeoLib.Builtins.coll_refl_23 C B))))
    have c1_s2 : (((EuclidGeom.segLen A C) * (GeoLib.sinDeg (EuclidGeom.angMeasure B A C))) = (EuclidGeom.segLen B C)) := (GeoLib.Statements.trig_right_triangle_def_c2 A B C (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1)) c1_s1)
    have c1_s3 : ((GeoLib.sinDeg (EuclidGeom.angMeasure B A C)) = ((1 : ℝ) / (2 : ℝ))) := by
      apply mul_left_cancel₀ n3
      have h_sub_eq_ := c1_s0
      try rw [h_sub_eq_]
      have h_sc_0 := c1_s2
      try rw [h_sub_eq_] at h_sc_0
      linear_combination (1 / 2 : ℝ) * h_sc_0
    have c2_s0 : (GeoLib.perp (EuclidGeom.lineOf A B) (EuclidGeom.lineOf B C)) := (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left (GeoLib.Statements.perpendicular_judgment_angle A B C B (Ne.symm (GeoLib.Builtins.ncoll_ne_23 (GeoLib.Builtins.right_angle_ncoll h1))) h1 (GeoLib.Builtins.coll_refl_23 C B))))
    have c2_s1 : (((GeoLib.cosDeg (EuclidGeom.angMeasure B C A)) * (EuclidGeom.segLen A C)) = (EuclidGeom.segLen B C)) := by
      have h_raw := (GeoLib.Statements.trig_right_triangle_def_c1 C B A (Ne.symm (GeoLib.Builtins.ncoll_ne_13 (GeoLib.Builtins.right_angle_ncoll h1))) (GeoLib.Builtins.perp_line_comm_right (GeoLib.Builtins.perp_line_comm_left (GeoLib.Builtins.perp_symm c1_s1))))
      try rw [GeoLib.Builtins.segLen_comm C A] at h_raw
      try rw [GeoLib.Builtins.segLen_comm C A]
      try rw [GeoLib.Builtins.segLen_comm C B] at h_raw
      try rw [GeoLib.Builtins.segLen_comm C B]
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_raw
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      linear_combination h_raw
    have c2_s2 : ((EuclidGeom.segLen A C) = ((EuclidGeom.segLen B C) * (2 : ℝ))) := ((proof_triangle_30_60_90 A B C h1 h2)).1
    have c2_s3 : ((GeoLib.cosDeg (EuclidGeom.angMeasure B C A)) = ((1 : ℝ) / (2 : ℝ))) := by
      apply mul_left_cancel₀ n3
      have h_sub_eq_ := c2_s1
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sub_eq_
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      try rw [← h_sub_eq_]
      have h_sc_0 := c2_s2
      try rw [← h_sub_eq_] at h_sc_0
      try rw [GeoLib.Builtins.angMeasure_comm B C A] at h_sc_0
      try rw [GeoLib.Builtins.angMeasure_comm B C A]
      linear_combination (((-1 / 2 : ℝ) * (GeoLib.cosDeg (EuclidGeom.angMeasure A C B)))) * h_sc_0
    exact ⟨c1_s3, c2_s3⟩

end GeoLib.Proofs
