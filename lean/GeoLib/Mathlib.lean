import GeoLib.Mathlib.Bridge
import GeoLib.Mathlib.PredicateBridge
import GeoLib.Mathlib.CoreAxioms
import GeoLib.Mathlib.OrderUnproved
import GeoLib.Mathlib.AngleUnproved
import GeoLib.Mathlib.CircleUnproved

/-!
# GeoLib.Mathlib — Zero-Axiom Consistency of `GeoLib.EuclidGeomAxioms` on Mathlib4 `E2`

Assembles the full `GeoLib.EuclidGeomAxioms E2` instance on Mathlib4's
`E2 := EuclideanSpace ℝ (Fin 2)` by discharging all 41 fields of
`GeoLib.UnprovedStatements E2` without custom axioms or `sorry`.
-/

namespace GeoLib.Mathlib

instance instUnprovedStatementsE2 : GeoLib.UnprovedStatements E2 where
  between_endpoints_distinct := u_between_endpoints_distinct
  between_left_distinct := u_between_left_distinct
  between_right_distinct := u_between_right_distinct
  chord_between_incircle := fun W U V X => u_chord_between_incircle U V X W
  col_inc_onc2_between := fun W U V P => u_col_inc_onc2_between U V P W
  crossbar := u_crossbar
  cyclic_quad_orientation_negative := u_cyclic_quad_orientation_negative
  cyclic_quad_orientation_negative_other := u_cyclic_quad_orientation_negative_other
  cyclic_quad_orientation_positive := u_cyclic_quad_orientation_positive
  cyclic_quad_orientation_positive_other := u_cyclic_quad_orientation_positive_other
  farthest_point_through_center := fun D F G H => u_farthest_point_through_center D H F G
  foot_between_when_angles_acute := u_foot_between_when_angles_acute
  interior_from_segment_point := u_interior_from_segment_point
  interior_from_smaller_angle := u_interior_from_smaller_angle
  interior_opposite_sides := u_interior_opposite_sides
  interior_point_angle_greater := u_interior_point_angle_greater
  interior_trans := fun A B C P Q => u_interior_trans P Q A B C
  line_circle_two_points := fun W U V X => u_line_circle_two_points U V X W
  line_separation_opposite_ray := u_line_separation_opposite_ray
  midpoint_between := u_midpoint_between
  midpoint_same_endpoint := u_midpoint_same_endpoint
  onc2_mid_incircle := fun O W U V M => u_onc2_mid_incircle O U V M W
  opposite_side_crossing_between := u_opposite_side_crossing_between
  out_same_side := u_out_same_side
  para_strict_same_side := u_para_strict_same_side
  parallelogram_diagonal_opposite_side := u_parallelogram_diagonal_opposite_side
  parallelogram_vertex_interior_opposite_angle := u_parallelogram_vertex_interior_opposite_angle
  perpendicular_crossing_strict_opposite := u_perpendicular_crossing_strict_opposite
  plane_separation_two_classes := u_plane_separation_two_classes
  ray_shorter_between := u_ray_shorter_between
  same_side_opposite_side := u_same_side_opposite_side
  same_side_transitive := u_same_side_transitive
  segment_crosses_line_opposite_side := u_segment_crosses_line_opposite_side
  strict_opposite_to_ts := u_strict_opposite_to_ts
  tangent_secant_noncollinear := fun P A B T O W => u_tangent_secant_noncollinear O P T A B W
  ts2_interior := u_ts2_interior
  ts_line_swap := u_ts_line_swap
  ts_points_distinct := u_ts_points_distinct
  ts_points_swap := u_ts_points_swap
  ts_to_strict_opposite := u_ts_to_strict_opposite
  two_interior_cevians_not_parallel := u_two_interior_cevians_not_parallel

instance instEuclidGeomAxiomsE2 : GeoLib.EuclidGeomAxioms E2 := {}

theorem euclidGeomAxioms_E2_consistent : Nonempty (GeoLib.EuclidGeomAxioms E2) :=
  ⟨instEuclidGeomAxiomsE2⟩

end GeoLib.Mathlib
