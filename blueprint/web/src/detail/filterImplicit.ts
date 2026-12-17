import type { BlueprintData, FlowData, FlowNode, FlowRow } from '../types'

const FORMAL_DEFINITIONS = new Set<string>([
  'alternate_interior_def', 'alternate_interior_from_position', 'alternate_interior_on_segment',
  'angle_bisector_ncoll', 'angle_bisector_ray_interior',
  'angle_range_noncollinear', 'angle_same_point_extend', 'angle_sum_split',
  'arc_complement', 'ccw_flip', 'ccw_same_side',
  'circle_center_inside', 'circle_image_compose', 'circle_image_sameCircle_transfer',
  'circle_interior_boundary_distinct', 'coll_same_point_extend', 'collinear_triangle_area_zero',
  'corresponding_def', 'corresponding_from_position',
  'directed_angle_projection', 'directed_angle_projection_reflex', 'directed_straight_angle',
  'distinct_points_positive_length', 'eqratio_gt_transfer',
  'image_circle_center', 'image_circle_is_similar', 'image_circle_onCircle_transfer', 'image_circle_tangent_transfer',
  'interior_from_two_sides', 'interior_sides',
  'isometry_compose', 'isometry_inverse', 'isometry_preserves_congruence',
  'length_same_point_extend',
  'line_image_compose', 'line_image_onLine_transfer', 'line_image_oppositeSide_transfer',
  'line_image_para_transfer', 'line_image_perp_transfer', 'line_image_sameSide_transfer',
  'line_membership_from_collinear', 'major_arc_distinct',
  'ncoll_distinct', 'noncollinear_angle_range',
  'onRay_collinear_forward', 'onRay_from_collinear_forward',
  'opposite_side_ccw', 'opposite_side_line_extend', 'opposite_side_strict', 'opposite_side_strict_noncollinear',
  'orientation_preserving_ccw', 'orientation_preserving_compose', 'orientation_preserving_compose_reversing', 'orientation_preserving_inverse',
  'orientation_reversing_ccw', 'orientation_reversing_compose', 'orientation_reversing_compose_reverse', 'orientation_reversing_inverse',
  'outCircle_def', 'outCircle_intro',
  'para_line_extend', 'para_strict_noncollinear',
  'perp_endpoints_distinct', 'perp_line_extend', 'perp_same_point_extend',
  'perpendicular_line_segment', 'perpendicular_lines_intersection_unique',
  'point_image_between', 'point_image_collinear', 'point_image_eqangle', 'point_image_eqratio',
  'point_image_ncoll', 'point_image_para', 'point_image_perp',
  'positive_length_distinct',
  'radius_homothety_center_fixed', 'radius_homothety_preserves_radius',
  'sameCircle_centers_equal', 'sameCircle_from_common_center_point', 'sameCircle_from_equal_center_radii', 'sameCircle_onCircle_transfer',
  'same_point_collinear', 'same_point_zero_length',
  'same_side_ccw', 'same_side_interior_def', 'same_side_interior_from_position',
  'same_side_line_extend', 'same_side_noncollinear',
  'segment_ratio_point_unique', 'segment_sum_split',
  'similar_circle_compose', 'simtri_noncollinear', 'straight_angle_between',
  'trig_sin_nonzero_def', 'zero_angle_collinear',
])

export function getImplicitRules(data: BlueprintData): Set<string> {
  const out = new Set<string>(data.summary.implicit_ids ?? [])
  for (const id of FORMAL_DEFINITIONS) out.add(id)
  return out
}

export function countImplicitSteps(flow: FlowData | null, implicitRules: Set<string>): number {
  if (!flow || !implicitRules.size) return 0
  const rootId = flow.tree?.id
  return flow.rows.filter(
    (r) => r.kind === 'step' && r.id !== rootId && !!r.rule_id && implicitRules.has(r.rule_id),
  ).length
}

export function filterFlowImplicit(flow: FlowData, implicitRules: Set<string>): FlowData {
  const rootId = flow.tree?.id
  const hiddenIds = new Set(
    flow.rows
      .filter((r) => r.kind === 'step' && r.id !== rootId && !!r.rule_id && implicitRules.has(r.rule_id))
      .map((r) => r.id),
  )
  if (!hiddenIds.size) return flow

  const byId = new Map<string, FlowRow>(flow.rows.map((r) => [r.id, r]))
  const resolvePremises = (premises?: string[]): string[] | undefined => {
    if (!premises) return premises
    const out: string[] = []
    const seen = new Set<string>()
    const stack = [...premises].reverse()
    const visitedHidden = new Set<string>()
    while (stack.length) {
      const id = stack.pop()!
      if (hiddenIds.has(id)) {
        if (visitedHidden.has(id)) continue
        visitedHidden.add(id)
        const hr = byId.get(id)
        if (hr?.premises) {
          for (let i = hr.premises.length - 1; i >= 0; i--) stack.push(hr.premises[i])
        }
        continue
      }
      if (!seen.has(id)) {
        seen.add(id)
        out.push(id)
      }
    }
    return out
  }

  const rows: FlowRow[] = flow.rows
    .filter((r) => !hiddenIds.has(r.id))
    .map((r) => ({ ...r, premises: resolvePremises(r.premises) }))

  const transformNode = (node: FlowNode, isRoot: boolean): FlowNode[] => {
    const rawChildren = (node.children ?? []).flatMap((c) => transformNode(c, false))
    const deduped: FlowNode[] = []
    const seenChild = new Set<string>()
    for (const c of rawChildren) {
      const k = `${c.kind}:${c.id}`
      if (!seenChild.has(k)) {
        seenChild.add(k)
        deduped.push(c)
      }
    }
    if (!isRoot && (node.kind === 'step' || node.kind === 'ref') && hiddenIds.has(node.id)) {
      return deduped
    }
    return [{ ...node, ...(node.children ? { children: deduped } : {}) }]
  }

  const [tree] = transformNode(flow.tree, true)
  return { ...flow, rows, tree }
}
