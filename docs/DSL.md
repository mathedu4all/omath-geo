# OMathGeo `.thm` DSL Specification & Predicate Reference

> Auto-generated from `lib/dsl/{predicates,constructions,rules}.py` by `scripts/gen_dsl_doc.py`.
> Verify freshness with `python3 scripts/gen_dsl_doc.py --check`.

This document is the canonical reference for writing synthetic Euclidean geometry theorems
and proofs in OMathGeo `.thm` files (both for human contributors on Track 1 and for LLM
autoformalization benchmarks).

---

## 1. `.thm` File Structure

Each `.thm` file defines one axiom, predicate definition, or theorem:

```text
theorem pythagorean_theorem(A, B, C)
  objects   :
    point A, B, C
  premise   : ∠A:C:B = 90
  conclude  : |A-B|^2 = |B-C|^2 + |C-A|^2
  topic     : right_triangle, similarity
  kind      : theorem
  proof     :
    prove : |A-B|^2 = |B-C|^2 + |C-A|^2
    point D : foot(C, line(A, B))
    ...
    step s10 : |A-B|^2 = |B-C|^2 + |C-A|^2 by algebra [s8, s9]
    derive |A-B|^2 = |B-C|^2 + |C-A|^2
```

### Header Fields

| Field | Required | Description |
|---|---|---|
| `theorem <id>(P1, ...)` | Yes | Unique snake_case identifier and parameter list. |
| `objects:` | Yes | Declares the geometric sort of each parameter (`point`, `line`, `ray`, `circle`, `transform`, `length`). |
| `premise:` | Yes | Comma-separated list of hypotheses (multiple `premise:` lines are allowed). Automatically bound as `h1, h2, ...` inside `proof:`. |
| `conclude:` | Yes | One or more conclusion propositions (comma-separated). |
| `topic:` | Yes | One or more canonical English topic slugs (see §7). |
| `kind:` | Yes | `axiom`, `definition`, or `theorem`. Only `theorem` entries carry a `proof:` block. |
| `proof:` | For `theorem` | Synthetic proof script (see §3). |

---

## 2. Terms, Expressions & Connectives

| Category | Syntax | Meaning |
|---|---|---|
| Segment / Length | `A-B`, `\|A-B\|` | Segment `AB` and its Euclidean length `\|AB\|` |
| Angle | `∠A:B:C` | Undirected angle `∠ABC` in degrees (`[0, 180]`) |
| Directed Angle | `∠d(A, B, C)` | Directed angle `∠ABC` |
| Inline Line / Ray | `line(A, B)`, `ray(A, B)` | Line through `A, B`; ray from `A` through `B` |
| Triangle / Polygon | `A:B:C`, `tri(A, B, C)`, `quad(A, B, C, D)` | Triangle / quadrilateral terms |
| Area & Circle Measures | `area(tri(A, B, C))`, `circleArea(W)`, `circumference(W)` | Triangle area, circle area, circle circumference |
| Distance & Arc | `dist(P, L)`, `arc(W, A, B)` | Point-to-line distance; arc measure on circle `W` |
| Trigonometry | `sin(∠A:B:C)`, `cos(∠A:B:C)`, `tan(∠A:B:C)` | Trig functions of degree angles |
| Arithmetic & Order | `+`, `-`, `*`, `/`, `^`, `=`, `>`, `>=`, `<`, `<=` | Real arithmetic and order comparisons |
| Logic | `¬P`, `P ∧ Q`, `P ∨ Q`, `P ↔ Q`, `∃ X : point, P` | Propositional connectives and existential quantification |

---

## 3. Proof Block Syntax

Inside `proof:`:

- **Goal declaration**: `prove : <proposition>`
- **Auxiliary construction**: `<sort> <name> : <op>(<args...>)` (see §5)
- **Inference step**: `step <id> : <proposition> by <rule_id> [p1, p2, ...]`
  - `<rule_id>` is either an upstream theorem/axiom/definition ID or a built-in rule (see §6).
  - `[p1, p2, ...]` cites premises (`h1`, `h2`, ...), earlier steps (`s1`, ...), or auxiliary object names (`D`, ...).
- **Case split**:
  ```text
  case c1 : <condition>
    step ...
    derive <goal>
  case c2 : ¬<condition>
    step ...
    derive <goal>
  ```
  Multi-way exhaustive splits (e.g. trichotomy `a < b / a = b / a > b`, collinear 3-way betweenness) are supported via exhaustiveness rules.
- **Contradiction branch**: `step <id> : contradiction by contradicts [p1, p2]`
- **Closing goal**: `derive <proposition>`

---

## 4. Predicate Reference (60 Predicates)

Every predicate corresponds 1-to-1 to a Lean definition in `lean/GeoLib/Predicates.lean`.
Qualifiers are passed as keyword arguments inside the predicate, e.g. `between(A, B, C, endpoints: allow)`
or `para(L1, L2, mode: strict)`.

| Predicate | Argument Types | Qualifiers (default) | Meaning (EN) |
|---|---|---|---|
| `adjacent_supplementary` | `(ang, ang)` | — | {0} and {1} are adjacent supplementary angles (they sum to a straight angle) |
| `alternate_interior` | `(ang, ang, line)` | — | {0} and {1} are alternate interior angles cut by line {2} |
| `between` | `(pt, pt, pt)` | `endpoints` ∈ {allow, exclude} (default `exclude`) | {1} lies strictly between {0} and {2} |
| `ccw` | `(pt, pt, pt)` | — | {0}→{1}→{2} is counter-clockwise |
| `circleImage` | `(circ, transform, circ)` | — | circle {0} is the image of circle {2} under transformation {1} |
| `circumcircleOf` | `(circ, pt, pt, pt)` | — | circle {0} is the circumcircle of {1}, {2}, {3} |
| `coll` | `(pt, pt, pt)` | `duplicates` ∈ {allow, exclude} (default `allow`) | {0}, {1}, {2} are collinear |
| `compositionOf` | `(transform, transform, transform)` | — | transformation {0} is {2} followed by {1} |
| `cong` | `(seg, seg)` | — | {0} = {1} |
| `congCircle` | `(circ, circ)` | — | circle {0} and circle {1} are congruent (equal radii) |
| `congtri` | `(tri, tri)` | — | {0} ≌ {1} |
| `convex_quad` | `(pt, pt, pt, pt)` | — | quadrilateral {0}{1}{2}{3} is convex |
| `corresponding` | `(ang, ang, line)` | — | {0} and {1} are corresponding angles cut by line {2} |
| `cyclic` | `(pt, pt, pt, pt)` | `order` ∈ {set, boundary} (default `set`) | {0}, {1}, {2}, {3} are concyclic |
| `eqangle` | `(ang, ang)` | — | {0} = {1} |
| `eqratio` | `(seg, seg, seg, seg)` | — | {0} : {1} = {2} : {3} |
| `exterior` | `(pt, ang)` | `boundary` ∈ {include, exclude} (default `exclude`) | {0} lies outside {1} (not on its sides) |
| `ge` | `(*, *)` | — | {0} ≥ {1} |
| `gt` | `(*, *)` | — | {0} > {1} |
| `inCircle` | `(pt, circ)` | — | {0} lies inside circle {1} |
| `interior` | `(pt, ang)` | — | {0} lies inside {1} |
| `inverseOf` | `(transform, transform)` | — | transformation {0} is the inverse of transformation {1} |
| `isAngleBisector` | `(line, ang)` | — | line {0} is the internal bisector of {1} |
| `isCentre` | `(pt, circ)` | — | {0} is the center of circle {1} |
| `isCircumcenter` | `(pt, pt, pt, pt)` | — | {0} is the circumcenter of △{1}{2}{3} |
| `isPerpBisector` | `(line, pt, pt)` | — | line {0} is the perpendicular bisector of segment {1}{2} |
| `isometry` | `(transform)` | — | transformation {0} preserves distances (an isometry) |
| `lineImage` | `(line, transform, line)` | — | line {0} is the image of line {2} under transformation {1} |
| `midp` | `(pt, pt, pt)` | `degenerate` ∈ {allow, exclude} (default `allow`) | {0} is the midpoint of {1}{2} |
| `ncoll` | `(pt, pt, pt)` | — | {0}, {1}, {2} are not collinear |
| `onCircle` | `(pt, circ)` | — | {0} lies on circle {1} |
| `onLine` | `(pt, line)` | — | {0} lies on line {1} |
| `onRay` | `(pt, line)` | — | {0} lies on ray {1} |
| `orientationPreserving` | `(transform)` | — | transformation {0} preserves orientation |
| `orientationReversing` | `(transform)` | — | transformation {0} reverses orientation |
| `os` | `(pt, pt, pt, pt)` | — | {2} and {3} lie on the same side of line {0}{1} (neither on the line) |
| `out` | `(pt, pt, pt)` | — | {1} and {2} lie on the same ray from {0} (both different from {0}) |
| `outCircle` | `(pt, circ)` | — | {0} lies outside circle {1} |
| `para` | `(line, line)` | `mode` ∈ {general, strict} (default `general`) | {0} ∥ {1} |
| `parallelogram` | `(pt, pt, pt, pt)` | — | quadrilateral {0}{1}{2}{3} is a parallelogram |
| `perp` | `(line, line)` | — | {0} ⊥ {1} |
| `pointImage` | `(pt, transform, pt)` | — | {0} is the image of {2} under transformation {1} |
| `radiusHomothety` | `(transform, pt, pt, pt)` | — | transformation {0} is the positive homothety centered at {1} with ratio {1}{3} : {1}{2} |
| `rectangle` | `(pt, pt, pt, pt)` | — | quadrilateral {0}{1}{2}{3} is a rectangle |
| `reflection` | `(pt, pt, line)` | — | {1} is the reflection of {0} across line {2} |
| `reflectionTransform` | `(transform, line)` | — | transformation {0} is the reflection across line {1} |
| `rhombus` | `(pt, pt, pt, pt)` | — | quadrilateral {0}{1}{2}{3} is a rhombus |
| `rotationAbout` | `(transform, pt)` | — | transformation {0} is a rotation about {1} |
| `sameCircle` | `(circ, circ)` | — | circle {0} and circle {1} are the same circle (same center and radius) |
| `sameSide` | `(pt, pt, line)` | `boundary` ∈ {include, exclude} (default `exclude`) | {0} and {1} lie on the same side of line {2} (neither on the line) |
| `same_point` | `(pt, pt)` | — | {0} and {1} are the same point |
| `same_side_interior` | `(ang, ang, line)` | — | {0} and {1} are same-side interior angles cut by line {2} |
| `simCircle` | `(circ, circ)` | — | circle {0} and circle {1} are similar |
| `simple_quad` | `(pt, pt, pt, pt)` | — | quadrilateral {0}{1}{2}{3} is simple (not self-intersecting) |
| `simtri` | `(tri, tri)` | — | {0} ∽ {1} |
| `square` | `(pt, pt, pt, pt)` | — | quadrilateral {0}{1}{2}{3} is a square |
| `tangent` | `(line, circ, pt)` | — | line {0} is tangent to circle {1} at {2} |
| `translationTransform` | `(transform)` | — | transformation {0} is a translation |
| `trapezoid` | `(pt, pt, pt, pt)` | — | quadrilateral {0}{1}{2}{3} is a trapezoid (bases {1}{2} ∥ {0}{3}) |
| `ts` | `(pt, pt, pt, pt)` | — | {2} and {3} lie on opposite sides of line {0}{1} (neither on the line) |

---

## 5. Auxiliary Construction Operations (43 Ops)

Used inside `proof:` to introduce auxiliary geometric objects (compiled to `GeoLib.Builtins.exists_*` in Lean 4).

| Operation | Return Sort | Solutions | `select:` Options |
|---|---|---|---|
| `angle_bisector` | `ray` | `finite` | `interior`, `exterior` |
| `circle_center` | `pt` | `unique` | — |
| `circle_center_point` | `circ` | `unique` | — |
| `circle_center_radius` | `circ` | `unique` | — |
| `circle_through_3` | `circ` | `unique` | — |
| `circumcenter` | `pt` | `unique` | — |
| `compose_transform` | `transform` | `unique` | — |
| `dilate_circle_to_point` | `circ` | `unique` | — |
| `extend` | `pt` | `infinite` | `beyond` |
| `foot` | `pt` | `unique` | — |
| `free_circle` | `circ` | `infinite` | — |
| `free_point` | `pt` | `infinite` | — |
| `free_similarity_transform` | `transform` | `infinite` | — |
| `image_circle` | `circ` | `unique` | — |
| `image_line` | `line` | `unique` | — |
| `image_point` | `pt` | `unique` | — |
| `incenter` | `pt` | `unique` | — |
| `intersection` | `pt` | `finite` | `index`, `near`, `same_side_as` |
| `inverse_transform` | `transform` | `unique` | — |
| `line` | `line` | `unique` | — |
| `line_reflection_transform` | `transform` | `unique` | — |
| `midpoint` | `pt` | `unique` | — |
| `orthocenter` | `pt` | `unique` | — |
| `parallel_through` | `line` | `unique` | — |
| `perp_bisector` | `line` | `unique` | — |
| `perp_through` | `line` | `unique` | — |
| `point_on_circle` | `pt` | `infinite` | — |
| `point_on_line` | `pt` | `infinite` | `same_side_as`, `beyond`, `near` |
| `point_on_ray` | `pt` | `infinite` | — |
| `point_on_segment` | `pt` | `infinite` | — |
| `point_reflection_transform` | `transform` | `unique` | — |
| `positive_homothety_from_radius_points` | `transform` | `unique` | — |
| `ray` | `ray` | `unique` | — |
| `ray_at_angle` | `ray` | `finite` | `index`, `same_side_as`, `opposite` |
| `reflect_over_line` | `pt` | `unique` | — |
| `reflect_point` | `pt` | `unique` | — |
| `rotation_from_rays` | `transform` | `unique` | — |
| `segment` | `seg` | `unique` | — |
| `square_on_segment` | `multi` | `finite` | `opposite`, `same_side_as` |
| `tangent_from` | `line` | `finite` | `index`, `near` |
| `tangent_point` | `pt` | `finite` | `index`, `near` |
| `translate_circle` | `circ` | `unique` | — |
| `translation` | `transform` | `unique` | — |

---

## 6. Built-in & Meta Rules

| Rule | Category | Description (EN) |
|---|---|---|
| `algebra` | `builtin` |  |
| `angle_reflexive` | `algebra` |  |
| `cases` | `meta` |  |
| `cong_symmetric` | `algebra` |  |
| `cong_transitive` | `algebra` |  |
| `contradicts` | `meta` |  |
| `divide_by_nonzero` | `algebra` |  |
| `eqangle_symmetric` | `algebra` |  |
| `eqangle_transitive` | `algebra` |  |
| `equation_multiply_nonzero` | `algebra` |  |
| `excluded_middle` | `exhaustiveness` |  |
| `exists_intro` | `meta` |  |
| `or_elim` | `meta` |  |
| `point_position_on_line` | `exhaustiveness` |  |
| `point_position_wrt_angle` | `exhaustiveness` |  |
| `propositional` | `exhaustiveness` |  |
| `rectangle_definition_satisfaction` | `meta` |  |
| `rhombus_definition_satisfaction` | `meta` |  |
| `same_point_substitute` | `meta` |  |
| `segment_reflexive` | `algebra` |  |
| `symmetry` | `meta` |  |
| `third_point` | `exhaustiveness` |  |
| `trichotomy` | `exhaustiveness` |  |

---

## 7. Canonical Topic Tags (23)

`angle`, `angle_bisector`, `area`, `circle`, `congruence`, `cyclic_quadrilateral`, `distance`, `inscribed_angle`, `isosceles_triangle`, `line`, `parallel`, `parallelogram`, `perp_bisector`, `perpendicular`, `quadrilateral`, `right_triangle`, `segment`, `similarity`, `square`, `transformation`, `trapezoid`, `triangle`, `trigonometry`
