"""Human-facing semantic metadata for the closed DSL catalog.

The predicate/construction registries remain the executable source of truth.
Construction signatures also enforce parser call arity. This module supplies
the parameter names, definitions and boundary notes that
cannot be inferred safely from a callable registry alone.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class ConstructionSignature:
    args: tuple[tuple[str, str], ...]
    constraint: str = "none"
    semantics: str = ""


CONSTRUCTION_SIGNATURES: dict[str, ConstructionSignature] = {
    "free_point": ConstructionSignature((), "optional proposition", "unconstrained point"),
    "point_on_line": ConstructionSignature((("line", "line"),), "optional proposition", "any point on the supporting line"),
    "point_on_segment": ConstructionSignature((("start", "point"), ("end", "point")), "optional proposition", "strict interior point; endpoints excluded"),
    "point_on_ray": ConstructionSignature((("ray", "ray"),), "none", "point on the ray's forward branch"),
    "point_on_circle": ConstructionSignature((("circle", "circle"),), "none", "point on the circle"),
    "extend": ConstructionSignature((("start", "point"), ("through", "point")), "none", "point beyond through on the directed ray"),
    "line": ConstructionSignature((("A", "point"), ("B", "point")), "none", "line through two distinct points"),
    "segment": ConstructionSignature((("A", "point"), ("B", "point")), "none", "segment with endpoints A and B"),
    "ray": ConstructionSignature((("origin", "point"), ("through", "point")), "none", "directed ray"),
    "midpoint": ConstructionSignature((("A", "point"), ("B", "point")), "none", "unique midpoint"),
    "foot": ConstructionSignature((("point", "point"), ("line", "line")), "none", "orthogonal foot"),
    "intersection": ConstructionSignature((("first", "line|circle"), ("second", "line|circle")), "none", "finite intersection; selector required"),
    "circle_center_radius": ConstructionSignature((("center", "point"), ("radius", "length")), "none", "circle with named center and radius"),
    "circle_center_point": ConstructionSignature((("center", "point"), ("point", "point")), "none", "circle with named center through a point; center and point must differ"),
    "translate_circle": ConstructionSignature((("source", "circle"), ("target_center", "point")), "none", "circle image under translation taking its center to target_center"),
    "dilate_circle_to_point": ConstructionSignature((("source", "circle"), ("center", "point"), ("target_point", "point")), "source centered at center; target_point differs from center", "positive dilation about center with scale distance(center,target_point)/radius(source)"),
    "translation": ConstructionSignature((("source", "point"), ("target", "point")), "none", "named translation X ↦ X + target - source"),
    "free_similarity_transform": ConstructionSignature((), "none", "arbitrary sampled positive similarity for theorem witnesses; emits no automatic properties"),
    "point_reflection_transform": ConstructionSignature((("center", "point"),), "none", "point reflection as the affine map X ↦ 2C-X"),
    "rotation_from_rays": ConstructionSignature((("center", "point"), ("from_point", "point"), ("to_point", "point")), "both ray points differ from center", "unique counter-clockwise rotation about center taking the first ray direction to the second"),
    "line_reflection_transform": ConstructionSignature((("axis", "line"),), "axis must be a valid line", "reflection across a named line, represented as an affine isometry"),
    "compose_transform": ConstructionSignature((("outer", "transform"), ("inner", "transform")), "none", "named composition outer ∘ inner"),
    "inverse_transform": ConstructionSignature((("transform", "transform"),), "transform is invertible", "inverse affine map"),
    "image_point": ConstructionSignature((("transform", "transform"), ("source", "point")), "none", "image of source under transform"),
    "positive_homothety_from_radius_points": ConstructionSignature((("center", "point"), ("source_radius_point", "point"), ("target_radius_point", "point")), "both radius points differ from center", "positive homothety centered at center with ratio |center-target|/|center-source|"),
    "image_circle": ConstructionSignature((("transform", "transform"), ("source", "circle")), "transform must be a similarity", "circle image under a named similarity transform"),
    "image_line": ConstructionSignature((("transform", "transform"), ("source", "line")), "transform must be invertible", "line image under a named affine transform"),
    "circle_through_3": ConstructionSignature((("A", "point"), ("B", "point"), ("C", "point")), "ncoll(A,B,C)", "circumcircle; points must be non-collinear"),
    "perp_through": ConstructionSignature((("point", "point"), ("line", "line")), "none", "line through point perpendicular to line"),
    "parallel_through": ConstructionSignature((("point", "point"), ("line", "line")), "none", "line through point parallel to line"),
    "perp_bisector": ConstructionSignature((("A", "point"), ("B", "point")), "none", "perpendicular bisector of segment AB"),
    "angle_bisector": ConstructionSignature((("angle", "angle"),), "none", "interior or exterior angle bisector; selector required"),
    "ray_at_angle": ConstructionSignature((("origin", "point"), ("reference_point", "point"), ("angle", "angle")), "none", "ray from origin making the given angle with the origin-to-reference-point direction; selector required"),
    "reflect_point": ConstructionSignature((("point", "point"), ("center", "point")), "none", "point reflection"),
    "reflect_over_line": ConstructionSignature((("point", "point"), ("line", "line")), "none", "reflection over a line"),
    "tangent_from": ConstructionSignature((("circle", "circle"), ("point", "point")), "none", "tangent line(s) from an exterior point"),
    "tangent_point": ConstructionSignature((("circle", "circle"), ("point", "point")), "none", "tangent point; selector required"),
    "square_on_segment": ConstructionSignature((("A", "point"), ("B", "point")), "none", "square on segment AB; produces two points"),
    "circle_center": ConstructionSignature((("circle", "circle"),), "none", "center of the circle"),
    "free_circle": ConstructionSignature((), "none", "arbitrary circle (center and radius free)"),
    "circumcenter": ConstructionSignature((("A", "point"), ("B", "point"), ("C", "point")), "none", "center of the circumcircle"),
    "incenter": ConstructionSignature((("A", "point"), ("B", "point"), ("C", "point")), "none", "intersection of the internal angle bisectors"),
    "orthocenter": ConstructionSignature((("A", "point"), ("B", "point"), ("C", "point")), "none", "intersection of the altitudes"),
}

# Model-facing signatures for term constructors. These are separate from
# Boolean predicates and object-producing constructions: a term can occur
# inside an equation without being a DSL predicate.
TERM_SIGNATURES: dict[str, dict[str, str]] = {
    "len": {
        "syntax": "|A-B|",
        "arguments": "one segment",
        "returns": "nonnegative length",
        "semantics": "unsigned Euclidean length of the segment",
    },
    "dlen": {
        "syntax": "dlen(P, X, A, B)",
        "arguments": "four points: base P, measured point X, oriented line endpoints A and B",
        "returns": "signed length",
        "semantics": "signed coordinate of X-P along orientation A→B; X and P must lie on AB",
    },
    "ratio": {
        "syntax": "ratio(A, B, C, D)",
        "arguments": "four points defining directed segments AB and CD",
        "returns": "signed dimensionless ratio",
        "semantics": "directed length AB divided by directed length CD; direction is resolved from strict between premises",
    },
    "dist": {
        "syntax": "dist(P, line(A, B))",
        "arguments": "point and line",
        "returns": "nonnegative length",
        "semantics": "perpendicular distance from point P to a line",
    },
    "ang": {
        "syntax": "∠A:B:C",
        "arguments": "three points, vertex in the middle",
        "returns": "angle measure",
        "semantics": "undirected angle in degrees",
    },
    "dang": {
        "syntax": "∡A:B:C",
        "arguments": "three points, vertex in the middle",
        "returns": "angle measure",
        "semantics": "directed angle in degrees, counter-clockwise from BA to BC",
    },
    "area": {
        "syntax": "area(A:B:C) or area(A:B:C:D)",
        "arguments": "triangle or cyclic polygon",
        "returns": "nonnegative area",
        "semantics": "unsigned Euclidean area",
    },
    "arc": {
        "syntax": "arc(W, P, Q)",
        "arguments": "circle and two points on it",
        "returns": "angle measure",
        "semantics": "directed counter-clockwise arc measure in degrees; not arc length",
    },
    "circleArea": {
        "syntax": "circleArea(W)",
        "arguments": "circle",
        "returns": "nonnegative area",
        "semantics": "area of circle W",
    },
    "circumference": {
        "syntax": "circumference(W)",
        "arguments": "circle",
        "returns": "nonnegative length",
        "semantics": "circumference of circle W",
    },
    "sin": {
        "syntax": "sin(∠A:B:C)",
        "arguments": "one undirected angle",
        "returns": "number in [0, 1]",
        "semantics": "sine of the undirected angle (0 to 180 degrees), so never negative; no angle arithmetic inside",
    },
    "cos": {
        "syntax": "cos(∠A:B:C)",
        "arguments": "one undirected angle",
        "returns": "number in [-1, 1]",
        "semantics": "cosine of the undirected angle; negative for obtuse angles",
    },
    "tan": {
        "syntax": "tan(∠A:B:C)",
        "arguments": "one undirected angle",
        "returns": "number",
        "semantics": "sin/cos; undefined at 90 degrees. Not handled by `by algebra` (hidden cos != 0 obligation)",
    },
}

QUANTIFIER_SIGNATURES: dict[str, dict[str, str]] = {
    "exists": {
        "syntax": "exists (point P, line l) : proposition",
        "semantics": "binds one or more typed objects in a proposition; supported in theorem statements",
    },
}

LOGIC_SIGNATURES: dict[str, str] = {
    "¬": "negation; binds tighter than ∧",
    "∧": "conjunction; binds tighter than ∨",
    "∨": "disjunction; binds tighter than ⟺",
    "⟺": "logical equivalence; lowest connective precedence",
    "=": "equality between numeric/geometric terms or object terms",
    "≠": "negated equality",
    "<": "strict less-than comparison",
    ">": "strict greater-than comparison",
    "≤": "less-than-or-equal comparison",
    "≥": "greater-than-or-equal comparison",
    "+": "numeric addition",
    "-": "numeric subtraction; A-B without spaces denotes a segment",
    "*": "numeric multiplication",
    "/": "numeric division",
    "^": "numeric power",
}


PREDICATE_DEFINITIONS: dict[str, str] = {
    "between": "middle point lies strictly between the two endpoints by default; endpoints:allow includes endpoints",
    "coll": "three points are collinear; duplicates:allow controls repeated points",
    "ncoll": "three points are non-collinear",
    "onLine": "point lies on a line",
    "onRay": "point lies on the forward branch of a directed ray",
    "cong": "two segments have equal length",
    "para": "two lines are parallel; mode:strict excludes coincident lines",
    "perp": "two lines are perpendicular",
    "midp": "point is the midpoint of a segment; degenerate controls zero-length segments",
    "eqangle": "two undirected angles are equal",
    "isAngleBisector": "line is the internal bisector of the given angle",
    "isPerpBisector": "line is perpendicular to and passes through the midpoint of a segment",
    "parallelogram": "four vertices in cyclic order form a parallelogram",
    "rectangle": "parallelogram with one pair of adjacent sides perpendicular",
    "rhombus": "parallelogram with one pair of adjacent sides congruent",
    "square": "both rectangle and rhombus, with vertices in cyclic order",
    "trapezoid": "convex quadrilateral with exactly one pair of opposite sides parallel",
    "simple_quad": "simple non-self-intersecting quadrilateral",
    "convex_quad": "convex quadrilateral in cyclic vertex order",
    "cyclic": "four points lie on one circle; order qualifier controls cyclic order",
    "sameSide": "two points are on the same side of a line; boundary controls line membership",
    "ts": "two points are on strictly opposite sides of a line",
    "os": "two points are on the same side of a line",
    "reflection": "second point is the reflection of first across a line",
    "pointImage": "first point is the image of the third point under the named affine transform in the second argument",
    "circleImage": "first circle is the image of the third circle under the named similarity transform in the second argument",
    "lineImage": "first line is the image of the third line under the named affine transform in the second argument",
    "radiusHomothety": "the transform is the positive homothety centered at the first point with scale equal to the ratio of distances to the fourth and third points",
    "orientationPreserving": "the transform's linear determinant is positive, so it preserves plane orientation",
    "orientationReversing": "the transform's linear determinant is negative, so it reverses plane orientation",
    "compositionOf": "the first transform is the composition of the second transform after the third",
    "inverseOf": "the first transform is the inverse of the second transform",
    "isometry": "the transform's linear part is orthogonal, so it preserves all distances",
    "reflectionTransform": "the named transform equals reflection across the named line",
    "translationTransform": "the named affine transform has identity linear part",
    "rotationAbout": "the named transform is an orientation-preserving isometry fixing the named center",
    "adjacent_supplementary": "two adjacent angles sum to a straight angle",
    "alternate_interior": "two angles are alternate interior angles across a line",
    "ccw": "three points have counter-clockwise orientation",
    "congtri": "two ordered triangles are congruent",
    "corresponding": "two angles are corresponding angles across a transversal",
    "eqratio": "product of the first and fourth segment lengths equals the second and third",
    "exterior": "point lies outside the specified angle",
    "ge": "greater-than-or-equal comparison",
    "gt": "strict greater-than comparison",
    "inCircle": "point lies strictly inside a circle",
    "outCircle": "point lies strictly outside a circle (neither inside nor on it)",
    "interior": "point lies strictly inside an angle",
    "isCentre": "point is the center of a circle",
    "congCircle": "two circles have equal radii and are congruent as circles",
    "simCircle": "two proper circles are similar under a positive uniform scale and translation; the model constructs and verifies that point map, circle-image witnesses can be named with translate_circle and dilate_circle_to_point, and the DSL has named affine transforms for translation, composition, inverse, and point images",
    "sameCircle": "two named circles have the same onCircle extension (same center and radius)",
    "circumcircleOf": "named circle is the circumcircle through three non-collinear points",
    "isCircumcenter": "point is equidistant from three non-collinear triangle vertices",
    "onCircle": "point lies on a circle",
    "out": "point lies outside the angle or ordered region",
    "same_point": "two point names denote the same point",
    "same_side_interior": "two angles are same-side interior angles across a line",
    "simtri": "two ordered triangles are similar",
    "tangent": "line is tangent to a circle at the specified point",
}

# Every Boolean predicate belongs to exactly one documentation category. Keep
# this in source metadata so generated references cannot silently flatten
# identity, metric, positional, and shape relations into one vocabulary list.
PREDICATE_CATEGORIES: dict[str, str] = {
    "adjacent_supplementary": "angle_relations",
    "alternate_interior": "angle_relations",
    "corresponding": "angle_relations",
    "same_side_interior": "angle_relations",
    "isAngleBisector": "angle_relations",
    "isPerpBisector": "angle_relations",
    "eqangle": "metric_relations",
    "cong": "metric_relations",
    "eqratio": "metric_relations",
    "ge": "metric_relations",
    "gt": "metric_relations",
    "between": "position_relations",
    "ccw": "position_relations",
    "coll": "position_relations",
    "ncoll": "position_relations",
    "onLine": "position_relations",
    "onRay": "position_relations",
    "onCircle": "position_relations",
    "inCircle": "position_relations",
    "outCircle": "position_relations",
    "sameSide": "position_relations",
    "ts": "position_relations",
    "os": "position_relations",
    "out": "position_relations",
    "interior": "position_relations",
    "exterior": "position_relations",
    "midp": "position_relations",
    "para": "line_relations",
    "perp": "line_relations",
    "isCentre": "circle_relations",
    "congCircle": "circle_relations",
    "simCircle": "circle_relations",
    "sameCircle": "circle_relations",
    "circumcircleOf": "circle_relations",
    "isCircumcenter": "circle_relations",
    "tangent": "circle_relations",
    "parallelogram": "shape_relations",
    "rectangle": "shape_relations",
    "rhombus": "shape_relations",
    "square": "shape_relations",
    "trapezoid": "shape_relations",
    "simple_quad": "shape_relations",
    "convex_quad": "shape_relations",
    "cyclic": "shape_relations",
    "congtri": "shape_relations",
    "simtri": "shape_relations",
    "reflection": "transformation_relations",
    "pointImage": "transformation_relations",
    "circleImage": "transformation_relations",
    "lineImage": "transformation_relations",
    "radiusHomothety": "transformation_relations",
    "orientationPreserving": "transformation_relations",
    "orientationReversing": "transformation_relations",
    "compositionOf": "transformation_relations",
    "inverseOf": "transformation_relations",
    "isometry": "transformation_relations",
    "reflectionTransform": "transformation_relations",
    "translationTransform": "transformation_relations",
    "rotationAbout": "transformation_relations",
    "same_point": "identity_relations",
}


# 登记表内部的参数类型 tag 与 DSL 声明关键字不是一回事：模型看到 `circ`
# 会把它当关键字写进 witness（真正的关键字是 `circle`），白白耗掉工具调用。
_ARGUMENT_TYPE_NAMES = {"pt": "point", "circ": "circle", "seg": "segment",
                        "tri": "triangle", "ang": "angle", "*": "any"}


def predicate_argument_types(argtypes) -> list[str]:
    """谓词参数类型，用 DSL 里写得出来的名字（point / circle / line …）。"""
    return [_ARGUMENT_TYPE_NAMES.get(tag, tag) for tag in argtypes]


def construction_signature(name: str) -> ConstructionSignature | None:
    return CONSTRUCTION_SIGNATURES.get(name)


def predicate_definition(name: str, fallback: str = "") -> str:
    return PREDICATE_DEFINITIONS.get(name, fallback or "registered predicate; see argument types and qualifiers")


def missing_predicate_definitions(names) -> tuple[str, ...]:
    """Return registered predicates without source-owned usage metadata."""
    return tuple(sorted(set(names) - set(PREDICATE_DEFINITIONS)))


def missing_predicate_categories(names) -> tuple[str, ...]:
    """Return registered predicates without a documentation category."""
    return tuple(sorted(set(names) - set(PREDICATE_CATEGORIES)))


def predicate_category(name: str) -> str:
    return PREDICATE_CATEGORIES.get(name, "uncategorized")


__all__ = ["predicate_argument_types", "CONSTRUCTION_SIGNATURES", "PREDICATE_DEFINITIONS", "PREDICATE_CATEGORIES",
           "ConstructionSignature", "construction_signature", "predicate_definition",
           "predicate_category", "missing_predicate_definitions", "missing_predicate_categories"]
