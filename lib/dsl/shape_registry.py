"""四边形谓词的统一语义登记表。

这里登记的是“定义展开”所需要的语义组件，而不是把几何定理伪装成
定义。事实池用它生成定义蕴含的事实，规则检查用同一份数据检查
``*_definition_satisfaction``。因此两个入口不会再各自维护一套 AB/BC
硬编码。

注册表同时承载稳定语义与当前 canonical theorem ID。定理 ID 改名采用硬切：
调用方、catalog、集合和审计脚本必须同步更新，注册表不提供旧名 alias。
"""

from __future__ import annotations

from lib.dsl.proposition import record as _record

# 模板中的 A/B/C/D 是局部占位符，实例化时替换成实际顶点名。
# 节点采用 DSL IR 形状，而不是 parser 的 AST，便于 facts/规则检查共用。
SHAPE_DEFINITIONS = {
    "parallelogram": {
        "kind": "definition",
        # 这两条是显式 theorem，不是 facts 自动闭包；这里只登记角色。
        "expand_rule": "parallelogram_def",
        "intro_rule": "parallelogram_def_intro",
        "sources": ("平行四边形定义展开", "平行四边形定义引入"),
    },
    "rhombus": {
        "kind": "definition",
        "expand_rule": "rhombus_def",
        "intro_rule": "rhombus_def_intro",
        "satisfaction_rule": "rhombus_definition_satisfaction",
        "components": (
            ("pred", "parallelogram", ("A", "B", "C", "D")),
            ("pred", "cong", (("seg", "A", "B"), ("seg", "B", "C"))),
        ),
        "sources": ("rhombus定义⟹parallelogram", "rhombus定义⟹邻边全等"),
    },
    "rectangle": {
        "kind": "definition",
        "expand_rule": "rectangle_def",
        "satisfaction_rule": "rectangle_definition_satisfaction",
        "components": (
            ("pred", "parallelogram", ("A", "B", "C", "D")),
            # perp 的规范 IR 是 line，而不是原始 DSL 可能写出的 seg。
            ("pred", "perp", (("line", "A", "B"), ("line", "B", "C"))),
        ),
        "sources": ("rectangle定义⟹parallelogram", "rectangle定义⟹邻边垂直"),
    },
    "square": {
        "kind": "definition",
        "expand_rule": "square_def",
        "components": (
            ("pred", "rhombus", ("A", "B", "C", "D")),
            ("pred", "rectangle", ("A", "B", "C", "D")),
        ),
        "sources": ("square定义⟹rhombus", "square定义⟹rectangle"),
    },
    "trapezoid": {
        "kind": "definition",
        "components": (
            ("pred", "convex_quad", ("A", "B", "C", "D")),
            ("pred", "para", (("line", "B", "C"), ("line", "A", "D")),
             {"mode": "strict"}),
            ("not", ("pred", "para", (("line", "A", "B"), ("line", "C", "D")),
                     {"mode": "strict"})),
        ),
        "sources": ("trapezoid定义⟹convex_quad", "trapezoid定义⟹底边平行",
                    "trapezoid定义⟹恰有一组平行边"),
    },
}


def definition_satisfaction_rules():
    """返回规则检查定义收口规则到图形谓词的映射。"""
    return {
        meta["satisfaction_rule"]: shape
        for shape, meta in SHAPE_DEFINITIONS.items()
        if meta.get("satisfaction_rule")
    }


def theorem_registry_metadata():
    """按 theorem ID 返回注册表角色，供 catalog/审计展示。"""
    result = {}
    for shape, meta in SHAPE_DEFINITIONS.items():
        for field, role in (
            ("expand_rule", "definition_expand"),
            ("intro_rule", "definition_intro"),
            ("satisfaction_rule", "definition_satisfaction"),
        ):
            theorem_id = meta.get(field)
            if theorem_id:
                result[theorem_id] = {
                    "shape": shape,
                    "role": role,
                    "canonical_id": theorem_id,
                }
    return result


def _instantiate(value, env):
    if isinstance(value, str):
        return env.get(value, value)
    if isinstance(value, tuple):
        return tuple(_instantiate(item, env) for item in value)
    if isinstance(value, list):
        return [_instantiate(item, env) for item in value]
    if isinstance(value, dict):
        return {key: _instantiate(item, env) for key, item in value.items()}
    return value


def definition_components(shape, args):
    """返回某个四边形定义在给定顶点顺序下的 IR 组件。"""
    meta = SHAPE_DEFINITIONS.get(shape)
    if not meta or not meta.get("components") or len(args) != 4:
        return []
    env = dict(zip(("A", "B", "C", "D"), args, strict=False))
    result = []
    for index, component in enumerate(meta["components"]):
        kind = component[0]
        if kind == "pred":
            _, pred, terms, *qualifiers = component
            node = {"kind": "pred", "pred": pred,
                    "args": _instantiate(terms, env)}
            if qualifiers:
                node["qualifiers"] = _instantiate(qualifiers[0], env)
        else:
            _, inner = component
            _, pred, terms, *qualifiers = inner
            node = {"kind": "not", "inner": {
                "kind": "pred", "pred": pred,
                "args": _instantiate(terms, env)}}
            if qualifiers:
                node["inner"]["qualifiers"] = _instantiate(qualifiers[0], env)
        node["source"] = meta["sources"][index]
        result.append(_record(node))
    return result


def quad_orbit(args):
    """四边形的 D4 顶点轨道，供定义组件匹配使用。"""
    if len(args) != 4:
        return []
    a, b, c, d = args
    return [
        (a, b, c, d), (b, c, d, a), (c, d, a, b), (d, a, b, c),
        (a, d, c, b), (d, c, b, a), (c, b, a, d), (b, a, d, c),
    ]


def definition_component_alternatives(shape, args):
    """按四边形 D4 等价顺序返回定义组件候选。"""
    return [definition_components(shape, ordered) for ordered in quad_orbit(args)]
