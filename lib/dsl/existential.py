"""存在绑定的表示层与消去作用域检查；这些函数不替代证明规则。"""
from lib.dsl.proposition import And, Atom, Eq, Exists, Iff, Not, Or, content


def term_names(term):
    if isinstance(term, str):
        return {term}
    if isinstance(term, (tuple, list)):
        return set().union(*(term_names(x) for x in term[1:]))
    return set()


def free_names(node):
    node = content(node)
    if isinstance(node, Atom):
        return set().union(*(term_names(x) for x in node.args))
    if isinstance(node, Eq):
        return term_names(node.lhs) | term_names(node.rhs)
    if isinstance(node, Exists):
        return free_names(node.body) - {name for name, _ in node.bindings}
    if isinstance(node, Not):
        return free_names(node.inner)
    if isinstance(node, (And, Or)):
        return set().union(*(free_names(x) for x in node.parts))
    if isinstance(node, Iff):
        return free_names(node.left) | free_names(node.right)
    raise TypeError("Unsupported proposition")


def check_bound_types(node, environment=None):
    """只检查绑定变量的使用类型；自由对象仍由脚本声明与几何检查器负责。"""
    from lib.dsl.predicates import PREDICATES
    env = dict(environment or {})
    node = content(node)
    allowed = {"pt": {"point"}, "circ": {"circle"}, "line": {"line", "ray"},
               "transform": {"transform"},
               "ray": {"ray"}, "seg": {"segment"}}

    def term(t, expected=None):
        if isinstance(t, str):
            if t in env and env[t] not in allowed.get(expected, set()):
                raise ValueError(f"Bound variable {t} has type {env[t]}, expected {expected}")
            return
        if not isinstance(t, (tuple, list)) or not t:
            return
        tag = t[0]
        if tag == "ref":
            term(t[1], expected)
        elif tag in {"seg", "line", "ray", "ang", "dang", "tri", "quad", "pt"}:
            for part in t[1:]:
                term(part, "pt")
        elif tag == "arc":
            term(t[1], "circ")
            for part in t[2:]:
                term(part, "pt")
        elif tag == "circ":
            term(t[1], "circ")
        else:
            for part in t[1:]:
                term(part, "scalar")

    if isinstance(node, Exists):
        env.update(node.bindings)
        check_bound_types(node.body, env)
    elif isinstance(node, Atom):
        spec = PREDICATES.get(node.pred)
        if spec is None:
            raise ValueError(f"Unknown quantified predicate {node.pred}")
        for arg, expected in zip(node.args, spec.argtypes, strict=True):
            term(arg, expected)
    elif isinstance(node, Eq):
        term(node.lhs, "scalar")
        term(node.rhs, "scalar")
    elif isinstance(node, Not):
        check_bound_types(node.inner, env)
    elif isinstance(node, (And, Or)):
        for part in node.parts:
            check_bound_types(part, env)
    elif isinstance(node, Iff):
        check_bound_types(node.left, env)
        check_bound_types(node.right, env)


def _map_term(term, mapping):
    if isinstance(term, str):
        return mapping.get(term, term)
    if isinstance(term, (tuple, list)):
        return (term[0], *(_map_term(x, mapping) for x in term[1:]))
    return term


def _all_names(node):
    result = free_names(node)
    if isinstance(node, Exists):
        return result | {name for name, _ in node.bindings} | _all_names(node.body)
    if isinstance(node, Not):
        return result | _all_names(node.inner)
    if isinstance(node, (And, Or)):
        return result | set().union(*(_all_names(part) for part in node.parts))
    if isinstance(node, Iff):
        return result | _all_names(node.left) | _all_names(node.right)
    return result


def substitute_free(node, mapping):
    """只代入自由对象名；先改名可能捕获新名字的内层绑定。"""
    node = content(node)
    mapping = dict(mapping)
    if any(not isinstance(a, str) or not isinstance(b, str) for a, b in mapping.items()):
        raise TypeError("Name substitution requires string names")
    if isinstance(node, Atom):
        return Atom(node.pred, tuple(_map_term(a, mapping) for a in node.args), node.qualifiers)
    if isinstance(node, Eq):
        return Eq(_map_term(node.lhs, mapping), _map_term(node.rhs, mapping))
    if isinstance(node, Exists):
        bindings = list(node.bindings)
        local = {key: val for key, val in mapping.items() if key not in dict(bindings)}
        used = _all_names(node) | set(local) | set(local.values())
        renamed = {}
        for i, (name, kind) in enumerate(bindings):
            if name in local.values():
                index = 1
                while f"{name}_{index}" in used:
                    index += 1
                fresh = f"{name}_{index}"
                used.add(fresh)
                renamed[name] = fresh
                bindings[i] = (fresh, kind)
        body = substitute_free(node.body, renamed) if renamed else node.body
        return Exists(tuple(bindings), substitute_free(body, local))
    if isinstance(node, Not):
        return Not(substitute_free(node.inner, mapping))
    if isinstance(node, (And, Or)):
        return type(node)(tuple(substitute_free(p, mapping) for p in node.parts))
    if isinstance(node, Iff):
        return Iff(substitute_free(node.left, mapping), substitute_free(node.right, mapping))
    raise TypeError("Unsupported proposition")


def instantiate_exists(node, mapping, object_types):
    """类型化地实例化存在命题体；不声称实例本身已有证明。"""
    node = content(node)
    if not isinstance(node, Exists) or set(mapping) != set(dict(node.bindings)):
        raise ValueError("Every existential binding needs exactly one witness")
    for name, kind in node.bindings:
        if object_types.get(mapping[name]) != kind:
            raise ValueError(f"Witness for {name} must have type {kind}")
    return substitute_free(node.body, mapping)


def check_elimination_scope(node, mapping, object_types, conclusion, context=(), used_names=()):
    """检查消去侧条件，返回局部假设；结论的推导仍必须由规则检查 / 结构检查核验。"""
    assumption = instantiate_exists(node, mapping, object_types)
    witnesses = set(mapping.values())
    if len(witnesses) != len(mapping):
        raise ValueError("Elimination witnesses must be distinct fresh names")
    forbidden = set(used_names) | free_names(node) | free_names(conclusion)
    for fact in context:
        forbidden |= free_names(fact)
    if witnesses & forbidden:
        raise ValueError("Elimination witness escapes or is not fresh")
    return assumption


def alpha_normalize(node):
    """绑定名字归一；避免与自由名字碰撞，并保留对象类型与限定词。"""
    from lib.dsl.predicates import canon_fact_key, canon_term
    node = content(node)
    prefix = "_bound_"
    while any(name.startswith(prefix) for name in free_names(node)):
        prefix = "_" + prefix
    counter = 0

    def visit(prop, env):
        nonlocal counter
        if isinstance(prop, Exists):
            local = dict(env)
            bindings = []
            for name, kind in prop.bindings:
                fresh = f"{prefix}{counter}"
                counter += 1
                local[name] = fresh
                bindings.append((fresh, kind))
            return Exists(tuple(bindings), visit(prop.body, local))
        if isinstance(prop, Atom):
            atom = Atom(prop.pred, tuple(_map_term(a, env) for a in prop.args), prop.qualifiers)
            return canon_fact_key(atom).to_atom()
        if isinstance(prop, Eq):
            return Eq(canon_term(_map_term(prop.lhs, env)), canon_term(_map_term(prop.rhs, env)))
        if isinstance(prop, Not):
            return Not(visit(prop.inner, env))
        if isinstance(prop, (And, Or)):
            return type(prop)(tuple(visit(p, env) for p in prop.parts))
        if isinstance(prop, Iff):
            return Iff(visit(prop.left, env), visit(prop.right, env))
        raise TypeError("Unsupported proposition")

    return visit(node, {})


def alpha_equivalent(left, right):
    return alpha_normalize(left) == alpha_normalize(right)
