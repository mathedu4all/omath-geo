"""表达式良定义（well-formedness / definedness, docs/36 §5.2）的符号版。

`lib/domain.py` 在【数值实例】上判定一个项有没有定义；这里给出同一套规则的
【符号】版：一个命题里的项要有定义，需要哪些"两点不重合"。规则与
`domain.check_node` 逐条对应：

    line(X, Y) / ray(X, Y)        X ≠ Y        （零方向）
    ∠X:V:Y / 有向角               X ≠ V，Y ≠ V （零臂）
    a / |X-Y|                     X ≠ Y        （分母为零；只认长度作分母）

用途有三：
  1. 定理结论的良定义条件（`theorem_wfd`）：前提模式下作为【前提】注入证明
     （`domain wN : ¬same_point(X, Y)`），类别与几何承重前提分开，不参与 counter；
     Lean 导出时同样是真前提（不是公理、也不是从 witness 借来的）。
  2. 调用方是否卸得掉这些条件（`discharge`）：引用一条定理时，它的良定义条件要由
     调用方已知的事实推出 —— 不要求调用方逐条手写。
  3. witness 校验：witness 的实例必须同时满足前提与结论的良定义条件，否则定理在
     witness 上是空洞的（陈述自验）。

"已知不重合"的来源（`known_distinct`）：
  · 显式的 ¬same_point(X, Y)、|X-Y| > 0；
  · semantics.distinct_pairs（ncoll、严格 between、|X-Y| > 0、perp/para 的两点直线）；
  · 圆心 ≠ 圆上点（圆半径为正）；
  · 【每条成立的事实本身有定义】：池里任何事实的项所需的不重合条件都已成立
    （一条成立的 perp(line(A, B), ·) 就带着 A ≠ B —— 与 perp_endpoints_distinct 同一个道理）；
  · 等长传递：cong(A-B, C-D) 或 |A-B| = |C-D| 且 A ≠ B ⟹ C ≠ D。
"""
from collections.abc import Mapping


def _pt(x):
    if isinstance(x, str):
        return x
    if isinstance(x, (list, tuple)) and len(x) == 2 and x[0] == "ref" and isinstance(x[1], str):
        return x[1]
    return None


def _pair(a, b):
    a, b = _pt(a), _pt(b)
    if a is None or b is None:
        return None
    return frozenset((a, b)) if a != b else frozenset((a,))


def _len_pair(t):
    """`|X-Y|` 的两个端点；不是长度项返回 None。"""
    if isinstance(t, (list, tuple)) and len(t) == 2 and t[0] == "len":
        s = t[1]
        if isinstance(s, (list, tuple)) and len(s) == 3 and s[0] == "seg":
            return _pair(s[1], s[2])
    return None


def term_requirements(t, out):
    """项 t 有定义所需的不重合点对（frozenset）。单元素 frozenset 表示语法上必然无定义。"""
    if not isinstance(t, (list, tuple)) or not t or not isinstance(t[0], str):
        return out
    tag = t[0]
    if tag in ("line", "ray") and len(t) == 3:
        p = _pair(t[1], t[2])
        if p:
            out.add(p)
    elif tag in ("ang", "dang") and len(t) == 4:
        for p in (_pair(t[1], t[2]), _pair(t[3], t[2])):
            if p:
                out.add(p)
    if tag == "/" and len(t) == 3:
        p = _len_pair(t[2])
        if p:
            out.add(p)
    for a in t[1:]:
        if isinstance(a, (list, tuple)):
            term_requirements(a, out)
    return out


def node_requirements(node, out=None):
    """命题 node 里所有项有定义所需的不重合点对。"""
    out = set() if out is None else out
    if not isinstance(node, Mapping):
        return out
    k = node.get("kind")
    if k == "pred":
        for a in node.get("args", []):
            term_requirements(a, out)
    elif k == "eq":
        term_requirements(node.get("lhs"), out)
        term_requirements(node.get("rhs"), out)
    elif k in ("and", "or"):
        for p in node.get("parts", []):
            node_requirements(p, out)
    elif k == "not":
        node_requirements(node.get("inner"), out)
    elif k == "iff":
        node_requirements(node.get("left"), out)
        node_requirements(node.get("right"), out)
    return out


def _explicit_distinct(node, out, eqlen, centres, oncircle):
    """WFD 专有的不重合来源（ncoll / 严格 between / |X-Y| > 0 / perp·para 的两点直线
    由 semantics.distinct_pairs 负责 —— 那是全库唯一的一份，这里不另写）：

      · 显式 ¬same_point(X, Y)；
      · 等长关系（供传递）：cong(A-B, C-D)、|A-B| = |C-D|；
      · 圆心与圆上点（圆半径为正，与 domain.check_node 一致）；
      · 严格内部 interior(P, ∠X:V:Y)、严格异侧/同侧 ts / os（model.py 判严格符号）。
    """
    if not isinstance(node, Mapping):
        return
    k = node.get("kind")
    if k == "and":
        for p in node.get("parts", []):
            _explicit_distinct(p, out, eqlen, centres, oncircle)
        return
    if k == "not":
        inner = node.get("inner") or {}
        if inner.get("kind") == "pred" and inner.get("pred") == "same_point":
            p = _pair(*inner["args"][:2])
            if p and len(p) == 2:
                out.add(p)
        return
    if k == "pred":
        pred, args = node.get("pred"), node.get("args", [])
        if pred == "cong" and len(args) == 2:
            a = [_pair(s[1], s[2]) if isinstance(s, (list, tuple)) and len(s) == 3 and s[0] == "seg" else None
                 for s in args]
            if all(a):
                eqlen.append((a[0], a[1]))
        elif pred == "interior" and len(args) == 2 and isinstance(args[1], (list, tuple)) \
                and len(args[1]) == 4 and args[1][0] == "ang":
            # 严格内部（model.py：P 在两条臂所在直线的严格一侧，角非零非平）
            # ⟹ P 不在两条臂的直线上，三个角点两两不同。
            pt, x, v, y = _pt(args[0]), *(_pt(z) for z in args[1][1:])
            pts = [q for q in (pt, x, v, y) if q]
            if len(pts) == 4:
                for i in range(4):
                    for j in range(i + 1, 4):
                        if pts[i] != pts[j]:
                            out.add(frozenset((pts[i], pts[j])))
        elif pred in ("ts", "os") and len(args) == 4:
            # ts / os（GeoCoq TS / OS，model.py 判严格符号）⟹ P、Q 都不在直线 AB 上，A ≠ B；
            # ts 另有 P ≠ Q（严格异侧）。
            a0, b0, pp, qq = (_pt(z) for z in args)
            if all((a0, b0, pp, qq)):
                for u, w in ((a0, b0), (pp, a0), (pp, b0), (qq, a0), (qq, b0)) + \
                        (((pp, qq),) if pred == "ts" else ()):
                    if u != w:
                        out.add(frozenset((u, w)))
        elif pred == "isCentre" and len(args) == 2 and _pt(args[0]):
            centres.setdefault(_pt(args[1]) or str(args[1]), set()).add(_pt(args[0]))
        elif pred == "onCircle" and len(args) == 2 and _pt(args[0]):
            oncircle.setdefault(_pt(args[1]) or str(args[1]), set()).add(_pt(args[0]))
    elif k == "eq":
        a, b = _len_pair(node.get("lhs")), _len_pair(node.get("rhs"))
        if a and b:
            eqlen.append((a, b))


def known_distinct(facts):
    """一组成立的事实蕴含的不重合点对（闭包）。

    = semantics.distinct_pairs（全库共用的那份）
    ∪ 每条成立事实的项本身有定义（node_requirements）
    ∪ 显式 ¬same_point ∪ 圆心 ≠ 圆上点 ∪ 直线外的点 ≠ 直线上的点
    再沿等长关系传递。
    """
    from lib.semantics import distinct_pairs
    facts = list(facts)
    out = set(distinct_pairs(facts))
    eqlen, centres, oncircle = [], {}, {}
    for f in facts:
        _explicit_distinct(f, out, eqlen, centres, oncircle)
        out |= {p for p in node_requirements(f) if len(p) == 2}
    for w, os_ in centres.items():
        for o in os_:
            for t in oncircle.get(w, ()):
                if t != o:
                    out.add(frozenset((o, t)))
    out |= _off_line_distinct(facts)
    changed = True
    while changed:
        changed = False
        for a, b in eqlen:
            for x, y in ((a, b), (b, a)):
                if x in out and y not in out and len(y) == 2:
                    out.add(y)
                    changed = True
    return out


def _collinear_sets(facts):
    """共线的点集：每条 coll(X, Y, Z) 一组；同一条具名直线上的点（onLine(P, L)）一组。"""
    sets, on = [], {}
    def walk(f):
        if not isinstance(f, Mapping):
            return
        k = f.get("kind")
        if k == "and":
            for p in f.get("parts", []):
                walk(p)
        elif k == "pred" and f.get("pred") in ("coll", "between") and len(f.get("args", [])) == 3:
            pts = {_pt(a) for a in f["args"]}
            if None not in pts:
                sets.append(pts)
        elif k == "pred" and f.get("pred") == "onLine" and len(f.get("args", [])) == 2:
            pt, ln = _pt(f["args"][0]), f["args"][1]
            if pt and isinstance(ln, str):
                on.setdefault(ln, set()).add(pt)
    for f in facts:
        walk(f)
    return sets + [v for v in on.values() if len(v) >= 2]


def _noncollinear_triples(facts):
    out = []
    def walk(f):
        if not isinstance(f, Mapping):
            return
        k = f.get("kind")
        if k == "and":
            for p in f.get("parts", []):
                walk(p)
            return
        if k == "not" and (f.get("inner") or {}).get("pred") == "coll":
            f = {"kind": "pred", "pred": "ncoll", "args": f["inner"]["args"]}
        if f.get("kind") == "pred" and f.get("pred") == "ncoll" and len(f.get("args", [])) == 3:
            pts = [_pt(a) for a in f["args"]]
            if None not in pts and len(set(pts)) == 3:
                out.append(pts)
    for f in facts:
        walk(f)
    return out


def _off_line_distinct(facts):
    """直线外的点不同于直线上的点：ncoll(A, B, C) 且 B、C、H 共线 ⟹ A ≠ H。

    （A = H 会让 A 落在直线 BC 上，与 ncoll 矛盾。）共线来源：coll / between，或同在一条具名直线上。
    """
    out = set()
    lines = _collinear_sets(facts)
    for tri in _noncollinear_triples(facts):
        for i, a in enumerate(tri):
            b, c = (x for j, x in enumerate(tri) if j != i)
            for s in lines:
                if b in s and c in s:
                    out |= {frozenset((a, h)) for h in s if h != a}
    return out


def discharge(pairs, facts):
    """pairs 里哪些卸不掉（不在 facts 的闭包里）。"""
    known = known_distinct(facts)
    return [p for p in pairs if p not in known]


def as_node(pair):
    a, b = sorted(pair)
    return {"kind": "not", "inner": {"kind": "pred", "pred": "same_point",
                                     "args": [["ref", a], ["ref", b]], "qualifiers": {}}}


def as_text(pair):
    a, b = sorted(pair)
    return f"¬same_point({a}, {b})"


def theorem_wfd(premises, conclusions):
    """定理结论的良定义条件里，前提推不出来的那些（最小化：逐条加入，已被蕴含的跳过）。

    返回 [(点对)…]，按点名排序，结果确定。语法上必然无定义的（同一个点）抛 ValueError。
    """
    need = set()
    for c in conclusions:
        node_requirements(c, need)
    bad = [p for p in need if len(p) == 1]
    if bad:
        raise ValueError(f"结论里的项语法上必然无定义：{sorted(next(iter(p)) for p in bad)}")
    facts = list(premises)
    chosen = []
    for p in sorted(need, key=lambda p: sorted(p)):
        if p in known_distinct(facts):
            continue
        chosen.append(p)
        facts.append(as_node(p))
    return chosen


def as_statement(pair):
    """与 as_node 相同的命题，但走解析器生成不可变 Statement（求值器 evaluate 要它）。"""
    from lib.dsl.parser import _canon, parse_content

    class _Sink:
        warnings: list = []

    node = parse_content(as_text(pair), 0)
    _canon(node, 0, _Sink())
    return node
