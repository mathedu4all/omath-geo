#!/usr/bin/env python3
"""构造登记表。

`solutions` 字段是本表的核心,它把第一轮的 ⑤ 与第四轮的 ㉜ 一起解决了 ——
原先"多解构造必须给 select"这条规则对 `point_on_line` 讲不通(线上有无穷多点,
select 选不了),对 `extend` 也讲不通。分成三类就清楚了:

    unique    唯一解 —— 不需要 select。midpoint、foot、circumcenter
    finite    有限多解 —— **select 必填,无默认值**。intersection、angle_bisector
    infinite  无穷多解 —— 它不是"构造",是【自由对象】,全称量化。
              select 在这里**可选**,语义也不同:不是"选第几个",
              而是"限定到哪个连通分支"(哪条射线、哪个半平面)。
              例:point_on_line(XY, select: same_side_as(B)) 是一条开射线,
                 仍是无穷多点,但把 X 限定在 A 的 B 侧。

⚠️ 这里【曾经】写着"infinite 产出的对象不得出现在目标里,可机检"。
   拿 13 条 bench 跑一遍就推翻了:`point D : point_on_line(line(B,C))` 之后
   D 出现在目标里完全正常 —— Corollary_5.2.4 说的是「对 BC 上**任意**一点 D,
   [ABD]/[ADC] = BD/DC」,D 是全称量化的,这正是定理的内容。
   自由对象出现在目标里不是错误,数值验算的随机采样本来就在验这个全称命题。
   ㉜ 真正的内容只是"select 语义对无穷多解不适用",已由本表的三分类解决。

⚠️ select 必填、无默认值,是 [07-roadmap §六 风险④](../../docs/07-roadmap.md) 的
主要缓解手段:两条管线各取一支,结果是"图画错了但数值验算全过"。
"""
import re
import sys
from dataclasses import dataclass
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from lib.dsl.proposition import record as _record

#: select 的合法取值(闭集)。
#: `opposite(P)` 是拿 13 条 bench 跑出来的 —— Corollary_5.2.8 要"在 △ABC 外侧
#: 作正方形",而"外侧"只能相对于第三个顶点说:opposite(C)。
#: 光有 exterior 不够,它没说相对于什么。
SELECTORS = ("same_side_as", "opposite", "near", "beyond",
             "interior", "exterior", "index")


def _pt(x):
    """构造实参里的点：可能是裸名，也可能是 ["ref","C"] 这样的节点。"""
    return x[1] if isinstance(x, (list, tuple)) and x and x[0] == "ref" else x


def _seg(a, b):
    return ["seg", _pt(a), _pt(b)]


def _ray_endpoints(x):
    """`ray(A, B)` 实参 → `(A, B)`。命名射线变量（不是内联 ray(...)）取不出来，返回 None ——
    这种情况下只能发弱一半的 entails（见 point_on_ray 的注释）。"""
    if isinstance(x, (list, tuple)) and len(x) == 3 and x[0] == "ray":
        return _pt(x[1]), _pt(x[2])
    return None


def _same_side_ref(select):
    """`select: same_side_as(P)` → `P`。选的不是这个子句就返回 None。"""
    m = re.match(r"same_side_as\s*\(\s*(\w+)\s*\)", select or "")
    return m.group(1) if m else None


def _opposite_ref(select):
    """`select: opposite(P)` → `P`。选的不是这个子句就返回 None。

    与 `_same_side_ref` 成对 —— `ray_at_angle` 的两支是关于参照方向的镜像，
    两个选支子句各钉一支（见 model.py 那段说明）。
    """
    m = re.match(r"opposite\s*\(\s*(\w+)\s*\)", select or "")
    return m.group(1) if m else None


def _line_endpoints(x):
    """内联 `line(A, B)` 实参 → `(A, B)`；具名直线变量取不出来，返回 None。"""
    if isinstance(x, (list, tuple)) and len(x) == 3 and x[0] == "line":
        return _pt(x[1]), _pt(x[2])
    return None


def _point_on_line_entails(e):
    out = [("onLine", [_n(e), _a(e)[0]])]
    ref = _same_side_ref(e.get("select"))
    if not ref:
        return out
    # ⚠️ `point_on_line` 的 `select: same_side_as(P)` 跟 `sameSide` 谓词
    #    撞了同一个名字，含义完全不同：`model.py::_build_one` 里它是靠
    #    【点积】相对这条线自己的方向选"哪条射线"（P 通常就在这条线上，
    #    是【一维】的"沿线选哪一半"），不是【二维】"平面哪一侧"——那是
    #    ray_at_angle 的 select（叉积判，见 _point_on_ray_entails）。
    #    发成 sameSide 是发错谓词，不只是踩了退化点（P 是线自己的端点时，
    #    sameSide 判据里 cross 恒为 0，结构性恒假，实测把
    #    parallel_property_same_side_interior 的采样全部拒掉才挖出这个坑）。
    #
    #    对的等价事实是"新点不在【基点】背离 P 的那一侧"，即
    #    ¬between(新点, 基点, P)——跟 point_on_ray 现成那条 ¬between
    #    entails 同一个形状，基点是这条 line(A,B) 的【第一个】参数
    #    （model.py 的 dot(ref-ln.p, ln.d) 就是拿它当基点）。
    base = _line_endpoints(_a(e)[0])
    if not base or ref == base[0]:
        return out
    out.append(_record({"kind": "not", "inner": _record({"kind": "pred", "pred": "between",
                                "args": [_n(e), base[0], ref]})}))
    # ⚠️ ¬between 在【新点就是基点】时也成立（严格 between 为假，取反为真），
    #    所以单发它钉不住"朝 P 那一侧"——基点本身不在任何一侧。
    #    而这个选支子句按点积的【严格】正负选边（model.py 的
    #    `t * |d|² * want < 0 ⟹ 翻号`，且 t = 0 直接判 Degenerate），
    #    新点 ≠ 基点是它的一部分含义，与 sameSide 的 boundary:exclude 同理。
    #    实测缺这一半时 corresponding_from_position 在 C = B 处前提全真、
    #    结论无定义。
    a, b = sorted((_n(e), base[0]))
    out.append(_record({"kind": "pred", "pred": "gt",
                        "args": [("len", ("seg", a, b)), ("num", 0)]}))
    return out


def _intersection_entails(e, lookup=None):
    out = [("onLine", [_n(e), _a(e)[0]]), ("onLine", [_n(e), _a(e)[1]])]
    # ⚠️ 交点的两个对象里若有一个是 ray_at_angle 造的具名射线，交点自己
    #    就是"落在这条射线上的点"，同一条 eqangle 保证接得上——
    #    angle_side_inequality 的 D = intersection(xb, line(A,C)) 正是
    #    这个形状，`xb` 是 ray_at_angle 造的。
    for arg in _a(e):
        ends = _ray_endpoints(arg)
        if ends:
            out.append(("onRay", [_n(e), arg]))
        arg_name = _pt(arg)
        arg_entry = lookup.get(arg_name) if lookup and isinstance(arg_name, str) else None
        if arg_entry and arg_entry.get("op") in ("ray", "ray_at_angle", "angle_bisector"):
            out.append(("onRay", [_n(e), arg_name]))
        info = _named_ray_angle(arg, lookup)
        if info:
            v, r, (p, q, s), _select = info
            out.append(("eqangle", [("ang", r, v, _n(e)), ("ang", p, q, s)]))
    return out


def _named_ray_angle(x, lookup):
    """具名射线变量 → 若它是 `ray_at_angle(v, r, ∠p:q:s, …)` 造的，
    返回 `(v, r, (p, q, s), select)`；否则 None。

    ⚠️ 只解具名引用（`point_on_ray(n)` 里的 `n`），内联 `ray(A,B)` 走
    `_ray_endpoints` 那条老路，两者不重叠。`lookup` 是【本脚本目前已解析
    的构造】按名字建的索引（见 parser.py 调用处），不是全局状态——
    没有 lookup（比如旧调用点不传）就老实返回 None，不装作知道。
    """
    name = _pt(x)
    if not isinstance(name, str) or not lookup:
        return None
    entry = lookup.get(name)
    if not entry or entry.get("op") != "ray_at_angle":
        return None
    args = entry.get("args") or []
    if len(args) != 3:
        return None
    v, r, ang = _pt(args[0]), _pt(args[1]), args[2]
    if not (isinstance(ang, (list, tuple)) and len(ang) == 4 and ang[0] == "ang"):
        return None
    return v, r, (ang[1], ang[2], ang[3]), entry.get("select")


#: 每个构造【保证】的事实。签名 (构造条目 entry) → [(谓词, 参数)]。
#: entry 里有 name / args / vertices —— 收整条而不只收 (name, args)，
#: 是因为 square_on_segment 保证的事实要用到 vertices，那不在 args 里。
#:
#: 为什么要它:步骤的前提列表只能引用【有 id 的东西】,而构造原先没有 id。
#: 于是凡是步骤要引用的构造推论,都得在 `given` 里重说一遍 ——
#: 13 条脚本的 22 条 `given` 里有 9 条(41%)是这么来的,不是题设。
#: 后果不只是啰嗦:引擎分不清"题设"与"构造推论",只能靠启发式猜,
#: 而猜错一次就让 Theorem_3.4.1 的垂足 D 跑到了 AB 外面 —— 图错了，每步却都"成立"。
#:
#: 有了它:`given` 恢复成纯题设;构造自动产出带 id 的事实供引用;
#: 而且数值验算白拿一层自检 —— 构造保证的事实必须在【全部实例】上成立。
def _n(e):
    return e["name"]


def _a(e):
    return e.get("args", [])


def _point_on_ray_entails(e, lookup=None):
    out = [("onLine", [_n(e), _a(e)[0]]), ("onRay", [_n(e), _a(e)[0]])]
    ends = _ray_endpoints(_a(e)[0])
    if ends:
        out.append(_record({"kind": "not", "inner": _record({"kind": "pred", "pred": "between",
                                    "args": [_n(e), *ends]})}))
        # ⚠️ 新点【不是射线起点】:model.py 取 t = rat(1,4)，恒正，取不到 t = 0。
        #    与 point_on_line 带 select 时那条同源。缺它的话"射线上取的点"
        #    与起点的相异性无处可取，共线转移（②j 要 R≠Q 的守卫）接不上 ——
        #    实测 similar_triangle_judgment_aa 的 ncoll(A,G,H) 就卡在这里。
        a, b = sorted((_n(e), ends[0]))
        out.append(_record({"kind": "pred", "pred": "gt",
                            "args": [("len", ("seg", a, b)), ("num", 0)]}))
        return out
    info = _named_ray_angle(_a(e)[0], lookup)
    # 具名内角平分线也是有向 ray。对象层现在保留了它的起点和正向，
    # 因而从该 ray 上取出的点确实在角内部；这是 Crossbar 能消费的
    # 结构事实，不是把结论直接当作已知。
    ray_name = _pt(_a(e)[0])
    ray_entry = lookup.get(ray_name) if lookup and isinstance(ray_name, str) else None
    if ray_entry and ray_entry.get("op") == "angle_bisector":
        args = ray_entry.get("args") or []
        if args:
            position = "exterior" if ray_entry.get("select") == "exterior" else "interior"
            out.append((position, [_n(e), args[0]]))
        return out
    if not info:
        return out
    v, r, (p, q, s), select = info
    out.append(("eqangle", [("ang", r, v, _n(e)), ("ang", p, q, s)]))
    ref = _same_side_ref(select)
    # ⚠️ ray_at_angle 的 select: same_side_as 是【二维】的——挑的是新射线
    #    在 line(v,r) 哪一侧（model.py 用叉积判），跟 sameSide 谓词本身
    #    同一个含义（与 point_on_line 的 same_side_as 不是一回事，见
    #    _point_on_line_entails 的说明）。ref 若恰是 v 或 r 自己，
    #    sameSide(该点, ref, line(v,r)) 结构性恒假，宁可漏发。
    if ref and ref not in (v, r):
        out.append(("sameSide", [_n(e), ref, ("line", v, r)]))
    # `select: opposite(P)` 选的是镜像那一支 ⟹ 严格异侧。
    # 同样的退化守卫:ref 是 v 或 r 自己时两侧分不开，宁可漏发。
    #
    # ⚠️ 必须带 `boundary: include` —— 又是"只发了定义的一半"那个坑。
    #    默认的 `¬sameSide(X, P, l)` 是 `¬(s₁s₂ > 0)`，即"不严格同侧"，
    #    把【X 落在 l 上】也算进去了;而这个选支按 `sign < 0` 严格取镜像支
    #    （model.py 那段 for 循环），发弱版等于把构造保证的东西丢掉一半。
    #    `¬sameSide(…, boundary: include)` 才是 `s₁s₂ < 0`，即严格异侧。
    #    下游要的正是强的那版:平面分割的"异侧 ⟹ 线段与直线相交"那一半
    #    （opposite_side_crossing_between）在 X 落在 l 上时不成立。
    opp = _opposite_ref(select)
    if opp and opp not in (v, r):
        out.append(_record({"kind": "not", "inner": _record({
            "kind": "pred", "pred": "sameSide",
            "args": [_n(e), opp, ("line", v, r)],
            "qualifiers": {"boundary": "include"}})}))
    return out


ENTAILS = {
    # ⚠️ `line L : line(B, C)` 原先【一条 entails 都没有】—— 于是"B 在 L 上"
    #    不是事实，凡是拿直线对象当参数的定理（
    #    perpendicular_property_angle_line 等）都没法把端点填进 onLine 那一槽。
    #    两个端点在自己定义的直线上，是这条构造最直接的保证。
    "line":          lambda e: [("onLine", [_pt(_a(e)[0]), _n(e)]),
                                ("onLine", [_pt(_a(e)[1]), _n(e)])],
    "midpoint":      lambda e: [("midp", [_n(e), _pt(_a(e)[0]), _pt(_a(e)[1])])],
    # `point_on_segment(B,D)` is the bounded counterpart of point_on_line:
    # the constructed point is strictly internal, not merely collinear.
    "point_on_segment": lambda e: [
        ("between", [_pt(_a(e)[0]), _n(e), _pt(_a(e)[1])]),
        ("onLine", [_n(e), ("line", _pt(_a(e)[0]), _pt(_a(e)[1]))]),
    ],
    "foot":          lambda e: [("perp", [_seg(_n(e), _a(e)[0]), _a(e)[1]]),
                                ("onLine", [_n(e), _a(e)[1]])],
    # ⚠️ `select: same_side_as(P)` 不只影响采样（挑哪一侧的解）：后面的
    #    证明步骤要引用"这个点确实在 P 那一侧"，选支子句本身就是这条
    #    承诺，所以登记出来。其余 selector（beyond/near/opposite…）没有
    #    对应的谓词可发，留空不是漏，是没有；退化情形见 _point_on_line_entails。
    "point_on_line": _point_on_line_entails,
    # ⚠️⚠️ 原先只发 onLine —— **只有定义的一半**，与 perp_bisector 曾经的
    #    坑同一个模式。onLine 只认共线，不分方向；point_on_ray 的构造本身
    #    保证只取正方向（见 lib/model.py 的 `t = env.rat(1,4)`，t 恒正），
    #    但那个保证只活在【初始参数化】里，从没写进 entails。
    #
    #    后果：一旦这个点被【别的 given 方程】选中当 owner（build_model
    #    按声明序取"引用到的点里声明序最大的那个"），_solve_late 会把
    #    entails 里的 onLine 当方程加回去、把"正方向"这一半直接丢掉——
    #    解出来的点可能落在射线的【反方向】。实测复现：两个 point_on_ray
    #    点被同一条 cong 关联时，40 组采样里稳定出现"到起点距离相等，
    #    但分居两侧"的解，而不是预期的"重合"。
    #
    #    ⟹ 补上 ¬between(该点, 射线起点, 射线上第二点) —— between(X,A,B)
    #    恰好是"A 在 X、B 之间"，即 X 落在【反方向】那一侧；取反就钉住了
    #    "正方向"这半条定义。between 是位置谓词、写不成方程（见
    #    lib/model.py::_solvable 的注释），会走拒绝采样那条路，不进方程组
    #    ——不会把本来能解析求解的路径拖回数值兜底。
    #
    #    命名射线变量（不是内联 ray(A,B)）取不出端点，退化成只发 onLine ——
    #    比什么都不发好，但不如内联写法完整。
    #
    #    ⚠️ 具名射线里有一种情况能补：`ray n : ray_at_angle(v, r, ∠p:q:s,
    #    select: same_side_as(P))` 造出来的射线。这条构造【自己】完全没
    #    登记 entails——它保证"新射线和目标角相等"，但那是【一条角】的
    #    保证，射线本身还没有点，事实要等这里、点真正落地时才补得上。
    #    `_named_ray_angle` 回查 `lookup`（当前脚本已解析的构造，按名字
    #    索引，见 parser.py 的调用处）找到 n 的定义，把 eqangle 与
    #    select 对应的 sameSide 一并发出。
    "point_on_ray":  _point_on_ray_entails,
    "point_on_circle": lambda e: [("onCircle", [_n(e), _a(e)[0]])],
    # ⚠️ 原先只发 perp —— **只有定义的一半**。垂直于 AB 的直线有无穷多条,
    #    过中点的那条才是垂直平分线。发弱了的事实不会让任何检查变红,
    #    但用它的脚本拿到的保证比构造实际给的少（perp_bisector_unique
    #    这类唯一性引理正好卡在这缺的一半上）。
    "perp_bisector": lambda e: [("perp", [_n(e), _seg(_a(e)[0], _a(e)[1])]),
                                ("isPerpBisector", [_n(e), _pt(_a(e)[0]),
                                                    _pt(_a(e)[1])])],
    # angle_bisector 原先【一条 entails 都没有】——
    # 作出了角平分线，却没有任何事实说明它是角平分线。
    #
    # ⚠️ 不在这里补"过顶点"那一半:库里已有 `angle_bisector_def`
    #    （isAngleBisector ⟹ onLine(顶点, L)，kind=definition）专管这件事，
    #    而且它对**前提里**给的 isAngleBisector 也成立，比构造 entails 覆盖更广。
    #    在这儿再发一次会变成两个来源:实测 angle_bisector_unique 与
    #    incenter_concurrency 的证明本来就用 `by angle_bisector_def` 推这条，
    #    构造再白送一份，闸④ 当场判成"多假设了本定理前提没有的事实"。
    #    要让 `Sameness` 拼出两点式，走 `by angle_bisector_def` 那一步即可。
    # ⚠️ 只有 `select: interior` 才是内角平分线。原先不论选哪支都发
    #    isAngleBisector（其判据是【内】角平分线:方向沿两臂单位向量之和），
    #    于是外角平分线也被宣称成内角平分线 —— 实测 select: exterior 的
    #    构造建不出模型（构造保证自相矛盾）。外角平分线目前没有对应谓词，宁可不发。
    "angle_bisector": lambda e: ([("isAngleBisector", [_n(e), _a(e)[0]])]
                                 if (e.get("select") or "").strip().startswith("interior")
                                 else []),
    # ⚠️ 原先只发方向（para/perp）——又一次**只有定义的一半**。
    #    `parallel_through(A, m)` 造出的直线不仅方向定死，还**过 A**；
    #    这一半此前从未进 entails，导致 `Sameness` 无法把这条命名直线
    #    与后续在它上面取的第二个点拼成两点式（见 lib/semantics.py 的
    #    命名直线注释、TODO.md #29 剩余债务①）。补 onLine 之后，
    #    "命名直线 ⟹ 两点式"那条改写才有第二个锚点可用。
    # P 可在原线上；此时构造结果与原线重合。只保证 general，
    # strict 须由非重合证据升级，构造不赠送 P 不在原线上的假设。
    "parallel_through": lambda e: [("para", [_n(e), _a(e)[1]]),
                                   ("onLine", [_pt(_a(e)[0]), _n(e)])],
    "perp_through":  lambda e: [("perp", [_n(e), _a(e)[1]]),
                                ("onLine", [_pt(_a(e)[0]), _n(e)])],
    # ⚠️ 同一个坑:`ray_at_angle(V, R, …)` 造出的射线【从 V 出发】（model.py
    #    返回 `Line(v, d)`），这一半此前没进 entails。缺了它，射线上取的两个点
    #    与起点 V 三点共线这件事拼不出来 —— 实测 angle_side_inequality 的
    #    Crossbar 那一步要 coll(B, X, D)（B 是起点，X、D 在射线上），
    #    规则检查当场报"缺 coll"。方向/侧向那些事实由 point_on_ray 那边发，这里只补起点。
    "ray_at_angle":  lambda e: [("onLine", [_pt(_a(e)[0]), _n(e)])],
    "reflect_point": lambda e: [("midp", [_pt(_a(e)[1]), _pt(_a(e)[0]), _n(e)])],
    "reflect_over_line": lambda e: [("reflection", [_pt(_a(e)[0]), _n(e), _a(e)[1]])],
    "translation": lambda e: [("pointImage", [_pt(_a(e)[1]), _n(e), _pt(_a(e)[0])]),
                               ("orientationPreserving", [_n(e)]), ("isometry", [_n(e)]),
                               ("translationTransform", [_n(e)])],
    "point_reflection_transform": lambda e: [("pointImage", [_pt(_a(e)[0]), _n(e), _pt(_a(e)[0])]),
                                              ("orientationPreserving", [_n(e)]), ("isometry", [_n(e)]),
                                              ("rotationAbout", [_n(e), _pt(_a(e)[0])])],
    "rotation_from_rays": lambda e: [("orientationPreserving", [_n(e)]), ("isometry", [_n(e)]),
                                     ("rotationAbout", [_n(e), _pt(_a(e)[0])])],
    "line_reflection_transform": lambda e: [("orientationReversing", [_n(e)]), ("isometry", [_n(e)]),
                                            ("reflectionTransform", [_n(e), _a(e)[0]])],
    "compose_transform": lambda e: [("compositionOf", [_n(e), _a(e)[0], _a(e)[1]])],
    "inverse_transform": lambda e: [("inverseOf", [_n(e), _a(e)[0]])],
    "image_point": lambda e: [("pointImage", [_n(e), _a(e)[0], _pt(_a(e)[1])])],
    "positive_homothety_from_radius_points": lambda e: [
        ("radiusHomothety", [_n(e), _pt(_a(e)[0]), _pt(_a(e)[1]), _pt(_a(e)[2])]),
        ("pointImage", [_pt(_a(e)[0]), _n(e), _pt(_a(e)[0])]),
        ("orientationPreserving", [_n(e)]),
    ],
    "image_circle": lambda e: [("circleImage", [_n(e), _a(e)[0], _a(e)[1]])],
    "image_line": lambda e: [("lineImage", [_n(e), _a(e)[0], _a(e)[1]])],
    "circle_center_radius": lambda e: [("isCentre", [_pt(_a(e)[0]), _n(e)])],
    "circle_center": lambda e: [("isCentre", [_n(e), _a(e)[0]])],
    "circle_center_point": lambda e: [("isCentre", [_pt(_a(e)[0]), _n(e)]),
                                       ("onCircle", [_pt(_a(e)[1]), _n(e)])],
    # The translation sends X to C + (X - center(W)); the circle image has
    # center C and unchanged radius. The dilation below uses scale
    # |C-B|/radius(W), so its image is exactly the circle centered at C
    # through B. Both constructors require proper circles at runtime.
    "translate_circle": lambda e: [("isCentre", [_pt(_a(e)[1]), _n(e)]),
                                    ("congCircle", [_a(e)[0], _n(e)]),
                                    ("simCircle", [_a(e)[0], _n(e)])],
    "dilate_circle_to_point": lambda e: [("isCentre", [_pt(_a(e)[1]), _n(e)]),
                                          ("onCircle", [_pt(_a(e)[2]), _n(e)]),
                                          ("simCircle", [_a(e)[0], _n(e)])],
    "circle_through_3": lambda e: [("onCircle", [_pt(_a(e)[0]), _n(e)]),
                                    ("onCircle", [_pt(_a(e)[1]), _n(e)]),
                                    ("onCircle", [_pt(_a(e)[2]), _n(e)]),
                                    ("circumcircleOf", [_n(e), _pt(_a(e)[0]),
                                                         _pt(_a(e)[1]), _pt(_a(e)[2])])],
    "circumcenter": lambda e: [("isCircumcenter", [_n(e), _pt(_a(e)[0]),
                                                    _pt(_a(e)[1]), _pt(_a(e)[2])])],
    # ⚠️ 必须同时发 coll 和 between —— 只发 coll 就只有**定义的一半**（与 point_on_ray、
    #    perp_bisector 同一个模式）。`extend(A, O)` 的实现是
    #    `O + k(O − A)`、`k = 1 + rat > 1`（lib/model.py 的 "严格越过 O"），
    #    每个实例上都是 between(A, O, D)；只发 coll 就丢了"越过 O"那半条。
    #
    #    A = O 时 `extend` 退化成 D = O，between 不成立 —— 字面同名就不发。
    "extend":        lambda e: [("coll", [_pt(_a(e)[0]), _pt(_a(e)[1]), _n(e)])] + (
        [("between", [_pt(_a(e)[0]), _pt(_a(e)[1]), _n(e)])]
        if _pt(_a(e)[0]) != _pt(_a(e)[1]) else []),
    # 交点在两条线上 —— 显而易见，但登记表里一直空着，
    # 于是脚本引用交点时规则检查报"没有登记 entails"。
    "intersection":  _intersection_entails,
    # ⚠️ 不能只发 onCircle —— 那又是"只有定义的一半"。切点的定义就是
    #    "PT 切圆于 T"（model.py 的 tangent_point 解的是以 OP 为直径的圆与
    #    原圆的交点，∠OTP = 90°）;缺了它，切线这条事实就没有结构来源。
    "tangent_point": lambda e: [
        ("onCircle", [_n(e), _a(e)[1]]),
        ("tangent", [("line", _pt(_a(e)[0]), _n(e)), _a(e)[1], _n(e)])],
    # 一次绑四个点名：它保证的就是"这四点构成正方形"。
    # square_property_side_cong / square_property_area 是定理库规则，
    # 以 square(...) 为前提 —— 构造只负责给出这条事实，不越俎代庖列出四条边相等。
    "square_on_segment": lambda e: ([("square", list(e["vertices"]))]
                                    if e.get("vertices") else []),
}


@dataclass(frozen=True)
class Cons:
    name: str
    group: str
    returns: str                 # 产出的项 tag；'multi' = 一次绑定多个点名
    solutions: str               # unique | finite | infinite
    select: tuple = ()           # finite 时允许的 selector
    note: str = ""

    @property
    def entails(self):
        return ENTAILS.get(self.name)


CONSTRUCTIONS = {}


def _reg(*a, **kw):
    c = Cons(*a, **kw)
    CONSTRUCTIONS[c.name] = c
    return c


# ── 自由对象:无穷多解 ─────────────────────────────────────────
_reg("free_point",      "自由", "pt", "infinite",
     note="可带 constraint 定死")
_reg("point_on_line",   "自由", "pt", "infinite",
     select=("same_side_as", "beyond", "near"),
     note="⑤ 线上自由点。select 可选，用于限定到哪条射线")
_reg("point_on_segment", "基本", "pt", "infinite",
     note="线段内部自由点；约束存在时沿 B+t(D-B) 一维求解")
_reg("point_on_ray",    "自由", "pt", "infinite",
     note="ray_at_angle 这类【只表示正向那一支】的构造专用：直接保证"
          "取到的点在起点正向那一侧，不必再靠 point_on_line 的 "
          "select: beyond(起点) 去筛——起点就是射线自己的基点，"
          "那样筛出来的向量恒为零，等于没筛（ray_at_angle 的登记说明"
          "踩过这个坑）。因为已经天然只有一支，不需要 select")
_reg("point_on_circle", "自由", "pt", "infinite")
_reg("extend",          "自由", "pt", "infinite",
     select=("beyond",),
     note="㉜ 射线上 O 之外的任一点，位置不定")

# ── 唯一解 ───────────────────────────────────────────────────
_reg("midpoint",     "基本", "pt",   "unique")
_reg("segment",      "基本", "seg",  "unique")
_reg("line",         "基本", "line", "unique")
_reg("ray",          "基本", "ray",  "unique")
_reg("foot",         "垂平", "pt",   "unique", note="点到直线的垂足")
_reg("perp_through", "垂平", "line", "unique")
_reg("parallel_through", "垂平", "line", "unique",
     note="⑥ 已定：返回**直线**。要线段就再 segment 一次")
_reg("perp_bisector",    "垂平", "line", "unique")
_reg("circle_center_radius", "圆", "circ", "unique")
_reg("circle_center", "圆", "pt", "unique",
     note="圆的圆心。教材的“取圆心 O”：圆心由圆唯一确定，可以写在证明里当辅助点")
_reg("free_circle", "圆", "circ", "infinite",
     note="任意一个圆（圆心、半径都任取）。作图不必先把圆心当自由点画出来；要圆心用 circle_center")
_reg("circle_center_point",  "圆", "circ", "unique", note="圆心与圆上一点必须不重合")
_reg("translate_circle", "变换", "circ", "unique",
     note="把源圆心平移到目标圆心，半径不变")
_reg("dilate_circle_to_point", "变换", "circ", "unique",
     note="以源圆心为中心作正位似，使像圆经过指定非圆心点")
_reg("circle_through_3",     "圆", "circ", "unique", note="三点不共线才存在")
_reg("circumcenter", "三角形心", "pt", "unique")
_reg("orthocenter",  "三角形心", "pt", "unique")
_reg("incenter",     "三角形心", "pt", "unique")
_reg("reflect_point",    "变换", "pt",   "unique", note="关于点对称，即倍长")
_reg("reflect_over_line", "变换", "pt",  "unique")
_reg("translation", "变换", "transform", "unique",
     note="由源点和目标点确定的平移")
_reg("free_similarity_transform", "变换", "transform", "infinite",
     note="证明建模用的任意正相似变换；不自动登记保性质事实")
_reg("point_reflection_transform", "变换", "transform", "unique",
     note="以指定点为中心的 180° 旋转")
_reg("rotation_from_rays", "变换", "transform", "unique",
     note="以圆心和两条有向射线确定逆时针旋转")
_reg("line_reflection_transform", "变换", "transform", "unique",
     note="关于具名直线的仿射反射")
_reg("compose_transform", "变换", "transform", "unique",
     note="按从右向左的顺序复合两个可逆仿射变换")
_reg("inverse_transform", "变换", "transform", "unique",
     note="可逆仿射变换的逆映射")
_reg("image_point", "变换", "pt", "unique",
     note="点在具名仿射变换下的像")
_reg("positive_homothety_from_radius_points", "变换", "transform", "unique",
     note="由两个非中心半径点确定正位似比例")
_reg("image_circle", "变换", "circ", "unique",
     note="相似变换下的圆像；一般仿射变换不保证圆像仍为圆")
_reg("image_line", "变换", "line", "unique",
     note="仿射变换下的直线像")

# ── 有限多解:select 必填 ──────────────────────────────────────
_reg("intersection", "交点", "pt", "finite",
     select=("index", "near", "same_side_as"),
     note="⚠️ ㊺ 必须产生一条**存在性义务**，不能默认相交")
_reg("angle_bisector", "角", "ray", "finite",
     select=("interior", "exterior"),
     note="内/外两条")
_reg("tangent_from", "圆", "line", "finite",
     select=("index", "near"),
     note="圆外一点引两条切线")
_reg("tangent_point", "圆", "pt", "finite",
     select=("index", "near"),
     note="⚠️ 切点必须【构造】出来 —— 相切是零测集，"
          "写成「圆上取点 + given tangent(...)」自由采样永远撞不上")
_reg("ray_at_angle", "角", "ray", "finite",
     select=("index", "same_side_as", "opposite"),
     note="Euclid I.23，语法 ray_at_angle(origin, reference_point, angle)："
          "第二个参数是参考方向上的点，不是 ray(...) 对象。"
          "从 origin 出发，与 origin→reference_point 方向成给定角。旋到哪一侧是两解，"
          "夹角是 0°/180° 时退化成一支，两个 index 给的是同一支。"
          "⚠️ 角度关系只在射线正向那一侧成立——取点用 point_on_ray，"
          "不要用 point_on_line（后者会在整条直线上取，包括反向那半）。"
          "与另一条 ray_at_angle 求交时，两条各自的 index 要联立试，"
          "找到都落在正向的那一组合（同 intersection 的 index 语义"
          "一样：由脚本作者根据具体图形选支）")

# ── 一次绑定多个点名 —— 第四轮 ㉞ ──────────────────────────────
_reg("square_on_segment", "多边形", "multi", "finite",
     select=("opposite", "same_side_as"),
     note="㉞ 一次产出两个新点（D、E），且**有向** —— 内侧/外侧是两解")


#: 已知缺、但还没实现的构造。挂在这里是为了让缺口可见 ——
#: 它们各自挡住了具体的东西，不是"以后可能会用到"。
# Registered signatures kept for theorem/documentation compatibility, but not
# available to problem witnesses until their runtime builder and entailment are
# implemented. Do not let the prompt advertise these as executable operations.
MISSING = set()

# Runtime builders are tracked separately from ENTAILS. A construction may be
# executable while still having no reusable theorem fact to emit (for example a
# named segment or a free point).
RUNTIME_IMPLEMENTED = {
    "free_point", "point_on_line", "point_on_segment", "point_on_ray",
    "point_on_circle", "extend", "line", "segment", "ray", "midpoint",
    "foot", "intersection", "circle_center_radius", "circle_center_point",
    "circle_center", "free_circle",
    "translate_circle", "dilate_circle_to_point",
    "circle_through_3", "circumcenter", "incenter", "orthocenter",
    "perp_through", "parallel_through", "perp_bisector", "angle_bisector",
    "ray_at_angle", "reflect_point", "reflect_over_line", "translation",
    "free_similarity_transform",
    "point_reflection_transform", "line_reflection_transform",
    "rotation_from_rays",
    "compose_transform", "inverse_transform", "image_point",
    "positive_homothety_from_radius_points", "image_circle", "image_line", "tangent_from",
    "tangent_point", "square_on_segment",
}


def needs_select(name):
    c = CONSTRUCTIONS.get(name)
    return bool(c and c.solutions == "finite")


def is_free(name):
    c = CONSTRUCTIONS.get(name)
    return bool(c and c.solutions == "infinite")


def entailed(entry, lookup=None):
    """构造保证的事实列表。未登记 entails 的返回空 —— 不是"没有保证"，
    是"还没登记"，别当成已穷尽。

    `lookup`：本脚本目前已解析的构造，按名字索引（`{name: entry}`）。
    只有个别 entails（`point_on_ray` 回查具名射线的定义）用得上，绝大多数
    单参数的老写法原样调用——按函数实际接受几个参数分派，不强改现有签名。
    """
    fn = ENTAILS.get(entry.get("op"))
    if not fn:
        return []
    try:
        import inspect
        n = len(inspect.signature(fn).parameters)
        return fn(entry, lookup) if n >= 2 else fn(entry)
    except (IndexError, KeyError):
        return []


# ──────────────────────────────────────────────────────────────
# 构造前提（存在性义务）
# ──────────────────────────────────────────────────────────────
#
# ⚠️ 构造在规则检查里是【存在公理】：声明 `point O : circumcenter(A, B, C)`，
#    entails 就把 isCircumcenter(O, A, B, C) 当成已知 —— 而它的定义里含
#    ncoll(A, B, C)。不查前提，任意三个自由点都能"证"出不共线（实测三行
#    脚本判 verified）。数值验算也拦不住：采样器把作不出的样本静默丢掉，等于只在
#    前提成立的实例上验。
#
# ⟹ 每个构造登记它【作得出来所需的条件】，规则检查在声明处用当时可见的事实卸掉。
#    登记必须覆盖 entails 能对输入推出的一切（否则仍是泄漏）：
#    line(A,B) 的事实经 wfd"成立的事实本身有定义"推出 A≠B，所以 A≠B 是前提；
#    isAngleBisector 经 angle_bisector_ncoll 推出 ncoll，所以 ncoll 是前提。
#
# 前提的形状（元组，第一项是种类）：
#    ("distinct", A, B)          两点不重合
#    ("ncoll", A, B, C)          三点不共线
#    ("fact", node, text)        某条命题已知（不平行、点在圆内……）
#    ("any", (req, ...), text)   任一满足即可
#    ("unsupported", text)       存在性成立与否目前没有卸法 —— 规则检查记缺口（unknown）

#: 证明体里不许使用的构造：它们的存在性就是定理本身（外心存在 = 三角形外接圆
#: 存在性），当原语用就是循环论证。题图 / witness 里照用（那是采样配方）。
#: 证明里请改用交点构造：外心 = 两条中垂线的交点，内心 = 两条角平分线的交点。
PROOF_RETIRED = {
    "circumcenter": "外心存在就是 triangle_circumscription；请作两条中垂线的交点",
    "circle_through_3": "过三点的圆存在就是 triangle_circumscription；"
                        "请作中垂线交点 O，再 circle_center_point(O, A)",
    "orthocenter": "垂心存在是高线共点定理；请作两条高线的交点",
    "incenter": "内心存在是角平分线共点定理；请作两条角平分线的交点",
}

#: 带 constraint 的辅助对象：约束若是【开条件】（在可选范围里几乎处处成立），
#: 只要可选范围非空就作得出 —— 自由辅助点按构造即可满足（见 #67）。
#: 等式型约束则是把一个【被确定的点】藏进求解器，存在性没有任何依据。
#: 否定式（¬same_point、¬coll、¬para……）一律算开条件。
OPEN_CONSTRAINT_PREDS = {"ncoll", "sameSide", "ccw", "gt", "lt",
                         "between", "interior", "exterior"}


def _distinct(a, b):
    return ("distinct", _pt(a), _pt(b))


def _term_distincts(t):
    """项里 line(X,Y) / ray(X,Y) / ∠X:V:Y 要求的两点不重合。"""
    out = []
    if not isinstance(t, (list, tuple)) or not t:
        return out
    tag = t[0]
    if tag in ("line", "ray", "seg") and len(t) == 3:
        out.append(_distinct(t[1], t[2]))
    elif tag == "ang" and len(t) == 4:
        out += [_distinct(t[1], t[2]), _distinct(t[3], t[2])]
    if tag != "ref":
        for x in t[1:]:
            out += _term_distincts(x)
    return out


def _linear_kind(arg, lookup):
    """交点参数的种类：'line' | 'ray' | 'circle' | None。"""
    if isinstance(arg, (list, tuple)) and arg and arg[0] in ("line", "ray"):
        return arg[0]
    name = _pt(arg)
    e = (lookup or {}).get(name) if isinstance(name, str) else None
    if not e:
        return None
    if e.get("op") in ("ray", "ray_at_angle"):
        return "ray"
    if e.get("op") == "angle_bisector":
        # 角平分线的运行时对象是有向射线（model.py），不是整条直线
        return "ray"
    kind = e.get("kind")
    return {"circle": "circle", "line": "line", "ray": "ray"}.get(kind)


def _points_on(arg, lookup):
    """已知在这条直线 / 射线上的点；射线只给起点（只有起点在圆内才保证相交）。
    返回 (起点或 None, 线上点集合)。"""
    if isinstance(arg, (list, tuple)) and arg and arg[0] in ("line", "ray"):
        a, b = _pt(arg[1]), _pt(arg[2])
        return (a if arg[0] == "ray" else None), {a, b}
    name = _pt(arg)
    e = (lookup or {}).get(name) if isinstance(name, str) else None
    if not e:
        return None, set()
    args = e.get("args") or []
    op = e.get("op")
    if op in ("line", "ray") and len(args) >= 2:
        a, b = _pt(args[0]), _pt(args[1])
        return (a if op == "ray" else None), {a, b}
    if op in ("perp_through", "parallel_through", "ray_at_angle") and args:
        p = _pt(args[0])
        return (p if op == "ray_at_angle" else None), {p}
    if op == "angle_bisector" and args and isinstance(args[0], (list, tuple)) \
            and args[0][0] == "ang":
        v = _pt(args[0][2])
        return v, {v}
    return None, set()


def _as_line_term(arg):
    """不平行的命题里，ray(A,B) 按所在直线 line(A,B) 说。"""
    if isinstance(arg, (list, tuple)) and arg and arg[0] == "ray":
        return ["line", _pt(arg[1]), _pt(arg[2])]
    if isinstance(arg, (list, tuple)) and arg and arg[0] == "line":
        return ["line", _pt(arg[1]), _pt(arg[2])]
    return _pt(arg)


def _text_term(t):
    if isinstance(t, str):
        return t
    if isinstance(t, (list, tuple)) and t:
        if t[0] == "ref":
            return t[1]
        if t[0] == "ang":
            return "∠" + ":".join(_text_term(x) for x in t[1:])
        return f"{t[0]}(" + ", ".join(_text_term(x) for x in t[1:]) + ")"
    return str(t)


def _not(pred, args):
    return _record({"kind": "not", "inner": _record({"kind": "pred", "pred": pred,
                                                         "args": list(args)})})


def _pred(pred, args):
    return _record({"kind": "pred", "pred": pred, "args": list(args)})


def _intersection_requires(e, lookup):
    args = e.get("args") or []
    if len(args) < 2:
        return []
    a, b = args[:2]
    ka, kb = _linear_kind(a, lookup), _linear_kind(b, lookup)
    ta, tb = _text_term(a), _text_term(b)
    if ka in ("line", "ray") and kb in ("line", "ray"):
        if ka == kb == "line":
            # 只需排除【严格】平行：两线重合时公共点照样存在。
            # 更强的 ¬para（默认 general 模式）经蕴含也能卸掉它。
            la, lb = _as_line_term(a), _as_line_term(b)
            direct = ("fact", _not("para", [la, lb]), f"¬para({ta}, {tb}, mode:strict)")
            # 具名平行线 `l : parallel_through(P, m)` 按定义 l ∥ m 或 l = m（一般平行）。
            # 一般平行是等价关系，所以 l 严格平行于 n ⟹ m 一般平行于 n；
            # 逆否：¬para(m, n)（一般模式）⟹ ¬para(l, n, strict)。这是改写，不是新几何。
            options = [direct]
            for this, other in ((a, b), (b, a)):
                e = (lookup or {}).get(_pt(this)) if isinstance(_pt(this), str) else None
                if e and e.get("op") == "parallel_through" and len(e.get("args") or []) >= 2:
                    m = _text_term(e["args"][1])
                    n = _text_term(other)
                    options.append(("fact", _not("para", [m, n]),
                                    f"¬para({m}, {n}, mode:general)"))
            if len(options) == 1:
                return [direct]
            return [("any", tuple(options), " 或 ".join(o[2] for o in options))]
        return [("unsupported", f"射线 {ta if ka == 'ray' else tb} 与 "
                                f"{tb if ka == 'ray' else ta} 相交（不平行不足以保证射线相交）")]
    if {ka, kb} <= {"line", "ray", "circle"} and "circle" in (ka, kb) \
            and not (ka == kb == "circle"):
        lin, circ = (a, b) if kb == "circle" else (b, a)
        origin, on = _points_on(lin, lookup)
        w = _pt(circ)
        options = []
        if origin is not None:
            options.append(("fact", _pred("inCircle", [origin, w]),
                            f"inCircle({origin}, {w})"))
        else:
            for p in sorted(on):
                options.append(("fact", _pred("inCircle", [p, w]), f"inCircle({p}, {w})"))
                options.append(("fact", _pred("onCircle", [p, w]), f"onCircle({p}, {w})"))
        text = f"{_text_term(lin)} 与圆 {w} 相交"
        if not options:
            return [("unsupported", text)]
        return [("any", tuple(options), text)]
    if ka == kb == "circle":
        return [("unsupported", f"圆 {ta} 与圆 {tb} 相交")]
    return [("unsupported", f"{ta} 与 {tb} 相交")]


def requirements(entry, lookup=None):
    """构造在声明处必须已知的条件（见上方说明）。未登记的构造只查项的良定义。"""
    op, args = entry.get("op"), entry.get("args") or []
    out = []
    for a in args:
        out += _term_distincts(a)
    pts = [_pt(a) for a in args if isinstance(_pt(a), str)]
    if op in ("segment", "perp_bisector", "point_on_segment", "extend",
              "circle_center_point", "square_on_segment") and len(args) >= 2:
        out.append(_distinct(args[0], args[1]))
    if op in ("circumcenter", "circle_through_3", "orthocenter", "incenter") \
            and len(pts) >= 3:
        out.append(("ncoll", *pts[:3]))
    if op == "angle_bisector" and args and isinstance(args[0], (list, tuple)) \
            and args[0][0] == "ang":
        # ncoll 同时排除零角（entails 的 isAngleBisector 会经 angle_bisector_ncoll
        # 推出假 ncoll）与平角（平分线方向不唯一）
        out.append(("ncoll", *(_pt(x) for x in args[0][1:4])))
    if op == "foot" and len(args) >= 2:
        # entails 发 perp(line(F, P), l)：这条事实有定义就意味着 F ≠ P，即 P 不在 l 上。
        # 不查的话，P 落在 l 上的情形会白拿到 P ∉ l（垂足退化成 P 自己）。
        p, ln = _pt(args[0]), args[1]
        ends = _line_endpoints(ln)
        named = (lookup or {}).get(_pt(ln)) if isinstance(_pt(ln), str) else None
        if not ends and named and named.get("op") == "line" and len(named.get("args") or []) >= 2:
            # 具名直线 `line L : line(B, C)` 就是两点式 line(B, C)
            ends = tuple(_pt(a) for a in named["args"][:2])
        if ends:
            out.append(("ncoll", p, *ends))
        elif isinstance(_pt(ln), str):
            out.append(("fact", _not("onLine", [p, _pt(ln)]), f"¬onLine({p}, {_pt(ln)})"))
    if op == "ray_at_angle" and len(args) >= 2:
        out.append(_distinct(args[0], args[1]))
    if op == "positive_homothety_from_radius_points" and len(args) >= 3:
        out += [_distinct(args[0], args[1]), _distinct(args[0], args[2])]
    if op == "intersection":
        out += _intersection_requires(entry, lookup)
    if op in ("tangent_point", "tangent_from") and len(args) >= 2:
        p, w = _pt(args[0]), _pt(args[1])
        out.append(("fact", _pred("outCircle", [p, w]), f"outCircle({p}, {w})"))
    constraint = entry.get("constraint")
    transfer = _segment_transfer(entry, lookup) if constraint else None
    if transfer is not None:
        out += transfer
    elif constraint and not _open_constraint(constraint):
        out.append(("unsupported", f"满足约束 {constraint} 的点存在（等式型约束由求解器代劳，"
                                   "存在性无依据；请改用交点 / 垂足等构造）"))
    # 去重，保持顺序；点与自身的 distinct 原样保留（语法上必然无定义，要报出来）
    seen, uniq = set(), []
    for r in out:
        key = repr(r if r[0] != "distinct" else ("distinct", *sorted(r[1:], key=repr)))
        if key not in seen:
            seen.add(key)
            uniq.append(r)
    return uniq


def _segment_transfer(entry, lookup):
    """截取（线段搬运，Euclid I.3 / Hilbert III.1）：射线或线段上从起点量出给定长度。

        point N : point_on_ray(ray(A, B))  constraint: cong(A-N, X-Y)
        point N : point_on_segment(A, B)   constraint: |A-N| = |X-Y|

    这是作图公理，存在条件明确：给定长度为正；截在线段【内部】还要它短于线段。
    认得出这种形状就返回前提列表，否则 None（按一般等式约束处理）。
    """
    from lib.dsl.parser import parse_content
    op, args, n = entry.get("op"), entry.get("args") or [], entry.get("name")
    if op == "point_on_ray" and args:
        origin, _on = _points_on(args[0], lookup)
    elif op == "point_on_segment" and len(args) >= 2:
        origin = _pt(args[0])
    else:
        return None
    if not origin:
        return None
    try:
        node = parse_content(entry["constraint"], 0)
    except Exception:  # noqa: BLE001
        return None

    def seg(t):
        if isinstance(t, (list, tuple)) and len(t) == 2 and t[0] == "len":
            t = t[1]
        if isinstance(t, (list, tuple)) and len(t) == 3 and t[0] == "seg":
            return _pt(t[1]), _pt(t[2])
        return None

    if node.get("kind") == "pred" and node.get("pred") == "cong" and len(node["args"]) == 2:
        pair = [seg(a) for a in node["args"]]
    elif node.get("kind") == "eq":
        pair = [seg(node.get("lhs")), seg(node.get("rhs"))]
    else:
        return None
    if None in pair:
        return None
    for mine, other in (pair, pair[::-1]):
        if set(mine) == {origin, n} and n not in other:
            x, y = other
            out = [_distinct(x, y)]
            if op == "point_on_segment":
                b = _pt(args[1])
                out.append(("fact", None, f"|{origin}-{b}| > |{x}-{y}|"))
            return out
    return None


def _open_constraint(text):
    """约束里每个合取项都是开条件（或其否定）才算开。"""
    from lib.dsl.parser import parse_content
    try:
        node = parse_content(text, 0)
    except Exception:  # noqa: BLE001 — 解析不了就按等式型处理（更严）
        return False

    def ok(n):
        k = n.get("kind")
        if k == "and":
            return all(ok(p) for p in n["parts"])
        if k == "not":
            inner = n["inner"]
            return inner.get("kind") == "pred"
        if k == "pred":
            return n["pred"] in OPEN_CONSTRAINT_PREDS
        return False
    return ok(node)


def requirement_text(req):
    kind = req[0]
    if kind == "distinct":
        return f"¬same_point({req[1]}, {req[2]})"
    if kind == "ncoll":
        return f"ncoll({', '.join(req[1:])})"
    if kind in ("fact", "any"):
        return req[2]
    return req[1]


def _selftest():
    assert needs_select("intersection") and not needs_select("midpoint")
    assert is_free("point_on_line") and is_free("extend")
    assert not is_free("foot")
    # finite 的必须列出允许的 selector，否则"必填"无从检查
    for c in CONSTRUCTIONS.values():
        if c.solutions == "finite":
            assert c.select, f"{c.name}：finite 必须列出允许的 selector"
        if c.solutions == "unique":
            assert not c.select, f"{c.name}：唯一解不该有 selector"
        assert set(c.select) <= set(SELECTORS), c.name
    # entails 只能提到本构造登记过的名字
    assert set(ENTAILS) <= set(CONSTRUCTIONS), set(ENTAILS) - set(CONSTRUCTIONS)
    def E(op, n, a, **k):
        return {"op": op, "name": n, "args": a, **k}
    assert entailed(E("midpoint", "M", ["A", "B"])) == [("midp", ["M", "A", "B"])]
    assert entailed(E("foot", "D", ["C", ["line", "A", "B"]]))[1][0] == "onLine"
    assert entailed(E("free_point", "A", [])) == []
    # extend 发全两半：共线 + 严格越过 O；A = O 时只剩 coll
    assert ("between", ["A", "O", "D"]) in entailed(E("extend", "D", ["A", "O"]))
    assert all(p != "between" for p, _ in entailed(E("extend", "D", ["O", "O"])))
    assert entailed(E("square_on_segment", "ABDE", ["A", "B"],
                      vertices=list("ABDE"))) == [("square", list("ABDE"))]
    # 参数不够时不能炸，返回空即可
    assert entailed(E("midpoint", "M", [])) == []

    n = len(CONSTRUCTIONS)
    def by(s):
        return sum(1 for c in CONSTRUCTIONS.values() if c.solutions == s)
    print(f"✅ {n} 个构造：unique {by('unique')} / finite {by('finite')}"
          f"（select 必填）/ infinite {by('infinite')}（自由对象）"
          f"；{len(ENTAILS)} 个已登记 entails")


if __name__ == "__main__":
    _selftest()
