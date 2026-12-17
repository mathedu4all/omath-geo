#!/usr/bin/env python3
"""谓词与量的登记表:对称群 + 规范化函数。

[07-roadmap §四](../../docs/07-roadmap.md) 点名这是唯一「后补代价极大」
的一项 —— 不定死,规则检查会大面积假失败(LLM 写对了也判 fail),
而且事实池、IR、定理库三处一起返工。

    cong(A-B, C-D) 与 cong(C-D, B-A)      语义相同,字面不同
    ∠A:B:C 与 ∠C:B:A                       同上
    congtri(A:B:C, D:E:F) 与 congtri(B:A:C, E:D:F)   同上

事实**入池即规范化**,规则检查在规范形上做合一。

── 两段规范化,不是一段 ──────────────────────────────────────────

这是第四轮 bench(㉖㊷)撞出来的,很容易漏:

    ① 句法规范化   ← 本模块。参数置换取最小、操作数类型统一。
                     纯字面操作,不需要任何几何知识。
    ② 语义规范化   ← 不在这里。∠P:B:Q 与 ∠P:B:A 是不是同一个角,
                     取决于 Q 在不在射线 BA 上 —— 那是【位置事实】。

所以 ② 必须排在 `read_diagram_facts` 之后,不能在解析时做。
本模块只做 ①,而且**只做 ①** —— 把 ② 混进来会让规范化依赖尚未产出的事实。

── 范围 ────────────────────────────────────────────────────────

⚠️ 本模块不含 sympy 判据。判据在建模与数值验算那一侧,且 **CAS 只能从本文件进出**
(07-roadmap §三),这样后续换 SymEngine / gmpy2 / PyO3 时只改一处。

项的统一表示:`(tag, *args)`,args 是点名(str)或嵌套的项。

    ('pt',   'A')                点
    ('seg',  'A', 'B')           线段 A-B,写作 |A-B| 时即其长度
    ('line', 'A', 'B')           直线
    ('ray',  'A', 'B')           射线,从 A 出发过 B —— ⚠️ 无对称
    ('ang',  'A', 'B', 'C')      角,顶点在中间
    ('tri',  'A', 'B', 'C')      三角形
    ('quad', 'A', 'B', 'C', 'D') 四边形,顶点按环序
    ('circ', 'O')                已命名的圆
    ('arc',  circ, 'A', 'B')     弧
    ('area', shape)              面积
    ('dist', pt, line)           点到直线的距离
"""
import itertools
import sys
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from dataclasses import dataclass, field

# ──────────────────────────────────────────────────────────────
# 一、项的规范化
# ──────────────────────────────────────────────────────────────

#: 端点可交换的项:线段、直线。射线【不在此列】—— ray(A,B) ≠ ray(B,A)。
_UNORDERED_PAIR = {"seg", "line"}


def canon_term(t):
    """递归规范化一个项。幂等:canon_term(canon_term(t)) == canon_term(t)。"""
    if isinstance(t, str):          # 点名
        return t
    # ⚠️ **数字字面量是叶子**，不能再往下递归。
    #    `∠C:A:B > 0` 里的 0 被解析成 ['num', 0]，递归到 0 上就
    #    `0[0]` —— TypeError: 'int' object is not subscriptable。
    #    此前没暴露是因为现有脚本写非零都用 `≠ 0`，那走的是
    #    not+eq 节点，根本不经过谓词的 canon;而 `> 0` 走 gt 谓词。
    #    ⟹ 只要有人第一次写 `x > 0`，整条证明就"解析失败"，
    #      而错误信息指向 gt 的参数，完全看不出是 canon 的锅。
    if isinstance(t, (int, float)):
        return t
    # ("ref", "A") 是解析器给裸标识符的包装。到这里一律拍平成点名 ——
    # 不拍平的话 line(A,B) 会带着两种形状（裸名 / ref 包装）到处跑：
    # 规范化时 sorted() 拿元组和字符串比大小直接抛 TypeError，
    # 而调用处 except ParseError 接不住，事实就【被静默丢掉】。
    if t[0] == "ref" and len(t) == 2:
        return t[1]
    tag, args = t[0], [canon_term(a) for a in t[1:]]

    if tag in _UNORDERED_PAIR:
        return (tag, *sorted(args))

    if tag == "ray":
        return (tag, *args)          # 有向,不动

    if tag == "ang":
        # ∠A:B:C ≡ ∠C:B:A —— 顶点固定在中间
        a, b, c = args
        return (tag, min(a, c), b, max(a, c))

    if tag == "dang":
        # ⚠️ **有向角,两端不能交换** —— ∡A:B:C 与 ∡C:B:A 是两个角,和为 360。
        #    与 arc 同类（arc 本来就是顶点取圆心的 dang）,与 ang 相反。
        return (tag, *args)

    if tag == "tri":
        # ⚠️ 顶点顺序【不动】。
        #
        # 三角形作为图形是全对称的(△ABC 与 △BAC 是同一个三角形),
        # 照这个直觉在这里 sorted() 一下 —— 自检立刻炸了:
        #   congtri(A:B:C, D:E:F) 与 congtri(A:B:C, E:D:F) 被判成同一条事实。
        # 前者说 A↔D、B↔E,后者说 A↔E、B↔D,是两件不同的事,而且通常一真一假。
        # 排序发生在 _sym_corr 拿到参数【之前】,对应关系已经没了。
        #
        # 定论:项一级不知道自己在什么上下文里,就不能替上下文做对称性决定。
        # 保守地不动 —— 过度保守只会造成规则检查假失败(看得见),
        # 而抹掉对应关系是把定理放宽(看不见,正是 07 §六 风险① 那种故障)。
        # 真正全对称的上下文只有 area(),在那里显式排序。
        return (tag, *args)

    if tag == "quad":
        # 四边形按环序,对称群是二面体群 D4(8 个:4 旋转 + 4 反射)
        return (tag, *_dihedral4(tuple(args)))

    if tag == "arc":
        # ⚠️⚠️ **定向弧,端点不能排序** —— 与 ray 同类,与 seg / line 相反。
        #
        # 定稿了:model.py 的 `_term`/`_cs_arc` 早已按【逆时针从 A 到 B】求值
        #   （见 model.py:341 的注释"定向后 arc(c,B,C) 与 arc(c,C,B) 是两段弧,
        #   和为 360° —— 歧义变成信息"）,而这里却还在按劣弧排序。
        #   两边不一致的后果是实测出来的:
        #     canon(arc(W,P,Q)) == canon(arc(W,Q,P))  → 同一个原子
        #   于是 arc_complement 的结论 `arc(W,P,Q) + arc(W,Q,P) = 360`
        #   在规则检查的原子空间里塌成 `2X = 360`,`by algebra` 当场把
        #     arc(W,P,Q) = 180        （假）
        #     arc(W,P,Q) = arc(W,Q,P) （假）
        #   都判成 implied。数值验算数值兜住了(s2:fail),所以没有端到端错答,
        #   但规则检查的原子空间是错的 —— 不能靠下游兜。
        #
        # ⟹ 与 area(quad) 那次是同一个 bug 类:**给有向的东西排了序**。
        return (tag, *args)

    if tag == "area":
        # 面积无向,是 tri 唯一真正全对称的上下文 —— 在这里显式排序,而不是在项一级
        inner = args[0]
        if isinstance(inner, tuple) and inner[0] == "tri":
            # 三角形三个顶点的 6 种排列全都给出同一个面积（S3 = D3），排序安全。
            return (tag, (inner[0], *sorted(inner[1:])))
        # ⚠️⚠️ **四边形不能排序** —— 面积只在【环序】的二面体群 D4（8 个）下不变,
        #    不是在 24 种全排列下不变。原先这里把 quad 和 tri 一起 sorted(),
        #    后果是【同样四个点、不同环序】被判成同一条事实:
        #
        #        A(0,0) B(4,0) C(4,3) D(0,3)
        #        area(A:B:C:D) = 12   （凸矩形）
        #        area(A:B:D:C) = 0    （交叉的蝴蝶形）
        #        canon 却给出同一个键 ⟹ 事实池去重会吃掉一条,
        #        规则检查合一可能配到错的那条,探查器的 _key 也把两者当成一个候选。
        #
        #    inner 走到这里时【已经】过了 canon_term 的 quad 分支、做过 D4 归一,
        #    再排一次序正好把那层正确的归一毁掉。原样保留即可。
        return (tag, *args)

    return (tag, *args)


def _dihedral4(pts):
    """四边形顶点环序的规范形:旋转 4 × 反射 2,取字典序最小。"""
    cands = []
    for seq in (pts, pts[::-1]):
        cands += [seq[k:] + seq[:k] for k in range(4)]
    return min(cands)


def as_line(t):
    """把线段强制成直线。

    para / perp 的操作数**本质是直线**,而脚本里常写成线段
    (`para(P-Q, B-C)`)。在这里统一,第四轮 ㉖ 里两步 `para_collinear_transfer`
    就自动消失了 —— 规范化能消掉的,不该变成一条要检查的规则。

    ⚠️ 反过来绝不能做:cong 就是【线段】的关系,把它的操作数升成直线是错的。
    """
    t = canon_term(t)
    if isinstance(t, tuple) and t[0] == "seg":
        return ("line", t[1], t[2])
    return t


# ──────────────────────────────────────────────────────────────
# 二、谓词参数的规范化
# ──────────────────────────────────────────────────────────────

def _key(t):
    """类型安全的排序键。

    ⚠️ 直接 sorted() 会崩：项既可能是【裸名】(命名直线 `l`，str)，
    也可能是【构造式】(`line(B,C)`，tuple)，而 tuple 与 str 不可比。
    `para(l, line(B,C))` 这种混写完全合法 —— 冷启动测试第一次撞到。
    """
    return repr(t)


def _sym_all(*args):
    """全对称:参数任意置换。coll / ncoll / cyclic。"""
    return tuple(sorted(args, key=_key))


def _sym_swap01(*args):
    """前两个参数可交换,其余固定。sameSide(A,B,l)、alternate_interior(∠1,∠2,t)。"""
    a, b, *rest = args
    return (min(a, b), max(a, b), *rest)


def _sym_swap_last2(*args):
    """首个参数固定，末两个参数可交换；用于 GeoCoq 的 Out(P,A,B)。"""
    if len(args) != 3:
        return tuple(args)
    p, a, b = args
    x, y = sorted((a, b), key=_key)
    return (p, x, y)


def _sym_swap_pairs(*args):
    """TS：直线两端和异侧两点分别可交换。"""
    if len(args) != 4:
        return tuple(args)
    a, b, p, q = args
    x, y = sorted((a, b), key=_key)
    u, v = sorted((p, q), key=_key)
    return (x, y, u, v)


def _sym_pair(*args):
    """两个参数可交换。cong / eqangle / para / perp / vertical / same_point。"""
    a, b = args
    return tuple(sorted((a, b), key=_key))


def _sym_none(*args):
    return tuple(args)


def _sym_rotate(*args):
    """轮换群：(A,B,C) ≡ (B,C,A) ≡ (C,A,B)。取字典序最小的那个轮换。

    定向的三点关系【不能】用全对称 —— 交换任意两点会翻转定向。
    与 congtri 同理:顺序承载语义。
    """
    n = len(args)
    return min(tuple(args[(i + k) % n] for i in range(n)) for k in range(n))


def _sym_midp(m, a, b):
    """midp(M,A,B):A 与 B 可交换,M 固定。"""
    return (m, min(a, b), max(a, b))


def _sym_between(a, b, c):
    """between(A,B,C):首尾可交换,中间固定。"""
    return (min(a, c), b, max(a, c))


def _sym_corr(t1, t2):
    """congtri / simtri:**参数顺序承载对应关系**,是本表最容易写错的一条。

    congtri(A:B:C, D:E:F) 的意思是 A↔D、B↔E、C↔F。
    对【两个三角形同时】施加同一个置换 σ ∈ S3,对应关系不变;
    再加上两个三角形整体交换。群阶 = 6 × 2 = 12。

    ⚠️ 04-dsl.md 原先写的是"保序轮换群"(只有 3 个旋转)。那是**窄了**:
       congtri(A:B:C, D:E:F) 与 congtri(B:A:C, E:D:F) 是同一件事,
       但轮换群里没有对换,两者会得到不同的规范形 —— 规则检查就假失败了。
       教材里的全等是【无向】的,不区分定向,所以是整个 S3。
    """
    p1, p2 = t1[1:], t2[1:]
    best = None
    for perm in itertools.permutations(range(3)):
        q1 = tuple(p1[i] for i in perm)
        q2 = tuple(p2[i] for i in perm)
        for x, y in ((q1, q2), (q2, q1)):
            cand = (("tri", *x), ("tri", *y))
            if best is None or cand < best:
                best = cand
    return best


def _sym_quad(*args):
    """四边形顶点按环序,二面体群 D4(4 旋转 + 4 反射,共 8 个)。"""
    return _dihedral4(tuple(args))


def _sym_eqratio(s1, s2, s3, s4):
    """eqratio(s1,s2,s3,s4) 即 |s1|/|s2| = |s3|/|s4|。

    化成乘积形 |s1|·|s4| = |s2|·|s3| 后对称性一目了然:
    两个乘积可交换、每个乘积内两因子可交换。群阶 8。
    """
    p = tuple(sorted([tuple(sorted([s1, s4])), tuple(sorted([s2, s3]))]))
    (a, b), (c, d) = p
    return (a, c, d, b)          # 还原成 s1/s2 = s3/s4 的四元形


# ──────────────────────────────────────────────────────────────
# 三、登记表
# ──────────────────────────────────────────────────────────────


@dataclass(frozen=True)
class QualifierField:
    """一个限定词字段的定义。"""
    field: str                       # 限定词名（如 'mode', 'endpoints'）
    values: tuple[str, ...]          # 合法取值列表（值集）
    default: str                     # 默认值（必须 ∈ values）


#: 限定词偏序：field → [(weaker, stronger), ...]。weaker 可蕴含 stronger（需证据）。
#: 自反 + 传递闭包由 _init_qualifier_order 自动计算。
QUALIFIER_ORDER: dict[str, list[tuple[str, str]]] = {
    "mode": [("general", "strict")],
    "boundary": [("include", "exclude")],
    "endpoints": [("allow", "exclude")],
    "duplicates": [("allow", "exclude")],
    "degenerate": [("allow", "exclude")],
    "order": [("set", "boundary")],
}

_QUALIFIER_TRANSITIVE: dict[str, dict[str, set[str]]] = {}
_QUALIFIER_REVERSE: dict[str, dict[str, set[str]]] = {}


def _init_qualifier_order():
    """预计算偏序的传递闭包与反向图。"""
    _QUALIFIER_TRANSITIVE.clear()
    _QUALIFIER_REVERSE.clear()
    for qfield, edges in QUALIFIER_ORDER.items():
        fwd: dict[str, set[str]] = {}
        rev: dict[str, set[str]] = {}
        for v in {v for e in edges for v in e}:
            fwd[v] = {v}
            rev[v] = {v}
        for w, s in edges:
            fwd.setdefault(w, {w}).add(s)
            rev.setdefault(s, {s}).add(w)
        vs = sorted(fwd)
        for k in vs:
            for i in vs:
                if k not in fwd.get(i, ()):
                    continue
                for j in vs:
                    if j in fwd.get(k, ()):
                        fwd.setdefault(i, {i}).add(j)
                        rev.setdefault(j, {j}).add(i)
        _QUALIFIER_TRANSITIVE[qfield] = fwd
        _QUALIFIER_REVERSE[qfield] = rev


def entails_qualifier(field: str, known: str, required: str) -> bool:
    """已知 known 能否【无条件】推出 required。自反或强→弱才为真。

    ⚠️ 方向不能搞反。登记表的边写成 (weaker, stronger)，而蕴含是
       **强蕴含弱**:`para(mode:strict)` 断言「平行【且不重合】」，
       比 general 说得多，所以 strict ⇒ general 免费，general ⇒ strict
       要证据。走 _QUALIFIER_REVERSE（strong→weak）而不是 TRANSITIVE。

    ⚠️ 这个函数此前返回的正是【反】方向（weak→strong），名字却叫
       entails —— 那时它全仓库零调用，所以没红。Phase 4 要拿它去接
       规则检查匹配，照原样接进去就等于「用 general 证明 strict」，
       正是验收矩阵里明令禁止的那条。
    """
    if field not in _QUALIFIER_REVERSE:
        return known == required
    return required in _QUALIFIER_REVERSE[field].get(known, {known})


def weakenings(field: str, known: str) -> frozenset[str]:
    """known 能无条件推出的全部取值（含自身）。"""
    if field not in _QUALIFIER_REVERSE:
        return frozenset({known})
    return frozenset(_QUALIFIER_REVERSE[field].get(known, {known}))


def upgrade_targets(field: str, known: str) -> frozenset[str]:
    """比 known 严格更强、只能【凭证据】升上去的取值。不含自身。"""
    if field not in _QUALIFIER_TRANSITIVE:
        return frozenset()
    return frozenset(_QUALIFIER_TRANSITIVE[field].get(known, {known})) - {known}


_init_qualifier_order()


@dataclass(frozen=True)
class Pred:
    name: str
    argtypes: tuple                  # 每个参数期望的项 tag,'*' 表不限
    canon: object                    # 参数规范化函数
    source: str                      # diagram = read_diagram_facts 回填；llm = LLM 写
    group: str
    note: str = ""
    coerce: tuple = field(default=())  # 需要 as_line 强转的参数下标
    qualifiers: tuple = field(default=())  # QualifierField 元组


#: source 的取值判准(第四轮 ㊴ 定下的):
#:     该事实是否**只依赖位形**?
#:       是 ⟹ diagram，由 read_diagram_facts 回填，免费且可靠
#:       否 ⟹ llm，必须带依据、要检查
#: 这条判准是机械的,可以逐个谓词过一遍,不需要个案判断。

#: 对称群的**人读描述**。文档从这里取,不再解析 docstring ——
#: 解析注释拿语义是这个项目栽过三次的那类做法。
SYM_DESC = {
    _sym_none:    "无",
    _sym_pair:    "两参数可换",
    _sym_all:     "全对称",
    _sym_swap01:  "前两个可换,其余固定",
    _sym_swap_last2: "首个固定,后两个可换",
    _sym_swap_pairs: "前一对与后一对分别可换",
    _sym_midp:    "后两个可换,首个固定",
    _sym_between: "首尾可换,中间固定",
    _sym_rotate:  "⚠️ 只在【轮换】下不变,交换两点会翻定向",
    _sym_quad:    "环序,二面体群 D4(8 个)",
    _sym_corr:    "⚠️ S3 同时置换 × 两三角形交换(12),**顺序承载对应关系**",
    _sym_eqratio: "化成乘积形后取最小(群阶 8)",
}

PREDICATES = {}


def _reg(*a, **kw):
    p = Pred(*a, **kw)
    PREDICATES[p.name] = p
    return p


# ── 图示·基础(5)──────────────────────────────────────────────
_reg("onLine",   ("pt", "line"), _sym_none,    "diagram", "图示·基础")
_reg("onRay",    ("pt", "line"), _sym_none,    "diagram", "图示·基础",
     "点在具名有向射线的正向上；第二参数运行时必须是 Ray")
_reg("between",  ("pt", "pt", "pt"), _sym_between, "diagram", "图示·基础",
     "首尾可交换,中间固定",
     qualifiers=[QualifierField("endpoints", ("allow", "exclude"), "exclude")])
_reg("sameSide", ("pt", "pt", "line"), _sym_swap01, "diagram", "图示·基础",
     qualifiers=[QualifierField("boundary", ("include", "exclude"), "exclude")])
_reg("out",      ("pt", "pt", "pt"), _sym_swap_last2, "diagram", "GeoCoq·位置基础")
_reg("ts",       ("pt", "pt", "pt", "pt"), _sym_swap_pairs, "diagram", "GeoCoq·位置基础",
     "GeoCoq TS：两点关于直线 AB 严格异侧")
_reg("os",       ("pt", "pt", "pt", "pt"), _sym_swap_pairs, "diagram", "GeoCoq·位置基础",
     "GeoCoq OS：两点关于直线 AB 严格同侧")
_reg("onCircle", ("pt", "circ"), _sym_none,    "diagram", "图示·基础")
_reg("inCircle", ("pt", "circ"), _sym_none,    "diagram", "GeoCoq·位置基础",
     "GeoCoq InCircle：点严格在圆内")
_reg("outCircle", ("pt", "circ"), _sym_none,   "diagram", "GeoCoq·位置基础",
     "定义性位置谓词：既不在圆内，也不在圆上")
_reg("isCentre", ("pt", "circ"), _sym_none,    "diagram", "图示·基础")
# 圆的全等：两圆半径相等。作为独立关系登记，避免把圆全等偷换成
# 一对任意半径线段的 cong；其数值判据由 model.py 统一实现。
_reg("congCircle", ("circ", "circ"), _sym_swap01, "llm", "圆")
# Circle similarity: one circle is the image of the other under a positive
# uniform scale followed by a translation. For proper circles this relation
# holds for every pair; the model checks that both radii are nonzero.
_reg("simCircle", ("circ", "circ"), _sym_swap01, "llm", "圆")
# 外延相等的圆：圆心相同且半径相同；语义对应 GeoCoq EqC，
# 不等同于只比较半径的 congCircle。
_reg("sameCircle", ("circ", "circ"), _sym_swap01, "llm", "圆")
_reg("circumcircleOf", ("circ", "pt", "pt", "pt"), _sym_none, "llm", "圆")
_reg("isCircumcenter", ("pt", "pt", "pt", "pt"), _sym_none, "llm", "圆")
# 切线。⚠️ 带【切点】参数 —— 这是它与其它位置谓词的区别，也是它存在的理由:
# 写成 perp(P-T, O-T)（切线垂直于半径）能表达同一件事，但那样
#   ① 读起来不像教材（教材说"PT 切圆于 T"，不说"PT 垂直于 OT"）
#   ② 丢掉了【切点唯一】这个信息 —— 而弦切角、切线长这些定理都要用它
# 构造表里的 tangent_from 是【作出】切线，与"已知某线是切线"是两件事:
# 前者是构造，后者是性质。两边都要有。
_reg("tangent",  ("line", "circ", "pt"), _sym_none, "diagram", "图示·基础")
# 垂直平分线 / 角平分线。⚠️ 与 tangent 同一个形态:【构造有，谓词没有】——
# 构造表里 perp_bisector / angle_bisector 是【作出】那条线，
# 而"已知某条线是 AB 的垂直平分线"一直没有写法，于是关于它的定理无从陈述。
#
# ⚠️ 更要紧的是:perp_bisector 的 entails 原先只发 perp(l, A-B) ——
#    **只有定义的一半**。垂直于 AB 的直线有无穷多条,过中点的才是垂直平分线。
#    这个缺口不会让任何检查变红（发出的事实是真的，只是弱），
#    但靠它的脚本拿到的保证比构造实际给的少。
#    isPerpBisector 一次带全两半，entails 改发它。
_reg("isPerpBisector",  ("line", "pt", "pt"), _sym_midp, "diagram", "图示·基础",
     "l 是线段 AB 的垂直平分线：垂直【且】过中点。A、B 可交换")
_reg("isAngleBisector", ("line", "ang"), _sym_none, "diagram", "图示·基础",
     "l 是 ∠A:B:C 的内角平分线：过顶点 B，且与两臂夹角相等")
# 逆时针序。它是定向弧的必需前提 ——
# `arc(c,B,C) = 2∠B:A:C` 只在 A、B、C 逆时针序时成立。
# ⚠️ 只在轮换下不变（三角形定向），交换任意两点会翻号，所以不是全对称。
_reg("ccw",      ("pt", "pt", "pt"), _sym_rotate, "diagram", "图示·基础")

# ── 图示·复合(5)──────────────────────────────────────────────
# 都是纯位形事实:两角是不是内错角只取决于点线相对位置,与度量无关。
# 所以一律标 source=diagram（由 read_diagram_facts 回填）。
_reg("alternate_interior",  ("ang", "ang", "line"), _sym_swap01, "diagram", "图示·复合")
_reg("corresponding",       ("ang", "ang", "line"), _sym_swap01, "diagram", "图示·复合")
_reg("same_side_interior",  ("ang", "ang", "line"), _sym_swap01, "diagram", "图示·复合")
# ⚠️ "vertical" 已退役（GitLab #68/#69）。它用两个角对象表达对顶角，
#    而角内部两端对称（∠C:P:D ≡ ∠D:P:C），判据只能写成"两种配对"的
#    析取（opp(A,C)∧opp(B,D) 或 opp(A,D)∧opp(B,C)），没法靠改写角的
#    写法钉死是哪一种，导致 vertical_angle_equal 的证明永远只能覆盖
#    一半配对。改法参照 GeoCoq 对 Euclid I.15 的形式化
#    （Ch11_angles.v::l11_14）：不用复合谓词，直接用 between + ncoll
#    把"谁对着谁"写进前提。全库排查确认改完后无残留引用才删的。
_reg("adjacent_supplementary", ("ang", "ang"), _sym_pair, "diagram", "图示·复合")

# ── 图示·相对角的位置(2)──────────────────────────────────────
_reg("interior", ("pt", "ang"), _sym_none, "diagram", "图示·位置",
     "Theorem_1.3.6 的分类条件就是它 —— 分类条件与位置事实不是两类东西")
_reg("exterior", ("pt", "ang"), _sym_none, "diagram", "图示·位置",
     qualifiers=[QualifierField("boundary", ("include", "exclude"), "exclude")])

# ── 度量(3)────────────────────────────────────────────────────
_reg("cong",    ("seg", "seg"), _sym_pair, "llm", "度量")
_reg("eqangle", ("ang", "ang"), _sym_pair, "llm", "度量")
_reg("eqratio", ("seg",) * 4, _sym_eqratio, "llm", "度量",
     "化成乘积形 |s1||s4| = |s2||s3| 后取最小")

# ── 序(2)—— 无对称,但 lt/le 要归一掉 ──────────────────────────
_reg("gt", ("*", "*"), _sym_none, "llm", "序", "lt(a,b) 入池即改写成 gt(b,a)")
_reg("ge", ("*", "*"), _sym_none, "llm", "序", "le(a,b) 入池即改写成 ge(b,a)")

# ── 位置(6)────────────────────────────────────────────────────
_reg("coll",   ("pt",) * 3, _sym_all, "diagram", "位置",
     qualifiers=[QualifierField("duplicates", ("allow", "exclude"), "allow")])
_reg("ncoll",  ("pt",) * 3, _sym_all, "llm", "位置",
     "非退化前提。ncoll 成立即三边长非零 —— 第四轮 ㊱:非零条件由它自动派生,不逐条手写")
_reg("para",   ("line", "line"), _sym_pair, "llm", "位置", coerce=(0, 1),
     qualifiers=[QualifierField("mode", ("general", "strict"), "general")])
_reg("perp",   ("line", "line"), _sym_pair, "llm", "位置", coerce=(0, 1))
_reg("cyclic", ("pt",) * 4, _sym_all, "llm", "位置", "四点共圆,全对称",
     qualifiers=[QualifierField("order", ("set", "boundary"), "set")])
_reg("midp",   ("pt", "pt", "pt"), _sym_midp, "llm", "位置",
     qualifiers=[QualifierField("degenerate", ("allow", "exclude"), "allow")])

# ── 图形(2)—— 参数顺序承载对应关系 ────────────────────────────
_reg("congtri", ("tri", "tri"), _sym_corr, "llm", "图形",
     "⚠️ S3 同时置换 × 两三角形交换 = 12,不是轮换群")
_reg("simtri",  ("tri", "tri"), _sym_corr, "llm", "图形", "同上")

# ── 四边形(3)—— 第四轮 ㉕ 新增 ────────────────────────────────
_reg("parallelogram", ("pt",) * 4, _sym_quad, "llm", "四边形",
     "顶点按环序,D4 群(8 个)。写成 parallelogram(A,B,D,C) 是另一件事,而且通常是假的")
_reg("rhombus",       ("pt",) * 4, _sym_quad, "llm", "四边形",
     "定义性复合谓词：平行四边形且一组邻边全等")
_reg("rectangle",     ("pt",) * 4, _sym_quad, "llm", "四边形",
     "定义性复合谓词：平行四边形且一组邻边垂直")
_reg("square",        ("pt",) * 4, _sym_quad, "llm", "四边形")
# Leonard 1.1 把四边形分成 convex / simple / nonsimple 三类（只给了图）。
# 形式化:顶点按环序 ABCD，边是 AB、BC、CD、DA。D4 群同 parallelogram。
_reg("convex_quad",   ("pt",) * 4, _sym_quad, "llm", "四边形",
     "凸四边形:四个顶点处同向转弯（四个定向同号且非零）")
_reg("simple_quad",   ("pt",) * 4, _sym_quad, "llm", "四边形",
     "简单四边形:任三顶点不共线，且两组对边都不相交（不自交）")
# Larson 的梯形约定:顶点按环序 ABCD，BC 与 AD 是底，且恰有这一组
# 对边平行。凸性也纳入谓词，避免把凹的“一组平行边四边形”误叫梯形。
_reg("trapezoid",     ("pt",) * 4, _sym_quad, "llm", "四边形",
     "凸四边形，BC ∥ AD 且 AB 不平行 CD（恰有一组对边平行）")

# ── 同一(1)────────────────────────────────────────────────────
_reg("same_point", ("pt", "pt"), _sym_pair, "llm", "同一")

# ── 变换(1)────────────────────────────────────────────────────
# P' 是 P 关于直线 m 的镜像。反射本身由 reflect_over_line 构造，
# 该谓词把构造结果提升为可引用的几何事实。
_reg("reflection", ("pt", "pt", "line"), _sym_none, "llm", "变换",
     "第二点是第一点关于直线的反射像")
_reg("pointImage", ("pt", "transform", "pt"), _sym_none, "llm", "变换",
     "首个点是末个点在第二个具名仿射变换下的像")
_reg("circleImage", ("circ", "transform", "circ"), _sym_none, "llm", "变换",
     "首圆是末圆在第二个具名相似变换下的像")
_reg("lineImage", ("line", "transform", "line"), _sym_none, "llm", "变换",
     "首直线是末直线在第二个具名仿射变换下的像")
_reg("radiusHomothety", ("transform", "pt", "pt", "pt"), _sym_none,
     "llm", "变换", "正位似以首点为中心，并以末两点距离之比为比例")
_reg("orientationPreserving", ("transform",), _sym_none, "llm", "变换",
     "变换的线性部分行列式为正，保持平面定向")
_reg("orientationReversing", ("transform",), _sym_none, "llm", "变换",
     "变换的线性部分行列式为负，翻转平面定向")
_reg("compositionOf", ("transform", "transform", "transform"), _sym_none,
     "llm", "变换", "首个变换等于后两变换按第二个先作用的复合")
_reg("inverseOf", ("transform", "transform"), _sym_none, "llm", "变换",
     "首个变换是第二个变换的逆")
_reg("isometry", ("transform",), _sym_none, "llm", "变换",
     "变换保持所有点间距离")
_reg("reflectionTransform", ("transform", "line"), _sym_none, "llm", "变换",
     "首个变换等于关于第二条直线的反射")
_reg("translationTransform", ("transform",), _sym_none, "llm", "变换",
     "变换的线性部分是恒等映射，即为平移")
_reg("rotationAbout", ("transform", "pt"), _sym_none, "llm", "变换",
     "变换是固定第二点的保定向等距映射，即绕该点旋转")


#: 入池即改写成表内谓词的别名。方向:lt(a,b) → gt(b,a)。
ALIASES = {
    "lt": ("gt", (1, 0)),
    "le": ("ge", (1, 0)),
}


# ──────────────────────────────────────────────────────────────
# 四、对外接口
# ──────────────────────────────────────────────────────────────

def canon_fact(name, args, sort=True, *, qualifiers=None):
    """Validated complete fact identity; all callers receive a FactKey."""
    from lib.dsl.proposition import Atom
    return canon_fact_key(Atom(name, tuple(args), tuple((qualifiers or {}).items())), sort=sort)


def by_source(source):
    return sorted(n for n, p in PREDICATES.items() if p.source == source)


def validate_qualifiers(pred: str, qualifiers: dict) -> "tuple[tuple[str, str], ...]":
    """校验并补默认值，返回排序后的限定词元组。未知键/值报错。"""
    p = PREDICATES.get(pred)
    if p is None:
        raise KeyError(f"未登记的谓词 {pred!r}")
    qf_by_name = {q.field: q for q in p.qualifiers}
    for k in qualifiers:
        if k not in qf_by_name:
            raise KeyError(
                f"谓词 {pred!r} 不支持限定词 {k!r}；"
                f"支持的限定词：{sorted(qf_by_name) or ['无']}")
    result = {}
    for qf in p.qualifiers:
        if qf.field in qualifiers:
            v = qualifiers[qf.field]
            if v not in qf.values:
                raise ValueError(
                    f"谓词 {pred!r} 的限定词 {qf.field!r} "
                    f"取值 {v!r}，合法值：{list(qf.values)}")
            result[qf.field] = v
        else:
            result[qf.field] = qf.default
    return tuple(sorted(result.items()))


def canon_fact_key(atom, sort=True):
    """把一条事实（Atom 或旧式 dict）规范化为 FactKey。

    这是 canon_fact 的升级版，返回含限定词的完整键。
    sort=False 用于【模式】—— 参数不排序，保留位置信息给规则检查绑定。
    """
    from lib.dsl.proposition import FactKey, content
    atom = content(atom)
    name = atom.pred
    args = list(atom.args)
    qualifiers = dict(atom.qualifiers)
    if len(qualifiers) != len(atom.qualifiers):
        raise ValueError("限定词不能重复")

    if name in ALIASES:
        name, order = ALIASES[name]
        args = [args[i] for i in order]

    if name == "onLine" and len(args) == 2:
        ln = canon_term(args[1])
        if isinstance(ln, tuple) and ln[0] == "line":
            name, args = "coll", [ln[1], ln[2], args[0]]

    p = PREDICATES.get(name)
    if p is None:
        raise KeyError(f"未登记的谓词 {name!r}；已登记 {len(PREDICATES)} 个")

    args = [canon_term(a) for a in args]
    for i in p.coerce:
        args[i] = as_line(args[i])

    # ⚠️ 先校验限定词，再按限定词选对称轨道 —— 否则 cyclic 的 order=boundary
    #    会被 `_sym_all` 当全排列 S4 归一，环序信息永久丢失。
    qs = validate_qualifiers(name, qualifiers)

    if sort:
        args = _canon_by_orbit(name, args, qs)
        if not isinstance(args, tuple):
            args = (args,)
    args = tuple(args)

    return FactKey(name, args, qs)


def _canon_by_orbit(name, args, qs):
    """按谓词 + 限定词选对称轨道规范化参数。

    大多数谓词沿用登记表里的 canon；但限定词会改变对称群的谓词，
    必须在这里分轨 —— 典型是 cyclic：
        order=set      → 共圆集合，全对称 S4（`_sym_all`）
        order=boundary → 四点按环序排列，二面体群 D4（`_sym_quad`）
    """
    p = PREDICATES[name]
    if name == "cyclic":
        order = dict(qs).get("order", "set")
        if order == "boundary":
            return _sym_quad(*args)
        if order == "set":
            return _sym_all(*args)
    return p.canon(*args)


# ──────────────────────────────────────────────────────────────
# 五、自检 —— 例子全部取自 bench/textbook/ 的真实脚本
# ──────────────────────────────────────────────────────────────

def _selftest():
    def eq(a, b):
        return canon_fact(*a) == canon_fact(*b)

    def S(x, y):
        return ("seg", x, y)
    def A(x, y, z):
        return ("ang", x, y, z)
    def T(x, y, z):
        return ("tri", x, y, z)

    # ⚠️ 数字字面量是**叶子**，不能再递归。`∠C:A:B > 0` 解析成
    #    gt(['ang',...], ['num', 0])，canon 递归到 0 上就 `0[0]` 崩，
    #    而报错信息说的是"gt 的参数不对"，完全看不出是 canon 的锅。
    #    此前没暴露:现有脚本写非零一律用 `≠ 0`，那走 not+eq 节点，
    #    根本不经过谓词的 canon。只要有人第一次写 `x > 0` 就炸。
    assert canon_term(["num", 0]) == ("num", 0)
    assert canon_term(canon_term(["num", 0])) == canon_term(["num", 0])
    assert eq(("gt", [A("C", "A", "B"), ["num", 0]]),
              ("gt", [A("B", "A", "C"), ["num", 0]]))

    # 线段两端可换、两参数可换（Theorem_1.2.6 g1）
    assert eq(("cong", [S("A", "B"), S("A", "C")]),
              ("cong", [S("C", "A"), S("B", "A")]))

    # ∠A:B:C ≡ ∠C:B:A（Theorem_1.2.6 s4）
    assert eq(("eqangle", [A("A", "B", "C"), A("A", "C", "B")]),
              ("eqangle", [A("B", "C", "A"), A("C", "B", "A")]))

    # congtri：同时对换前两个顶点，是同一件事 —— 轮换群做不到这条
    assert eq(("congtri", [T("A", "B", "C"), T("D", "E", "F")]),
              ("congtri", [T("B", "A", "C"), T("E", "D", "F")]))
    # 两三角形整体交换
    assert eq(("congtri", [T("A", "B", "C"), T("D", "E", "F")]),
              ("congtri", [T("D", "E", "F"), T("A", "B", "C")]))
    # ⚠️ 但错误的对应关系必须【判不等】，否则规范化就把定理放宽了
    assert not eq(("congtri", [T("A", "B", "C"), T("D", "E", "F")]),
                  ("congtri", [T("A", "B", "C"), T("E", "D", "F")]))

    # para 的线段操作数升成直线（Theorem_2.4.2 s6/s10 的两步由此消失）
    assert eq(("para", [S("P", "Q"), S("B", "C")]),
              ("para", [("line", "C", "B"), ("line", "Q", "P")]))
    # 但 cong 绝不升 —— 线段与直线是两回事
    assert canon_fact("cong", [S("A", "B"), S("C", "D")]).args[0][0] == "seg"

    # lt 归一成 gt（Theorem_1.4.2 case c2 用了 lt，而谓词表里只有 gt）
    assert canon_fact("lt", [S("B", "C"), S("E", "F")]) == \
           canon_fact("gt", [S("E", "F"), S("B", "C")])

    # 四边形环序：D4 内等价，跨环序不等价（Theorem_2.4.2 s1/s7）
    assert eq(("parallelogram", ["A", "T", "C", "P"]),
              ("parallelogram", ["P", "C", "T", "A"]))
    assert not eq(("parallelogram", ["A", "T", "C", "P"]),
                  ("parallelogram", ["A", "T", "P", "C"]))

    # midp 的后两个可换（Theorem_1.5.1 b3）
    assert eq(("midp", ["M", "A", "B"]), ("midp", ["M", "B", "A"]))

    # between 首尾可换、中间固定
    assert eq(("between", ["A", "D", "B"]), ("between", ["B", "D", "A"]))
    assert not eq(("between", ["A", "D", "B"]), ("between", ["D", "A", "B"]))

    # eqratio 的乘积形（Theorem_3.4.1 s7）：a/c = d/b ⟺ a/d = c/b
    assert eq(("eqratio", [S("B", "C"), S("A", "B"), S("D", "B"), S("B", "C")]),
              ("eqratio", [S("C", "B"), S("D", "B"), S("A", "B"), S("C", "B")]))

    # 模式不排序:变量名的字典序没有意义，排了会毁掉位置
    assert canon_fact("coll", ["X", "F", "Y"], sort=False).args == ("X", "F", "Y")
    assert canon_fact("coll", ["X", "F", "Y"]).args == ("F", "X", "Y")
    # 但别名与强转照做
    assert canon_fact("perp", [("seg", "P", "F"), ("seg", "X", "Y")],
                      sort=False).args[0][0] == "line"

    # onLine 归一到 coll（仅当直线是由两点给出的）
    assert canon_fact("onLine", ["P", ("line", "A", "B")]) == \
           canon_fact("coll", ["A", "B", "P"])
    assert canon_fact("onLine", ["P", ("ref", "l")]).pred == "onLine"   # 命名直线不化简

    # ("ref","A") 拍平，且 line(ref A, ref B) 与 line(A,B) 必须同形
    assert canon_term(("ref", "A")) == "A"
    assert canon_term(("line", ("ref", "B"), ("ref", "A"))) == ("line", "A", "B")
    assert canon_fact("perp", [("seg", "D", "C"),
                               ("line", ("ref", "A"), ("ref", "B"))]) == \
           canon_fact("perp", [("seg", "C", "D"), ("seg", "A", "B")])

    # area:三角形全对称,四边形【只】在环序的 D4 下对称
    def _ar(*p):
        return canon_term(("area", ("tri" if len(p) == 3 else "quad", *p)))
    assert _ar("A", "B", "C") == _ar("C", "A", "B") == _ar("B", "A", "C")
    # D4 的 8 种写法（4 旋转 + 4 反射）必须归一到一起
    for p in [("B", "C", "D", "A"), ("C", "D", "A", "B"), ("D", "A", "B", "C"),
              ("D", "C", "B", "A"), ("A", "D", "C", "B")]:
        assert _ar(*p) == _ar("A", "B", "C", "D"), p
    # ⚠️ 而【换了环序】的四个点是另一个四边形,绝不能归一到一起 ——
    #    A(0,0) B(4,0) C(4,3) D(0,3):ABCD 面积 12,ABDC（交叉）面积 0。
    assert _ar("A", "B", "D", "C") != _ar("A", "B", "C", "D")

    # ⚠️ arc 是【定向】的（逆时针 P→Q）,两个端点绝不能排序。
    #    归一到一起的后果实测过:arc_complement 的 `arc(P,Q)+arc(Q,P)=360`
    #    在规则检查原子空间里塌成 `2X=360`,`by algebra` 会把 arc(P,Q)=180
    #    这种假命题判成 implied（数值验算兜住了,但规则检查不该错）。
    assert canon_term(("arc", "W", "P", "Q")) != canon_term(("arc", "W", "Q", "P"))
    # 有向角同理;而无向角 ∠A:B:C ≡ ∠C:B:A 必须仍然归一到一起
    assert canon_term(("dang", "A", "B", "C")) != canon_term(("dang", "C", "B", "A"))
    assert canon_term(("ang", "A", "B", "C")) == canon_term(("ang", "C", "B", "A"))

    # 幂等
    for f in [("cong", [S("A", "B"), S("C", "D")]),
              ("congtri", [T("A", "B", "C"), T("D", "E", "F")]),
              ("parallelogram", ["A", "T", "C", "P"])]:
        key = canon_fact(*f)
        assert canon_fact_key(key.to_atom()) == key, f

    # 闭集
    try:
        canon_fact("perpendicular", [])
        raise AssertionError("未登记的谓词必须抛错")
    except KeyError:
        pass

    # 每个谓词的对称群都要有人读描述，否则文档生成会掉字段
    for q in PREDICATES.values():
        assert q.canon in SYM_DESC, q.name

    print(f"✅ {len(PREDICATES)} 个谓词已登记，自检全过")
    print(f"   read_diagram_facts 回填 {len(by_source('diagram'))} 个："
          f"{', '.join(by_source('diagram'))}")
    print(f"   LLM 写 {len(by_source('llm'))} 个：{', '.join(by_source('llm'))}")


if __name__ == "__main__":
    _selftest()
