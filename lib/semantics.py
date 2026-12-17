#!/usr/bin/env python3
"""**记号等价的单一入口** —— 「两个写法是不是同一个对象」只在这里定义一次。

    python lib/semantics.py        # 自检（等价关系 + 调用点登记表）

── 为什么要有这个文件 ──────────────────────────────────────

`canon`（`lib/dsl/predicates.py`）管的是**纯记号**的等价:`∠A:B:C ≡ ∠C:B:A`、
`seg` 无序、`quad` 走 D4。它不需要知道任何事实，查表就能算。

但还有一层等价**必须看事实才成立**:

    ∠C:A:H 与 ∠C:A:B 是同一个角        ← 要先知道 between(A, H, B)
    line(M,B) 与 line(B,D) 是同一条线   ← 要先知道 coll(M, B, D)

这一层此前散在 `lib/facts.py` 的 ②c/②d/②e 里，而且**只作用在事实池上**。
于是"两个写法是不是同一个对象"这个判断，在检查链上有五个调用点、
各走各的 —— 每次都是被一条具体的证明卡出来才发现补了一处，
而**永远不知道还有几处没补**（见 GitLab #7 的追加部分）:

    规则检查填前提          ✅ 早就有（自动事实并进候选）
    规则检查对结论          ❌ 纯字面     ← 卡住 Euclid I.26 的 SAA 支
    数值验算矛盾图的键      ❌ 不走 canon ← 同上，症状是"情形永远 unresolved"
    规则检查自动事实的时机  ❌ 只算一次   ← 看不见步骤结论
    探查器 / probe     ❌ 起始池不含自动事实（12 条抽样里 11 条有缺口）

⟹ 这里把这层等价抽成**一个对象**，五个调用点全部接上。
  谁要判"同不同"就问它，不要在各处再写一遍。

── 它保证什么、不保证什么 ──────────────────────────────────

**同射线**:`between(X, M, Y)` ⟹ 从 X 看，M 与 Y 在同一条射线上;
从 Y 看，M 与 X 在同一条射线上。角只由两条射线决定 ⟹ 端点槽位可换。

⚠️ **顶点在 M 时不成立** —— 射线 MX 与 MY 是**反向**的，∠X:M:C ≠ ∠Y:M:C。
⚠️ **线段不能换** —— `cong(M-B, X-Y)` 里的 M-B 是**长度**，|M-B| ≠ |B-D|。
   角只由射线决定，线段却还带着长度。所以只有 `perp` / `para` 这类
   参数代表【方向】的谓词能做直线替换（`DIRECTION_ONLY`）。
⚠️ **arc / dang 不换** —— arc 的端点必须在圆上，换成射线上另一点就出圈了;
   dang 保守起见一并不动（要动得先想清楚有向角的定向）。

⚠️ 等价类是**传递闭包**，这一点比原先 `lib/facts.py` 的两两配对强:
   `between(B,H,A)` + `between(B,K,H)` ⟹ 从 B 看 {H, A, K} 全在一条射线上，
   而原先只有 (H,A) 与 (K,H) 两对，K 与 A 接不上。

── 五个调用点 ──────────────────────────────────────────────

见下面的 `CALL_SITES`。自检会验它们**真的存在**（函数还在、文件确实
import 了本模块）—— 表过期就红。这是"能列出所有走归一的调用点"
这条验收的机器部分;新增第六个比较点而不登记，仍然只能靠 review 抓。
"""
import sys
from pathlib import Path

if __name__ == "__main__":                       # 允许 `python lib/semantics.py`
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from collections.abc import Mapping

from lib.dsl import predicates as P
from lib.dsl.proposition import Atom as AtomT
from lib.dsl.proposition import record as _record

#: 参数代表【方向】而不是【那一段】的谓词。**只有这些能做直线替换。**
#: 这张表原先在 `lib/facts.py` 里（②e 的 `_DIRECTION_ONLY`），跟着搬过来 ——
#: 它是这层等价的一部分，不该留在调用方。
#:
#: ⚠️ `corresponding`/`alternate_interior`/`same_side_interior`/`sameSide`
#:    的截线参数同样只是"哪条线"，不带长度——跟 perp/para 同一种用法，
#:    之前漏收不是故意排除，是这张表当初只按 perp/para 两个真实撞到的
#:    案例开的口，没有人回头把其余"纯方向"谓词也过一遍。
#:    `interior`/`exterior`/`tangent`/`isPerpBisector`/`isAngleBisector`
#:    暂不收:前两个的"线"参数其实是【角】不是截线，后三者虽然也是纯位置
#:    引用，但没有实测撞到过"具名直线对不上"的报告，先不跟着扩，
#:    避免为了"顺手"引入没有回归覆盖的改动。
DIRECTION_ONLY = {"perp", "para",
                  "corresponding", "alternate_interior", "same_side_interior",
                  "sameSide"}

#: 【走本模块的调用点】。自检验它们还在（见模块头 §五个调用点）。
#: 格式:登记名 → (文件, 该文件里必须出现的符号)
CALL_SITES = {
    "L2 填前提（自动事实并进候选）": ("lib/facts.py", "rewrites("),
    "L2 对结论（依据产出 ≟ 本步结论）": ("lib/lean_export/frontend/unify.py", "sameness("),
    "L1 矛盾图的键（序关系图的顶点）": ("lib/checker/l1.py", "sameness("),
    "L2 自动事实的刷新时机（随步骤累积）": ("lib/lean_export/frontend/unify.py", "derived_facts("),
    "探查器 / probe_steps（去重键与目标比对）": ("lib/prober.py", "sameness("),
}


def _flat(facts):
    """把事实池（dict 或 list，可能含 `and` 节点）摊平成节点列表。"""
    if isinstance(facts, Mapping):
        facts = list(facts.values())
    out = []
    for f in facts or ():
        if not isinstance(f, Mapping):
            continue
        if f.get("kind") == "and":
            out += _flat(f.get("parts") or [])
        else:
            out.append(f)
    return out


def _pts(args, n=3):
    """参数里的点名。个数不对返回 None —— 只处理三点形态。"""
    a = [x for x in args if isinstance(x, str)]
    return a if len(a) == n else None


def _pt_name(x):
    """点名。`ncoll` 之类的参数是 `("ref","A")`，别处是裸字符串。"""
    if isinstance(x, str):
        return x
    if isinstance(x, (list, tuple)) and len(x) == 2 and x[0] == "ref":
        return x[1] if isinstance(x[1], str) else None
    return None


def _seg_endpoints(t):
    """`line` / `seg` 的两个端点名。取不到（命名直线等）返回 None。"""
    if not (isinstance(t, (list, tuple)) and len(t) == 3
            and t[0] in ("line", "seg")):
        return None
    a, b = t[1], t[2]
    return (a, b) if isinstance(a, str) and isinstance(b, str) else None


def _is_len_gt_zero(t, rhs):
    """`t` 是 `|X-Y|`、`rhs` 是数 0 ⟹ 返回那两个端点，否则 None。"""
    if not (isinstance(t, (list, tuple)) and len(t) == 2 and t[0] == "len"):
        return None
    if not (isinstance(rhs, (list, tuple)) and len(rhs) == 2 and rhs[0] == "num"
            and rhs[1] == 0):
        return None
    return _seg_endpoints(t[1])


def distinct_pairs(facts):
    """【已有证据】说明是两个不同点的点对。

    四个来源，每个都对得上 model.py 的实例判据:
      * `ncoll(X,Y,Z)` —— 三点共线才为假;两点重合必然共线 ⟹ 三点两两不同。
      * `between(endpoints:exclude)` —— 判据 `dot(Y-X, Z-Y) > 0` 严格。
      * `|X-Y| > 0` / `¬(|X-Y| = 0)` —— 直接就是相异。
      * `perp` / `para` 里的两点式直线 —— 两点重合时直线无定义。

    ⚠️ 住在本模块（而不是 `lib/facts.py`）是因为 `Sameness` 自己要用它 ——
       「具名直线的两个锚点是不是同一个点」正是这一层等价的前置条件，
       而 semantics 是下层，不能反过来 import facts。facts 那边的
       `_distinct_pairs` 转调这里，仍然只有这一份定义。
    """
    out = set()

    def pair_all(names):
        for i, u in enumerate(names):
            for v in names[i + 1:]:
                out.add(frozenset((u, v)))

    for g in _flat(facts):
        kind, pred = g.get("kind"), g.get("pred")
        if kind == "not" and (g.get("inner") or {}).get("kind") == "eq":
            inner = g["inner"]
            e = _is_len_gt_zero(inner.get("lhs"), inner.get("rhs"))
            if e:
                out.add(frozenset(e))
            continue
        if kind != "pred":
            continue
        if pred in ("ncoll", "between"):
            if pred == "between" and dict(g.get("qualifiers") or {}).get(
                    "endpoints", "exclude") != "exclude":
                continue
            names = [x for x in (_pt_name(a) for a in (g.get("args") or [])) if x]
            if len(names) == 3:
                pair_all(names)
        elif pred == "gt":
            args = g.get("args") or []
            if len(args) == 2:
                e = _is_len_gt_zero(args[0], args[1])
                if e:
                    out.add(frozenset(e))
        elif pred in ("perp", "para"):
            # 两点式直线出现在【成立的】perp / para 里 ⟹ 两个定义点相异:
            # model.py 的直线构造在两点重合时抛 Degenerate（"直线的两个定义点
            # 重合"），事实求值是 UNDEFINED 而不是 TRUE。
            for a in g.get("args") or []:
                if isinstance(a, (list, tuple)) and len(a) == 3 and a[0] in ("line", "seg"):
                    e = [_pt_name(x) for x in a[1:]]
                    if all(e) and e[0] != e[1]:
                        out.add(frozenset(e))
    return {p for p in out if len(p) == 2}


class Sameness:
    """由一组事实定出的记号等价。**无状态可变性**:建完就只读。

    ⚠️ 事实池会随步骤增长（`coll` 可能是某一步的结论），所以调用方该在
       池变了之后重建 —— 建一次是 O(事实数)，比一次 `derived_facts` 便宜得多。
    """

    def __init__(self, facts=(), lines=None):
        #: 命名直线 → 定义它的两点。`line AB : line(A, B)` 这种由构造直接给;
        #: `line l : parallel_through(...)` 这种没有现成的两点，靠下面
        #: `_lines_from_anchors` 用 `onLine` 事实凑（要相异性证据）。
        self._lines = dict(lines or {})
        self._parent = {}            # 并查集:(顶点, 点) → (顶点, 代表点)
        self._at = {}                # 顶点 → 该顶点下出现过的点
        # ⚠️ 成员表要**单独记**，不能拿并查集的键当成员 —— `_union` 只写
        #    被合并掉的那个根，从没当过根的点在 `_parent` 里根本不出现，
        #    于是 `ray_class` 只捞得到一半（自检 ④ 实得 {'A'}，该是 {A,H,K}）。
        self._groups = []            # 共线组，每组是一串在同一条直线上的点
        flat = _flat(facts)
        for g in flat:
            if g.get("kind") != "pred":
                continue
            pred, args = g.get("pred"), g.get("args") or []
            if pred == "between" and g.get("qualifiers", {}).get("endpoints", "exclude") == "exclude":
                a = _pts(args)
                if a:
                    x, m, y = a
                    self._union(x, m, y)     # 从 x 看:m 与 y 同射线
                    self._union(y, m, x)     # 从 y 看:m 与 x 同射线
                    self._add_line(a)
            elif pred == "coll":
                a = _pts(args)
                if a:
                    self._add_line(a)
        self._lines_from_anchors(flat)

    def _lines_from_anchors(self, flat):
        """具名直线 → 两点式:`onLine` 的锚点凑够两个【已知相异】的就认。

        `line l : parallel_through(C, L)` 这类构造定不出两点，但它的
        entails 会发 `onLine(C, l)`，再在 l 上取一个点又发 `onLine(E, l)`
        —— 两个锚点就把 l 钉成了 `line(C, E)`。没有这一步，`para(L, l)`
        这条**构造自己给出的**事实与证明里写的 `para(line(A,D), line(C,E))`
        在检查器眼里是两条无关的事实，作者只能另补一条显式事实去对齐。

        ⚠️ **相异性不能省。** 两个名字在退化实例上可能是同一个点，那时
           它们定不出直线。证据只认 `distinct_pairs` 那三种，与 ②j
           非退化转移同源 —— 不拿"名字不一样"当相异。

        ⚠️ 显式给的两点定义（`line_names`，即 `line AB : line(A,B)`）优先:
           那是构造直接说的，不需要再推。
        """
        anchors = {}
        for g in flat:
            if g.get("kind") != "pred" or g.get("pred") != "onLine":
                continue
            args = g.get("args") or []
            if len(args) != 2 or not isinstance(args[1], str):
                continue          # 内联 line(A,B) 本来就是两点式，不用认
            p = _pt_name(args[0])
            if p is not None:
                anchors.setdefault(args[1], set()).add(p)
        anchors = {k: v for k, v in anchors.items()
                   if k not in self._lines and len(v) > 1}
        if not anchors:
            return
        distinct = distinct_pairs(flat)
        for ln, pts in sorted(anchors.items()):
            # 代表对取字典序最小的那一对 ⟹ 与 `_union` / `line_pair` 同样确定性。
            pair = next(((a, b) for i, a in enumerate(sorted(pts))
                         for b in sorted(pts)[i + 1:]
                         if frozenset((a, b)) in distinct), None)
            if not pair:
                continue
            self._lines[ln] = pair
            # 锚点全在同一条线上 —— 这是真信息，共线组也该知道
            # （第三个锚点因此能与两点式那条线并成一组）。
            self._add_line(sorted(pts))

    # ── 并查集（每个顶点一张） ────────────────────────────────
    def _find(self, k):
        p = self._parent
        while p.get(k, k) != k:
            p[k] = p.get(p[k], p[k])         # 路径压缩
            k = p[k]
        return k

    def _union(self, v, a, b):
        self._at.setdefault(v, set()).update((a, b))
        ra, rb = self._find((v, a)), self._find((v, b))
        if ra == rb:
            return
        lo, hi = sorted((ra, rb))            # 代表取字典序小的 ⟹ 确定性
        self._parent[hi] = lo

    def _add_line(self, pts):
        """共线组的传递闭包。两条不同的直线至多共一个点 ⟹
        共两个点就是同一条线，合并。

        ⚠️ 要**反复合并到不动点**:新来的一组可能同时桥接已有的两组
           （原先 `lib/facts.py` 只并进第一个命中的组，桥接就漏了）。"""
        cur = set(pts)
        rest = []
        for grp in self._groups:
            if len(grp & cur) >= 2:
                cur |= grp
            else:
                rest.append(grp)
        rest.append(cur)
        self._groups = rest

    # ── 查询 ──────────────────────────────────────────────────
    def ray_rep(self, v, x):
        """从 v 看，x 所在射线的代表点。没有信息就是它自己。"""
        return self._find((v, x))[1] if x in self._at.get(v, ()) else x

    def ray_class(self, v, x):
        """从 v 看，与 x 同射线的点（含 x 自己）。"""
        if x not in self._at.get(v, ()):
            return {x}
        r = self._find((v, x))
        return {p for p in self._at[v] if self._find((v, p)) == r}

    def line_group(self, p, q):
        """同时含 p、q 的共线组。没有返回 None。"""
        for grp in self._groups:
            if p in grp and q in grp:
                return grp
        return None

    def line_pair(self, p, q):
        """p、q 所定直线的代表点对 —— 组里字典序最小的两个。"""
        grp = self.line_group(p, q)
        return tuple(sorted(grp)[:2]) if grp else tuple(sorted((p, q)))

    @property
    def groups(self):
        return [set(g) for g in self._groups]

    def ray_classes(self):
        """所有 (顶点, 同射线点集) —— 只给类大小 ≥2 的。给 `rewrites` 用。"""
        cls = {}
        for v, pts in self._at.items():
            for p in pts:
                cls.setdefault((v, self._find((v, p))[1]), set()).add(p)
        return [(v, pts) for (v, _r), pts in sorted(cls.items()) if len(pts) > 1]

    def signature(self):
        """这层等价的完整状态 —— 签名相同，`key` 对任何节点给出的键就相同。

        探查器的半朴素增量靠它判断"归一器变宽了没有"：变宽时，只由旧事实
        组成的绑定也可能因为自反前提（`_reflexive` 走归一器）而新近成立。
        ⚠️ 别改成按谓词名猜（"新事实里有没有 coll / between"）：撑宽它的
           还有 `onLine` 锚点与 `distinct_pairs` 的相异性证据。"""
        return (frozenset(frozenset(g) for g in self._groups),
                frozenset((v, frozenset(pts)) for v, pts in self.ray_classes()),
                frozenset(self._lines.items()))

    # ── 规范化 ────────────────────────────────────────────────
    def term(self, t, direction=False):
        """项的**语义**规范形。比 `canon_term` 强的那一点就是这一层等价。

        direction=True 时，`line`/`seg` 参数按【直线】归一
        —— 只有 `DIRECTION_ONLY` 的谓词能这么用（线段带长度，见模块头）。
        """
        try:
            return P.canon_term(self._rw(t, direction))
        except (KeyError, TypeError, ValueError):
            return t

    def _coll(self, args):
        """`coll` 的三个点 → 语义规范形。**这是"点在直线上"那一半。**

        `coll(M,B,X)` 说的是"X 在 M、B 所定的直线上"。若 M、B、D 已知共线，
        那 `coll(B,D,X)` 说的是**同一件事** —— 而 canon 只会把三个点排序，
        两者是两个不同的键。语料里 130 条 coll，这一格是真的在用。

        ⟹ 落在已知共线组里的那些点，换成该组的代表点。

        ⚠️ 三个点【全都】在组里时，这条事实本来就被组蕴含（它没带来新信息），
           此时归一会把同一条直线上的几条 coll 判成同一条。这是**有意的**:
           两边都是池子已经蕴含的真命题，规则检查少挑一次"依据对不上结论"的刺，
           换来的是"X 在这条线上"这件事只有一种写法。数值验算仍然逐实例复核。
        """
        pts = [x for x in args if isinstance(x, str)]
        if len(pts) != 3:
            return args
        for grp in self._groups:
            # ⚠️ 按【去重后的点】做映射，不能按位置逐个取代表 ——
            #    退化事实 `coll(A, A, B)` 会让组只有两个点，而三个槽位
            #    挨个取就越界（实测 probe_steps 上直接 IndexError）。
            #    去重之后映射还是**单射**的:同一个点换成同一个代表，
            #    不同的点换成不同的代表。
            inside = sorted({p for p in pts if p in grp})
            if len(inside) < 2:
                continue
            reps = sorted(grp)[:len(inside)]
            if len(reps) < len(inside):
                continue
            ren = dict(zip(inside, reps, strict=True))
            return [ren.get(p, p) for p in pts]
        return args

    def _rw(self, t, direction=False):
        if isinstance(t, str):
            # 命名直线 → 两点式。`para(AB, CD)` 与 `para(line(A,B), line(C,D))`
            # 是同一条事实 —— bench/textbook/Theorem_2.3.1.txt 第 29 行那条
            # ⚠️ 注释记的就是这笔账（"名字与项之间没有归一"），
            # 作者只能改写成两点式去迁就检查器。
            if t in self._lines:
                p, q = self._lines[t]
                return self._rw(["line", p, q], direction)
            return t
        if isinstance(t, (int, float)) or not t:
            return t
        tag = t[0]
        # ray(V, X):从 V 出发过 X 的射线。X 换成同射线的代表点 ——
        # 这与角的端点替换是**同一条**等价（角就是两条射线）。
        # 语料里 onLine(点, ray) 有 27 条。
        if tag == "ray" and len(t) == 3 and all(isinstance(x, str) for x in t[1:]):
            return [tag, t[1], self.ray_rep(t[1], t[2])]
        if tag == "ang" and len(t) == 4 and all(isinstance(x, str) for x in t[1:]):
            x, v, y = t[1], t[2], t[3]
            return [tag, self.ray_rep(v, x), v, self.ray_rep(v, y)]
        if (direction and tag in ("line", "seg") and len(t) == 3
                and isinstance(t[1], str) and isinstance(t[2], str)):
            return [tag, *self.line_pair(t[1], t[2])]
        # ⚠️ arc / dang 故意不动，见模块头。其余容器往下递归。
        if tag in ("arc", "dang"):
            return t
        return [tag] + [self._rw(a, direction) for a in t[1:]]

    def key(self, node, fallback=None):
        """事实节点的语义规范形键。相等 ⟺ 是同一条事实。

        ⚠️ 未登记的谓词让 `canon_fact` 抛 KeyError —— 那是闭集该有的行为，
           退回 `fallback`（调用方的文本键），**不要吞成另一条事实**。
        """
        if not isinstance(node, Mapping):
            return ("txt", repr(node))
        k = node.get("kind")
        if k == "not":
            return ("not", self.key(node.get("inner"), fallback))
        if k == "and":
            return ("and", tuple(sorted(
                self.key(p, fallback) for p in node.get("parts") or [])))
        if k == "pred":
            d = node.get("pred") in DIRECTION_ONLY
            try:
                args = [self._rw(a, d) for a in node.get("args") or []]
                qs_raw = node.get("qualifiers", {})
                if isinstance(qs_raw, Mapping):
                    qs = tuple(sorted(qs_raw.items()))
                elif isinstance(qs_raw, (list, tuple)):
                    qs = tuple((x, y) for x, y in qs_raw)
                else:
                    qs = ()
                fk = P.canon_fact_key(AtomT(node["pred"], tuple(args), qs))
                # ⚠️ `coll` 的归一必须放在 canon **之后** —— canon 会把
                #    `onLine(P, line(A,B))` 改写成 `coll(A,B,P)`（谓词表里
                #    那处冗余的归一）。放前面的话命名直线那一路走的是 onLine，
                #    压根到不了 coll 分支。二次归一要【透传限定词】。
                if fk.pred == "coll":
                    fk = P.canon_fact_key(
                        AtomT(fk.pred, tuple(self._coll(list(fk.args))),
                              fk.qualifiers))
                return ("pred", fk.pred, fk.args, fk.qualifiers)
            except (KeyError, TypeError, ValueError):
                pass
        elif k == "eq":
            # 等式**对称**:`a = b` 与 `b = a` 是同一条事实。
            try:
                sides = sorted((repr(self.term(node.get("lhs"))),
                                repr(self.term(node.get("rhs")))))
                return ("eq", tuple(sides))
            except (KeyError, TypeError, ValueError):
                pass
        return ("txt", fallback(node) if fallback else repr(node))

    def same(self, a, b, fallback=None):
        """两个节点是不是同一条事实。"""
        return self.key(a, fallback) == self.key(b, fallback)

    # ── 生成【等价写法】 ──────────────────────────────────────
    def rewrites(self, facts, points=()):
        """把这层等价**摊成事实**，给合一器当候选用。

        ⚠️ 为什么还要摊开:合一器给一个前提槽位只填**一条**事实，它不会
           自己走等价关系（`unify_all` 按 canon 键匹配，那是热路径，
           824 万次调用、占 64% 耗时，不能在里面挂语义查询）。
           ⟹ 判"同不同"用 `same()`;要**填**槽位就得有一条真事实在池里。
           两条路，同一个等价定义 —— 这正是本模块存在的理由。

        points  脚本里的点名。②c 要枚举【脚本里的点】而不是【出现过的角】——
                合一器要填的那个角可能在脚本正文里一次都没出现过
                （power_of_point_tangent 删掉那步之后 ∠T:P:A 就没了，
                按角枚举一条也生不出来）。
        """
        out = []
        flat = _flat(facts)

        # ②c 同射线上的点张成同一个角 —— 发**恒等对**，让"要 ∠Z:V:W 而池里
        #    是 ∠Z:V:U"这种槽位填得上。
        for v, pts in self.ray_classes():
            for u in sorted(pts):
                for w in sorted(pts):
                    if u == w:
                        continue
                    for z in points:
                        if z in (v, u, w):
                            continue
                        out.append(_record({"kind": "pred", "pred": "eqangle",
                                    "args": [["ang", z, v, u],
                                             ["ang", z, v, w]],
                                    "source": "同射线⟹同角"}))

        # ②d 把射线替换**用到已有事实上**。恒等对不够 —— 合一器不走传递律:
        #    已有 eqangle(∠A:B:C, ∠D:E:F)、要 eqangle(∠A:B:C, ∠D:E:H)，
        #    差一次替换，恒等对在场也接不上（教材 1.4.2 撞的就是这个）。
        # ⚠️ 一次替换要作用在**这条事实里的每一处** (v, p)，不能一个参数一个参数
        #    地发。`kite_diagonals_perpendicular` 的 s5 要的正是两个参数
        #    **同时**换掉的那一版:s3 是 eqangle(∠B:A:C, ∠D:A:C)，M 在射线 AC 上，
        #    要的是 eqangle(∠B:A:M, ∠D:A:M) —— 只换一个参数得到的两条都对不上。
        #    第一版重构时按参数逐个发，check_all 上就这一条红，而症状是
        #    "规则检查合一失败 ['s5']"，完全指不到这里。
        for g in flat:
            if g.get("kind") != "pred":
                continue
            spots = set()                    # 这条事实里出现过的 (顶点, 端点)
            for a in g.get("args") or []:
                if (isinstance(a, (list, tuple)) and len(a) == 4
                        and a[0] == "ang"):
                    for slot in (1, 3):
                        if isinstance(a[slot], str) and isinstance(a[2], str):
                            spots.add((a[2], a[slot]))
            for v, p in sorted(spots):
                for q in sorted(self.ray_class(v, p) - {p}):
                    args, hit = [], False
                    for a in g["args"]:
                        if (isinstance(a, (list, tuple)) and len(a) == 4
                                and a[0] == "ang" and a[2] == v):
                            na = [a[0], q if a[1] == p else a[1], v,
                                  q if a[3] == p else a[3]]
                            hit = hit or na != list(a)
                            args.append(na)
                        else:
                            args.append(a)
                    if hit:
                        out.append(_record({**g, "args": args,
                                    "source": "同射线⟹同角（改写已有事实）"}))

        # ②e 共线的两点定同一条直线 —— 同样是改写已有事实。
        #    ⚠️ 只对 DIRECTION_ONLY 的谓词做，理由见模块头（线段带长度）。
        for g in flat:
            if g.get("kind") != "pred" or g.get("pred") not in DIRECTION_ONLY:
                continue
            for i, a in enumerate(g.get("args") or []):
                if not (isinstance(a, (list, tuple)) and len(a) == 3
                        and a[0] in ("line", "seg")
                        and isinstance(a[1], str) and isinstance(a[2], str)):
                    continue
                grp = self.line_group(a[1], a[2])
                if not grp:
                    continue
                pts = sorted(grp)
                for j, p2 in enumerate(pts):
                    for q2 in pts[j + 1:]:
                        if {p2, q2} == {a[1], a[2]}:
                            continue
                        args = list(g["args"])
                        args[i] = [a[0], p2, q2]
                        out.append(_record({**g, "args": args,
                                    "source": "共线⟹同一条直线"}))

        # ②f 命名直线 ⟹ 两点式。`line AB : line(A, B)` 之后，
        #    `para(AB, CD)` 与 `para(line(A,B), line(C,D))` 是同一条事实，
        #    但合一器按项的形状匹配、名字是个字符串 ⟹ 定理前提永远填不上。
        #    Theorem_2.3.1 的作者为此把 given 改写成两点式，并留了 ⚠️ 注释。
        if self._lines:
            for g in flat:
                if g.get("kind") != "pred":
                    continue
                args, hit = [], False
                for a in g.get("args") or []:
                    if isinstance(a, str) and a in self._lines:
                        p, q = self._lines[a]
                        args.append(["line", p, q])
                        hit = True
                    else:
                        args.append(a)
                if hit:
                    out.append(_record({**g, "args": args,
                                "source": "命名直线⟹两点式"}))

        # ⚠️ 按【记号层】的键去重 —— **不是**语义层的键。
        #    语义层看这些改写全都等于原事实（它们本来就是同一个对象的
        #    另一种写法），照那个去重就把要发的东西全删了。
        #    合一器按 canon 匹配，所以这里也按 canon 判"池里是不是已经有了"。
        #    实测:不去重时同一条恒等对会发两遍（eqangle 是对称谓词，
        #    (u,w) 与 (w,u) 规范化后同一条），Corollary_5.2.8 的自动事实
        #    从 37 条降到 27 条 —— 白发的那 10 条全是重复。
        seen = {PLAIN.key(g) for g in flat}
        uniq = []
        for r in out:
            k = PLAIN.key(r)
            if k in seen:
                continue
            seen.add(k)
            uniq.append(r)
        return uniq


#: 【不带任何事实】的归一器 —— 它的 `key` 就是纯记号层（等价于直接调 canon）。
#: 去重、以及"这条事实池里已经有了吗"这类问题按它判。
PLAIN = Sameness()


def line_names(script):
    """脚本里【由两点定义】的命名直线:名字 → (P, Q)。

    ⚠️ 只认 `line AB : line(A, B)` 这一种 op。别的构造（`parallel_through`、
       `perp_bisector`…）定出的直线没有现成的两点，见 `Sameness._lines`。
    """
    out = {}
    for d in getattr(script, "construction", None) or ():
        if d.get("kind") != "line" or d.get("op") != "line" or not d.get("name"):
            continue
        pts = []
        for a in d.get("args") or []:
            if isinstance(a, (list, tuple)) and len(a) == 2 and a[0] == "ref":
                a = a[1]
            if isinstance(a, str):
                pts.append(a)
        if len(pts) == 2:
            out[d["name"]] = (pts[0], pts[1])
    return out


def sameness(facts=(), lines=None, script=None):
    """建一个 `Sameness`。**所有调用点都从这里进。**

    给了 `script` 就顺带把命名直线的定义读进来（`lines` 显式给的优先）。
    """
    if lines is None and script is not None:
        lines = line_names(script)
    return Sameness(facts, lines)


def rewrites(facts, points=(), lines=None, script=None):
    """`sameness(...).rewrites(...)` 的快捷式 —— 给 `lib/facts.py` 用。"""
    return sameness(facts, lines, script).rewrites(facts, points)


# ──────────────────────────────────────────────────────────────
# 自检
# ──────────────────────────────────────────────────────────────

def _selfcheck():
    bad = []

    def ck(cond, msg):
        if not cond:
            bad.append(msg)

    B = [_record({"kind": "pred", "pred": "between", "args": ["B", "H", "A"]})]
    sm = sameness(B)
    # ① 端点槽位可换、顶点槽位不可换
    ck(sm.same(_record({"kind": "pred", "pred": "eqangle",
                "args": [["ang", "C", "B", "H"], ["ang", "D", "E", "F"]]}),
               _record({"kind": "pred", "pred": "eqangle",
                "args": [["ang", "C", "B", "A"], ["ang", "D", "E", "F"]]})),
       "从 B 看 H 与 A 同射线，∠C:B:H 与 ∠C:B:A 该是同一个角")
    ck(not sm.same(_record({"kind": "pred", "pred": "eqangle",
                    "args": [["ang", "B", "H", "C"], ["ang", "D", "E", "F"]]}),
                   _record({"kind": "pred", "pred": "eqangle",
                    "args": [["ang", "A", "H", "C"], ["ang", "D", "E", "F"]]})),
       "⚠️ 顶点在 H 时射线 HB 与 HA 反向，∠B:H:C ≠ ∠A:H:C —— 不许归一")
    # ② 线段带长度，不许换
    ck(not sm.same(_record({"kind": "pred", "pred": "cong",
                    "args": [["seg", "B", "H"], ["seg", "X", "Y"]]}),
                   _record({"kind": "pred", "pred": "cong",
                    "args": [["seg", "B", "A"], ["seg", "X", "Y"]]})),
       "⚠️ |B-H| ≠ |B-A| —— cong 的参数是长度，不许做共线替换")
    # ③ 方向型谓词按直线归一
    L = [_record({"kind": "pred", "pred": "coll", "args": ["M", "B", "D"]})]
    sl = sameness(L)
    ck(sl.same(_record({"kind": "pred", "pred": "perp",
                "args": [["line", "M", "B"], ["line", "A", "C"]]}),
               _record({"kind": "pred", "pred": "perp",
                "args": [["line", "B", "D"], ["line", "A", "C"]]})),
       "M、B、D 共线 ⟹ line(M,B) 与 line(B,D) 是同一条线")
    # ④ 传递闭包（原先两两配对做不到的那一格）
    T = [_record({"kind": "pred", "pred": "between", "args": ["B", "H", "A"]}),
         _record({"kind": "pred", "pred": "between", "args": ["B", "K", "H"]})]
    st = sameness(T)
    ck(st.ray_class("B", "A") == {"A", "H", "K"},
       f"从 B 看 A/H/K 该在同一条射线上，实得 {st.ray_class('B', 'A')}")
    # ⑤ 没有事实就退回纯 canon —— 不许无中生有
    s0 = sameness([])
    ck(not s0.same(_record({"kind": "pred", "pred": "eqangle",
                    "args": [["ang", "C", "B", "H"], ["ang", "D", "E", "F"]]}),
                   _record({"kind": "pred", "pred": "eqangle",
                    "args": [["ang", "C", "B", "A"], ["ang", "D", "E", "F"]]})),
       "⚠️ 没有 between 就不该认为 H 与 A 同射线 —— 这层等价必须由事实撑着")
    ck(s0.same(_record({"kind": "pred", "pred": "eqangle",
                "args": [["ang", "C", "B", "H"], ["ang", "D", "E", "F"]]}),
               _record({"kind": "pred", "pred": "eqangle",
                "args": [["ang", "H", "B", "C"], ["ang", "F", "E", "D"]]})),
       "纯记号的那层（canon）仍然要认")
    # ⑥ 等式对称
    ck(s0.same(_record({"kind": "eq", "lhs": ["len", ["seg", "A", "B"]], "rhs": ["num", 3]}),
               _record({"kind": "eq", "lhs": ["num", 3], "rhs": ["len", ["seg", "B", "A"]]})),
       "a = b 与 b = a 是同一条事实")
    # ⑦ 点在直线上:coll 的"哪两点定这条线"要归一
    ck(sl.same(_record({"kind": "pred", "pred": "coll", "args": ["M", "B", "X"]}),
               _record({"kind": "pred", "pred": "coll", "args": ["B", "D", "X"]})),
       "M、B、D 共线 ⟹ 「X 在 MB 上」与「X 在 BD 上」是同一条事实")
    ck(not sl.same(_record({"kind": "pred", "pred": "coll", "args": ["M", "B", "X"]}),
                   _record({"kind": "pred", "pred": "coll", "args": ["M", "B", "Y"]})),
       "⚠️ 换的是【定直线的那两点】，不是第三个点 —— X 与 Y 不能混")
    # ⑦b A、B、C、D 共线 ⟹ AB/AC/AD/BC/BD/CD 全是同一条直线。
    #    六种写法两两都要认得出（组的代表点对唯一 ⟹ 只需与第一种比）。
    s4 = sameness([_record({"kind": "pred", "pred": "coll", "args": ["A", "B", "C"]}),
                   _record({"kind": "pred", "pred": "coll", "args": ["B", "C", "D"]})])
    pairs = [("A", "B"), ("A", "C"), ("A", "D"),
             ("B", "C"), ("B", "D"), ("C", "D")]
    ck(len({s4.line_pair(p, q) for p, q in pairs}) == 1,
       f"六种写法该是同一条线，实得 {sorted({s4.line_pair(*x) for x in pairs})}")
    ck(all(s4.same(_record({"kind": "pred", "pred": "perp",
                    "args": [["line", "A", "B"], ["line", "P", "Q"]]}),
                   _record({"kind": "pred", "pred": "perp",
                    "args": [["line", p, q], ["line", "P", "Q"]]}))
           for p, q in pairs),
       "垂直/平行的那条线换成同一直线上任意两点，必须仍是同一条事实")
    # ⚠️ 退化写法不许把归一搞崩（`coll(A,A,B)` 会让组只有两个点）
    sd = sameness([_record({"kind": "pred", "pred": "coll", "args": ["A", "A", "B"]})])
    sd.key(_record({"kind": "pred", "pred": "coll", "args": ["A", "A", "B"]}))
    # ⑧ 射线:ray(V,X) 的端点同样按射线类归一（onLine(点, ray) 语料里 27 条）
    ck(sm.same(_record({"kind": "pred", "pred": "onLine", "args": ["C", ["ray", "B", "H"]]}),
               _record({"kind": "pred", "pred": "onLine", "args": ["C", ["ray", "B", "A"]]})),
       "从 B 看 H 与 A 同射线 ⟹ ray(B,H) 与 ray(B,A) 是同一条射线")
    ck(not sm.same(_record({"kind": "pred", "pred": "onLine",
                    "args": ["C", ["ray", "H", "B"]]}),
                   _record({"kind": "pred", "pred": "onLine",
                    "args": ["C", ["ray", "A", "B"]]})),
       "⚠️ 射线**有向**，起点不能换")
    # ⑨ 命名直线 ⟹ 两点式（Theorem_2.3.1 那条 ⚠️ 注释记的账）
    sn = sameness([], lines={"AB": ("A", "B"), "CD": ("C", "D")})
    ck(sn.same(_record({"kind": "pred", "pred": "para", "args": ["AB", "CD"]}),
               _record({"kind": "pred", "pred": "para",
                "args": [["line", "A", "B"], ["line", "C", "D"]]})),
       "para(AB, CD) 与 para(line(A,B), line(C,D)) 是同一条事实")
    ck(sn.same(_record({"kind": "pred", "pred": "onLine", "args": ["P", "AB"]}),
               _record({"kind": "pred", "pred": "coll", "args": ["A", "B", "P"]})),
       "onLine(P, AB) 与 coll(A,B,P) 是同一条事实（canon 的 onLine⟹coll 那处）")
    ck(not sn.same(_record({"kind": "pred", "pred": "para", "args": ["AB", "CD"]}),
                   _record({"kind": "pred", "pred": "para",
                    "args": [["line", "A", "C"], ["line", "B", "D"]]})),
       "⚠️ 名字换成两点式是查表，不是随便配对")
    # ⑩ rewrites 的产出必须真的带上 source（调用方按 source 过滤）
    rw = sm.rewrites(B + [_record({"kind": "pred", "pred": "eqangle",
                           "args": [["ang", "C", "B", "H"],
                                    ["ang", "D", "E", "F"]]})],
                     points=["A", "B", "C", "H"])
    ck(any(r["source"].startswith("同射线") for r in rw),
       "同射线的改写一条都没生出来")
    ck(all(r.get("source") for r in rw), "每条改写都要带 source")

    # ⑧ 调用点登记表:文件在、符号在、且真的 import 了本模块
    root = Path(__file__).resolve().parents[1]
    for name, (rel, sym) in sorted(CALL_SITES.items()):
        f = root / rel
        if not f.exists():
            bad.append(f"调用点「{name}」的文件不在了：{rel}")
            continue
        src = f.read_text(encoding="utf-8")
        ck(sym in src, f"调用点「{name}」在 {rel} 里找不到 {sym!r} —— 表过期了")
        ck("lib.semantics" in src or "semantics" in src,
           f"{rel} 登记为调用点，却没有 import lib.semantics")

    for b in bad:
        print(f"  ❌ {b}")
    print(f"语义归一自检：{'全过' if not bad else f'{len(bad)} 项失败'}"
          f"（等价关系 17 组 · 调用点 {len(CALL_SITES)} 个）")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(_selfcheck())
