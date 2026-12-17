#!/usr/bin/env python3
"""符号蕴含：已知的命题能不能顶上要求的命题。

    from lib.dsl.entail import entails_prop, Entailment
    r = entails_prop(known, required, context=pool)
    if r.verdict is Entailment.MATCH: ...

── 这一层管什么，别处管什么 ────────────────────────────────

    canon_fact    把同一条事实的等价写法收成一个键（**相等**）
    entails_*     一条事实能不能顶上另一条（**单向**）
    evaluate      某组坐标下真不真（**实例**）

三者不能互相冒充。用相等冒充蕴含，`para(mode:general)` 与
`para(mode:strict)` 会被判成两条无关事实（漏证）；用蕴含冒充相等，
general 就能去完成 strict 的目标（错证）。

── 方向与极性 ──────────────────────────────────────────────

三个使用方向，形状都是「已知 ⇒ 要求」:

    已有事实   ⇒ 定理前提      （规则检查前提合一）
    定理产出   ⇒ 步骤声明      （规则检查结论核对）
    已证结论   ⇒ 目标          （结构检查闭合）

限定词偏序上，**强蕴含弱是免费的，弱到强要证据**:
`coll(duplicates:exclude)` 断言共线【且三点两两不同】，比 allow 说得多。

⚠️ 否定翻转极性。要求 `¬coll(duplicates:exclude)`、已知
`¬coll(duplicates:allow)` 时，因为 exclude ⇒ allow，取反得
allow 的否定 ⇒ exclude 的否定 —— 所以否定之下要的是**更弱**的已知。
双重否定翻回来。实现上就是递归进 Not 时把 known/required 对调，
而不是设一个 negated 标志一路带下去（那样双重否定会算错）。
"""
from __future__ import annotations

import sys
from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from collections.abc import Mapping

from lib.dsl import predicates as P
from lib.dsl.proposition import And, Atom, Eq, FactKey, Not, Or, content


class Entailment(Enum):
    """蕴含判定的三态。

    ⚠️ 与 EvalResult 一样禁止隐式布尔求值 —— UNKNOWN 不是「否」。
       NO_MATCH 是「这个候选不匹配」，调用方仍须试其余候选；
       把 UNKNOWN 当假会让「缺证据」悄悄变成「已判定不成立」。
    """
    MATCH = "match"          # 已知足以顶上要求，无需额外证据
    NO_MATCH = "no_match"    # 已确定顶不上（谓词/参数/取值对不上）
    UNKNOWN = "unknown"      # 可能成立，但缺登记规则或缺所引证据

    def __bool__(self):
        raise TypeError(
            "Entailment 不支持隐式布尔求值。"
            "用 `r is Entailment.MATCH` 代替 —— "
            "NO_MATCH 与 UNKNOWN 必须分别处理。")


@dataclass(frozen=True, slots=True)
class EntailResult:
    """判定 + 依据。UNKNOWN 时 needs 说明还差什么。"""
    verdict: Entailment
    reason: str = ""
    rule: str = ""                        # 用到的登记升级规则 id
    needs: tuple = field(default=())      # 未满足的证据（FactKey 元组的元组，
                                          # 外层是「任选其一」的备选）

    def __bool__(self):
        raise TypeError("EntailResult 不支持隐式布尔求值，检查 .verdict。")


_MATCH = EntailResult(Entailment.MATCH)


# ── 限定词升级规则 ────────────────────────────────────────────
#
# 弱 → 强【不是】自动的。每条升级都要在这里登记，并说明它要引什么证据。
# 登记项可以是一个函数:给定已知事实的规范参数，返回若干组备选证据
# （外层任选其一，内层要全部满足）。


def _para_general_to_strict(known: FactKey):
    """general para + 「另一条线上有点不在这条线上」⇒ strict para。

    strict 比 general 多的那一条正是**两直线不重合**。两条平行直线
    只要有一个点不共用，就不重合 —— 于是任取一条线的两个定义点
    加上另一条线的一个定义点，ncoll 即可。四种取法任选其一。

    ⚠️ 只接受 line 形态的参数。命名直线（("ref", l)）拿不到定义点，
       这条规则给不出证据，返回空 ⟹ 判 UNKNOWN 而不是 MATCH。
    """
    if len(known.args) != 2:
        return ()
    l1, l2 = known.args
    if not (isinstance(l1, tuple) and len(l1) == 3 and l1[0] == "line"):
        return ()
    if not (isinstance(l2, tuple) and len(l2) == 3 and l2[0] == "line"):
        return ()
    a, b = l1[1], l1[2]
    c, d = l2[1], l2[2]
    return tuple(
        (P.canon_fact("ncoll", [x, y, z]),)
        for x, y, z in ((a, b, c), (a, b, d), (c, d, a), (c, d, b))
    )


#: (谓词, 限定词字段, 弱值, 强值) → (规则 id, 证据生成函数)
#:
#: ⚠️ 这张表只许**显式**增长。没登记的升级一律 UNKNOWN ——
#:    「看着应该能升」不是依据，那正是跳步的来源。
UPGRADE_RULES: dict[tuple[str, str, str, str], tuple[str, object]] = {
    ("para", "mode", "general", "strict"):
        ("para_general_strict_by_noncoincidence", _para_general_to_strict),
}


def _qualifier_gap(pred, known_qs, required_qs):
    """逐字段比对限定词。返回 (免费蕴含?, 需要升级的字段列表)。

    需要升级的字段是【已知偏弱】的那些；已知偏强的字段免费。
    取值互不可达（同一字段的两个值没有偏序边）时判 NO_MATCH。
    """
    known = dict(P.validate_qualifiers(pred, dict(known_qs)))
    required = dict(P.validate_qualifiers(pred, dict(required_qs)))
    upgrades = []
    for f, want in required.items():
        have = known.get(f)
        if have == want:
            continue
        if P.entails_qualifier(f, have, want):
            continue                       # 强 → 弱，免费
        if want in P.upgrade_targets(f, have):
            upgrades.append((f, have, want))
            continue
        return None, []                    # 两个值互不可达 ⟹ 不是同一条事实
    return (not upgrades), upgrades


def entails_fact(known, required, context=()) -> EntailResult:
    """一条已知【原子】事实能否顶上要求的原子事实。

    known / required 可以是 Atom 或 FactKey；context 是可引用的事实池
    （FactKey 的可迭代物），用来兑现弱→强升级所需的证据。

    ⚠️ 不看坐标。实例上碰巧成立不是符号蕴含 —— 那是数值验算的事。
    """
    kf = _as_key(known)
    rf = _as_key(required)
    if kf is None or rf is None:
        return EntailResult(Entailment.UNKNOWN, "非原子命题")
    if kf.pred != rf.pred:
        return EntailResult(Entailment.NO_MATCH, f"谓词不同：{kf.pred} vs {rf.pred}")
    if kf.args != rf.args:
        return EntailResult(Entailment.NO_MATCH, "参数不同")

    free, upgrades = _qualifier_gap(kf.pred, kf.qualifiers, rf.qualifiers)
    if free is None:
        return EntailResult(Entailment.NO_MATCH, "限定词取值互不可达")
    if free:
        return _MATCH

    pool = {f.json_key for f in (_as_key(c) for c in context) if f is not None}
    used, missing = [], []
    for f, have, want in upgrades:
        entry = UPGRADE_RULES.get((kf.pred, f, have, want))
        if entry is None:
            return EntailResult(
                Entailment.UNKNOWN,
                f"{kf.pred} 的 {f}:{have} → {want} 没有登记的升级规则",
                needs=())
        rule_id, make_evidence = entry
        alts = make_evidence(kf)
        if not alts:
            return EntailResult(
                Entailment.UNKNOWN,
                f"{rule_id}：这条事实的参数形态给不出证据模板", rule=rule_id)
        if any(all(e.json_key in pool for e in alt) for alt in alts):
            used.append(rule_id)
            continue
        missing.append((rule_id, alts))
    if missing:
        rule_id, alts = missing[0]
        return EntailResult(
            Entailment.UNKNOWN,
            f"{rule_id}：升级所需证据不在事实池里",
            rule=rule_id, needs=alts)
    return EntailResult(Entailment.MATCH, "凭已引证据升级", rule=",".join(used))


def entails_prop(known, required, context=()) -> EntailResult:
    """带极性的命题蕴含。Not 递归对调 known/required。

    And/Or 按【要求】的形状分派:
      要求 And ⟹ 每一支都要顶上（已知是 And 时可任取一支去顶）
      要求 Or  ⟹ 顶上任意一支即可
    ⚠️ 已知是 Or 时不擅自抽取一支 —— 「A 或 B」推不出 A。
    """
    if isinstance(required, Not) and isinstance(known, Not):
        # 极性翻转:¬X ⇐ ¬Y 要求 Y ⇒ X，即内层对调。
        return entails_prop(required.inner, known.inner, context)
    if isinstance(required, Not) or isinstance(known, Not):
        return EntailResult(Entailment.NO_MATCH, "极性不同")

    if isinstance(required, And):
        for part in required.parts:
            r = entails_prop(known, part, context)
            if r.verdict is not Entailment.MATCH:
                return r
        return _MATCH
    if isinstance(required, Or):
        pending = None
        for part in required.parts:
            r = entails_prop(known, part, context)
            if r.verdict is Entailment.MATCH:
                return _MATCH
            if r.verdict is Entailment.UNKNOWN:
                pending = r
        return pending or EntailResult(Entailment.NO_MATCH, "析取各支都顶不上")
    if isinstance(known, And):
        pending = None
        for part in known.parts:
            r = entails_prop(part, required, context)
            if r.verdict is Entailment.MATCH:
                return _MATCH
            if r.verdict is Entailment.UNKNOWN:
                pending = r
        return pending or EntailResult(Entailment.NO_MATCH, "合取各支都顶不上")
    if isinstance(known, Or):
        # 「A 或 B」只在两支都能顶上时才顶得上。
        if not known.parts:
            return EntailResult(Entailment.NO_MATCH, "空析取")
        for part in known.parts:
            r = entails_prop(part, required, context)
            if r.verdict is not Entailment.MATCH:
                return EntailResult(
                    Entailment.UNKNOWN,
                    "已知是析取，只有每一支都顶得上才成立")
        return _MATCH

    if isinstance(known, Eq) or isinstance(required, Eq):
        if isinstance(known, Eq) and isinstance(required, Eq):
            if known == required:
                return _MATCH
            return EntailResult(Entailment.NO_MATCH, "等式内容不同")
        return EntailResult(Entailment.NO_MATCH, "一边是等式一边不是")

    return entails_fact(known, required, context)


def same_fact(left, right) -> bool:
    """等价比较 —— 双向蕴含且无需证据。**不是** entails 的同义词。"""
    lf, rf = _as_key(left), _as_key(right)
    if lf is None or rf is None:
        return left == right
    return lf == rf


def _as_key(x):
    """任意命题形态 → FactKey。非原子命题返回 None。

    ⚠️ 要认 Statement / Content —— 事实池里装的是它们，不是裸 Atom。
       只认 Atom 的话，池子里每一条都静默变成 None，
       整条蕴含链看起来"没有可用证据"，而实际是类型没对上。
    """
    if isinstance(x, FactKey):
        return x
    if isinstance(x, Mapping) or hasattr(x, "proposition"):
        try:
            x = content(x)
        except (KeyError, ValueError, TypeError):
            return None
    if isinstance(x, Atom):
        try:
            return P.canon_fact_key(x)
        except (KeyError, ValueError, TypeError):
            return None
    return None


# ── 自检 ─────────────────────────────────────────────────────


def _selftest():
    def A(pred, args, **qs):
        return Atom(pred, tuple(args), tuple(sorted(qs.items())))

    L1 = ("line", "A", "B")
    L2 = ("line", "C", "D")

    for r in Entailment:
        try:
            bool(r)
        except TypeError:
            continue
        raise AssertionError("Entailment 竟然可以隐式转布尔")

    # 强 → 弱免费；弱 → 强要证据。
    strict = A("para", [L1, L2], mode="strict")
    general = A("para", [L1, L2], mode="general")
    assert entails_fact(strict, general).verdict is Entailment.MATCH
    assert entails_fact(general, strict).verdict is Entailment.UNKNOWN

    # 显式证据升级:C 不在 line(A,B) 上 ⟹ 两线不重合。
    ev = [P.canon_fact("ncoll", ["A", "B", "C"])]
    got = entails_fact(general, strict, context=ev)
    assert got.verdict is Entailment.MATCH, got
    assert got.rule == "para_general_strict_by_noncoincidence", got

    # 无关的 ncoll 不能顶账。
    bad = [P.canon_fact("ncoll", ["A", "B", "E"])]
    assert entails_fact(general, strict, context=bad).verdict is Entailment.UNKNOWN

    # 自反。
    assert entails_fact(strict, strict).verdict is Entailment.MATCH

    # 谓词/参数不同 ⟹ NO_MATCH，不是 UNKNOWN。
    assert entails_fact(strict, A("perp", [L1, L2])).verdict is Entailment.NO_MATCH
    other = A("para", [L1, ("line", "C", "E")], mode="strict")
    assert entails_fact(strict, other).verdict is Entailment.NO_MATCH

    # 否定翻转极性:coll 的 exclude 比 allow 强，取反之后方向反过来。
    ce = A("coll", ["A", "B", "C"], duplicates="exclude")
    ca = A("coll", ["A", "B", "C"], duplicates="allow")
    assert entails_prop(Not(ca), Not(ce)).verdict is Entailment.MATCH
    assert entails_prop(Not(ce), Not(ca)).verdict is Entailment.UNKNOWN

    # 双重否定翻回来 —— 不是「见 not 就永久取反」。
    assert entails_prop(Not(Not(ce)), Not(Not(ca))).verdict is Entailment.MATCH
    assert entails_prop(Not(Not(ca)), Not(Not(ce))).verdict is Entailment.UNKNOWN

    # 极性不同不能混。
    assert entails_prop(ce, Not(ca)).verdict is Entailment.NO_MATCH

    # 已知是析取时不擅自抽一支。
    assert entails_prop(Or((ce, A("perp", [L1, L2]))), ca).verdict \
        is Entailment.UNKNOWN
    # 要求是合取时每一支都要顶上。
    assert entails_prop(ce, And((ca, ce))).verdict is Entailment.MATCH
    assert entails_prop(ca, And((ca, ce))).verdict is Entailment.UNKNOWN

    # same_fact 是等价，不含单向蕴含。
    assert same_fact(strict, A("para", [L2, L1], mode="strict"))
    assert not same_fact(strict, general)

    print("✅ entail 自检全过")


if __name__ == "__main__":
    _selftest()


def upgrade_with_evidence(known, context):
    """已知事实凭 context 里的证据能升到的**更强**变体。返回 (FactKey, 规则 id) 列表。

    这是 UPGRADE_RULES 的另一个使用方向。entails_fact 回答的是
    「已知能不能顶上这条要求」（要求已给定）；这里回答的是
    「已知凭手上的证据还能立起什么」（要求未给定）——
    合一器需要的是后者:它给一个前提槽位填的是**池子里的真事实**，
    不会自己走蕴含关系（unify_all 是热路径，不能在里面挂证据查询）。
    与 semantics.rewrites 把记号等价摊成事实是同一个理由。

    ⚠️ 只走登记过的规则，且证据必须**已经在 context 里**。
       没登记的、或证据不齐的，一条都不发 —— 不发比发错好。
    """
    kf = _as_key(known)
    if kf is None:
        return []
    pool = {f.json_key for f in (_as_key(c) for c in context) if f is not None}
    out = []
    have = dict(kf.qualifiers)
    for (pred, qfield, frm, to), (rule_id, make_evidence) in UPGRADE_RULES.items():
        if pred != kf.pred or have.get(qfield) != frm:
            continue
        alts = make_evidence(kf)
        if not alts:
            continue
        if not any(all(e.json_key in pool for e in alt) for alt in alts):
            continue
        qs = tuple(sorted({**have, qfield: to}.items()))
        out.append((FactKey(kf.pred, kf.args, qs), rule_id))
    return out
