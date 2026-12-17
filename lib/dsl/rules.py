#!/usr/bin/env python3
"""内建依据名。

`by <依据>` 的取值是**闭集**,分三处来:

    元规则      检查器内建的证明结构算子（cases / symmetry / contradicts）
    代数层规则  正规定理，有 premise/conclude 模式，走规则检查合一
    穷尽性依据  公理级，`covers` 指向它们
    ──────────
    其余全部来自**定理库**。当前需求见 bench/textbook/RULES.md

写飘一个名字,检查器要么当未知依据拒答(好),要么当成另一条规则放过(**错答**)。
所以这三张表和定理库一起构成闭集,解析时逐个查,不认的报错并给编辑距离建议。
"""

#: 元规则：不是定理，是证明结构的算子，由数值验算 / 结构检查直接处理
META_RULES = {
    "exists_intro": "由显式构造见证和已证满足条件引入类型化存在命题",
    "cases":       "分类讨论收口。配 covers <穷尽性依据>",
    "symmetry":    "同理。置换必须显式写出：by symmetry [已证情形, swap(A↔D)]",
    "contradicts": "与已知事实矛盾，情形的结局之一",
    "or_elim":     "情形内析取消去：析取事实 + 当前分支假设推出该分支结论",
    "same_point_substitute": "由 same_point 把一个事实中的点名替换为同一点的另一名称",
    "rhombus_definition_satisfaction": "parallelogram(A,B,C,D) 与 cong(A-B,B-C) 满足 rhombus 的定义",
    "rectangle_definition_satisfaction": "parallelogram(A,B,C,D) 与 perp(A-B,B-C) 满足 rectangle 的定义",
}

#: 代数层规则
#:
#: ⚠️ 这里【只放纯逻辑与纯代数】—— 等式的自反/对称/传递、等式两边同乘除。
#: 带【几何前提】的规则不属于这里，它们是定理，要进 lib/theorems/:
#:     straight_angle       前提 between(A,M,B)      —— 平角公理
#:     angle_sum_split      前提 interior(D,∠A:B:C)  —— 角的可加性
#:     segment_sum_split    前提 between(A,D,B)      —— 线段可加性
#:     vertical_angle_equal 前提 between(A,P,C)、between(B,P,D)、ncoll(A,P,B)
#:                                                    —— 对顶角相等（Euclid I.15）
#:
#: 放在内建有四个后果，每一个都是实打实的:
#:   ① 绕过陈述自验 —— 没有 witness/counter，写错了没人验
#:   ② 绕过规则检查 —— check() 对内建依据直接 continue，前提【完全不检查】。
#:      `by straight_angle [随便什么]` 无条件通过
#:   ③ 学段过滤（tags）失效
#:   ④ 先修关系（requires）缺失，学习路径画不出
#:
#: 公理进定理库不奇怪:带 witness 的公理仍然值得验 ——
#: 它验的不是公理本身，是【我们对公理的编码】。：正规定理，有模式，走规则检查合一
ALGEBRA_RULES = {
    # ⚠️ 规范化之后这两条是【空操作】—— cong(A-B,C-D) 与 cong(C-D,A-B) 规范形相同。
    #    parser 已能报出这类步骤（Theorem_1.2.6 的 s1）。
    #    但先不退役：1.2.6 里 SAS 的两个边槽位恰好由【同一条事实】填，
    #    删掉 s1 后 s3 的前提变成 [g1, s2, g1]。规则检查允不允许一条事实填两个槽，
    #    要等规则检查的模式合一落地才知道。见 GAPS ㊻。
    "cong_symmetric":     "cong(a,b) ⟹ cong(b,a)（规范化后为空操作）",
    "cong_transitive":    "cong(a,b), cong(b,c) ⟹ cong(a,c)",
    "eqangle_symmetric":  "同上，规范化后为空操作",
    "eqangle_transitive": "",
    "angle_reflexive":    "∠A:B:C = ∠A:B:C",
    "segment_reflexive":  "|A-B| = |A-B|",
    "divide_by_nonzero":  "⑬ 等式两边同除非零量。面积法要用",
    "equation_multiply_nonzero": "㊱ 与上条互逆。比例式交叉相乘要用",
}

#: 纯等式的线性推演，由 sympy 做符号蕴含检验（05 §规则检查的第二条分支）
ALGEBRA_META = {
    "algebra": "结论是前提的线性组合。约束见 04-dsl §七：前提与结论都是等式、"
               "不得引入新几何对象、只允许线性运算",
}

#: 穷尽性依据：`covers` 指向它们。公理级，每条都要单独证明其穷尽性
EXHAUSTIVENESS = {
    "excluded_middle":            "P ∨ ¬P",
    "trichotomy":                 "q1 < q2 ∨ q1 = q2 ∨ q1 > q2",
    # ⚠️ 这两条是【同一件事的两种切法】，都要求 P 与 A、B 共线（前置条件，
    #    而且必须有**结构来源** —— 拿抽样来的事实撑不算，见 l3 的检查）。
    #
    #    `third_point`（GeoCoq `Ch05_bet_le.v:539` 同名引理）:三支，between 用
    #    **非严格**（endpoints: allow），两个端点被吸收进相邻两支。GeoCoq 的
    #    `Col` 定义本身就是三个非严格 `Bet` 的析取，端点无需单列。
    #    ⟹ 端点不影响论证时用它，证明短一半。
    #
    #    `point_position_on_line`:五支，between 严格，两个端点各自成一支。
    #    ⟹ 某一支要用到"三点互不相同"（比如 ∠A:D:B 这种记号在 D=A 时无定义）
    #      时用它 —— 端点支必须单独讨论。
    #
    #    ⚠️ 原先这条登记的是"P 在 AB 上 ∨ 在延长线上 ∨ 不共线"（三支、含不共线）。
    #       全库零用例（语料与 bench 都没有），改成现在的五支;
    #       真需要"不共线"那一支时另立模板，不要混进来 —— 这条的前置条件
    #       就是共线，把不共线塞进来等于模板自己推翻自己的前提。
    "third_point":                "共线时 P 在 A 外 ∨ 在 AB 之间 ∨ 在 B 外（端点吸收在相邻支）",
    "point_position_on_line":     "共线时 P 在 A 外 ∨ P=A ∨ 在 AB 之间 ∨ P=B ∨ 在 B 外",
    "point_position_wrt_angle":   "㉔ P 在角内 ∨ 在角的边上 ∨ 在角外",
    # 嵌套排中律的平铺写法:`P | ¬P ∧ Q | ¬P ∧ ¬Q` 这类，各支用 ∧/∨/¬ 组合原子，
    # 析取在命题层是重言式即穷尽（l3 真值表判定，原子当独立变量）。不带参数。
    # DSL 情形不嵌套，要分两层排中律时用它平铺，不必再拆一条分支引理。
    # ⚠️ 管不了几何位置分类（between 三分不是命题重言式），那仍是 #74。
    "propositional":              "各支析取是命题重言式（嵌套排中律的平铺）",
}

#: 曾经写进脚本、后来发现**该由规范化消掉**而不是立规则的。
#: 留在这里是防止有人再把它们加回去 —— 规范化能消掉的，不该变成一条要检查的规则。
#:
#: ⚠️ 两条都由【语义规范化】消掉，不是句法强转。这个区别当初记错过一次：
#:    predicates.py 的 as_line() 只把 para(P-Q,·) 的线段操作数升成 line(P,Q)，
#:    它【消不掉】 para(line(A,P),·) → para(line(B,P),·) —— 那要靠 coll(A,P,B)，
#:    而共线是位置事实。所以这两步的消失时点是 read_diagram_facts 【之后】，
#:    不是解析时。脚本在语义规范化落地前应当保留这些步骤。
RETIRED = {
    "complementary":
        "「∠1 与 ∠2 互余」就是 ∠1 + ∠2 = 90 —— DSL 已能直接写，"
        "algebra 已能处理。它【没有几何前提】，只是给一个等式起名字，"
        "属于 04 §5.5 禁的「一个意思两种写法」。"
        "与 straight_angle 那几条的区别正在这里:那些是【从位形推出等式】。",
    "supplementary":
        "同上。教材 1–7 章里用到互补的定理只有两条（一条用 sin 超出 MVP，"
        "一条是 Miquel 点推论），习题例题零条 —— 素材也不支持单立一条。",
    "para_collinear_transfer":
        "㉖ 共线点替换后 para 的两边是同一条直线。⚠️ 靠语义规范化（需 coll 事实），"
        "as_line() 只管线段→直线，管不了这个",
    "angle_ray_transfer":
        "㊷ 角的边归一到 ray 后自动成立。同样靠语义规范化，需要"
        "「某点在某射线上」这条位置事实",
}

#: 语义规范化尚未实现。在它落地前，上面两条仍是脚本里合法的显式步骤。
RETIRED_PENDING = True

#: 内建依据的全集（定理库之外的部分）
BUILTIN = {**META_RULES, **ALGEBRA_RULES, **ALGEBRA_META, **EXHAUSTIVENESS}


def is_builtin(name):
    return name in BUILTIN


def why_retired(name):
    return RETIRED.get(name)


#: 代数层必须包含的核心规则。
#: ⚠️ 这张断言是给【误删】兜底的:曾经用正则移走 straight_angle 那四条时，
#:    续行模式一路吞到底，连带删掉了 divide_by_nonzero 与
#:    equation_multiply_nonzero，而 check_all 全绿 ——
#:    因为这两条当时【零用量】，回归网看不见它们。
#:    零用量的登记项对回归网是隐形的，只能靠这种显式断言守住。
_ALGEBRA_CORE = {
    "cong_symmetric", "cong_transitive", "eqangle_symmetric",
    "eqangle_transitive", "angle_reflexive", "segment_reflexive",
    "divide_by_nonzero", "equation_multiply_nonzero",
}


def _selftest():
    missing = _ALGEBRA_CORE - set(ALGEBRA_RULES)
    assert not missing, f"代数层缺了核心规则:{sorted(missing)}"
    geo = {"straight_angle", "angle_sum_split", "segment_sum_split",
           "vertical_angle_equal"} & set(ALGEBRA_RULES)
    assert not geo, f"带几何前提的规则不该在代数层，它们是定理:{sorted(geo)}"

    assert is_builtin("algebra") and is_builtin("cases")
    assert not is_builtin("congruent_triangle_judgment_sas")   # 那是定理库的
    # 退役的不能同时还在内建里
    assert not (set(RETIRED) & set(BUILTIN)), set(RETIRED) & set(BUILTIN)
    assert why_retired("para_collinear_transfer")
    print(f"✅ 内建依据 {len(BUILTIN)} 条："
          f"元规则 {len(META_RULES)} / 代数层 {len(ALGEBRA_RULES)+len(ALGEBRA_META)}"
          f" / 穷尽性 {len(EXHAUSTIVENESS)}；已退役 {len(RETIRED)} 条")


if __name__ == "__main__":
    _selftest()
