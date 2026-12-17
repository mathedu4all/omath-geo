#!/usr/bin/env python3
"""定理库:加载 + 校验。

    from lib.theorems import load, THEOREMS
    t = load()["congruent_triangle_judgment_sas"]

── 为什么定理库是全系统最危险的一块 ────────────────────────

数值验算 / 规则检查 / 结构检查全部**信任**定理库。LLM 出错这三级能抓;
**定理库自己写错会系统性地把错证明判成 pass** ——
最典型的是漏掉 `ncoll` 这类非退化前提,或者把定理写宽。

而且它在 bench 上表现为"通过率很高",是最坏的一种故障:**看不见**。
见 [07 §六 风险①](../../docs/07-roadmap.md)。

所以每条定理自带 `witness` / `counter`,用数值验算引擎验自己(陈述自验)。
按 [05 §谁来检查检查器](../../docs/05-checker.md) 的说法:
**`counter` 就是定理库这一级的负面测试** —— "去掉一条前提，结论必须
在至少一组实例上不成立"。若去掉仍处处成立,说明该前提多余、或定理写宽了,
而写宽的定理正是"跳步却判 pass"的来源。

── 选目范围:只收第 1–7 章 ─────────────────────────────────

冷启动测试测出 MVP 的边界:159 条带证明定理里,第 8 章以后的 84 条
(变换/反演/射影)在 DSL 之外。**定理库只从第 1–7 章的 75 条里选。**
收进引擎验不了的条目比不收更糟 —— 它是信任根。

── 文件格式 ────────────────────────────────────────────────

一条定理一个 `.thm` 文件,与解题脚本同一套 DSL 词汇(大写字母是模式变量)。
用 `lib/dsl/parser.py` 的表达式解析器读 premise/conclude,
所以定理库里写不出脚本里写不出的东西 —— **这条是有意的**。
"""
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from collections.abc import Mapping

from lib.dsl import predicates as P
from lib.dsl import rules as R
from lib.dsl.parser import ParseError, _canon, parse_content
from lib.dsl.proposition import encode
from lib.dsl.proposition import record as _record
from lib.dsl.shape_registry import theorem_registry_metadata
from lib.theorems.texts import theorem_text

THEOREM_DIR = Path(__file__).resolve().parent


@dataclass
class Theorem:
    id: str
    params: list = field(default_factory=list)
    premise: list = field(default_factory=list)     # 已规范化的内容节点
    conclude: list = field(default_factory=list)
    name_zh: str = ""
    template: str = ""
    topic: list = field(default_factory=list)   # 主题。学段/考试范围看 sets/
    kind: str = "theorem"                       # axiom | definition | theorem
    #
    # ⚠️ 【待定】没有 foldable 字段 —— "哪些步骤允许被省略/跳过"这条政策还没定，
    #    所以不把它编进代码。经过:
    #      · 手写过一版（0/1/2 三档），**没有任何消费者读过它**
    #        （render_solution 还不存在，prober 只是透传）
    #      · 试过一条规则"只有公理与定义可跳"，按它核 58 条里 42 条对不上（72%），
    #        而且它会让 **SAS 可跳** —— 教材里 SAS 确实是公理（Axiom_1.2.2），
    #        可它恰恰是全等证明里最该点名的那一条
    #    ⟹ 规则与 kind 不是一个维度。等 render_solution 真做出来、
    #      有了真实消费者能拿它试，再定。
    #
    #    ⚠️ 另外别把它与【跳步检测】混为一谈。跳步是规则检查的活 ——
    #      一步的前提对不上定理的 premise，规则检查直接报"缺 X"。
    #      真正的漏洞在 `by algebra`:规则检查对内建依据直接 continue、整个跳过检查，
    #      而它是 bench 里用量最大的一条（27 处 / 14 条脚本）。

    ref: str = ""
    witness: str = ""                                # 一段构造序列（DSL 文本）
    proof: str = ""                                  # 官方证明（DSL 文本）。只有 kind=theorem 该有
    #                                                  继承 witness 时，这里是【拼接后】的全文，见 _inherit_witness
    proof_body: str = ""                             # .thm 里 proof 段的原文（继承时 ≠ proof）
    premise_src: list = field(default_factory=list)  # premise 各条的原文，与 premise 一一对应
    conclude_src: list = field(default_factory=list)  # conclude 各条的原文，与 conclude 一一对应
    #: 结论的表达式良定义条件里前提推不出的那些（lib/wfd.py；docs/36 §5.2）。
    #: 不进 premise（不参与 counter、不改调用方的前提匹配），但是定理的真前提：
    #: 前提模式下注入证明（`domain wN : …`），调用方由规则检查自动卸掉，Lean 导出为前提。
    wfd: list = field(default_factory=list)          # [frozenset({X, Y}), …]
    counter: list = field(default_factory=list)      # 去掉哪几条前提
    counter_via: dict = field(default_factory=dict)  # 前提 → 定向退化构造（见 counter）
    chapter: int = 0
    line: int = 0
    source: str = ""
    draw: str = ""                                   # 可视化提示：`tri(A,B,C), …` 或 `none`（见 FIELDS["draw"]）


class TheoremError(Exception):
    pass


#: 字段表 —— **这里是格式的唯一权威**。
#: 名字 → (类型, 必填?, 谁读, 说明)
#: `lib/theorems/README.md` 的字段表由 scripts/gen_theorem_format.py 从这里生成，
#: check_all.sh 会验它没过期。三处副本必然漂移 —— docs/04 的草案就漂过:
#: 用了已退役的定理名、counter 写成 `premise - cong(...)`（真语法不是这样）、
#: 漏了 chapter。
FIELDS = _record({
    "premise":  ("content", True,  "规则检查", "前提模式。大写字母是模式变量"),
    "conclude": ("content", True,  "规则检查", "结论模式。可以多条"),
    "witness":  ("block",   True,  "陈述自验", "一段构造序列，是定理位形的【唯一】出处（陈述自验、counter、证明、可视化共用）。"
                 "**每条实质前提用 given 单独写一行**，或由与它恰好等价的构造实现（闸④ 判定）"),
    "objects":  ("block",   False, "声明", "纯参数类型声明块（无构造/约束，用于 OMathGeo 开源版替代 witness）"),
    "proof":    ("block",   False, "证明检查",
                 "**官方证明**（一段解题脚本）。只有 `kind: theorem` 该有 —— "
                 "公理与定义没有证明，强求会逼出假证明。"
                 "**依赖图从这里【抽】出来** —— 没有 requires 字段，"
                 "先修关系跑 lib/theorems/proofs.py 就有。"
                 "**不重写构造**：只写辅助对象、EXTRA_GIVENS 里声明为 narrowing 的 given、"
                 "prove 与 step，加载时自动拼上 witness（_inherit_witness）"),
    "counter":  ("list",    True,  "陈述自验",
                 "去掉哪条前提。必须确实是本定理的前提。"
                 "非退化型前提（`ncoll` 等）删掉了随机采样照样满足，"
                 "要跟一段 `via { … }` 把退化实例【构造】出来"),
    "name_zh":  ("scalar",  False, "人", "已弃用：中文名在 i18n/zh/<id>.yaml，经 theorem_text() 读取。字段保留只为兼容旧稿与翻译流水线产出"),
    "template": ("scalar",  False, "人", "已弃用：陈述话术在 i18n/<locale>/<id>.yaml，经 theorem_text() 读取。字段保留只为兼容旧稿与翻译流水线产出"),
    "topic":    ("list",    True,  "检索", "主题（圆 / 全等 / 面积…），闭集见 TOPICS。"
                 "**学段与考试范围不在这里** —— 那是 `sets/*.set` 的事"),
    "kind":     ("scalar",  True,  "陈述自验/证明", "`axiom` 公理 · `definition` 定义 · "
                 "`theorem` 定理。**只有进了 basic 的 theorem 必须有官方证明**"
                 "（docs/18 §4.1）；非 basic 条目的来源准入标准见 docs/18 §4.3"
                 "（GeoCoq 信任边界，2026-09-22 修订），不是『陈述自验通过即可』"),
    "ref":      ("scalar",  False, "人", "仅记录尚未迁入集合来源注释的证明基础依据。"
                 "Larson 来源在 `sets/basic.set`，Leonard 来源在 `sets/classical.set`，"
                 "GeoCoq/LeanEuclid 来源在 `sets/implicit.set`；不要在 theorem ref 重复登记。"
                 "保留的 `hartshorne=` / `euclid=` 仅用于证明基础或官方证明来源，"
                 "分别由 `scripts/audit_refs.py` 与 `scripts/audit_proofs.py` 核对。"),
    "chapter":  ("int",     False, "人", "已弃用：章号不再写入 .thm，教材来源记录在 sets/*.set 注释。字段保留只为兼容旧稿"),
    "draw":     ("scalar",  False, "可视化",
                 "**只给动画生成器看，不进证明、不影响检查。** 显式声明底图画什么，逗号分隔："
                 "`seg(A,B)` 线段、`ray(O,A)` 从 O 出发经过 A 的射线、`line(A,B)` 直线、"
                 "`tri(A,B,C)` 三角形的三条边；写 `none` 表示不补任何三角形。"
                 "声明的射线 / 直线是这条载线上唯一的底层对象，证明里落在它上面的 `line(P, Q)` 引用都高亮它；"
                 "证明引用的线段（`seg`、`|AB|`、三角形的边）没列出时照样画。"
                 "写了这个字段，生成器就不再按「`ncoll` ⟹ 三角形」自动补边（那条启发式会把纯非退化条件"
                 "也画成三角形）；没写则保持原来的自动补边。例：`draw : ray(P, X), ray(P, Y), seg(X, Y)`"),
    "source":   ("scalar",  False, "内部", "文件名，加载时自动填"),
})

#: `kind` 的闭集。**只有 theorem 需要官方证明** ——
#: 公理与定义没有证明，强求会逼出假证明，那比没有更糟。
KINDS = {"axiom", "definition", "theorem"}

# ══════════════════════════════════════════════════════════════
# 三本参照系的分工 —— 定了，别再逐次重推
# ══════════════════════════════════════════════════════════════
#
# 三个问题**互相正交**，各归各的书。这正是 `kind` ⊥ `set` 的由来:
#
#   ① 证明怎么写、定理之间依赖谁      → **Leonard**
#        proof: 段照抄教材原证;依赖图按教材的先后。
#        编号注释在 `sets/classical.set`，产品可对学生说明教材对应条目。
#
#   ② 要不要证明（axiom / definition / theorem）→ **Hartshorne**
#        `kind` 跟它。它把 Euclid 的公设与 Hilbert 的公理并排讲透，
#        是三本里唯一把"什么必须假设、什么可以证"讲清楚的。
#        ⚠️ 曾经跟 Leonard —— 但 Leonard 是一本 reader，公理体系默认掉了，
#          对我们那 19 条 ref=unknown **根本没有意见**，规则在那里是空的。
#
#   ③ 中学口径下能不能直接用          → **Larson**
#        `sets/basic.set` 跟它。Larson 是 Birkhoff/SMSG 一脉的美国中学
#        主流课本，Postulate/Theorem/Corollary 全编了号 ——
#        **在 Larson 里出现的定理，进 basic。**
#        ⚠️ 曾经写的是"人教版口径"，但没有第二个口径可对照，等于没有判据。
#
# ⚠️ 为什么 ② 不跟 Larson —— 这一条我判反过一次，记下来免得再翻:
#    Larson 的地基（Postulate 1.1 Ruler / 1.3 Protractor:点↔实数）
#    与我们的引擎一致（lib/model.py 里点就是坐标对），所以一度觉得
#    `kind` 该跟它。但 `kind` 问的是【数学上要不要证】，不是
#    【我们的引擎推不推导】—— 后者是工程事实，不该冒充前者。
#    Larson 把 segment/angle addition 列为公设，是因为它面向中学生
#    不展开;Hartshorne 证明了同样的东西可以从更少的假设推出来。
#    ⟹ ② 跟 Hartshorne，③ 跟 Larson，两者不冲突:
#      一条可以是「数学上可证」(kind=theorem/definition) 而
#      「中学可直接用」(在 basic 里)。
#
# ⚠️ `ref` 是**认领**，不是出处备注。不认领的后果实测过:
#    quadrilateral_angle_sum 明明就是 Leonard Theorem 1.3.10（陈述一字不差、
#    教材还有完整证明），却曾因来源未认领，被覆盖度统计算成
#    "教材有、我们没有"，差点又写一遍。当前编号注释由 classical.set 维护。
# ══════════════════════════════════════════════════════════════

#: `topic` 的闭集。不设闭集就会漂:同一个主题写成"圆"和"圆周角"两条，
#: 检索时永远差一半。与依据名是闭集是同一条理由。
TOPIC_ZH_TO_EN = {
    "三角形": "triangle",
    "等腰三角形": "isosceles_triangle",
    "直角三角形": "right_triangle",
    "全等": "congruence",
    "相似": "similarity",
    "平行": "parallel",
    "垂直": "perpendicular",
    "垂直平分线": "perp_bisector",
    "直线": "line",
    "角": "angle",
    "角平分线": "angle_bisector",
    "线段": "segment",
    "距离": "distance",
    "四边形": "quadrilateral",
    "梯形": "trapezoid",
    "平行四边形": "parallelogram",
    "正方形": "square",
    "圆": "circle",
    "圆周角": "inscribed_angle",
    "圆内接四边形": "cyclic_quadrilateral",
    "变换": "transformation",
    "面积": "area",
    "三角函数": "trigonometry",
}

TOPICS = set(TOPIC_ZH_TO_EN) | set(TOPIC_ZH_TO_EN.values())

_SCALAR = {k for k, v in FIELDS.items() if v[0] == "scalar"}
_INT = {k for k, v in FIELDS.items() if v[0] == "int"}
_LIST = {k for k, v in FIELDS.items() if v[0] == "list"}
_CONTENT = {k for k, v in FIELDS.items() if v[0] == "content"}


def parse_theorem(text, source=""):
    """读一个 .thm 文件。格式是缩进的键值块，键与解题脚本的字段同名。"""
    head = None
    fields = {}
    blocks = {"witness": [], "objects": [], "proof": []}
    cur_block = None
    open_key = None          # 引号未闭合的标量字段，下一行是它的续行

    for no, raw in enumerate(text.splitlines(), 1):
        line = raw.split("#", 1)[0].rstrip() if not raw.lstrip().startswith("#") \
            else ""
        if not line.strip():
            continue
        if not line[0].isspace():
            if not line.startswith("theorem "):
                raise TheoremError(f"{source}:{no}: 文件必须以 `theorem <id>(参数)` 开头")
            head = line[len("theorem "):].strip()
            continue
        body = line.strip()
        # 标量字段的值可以跨行：引号没闭合就继续读（template 常常两行）
        if open_key is not None:
            no0, prev = fields[open_key][-1]
            fields[open_key][-1] = (no0, prev + "\n" + body)
            if body.count('"') % 2 == 1:
                open_key = None
            continue
        # ⚠️ 块字段现在有两个（witness / proof）。判据是"下一个已知字段名出现"，
        #    不能写死成 witness —— 写死的话 proof 会被吞进 witness 里，
        #    而两段都是合法 DSL，解析不报错，只是证明悄悄跑到了 witness 上。
        if cur_block and body.split(":", 1)[0].strip() not in (
                _SCALAR | _INT | _LIST | _CONTENT | set(blocks)):
            # ⚠️ 追加【保留相对缩进】的原行，不能 strip ——
            #    解题脚本的续行规则是"缩进 且 首词不是语句关键字 ⟹ 续行"，
            #    strip 掉缩进，多行的 step 就散成两条语句，
            #    报的是"步骤 sN 缺少 by <依据>"，指向完全不相干的地方。
            #    witness 里一直没写多行步骤，所以这个坑到挂官方证明才踩到。
            blocks[cur_block].append(line.rstrip())
            continue
        if ":" not in body:
            raise TheoremError(f"{source}:{no}: 期望 `键 : 值`，读到 {body!r}")
        key, val = (x.strip() for x in body.split(":", 1))
        cur_block = key if key in blocks else None
        if cur_block:
            if val:
                blocks[cur_block].append(val)
            continue
        fields.setdefault(key, []).append((no, val))
        if key in _SCALAR and val.count('"') % 2 == 1:
            open_key = key

    if head is None:
        raise TheoremError(f"{source}: 空文件")
    tid, _, ps = head.partition("(")
    params = [p.strip() for p in ps.rstrip(")").split(",") if p.strip()]

    def _block(name):
        # 统一去掉公共缩进，保留相对缩进（续行靠它）
        import textwrap
        return textwrap.dedent("\n".join(blocks[name]))

    witness_text = _block("witness") or _block("objects")
    t = Theorem(id=tid.strip(), params=params, source=source,
                witness=witness_text, proof=_block("proof"))
    for key, items in fields.items():
        vals = [v for _no, v in items]
        no = items[0][0]
        if key in _SCALAR:
            t.__dict__[key] = vals[0].strip().strip('"')
        elif key in _INT:
            t.__dict__[key] = int(vals[0])
        elif key in _LIST:
            # ⚠️ 用顶层逗号切，不能朴素 split(",") ——
            #    counter 的值是谓词，`ncoll(A, B, C)` 会被拆成三段。
            t.__dict__[key] = [x for v in vals for x in _split_top(v)]
        elif key in _CONTENT:
            out = []
            src = []
            for v in vals:
                for part in _split_top(v):
                    src.append(part.strip())
                    try:
                        node = parse_content(part, no)
                        # 模式不排序 —— 见 predicates.canon_fact 的说明
                        _canon(node, no, _Sink(), sort=False)
                    except ParseError as e:
                        raise TheoremError(
                            f"{source}:{no}: {key} 解析失败 {part!r} —— {e}") from e
                    out.append(node)
            t.__dict__[key] = out
            if key == "premise":
                t.premise_src = src
            elif key == "conclude":
                t.conclude_src = src
        else:
            raise TheoremError(f"{source}:{no}: 未知字段 {key!r}")
    _split_counter_via(t, source)
    _compute_wfd(t, source)
    _inherit_witness(t, source)
    t.line = 1
    return t


#: 证明段里的对象声明（只取对象名，不管构造）
_DECL = re.compile(r"^\s*(?:point|line|circle|ray|segment)\s+([\w\s,]+?)\s*(?::|$)", re.M)


def _inherit_witness(t, source=""):
    """proof 段不重写定理参数对象时，前面拼上 witness 与前提 —— 构造只写一次。

    拼出来的全文是：

        <witness>                 作图：陈述自验 / 数值验算在它上面采样，可视化在它上面画
        premise h1 : <前提>       推理的出发点：定理前提，逐条一行
        domain  w1 : ¬same_point  结论的良定义条件（Theorem.wfd，lib/wfd.py）
        <proof 段>                辅助对象、prove、step

    第一条 premise 之前的一切只管作图（parser 的 `Script.figure`）：步骤不能引用
    witness 的构造与 given，只能引用 premise / domain、证明里的辅助构造与更早的步骤
    （例外：由参数确定的辅助对象，见 parser._figure_names）。这样证明用到的假设
    恰好是定理陈述，witness 写强了也不会混进推理（docs/36 §11.4）。

    判据是机械的：proof 段声明了任何一个定理参数 ⟹ 旧写法（自带整套构造），
    原样保留；一个都没声明 ⟹ 继承。`t.proof` 是拼接后的全文，所以下游
    （proofs.check_one、结构检查、可视化）一律不用改；`t.proof_body` 留原文。
    """
    t.proof_body = t.proof
    if not t.proof or not t.witness:
        return
    declared = {n.strip() for m in _DECL.finditer(t.proof) for n in m.group(1).split(",")}
    if declared & set(t.params):
        return
    t.proof = t.witness.rstrip("\n") + "\n" + statement_lines(t) + t.proof


def statement_lines(t):
    """witness 之后、proof 段之前插入的陈述行：premise 与 domain（转写流水线的种子也用它）。"""
    return premise_lines(t) + domain_lines(t)


def _used_ids(t):
    """证明段与 witness 里已经用掉的 id（step / given / case），编号时避开。"""
    return set(re.findall(r"\b(?:step|given|case)\s+([A-Za-z_][\w']*)",
                          (t.proof_body or "") + "\n" + (t.witness or "")))


def _numbered(prefix, n, used):
    out, k = [], 0
    for _ in range(n):
        k += 1
        while f"{prefix}{k}" in used:
            k += 1
        out.append(f"{prefix}{k}")
    return out


def premise_ids(t):
    """每条 premise 的 id（与 t.premise 一一对应）：按陈述里的顺序编号 h1, h2, …

    编号属于定理陈述，不借 witness 里 given 的名字 —— witness 只管作图和给对象命名，
    推理引用的是陈述本身（Lean 导出也按这个编号）。与证明 / witness 已用的 id 撞名时顺延。
    """
    return _numbered("h", len(t.premise), _used_ids(t))


def _compute_wfd(t, source=""):
    from lib.dsl.proposition import encode
    from lib.wfd import theorem_wfd
    try:
        t.wfd = theorem_wfd([encode(p) for p in t.premise], [encode(c) for c in t.conclude])
    except ValueError as e:
        raise TheoremError(f"{source}: {e}") from e


def domain_ids(t):
    """结论良定义条件的 id：w1, w2, …（与证明 / witness / premise 已用的 id 撞名时顺延）。"""
    return _numbered("w", len(t.wfd), _used_ids(t) | set(premise_ids(t)))


def domain_lines(t):
    from lib.wfd import as_text
    return "".join(f"domain {fid} : {as_text(p)}\n" for fid, p in zip(domain_ids(t), t.wfd, strict=True))


def premise_lines(t):
    return "".join(f"premise {fid} : {src}\n"
                   for fid, src in zip(premise_ids(t), t.premise_src, strict=True))


def strip_witness_prefix(witness, proof):
    """_inherit_witness 的逆操作：完整证明脚本 → .thm 里该存的 proof 段。

    转写流水线的 proof 阶段以 witness 原文为种子，模型交回的是"witness + 辅助对象 + 步骤"
    的完整脚本。收录时去掉 witness 前缀，加载时再拼回来。

    比较只看代码（忽略空行、纯注释行、行尾注释、空白差异）。前缀对不上 ⟹ 模型改了
    witness，返回 (原文, False)，交人工审：要么退回，要么作为不继承的旧写法收录并写明理由。
    """
    def norm(ln):
        return re.sub(r"\s+", " ", ln.split("#", 1)[0]).strip()
    want = [norm(ln) for ln in (witness or "").splitlines() if norm(ln)]
    lines = proof.splitlines()
    if not want:
        return proof, False
    i = k = 0
    while i < len(lines) and k < len(want):
        code = norm(lines[i])
        if code:
            if code != want[k]:
                return proof, False
            k += 1
        i += 1
    if k < len(want):
        return proof, False
    # 种子里 witness 之后紧跟加载器生成的 premise / domain 行（statement_lines），一并去掉
    while i < len(lines) and (not norm(lines[i]) or re.match(r"\s*(premise|domain)\b", lines[i])):
        i += 1
    return "\n".join(lines[i:]).strip("\n") + "\n", True


#: counter 里的定向退化子句：`<前提> via { <构造>; <构造>; … }`
_VIA = re.compile(r"\s+via\s*\{(.*)\}\s*$", re.I | re.S)


def _split_counter_via(t, source):
    """把 counter 拆成【前提】与【定向退化构造】两半。

    ── 为什么需要 via ────────────────────────────────────────

    counter 原本只有一种做法:把 witness 里含该前提的行删掉、重新采样，
    要求至少一组实例上结论垮掉。这对**解集是零测集**的前提有效
    （删掉 `perp` 那条 given，随机的线几乎必然不垂直）。

    但对**非退化型**前提无效 —— `ncoll(A,B,C)` 的反面是"三点共线"，
    那是【零测集】，删掉约束后随机采样几乎必然还是不共线，
    永远采不到反例。于是陈述自验报"去掉前提后结论仍处处成立"，
    把一条前提写得完全正确的定理判成 fail。

        ⟹ 零测集的前提，靠"删了重采"验;
          零测集的**反面**，只能靠【把退化实例构造出来】验。

    写法:

        counter : ncoll(A, B, C) via { point A, B; point C : point_on_line(line(A,B)) }

    via 里的构造行按 `;` 分隔，**替换**掉被删的那一行（位置不变，
    这样后面引用它的构造仍在其后）。
    """
    if not t.counter:
        return
    prem, via = [], {}
    for c in t.counter:
        m = _VIA.search(c)
        if not m:
            prem.append(c)
            continue
        head = c[:m.start()].strip()
        lines = [x.strip() for x in m.group(1).split(";") if x.strip()]
        if not lines:
            raise TheoremError(
                f"{source}: counter {head!r} 的 via 是空的 —— "
                f"要写出把退化实例造出来的构造行，否则与不写 via 没区别")
        prem.append(head)
        via[head] = lines
    t.counter, t.counter_via = prem, via


def _key(node):
    """内容节点的比较键。"""
    return json.dumps(encode(node), sort_keys=True, ensure_ascii=False, default=str)


class _Sink:
    """_canon 要一个能收警告的对象，定理库这边不关心。"""
    warnings: list = []


def _split_top(s):
    """按顶层逗号切分 —— premise 一行可以写多条。

    ⚠️ `{}` 也要算深度:counter 的 `via { point A, B; … }` 里有顶层逗号，
    不保护的话一条 counter 会被切成好几段。
    """
    out, depth, buf = [], 0, []
    for ch in s:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == "," and depth == 0:
            out.append("".join(buf))
            buf = []
            continue
        buf.append(ch)
    if "".join(buf).strip():
        out.append("".join(buf))
    return [x.strip() for x in out if x.strip()]


SETS_DIR = THEOREM_DIR / "sets"


def list_sets():
    """有哪些定理集。"""
    return sorted(f.stem for f in SETS_DIR.glob("*.set"))


def load_set(name, lib=None):
    """按名字取【允许使用的定理集】，返回 id 集合。

    ── 为什么要有这一层 ────────────────────────────────────

    不同学段、不同教材允许用的定理不一样。初二的题不该用相似三角形，
    奥赛可以用的比中考多。而这个限制**必须发生在候选【生成时】** ——
    限制进搜索比事后筛可靠，也便宜得多（[docs/11 §三③]）。

    `probe_steps(facts, allow=load_set("basic"))` 就是全部用法。

    ── `kind` 与 `set` 是【正交】的两件事 ──────────────────

        kind   这条【要不要官方证明】—— 定理库自身相对 Leonard 教材的判断
        set    在【这份教材 / 这个学段】下，允许直接引用什么

    `definition` 恒可用；`axiom` 则必须按教学/展示策略显式进入某个集合:

    * `definition` 不是"结论"，是**语言本身**（`midpoint_def` 只是把
      "M 是中点"展开成两段相等）。限制它等于禁止使用词汇。
    * `axiom` 是公设，按定义就推不出来；教材明确列出的公理属于 `basic`，
      GeoCoq/形式基础中存在但教材以“由图可得”省略的公理属于 `implicit`。

    ⟹ 集合文件可出现 `kind: theorem` 或 `kind: axiom`，但不能出现
       `kind: definition`。定义仍是语言本身，自动可用；公理是否可用由集合
       明确控制。这样 basic 才真正表示“教材要求学生可以直接引用的定理/公理”。

    ⚠️ 定理集**管不到构造**。"过一点有且只有一条垂线"这类初中基本事实，
       在本引擎里是构造 `perp_through`（`unique`），由 build_model 直接执行，
       没有 `by` 可引。要按学段限制作图能力，需要另一份【构造白名单】——
       接口位置留着，尚未实现。见 sets/README.md。
    """
    lib = lib if lib is not None else load()
    f = SETS_DIR / f"{name}.set"
    if not f.exists():
        raise TheoremError(
            f"没有定理集 {name!r}。现有：{'、'.join(list_sets())}")
    out = set()
    for no, ln in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
        ln = ln.split("#", 1)[0].strip()
        if not ln:
            continue
        if ln == "*":
            out |= set(lib)          # full 用它 —— 新收的定理自动进来
            continue
        if ln not in lib:
            # ⚠️ 这一条是有来由的:`requires` 字段就吃过同样的亏 ——
            #    7 条边指向 `congruent_definition` 这种根本不存在的条目，
            #    而没有任何检查在验。字段写了什么不会红，除非有人去验。
            raise TheoremError(
                f"{f.name}:{no}: 定理集里的 {ln!r} 不在定理库中")
        if lib[ln].kind not in ("theorem", "axiom"):
            raise TheoremError(
                f"{f.name}:{no}: {ln!r} 的 kind 是 {lib[ln].kind!r}，"
                f"不该写进教学定理集 —— definition 是语言本身，应自动可用")
        out.add(ln)
    # 定义恒可用；公理必须由 basic/implicit 等集合显式选择。
    out |= {k for k, t in lib.items() if t.kind == "definition"}
    return out


def check_sets(lib=None):
    """所有定理集自检。返回问题列表，空表示全过。"""
    lib = lib if lib is not None else load()
    bad, sets = [], {}
    for name in list_sets():
        try:
            sets[name] = load_set(name, lib)
        except TheoremError as e:
            bad.append(str(e))
    # 声明的包含关系:basic ⊆ full
    if "basic" in sets and "full" in sets:
        extra = sets["basic"] - sets["full"]
        if extra:
            bad.append(f"basic 不是 full 的子集，多出：{sorted(extra)}")
    if "classical" in sets and "basic" in sets:
        missing = sets["basic"] - sets["classical"]
        if missing:
            bad.append(f"classical 没有包含 basic，多出缺失：{sorted(missing)}")
    return bad


def load(directory=None):
    """加载全部 .thm。id 冲突、字段缺失、依据名与内建重名都在这里挡住。"""
    d = Path(directory or THEOREM_DIR)
    out = {}
    for f in sorted(d.glob("*.thm")):
        t = parse_theorem(f.read_text(encoding="utf-8"), source=f.name)
        if t.id in out:
            raise TheoremError(f"{f.name}: 定理 id {t.id!r} 重复")
        if R.is_builtin(t.id):
            raise TheoremError(
                f"{f.name}: {t.id!r} 与内建依据重名。内建的是检查器自带的算子"
                f"（algebra / cases / straight_angle…），不该在定理库里再写一份")
        if not t.premise or not t.conclude:
            raise TheoremError(f"{f.name}: premise 与 conclude 都不能为空")
        if t.kind not in KINDS:
            raise TheoremError(
                f"{f.name}: kind={t.kind!r} 不在闭集 {sorted(KINDS)} 里")
        if not t.topic:
            raise TheoremError(f"{f.name}: topic 不能为空")
        if t.proof and t.kind != "theorem":
            raise TheoremError(
                f"{f.name}: kind={t.kind} 不该有 proof —— "
                f"公理与定义没有证明，写一段出来就是假证明")
        bad_topic = [x for x in t.topic if x not in TOPICS]
        if bad_topic:
            raise TheoremError(
                f"{f.name}: topic {bad_topic} 不在闭集里。"
                f"要么用已有的，要么把新主题加进 lib/theorems/__init__.py 的 TOPICS —— "
                f"不设闭集主题就会漂，检索时永远差一半")
        # counter 必须【确实是某条前提】，否则它验的是别的东西 ——
        # 而陈述自验的全部意义就是"去掉这条前提后结论应当垮掉"。
        prem_keys = {_key(n) for n in t.premise}
        for c in t.counter:
            try:
                node = parse_content(c, 0)
                # 与 premise 的解析保持一致：模式节点不做排序规范化。
                _canon(node, 0, _Sink(), sort=False)
            except ParseError as e:
                raise TheoremError(f"{f.name}: counter {c!r} 解析失败 —— {e}") from e
            if _key(node) not in prem_keys:
                raise TheoremError(
                    f"{f.name}: counter {c!r} 不是本定理的前提。"
                    f"counter 的语义是【去掉这一条前提】，指向别处就验不了什么")
        if not t.witness:
            raise TheoremError(
                f"{f.name}: 缺 witness。没有 witness 就没法用陈述自验验它自己 —— "
                f"而定理库是全系统唯一没有验证器的信任根")
        out[t.id] = t
    return out


THEOREMS = None


def get(tid):
    global THEOREMS
    if THEOREMS is None:
        THEOREMS = load()
    return THEOREMS.get(tid)


#: `list_theorems` 返回的字段。**不含 premise / conclude / witness / proof /
#: counter** —— 那几个是陈述自验自验用的，不是给"挑一条依据"用的。
_BRIEF = ("id", "name_zh", "template", "topic", "kind", "ref", "chapter",
          "canonical_id", "role", "shape")


def _pred_names(node):
    """收集内容节点里出现过的全部谓词名。

    ⚠️ 不能只读 `node["pred"]` —— 节点可能套 `and` / `not` 这类包装，
       写死顶层就会漏。这里递归 dict 的 value 与 list 的元素，
       只在 `kind == "pred"` 处收名字，所以 `["len", ["seg", "A", "B"]]`
       这种项不会被误当谓词。

    ⚠️ 不借 `lib/checker/l2.py` 的 `_render` —— 那个模块反过来
       `from lib.theorems import load`，import 会成环。就地写一份短的。
    """
    if isinstance(node, Mapping):
        out = {node["pred"]} if node.get("kind") == "pred" else set()
        for v in node.values():
            out |= _pred_names(v)
        return out
    if isinstance(node, (list, tuple)):
        out = set()
        for x in node:
            out |= _pred_names(x)
        return out
    return set()


def _closed(v, field, closed):
    """把「单个字符串或一串字符串」归一成集合，并按闭集校验。

    ⚠️ 不在闭集里就**抛**，不静默返回空 —— 与 `load()` 里 `bad_topic` 同一条
       原则。静默的话，`topic="面积计算"` 这种拼错会表现为"库里没有这类定理"，
       而调用方（LLM）拿到空结果的反应恰恰是**自己编一个依据名**，
       正是这个工具要堵的那类错误。
    """
    vals = {v} if isinstance(v, str) else set(v)
    bad = sorted(vals - closed)
    if bad:
        raise TheoremError(
            f"{field} {bad} 不在闭集里。可用的：{'、'.join(sorted(closed))}")
    return vals


def list_theorems(topic=None, pred=None, allow=None, lib=None):
    """按 `{topic, pred, allow}` 查定理库 —— **`by` 的取值闭集由它给定**。

        list_theorems(pred="simtri")            # 想断言相似，能引哪几条
        list_theorems(topic="面积", allow="basic")

    ── 它解决的是哪个方向的问题 ────────────────────────────

    LLM 写步骤时手上已经有【要断言的那条事实】，缺的只是 `by` 填什么。
    查不到就会瞎编依据名 —— 而依据名张冠李戴是 [docs/06 §二] 列的四类
    典型错误之一。反过来的方向（"手上有这些事实，能推出什么"）是
    `probe_steps` 的活，不在这里。

    ⚠️ 所以 `pred` 匹配的是 **conclude**，不是 premise。返回的每一条都
       【真能推出】那条事实;只在 premise 里提到 `simtri` 的定理
       （相似 ⟹ 对应边成比例）对一个断言 `simtri` 的步骤是**错的依据**，
       按 conclude 过滤正好把它排掉。

    ── 三个维度的分工 ──────────────────────────────────────

        topic   主题（TOPICS 闭集）。**结论是 `eq` 的 42 条没有谓词可匹配**
                （面积、角度和、勾股那一批），由这一维覆盖 ——
                实测它们按 topic 最大桶 10 条，与 pred 各桶（2–18）同量级。
                ⟹ 不为项头（len / ang / area / arc）另造一张闭集:
                  仓库里没有这张表，新造一份手维护的闭集正是
                  sets/README 反复警告的那种漂移源。
        pred    结论谓词（PREDICATES 闭集）。`pred="simtri"` 把 120 收到 4
        allow   允许使用的定理集

    ⚠️ **学段 / 考试范围只由集合表达，没有 `grade` 参数。** `allow` 与
       `probe_steps(allow=...)` 吃同一种值（id 集合），也接受 `"basic"`
       这种集合名（内部转 `load_set`）。两边分叉的话，"初二不许用相似"
       这条限制就会有两份实现、迟早对不上。

    三个条件之间是 AND，都不给就是全库（含 axiom / definition ——
    它们同样是合法的 `by` 取值）。
    """
    global THEOREMS
    if lib is None:
        if THEOREMS is None:
            THEOREMS = load()
        lib = THEOREMS
    out = lib
    if allow is not None:
        ids = load_set(allow, lib) if isinstance(allow, str) else set(allow)
        out = {k: t for k, t in out.items() if k in ids}
    if topic is not None:
        want = _closed(topic, "topic", TOPICS)
        out = {k: t for k, t in out.items() if want & set(t.topic)}
    if pred is not None:
        want = _closed(pred, "pred", set(P.PREDICATES))
        out = {k: t for k, t in out.items() if want & _pred_names(t.conclude)}
    registry = theorem_registry_metadata()
    rows = []
    for tid, t in sorted(out.items()):
        meta = registry.get(tid, {})
        tt = theorem_text(tid, "zh", t)
        row = {f: getattr(t, f) for f in _BRIEF[:7] if f not in ("name_zh", "template")}
        row.update(name_zh=tt.name, template=tt.template)
        row.update({
            "canonical_id": meta.get("canonical_id", tid),
            "role": meta.get("role", t.kind),
            "shape": meta.get("shape", ""),
        })
        rows.append(row)
    return rows


def main():
    try:
        lib = load()
    except TheoremError as e:
        print(f"❌ {e}")
        return 1
    if not lib:
        print("定理库为空")
        return 0
    print(f"✅ {len(lib)} 条定理已加载")
    for tid, t in sorted(lib.items()):
        print(f"   {tid:46s} 前提 {len(t.premise)}  结论 {len(t.conclude)}  "
              f"counter {len(t.counter)}  {theorem_text(tid, 'zh', t).name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
