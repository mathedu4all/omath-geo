#!/usr/bin/env python3
"""解题脚本解析器:DSL 文本 → IR。

    from lib.dsl.parser import parse
    script = parse(open("bench/textbook/Theorem_1.2.6.txt").read(), name="...")

两个方向唯一共用的部件:校验管线读 `steps` 与 `facts`,绘制管线读 `construction`。

语法见 [10-dsl-grammar.md](../../docs/10-dsl-grammar.md)
那一篇的词汇表由
`lib/dsl/{predicates,constructions,rules}.py` 生成,本模块直接查那三张登记表,
不另存一份 —— 词表只能有一处权威。

── §七 要求解析器做到的五条,逐条落实在哪 ────────────────────────

    ① 逐行报错，带行号与建议        ParseError(line, msg, hint)
    ② 依据名是闭集，未知做建议       _check_rule()，difflib 给最近的
    ③ 谓词入池即规范化              predicates.canon_fact()
    ④ 等式归一到谓词                _to_predicate()
    ⑤ 多解构造缺 select 直接报错     _check_select()

再加一条 §七 没写但同样便宜的:

    ⑥ 引用了未声明的对象            符号表，构造段建立

── 两处与文档不一致，以脚本为准 ──────────────────────────────

**续行规则**。§一 说"行尾留在括号未闭合状态即可",但真实脚本里
续行处括号是闭合的:

    step s3 : area(A:B:D) / area(A:D:C) = |B-D| / |D-C|
                                                 by algebra    [s1, s2, d2]

改成:**缩进 且 首个词不是语句关键字 ⟹ 续行**。这条对 case 块也成立
(块内的行都以 step/contradiction/derive 开头,是关键字)。

**IR 里 args 用结构化,不用显示串**。[03-ir-schema.md](../../docs/03-ir-schema.md)
写的是 `"args": ["A─B", "A─C"]`。字符串好读,但检查器拿到后还得再解析一遍,
而"再解析一遍"正是引入不一致的地方。这里发出嵌套数组
(`["seg","A","B"]`),与 `predicates.py` 的项表示同构,可直接进 `canon_fact`。
显示串由渲染端按需生成。⚠️ 03 需要同步。
"""
import contextlib
import difflib
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from collections.abc import Mapping

from lib.dsl import constructions as C  # noqa: E402
from lib.dsl import predicates as P  # noqa: E402
from lib.dsl import rules as R  # noqa: E402
from lib.dsl.lexing import LexError, logical_lines
from lib.dsl.lexing import lex as logical_lex
from lib.dsl.proposition import Atom as AtomT  # noqa: E402
from lib.dsl.proposition import Content, Statement, content, encode
from lib.dsl.proposition import record as _record


class ParseError(Exception):
    def __init__(self, line, msg, hint=""):
        self.line, self.msg, self.hint = line, msg, hint
        super().__init__(f"第 {line} 行: {msg}" + (f"\n         → {hint}" if hint else ""))


def lex(s, line):
    try:
        return logical_lex(s, line)
    except LexError as exc:
        raise ParseError(exc.line, exc.message) from exc


# ──────────────────────────────────────────────────────────────
# 二、内容(谓词 / 等式 / 量表达式)
# ──────────────────────────────────────────────────────────────

#: 关系符。**每个意思只留一种写法**（简洁与可读第一）——
#: 没有 == / != / >= / <= / <=> 这些 ASCII 替身。
RELOPS = {"=": "eq", ">": "gt", "<": "lt", "≥": "ge", "≤": "le", "≠": "ne"}


class _Cursor:
    def __init__(self, toks, line):
        self.t, self.i, self.line = toks, 0, line

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else (None, None)

    def at(self, val, k=0):
        return self.peek(k)[1] == val

    def take(self, val=None):
        kind, tv = self.peek()
        if tv is None:
            raise ParseError(self.line, f"语句不完整，期望 {val or '更多内容'}")
        if val is not None and tv != val:
            raise ParseError(self.line, f"期望 {val!r}，读到 {tv!r}")
        self.i += 1
        return tv

    @property
    def done(self):
        return self.i >= len(self.t)


def _split_args(cur):
    """按顶层逗号切分实参，返回每段的 token 列表。"""
    args, depth, buf = [], 0, []
    while not cur.done:
        k, v = cur.peek()
        if v in "([" :
            depth += 1
        elif v in ")]":
            if depth == 0:
                break
            depth -= 1
        elif v == "," and depth == 0:
            args.append(buf)
            buf = []
            cur.i += 1
            continue
        buf.append((k, v))
        cur.i += 1
    if buf:
        args.append(buf)
    return args


def _parse_object(cur):
    """整段实参是一个几何对象时返回它，否则 raise。"""
    k, v = cur.peek()
    # ⚠️ ∠ 无向 ∈[0,180]，∡ **有向** ∈[0,360)（逆时针 ba→bc）——
    #    两个不同的量，故两个记号。见 model.py 的 _cs_angle / _cs_dang:
    #    它们逐字相同，只差 sin 上的一个 Abs。
    if v in ("∠", "∡"):
        tag = "ang" if v == "∠" else "dang"
        cur.take()
        a = cur.take()
        cur.take(":")
        b = cur.take()
        cur.take(":")
        c = cur.take()
        return [tag, a, b, c]
    if v == "⊙":
        cur.take()
        return ["circ", cur.take()]
    if k == "name":
        n = cur.take()
        if cur.at("("):                       # 函数/构造调用
            cur.take("(")
            args = [_parse_arg(a, cur.line) for a in _split_args(cur)]
            cur.take(")")
            return [n] + args
        if cur.at("-"):                       # 线段 A-B
            cur.take("-")
            return ["seg", n, cur.take()]
        if cur.at(":"):                       # 三角形 A:B:C / 多边形 A:B:C:D…
            pts = [n]
            while cur.at(":"):
                cur.take(":")
                pts.append(cur.take())
            # 三点仍叫 tri（congtri / simtri 的类型标注认它）；
            # 四点及以上叫 poly —— area() 要用。
            #
            # ⚠️ 为什么需要它:正方形的面积只能写成 area(ABDE)（命名对象），
            #    而定理库的 premise / conclude 是【模式】，里面没有命名对象,
            #    只有模式变量。square_property_area 因此根本陈述不出来。
            #    _area() 本来就是鞋带公式、对任意点数通用，缺的只是写法。
            return ["tri", *pts] if len(pts) == 3 else ["poly", *pts]
        return ["ref", n]                     # 裸标识符，留给符号表解析
    raise ParseError(cur.line, f"这里期望一个几何对象，读到 {v!r}")


def _parse_expr(cur):
    node = _parse_term(cur)
    while cur.peek()[1] in ("+", "-"):
        op = cur.take()
        node = ["+" if op == "+" else "-", node, _parse_term(cur)]
    return node


def _parse_term(cur):
    node = _parse_unary(cur)
    while cur.peek()[1] in ("*", "/"):
        op = cur.take()
        node = [op, node, _parse_unary(cur)]
    return node


def _parse_unary(cur):
    if cur.at("-"):
        cur.take()
        return ["neg", _parse_unary(cur)]
    node = _parse_atom(cur)
    if cur.at("^"):
        cur.take()
        node = ["^", node, _parse_unary(cur)]
    return node


def _parse_atom(cur):
    k, v = cur.peek()
    if k == "num":
        cur.take()
        return ["num", float(v) if "." in v else int(v)]
    if v == "(":
        cur.take("(")
        n = _parse_expr(cur)
        cur.take(")")
        return n
    if v == "|":                              # |A-B| 线段长
        cur.take("|")
        inner = _parse_expr(cur)
        cur.take("|")
        return ["len", inner]
    return _parse_object(cur)


def _parse_arg(toks, line):
    """一段实参：先当几何对象试，整段吃掉才算；否则当量表达式。

    这样就不必为 `A-B`（线段）与 `a - b`（减法）做前瞻 ——
    线段永远是【整段实参】，不会出现在算术子式里（长度一律写 |A-B|）。
    """
    cur = _Cursor(toks, line)
    try:
        node = _parse_object(cur)
        if cur.done:
            return node
    except ParseError:
        pass
    cur = _Cursor(toks, line)
    node = _parse_expr(cur)
    if not cur.done:
        raise ParseError(line, f"实参没读完，剩下 {cur.peek()[1]!r}")
    return node


def parse_content(text, line):
    """一条语句的 <内容>：谓词 / 等式 / 合取 / 双条件。"""
    if re.match(r"\s*exists\b", text):
        match = re.fullmatch(r"\s*exists\s*\(([^()]*)\)\s*:\s*(.+)", text, re.S)
        if not match:
            raise ParseError(line, "存在命题写作 exists (point O, circle W) : 命题体")
        bindings = []
        for item in match[1].split(","):
            pair = item.strip().split()
            if len(pair) != 2:
                raise ParseError(line, "每个存在绑定必须写对象类型和名字")
            bindings.append((pair[1], pair[0]))
        try:
            return _record({"kind": "exists", "bindings": bindings,
                            "body": parse_content(match[2], line)})
        except (ValueError, TypeError) as error:
            raise ParseError(line, str(error)) from error
    toks = lex(text, line)
    if not toks:
        raise ParseError(line, "内容为空")

    # ⟺ 优先级最低
    for i, (_k, v) in enumerate(toks):
        if v == "⟺":
            return _record({"kind": "iff",
                    "left": parse_content(_render(toks[:i]), line),
                    "right": parse_content(_render(toks[i + 1:]), line)})

    # ∨ 次之，再是 ∧
    for sym, kind in (("∨", "or"), ("∧", "and")):
        parts, depth, buf = [], 0, []
        for k, v in toks:
            if v in "([":
                depth += 1
            elif v in ")]":
                depth -= 1
            if v == sym and depth == 0:
                parts.append(buf)
                buf = []
                continue
            buf.append((k, v))
        parts.append(buf)
        if len(parts) > 1:
            return _record({"kind": kind,
                    "parts": [parse_content(_render(p), line) for p in parts]})
        toks = parts[0]
    if toks and toks[0][1] == "¬":
        return _record({"kind": "not", "inner": parse_content(_render(toks[1:]), line)})

    # 关系式:在顶层找关系符
    depth = 0
    for i, (_k, v) in enumerate(toks):
        if v in "([":
            depth += 1
        elif v in ")]":
            depth -= 1
        elif v in RELOPS and depth == 0:
            lhs = _parse_arg(toks[:i], line)
            rhs = _parse_arg(toks[i + 1:], line)
            return _to_predicate(RELOPS[v], lhs, rhs, line)

    # 剩下的必须是一个谓词调用。
    # ⚠️ 限定词写进实参列表：`para(line(A,B), line(C,D), mode:strict)`。
    #    `_parse_object` 会把 `mode:strict` 误读成两点几何对象（poly），
    #    所以在 token 层先把 `key:value` 形式的实参分离出来，
    #    剩下的才交给 `_parse_arg` 按几何对象解析。
    cur = _Cursor(toks, line)
    if cur.peek()[0] != "name":
        raise ParseError(line, f"这里期望一个谓词，读到 {cur.peek()[1]!r}")
    pred_name = cur.take()
    if not cur.at("("):
        raise ParseError(line, f"谓词 {pred_name!r} 后应接 ( 参数")
    cur.take("(")
    args, qualifiers = [], {}
    for seg in _split_args(cur):
        if _looks_like_qualifier(seg):
            k = seg[0][1]
            v = seg[2][1]
            if k in qualifiers:
                raise ParseError(line, f"限定词 {k!r} 重复给出")
            qualifiers[k] = v
        else:
            args.append(_parse_arg(seg, line))
    cur.take(")")
    if not cur.done:
        raise ParseError(line, f"内容没读完，剩下 {cur.peek()[1]!r}")
    # ⚠️ 未知键/值在这里按登记表报清晰错误，而不是让 canon 阶段报"解包错误"。
    if qualifiers:
        try:
            P.validate_qualifiers(pred_name, qualifiers)
        except KeyError as e:
            raise ParseError(line, str(e)) from e
        except ValueError as e:
            raise ParseError(line, str(e)) from e
    node = _record({"kind": "pred", "pred": pred_name, "args": args})
    if qualifiers:
        node["qualifiers"] = qualifiers
    return node


def _looks_like_qualifier(seg):
    """一段实参 token 是否为 `key:value` 形式的限定词。

    ⚠️ 只要形状是 `name : name`（3 个 token）就当候选 ——
    现有的几何对象实参里没有两点的 `A:B` 形态（congtri 用 `A:B:C` 五点，
    coll/between/cyclic 用裸点名），所以这个形状可以安全地判给限定词。
    key/value 是否合法【不在这里】判 —— 拿到谓词名后由
    `P.validate_qualifiers` 按登记表校验，才能报出"未知键/值"而不是
    "参数解包错误"。
    """
    if len(seg) != 3:
        return False
    (k0, v0), (k1, v1), (k2, v2) = seg
    return k0 == "name" and v1 == ":" and k2 == "name"


def _render(toks):
    return " ".join(v for _, v in toks)


def _flatten(node, op):
    """把 a+b+c 这样的链拍平成一层。`-` 先转成 `+ neg`。"""
    if not (isinstance(node, (list, tuple)) and node and node[0] in (op, "-")):
        return [node]
    if node[0] == "-" and op == "+":
        return _flatten(node[1], op) + [["neg", x] for x in _flatten(node[2], op)]
    if node[0] != op:
        return [node]
    return _flatten(node[1], op) + _flatten(node[2], op)


def norm_expr(node):
    """量表达式的规范形。

    `+` 与 `*` 可交换，所以操作数要排序 —— 否则
    `∠A+∠B+∠C = 180` 与 `∠A+∠C+∠B = 180` 字面不同，
    结构检查会判成"目标不是任何一步的结论"（Theorem_1.3.3 就撞了）。
    这与谓词规范形是同一条原则，只是当初只做了谓词那一半。
    """
    if not isinstance(node, (list, tuple)) or not node:
        return node
    if node[0] in ("+", "*"):
        parts = sorted((norm_expr(x) for x in _flatten(node, node[0])),
                       key=lambda v: json.dumps(encode(v), sort_keys=True,
                                                ensure_ascii=False))
        out = parts[0]
        for x in parts[1:]:
            out = [node[0], out, x]
        return out
    if node[0] == "-":
        return norm_expr(["+", node[1], ["neg", node[2]]])
    return [node[0]] + [norm_expr(x) for x in node[1:]]


def _to_predicate(rel, lhs, rhs, line):
    lhs, rhs = norm_expr(lhs), norm_expr(rhs)
    """④ 等式归一到谓词。

    `∠1 = ∠2` → eqangle，`|A-B| = |C-D|` → cong；
    非二元相等的等式保留为等式（§七 第 4 条）。
    """
    if rel == "ne":
        # a ≠ b 就是 ¬(a = b)。这样 `C ≠ D`、`|A-B| ≠ 0` 都能写，
        # 而 holds 里 not/eq 都是现成的，不必为不等号单开一路。
        return _record({"kind": "not", "inner": _to_predicate("eq", lhs, rhs, line)})
    if rel == "eq":
        if lhs[0] == "ang" and rhs[0] == "ang":
            return _record({"kind": "pred", "pred": "eqangle", "args": [lhs, rhs]})
        if lhs[0] == "len" and rhs[0] == "len":
            a, b = lhs[1], rhs[1]
            if a[0] == "seg" and b[0] == "seg":
                return _record({"kind": "pred", "pred": "cong", "args": [a, b]})
        return _record({"kind": "eq", "lhs": lhs, "rhs": rhs})
    # lt/le 由 canon_fact 改写成 gt/ge。_from_op 标记它来自运算符，
    # 好让 _canon 放行（函数写法才报错）。
    return _record({"kind": "pred", "pred": rel, "args": [lhs, rhs], "_from_op": True})


# ──────────────────────────────────────────────────────────────
# 三、语句
# ──────────────────────────────────────────────────────────────

DECL_KW = {"point", "line", "ray", "segment", "circle", "arc", "angle",
           "quadrilateral", "square", "transform"}
KEYWORDS = DECL_KW | {
    # `diagram` 不是合法语句；留在这里只为让逻辑行切分认得它，
    # 好给一条明确的报错，而不是把它并进上一条语句。
    "data", "given", "premise", "domain", "diagram", "prove", "find", "prove_iff", "construct", "such_that",
    "where", "step", "case", "contradiction", "derive", "admitted",
    "forward", "backward", "witness", "endwitness",
}

#: `diagram` 的报错文案。
DIAGRAM_REMOVED = (
    "`diagram` 已移除：图上读来的事实不能当作证明依据。"
    "题设里本来就有的写成 `given`；构造保证的事实直接引构造对象名；"
    "其余写成带 `by` 的证明步骤（位置推理见 docs/18 §7）")

#: id 词法,facts/steps/cases 与目标语句共用一处权威 —— GitLab #61。
ID_RE = r"[A-Za-z_][\w']*"


@dataclass
class Script:
    name: str = ""
    header: list = field(default_factory=list)      # 抬头注释
    construction: list = field(default_factory=list)
    data: list = field(default_factory=list)
    facts: dict = field(default_factory=dict)
    goals: list = field(default_factory=list)
    steps: list = field(default_factory=list)
    cases: list = field(default_factory=list)
    closure: dict = field(default_factory=dict)
    blocks: dict = field(default_factory=dict)      # forward / backward
    construction_facts: dict = field(default_factory=dict)  # 对象名 → 它保证的事实
    #: 定理前提（`premise h1 : …`）。只进规则检查的事实池，**不进模型**：
    #: 位形由前面的作图（witness）负责，前提在那上面本来就成立。
    premises: dict = field(default_factory=dict)
    #: 第一条 `premise` 之前声明的对象名与 given id —— 只用来作图，不能被步骤引用。
    #: 没有 `premise` 语句时为空（旧写法，作图与推理不分）。
    figure: list = field(default_factory=list)
    warnings: list = field(default_factory=list)
    theorem_refs: set = field(default_factory=set)  # 需要定理库提供的依据
    metadata: dict = field(default_factory=dict)   # problem/proof routing metadata

    def to_json(self):
        d = encode({name: getattr(self, name) for name in self.__dataclass_fields__})
        d["theorem_refs"] = sorted(self.theorem_refs)
        return d


def _logical_lines(text):
    """物理行 → 逻辑行。返回 (行号, 缩进, 内容)。

    续行规则见模块 docstring：缩进 且 首词不是关键字。
    注释单独收集(抬头与 d 事实说明都在注释里，是有信息的)。
    """
    lines, comments = logical_lines(text, KEYWORDS)
    return ([(line.line, line.indent, line.body) for line in lines],
            [(comment.line, comment.text) for comment in comments])


# ⚠️ `by` 也可能【出现在行首】—— `contradiction by contradicts [g1, s1]`
#    剥掉关键字后 rest 就是 "by contradicts [...]"。原先写 `\s+by\s+`，
#    要求前面有空白，于是情形结局的依据名【根本没被捕获】:
#    既不进闭集校验（乱写也不报），也不计入用量（看着像零用量）。
_BY = re.compile(r"(?:^|\s)by\s+", re.I)
_PREMS = re.compile(r"\[([^\]]*)\]\s*$")
_COVERS = re.compile(r"\s+covers\s+(.+)$", re.I)


def _split_top_level_commas(s):
    """按【顶层】逗号切分。`swap(B↔E, C↔F)` 这类带括号的参数内部的逗号不切——

    原先 `by symmetry [c2, swap(B↔E, C↔F)]` 用 `.split(",")` 硬切，
    `swap(...)` 内部的逗号被当成了前提分隔符，切出 `swap(B↔E` 和 `C↔F)`
    两条根本不存在的"前提"（bench/textbook/Theorem_1.4.2.txt 的 c3 撞上过，
    只是此前结构检查从不检查情形结局的前提列表，没人发现）。
    """
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


def _split_tail(body, line):
    """剥出 `by <rule>` 与 `[前提]` 与 `covers <依据>`，返回 (主体, rule, prems, covers)。"""
    covers = None
    m = _COVERS.search(body)
    if m:
        covers, body = m.group(1).strip(), body[:m.start()]
    prems = None
    m = _PREMS.search(body)
    if m:
        prems = [x for x in _split_top_level_commas(m.group(1)) if x]
        body = body[:m.start()]
    rule = None
    parts = _BY.split(body, maxsplit=1)
    if len(parts) == 2:
        body, rule = parts[0], parts[1].strip()
    return body.strip(), rule, prems, covers


def parse(text, name=""):
    sc = Script(name=name)
    lines, comments = _logical_lines(text)
    sc.header = [c for no, c in comments if no < (lines[0][0] if lines else 1)]

    symbols = {}          # 对象名 → 声明行
    block = None          # 当前 forward/backward
    case = None           # 当前 case
    case_indent = 0       # 当前 case 行自己的缩进，用来识别嵌套 case（#72）
    witness = None
    witness_ranges = {}

    for no, indent, body in lines:
        kw = body.split(maxsplit=1)[0]
        rest = body[len(kw):].strip()

        if kw == "witness":
            wid = rest.removesuffix(":").strip()
            if witness or block or (case and indent > 0) or not re.fullmatch(ID_RE, wid) or wid in witness_ranges:
                raise ParseError(no, "witness 块须有唯一 id，且不能嵌套或放在其他块内")
            case = None
            witness = wid
            witness_ranges[wid] = {"start": no}
            continue
        if kw == "endwitness":
            if not witness or rest:
                raise ParseError(no, "endwitness 必须关闭当前 witness 块且不带参数")
            witness_ranges[witness]["end"] = no
            witness = None
            continue
        if witness and kw not in DECL_KW | {"step", "construct", "such_that"}:
            raise ParseError(no, "witness 块只允许构造、step、construct 和 such_that")

        if kw == "diagram":
            raise ParseError(no, DIAGRAM_REMOVED)

        if kw in ("forward", "backward"):
            block, case = kw, None
            sc.blocks.setdefault(kw, {"construction": [], "facts": {}, "steps": []})
            continue

        if kw == "case":
            # docs/10 §4.5：情形不嵌套。以前嵌套写法被静默摊平成兄弟分支，父分支
            # outcome 丢成 None 且无警告，数值验算只会报指向采样的误导性错误（#72）。
            if case is not None and indent > case_indent:
                raise ParseError(
                    no, f"情形 {case['id']!r} 内不能再嵌套 case（情形不嵌套，docs/10 §4.5）",
                    "把内层分类提到顶层：两层排中律用合取条件平铺成 `P` / `¬P ∧ Q` / `¬P ∧ ¬Q`，"
                    "配 covers propositional；或用 excluded_middle 先切一支，再在反面支里 or_elim")
            case = _parse_case(rest, no, sc)
            case_indent = indent
            sc.cases.append(case)
            continue

        # 缩进回到 0 表示离开 case 块
        if indent == 0 and kw not in ("contradiction", "derive", "admitted"):
            case = None

        target = sc
        if case is not None and kw in DECL_KW:
            target = case
        elif block and kw in DECL_KW | {"given", "step"}:
            target = sc.blocks[block]

        if kw in DECL_KW:
            _parse_decl(kw, rest, no, sc, symbols, target)
        elif kw == "data":
            _parse_data(rest, no, sc, symbols)
        elif kw == "given":
            _parse_given(rest, no, sc, target)
        elif kw in ("premise", "domain"):
            _parse_premise(rest, no, sc, block, case, witness, source=kw)
        elif kw in ("prove", "find", "prove_iff", "construct"):
            _parse_goal(kw, rest, no, sc)
        elif kw in ("such_that", "where"):
            if kw == "where":
                # `where M : intersection(...)` —— 目标自带的局部构造（GAPS ㉙）。
                # ⚠️ 必须真的进构造序列，否则 build_model 不知道 M 存在，
                #    引用 M 的事实全部求值失败（数值验算报了 9 次"未建立的对象 M"）。
                sc.goals[-1]["where"] = rest
                _parse_decl("point", rest, no, sc, symbols, sc)
            else:
                if not sc.goals or sc.goals[-1].get("kind") != "construct":
                    raise ParseError(no, "such_that 必须跟在 construct 目标之后")
                if "such_that" in sc.goals[-1]:
                    raise ParseError(no, "construct 目标只能有一条 such_that；多个条件用 ∧ 合并")
                node = parse_content(rest.removeprefix(":").strip(), no)
                _canon(node, no, sc)
                sc.goals[-1]["such_that"] = node
        elif kw == "step":
            _parse_step(rest, no, sc, case, block)
        elif kw == "contradiction":
            _outcome(case, sc, no, "contradiction", rest)
        elif kw == "derive":
            _outcome(case, sc, no, "derive", rest)
        elif kw == "admitted":
            _outcome(case, sc, no, "admitted", rest)
        else:
            raise ParseError(no, f"未知语句 {kw!r}",
                             _suggest(kw, sorted(KEYWORDS)))

    if witness:
        raise ParseError(witness_ranges[witness]["start"], "witness 块缺少 endwitness")
    if witness_ranges:
        sc.metadata["witness_scopes"] = witness_ranges
        from lib.dsl.witness_scope import annotate
        annotate(sc)
    if sc.premises:
        sc.figure = _figure_names(sc)
    _resolve(sc, symbols)
    _redundant_steps(sc)
    _seal(sc)
    return sc


def _seal(value, _seen=None):
    """封存脚本里所有命题的数学内容 —— parser 的出厂检验。

    构造期（`parse_content` 补限定词、`_canon` 就地规范化）必须能写数学字段;
    出厂之后不许再写，否则 `stmt["pred"] = "ncoll"` 能把已解析的 coll
    悄悄改成 ncoll，`canon_fact_key` 跟着变。元数据不受影响。

    ⚠️ 走 `_seen` 防环 —— 同一条事实会同时挂在 facts 与 construction_facts
       等多处，且 `_resolve` 之后可能出现共享引用。
    """
    from lib.dsl.proposition import Statement
    if _seen is None:
        _seen = set()
    if id(value) in _seen:
        return value
    _seen.add(id(value))
    if isinstance(value, Statement):
        for key in value:
            _seal(value[key], _seen)
        value.seal()
    elif isinstance(value, Mapping):
        for item in value.values():
            _seal(item, _seen)
    elif isinstance(value, (list, tuple, set)):
        for item in value:
            _seal(item, _seen)
    elif hasattr(value, "__dataclass_fields__"):
        for name in value.__dataclass_fields__:
            _seal(getattr(value, name), _seen)
    return value


def _parse_decl(kw, rest, no, sc, symbols, target):
    if ":" in rest:
        names, rhs = rest.split(":", 1)
        rhs = rhs.strip()
    else:
        names, rhs = rest, ""
    names = [n.strip() for n in names.split(",") if n.strip()]

    # `free_point  constraint: ...` / `point_on_line(l, constraint: ...)`
    constraint = None
    m = re.search(r"\bconstraint\s*:\s*(.+?)\s*$", rhs)
    if m:
        constraint = m.group(1).strip()
        rhs = rhs[:m.start()].rstrip().rstrip(",").rstrip()
        # constraint 可能写在构造的括号里：point_on_line(l, constraint: ...)
        # 摘掉它之后括号会缺一半，把【正好缺的那几个】从约束末尾挪回去。
        # ⚠️ 早先写的是 constraint.rstrip(")")，那会把结尾的括号【全部】剥掉：
        #    `¬sameSide(X, C, line(A,B)))` 被削成 `¬sameSide(X, C, line(A,B`，
        #    随后解析失败、被下面的 except 静默吞掉，约束从未生效。
        need = rhs.count("(") - rhs.count(")")
        if need > 0:
            trailing = len(constraint) - len(constraint.rstrip(")"))
            take = min(need, trailing)
            if take:
                constraint = constraint[:len(constraint) - take]
            rhs += ")" * take

    select = None
    # ⚠️ 选择子可能带参数：`select: opposite(C)`、`near(B)`、`index=0`。
    #    原先用 [^,)]+ 截到 ")" 就停，把 `opposite(C)` 削成 `opposite(C` ——
    #    于是 _build_one 里 sel.startswith 还成立，但取不出参考点 C，
    #    "作在外侧"的判断整个没执行，正方形有时作到了三角形内侧。
    m = re.search(r"\b(?:select|side)\s*:\s*(\w+(?:\([^)]*\)|=\s*\w+)?)", rhs)
    if m:
        select = m.group(1).strip()
        rhs = (rhs[:m.start()] + rhs[m.end():]).replace("(,", "(").replace(", )", ")")
        rhs = re.sub(r",\s*\)", ")", rhs).rstrip().rstrip(",")

    op, args = None, []
    if rhs:
        cur = _Cursor(lex(rhs, no), no)
        node = _parse_object(cur)
        op, args = node[0], node[1:]
        if op == "ref":
            op, args = args[0], []
        # `point A : cong(A-B, A-C)` —— 冒号后是【谓词】时，它是带约束的自由点，
        # 不是构造（§4.1）。不区分的话 cong / ncoll 会被当成未登记的构造。
        if op in P.PREDICATES or op in P.ALIASES:
            if constraint:
                raise ParseError(no, f"{op!r} 已经是约束了，不能再带 constraint")
            constraint, op, args = rhs, "free_point", []

    # ㉞ `square ABDE : ...` 的"名字"其实是四个顶点。拆开，
    #    前两个是给定线段的端点（已声明），后两个是本次新产生的。
    vertices = None
    if kw in ("square", "quad") and len(names) == 1 and len(names[0]) == 4 \
            and names[0].isupper():
        vertices = list(names[0])

    for n in names:
        if vertices and n in symbols:
            pass                      # 复合构造的名字本身不占符号
        elif n in symbols:
            raise ParseError(no, f"对象 {n!r} 重复声明（首次在第 {symbols[n]} 行）")
        symbols[n] = no
        entry = _record({"op": op or "free_point", "name": n, "kind": kw, "line": no})
        if vertices:
            entry["vertices"] = vertices
            for v in vertices:
                symbols.setdefault(v, no)
        if args:
            entry["args"] = args
        if constraint:
            entry["constraint"] = constraint
        if select:
            entry["select"] = select

        # Reject malformed calls before entails functions index their arguments.
        _check_construction_arity([entry["op"], *args], no)

        # 构造保证的事实。步骤可以直接引用【对象名】，读作"因为 D 是垂足"：
        #     step s1 : ∠C:D:B = 90  by perpendicular_property_angle  [D, d1]
        # 这样就不必再把推论抄进 given —— given 恢复成纯题设。
        #
        # ⚠️ `_by_name` 按名字索引【目前已解析的】构造，只收顶层与 block
        #    （与下面 `_kinds` 同一个已知局限，见 GitLab #70：case 局部
        #    构造两处都看不见）。个别 entails（point_on_ray 回查具名射线
        #    是不是 ray_at_angle 造的）要靠它找到对方的定义。
        _by_name = {c["name"]: c for c in sc.construction}
        for b in sc.blocks.values():
            _by_name.update({c["name"]: c for c in b["construction"]})
        ent = C.entailed(entry, _by_name)
        # ⚠️ 关联谓词要按【声明的类型】分派。intersection 的 entails 只会发
        #    onLine（登记表在语法层看不出参数是直线还是圆），
        #    而 `circle w : ...` 声明时解析器【知道】w 是圆。
        #    不分派的话，定理要 onCircle(B, W) 而事实是 onLine(B, w)，
        #    语义相同、字面不同，规则检查永远合一不上。
        _kinds = {name: c.get("kind") for name, c in _by_name.items()}
        _kinds[n] = kw
        def _refname(x):
            """裸名可能是 "w"，也可能是 ["ref","w"] —— ref 包装到 _canon 才拍平。"""
            if isinstance(x, str):
                return x
            if isinstance(x, (list, tuple)) and len(x) == 2 and x[0] == "ref":
                return x[1]
            return None

        # ⚠️ ent 里的项【通常】是 (谓词名, 实参) 的裸元组 —— 下面按声明类型
        #    改判 onLine→onCircle 就是靠这个形状拆的。但否定式事实
        #    （比如 point_on_ray 要发"不在射线反方向"）没法塞进这个形状:
        #    "not" 不是谓词名，是节点种类。为它们留一个通道 ——
        #    entails 直接给一个【现成的节点 dict】，这里原样放过，
        #    不掺进 onLine→onCircle 的改判（那条改判只认谓词事实）。
        ent = [x if isinstance(x, Mapping) else (
               ("onCircle", x[1])
               if (x[0] == "onLine" and len(x[1]) == 2
                   and _kinds.get(_refname(x[1][1])) == "circle")
               else x)
               for x in ent]
        # 构造自带的 constraint 本身就是它保证的事实 ——
        # `point A : cong(A-B, A-C)` 之后不必再写 `given g1 : cong(A-B, A-C)`。
        if constraint:
            try:
                cn = parse_content(constraint, no)
            except ParseError as e:
                # 绝不静默吞掉 —— 约束没解析成，就等于它没生效，
                # 而模型会照样建得出来，只是建的是【另一个图】。
                raise ParseError(no, f"约束解析失败：{constraint!r}", str(e)) from e
            if True:
                if cn.get("kind") == "pred":
                    ent = list(ent) + [(cn["pred"], cn["args"])]
                else:
                    # 等式型 / 否定式 / 合取型约束也是构造的保证。
                    # 只认谓词的话，Theorem_3.4.1 的 given g1 就白留着了。
                    #
                    # ⚠️ 必须先 _canon —— 第一版直接 append，参数还带着
                    #    ["ref","A"] 的包装（_canon 才拍平它）。事实池里别处
                    #    全是裸名，形状对不上，于是这条约束【永远合一不上】。
                    #    Theorem_1.3.6 的 `constraint: ccw(A,B,C) ∧ ccw(O,B,C)`
                    #    就是这样:写了、引擎也照它采样了，可规则检查死活说"缺 ccw"。
                    cn2 = _record(dict(cn, source="construction", line=no))
                    with contextlib.suppress(ParseError):
                        # 规范化不了就按原样留着，别拖垮解析
                        _canon(cn2, no, sc, internal=True)
                    sc.construction_facts.setdefault(n, []).append(cn2)
        if ent:
            nodes = []
            for item in ent:
                node = (_record(dict(item)) if isinstance(item, Mapping)
                        else _record({"kind": "pred", "pred": item[0], "args": item[1]}))
                try:
                    _canon(node, no, sc, internal=True)
                except ParseError:
                    continue          # 该构造的 entails 写得不对，别拖垮解析
                node["source"] = "construction"
                node["line"] = no
                nodes.append(node)
            if nodes:
                # ⚠️ 用 extend，不是赋值 —— 否定式约束是在上面 append 进去的，
                #    赋值会把它清掉，约束又一次"看着写了其实没生效"。
                sc.construction_facts.setdefault(n, []).extend(nodes)
        (target["construction"] if isinstance(target, Mapping)
         else sc.construction).append(entry)
        _check_construction(entry, no, sc)


def _check_construction_arity(node, no):
    """Use the same signatures as the published catalog, including nested calls."""
    from lib.dsl.semantic_catalog import construction_signature

    if not isinstance(node, (list, tuple)) or not node:
        return
    op = node[0]
    signature = construction_signature(op) if isinstance(op, str) else None
    if signature is not None and len(node) - 1 != len(signature.args):
        expected = ", ".join(name for name, _ in signature.args)
        raise ParseError(no, f"构造 {op!r} 需要 {len(signature.args)} 个参数，"
                         f"实际收到 {len(node) - 1} 个", f"用法：{op}({expected})")
    for child in node[1:]:
        _check_construction_arity(child, no)


def _check_construction(entry, no, sc):
    op = entry["op"]
    if op not in C.CONSTRUCTIONS:
        hint = _suggest(op, sorted(C.CONSTRUCTIONS))
        sc.warnings.append(f"第 {no} 行: 未登记的构造 {op!r}"
                           + (f"，你是指 {hint}？" if hint else ""))
        return
    # ⑤ 多解构造缺 select 直接报错
    if C.needs_select(op) and "select" not in entry:
        raise ParseError(no, f"构造 {op!r} 有多个解，必须给 select",
                         "允许的取值：" +
                         " ".join(C.CONSTRUCTIONS[op].select))
    if "select" in entry:
        allowed = C.CONSTRUCTIONS[op].select
        if not allowed:
            sc.warnings.append(
                f"第 {no} 行: {op!r} 只有唯一解，select 是多余的")
        else:
            base = re.split(r"[(=]", entry["select"])[0].strip()
            if base not in allowed:
                raise ParseError(
                    no, f"{op!r} 不支持 select: {base!r}",
                    "允许的取值：" + " ".join(allowed))
    # ⚠️ 这里【曾经】报"自由对象不得出现在目标里"。跑一遍 bench 就发现那条规则是错的：
    #    `point D : point_on_line(line(B,C))` 后 D 出现在目标里完全正常 ——
    #    定理是「对 BC 上任意一点 D，[ABD]/[ADC] = BD/DC」，D 是【全称量化】的。
    #    自由对象出现在目标里不是问题，数值验算随机采样本来就在验这个全称命题。
    #    ㉜ 真正的内容只是"select 语义对无穷多解不适用"，那已由 solutions 分类解决。


def _parse_data(rest, no, sc, symbols):
    """㊹ data 段：给定量及其可行性条件。尚未定稿，先解析并标记。"""
    sc.warnings.append(f"第 {no} 行: `data` 段尚未定稿（GAPS ㊹），按草案解析")
    kw = rest.split(maxsplit=1)[0]
    body = rest[len(kw):].strip()
    if ":" in body:
        names, cond = body.split(":", 1)
    else:
        names, cond = body, None
    if kw == "construction_mode":
        value = cond.strip() if cond else names.strip()
        if value not in {"structural", "constraint_solve"}:
            raise ParseError(no, "construction_mode 必须是 structural 或 constraint_solve")
        sc.metadata[kw] = value
        return
    for n in [x.strip() for x in names.split(",") if x.strip()]:
        symbols[n] = no
        # data 的点在模型里就是自由点；量（length r）是自由正标量。
        # 不进构造序列的话 build_model 根本不知道它们存在（㊹）。
        sc.construction.append(_record({
            "op": "free_point" if kw == "point" else "free_scalar",
            "name": n, "kind": kw, "line": no, "from_data": True,
            **({"condition": cond.strip()} if cond else {})}))
        sc.data.append(_record({"kind": kw, "name": n, "line": no,
                        **({"condition": cond.strip()} if cond else {})}))


def _parse_given(rest, no, sc, target):
    fid, content = _id_and_content(rest, no)
    node = parse_content(content, no)
    _canon(node, no, sc)
    (target["facts"] if isinstance(target, Mapping) else sc.facts)[fid] = _record({
        **node, "source": "given", "line": no})


def _parse_premise(rest, no, sc, block, case, witness, source="premise"):
    """`premise h1 : <命题>` —— 定理前提，推理只能从这里出发。
    `domain w1 : ¬same_point(X, Y)` —— 结论的良定义条件，同样是前提，类别单列。

    第一条 premise 把此前声明的一切（witness 的构造与 given）封成【作图】：
    模型照样用它们采样，但它们不进事实池，步骤引用会被拒绝。这样证明用到的
    假设恰好是定理前提，不必再事后比对 witness 有没有比前提强（闸④ 的假设半边）。
    """
    if block or case is not None or witness:
        raise ParseError(no, "premise 只能写在顶层，不能放进 case / forward / backward / witness 块")
    if sc.steps or sc.cases:
        raise ParseError(no, "premise 必须写在所有 step / case 之前")
    if not sc.premises:
        # 作图到此为止：记下截断位置，解析结束后由 _figure_names 定稿（要等 prove 目标读完）
        sc.metadata["figure_cut"] = (len(sc.construction), list(sc.facts))
    fid, content = _id_and_content(rest, no)
    if fid in sc.premises:
        raise ParseError(no, f"premise id {fid!r} 重复")
    node = parse_content(content, no)
    _canon(node, no, sc)
    # source="domain"：结论的表达式良定义条件（docs/36 §5.2，lib/wfd.py）。与几何承重前提
    # 一样进事实池、一样是定理的真前提，只是类别分开：不参与 counter，展示时单列。
    sc.premises[fid] = _record({**node, "source": source, "line": no})


def drawn_objects(script):
    """第一条 premise 之前声明的对象名 —— 题图（witness）画的对象，按【位置】判定。

    与 `Script.figure` 不同：figure 是"步骤不能引用的"，由参数确定的辅助对象不在其中；
    这里是"属于题图的"，展示用（可视化把它们算作题图作法，不算证明里的作图）。
    接受 Script 或它的 to_json()。没有 premise 语句时为空。
    """
    meta = script.get("metadata") if isinstance(script, Mapping) else script.metadata
    cons = script.get("construction") if isinstance(script, Mapping) else script.construction
    cut = (meta or {}).get("figure_cut")
    if not cut:
        return []
    return [c["name"] for c in cons[:cut[0]]]


def _figure_names(sc):
    """第一条 premise 之前、只用来作图的对象名与 given id。

    例外：**由参数确定的辅助对象**不算作图，证明可以引用它的构造事实 ——
    它不是定理参数，构造是 unique / finite（没有任取的自由度），不带 `constraint:`，
    参数全是定理参数或同类辅助对象（例如 `point O : circumcenter(A, B, C)`、
    `point O : circle_center(W)`）。这样的对象没法收窄参数，和写在 proof 段的
    辅助构造是同一回事（存在条件同样隐含，见 docs/36 §5.4）。

    定理参数 = premise 与 prove 目标里出现过的名字。只看 premise 不够：只在结论里
    出现的参数（作图把它焊成 midpoint 之类）若被当成辅助，证明就只证了那一个位置。
    """
    from lib.dsl.constructions import CONSTRUCTIONS
    ncons, fact_ids = sc.metadata.get("figure_cut", (len(sc.construction), list(sc.facts)))
    drawn = sc.construction[:ncons]
    names = [c["name"] for c in drawn]
    # 定理参数 = 前提与证明目标里出现的名字（即定理陈述里出现的参数）
    params = set()
    for node in [*sc.premises.values(), *sc.goals]:
        params |= _refs_node(node)
    aux = set()
    for c in drawn:
        n = c["name"]
        cons = CONSTRUCTIONS.get(c.get("op"))
        if (n in params or c.get("constraint") or cons is None
                or cons.solutions not in ("unique", "finite")):
            continue
        refs = set()
        for a in c.get("args") or []:
            refs |= _refs(a)
        refs = {r for r in refs if r in set(names)}
        if all(r in params or r in aux for r in refs):
            aux.add(n)
    return [n for n in names if n not in aux] + list(fact_ids)


def _split_goal_id(body, no, sc):
    """剥出目标语句可选的 id —— 统一形状 `[id] : <内容>`（GitLab #61）。

    `given`/`step`/`case` 的 id 走 `_id_and_content`，强制要求 `:`；
    目标语句（`prove`/`find`/`prove_iff`）的 id 是可选的，但冒号规则理应一致。
    旧写法（无冒号，id 曾被硬编码限死成 `p\\d+|g\\d+` 前缀）过渡期仍要能解析 ——
    语料还没机械迁移（P1），不接受就是把 23+121 个文件一次性打红。
    过渡期：旧写法照样解析成功，只是多一条 warning，收紧留到语料迁移完成之后。

    判定"一个词是不是 id"不会跟合法内容混淆：目标内容的谓词调用永远是
    `name(`，紧跟左括号；不存在"裸 name 后面空一格接内容"这种合法写法。
    """
    stripped = body.strip()
    if stripped.startswith(":"):
        return None, stripped[1:].strip()
    m = re.match(ID_RE, stripped)
    if m:
        after = stripped[m.end():].lstrip()
        if after.startswith(":"):
            return m.group(), after[1:].strip()
        if after and not after.startswith("("):
            sc.warnings.append(
                f"第 {no} 行: 目标写法缺 `:` —— 改成 `{m.group()} : ...`"
                "（GitLab #61，过渡期兼容，语料迁移后会收紧）")
            return m.group(), after
    sc.warnings.append(
        f"第 {no} 行: 目标写法缺 `:` —— 改成 `: ...`"
        "（GitLab #61，过渡期兼容，语料迁移后会收紧）")
    return None, stripped


def _parse_goal(kw, rest, no, sc):
    if kw == "construct":
        if ":" in rest:
            gid, names = _split_goal_id(rest, no, sc)
            witnesses = [n.strip() for n in names.split(",")]
            if not witnesses or any(not re.fullmatch(ID_RE, n) for n in witnesses):
                raise ParseError(no, "construct 的见证必须是逗号分隔的对象名")
            if len(set(witnesses)) != len(witnesses):
                raise ParseError(no, "construct 的见证名不能重复")
            sc.goals.append({"kind": "construct", "id": gid, "object": names,
                             "witnesses": witnesses, "line": no})
        else:
            sc.warnings.append(f"第 {no} 行: 旧 construct 草案未验证；新写法为 construct : 对象名")
            sc.goals.append({"kind": "construct", "object": rest.strip(), "line": no})
        return
    body, rule, prems, covers = _split_tail(rest, no)
    gid, body = _split_goal_id(body, no, sc)
    node = parse_content(body, no)
    _canon(node, no, sc)
    if kw == "find":
        # 求值题的答案就是待证的结论：`find <量表达式> = <值>` 与
        # `prove <量表达式> = <值>` 复用同一条产线（不新开 kind），
        # 检查器原样按等式目标验——见 GitLab #63。
        is_eq = node.get("kind") == "eq" or (
            node.get("kind") == "pred" and node.get("pred") in ("eqangle", "cong"))
        if not is_eq:
            raise ParseError(no, "`find` 的目标必须是一个等式（量 = 值）",
                             "非等式结论用 `prove`。求值题写 "
                             "`find <量表达式> = <值>`，如 `find ∠A:D:B = 90`")
    goal = _record({"kind": kw, "id": gid, "line": no, **node})
    if rule:
        _check_rule(rule, no, sc)
        goal["closure"] = {"rule": rule, "cases": prems or [], "covers": covers}
        if covers:
            _check_covers(covers, no, sc)
        # 分类讨论的脚本习惯把目标写两遍:开头一遍(便于读)，
        # 结尾一遍带 `by cases` 收口。那是【同一个目标】，不是两个 ——
        # 当成两个的话，开头那个永远没有推理步骤支撑。
        for g in sc.goals:
            if g.get("closure") is None and _same_goal(g, goal):
                g["closure"] = goal["closure"]
                g["closure_line"] = no
                return
    sc.goals.append(goal)


def _same_goal(a, b):
    ka = a.get("kind")
    if ka != b.get("kind"):
        return False
    if ka == "pred":
        return a.get("pred") == b.get("pred") and a.get("args") == b.get("args")
    if ka == "eq":
        return a.get("lhs") == b.get("lhs") and a.get("rhs") == b.get("rhs")
    # ⚠️ 原先没接 not/and/or —— `prove ¬same_point(...)` 这类否定式目标
    # 开头写一遍、结尾带 `by cases` 收口再写一遍时，两条永远判不成同一个
    # 目标：开头那条因此报"没有推理步骤"，即便 by cases 那条已经把它
    # 收口了。case/contradiction 本来就常配否定式目标，这条不接上，
    # 分类讨论的目标就只能不写"开头一遍"那种更好读的写法。
    if ka == "not":
        return _same_goal(a.get("inner", {}), b.get("inner", {}))
    if ka in ("and", "or"):
        pa, pb = a.get("parts", []), b.get("parts", [])
        return len(pa) == len(pb) and all(_same_goal(x, y)
                                          for x, y in zip(pa, pb, strict=False))
    return False


def _parse_step(rest, no, sc, case, block):
    sid, body = _id_and_content(rest, no)
    body, rule, prems, covers = _split_tail(body, no)
    if rule is None:
        raise ParseError(no, f"步骤 {sid} 缺少 `by <依据>`",
                         "每一步都必须给依据。纯代数推演写 by algebra")
    _check_rule(rule, no, sc)
    node = parse_content(body, no)
    _canon(node, no, sc)
    step = _record({"id": sid, "premises": prems or [], "rule": rule, "line": no, **node})
    if covers:
        step["covers"] = covers
        _check_covers(covers, no, sc)
    if case is not None:
        case["steps"].append(step)
    elif block:
        sc.blocks[block]["steps"].append(step)
    else:
        sc.steps.append(step)


def _parse_case(rest, no, sc):
    cid, content = _id_and_content(rest, no)
    node = parse_content(content, no)
    _canon(node, no, sc)
    # 情形自带构造与事实 —— 10 §4.5 明写"情形内新建的对象不进主构造序列"。
    # 不分开的话，Theorem_1.4.2 的 H 会被建进主模型，
    # 而 c2 的假设（|BC| < |EF|）在那里根本不成立，between(E,H,F) 必然 0/5。
    return {"id": cid, "when": node, "line": no, "steps": [], "outcome": None,
            "construction": []}


#: `derive goal <id>` 显式收束标记 —— GitLab #61 的 derive 消歧。
_DERIVE_GOAL_RE = re.compile(rf"^goal\s+({ID_RE})\s*$")


def _outcome(case, sc, no, kind, rest):
    body, rule, prems, _ = _split_tail(rest, no)
    if rule:
        _check_rule(rule, no, sc)
    payload = {"outcome": kind, "line": no}
    if rule:
        payload["rule"] = rule
    if prems:
        payload["premises"] = prems
    if kind == "derive" and body:
        # `derive goal p1` —— 显式收束已声明目标，不是产出新结论。
        # 旧写法 `derive p1`（靠"body 恰好等于某个已声明目标 id"隐式判断）
        # 过渡期仍接受，但目标 id 撞上谓词名时行为曾经不可预测——GitLab #61。
        m = _DERIVE_GOAL_RE.match(body)
        if m:
            payload["derived_goal"] = m.group(1)
        elif re.fullmatch(ID_RE, body) and \
                any(g.get("id") == body for g in sc.goals):
            sc.warnings.append(
                f"第 {no} 行: `derive {body}` 收束目标的写法已过时 —— 改成 "
                f"`derive goal {body}`（GitLab #61，过渡期兼容，语料迁移后会收紧）")
            payload["derived_goal"] = body
        else:
            node = parse_content(body, no)
            _canon(node, no, sc)
            payload["derived"] = node
    if kind == "admitted":
        payload["reason"] = body.strip().strip('"“”')
        sc.warnings.append(
            f"第 {no} 行: admitted —— 这一支【没有证明】。"
            f"整条记录的 verification.status 必须是 partial，不能是 verified（GAPS ㉒）")
    if case is not None:
        case["outcome"] = payload
        return
    if not sc.goals:
        raise ParseError(no, f"{kind} 没有对应的 case 或目标")
    # `derive p2` 要挂到 p2 上，不是最后一个目标。
    # ⚠️ 这里原先无条件写 sc.goals[-1]，于是 Theorem_2.3.1 的 `derive p2`
    #    把 outcome 挂到了 p3 上，还顺手把 p3 的 line 覆盖成了 derive 那一行，
    #    报错定位跟着错。用 payload["outcome_line"]，不动目标自己的 line。
    tgt = None
    gid = payload.get("derived_goal")
    if gid:
        tgt = next((g for g in sc.goals if g.get("id") == gid), None)
        if tgt is None:
            raise ParseError(no, f"derive 引用了不存在的目标 {gid!r}",
                             _suggest(gid, [g["id"] for g in sc.goals if g.get("id")]))
    tgt = tgt or sc.goals[-1]
    payload["outcome_line"] = payload.pop("line")
    tgt.update(payload)


def _id_and_content(rest, no):
    if ":" not in rest:
        raise ParseError(no, "缺少 `:`，写法是 `<关键字> <id> : <内容>`")
    head, content = rest.split(":", 1)
    head = head.strip()
    if not head:
        raise ParseError(no, "缺少 id")
    if not re.fullmatch(ID_RE, head):
        raise ParseError(no, f"{head!r} 不是合法 id")
    return head, content.strip()


# ──────────────────────────────────────────────────────────────
# 四、检查
# ──────────────────────────────────────────────────────────────

def _suggest(word, pool, n=1):
    m = difflib.get_close_matches(word, pool, n=n, cutoff=0.6)
    return " / ".join(f"{x!r}" for x in m) if m else ""


def _canon(node, no, sc, internal=False, sort=True):
    """③ 谓词入池即规范化。顺带查谓词是不是登记过的（闭集）。

    `internal=True` 用于【引擎自己生成】的事实（构造的 ENTAILS）——
    此时跳过"写法唯一"那几条报错。那些规则是给**作者**的风格约束，
    不是语义约束；拿它们去卡内部生成的节点，会把构造事实整个丢掉
    （Corollary_5.2.4 的 `前提 D 未定义` 就是这么来的）。
    """
    if isinstance(node, Content):
        node = Statement(node)
    k = node.get("kind")
    if k == "pred":
        pred = node["pred"]
        # 一个意思一种写法：gt(a,b) 与 a > b 是同一件事，只留可读的那个。
        # 内部规范名仍是 gt/ge —— 表层写法与内部表示是两回事。
        if not internal and pred in ("gt", "ge", "lt", "le") \
                and node.get("_from_op") is not True:
            op = {"gt": ">", "ge": "≥", "lt": "<", "le": "≤"}[pred]
            raise ParseError(no, f"不要写 {pred}(a, b)，写 a {op} b",
                             "序关系只用运算符 —— 同一个意思只保留一种写法")
        if not internal and pred == "onLine" and len(node["args"]) == 2 \
                and isinstance(node["args"][1], (list, tuple)) \
                and node["args"][1] and node["args"][1][0] == "line":
            ln = node["args"][1]
            raise ParseError(no, "两点确定的直线上取点，写 coll",
                             f"改成 coll({_nm(ln[1])}, {_nm(ln[2])}, "
                             f"{_nm(node['args'][0])})")
        if pred not in P.PREDICATES and pred not in P.ALIASES:
            raise ParseError(no, f"未登记的谓词 {pred!r}",
                             _suggest(pred, sorted(P.PREDICATES)) or
                             f"已登记 {len(P.PREDICATES)} 个，见 lib/dsl/predicates.py")
        try:
            qs = node.get("qualifiers", {})
            if isinstance(qs, Mapping):
                qs = tuple(sorted(qs.items()))
            elif isinstance(qs, (list, tuple)):
                qs = tuple(qs)
            else:
                qs = ()
            fk = P.canon_fact_key(
                AtomT(pred, tuple(_tuplify(a) for a in node["args"]), qs),
                sort=sort)
        except (ValueError, TypeError) as e:
            raise ParseError(no, f"{pred} 的参数不对：{e}") from e
        node["pred"], node["args"] = fk.pred, [_listify(a) for a in fk.args]
        if fk.qualifiers:
            node["qualifiers"] = dict(fk.qualifiers)
    elif k == "exists":
        node["body"] = content(_canon(node["body"], no, sc, internal, sort))
    elif k in ("and", "or"):
        node["parts"] = tuple(content(_canon(p, no, sc, internal, sort)) for p in node["parts"])
    elif k == "not":
        node["inner"] = content(_canon(node["inner"], no, sc, internal, sort))
        # ¬coll(A,B,C) 与 ncoll(A,B,C) 是【同一个意思的两种写法】，就地归一到后者。
        #
        # ⚠️ 不归一的代价有两处，都是静默的:
        #
        #  ① `_angle_triples`（lib/model.py）扫到 coll / between 就把那三点记进
        #     `declared` —— "作者说过这三点共线，别再自动要求它们非退化"。
        #     它不看外面有没有 ¬。于是 `given d1 : ¬coll(O, A, B)`
        #     ——【作者明确声明非退化】—— 反而把该三元组从自动非退化集合里【删掉】了。
        #     写得越认真，拿到的保证越少，方向完全反了。
        #
        #  ② 规则检查的 iter_matches 第一句就按 kind 分流,not 节点走不到谓词那一支,
        #     `¬coll` 永远合一不上把 ncoll 写进 premise 的定理
        #     （isosceles_triangle_property_angle_equal 就是）。
        #
        # 归一之后两处一起好:它变成一条普通的 ncoll 事实，
        # 既不再污染 declared，也能正常参与合一。
        inner = node["inner"]
        if (inner.get("kind") == "pred" and inner["pred"] == "coll"
                and inner.get("qualifiers", {}).get("duplicates", "allow") == "allow"):
            node.update(inner)
            node["pred"] = "ncoll"
            node.pop("qualifiers", None)
        # 反方向同理:`¬ncoll(A,B,C)` 就是 `coll(A,B,C)`。原先只归一了一个方向，
        # 于是 `by cases … covers excluded_middle(ncoll(...))` 的否定支
        # （模板要的就是一个 not 节点）里拿不到 coll，引不动
        # midpoint_judgment_coll 这类以 coll 为前提的规则 ——
        # isosceles_triangle_property_angle_equal 的退化支正卡在这里。
        elif inner.get("kind") == "pred" and inner["pred"] == "ncoll":
            node.update(inner)
            node["pred"] = "coll"
    elif k == "iff":
        node["left"] = content(_canon(node["left"], no, sc, internal, sort))
        node["right"] = content(_canon(node["right"], no, sc, internal, sort))
    return node


def _nm(x):
    return x[1] if isinstance(x, (list, tuple)) and x and x[0] == "ref" else x


def _tuplify(x):
    return tuple(_tuplify(i) for i in x) if isinstance(x, (list, tuple)) else x


def _listify(x):
    return [_listify(i) for i in x] if isinstance(x, tuple) else x


def _check_rule(rule, no, sc):
    """② 依据名是闭集。

    内建的直接过；其余记为【定理库需求】—— 库里还没有的条目不能当错误。
    但要挡住笔误：与某个内建名很像却不相等，多半是拼错了。
    """
    if R.is_builtin(rule):
        return
    why = R.why_retired(rule)
    if why:
        tail = ("语义规范化尚未实现，在它落地前这一步是【合法且必要】的，先留着"
                if R.RETIRED_PENDING else "该删掉了")
        sc.warnings.append(f"第 {no} 行: {rule!r} 计划退役 —— {why}。{tail}")
        return
    near = difflib.get_close_matches(rule, sorted(R.BUILTIN), n=1, cutoff=0.82)
    if near:
        raise ParseError(no, f"未知依据 {rule!r}", f"你是指 {near[0]!r}？")
    sc.theorem_refs.add(rule)


def _check_covers(covers, no, sc):
    base = covers.split("(")[0].strip()
    if base not in R.EXHAUSTIVENESS:
        raise ParseError(no, f"未知的穷尽性依据 {base!r}",
                         _suggest(base, sorted(R.EXHAUSTIVENESS)) or
                         "穷尽性依据是公理级的闭集，见 lib/dsl/rules.py")


def _redundant_steps(sc):
    """结论经规范化后与某条前提【逐字相同】的步骤。

    这类步骤在规范化之前是必要的（cong(A-B,C-D) → cong(C-D,A-B) 得写一步
    cong_symmetric），之后就是恒等变换。报出来，不自动删 ——
    删步骤是改证明，得人来定。
    """
    def key(n):
        return json.dumps(encode(n.get("args") if n.get("kind") == "pred" else n),
                          sort_keys=True, ensure_ascii=False) if n else None

    pool = {fid: key(f) for fid, f in sc.facts.items()}
    for blk in sc.blocks.values():
        pool.update({fid: key(f) for fid, f in blk["facts"].items()})

    groups = [sc.steps] + [c["steps"] for c in sc.cases] + \
             [b["steps"] for b in sc.blocks.values()]
    for steps in groups:
        for st in steps:
            k = key(st)
            for pid in st["premises"]:
                if pool.get(pid) == k and k is not None:
                    sc.warnings.append(
                        f"第 {st['line']} 行: {st['id']} 的结论经规范化后与前提 "
                        f"{pid} 逐字相同 —— 依据 {st['rule']!r} 在规范化之后是空操作")
            pool[st["id"]] = k


def _resolve(sc, symbols):
    """⑥ 引用了未声明的对象。

    点名可以不声明就用吗？不行 —— 构造段就是模型的定义，
    漏声明意味着 build_model 少一个自由度，实例生成器会建出另一个图。
    """
    known = set(symbols)
    for c in sc.construction:
        known.add(c["name"])
        for a in c.get("args", []):
            known |= _refs(a)
    missing = {}

    def scan(node, line):
        for r in _refs_node(node):
            if r not in known and r not in missing:
                missing[r] = line

    for f in sc.facts.values():
        scan(f, f["line"])
    for g in sc.goals:
        scan(g, g["line"])
        if g.get("such_that") is not None:
            scan(g["such_that"], g["line"])
    for s in sc.steps:
        scan(s, s["line"])
    for c in sc.cases:
        scan(c["when"], c["line"])
        for s in c["steps"]:
            scan(s, s["line"])
    for b in sc.blocks.values():
        for c in b["construction"]:
            known.add(c["name"])
        for s in b["steps"]:
            scan(s, s["line"])

    for r, line in sorted(missing.items(), key=lambda kv: kv[1]):
        sc.warnings.append(f"第 {line} 行: 用到了未声明的对象 {r!r}")

    # 前提列表里的 id：可以是事实、步骤、情形，也可以是【对象名】
    #（引用该对象的构造所保证的事实）。引用一个不保证任何事实的对象要报出来 ——
    # 那多半是想引构造却引错了名字。
    figure = set(sc.figure)
    ids = (set(sc.facts) - figure) | set(sc.premises) | \
        {s["id"] for s in sc.steps} | {c["id"] for c in sc.cases}
    for b in sc.blocks.values():
        ids |= set(b["facts"]) | {s["id"] for s in b["steps"]}
    for c in sc.cases:
        ids |= {s["id"] for s in c["steps"]}
    known_obj = {c["name"] for c in sc.construction}
    for b in sc.blocks.values():
        known_obj |= {c["name"] for c in b["construction"]}
    allsteps = sc.steps + [s for c in sc.cases for s in c["steps"]] + \
        [s for b in sc.blocks.values() for s in b["steps"]]
    for st in allsteps:
        for pid in st["premises"]:
            if pid in ids:
                continue
            if pid in figure:
                sc.warnings.append(
                    f"第 {st['line']} 行: {st['id']} 引用了作图里的 {pid!r} —— "
                    f"作图只负责画图，推理要引用 premise 或证明里的辅助构造")
                continue
            if pid in sc.construction_facts:
                continue
            if pid in known_obj:
                sc.warnings.append(
                    f"第 {st['line']} 行: {st['id']} 引用了对象 {pid!r}，"
                    f"但 {pid!r} 的构造没有登记 entails（lib/dsl/constructions.py）")
            else:
                sc.warnings.append(
                    f"第 {st['line']} 行: {st['id']} 的前提 {pid!r} 不存在")


def _refs(node):
    """一个项里出现的所有【点名/对象名】。"""
    if isinstance(node, str):
        return {node} if re.fullmatch(r"[A-Z][\w']*", node) else set()
    out = set()
    if isinstance(node, (list, tuple)) and node:
        if node[0] == "ref":
            return {node[1]}
        for a in node[1:]:
            out |= _refs(a)
    return out


def _refs_node(node):
    out = set()
    if not isinstance(node, Mapping):
        return out
    k = node.get("kind")
    if k == "pred":
        for a in node["args"]:
            out |= _refs(a)
    elif k == "eq":
        out |= _refs(node["lhs"]) | _refs(node["rhs"])
    elif k in ("and", "or"):
        for p in node["parts"]:
            out |= _refs_node(p)
    elif k == "not":
        out |= _refs_node(node["inner"])
    elif k == "iff":
        out |= _refs_node(node["left"]) | _refs_node(node["right"])
    elif k == "exists":
        out |= _refs_node(node["body"]) - {name for name, _ in node["bindings"]}
    if "derived" in node and isinstance(node["derived"], Mapping):
        out |= _refs_node(node["derived"])
    return out


# ──────────────────────────────────────────────────────────────
# 五、命令行:把 bench 全部过一遍
# ──────────────────────────────────────────────────────────────

def main():
    root = Path(__file__).resolve().parents[2]
    args = [a for a in sys.argv[1:] if not a.startswith("-")]
    files = ([Path(a) for a in args] if args
             else sorted((root / "bench" / "textbook").glob("*.txt")))
    quiet = "-q" in sys.argv
    dump = "--json" in sys.argv

    ok = bad = 0
    all_warn, refs = [], set()
    for f in files:
        try:
            sc = parse(f.read_text(encoding="utf-8"), name=f.stem)
        except ParseError as e:
            bad += 1
            print(f"❌ {f.name}\n   {e}")
            continue
        ok += 1
        refs |= sc.theorem_refs
        all_warn += [(f.name, w) for w in sc.warnings]
        if dump:
            print(json.dumps(encode(sc.to_json()), ensure_ascii=False, indent=2))
        elif not quiet:
            # 步骤要把 case 内与 forward/backward 块内的一起算 ——
            # 只数顶层的话，1.5.1（全在块里）和 1.2.10（全在情形里）会显示 0 步。
            nsteps = (len(sc.steps)
                      + sum(len(c["steps"]) for c in sc.cases)
                      + sum(len(b["steps"]) for b in sc.blocks.values()))
            ncons = len(sc.construction) + sum(
                len(b["construction"]) for b in sc.blocks.values())
            print(f"✅ {f.stem:22s} 构造 {ncons:2d}  "
                  f"构造事实 {len(sc.construction_facts):2d}  "
                  f"事实 {len(sc.facts):2d}  目标 {len(sc.goals)}  "
                  f"步骤 {nsteps:2d}  情形 {len(sc.cases)}  "
                  f"依据需求 {len(sc.theorem_refs):2d}"
                  + (f"  ⚠️{len(sc.warnings)}" if sc.warnings else ""))

    if not dump:
        print(f"\n解析：{ok} 通过 / {bad} 失败")
        print(f"定理库需求：{len(refs)} 条依据")
        if all_warn:
            print(f"\n提示 {len(all_warn)} 条：")
            for name, w in all_warn:
                print(f"  {name}: {w}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
