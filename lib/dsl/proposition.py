#!/usr/bin/env python3
"""不可变的几何命题 AST：Term、Atom、Eq、Not、And、Or、Exists、FactKey、EvalResult。

本模块是 Issue #58「谓词语义契约与限定词改造」的表示层基础。
命题内容与外层 Statement/Evidence（id、源码位置、依据、来源、作用域）分离：
数学键只含 pred + args + qualifiers，其余元数据不进键。

── 类型层次 ────────────────────────────────────────────────────

    Term        = 现有的元组表示 ('seg','A','B')、('ang','A','B','C') ...
    Atom        = 一个谓词应用：pred(args, k1:v1, k2:v2)
    Eq          = 等式：lhs = rhs
    Not         = 否定：¬inner
    And         = 合取：parts[0] ∧ parts[1] ∧ ...
    Or          = 析取：parts[0] ∨ parts[1] ∨ ...
    Exists      = 类型化存在绑定 + 命题体；支持显式构造证书引入
    @dataclass(frozen=True, slots=True)
class Iff(Content):
    left: Content
    right: Content

    def __post_init__(self):
        object.__setattr__(self, "left", content(self.left))
        object.__setattr__(self, "right", content(self.right))

    def to_dict(self):
        return {"kind": "iff", "left": to_dict(self.left), "right": to_dict(self.right)}


Proposition = Atom | Eq | Not | And | Or | Iff | Exists
    FactKey     = 规范化的命题键（用于去重/匹配）
    EvalResult  = TRUE | FALSE | UNDEFINED | UNKNOWN（禁止隐式 bool）
"""

from __future__ import annotations

import json
from collections.abc import Mapping, MutableMapping
from dataclasses import dataclass
from enum import Enum
from types import MappingProxyType

# ── Term ─────────────────────────────────────────────────────
# 沿用现有元组约定，不额外包装类：
#   ('pt', 'A')              点
#   ('seg', 'A', 'B')        线段
#   ('line', 'A', 'B')       直线
#   ('ray', 'A', 'B')        射线
#   ('ang', 'A', 'B', 'C')   角（无向）
#   ('dang', 'A', 'B', 'C')  有向角
#   ('tri', 'A', 'B', 'C')   三角形
#   ('quad', 'A', 'B', 'C', 'D')  四边形
#   ('circ', 'O')            圆
#   ('arc', circ, 'A', 'B')  弧
#   ('area', shape)          面积
#   ('num', 3.14)            数值字面量
#   ('ref', 'X')             裸标识符（解析后拍平为 str 或保留）
#   ('len', seg)             线段长度表达式
Term = str | int | float | tuple


def term_to_json(t):
    """Term → JSON 可序列化形式（给 IR 落盘用）。"""
    if isinstance(t, (str, int, float)):
        return t
    if isinstance(t, tuple):
        return [term_to_json(x) for x in t]
    return str(t)


def freeze_term(t):
    """递归冻结一个 Term：list → tuple，内层 list 也全部转 tuple。

    ⚠️ `frozen=True` 只冻结 dataclass 字段本身，不递归冻结 args 里嵌套的
    list。调用方（from_dict）拿到的可能是 `['seg', ['A', 'B']]` 这种含
    可变 list 的形状 —— 一旦外部改 list，Atom 内部就被改了。
    所以 from_dict 必须先递归冻结，再塞进 frozen dataclass。
    """
    if isinstance(t, list):
        return tuple(freeze_term(x) for x in t)
    if isinstance(t, tuple):
        return tuple(freeze_term(x) for x in t)
    if not isinstance(t, (str, int, float)):
        raise TypeError(f"Invalid geometric term: {type(t).__name__}")
    return t


def freeze_terms(ts):
    return tuple(freeze_term(t) for t in ts)


# ── Atom ─────────────────────────────────────────────────────


class Content(Mapping):
    """Read-only field access to an immutable mathematical node."""
    __slots__ = ()

    def __getitem__(self, key):
        if key == "kind":
            return {Atom: "pred", Eq: "eq", Not: "not", And: "and", Or: "or", Iff: "iff", Exists: "exists"}[type(self)]
        if key not in self._fields():
            raise KeyError(key)
        value = getattr(self, key)
        return MappingProxyType(dict(value)) if key == "qualifiers" else value

    def _fields(self):
        return {Atom: ("pred", "args", "qualifiers"), Eq: ("lhs", "rhs"),
                Not: ("inner",), And: ("parts",), Or: ("parts",), Iff: ("left", "right"),
                Exists: ("bindings", "body")}[type(self)]

    def __iter__(self):
        return iter(("kind", *self._fields()))

    def __len__(self):
        return 1 + len(self._fields())


@dataclass(frozen=True, slots=True)
class Atom(Content):
    """一个谓词应用：pred(arg1, arg2, qualifier1:value1)。

    ⚠️ 这是【解析器产出】的原始命题 —— 限定词可能缺失默认值、未排序。
    规范化后得到 FactKey。
    """
    pred: str
    args: tuple[Term, ...]
    qualifiers: tuple[tuple[str, str], ...] = ()

    def __post_init__(self):
        object.__setattr__(self, "args", freeze_terms(self.args))
        qs = tuple(tuple(x) for x in self.qualifiers)
        if any(len(q) != 2 or not all(isinstance(v, str) for v in q) for q in qs):
            raise ValueError("Qualifiers must be string key/value pairs")
        if len({k for k, _ in qs}) != len(qs):
            raise ValueError("Duplicate qualifier keys")
        object.__setattr__(self, "qualifiers", qs)

    def with_qualifiers(self, qs: tuple[tuple[str, str], ...]) -> Atom:
        """返回替换了限定词的副本。"""
        return Atom(self.pred, self.args, qs)

    def to_dict(self) -> dict:
        """→ JSON 命题表示。"""
        d: dict = {"kind": "pred", "pred": self.pred, "args": [term_to_json(t) for t in self.args]}
        if self.qualifiers:
            d["qualifiers"] = dict(self.qualifiers)
        return d

    @staticmethod
    def from_dict(d: dict) -> Atom:
        """从JSON dict 还原。递归冻结 args。"""
        qs = d.get("qualifiers", {})
        if isinstance(qs, Mapping):
            qs = tuple(sorted(qs.items()))
        elif isinstance(qs, (list, tuple)):
            qs = tuple((k, v) for k, v in qs)
        else:
            qs = ()
        return Atom(d["pred"], freeze_terms(d["args"]), qs)


# ── 命题连接词 ────────────────────────────────────────────────


@dataclass(frozen=True, slots=True)
class Eq(Content):
    """等式：lhs = rhs。两项都是 Term。"""
    lhs: Term
    rhs: Term

    def __post_init__(self):
        object.__setattr__(self, "lhs", freeze_term(self.lhs))
        object.__setattr__(self, "rhs", freeze_term(self.rhs))

    def to_dict(self) -> dict:
        return {"kind": "eq", "lhs": term_to_json(self.lhs), "rhs": term_to_json(self.rhs)}

    @staticmethod
    def from_dict(d: dict) -> Eq:
        return Eq(freeze_term(d["lhs"]), freeze_term(d["rhs"]))


@dataclass(frozen=True, slots=True)
class Not(Content):
    """否定：¬inner。"""
    inner: Proposition

    def __post_init__(self):
        object.__setattr__(self, "inner", content(self.inner))

    def to_dict(self) -> dict:
        return {"kind": "not", "inner": _prop_to_dict(self.inner)}

    @staticmethod
    def from_dict(d: dict) -> Not:
        return Not(_prop_from_dict(d["inner"]))


@dataclass(frozen=True, slots=True)
class And(Content):
    """合取：parts[0] ∧ parts[1] ∧ ..."""
    parts: tuple[Proposition, ...]

    def __post_init__(self):
        object.__setattr__(self, "parts", tuple(content(p) for p in self.parts))

    def to_dict(self) -> dict:
        return {"kind": "and", "parts": [_prop_to_dict(p) for p in self.parts]}

    @staticmethod
    def from_dict(d: dict) -> And:
        return And(tuple(_prop_from_dict(p) for p in d["parts"]))


@dataclass(frozen=True, slots=True)
class Or(Content):
    """析取：parts[0] ∨ parts[1] ∨ ..."""
    parts: tuple[Proposition, ...]

    def __post_init__(self):
        object.__setattr__(self, "parts", tuple(content(p) for p in self.parts))

    def to_dict(self) -> dict:
        return {"kind": "or", "parts": [_prop_to_dict(p) for p in self.parts]}

    @staticmethod
    def from_dict(d: dict) -> Or:
        return Or(tuple(_prop_from_dict(p) for p in d["parts"]))


@dataclass(frozen=True, slots=True)
class Iff(Content):
    left: Content
    right: Content

    def __post_init__(self):
        object.__setattr__(self, "left", content(self.left))
        object.__setattr__(self, "right", content(self.right))

    def to_dict(self):
        return {"kind": "iff", "left": to_dict(self.left), "right": to_dict(self.right)}


WITNESS_TYPES = frozenset({"point", "line", "ray", "segment", "circle", "transform"})


@dataclass(frozen=True, slots=True)
class Exists(Content):
    """类型化存在命题；bindings 为 (名字, 对象类型)，不是全称参数。"""
    bindings: tuple[tuple[str, str], ...]
    body: Content

    def __post_init__(self):
        import re
        bindings = tuple(tuple(pair) for pair in self.bindings)
        if not bindings or any(len(pair) != 2 for pair in bindings):
            raise ValueError("Existential bindings must be nonempty name/type pairs")
        if any(not isinstance(name, str) or not re.fullmatch(r"[A-Za-z_][\w']*", name)
               or not isinstance(kind, str) or kind not in WITNESS_TYPES for name, kind in bindings):
            raise ValueError("Invalid existential witness name or type")
        if len({name for name, _ in bindings}) != len(bindings):
            raise ValueError("Duplicate existential witness name")
        object.__setattr__(self, "bindings", bindings)
        object.__setattr__(self, "body", content(self.body))
        from lib.dsl.existential import check_bound_types
        check_bound_types(self)

    def to_dict(self):
        return {"kind": "exists", "bindings": [list(pair) for pair in self.bindings],
                "body": to_dict(self.body)}


Proposition = Atom | Eq | Not | And | Or | Iff | Exists


def _prop_to_dict(p: Proposition) -> dict:
    """Proposition → JSON 命题表示。"""
    if isinstance(p, Atom):
        return p.to_dict()
    if isinstance(p, Eq):
        return p.to_dict()
    if isinstance(p, Not):
        return p.to_dict()
    if isinstance(p, And):
        return p.to_dict()
    if isinstance(p, (Or, Iff, Exists)):
        return p.to_dict()
    raise TypeError(f"未知的 Proposition 类型：{type(p)}")


def to_dict(p: Proposition) -> dict:
    """Proposition → dict。"""
    return _prop_to_dict(p)


def _prop_from_dict(d: dict) -> Proposition:
    """从JSON dict 还原 Proposition。"""
    kind = d.get("kind")
    if kind == "pred":
        return Atom.from_dict(d)
    if kind == "eq":
        return Eq.from_dict(d)
    if kind == "not":
        return Not.from_dict(d)
    if kind == "and":
        return And.from_dict(d)
    if kind == "or":
        return Or.from_dict(d)
    if kind == "iff":
        return Iff(from_dict(d["left"]), from_dict(d["right"]))
    if kind == "exists":
        return Exists(d["bindings"], from_dict(d["body"]))
    raise KeyError(f"未知的命题 kind：{kind!r}")


def from_dict(d: dict) -> Proposition:
    """dict → Proposition。"""
    return _prop_from_dict(d)


# ── FactKey ──────────────────────────────────────────────────


@dataclass(frozen=True, slots=True)
class FactKey:
    """规范化的命题键 —— 用于事实池去重、规则检查匹配、缓存。

    与 Atom 的区别：
    - args 已过 canon 规范化（对称群、类型强转等）
    - qualifiers 已校验、补默认值、排序
    - 两个 FactKey 相等 ⟺ 两条事实在数学上是同一个命题
    """
    pred: str
    args: tuple[Term, ...]
    qualifiers: tuple[tuple[str, str], ...] = ()

    def __post_init__(self):
        object.__setattr__(self, "args", freeze_terms(self.args))
        object.__setattr__(self, "qualifiers", tuple(tuple(q) for q in self.qualifiers))

    def to_atom(self) -> Atom:
        """FactKey → Atom（逆向，用于序列化等场景）。"""
        return Atom(self.pred, self.args, self.qualifiers)

    @property
    def json_key(self) -> str:
        """JSON 可哈希的字符串键（给 set/dict 用）。"""
        return json.dumps([self.pred, list(self.args),
                           sorted(self.qualifiers)],
                          sort_keys=True, ensure_ascii=False, default=str)


# ── EvalResult ───────────────────────────────────────────────


class EvalResult(Enum):
    """求值结果：四值逻辑。

    ⚠️ __bool__ 抛 TypeError —— 禁止隐式布尔求值。
    消费者必须显式检查，不能把 UNDEFINED/UNKNOWN 当假值。
    """
    TRUE = "true"
    FALSE = "false"
    UNDEFINED = "undefined"   # 参数不在定义域内（如零臂角）
    UNKNOWN = "unknown"       # 引擎算不出来（能力缺口）

    def __bool__(self):
        raise TypeError(
            "EvalResult 不支持隐式布尔求值。"
            "用 `r is EvalResult.TRUE` 或 `r == EvalResult.TRUE` 代替。")

    def not_(self) -> EvalResult:
        """逻辑非。TRUE↔FALSE；UNDEFINED/UNKNOWN 保持自身。"""
        if self is EvalResult.TRUE:
            return EvalResult.FALSE
        if self is EvalResult.FALSE:
            return EvalResult.TRUE
        return self

    def and_(self, other: EvalResult) -> EvalResult:
        """逻辑与（三值真值表）。

        UNDEFINED 传播；UNKNOWN 按三值逻辑：
        FALSE∧UNKNOWN=FALSE, TRUE∧UNKNOWN=UNKNOWN,
        UNKNOWN∧UNKNOWN=UNKNOWN。
        """
        if self is EvalResult.UNDEFINED or other is EvalResult.UNDEFINED:
            return EvalResult.UNDEFINED
        if self is EvalResult.FALSE or other is EvalResult.FALSE:
            return EvalResult.FALSE
        if self is EvalResult.UNKNOWN or other is EvalResult.UNKNOWN:
            return EvalResult.UNKNOWN
        return EvalResult.TRUE

    def or_(self, other: EvalResult) -> EvalResult:
        """逻辑或（三值真值表）。

        UNDEFINED 传播；UNKNOWN 按三值逻辑：
        TRUE∨UNKNOWN=TRUE, FALSE∨UNKNOWN=UNKNOWN。
        """
        if self is EvalResult.UNDEFINED or other is EvalResult.UNDEFINED:
            return EvalResult.UNDEFINED
        if self is EvalResult.TRUE or other is EvalResult.TRUE:
            return EvalResult.TRUE
        if self is EvalResult.UNKNOWN or other is EvalResult.UNKNOWN:
            return EvalResult.UNKNOWN
        return EvalResult.FALSE


# ── Statements and the JSON boundary ──────────────────────────


def content(node):
    if isinstance(node, Content):
        return node
    if isinstance(node, Statement):
        return node.proposition
    raise TypeError("Expected an immutable proposition or Statement; decode JSON explicitly")


#: 进入数学身份的键。写这些键会换掉命题本身;其余键是证据元数据。
MATHEMATICAL_KEYS = frozenset({
    "kind", "pred", "args", "qualifiers",
    "lhs", "rhs", "inner", "parts", "left", "right", "bindings", "body"})


class Statement(MutableMapping):
    """Evidence metadata surrounding one immutable proposition.

    Rewriting a field replaces the proposition; references to the old AST
    remain unchanged. Metadata never participates in mathematical identity.

    ⚠️ **构造期可写，出厂后封存。** parser 的 `_canon` 要就地改写
       `pred` / `args` / `parts` 完成规范化（见 parser.py:999-1026），
       所以数学字段在构造期必须可写。但 `parse()` 返回之前会 `seal()`，
       此后再写数学键直接抛 TypeError ——
       否则 `stmt["pred"] = "ncoll"` 能把 coll 悄悄变成 ncoll，
       连 `canon_fact_key` 都跟着变，而这正是计划 §2
       「命题内容与外层 Statement 分离」要挡住的事。
       元数据（id、line、source、scope…）**封存后仍可写** ——
       它们不进数学身份，改了也不影响任何键。
    """
    def __init__(self, proposition, **metadata):
        self.proposition = content(proposition)
        self.metadata = metadata
        self.sealed = False

    def seal(self):
        """封存数学内容。幂等;元数据不受影响。"""
        self.sealed = True
        return self

    def _check_writable(self, keys):
        if not self.sealed:
            return
        frozen = MATHEMATICAL_KEYS & set(keys)
        if frozen:
            raise TypeError(
                f"命题已封存，不能改数学字段 {sorted(frozen)}。"
                "要换内容就新建一个 Statement;元数据仍可写。")

    def __getitem__(self, key):
        if key in self.proposition:
            return self.proposition[key]
        return self.metadata[key]

    def __iter__(self):
        return iter((*self.proposition, *self.metadata))

    def __len__(self):
        return len(self.proposition) + len(self.metadata)

    def update(self, *args, **kwargs):
        incoming = dict(*args, **kwargs)
        self._check_writable(incoming)
        fields = dict(self)
        fields.update(incoming)
        new = statement(**fields)
        self.proposition, self.metadata = new.proposition, new.metadata

    def __setitem__(self, key, value):
        self.update({key: value})

    def __delitem__(self, key):
        self._check_writable([key])
        fields = dict(self)
        del fields[key]
        new = statement(**fields)
        self.proposition, self.metadata = new.proposition, new.metadata

    def __deepcopy__(self, memo):
        from copy import deepcopy
        copy = Statement(self.proposition, **deepcopy(self.metadata, memo))
        # ⚠️ 副本【不继承】封存状态 —— deepcopy 的用处正是"拿来改"。
        return copy


def statement(**fields):
    """Construct a record. Mathematical fields are stored only in an AST."""
    kind = fields.get("kind")
    if kind not in ("pred", "eq", "not", "and", "or", "iff", "exists"):
        return fields
    def child(p):
        return from_dict(p) if isinstance(p, dict) else content(p)
    if kind == "pred":
        qs = fields.get("qualifiers", {})
        qs = tuple(qs.items()) if isinstance(qs, Mapping) else tuple(qs)
        prop = Atom(fields["pred"], fields["args"], qs)
    elif kind == "eq":
        prop = Eq(fields["lhs"], fields["rhs"])
    elif kind == "not":
        prop = Not(child(fields["inner"]))
    elif kind in ("and", "or"):
        prop = (And if kind == "and" else Or)(tuple(child(p) for p in fields["parts"]))
    elif kind == "exists":
        prop = Exists(fields["bindings"], child(fields["body"]))
    else:
        prop = Iff(child(fields["left"]), child(fields["right"]))
    return Statement(prop, **{k: v for k, v in fields.items()
                              if k not in MATHEMATICAL_KEYS})


def record(fields):
    return statement(**fields) if fields.get("kind") in ("pred", "eq", "not", "and", "or", "iff", "exists") else fields


def encode(value):
    """Serialize statements/AST and nested containers at the JSON boundary."""
    if isinstance(value, Mapping):
        return {k: encode(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [encode(v) for v in value]
    return value


# ── 自检 ─────────────────────────────────────────────────────

def _selftest():
    """基本构造与不变性检查。"""
    # Atom 不可变
    a = Atom("coll", ("A", "B", "C"))
    try:
        a.args = ("X", "Y", "Z")  # type: ignore[misc]
        raise AssertionError("frozen dataclass 必须拒绝修改")
    except (AttributeError, TypeError):
        pass  # 这是对的 —— frozen=True

    # FactKey 可哈希
    k1 = FactKey("coll", ("A", "B", "C"))
    k2 = FactKey("coll", ("A", "B", "C"))
    k3 = FactKey("coll", ("A", "B", "C"), (("mode", "strict"),))
    assert hash(k1) == hash(k2), "同内容的 FactKey 必须同哈希"
    assert hash(k1) != hash(k3), "不同限定词的 FactKey 必须不同哈希"
    assert k1 == k2
    assert k1 != k3
    s = {k1, k2, k3}
    assert len(s) == 2, f"set 去重后应有 2 个元素，实得 {len(s)}"

    # EvalResult 禁止 bool
    try:
        bool(EvalResult.TRUE)
        raise AssertionError("EvalResult 必须抛 TypeError")
    except TypeError:
        pass

    # 逻辑表
    assert EvalResult.TRUE.not_() is EvalResult.FALSE
    assert EvalResult.UNDEFINED.not_() is EvalResult.UNDEFINED
    assert EvalResult.TRUE.and_(EvalResult.UNKNOWN) is EvalResult.UNKNOWN
    assert EvalResult.FALSE.and_(EvalResult.UNKNOWN) is EvalResult.FALSE
    assert EvalResult.UNDEFINED.and_(EvalResult.TRUE) is EvalResult.UNDEFINED
    assert EvalResult.TRUE.or_(EvalResult.UNKNOWN) is EvalResult.TRUE
    assert EvalResult.FALSE.or_(EvalResult.UNKNOWN) is EvalResult.UNKNOWN

    # JSON互转
    d = {"kind": "pred", "pred": "coll", "args": ["A", "B", "C"]}
    a2 = from_dict(d)
    assert isinstance(a2, Atom)
    assert a2.pred == "coll"
    assert a2.args == ("A", "B", "C")
    assert a2.qualifiers == ()
    assert to_dict(a2) == d

    # 带限定词
    dq = {"kind": "pred", "pred": "between", "args": ["A", "B", "C"],
          "qualifiers": {"endpoints": "exclude"}}
    aq = from_dict(dq)
    assert isinstance(aq, Atom)
    assert aq.qualifiers == (("endpoints", "exclude"),)

    # Eq / Not / And / Or 互转
    nd = {"kind": "not", "inner": {"kind": "pred", "pred": "coll",
                                    "args": ["A", "B", "C"]}}
    nn = from_dict(nd)
    assert isinstance(nn, Not) and isinstance(nn.inner, Atom)
    assert to_dict(nn) == nd

    print("✅ AST 自检全过（Atom / FactKey / EvalResult / JSON互转）")


if __name__ == "__main__":
    _selftest()
