"""形式陈述 -> 自然语言（多语言）。

句式在 `lib/theorems/i18n/<locale>/_predicates.yaml`，内建依据名在 `_builtin.yaml`，
作图解说在 `_narration.yaml`（格式见 docs/31 §3.3–3.4）。本模块只做渲染：

* 术语（seg / ang / tri …）先渲染成与语言无关的短串，再代入谓词句式的 `{0}` `{1}` …；
* 限定词取非默认值时，必须有 `字段=值` 的句式变体——**缺了就抛 `MissingTranslation`**，
  不会静默回退成函数式原样（位置 / 序类谓词没有动画，文字是它们唯一的表达）。
"""
from __future__ import annotations

import re
from dataclasses import dataclass
from functools import cache
from pathlib import Path

import yaml

from lib.dsl.predicates import PREDICATES
from lib.theorems.texts import theorem_text

I18N_DIR = Path(__file__).resolve().parents[1] / "theorems" / "i18n"
LOCALES = ("zh", "en")

_PLACEHOLDER = re.compile(r"\{(\d+)\}")
# 运算符优先级：低的在高的里面要加括号
_PREC = {"+": 1, "-": 1, "*": 2, "/": 2, "^": 3}


class MissingTranslation(KeyError):
    """某个谓词 / 术语 / 限定词变体在该语言里没有句式。"""


@dataclass(frozen=True)
class Locale:
    name: str
    terms: dict
    connectives: dict
    predicates: dict
    rules: dict
    narration: dict
    #: 谓词的专用否定句式（可选，键与 predicates 相同、变体规则也相同）。
    #: 没登记的谓词取反时退回通用的 connectives.not（“并非 …”）。
    negated: dict = None


def _load(locale: str, name: str) -> dict:
    path = I18N_DIR / locale / f"{name}.yaml"
    return yaml.safe_load(path.read_text(encoding="utf-8")) if path.exists() else {}


@cache
def locale(name: str) -> Locale:
    if name not in LOCALES:
        raise ValueError(f"不支持的语言 {name!r}，可选 {LOCALES}")
    p = _load(name, "_predicates")
    return Locale(
        name=name,
        terms=p.get("terms", {}),
        connectives=p.get("connectives", {}),
        predicates=p.get("predicates", {}),
        rules=_load(name, "_builtin").get("rules", {}),
        narration=_load(name, "_narration").get("narration", {}),
        negated=p.get("negated", {}),
    )


def placeholders(template: str) -> set[int]:
    return {int(m) for m in _PLACEHOLDER.findall(template)}


def fmt(template: str, *args) -> str:
    try:
        return template.format(*args)
    except IndexError as exc:  # 句式要的参数比给的多
        raise MissingTranslation(f"句式 {template!r} 需要更多参数（给了 {len(args)} 个）") from exc


def narrate(loc: Locale, key: str, *args) -> str:
    """作图解说句；缺 key 直接报错（不回退）。"""
    if key not in loc.narration:
        raise MissingTranslation(f"{loc.name}: 缺少解说句式 {key!r}")
    return fmt(loc.narration[key], *args)


# ---------------------------------------------------------------- 术语
def _atom(t) -> str:
    """点名 / 圆名 / 线名：str，或包了一层 ['ref', X]。"""
    if isinstance(t, str):
        return t
    if isinstance(t, list) and len(t) == 2 and t[0] == "ref" and isinstance(t[1], str):
        return t[1]
    raise MissingTranslation(f"不是原子名：{t!r}")


def _is_angle(t) -> bool:
    """这个项的值是不是一个角（度）：角本身，或角的和 / 差 / 相反数 / 数乘 / 除以数。"""
    if not isinstance(t, list) or not t:
        return False
    tag = t[0]
    if tag in ("ang", "dang"):
        return True
    if tag in ("+", "-"):
        return any(_is_angle(x) for x in t[1:])
    if tag == "neg":
        return _is_angle(t[1])
    if tag == "*":
        return sum(_is_angle(x) for x in t[1:]) == 1   # 2∠A 是角；∠A·∠B 不是
    if tag == "/":
        return _is_angle(t[1])
    return False


def render_term(t, loc: Locale, _outer: int = 0, _deg: bool = False) -> str:
    """_deg：这个项是角度值（等式另一侧是角时，单独出现的数是度数，写成 `90°`）。
    只沿加减 / 相反数传下去；数乘的系数（2∠A 里的 2）不是度数。"""
    if isinstance(t, str):
        return t
    if not isinstance(t, list) or not t:
        raise MissingTranslation(f"不认识的术语：{t!r}")
    tag, args = t[0], t[1:]
    if tag == "ref":
        return _atom(t)
    if tag == "num":
        return f"{args[0]}°" if _deg else str(args[0])
    if tag == "len":
        return render_term(args[0], loc, _outer)
    if tag == "neg":
        return f"-{render_term(args[0], loc, _PREC['*'] + 1, _deg)}"
    if tag == "poly":  # 任意边数：顶点名连写
        return fmt(loc.terms["poly"], "".join(_atom(x) for x in args))
    if tag in _PREC:
        if tag == "+" and any(isinstance(x, list) and x and x[0] == "neg" for x in args[1:]):
            # a + (-b) 写成 a - b
            parts = [render_term(args[0], loc, _PREC["+"], _deg)]
            for x in args[1:]:
                if isinstance(x, list) and x and x[0] == "neg":
                    parts.append(f" - {render_term(x[1], loc, _PREC['+'] + 1, _deg)}")
                else:
                    parts.append(f" + {render_term(x, loc, _PREC['+'] + 1, _deg)}")
            s = "".join(parts)
            return f"({s})" if _PREC["+"] < _outer else s
        if tag == "^":
            base = render_term(args[0], loc, _PREC["^"] + 1)
            if isinstance(args[0], list) and args[0] and args[0][0] in ("sin", "cos", "tan"):
                base = f"({base})"  # sin∠ABC² 看不出平方的是角还是正弦
            return f"{base}²" if args[1] == ["num", 2] else f"{base}^{render_term(args[1], loc, 4)}"
        additive = tag in ("+", "-")
        s = f" {tag} ".join(
            render_term(x, loc, _PREC[tag] + (1 if i else 0), _deg and additive) for i, x in enumerate(args)
        )
        return f"({s})" if _PREC[tag] < _outer else s
    if tag in loc.terms:
        # 复合术语的参数可能是嵌套项（area 的 tri、dist 的 line、arc 的圆名）：逐个渲染
        return fmt(loc.terms[tag], *(render_term(x, loc) for x in args))
    raise MissingTranslation(f"{loc.name}: 缺少术语句式 {tag!r}")


# ---------------------------------------------------------------- 陈述
def _qualifier_variant(pred: str, quals: dict) -> str:
    """限定词取非默认值时的变体键 `字段=值`；全是默认值则 'default'。"""
    spec = PREDICATES[pred]
    for f in spec.qualifiers:
        v = (quals or {}).get(f.field, f.default)
        if v != f.default:
            return f"{f.field}={v}"
    return "default"


def _pred_template(table: dict, s: dict, loc: Locale, what: str) -> str:
    """按限定词变体从句式表里取出谓词 s 的句式。缺变体就报错，不静默降级。"""
    p = s["pred"]
    tmpl = table[p]
    variant = _qualifier_variant(p, s.get("qualifiers") or {})
    if isinstance(tmpl, dict):
        if variant not in tmpl:
            raise MissingTranslation(f"{loc.name}: {what} {p!r} 缺少限定词变体 {variant!r}")
        return tmpl[variant]
    if variant != "default":
        raise MissingTranslation(f"{loc.name}: {what} {p!r} 缺少限定词变体 {variant!r}")
    return tmpl


def render_statement(s: dict, loc: Locale) -> str:
    k = s["kind"]
    c = loc.connectives
    if k == "eq":
        # 一侧是角，另一侧单独出现的数就是度数：∠BAC = 90 写成 ∠BAC = 90°
        deg = _is_angle(s["lhs"]) or _is_angle(s["rhs"])
        return f"{render_term(s['lhs'], loc, _deg=deg)} = {render_term(s['rhs'], loc, _deg=deg)}"
    if k == "not":
        # 句式里带括号条件的谓词（“同侧（均不在直线上）”）套上“并非 …”会读不清：
        # 否定的是“同侧”还是括号里的条件？登记了专用否定句式就用它，把取反后的
        # 含义直接写出来（如“在两侧，或至少有一点在直线上”）。
        inner = s["inner"]
        if inner.get("kind") == "pred" and inner.get("pred") in (loc.negated or {}):
            tmpl = _pred_template(loc.negated, inner, loc, "否定句式")
            return fmt(tmpl, *(render_term(a, loc) for a in inner["args"]))
        return fmt(c["not"], render_statement(inner, loc))
    if k in ("and", "or"):
        return c[k]["sep"].join(render_statement(x, loc) for x in s["parts"])
    if k == "iff":
        return fmt(c["iff"], render_statement(s["left"], loc), render_statement(s["right"], loc))
    if k == "exists":
        names = c["list_sep"].join(b[0] for b in s["bindings"])
        return fmt(c["exists"], names, render_statement(s["body"], loc))
    if k != "pred":
        raise MissingTranslation(f"{loc.name}: 不认识的陈述类型 {k!r}")

    p = s["pred"]
    if p == "contra":      # 反证末尾合成的“矛盾”步：把被引用的两条陈述并排写出来
        both = c["and"]["sep"].join(render_statement(x, loc) for x in s.get("_parts") or []) or "—"
        if s.get("_then"):      # 反证只是为了得到 ¬假设（排除退化位形），之后接着证明：写出由此得到的陈述
            return narrate(loc, "contra_exhaust" if s.get("_exhaust") else "contra_then", both, render_statement(s["_then"], loc))
        return narrate(loc, "contra_final" if s.get("_final") else "contra", both)
    if p not in loc.predicates:
        raise MissingTranslation(f"{loc.name}: 缺少谓词句式 {p!r}")
    tmpl = _pred_template(loc.predicates, s, loc, "谓词")
    return fmt(tmpl, *(render_term(a, loc) for a in s["args"]))


# ---------------------------------------------------------------- 依据名
def rule_name(rule: str, loc: Locale, theorems=None, fallbacks: set | None = None) -> str:
    """内建依据 -> `_builtin.yaml`；定理库条目 -> `theorem_text()`（locale→zh→id 回退）。

    回退不是静默的：用了别的语言的名字就把 `rule:<id>` 记进 `fallbacks`，由调用方带进 payload。
    """
    if rule in loc.rules:
        return loc.rules[rule]
    thm = theorems.get(rule) if theorems is not None else None
    if thm is not None:
        tt = theorem_text(rule, loc.name, thm)
        if tt.name != rule:
            if "name" in tt.fell_back and fallbacks is not None:
                fallbacks.add(f"rule:{rule}")
            return tt.name
    if fallbacks is not None:
        fallbacks.add(f"rule:{rule}")
    return rule
