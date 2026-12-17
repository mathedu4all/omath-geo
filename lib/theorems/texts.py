"""定理的语言相关文字：名字、陈述话术、证明思路（侧车 `i18n/<locale>/<id>.yaml`，docs/31 §3.2）。

所有读取方（可视化、MCP、列表）都走 `theorem_text()`，不各自读侧车或 `.thm` 的旧字段。
回退链按字段独立：该语言侧车 → zh 侧车 → `.thm` 旧字段（迁移期）→ 定理 id。
用了别的来源就记进 `fell_back`，调用方带进 payload，不静默混用语言。
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import cache
from pathlib import Path

import yaml

I18N_DIR = Path(__file__).resolve().parent / "i18n"


@dataclass(frozen=True)
class TheoremText:
    name: str
    template: str
    idea: str
    status: str                   # 取名字所用侧车的状态；回退时为 ""
    fell_back: frozenset[str]     # 回退了的字段名：name / template


@cache
def _sidecar(locale: str, tid: str) -> dict:
    path = I18N_DIR / locale / f"{tid}.yaml"
    return yaml.safe_load(path.read_text(encoding="utf-8")) or {} if path.exists() else {}


def _pick(field: str, locale: str, tid: str, legacy: str, fell: set[str]) -> str:
    own = _sidecar(locale, tid).get(field, "")
    if own:
        return own
    value = (_sidecar("zh", tid).get(field, "") if locale != "zh" else "") or legacy
    if value and locale != "zh":
        fell.add(field)
    return value


def theorem_text(tid: str, locale: str = "zh", thm=None) -> TheoremText:
    """`thm` 给了就在侧车缺失时读它的 `name_zh` / `template`（`.thm` 字段删除前的过渡）。"""
    fell: set[str] = set()
    name = _pick("name", locale, tid, getattr(thm, "name_zh", ""), fell) or tid
    template = _pick("template", locale, tid, getattr(thm, "template", ""), fell)
    side = _sidecar(locale, tid)
    return TheoremText(
        name=name,
        template=template,
        idea=side.get("idea", ""),
        status=side.get("status", "") if "name" in side else "",
        fell_back=frozenset(fell),
    )
