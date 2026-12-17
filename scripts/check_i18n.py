#!/usr/bin/env python3
"""i18n 轻量检查器：只依赖标准库 + PyYAML，不依赖几何校验器。

检查 lib/theorems/i18n/<lang>/ 下的译文文件：
  * YAML 可解析、schema 版本一致
  * 每个 <thm>.yaml 都有对应的 <thm>.thm（无孤儿文件）
  * name 非空；status 取值合法（draft / reviewed）
  * 占位符集合与源语言一致（只比集合，不比顺序）——包括 _narration/_predicates/_builtin
  * 译文里没有源语言没有的键（多余键为错误；缺键默认只警告，--strict 时为错误）

用法：
  python scripts/check_i18n.py                 # 检查全部语言
  python scripts/check_i18n.py --lang en       # 只检查 en
  python scripts/check_i18n.py --strict        # 缺失译文也算失败
退出码：有错误 1，否则 0。
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
THM_DIR = ROOT / "lib" / "theorems"
I18N_DIR = THM_DIR / "i18n"
SCHEMA = 1
STATUSES = {"draft", "reviewed"}
PLACEHOLDER = re.compile(r"\{(\w+)\}")


def load(path: Path, errors: list[str]):
    try:
        data = yaml.safe_load(path.read_text(encoding="utf-8"))
    except (yaml.YAMLError, OSError) as e:
        errors.append(f"{path}: 无法解析 YAML: {e}")
        return None
    if not isinstance(data, dict):
        errors.append(f"{path}: 顶层必须是映射")
        return None
    return data


def flatten(node, prefix=""):
    """把嵌套映射展平成 {路径: 字符串}。"""
    out = {}
    if isinstance(node, dict):
        for k, v in node.items():
            out.update(flatten(v, f"{prefix}.{k}" if prefix else str(k)))
    elif isinstance(node, str):
        out[prefix] = node
    return out


def compare(src_file: Path, tgt_file: Path, src: dict, tgt: dict,
            errors: list[str], warnings: list[str]):
    s, t = flatten(src), flatten(tgt)
    for key, text in t.items():
        if key.split(".")[0] in ("schema", "status"):
            continue
        if key not in s:
            errors.append(f"{tgt_file}: 多余的键 {key!r}（源语言没有）")
            continue
        if PLACEHOLDER.findall(s[key]) and set(PLACEHOLDER.findall(s[key])) != set(PLACEHOLDER.findall(text)):
            errors.append(
                f"{tgt_file}: {key} 占位符不一致："
                f"源 {sorted(set(PLACEHOLDER.findall(s[key])))} vs 译文 {sorted(set(PLACEHOLDER.findall(text)))}")
        elif not PLACEHOLDER.findall(s[key]) and PLACEHOLDER.findall(text):
            errors.append(f"{tgt_file}: {key} 译文多出占位符 {sorted(set(PLACEHOLDER.findall(text)))}")
    for key in s:
        if key.split(".")[0] in ("schema", "status"):
            continue
        if key not in t:
            warnings.append(f"{tgt_file}: 缺少 {key!r}")


def check_lang(lang: str, source: str, errors: list[str], warnings: list[str]) -> int:
    src_dir, tgt_dir = I18N_DIR / source, I18N_DIR / lang
    thms = {p.stem for p in THM_DIR.glob("*.thm")}
    n = 0
    for tgt_file in sorted(tgt_dir.glob("*.yaml")):
        n += 1
        tgt = load(tgt_file, errors)
        if tgt is None:
            continue
        if tgt.get("schema") != SCHEMA:
            errors.append(f"{tgt_file}: schema 应为 {SCHEMA}，实际 {tgt.get('schema')!r}")
        name = tgt_file.stem
        is_thm = not name.startswith("_")
        if is_thm:
            if name not in thms:
                errors.append(f"{tgt_file}: 孤儿文件（没有 {name}.thm）")
            if not isinstance(tgt.get("name"), str) or not tgt["name"].strip():
                errors.append(f"{tgt_file}: name 缺失或为空")
            if tgt.get("status") not in STATUSES:
                errors.append(f"{tgt_file}: status 应为 {sorted(STATUSES)}，实际 {tgt.get('status')!r}")
        if lang == source:
            continue
        src_file = src_dir / tgt_file.name
        if not src_file.exists():
            errors.append(f"{tgt_file}: 源语言 {source} 没有对应文件")
            continue
        src = load(src_file, errors)
        if src is not None:
            compare(src_file, tgt_file, src, tgt, errors, warnings)
    # 缺文件：源语言有、译文没有
    for src_file in sorted(src_dir.glob("*.yaml")):
        if not (tgt_dir / src_file.name).exists() and lang != source:
            warnings.append(f"{tgt_dir / src_file.name}: 缺少译文文件")
    return n


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lang", action="append", help="只检查指定语言（可重复）")
    ap.add_argument("--source", default="zh", help="源语言目录（默认 zh）")
    ap.add_argument("--strict", action="store_true", help="缺失译文也算失败")
    args = ap.parse_args()

    langs = args.lang or sorted(p.name for p in I18N_DIR.iterdir() if p.is_dir())
    errors: list[str] = []
    warnings: list[str] = []
    for lang in langs:
        n = check_lang(lang, args.source, errors, warnings)
        print(f"[{lang}] 检查了 {n} 个文件")

    for w in warnings:
        print(f"WARN  {w.replace(str(ROOT) + '/', '')}")
    for e in errors:
        print(f"ERROR {e.replace(str(ROOT) + '/', '')}")
    print(f"\n{len(errors)} 个错误，{len(warnings)} 个警告")
    return 1 if errors or (args.strict and warnings) else 0


if __name__ == "__main__":
    sys.exit(main())
