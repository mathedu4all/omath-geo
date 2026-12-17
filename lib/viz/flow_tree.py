"""形式证明 → 流程图式（树状）证明的数据。

结构取自 `Script.to_json()`（steps / premises / cases / goals），文字取自 `lib.viz.text`；
给了 `viewer_lines`（`build/viewer/<locale>/<id>.json` 里的行）就优先用它的文字，
这样作图行的措辞（“作 P 到直线 BA 的垂足 Q”）和 Stage 左侧的文本完全一致。

树：根 = 结论；内部节点 = 证明步骤（合并处的依据 = rule）；叶子 = 已知 / 作图 / 分类假设 /
没有前提的步骤（`axiom`，自明）。

- 叶子被多次引用时每次复制一份（教材流程图的画法），保证是树；
- 中间步骤被多次引用时，第二次起只放一个 `ref` 节点，不再展开；
- 分类讨论：结论 ⟸ `cases` ⟸ 各情况；不可能的情况以 `contra` 节点收尾（依据 contradicts）；
- 多个结论：并列放在一个 `and` 根下；
- 节点 id 与 viewer 的行 id 对齐：作图点名 A → `c_A`；结论根节点 `root: true`，对应 viewer 的 `goal` 行。

输出（JSON，稳定排序）：`tree` / `rows`（两栏式）/ `unused_steps` / `unused_givens`。
界面文字（“情况 1”“矛盾”等）由前端按语言生成，这里只给 `case_id` / `case_index`。
"""
from __future__ import annotations

from typing import Any

from lib.dsl.parser import parse
from lib.viz import text as T

try:
    from lib.viz.algebra_steps import explain_algebra_step
except ImportError:
    def explain_algebra_step(*_args, **_kwargs):  # type: ignore[misc]
        return None

LEAF_KINDS = ("given", "construct", "assume")


def _ref(x) -> str:
    return x[1] if isinstance(x, list) and x and x[0] == "ref" else str(x)


def _construct_text(c: dict, loc, cons: dict | None = None) -> str:
    """没有 viewer 行时的兜底（没生成可视化的定理）：用与 Stage 相同的解说句式说清作了什么。

    常见作法逐个对应 _narration 的句式；认不出的作法只说“作点 X / 作直线 X / 作圆 X”，
    不把内部算子名（foot、free_point…）露给读者。
    """
    cons = cons or {}
    n, op, a = c["name"], c["op"], c.get("args") or []
    N = lambda k, *xs: T.narrate(loc, k, *xs)  # noqa: E731

    def obj(x) -> str:
        if isinstance(x, list) and x and x[0] == "line" and len(x) == 3:
            return N("obj_line", _ref(x[1]) + _ref(x[2]))
        r = _ref(x)
        return N("obj_circle", r) if (cons.get(r) or {}).get("kind") == "circle" else N("obj_line", r)

    def seg(x) -> str:
        return _ref(x[1]) + _ref(x[2]) if isinstance(x, list) and len(x) == 3 else _ref(x)

    try:
        if op == "free_point":
            return N("fig_line", n)
        if op == "free_circle":
            return N("free_circle", n)
        if op == "point_on_circle":
            return N("point_on_circle", n, _ref(a[0]))
        if op == "point_on_line":
            return N("point_on_line", n, seg(a[0]))
        if op == "point_on_segment":
            return N("point_on_segment", n, _ref(a[0]) + _ref(a[1]) if len(a) >= 2 else seg(a[0]))
        if op == "point_on_ray":
            return N("point_on_ray", n, seg(a[0]))
        if op == "midpoint":
            return N("midpoint", n, _ref(a[0]), _ref(a[1]))
        if op == "foot":
            return N("foot", _ref(a[0]), n, obj(a[1]))
        if op == "intersection":
            return N("intersection", obj(a[0]), obj(a[1]), n)
        if op == "extend":
            return N("extend", _ref(a[0]), _ref(a[1]), n)
        if op == "reflect_point":
            return N("reflect", _ref(a[0]), obj(a[1]) if isinstance(a[1], list) and a[1][0] == "line" else _ref(a[1]), n)
        if op in ("parallel_through", "perp_through"):
            return N("parallel" if op == "parallel_through" else "perp", _ref(a[0]), obj(a[1]), n)
        if op == "perp_bisector":
            return N("perp_bisector", _ref(a[0]), _ref(a[1]), n)
        if op == "angle_bisector" and a and isinstance(a[0], list) and len(a[0]) >= 4:
            return N("angle_bisector", *(_ref(x) for x in a[0][1:4]), n)
        if op == "circle_center":
            return N("circle_center", _ref(a[0]), n)
        if op == "circle_center_radius" and a:
            return N("circle", n, _ref(a[0]))
        if op == "circle_center_point" and len(a) >= 2:
            return N("circle_point", n, _ref(a[0]), _ref(a[1]))
        if op == "tangent_point" and len(a) >= 2:
            return N("tangent_point", _ref(a[0]), _ref(a[1]), n)
        if op == "circumcenter" and len(a) >= 3:
            return N("circumcenter", _ref(a[0]), _ref(a[1]), _ref(a[2]), n)
        if op == "circle_through_3" and len(a) >= 3:
            return N("circle3", _ref(a[0]), _ref(a[1]), _ref(a[2]))
        if op == "ray_at_angle" and len(a) >= 3:
            return N("ray_angle", _ref(a[0]), _ref(a[1]), *(_ref(x) for x in a[2][1:4]))
        if op in ("image_point", "image_circle") and len(a) >= 2:
            return N(op, _ref(a[0]), _ref(a[1]), n)
        if op == "translation" and len(a) >= 2:
            return N("translation", n, _ref(a[0]), _ref(a[1]))
        if op == "positive_homothety_from_radius_points" and len(a) >= 3:
            return N("homothety", n, _ref(a[0]), _ref(a[1]), _ref(a[2]))
        if op == "compose_transform" and len(a) >= 2:
            return N("compose", n, _ref(a[0]), _ref(a[1]))
        if op == "free_similarity_transform":
            return N("free_similarity", n)
        if op == "line" and len(a) >= 2:
            return N("line_named", _ref(a[0]), _ref(a[1]), n)
    except (IndexError, TypeError, KeyError):
        pass
    kind = c.get("kind")
    return N("free_circle", n) if kind == "circle" else N("construct_line", n) if kind == "line" else N("construct_point", n)


def _same(a, b) -> bool:
    """两条陈述相同（忽略行号 / id / 来源）"""
    def norm(x):
        if isinstance(x, dict):
            return {k: norm(v) for k, v in x.items() if k not in ("line", "id", "source")}
        if isinstance(x, list):
            return [norm(v) for v in x]
        return x
    return b is not None and norm(a) == norm(b)


def build_flow(tid: str, theorems: dict, locale: str = "zh", viewer_lines: list[dict] | None = None) -> dict[str, Any]:
    thm = theorems[tid]
    j = parse(thm.proof, tid).to_json()
    loc = T.locale(locale)
    vtext = {ln["id"]: ln["text"] for ln in (viewer_lines or [])}

    # 前提模式：已知 = premise；作图（witness）里的 given 只是画图条件，不再当已知列出
    from lib.dsl.parser import drawn_objects
    figure = set(j.get("figure") or [])
    drawn = set(drawn_objects(j))
    facts: dict[str, dict] = (dict(j["premises"]) if j.get("premises")
                              else {k: v for k, v in j["facts"].items() if k not in figure})
    cases = {c["id"]: c for c in j["cases"]}
    steps = {s["id"]: s for s in j["steps"]}
    case_of: dict[str, str] = {}
    for c in j["cases"]:
        for s in c["steps"]:
            steps[s["id"]] = s
            case_of[s["id"]] = c["id"]
    cons = {c["name"]: c for c in j["construction"]}
    for c in j["cases"]:
        cons.update({x["name"]: x for x in c.get("construction") or []})

    def stext(sid: str) -> str:
        return vtext.get(sid) or T.render_statement(steps[sid], loc)

    def rname(rule: str) -> str:
        return T.rule_name(rule, loc, theorems)

    def cons_id(name: str) -> str:
        """作图行 id：viewer 把开头的自由点并成一行 `fig`，没有单独的 c_<名> 行时跟它走。"""
        return "c_" + name if "c_" + name in vtext or "fig" not in vtext else "fig"

    def ctext(name: str) -> str:
        return vtext.get(cons_id(name)) or _construct_text(cons[name], loc, cons)

    def any_text(x: str) -> str:
        if x in steps:
            return stext(x)
        if x in facts:
            return vtext.get(x) or T.render_statement(facts[x], loc)
        if x in cases:
            return vtext.get(x) or when_text(x)
        return x

    def contra_text(prem: list[str]) -> str:
        """“X 与 Y，两者矛盾”；不是恰好两条时退回句式本身（不再只写一个 ⊥，会被读成“垂直”）"""
        if len(prem) == 2:
            return T.narrate(loc, "contra", T.narrate(loc, "contra_pair", any_text(prem[0]), any_text(prem[1])))
        return T.narrate(loc, "contra", "；".join(any_text(x) for x in prem) if loc.name == "zh" else "; ".join(any_text(x) for x in prem))

    def when_text(cid: str) -> str:
        return T.render_statement(cases[cid]["when"], loc)

    expanded: set[str] = set()
    used: set[str] = set()

    def leaf(p: str) -> dict:
        used.add(p)
        if p in facts:
            return {"id": p, "kind": "given", "text": vtext.get(p) or T.render_statement(facts[p], loc)}
        if p in cases:
            return {"id": p, "kind": "assume", "text": vtext.get(p) or when_text(p)}
        if p in cons:
            used.add(cons_id(p))
            return {"id": cons_id(p), "kind": "construct", "text": ctext(p)}
        return {"id": p, "kind": "given", "text": p}

    def node(p: str) -> dict:
        if p not in steps:
            return leaf(p)
        used.add(p)
        s = steps[p]
        base: dict[str, Any] = {"id": p, "text": stext(p)}
        if p in case_of:
            base["case_id"] = case_of[p]
        if p in expanded:
            return {**base, "kind": "ref"}
        expanded.add(p)
        prem = s.get("premises") or []
        r = {"rule": rname(s["rule"]), "rule_id": s["rule"]}
        if not prem:
            return {**base, "kind": "axiom", **r}
        return {**base, "kind": "step", **r, "children": [node(x) for x in prem]}

    def case_node(cid: str, i: int) -> dict:
        c = cases[cid]
        out = c["outcome"]
        if out["outcome"] == "contradiction":
            n = {"id": cid + "_x", "kind": "contra", "text": contra_text(out.get("premises", [])),
                 "rule": rname(out.get("rule", "contradicts")), "rule_id": out.get("rule", "contradicts"),
                 "children": [node(x) for x in out.get("premises", [])]}
        elif out.get("premises"):
            n = {"id": cid + "_d", "kind": "step", "text": T.render_statement(out["derived"], loc),
                 "rule": rname(out["rule"]), "rule_id": out["rule"],
                 "children": [node(x) for x in out["premises"]]}
        elif c["steps"]:
            n = node(c["steps"][-1]["id"])
        else:  # 结论就是本情况的假设
            n = leaf(cid)
        return {**n, "case_id": cid, "case_index": i, "case_when": when_text(cid)}

    goals = j["goals"]

    def reductio(gcl: dict | None) -> tuple[list[str], list[str]] | None:
        """分类讨论里有一支就是结论本身（假设即结论，无步骤无作图），其余各支全部矛盾 ⟹ 这是反证法：
        其余情形不成立，与结论一致的那一支自然成立，不必单独画。返回 (被排除的情形, 平凡情形)。"""
        if not gcl or gcl.get("rule") != "cases":
            return None
        cs = [cases[x] for x in gcl["cases"]]
        triv = [c for c in cs if c["outcome"]["outcome"] == "derive" and not c["steps"] and not c.get("construction")
                and _same(c["when"], c["outcome"].get("derived"))]
        dead = [c for c in cs if c["outcome"]["outcome"] == "contradiction"]
        if len(triv) == 1 and dead and len(dead) + 1 == len(cs):
            return [c["id"] for c in dead], [triv[0]["id"]]
        return None

    def goal_tree(g: dict, gi: int) -> dict:
        txt = T.render_statement(g, loc)
        gcl = g.get("closure")
        red = reductio(gcl)
        if red:
            return {"id": f"goal{gi}", "kind": "step", "text": txt, "rule": rname("reductio"), "rule_id": "reductio",
                    "covers": gcl.get("covers"),
                    "children": [case_node(cid, k + 1) for k, cid in enumerate(red[0])]}
        if gcl and gcl.get("rule") == "cases":
            return {"id": f"goal{gi}", "kind": "step", "text": txt, "rule": rname("cases"), "rule_id": "cases",
                    "covers": gcl.get("covers"),
                    "children": [case_node(cid, k + 1) for k, cid in enumerate(gcl["cases"])]}
        if g.get("premises"):  # prove … 末尾直接 derive … by rule [..]
            return {"id": f"goal{gi}", "kind": "step", "text": txt, "rule": rname(g["rule"]), "rule_id": g["rule"],
                    "children": [node(x) for x in g["premises"]]}
        top = j["steps"]
        sid = next((s["id"] for s in reversed(top) if T.render_statement(s, loc) == txt), None)
        if sid is None and g.get("id") in steps:
            sid = g["id"]
        return node(sid or top[-1]["id"])

    goal_txt = "；".join(T.render_statement(g, loc) for g in goals)
    if len(goals) == 1:
        tree = goal_tree(goals[0], 0)
    else:
        tree = {"id": "goal", "kind": "step", "text": goal_txt, "rule": "", "rule_id": "and",
                "children": [goal_tree(g, i) for i, g in enumerate(goals)]}
    tree["root"] = True

    # 两栏式：已知 / 作图 / 无分情况的步骤 / 各情况
    rows: list[dict] = []
    for g, f in facts.items():
        txt = vtext.get(g) or (T.render_statement(f, loc)
                               + (T.narrate(loc, "wfd_suffix") if f.get("source") == "domain" else ""))
        rows.append({"id": g, "kind": "given", "text": txt})
    for c in j["construction"]:
        if not any(r["id"] == cons_id(c["name"]) for r in rows):
            # witness 的构造是题图作法（kind=figure，按位置判定），"作图"留给证明里的辅助构造
            kind = "figure" if c["name"] in drawn else "construct"
            rows.append({"id": cons_id(c["name"]), "kind": kind, "text": ctext(c["name"])})

    nodes_all: dict[str, dict] = {**facts, **{cid: c["when"] for cid, c in cases.items()}, **steps}

    def step_row(s: dict, cid: str | None = None) -> dict:
        r: dict[str, Any] = {"id": s["id"], "kind": "step", "text": stext(s["id"]), "rule": rname(s["rule"]),
                             "rule_id": s["rule"], "premises": [(cons_id(p) if p in cons else p) for p in s.get("premises") or []]}
        if cid:
            r["case_id"] = cid
        if s.get("rule") == "algebra":
            cited = [(p, nodes_all[p]) for p in (s.get("premises") or []) if p in nodes_all]
            deriv = explain_algebra_step(s, cited, locale)
            if deriv is not None:
                r["derivation"] = deriv
        return r

    for s in j["steps"]:
        rows.append(step_row(s))
    closure_cases = next((g["closure"]["cases"] for g in goals if (g.get("closure") or {}).get("rule") == "cases"), [])
    red_rows = next((reductio(g.get("closure")) for g in goals if reductio(g.get("closure"))), None)
    if red_rows:
        closure_cases = red_rows[0]
    for i, cid in enumerate(closure_cases):
        c = cases[cid]
        rows.append({"id": cid, "kind": "assume", "text": vtext.get(cid) or when_text(cid), "case_id": cid, "case_index": i + 1})
        for x in c.get("construction") or []:
            rows.append({"id": cons_id(x["name"]), "kind": "construct", "text": ctext(x["name"]), "case_id": cid})
        for s in c["steps"]:
            rows.append(step_row(s, cid))
        out = c["outcome"]
        if out["outcome"] == "contradiction":
            rows.append({"id": cid + "_x", "kind": "contra", "text": contra_text(out.get("premises", [])), "rule": rname(out.get("rule", "contradicts")),
                         "rule_id": out.get("rule", "contradicts"), "premises": out.get("premises", []), "case_id": cid})
    for i, g in enumerate(goals):
        gcl = g.get("closure")
        if reductio(gcl):
            rows.append({"id": "goal" if len(goals) == 1 else f"goal{i}", "kind": "conclusion", "text": T.render_statement(g, loc),
                         "rule": rname("reductio"), "rule_id": "reductio", "premises": [c + "_x" for c in reductio(gcl)[0]]})
            continue
        rows.append({"id": "goal" if len(goals) == 1 else f"goal{i}", "kind": "conclusion", "text": T.render_statement(g, loc),
                     **({"rule": rname("cases"), "rule_id": "cases",
                         "premises": [cases[c]["steps"][-1]["id"] if cases[c]["steps"] else c for c in gcl["cases"]]}
                        if gcl and gcl.get("rule") == "cases" else {})})

    return {
        "id": tid,
        "goal": goal_txt,
        "tree": tree,
        "rows": rows,
        "unused_steps": [{"id": k, "text": stext(k)} for k in steps if k not in used],
        "unused_givens": [{"id": g, "text": vtext.get(g) or T.render_statement(f, loc)}
                          for g, f in facts.items() if g not in used],
    }
