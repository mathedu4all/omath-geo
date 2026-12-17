"""显式构造见证块的词法作用域；不实现存在量词消去或隐式导出。"""
import re


def nodes(script):
    yield from script.construction
    yield from script.facts.values()
    yield from script.goals
    yield from script.steps
    for case in script.cases:
        yield case["when"]
        yield from case.get("construction", [])
        yield from case["steps"]
        if case.get("outcome"):
            yield case["outcome"]
    for block in script.blocks.values():
        yield from block["construction"]
        yield from block["facts"].values()
        yield from block["steps"]


def annotate(script):
    from lib.dsl.parser import ParseError
    owners = {}
    ranges = script.metadata.get("witness_scopes", {})
    seen = {}
    for node in nodes(script):
        line = node.get("line", 0)
        scope = next((wid for wid, bounds in ranges.items()
                      if bounds["start"] < line < bounds["end"]), "")
        if scope:
            node["witness_scope"] = scope
            name = node.get("name") or node.get("id")
            if name:
                owners[name] = scope
        name = node.get("name") or node.get("id")
        if name:
            if name in ranges:
                raise ParseError(line, f"{name} 与 witness 块 id 冲突")
            if name in seen and (scope or seen[name]):
                raise ParseError(line, f"局部见证相关的对象、步骤和目标 id 必须唯一：{name}")
            seen[name] = scope
        if node.get("op") == "square_on_segment":
            for vertex in node.get("vertices", [])[2:]:
                if vertex in ranges or (vertex in seen and (scope or seen[vertex])):
                    raise ParseError(line, f"复合构造的局部顶点必须是新名字：{vertex}")
                seen[vertex] = scope
                if scope:
                    owners[vertex] = scope
    script.metadata["witness_owners"] = owners


def errors(script):
    from lib.dsl.parser import _refs, _refs_node, parse_content
    owners = script.metadata.get("witness_owners", {})
    if not owners and not script.metadata.get("witness_scopes"):
        return []
    out = []
    for node in nodes(script):
        scope = node.get("witness_scope", "")
        refs = _refs_node(node)
        for arg in node.get("args", []) if node.get("op") else []:
            refs |= _refs(arg)
        refs |= set(node.get("vertices", [])[:2])
        if node.get("constraint"):
            refs |= _refs_node(parse_content(node["constraint"], node["line"]))
        if node.get("such_that") is not None:
            refs |= _refs_node(node["such_that"])
        refs |= set(node.get("witnesses", [])) | set(node.get("premises", []))
        if "(" in node.get("select", ""):
            refs |= set(re.findall(r"[A-Za-z_][\w']*", node["select"].split("(", 1)[1]))
        for ref in sorted(refs):
            if ref in owners and owners[ref] != scope:
                out.append((node.get("id") or node.get("name") or "goal",
                            node.get("line", 0), f"局部见证块 {owners[ref]} 的 {ref} 不能在此作用域引用"))
    for wid, bounds in script.metadata.get("witness_scopes", {}).items():
        if not any(g.get("witness_scope") == wid and g.get("witnesses") for g in script.goals):
            out.append((wid, bounds["start"], "witness 块必须包含显式 construct 目标"))
    return out
