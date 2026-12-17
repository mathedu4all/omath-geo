"""Surface DSL lexing and logical-line handling.

This module has no knowledge of predicates, constructions or proof semantics.
It preserves the v1 token shape (``(kind, text)``) so the legacy parser can
adopt it without changing its grammar in M0.5-04.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

type Token = tuple[str, str]

TOK = re.compile(r"""
    (?P<ws>\s+)
  | (?P<num>\d+(?:\.\d+)?)
  | (?P<name>[A-Za-z_][A-Za-z0-9_]*['′]?(?:_\d+)?)
  | (?P<op>⟺|≥|≤|≠|∧|∨|¬|∠|∡|⊙|[-+*/^=<>(),:|])
""", re.X)
_STRIP_COMMENT = re.compile(r"\s*(?:#|//).*$")


class LexError(ValueError):
    def __init__(self, line: int, message: str):
        self.line = line
        self.message = message
        super().__init__(message)


@dataclass(frozen=True, slots=True)
class LogicalLine:
    line: int
    indent: int
    body: str


@dataclass(frozen=True, slots=True)
class CommentLine:
    line: int
    text: str


def lex(source: str, line: int) -> list[Token]:
    """Tokenize one logical line, preserving the legacy token tuple shape."""

    tokens: list[Token] = []
    cursor = 0
    while cursor < len(source):
        match = TOK.match(source, cursor)
        if not match:
            raise LexError(line, f"无法识别的字符 {source[cursor]!r}")
        cursor = match.end()
        if match.lastgroup != "ws":
            tokens.append((match.lastgroup, match.group()))
    return tokens


def logical_lines(source: str, keywords: set[str]) -> tuple[list[LogicalLine], list[CommentLine]]:
    """Split physical lines using the v1 continuation and comment rules."""

    lines: list[LogicalLine] = []
    comments: list[CommentLine] = []
    for number, raw in enumerate(source.splitlines(), 1):
        stripped = raw.strip()
        if not stripped:
            continue
        if stripped.startswith("#") or stripped.startswith("//"):
            comments.append(CommentLine(number, stripped.lstrip("#/ ").rstrip()))
            continue
        body = _STRIP_COMMENT.sub("", raw).rstrip()
        if not body.strip():
            continue
        indent = len(body) - len(body.lstrip())
        content = body.strip()
        first = content.split(maxsplit=1)[0]
        if lines and indent > 0 and first not in keywords:
            previous = lines[-1]
            lines[-1] = LogicalLine(previous.line, previous.indent,
                                     previous.body + " " + content)
        else:
            lines.append(LogicalLine(number, indent, content))
    return lines, comments
