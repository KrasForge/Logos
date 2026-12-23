"""Turns the condition of a JPQL or SQL statement into a Z3 formula over one row.

Kept are AND, OR, NOT and equality between columns and parameters. Any other test becomes a free Boolean: it may hold
or not, whatever the row looks like, so a proof never leans on it.
"""

from __future__ import annotations

import re
from typing import Any

import z3

from . import Unsupported

_TOKEN = re.compile(r"\s+|('(?:[^']|'')*'|:\#\{[^}]*\}|[:\w.]+|<=|>=|<>|!=|.)", re.S)
_END = {"ORDER", "GROUP", "HAVING", "LIMIT", "UNION"}
_NAME = re.compile(r":\#\{[^}]*\}|:?[A-Za-z_][\w.]*")


def tokens(text: str) -> list[str]:
    return [t for t in _TOKEN.findall(text) if t]


def condition(statement: str) -> list[str]:
    """What follows WHERE. A statement with several SELECTs or without a WHERE has no single condition."""
    words = tokens(statement)
    upper = [w.upper() for w in words]
    if upper.count("SELECT") > 1 or "UNION" in upper:
        raise Unsupported("a statement inside a statement")
    if "WHERE" not in upper:
        return []
    start = upper.index("WHERE") + 1
    depth, end = 0, start
    while end < len(words) and not (depth == 0 and upper[end] in _END):
        depth += (words[end] == "(") - (words[end] == ")")
        end += 1
    return words[start:end]


class Row:
    """The columns and parameters as unknown numbers; the same name is the same number."""

    def __init__(self, name: str) -> None:
        self.name, self.values = name, {}  # type: str, dict[str, Any]

    def value(self, text: str) -> Any:
        return self.values.setdefault(text, z3.Int(f"{self.name}[{text}]"))

    def formula(self, words: list[str]) -> Any:
        return z3.BoolVal(True) if not words else self._or(words)

    def _split(self, words: list[str], at: str) -> list[list[str]]:
        parts: list[list[str]] = [[]]
        depth, between = 0, False
        for word in words:
            upper = word.upper()
            depth += (word == "(") - (word == ")")
            if depth == 0 and upper == "BETWEEN":
                between = True
            if depth == 0 and upper == at:
                if at == "AND" and between:
                    between = False
                else:
                    parts.append([])
                    continue
            parts[-1].append(word)
        if depth or not all(parts):
            raise Unsupported(f"the condition {' '.join(words)[:200]}")
        return parts

    def _or(self, words: list[str]) -> Any:
        return z3.Or(*[self._and(p) for p in self._split(words, "OR")])

    def _and(self, words: list[str]) -> Any:
        return z3.And(*[self._not(p) for p in self._split(words, "AND")])

    def _not(self, words: list[str]) -> Any:
        if words[0].upper() == "NOT":
            return z3.Not(self._not(words[1:]))
        if words[0] == "(" and self._closes(words):
            return self._or(words[1:-1])
        if len(words) == 3 and words[1] == "=" and _NAME.fullmatch(words[0]) and _NAME.fullmatch(words[2]):
            return self.value(words[0]) == self.value(words[2])
        return z3.Bool(f"{self.name}: {' '.join(words)}")

    @staticmethod
    def _closes(words: list[str]) -> bool:
        depth = 0
        for i, word in enumerate(words):
            depth += (word == "(") - (word == ")")
            if depth == 0:
                return i == len(words) - 1
        return False
