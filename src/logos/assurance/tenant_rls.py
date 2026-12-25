"""Z3 SQL/ORM tenant-isolation (RLS) verification over repository queries (BASANOS-228).

Lowers SQL/JPQL ``WHERE`` predicates into Z3 formulas over a symbolic row and proves that every
repository query implies ``tenant_id == ctx_tenant`` (or ``owner_id == ctx_owner`` / configured
owner columns). Any query missing or bypassing the tenant filter is refuted with a concrete
cross-tenant counterexample (``tenant_a != tenant_b``).
"""

from __future__ import annotations

import re
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import Any

import z3

from ..contracts import LogosError
from ..counterexample import trace
from ..lower import Unsupported
from ..receipt import PROVEN, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue, worst
from ..runners.process import Limits

_TOKEN = re.compile(
    r"\s+|"
    r"('(?:[^']|'')*'"
    r"|current_setting\(\s*'[^']*'\s*(?:,\s*(?:true|false)\s*)?\)"
    r"|:\#\{[^}]*\}"
    r"|[$:@][A-Za-z0-9_.]+"
    r"|[A-Za-z_][\w.]*"
    r"|-?\d+"
    r"|<=|>=|<>|!=|.)",
    re.S | re.I,
)
_CLAUSE_END = frozenset({"ORDER", "GROUP", "HAVING", "LIMIT", "OFFSET", "UNION", "INTERSECT", "EXCEPT", "FOR", "RETURNING"})
_SQL_KEYWORDS = frozenset({
    "WHERE", "SET", "JOIN", "INNER", "LEFT", "RIGHT", "FULL", "OUTER", "CROSS",
    "ON", "ORDER", "GROUP", "HAVING", "LIMIT", "OFFSET", "UNION", "VALUES", "AS",
    "SELECT", "FROM", "UPDATE", "DELETE", "INTO", "AND", "OR", "NOT",
})
_IDENT = re.compile(
    r"^(?:current_setting\(\s*'[^']*'\s*(?:,\s*(?:true|false)\s*)?\)|:\#\{[^}]*\}|[$:@][A-Za-z0-9_.]+|[A-Za-z_][\w.]*)$",
    re.I,
)
_ALIAS_RE = re.compile(
    r"\b(?:FROM|UPDATE|DELETE\s+FROM)\s+([A-Za-z_][\w.]*)(?:\s+(?:AS\s+)?([A-Za-z_]\w*))?",
    re.I,
)
_DEFAULT_OWNER_COLUMNS = ("tenant_id", "owner_id", "user_id", "userId")
_DEFAULT_CTX_PARAMS = (
    ":ctx_tenant",
    ":ctx_owner",
    ":ctx",
    ":#{tenant.ownerId}",
    "current_setting('app.tenant_id')",
    "current_setting('app.current_tenant_id')",
    "$ctx_tenant",
    "$ctx_owner",
    "$ctx",
)


@dataclass(frozen=True)
class QuerySpec:
    """Normalized repository query with its expected tenant/owner isolation policy."""

    id: str
    sql: str
    owner_columns: tuple[str, ...]
    ctx_param: str
    alias: str | None = None


def _tokenize(sql: str) -> list[str]:
    return [tok for tok in _TOKEN.findall(sql) if tok and not tok.isspace()]


def _extract_alias(sql: str) -> str | None:
    match = _ALIAS_RE.search(sql)
    if not match:
        return None
    alias = match.group(2)
    if alias and alias.upper() not in _SQL_KEYWORDS:
        return alias
    return None


def _extract_where(sql: str) -> list[str]:
    words = _tokenize(sql)
    upper = [w.upper() for w in words]
    if upper.count("SELECT") > 1 or "UNION" in upper:
        raise Unsupported("nested SELECT or UNION cannot be lowered as a single-row predicate")
    if "WHERE" not in upper:
        return []
    start = upper.index("WHERE") + 1
    depth, end = 0, start
    while end < len(words) and not (depth == 0 and upper[end] in _CLAUSE_END):
        depth += (words[end] == "(") - (words[end] == ")")
        end += 1
    return words[start:end]


def _canonical_symbol(token: str, alias: str | None) -> str:
    stripped = token.strip()
    if stripped.lower().startswith("current_setting("):
        return re.sub(r"\s+", "", stripped.lower())
    if alias and stripped.startswith(f"{alias}."):
        return stripped[len(alias) + 1 :]
    return stripped


class _SqlRow:
    """Lower a single-row SQL/JPQL WHERE clause to Z3 over integer-encoded column/parameter values."""

    def __init__(self, prefix: str, alias: str | None = None) -> None:
        self.prefix = prefix
        self.alias = alias
        self.values: dict[str, Any] = {}

    def value(self, symbol: str) -> Any:
        canon = _canonical_symbol(symbol, self.alias)
        return self.values.setdefault(canon, z3.Int(f"{self.prefix}[{canon}]"))

    def formula(self, words: list[str]) -> Any:
        return z3.BoolVal(True) if not words else self._or(words)

    def _split(self, words: list[str], op: str) -> list[list[str]]:
        parts: list[list[str]] = [[]]
        depth, between = 0, False
        for word in words:
            upper = word.upper()
            depth += (word == "(") - (word == ")")
            if depth == 0 and upper == "BETWEEN":
                between = True
            if depth == 0 and upper == op:
                if op == "AND" and between:
                    between = False
                else:
                    parts.append([])
                    continue
            parts[-1].append(word)
        if depth != 0 or any(not p for p in parts):
            raise Unsupported(f"unparseable WHERE predicate: {' '.join(words)[:200]}")
        return parts

    def _or(self, words: list[str]) -> Any:
        return z3.Or(*[self._and(part) for part in self._split(words, "OR")])

    def _and(self, words: list[str]) -> Any:
        return z3.And(*[self._not(part) for part in self._split(words, "AND")])

    def _not(self, words: list[str]) -> Any:
        if words[0].upper() == "NOT":
            if len(words) < 2:
                raise Unsupported("dangling NOT in WHERE clause")
            return z3.Not(self._not(words[1:]))
        if words[0] == "(" and self._closes(words):
            return self._or(words[1:-1])
        if len(words) == 3 and words[1] in ("=", "!=", "<>") and _IDENT.fullmatch(words[0]) and _IDENT.fullmatch(words[2]):
            lhs, rhs = self.value(words[0]), self.value(words[2])
            return (lhs == rhs) if words[1] == "=" else (lhs != rhs)
        # Sound over-approximation: unrecognized predicates become free Booleans so proofs never lean on them.
        return z3.Bool(f"{self.prefix}: {' '.join(words)}")

    @staticmethod
    def _closes(words: list[str]) -> bool:
        depth = 0
        for idx, word in enumerate(words):
            depth += (word == "(") - (word == ")")
            if depth == 0:
                return idx == len(words) - 1
        return False


def _infer_repo_policy(
    raw_queries: Sequence[Mapping[str, Any] | str],
    owner_column: str | None,
    ctx_param: str | None,
) -> tuple[str, str]:
    """Infer the repository's canonical (owner_column, ctx_param) when not pinned by the caller."""
    found_col = owner_column
    found_ctx = ctx_param
    if found_col and found_ctx:
        return found_col, found_ctx

    col_counts: dict[str, int] = {}
    ctx_counts: dict[str, int] = {}
    for entry in raw_queries:
        sql = entry if isinstance(entry, str) else str(entry.get("sql") or entry.get("query") or "")
        alias = _extract_alias(sql)
        for tok in _tokenize(sql):
            canon = _canonical_symbol(tok, alias)
            if canon in _DEFAULT_OWNER_COLUMNS:
                col_counts[canon] = col_counts.get(canon, 0) + 1
            if canon in _DEFAULT_CTX_PARAMS:
                ctx_counts[canon] = ctx_counts.get(canon, 0) + 1

    inferred_col = found_col or (
        max(col_counts, key=lambda c: (col_counts[c], -_DEFAULT_OWNER_COLUMNS.index(c)))
        if col_counts
        else "tenant_id"
    )
    inferred_ctx = found_ctx or (
        max(ctx_counts, key=lambda p: (ctx_counts[p], -_DEFAULT_CTX_PARAMS.index(p)))
        if ctx_counts
        else (":ctx_tenant" if inferred_col == "tenant_id" else ":ctx_owner")
    )
    return inferred_col, inferred_ctx


def _normalize_queries(
    queries: Sequence[Mapping[str, Any] | str],
    *,
    owner_column: str | None,
    ctx_param: str | None,
) -> tuple[list[QuerySpec], dict[str, str]]:
    if not queries:
        raise LogosError("VACUOUS_SPEC_ERROR", "no repository queries provided; tenant RLS check would be vacuous")
    repo_col, repo_ctx = _infer_repo_policy(queries, owner_column, ctx_param)
    specs: list[QuerySpec] = []
    seen_ids: set[str] = set()
    for idx, entry in enumerate(queries):
        if isinstance(entry, str):
            qid = f"query_{idx + 1:02d}"
            sql = entry
            cols = (repo_col,)
            param = repo_ctx
            alias = _extract_alias(sql)
        elif isinstance(entry, Mapping):
            raw_id = entry.get("id") or entry.get("name") or f"query_{idx + 1:02d}"
            if not isinstance(raw_id, str) or not raw_id:
                raise LogosError("INVALID_DOCUMENT", f"queries[{idx}].id must be a non-empty string")
            qid = raw_id
            raw_sql = entry.get("sql") if "sql" in entry else entry.get("query")
            if not isinstance(raw_sql, str) or not raw_sql.strip():
                raise LogosError("INVALID_DOCUMENT", f"queries[{idx}] must include a non-empty sql/query string")
            sql = raw_sql
            raw_cols = entry.get("owner_columns")
            if raw_cols is not None:
                if not isinstance(raw_cols, list) or not raw_cols or any(not isinstance(c, str) or not c for c in raw_cols):
                    raise LogosError("INVALID_DOCUMENT", f"queries[{idx}].owner_columns must be a non-empty list of strings")
                cols = tuple(raw_cols)
            else:
                single_col = entry.get("owner_column") or entry.get("tenant_column")
                cols = (str(single_col),) if isinstance(single_col, str) and single_col else (repo_col,)
            raw_ctx = entry.get("ctx_param") or entry.get("tenant_param")
            param = str(raw_ctx) if isinstance(raw_ctx, str) and raw_ctx else repo_ctx
            raw_alias = entry.get("alias")
            alias = str(raw_alias) if isinstance(raw_alias, str) and raw_alias else _extract_alias(sql)
        else:
            raise LogosError("INVALID_DOCUMENT", f"queries[{idx}] must be a SQL string or object")
        if qid in seen_ids:
            raise LogosError("INVALID_DOCUMENT", f"duplicate query id {qid!r}")
        seen_ids.add(qid)
        specs.append(QuerySpec(id=qid, sql=sql, owner_columns=cols, ctx_param=param, alias=alias))
    return specs, {"owner_column": repo_col, "ctx_param": repo_ctx}


def _extract_model_int(model: z3.ModelRef, expr: Any, default: int) -> int:
    val = model.eval(expr, model_completion=True)
    if z3.is_int_value(val):
        return int(val.as_long())
    return default


def verify_tenant_rls_queries(
    queries: Sequence[Mapping[str, Any] | str],
    *,
    name: str = "tenant_rls_queries",
    owner_column: str | None = None,
    ctx_param: str | None = None,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Prove with Z3 that every repository query enforces tenant/owner isolation.

    Returns ``PROVEN_UNBOUNDED`` when every query implies ``owner == ctx`` (and is satisfiable),
    or ``REFUTED`` pinpointing every violating query with a concrete cross-tenant counterexample
    (``tenant_a != tenant_b``).
    """
    raw_list = list(queries)

    def _run() -> Outcome:
        specs, inferred_policy = _normalize_queries(raw_list, owner_column=owner_column, ctx_param=ctx_param)
        claims_list: list[dict[str, Any]] = []
        passed: list[str] = []
        violating: list[dict[str, Any]] = []
        counterexample = None
        per_check_ms = max(100, int((limits.seconds * 1000) / max(1, len(specs) * 2)))

        for idx, spec in enumerate(specs):
            row = _SqlRow(f"q{idx}", alias=spec.alias)
            try:
                cond = row.formula(_extract_where(spec.sql))
            except Unsupported as reason:
                claims_list.append(claim(f"{spec.id} can be modelled", REFUTED, str(reason)))
                violating.append({"id": spec.id, "sql": spec.sql, "reason": str(reason), "counterexample": None})
                if counterexample is None:
                    counterexample = trace(
                        name,
                        f"{spec.id} can be modelled",
                        "unreachable",
                        [(None, {"query_id": spec.id, "why": str(reason)})],
                        source="z3",
                    )
                continue

            ctx_sym = row.value(spec.ctx_param)
            owner_syms = [(col, row.value(col)) for col in spec.owner_columns]
            foreign = z3.Or(*[sym != ctx_sym for _, sym in owner_syms])

            solver = z3.Solver()
            solver.set("timeout", per_check_ms)

            # Check 1: Can a cross-tenant row satisfy the query WHERE condition?
            leak_verdict = solver.check(z3.And(cond, foreign))
            if leak_verdict == z3.sat:
                found_model = solver.model()
                ctx_val = _extract_model_int(found_model, ctx_sym, 1)
                breached_col = spec.owner_columns[0]
                row_val = ctx_val + 1
                for col, sym in owner_syms:
                    candidate_val = _extract_model_int(found_model, sym, ctx_val + 1)
                    if candidate_val != ctx_val:
                        breached_col = col
                        row_val = candidate_val
                        break
                witness = {
                    "query_id": spec.id,
                    "owner_column": breached_col,
                    "ctx_param": spec.ctx_param,
                    "row_tenant": "tenant_a",
                    "ctx_tenant": "tenant_b",
                    "row_tenant_value": row_val,
                    "ctx_tenant_value": ctx_val,
                    "cross_tenant": row_val != ctx_val,
                    "model": {
                        re.sub(r"^q\d+(?:\[(.*)\]|: (.*))$", lambda m: m.group(1) or m.group(2), str(d)): str(found_model[d])
                        for d in sorted(found_model.decls(), key=str)
                    },
                }
                claims_list.append(
                    claim(
                        f"{spec.id} enforces tenant isolation",
                        REFUTED,
                        f"cross-tenant row ({breached_col}=tenant_a != {spec.ctx_param}=tenant_b) satisfies query",
                    )
                )
                violating.append({"id": spec.id, "sql": spec.sql, "counterexample": witness})
                if counterexample is None:
                    counterexample = trace(
                        name,
                        f"{spec.id} enforces tenant isolation",
                        "witness",
                        [(None, witness)],
                        source="z3",
                        minimal=True,
                    )
                continue

            if leak_verdict == z3.unknown:
                claims_list.append(claim(f"{spec.id} enforces tenant isolation", UNKNOWN, "z3 timed out"))
                continue

            # Check 2: Probe that the query predicate itself is satisfiable (not vacuously false)
            probe_verdict = solver.check(cond)
            if probe_verdict == z3.unsat:
                claims_list.append(claim(f"{spec.id} is satisfiable", REFUTED, "query WHERE predicate is unsatisfiable"))
                violating.append({
                    "id": spec.id,
                    "sql": spec.sql,
                    "reason": "unsatisfiable WHERE predicate",
                    "counterexample": None,
                })
                if counterexample is None:
                    counterexample = trace(
                        name,
                        f"{spec.id} is satisfiable",
                        "unreachable",
                        [(None, {"query_id": spec.id, "why": "WHERE predicate is unsatisfiable"})],
                        source="z3",
                    )
                continue
            if probe_verdict == z3.unknown:
                claims_list.append(claim(f"{spec.id} is satisfiable", UNKNOWN, "z3 timed out on probe"))
                continue

            claims_list.append(claim(f"{spec.id} enforces tenant isolation", PROVEN))
            passed.append(spec.id)

        status = worst(claims_list)
        return Outcome(
            status,
            bounds=None,
            claims=claims_list,
            counterexample=counterexample,
            error=("TIMEOUT", "z3 did not decide every query") if status == UNKNOWN else None,
            statistics={"queries": len(specs), "passed": len(passed), "violating": len(violating)},
            result={
                "checked_count": len(specs),
                "passed": passed,
                "violating_queries": violating,
                "inferred_policy": inferred_policy,
            },
        )

    return issue(
        Subject(name, "policy", {"queries": raw_list, "owner_column": owner_column, "ctx_param": ctx_param}),
        Backend("z3", z3.get_version_string(), None, "in-process"),
        _run,
    )
