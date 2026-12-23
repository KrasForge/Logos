"""Modulo: a query on notes, tags or links never returns or changes a row of another tenant.

Reads every @Query of the repositories below. The condition of each statement, with all its ANDs, ORs and brackets,
must imply that the owner of the row is the tenant of the request (`tenant.ownerId`, set by the server). Tests on
other columns count as free, so a query is not saved by them.

Assumed, not proven: `tenant.ownerId` is the caller (security/TenantQueryExtension.java), and Spring runs the text of
the annotation. Methods whose query Spring derives from their name carry no annotation and are listed as a fact.
"""

import re

import z3

from logos.lower import Unsupported, jpql
from logos.runners.smt import Problem, Sources

UPSTREAM = "Modulo"
JAVA = "backend/src/main/java/com/modulo/"
# repository -> what it stores
REPOSITORIES = {"note/NoteRepository.java": "Note", "note/OptimizedNoteRepository.java": "Note", "tag/TagRepository.java": "Tag", "link/NoteLinkRepository.java": "NoteLink"}
# entity -> the columns that name an owner; all of them must be the tenant
OWNERS = {"Note": ["userId"], "Tag": ["userId"], "NoteLink": ["sourceNote.userId", "targetNote.userId"]}
TENANT = ":#{tenant.ownerId}"


def statements(source):
    """(method, text) of each query, count queries too. Java's adjacent string literals are one text."""
    source = re.sub(r"/\*.*?\*/", "", source, flags=re.S)
    source = re.sub(r"^\s*//.*$", "", source, flags=re.M)
    for start in (m.end() for m in re.finditer(r"@Query\(", source)):
        depth, end, quoted = 1, start, False
        while depth:
            c = source[end]
            if c == '"' and source[end - 1] != "\\":
                quoted = not quoted
            depth += 0 if quoted else (c == "(") - (c == ")")
            end += 1
        annotation, rest = source[start:end - 1], source[end:]
        method = re.search(r"\b(\w+)\s*\(", re.sub(r"@\w+(\((?:[^()]|\([^()]*\))*\))?", " ", rest[:rest.index(";")]))[1]
        for name, text in re.findall(r'(?:\b(value|countQuery)\s*=\s*)?((?:"(?:\\.|[^"\\])*"\s*\+?\s*)+)', annotation):
            yield method + (" (count)" if name == "countQuery" else ""), "".join(re.findall(r'"((?:\\.|[^"\\])*)"', text))


def problem(root):
    sources, facts, never, possible, seen = Sources(root), [], [], [], []
    for path, entity in REPOSITORIES.items():
        source = sources.read(JAVA + path)
        for number, (method, text) in enumerate(statements(source)):
            name = f"{path.split('/')[1].removesuffix('.java')}.{method}"
            name += f" #{seen.count(name) + 1}" if name in seen else ""
            seen.append(name)
            alias = re.search(rf"\b(?:FROM|UPDATE)\s+{entity}\s+(?:AS\s+)?(\w+)", text, re.I)
            if not alias:
                facts.append((f"{name} can be modelled", False, text[:200]))
                continue
            row = jpql.Row(f"{method}{number}")
            try:
                found = row.formula(jpql.condition(text))
            except Unsupported as reason:
                facts.append((f"{name} can be modelled", False, str(reason)))
                continue
            foreign = z3.Or(*[row.value(f"{alias[1]}.{column}") != row.value(TENANT) for column in OWNERS[entity]])
            never.append((f"{name} keeps to the tenant", z3.And(found, foreign)))
            possible.append((f"{name} finds something", found))
    facts.append(("there are queries to check", len(never) > 10, f"{len(never)}"))

    def row_found(model):
        return {re.sub(r"^\w+(?:\[(.*)\]|: (.*))$", lambda m: m[1] or m[2], str(d)): str(model[d]) for d in model.decls()}

    return Problem([], never, possible, facts, sources.files, witness=row_found)
