"""Who may call: bearer tokens from a file, {"<token>": {"client_id": ..., "scopes": [...]}}, as in Metron."""

from __future__ import annotations

import hmac
import json
import stat
from dataclasses import dataclass, field
from pathlib import Path

from ..contracts import LogosError

SHORTEST_TOKEN = 32
CHECK, PROVE = "logos:check", "logos:prove"


@dataclass(frozen=True)
class Caller:
    id: str
    scopes: frozenset[str]


LOCAL = Caller("stdio", frozenset({CHECK, PROVE}))


@dataclass
class Tokens:
    """A changed file counts from the next request on. One that cannot be read lets nobody in."""

    path: Path
    _stamp: tuple[int, int] | None = None
    _callers: dict[str, Caller] = field(default_factory=dict)

    def load(self) -> None:
        found = self.path.stat()
        stamp = (found.st_mtime_ns, found.st_ino)
        if stamp == self._stamp:
            return
        self._callers = {}
        if stat.S_IMODE(found.st_mode) & 0o007:
            raise LogosError("CONFIGURATION", f"{self.path} may be read by everybody")
        callers = {}
        for token, entry in json.loads(self.path.read_text(encoding="utf-8")).items():
            if len(token) < SHORTEST_TOKEN:
                raise LogosError("CONFIGURATION", f"a token in {self.path} is shorter than {SHORTEST_TOKEN} characters")
            if unknown := set(entry["scopes"]) - {CHECK, PROVE}:
                raise LogosError("CONFIGURATION", f"unknown scopes: {', '.join(sorted(unknown))}")
            callers[token] = Caller(entry["client_id"], frozenset(entry["scopes"]))
        if not callers:
            raise LogosError("CONFIGURATION", f"{self.path} holds no token")
        self._callers, self._stamp = callers, stamp

    def caller(self, token: str) -> Caller | None:
        try:
            self.load()
        except (OSError, ValueError, KeyError, TypeError, AttributeError, LogosError):
            self._stamp, self._callers = None, {}
        found = None
        for known, caller in self._callers.items():  # all of them, so the time tells nothing
            if hmac.compare_digest(known.encode(), token.encode()):
                found = caller
        return found
