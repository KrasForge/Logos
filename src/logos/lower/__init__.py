"""Translators from policy and economic languages to Z3 and checked Rust. A construct they have no model for is an error, never a guess."""

from __future__ import annotations


class Unsupported(Exception):
    """The text uses something that cannot be modelled, so nothing can be said about it."""


from . import glossa, rdl  # noqa: E402
from .glossa import emit_model  # noqa: E402
from .mev_sizing import lower_mev_sizing_u256  # noqa: E402
from .rdl import emit_rdl  # noqa: E402

__all__ = ["Unsupported", "emit_model", "emit_rdl", "glossa", "lower_mev_sizing_u256", "rdl"]
