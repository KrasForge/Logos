"""Translators from policy and economic languages to Z3 and checked Rust. A construct they have no model for is an error, never a guess."""

from __future__ import annotations

from .mev_sizing import lower_mev_sizing_u256


class Unsupported(Exception):
    """The text uses something that cannot be modelled, so nothing can be said about it."""


__all__ = ["Unsupported", "lower_mev_sizing_u256"]
