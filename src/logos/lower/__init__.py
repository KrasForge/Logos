"""Translators from policy languages to Z3. A construct they have no model for is an error, never a guess."""

from __future__ import annotations


class Unsupported(Exception):
    """The text uses something that cannot be modelled, so nothing can be said about it."""
