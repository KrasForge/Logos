"""Architectural Datalog firewall rules (Soufflé 2.5) enforced by Logos."""

from pathlib import Path

ARCH_CHORA_DL = Path(__file__).with_name("arch_chora.dl")

__all__ = ["ARCH_CHORA_DL"]
