"""Project directory locations, resolved relative to the installed package.

Scripts and figure generators should take their output locations from here
rather than hard-coding absolute paths, so the project stays relocatable.
"""

from __future__ import annotations

from pathlib import Path

PACKAGE_ROOT = Path(__file__).resolve().parent
PROJECT_ROOT = PACKAGE_ROOT.parent

TABLES = PROJECT_ROOT / "tables"
FIGURES = PROJECT_ROOT / "figures"

__all__ = ["FIGURES", "PACKAGE_ROOT", "PROJECT_ROOT", "TABLES"]
