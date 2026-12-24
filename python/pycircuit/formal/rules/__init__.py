"""Static verified stateful rewrite rule packs compiled from `formal-model/PycHwModel`."""

from __future__ import annotations

import json
from pathlib import Path

RULE_PACK_PATH = Path(__file__).resolve().parent / "rule_pack.json"


def load_builtin_rule_pack() -> dict[str, object]:
    """Load the builtin Lean-4-backed stateful rewrite rule pack (`0` Lean runtime dependency)."""
    return json.loads(RULE_PACK_PATH.read_text(encoding="utf-8"))
