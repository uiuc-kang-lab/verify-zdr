"""Read the cofactor from each selected real group setup, including the key-attached copy."""

from unittest.mock import patch
from pathlib import Path
import sys

sys.path.insert(
    0, str(Path(__file__).resolve().parent.parent / "client-p384-mont-context")
)
import binding_context
from linked_context import Image


def check_groups(elf):
    rows = []
    original = binding_context.group_fields

    def observe(m, g):
        original(m, g)
        cofactor = m.load(g + 24)
        if not (
            cofactor
            and m.number(cofactor) == 1
            and m.load(cofactor + 8, 4) == 1
            and m.load(cofactor + 16, 4) == 0
            and m.load(m.load(cofactor)) == 1
        ):
            raise ValueError("wrong selected physical cofactor")
        rows.append("top 1, sign 0, word 1")

    with patch.object(binding_context, "group_fields", observe):
        binding_context.named(Image(elf))
    if len(rows) != 3:
        raise ValueError("missing selected copied group")
    return dict(zip(("named", "duplicated", "key_attached"), rows, strict=True))
