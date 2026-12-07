"""Read the public named-field descriptor in the replayed constructor's ordinary layouts."""

import json
from pathlib import Path
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "client-p384-mont-context"))
import binding_context as origin
from linked_context import Image
from check_context import normalized


def run(elf):
    image = Image(elf)
    inspected = []
    previous = origin.group_fields

    def check_public_field(state, group):
        previous(state, group)
        field = state.load(group + 64)
        flags = state.load(field + 20, 4)
        if state.number(field) != origin.P or flags & 4:
            raise ValueError("unexpected ordinary named field flags")
        inspected.append(flags)

    with patch.object(origin, "group_fields", check_public_field):
        origin.named(image)
    if len(inspected) != 3:
        raise ValueError("incomplete named/duplicated/attached group check")
    fresh = origin.exercise(image, origin.P)
    if fresh.cuts["padded_result"] != 2:
        raise ValueError("missing repeated successful fresh field setup")
    return dict(
        named_duplicate_attached_public_field_flags=inspected,
        separate_successful_fresh_field_setups=fresh.cuts["padded_result"],
        fresh_context=normalized(origin.P),
    )


if __name__ == "__main__":
    print(json.dumps(run(Path(sys.argv[1])), sort_keys=True))
