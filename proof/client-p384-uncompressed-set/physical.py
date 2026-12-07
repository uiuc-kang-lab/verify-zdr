"""Inspect the same physical group and a fresh point in the checked constructor replay."""

from unittest.mock import patch
import binding_context as binding
from linked_context import Image
from dispatch import B, GROUP_METHOD, P
from layout import require


def inspect(elf):
    image = Image(elf)
    groups = []
    original = binding.group_fields

    def capture(machine, group):
        original(machine, group)
        groups.append(group)

    with patch.object(binding, "group_fields", capture):
        machine = binding.named(image)
    require(len(set(groups)) == 3, "missing original or copied group")
    rows = {}
    radix = 1 << 384
    expected = {64: P, 96: (P - 3) * radix % P, 104: B * radix % P, 128: radix % P}
    for label, g in zip(("named", "duplicated", "key_attached"), groups, strict=True):
        enc = {}
        pointers = []
        for offset, value in expected.items():
            bn = machine.load(g + offset)
            pointers.append(bn)
            top = machine.load(bn + 8, 4)
            require(
                machine.number(bn) == value
                and top == (value.bit_length() + 63) // 64
                and machine.load(bn + 16, 4) == 0,
                "group coefficient, modulus or one shape",
            )
            enc[offset] = top
        mont = machine.load(g + 120)
        require(
            mont not in pointers
            and machine.load(mont + 32, 4) == 6
            and machine.number(mont + 24) == P,
            "different simple-group and Montgomery prime",
        )
        point = machine.call("EC_POINT_new", g)
        require(
            machine.load(point) == machine.load(g) == GROUP_METHOD
            and machine.load(point + 8, 4) == machine.load(g + 32, 4) == 715,
            "new point method or name",
        )
        require(
            machine.load(point + 40, 4) == 0, "fresh point unit flag was not cleared"
        )
        coords = [machine.load(point + offset) for offset in (16, 24, 32)]
        require(
            all(coords)
            and len(set(coords + pointers + [mont, point, g]))
            == len(coords + pointers) + 3,
            "fresh point shares a coordinate or public field object",
        )
        for c in coords:
            require(
                machine.number(c) == 0
                and machine.load(c + 8, 4) == 0
                and machine.load(c + 16, 4) == 0,
                "new point does not have cleared coordinates",
            )
        rows[label] = {
            "group_field_tops": enc,
            "new_point_curve_name": 715,
            "distinct_coordinates": 3,
            "native_field_and_montgomery_prime_equal": True,
        }
    return rows
