"""Run false alternatives on the original decoded exponentiation paths."""

import json
from pathlib import Path
import sys

from sliding import Sliding, linked
from word_scan import Word


def rejection(name, action, expected):
    try:
        action()
    except (ValueError, AssertionError) as error:
        if expected not in str(error):
            raise ValueError(f"{name} failed for another reason: {error}") from error
        return expected
    raise ValueError(f"false claim survived: {name}")


def run(path, solver):
    _, code, pcs = linked(path)
    controls = {}
    variants = [
        (
            "use another window power",
            0x3A42E4,
            ("mov", "w8, wzr"),
            (0, 0, 0),
            "wrong computed exponent",
        ),
        ("decode another accumulator", 0x3A43FC, ("mov", "x1, x23"), (0, 0, 0), "wrong decode"),
        ("replace the flagged base", 0x3A3DC0, ("mov", "x1, x23"), (4, 0, 0), "wrong fixed entry"),
    ]
    for name, address, replacement, flags, expected in variants:
        mutated = {**code, address: replacement}

        def scan():
            Sliding(mutated, pcs, 6, flags, 6, 1).result(solver)

        controls[name] = rejection(name, scan, expected)

    for name, address, replacement, expected in [
        (
            "skip an exponent bit",
            0x3A3B50,
            ("sub", "w1, w1, #2"),
            "wrong actual exponent bit enumeration",
        ),
        (
            "reuse the dividend as the remainder destination",
            0x3A3AF8,
            ("mov", "x1, x2"),
            "wrong spill remainder call",
        ),
        (
            "alter the modulus of the new context",
            0x3A3C54,
            ("mov", "x1, x19"),
            "wrong fresh context",
        ),
    ]:
        mutated = {**code, address: replacement}

        def scan_word():
            Word(mutated, pcs, 2, 2).result()

        controls[name] = rejection(name, scan_word, expected)
    controls["join bases with different word overflow decisions"] = rejection(
        "mixed interval",
        lambda: Word(code, pcs, 2, 0xFFFFFFFFFFFFFFFF).result(),
        "mixed overflow interval",
    )
    return controls


if __name__ == "__main__":
    print(json.dumps(run(Path(sys.argv[1]), Path(sys.argv[2])), sort_keys=True))
