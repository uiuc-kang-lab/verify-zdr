#!/usr/bin/env python3
"""Exercise all valid signed lookup digits in the linked candidate."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from check_edwards_group_vectors import COORDINATE, P, residue
from check_edwards_selector import edwards, linked_constants, primitives
from check_primitive_vectors import build_linked_runner

HERE = Path(__file__).resolve().parent


def make_table(case):
    table = []
    for row in range(8):
        point = []
        for field in range(4):
            values = []
            for limb in range(5):
                digest = hashlib.sha256(f"edwards-selector-{case}-{row}-{field}-{limb}".encode()).digest()
                width = 52 if field == 3 else 64
                values.append(int.from_bytes(digest[:8], "little") % 2**width)
            point.append(tuple(values))
        table.append(point)
    if case < 2:
        table[0][3] = (case * (2**52 - 1),) * 5
    return table


def cases():
    one = (1, 0, 0, 0, 0)
    identity = (one, one, one, (0,) * 5)
    for case in range(8):
        rows = make_table(case)
        table = b"".join(COORDINATE.pack(*limbs) for row in rows for limbs in row)
        for digit in range(-8, 9):
            a, b, z, t = rows[abs(digit) - 1] if digit else identity
            packet = table + bytes([digit % 256])
            if digit < 0:
                a, b = b, a
            yield case, digit, packet, (a, b, z), (-residue(t) if digit < 0 else residue(t)) % P


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    layout = json.loads(edwards.LAYOUT.read_text())
    data = args.elf.read_bytes()
    linked_constants(data, layout)
    primitive_layout = json.loads(primitives.LAYOUT.read_text())
    entries = {"edwards_select": layout["edwards_select"], "dalek_black_box": primitive_layout["dalek_black_box"]}
    examples = list(cases())
    with tempfile.TemporaryDirectory() as work:
        exe = build_linked_runner(args.elf, Path(work), args.clang, args.lld, entries,
                                  (HERE / "edwards_selector_vectors.S").read_text())
        result = subprocess.run([args.qemu, exe], input=b"".join(e[2] for e in examples),
                                capture_output=True, check=True, timeout=90)
    if len(result.stdout) != 160 * len(examples):
        raise ValueError("unexpected number of selector results")
    for i, (case, digit, _, xyz, t) in enumerate(examples):
        words = [COORDINATE.unpack_from(result.stdout, 160 * i + 40 * k) for k in range(4)]
        if tuple(words[:3]) != xyz or residue(words[3]) != t or max(words[3]) >= 2**52:
            raise ValueError(f"incorrect signed selection for table {case}, digit {digit}")
    print(json.dumps({"elf_sha256": hashlib.sha256(data).hexdigest(), "tables": 8,
                      "signed_digits_per_table": 17, "native_selections": len(examples)}, indent=2))


if __name__ == "__main__":
    main()
