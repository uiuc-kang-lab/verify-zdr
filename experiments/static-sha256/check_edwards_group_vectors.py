#!/usr/bin/env python3
"""Exercise the linked Edwards addition and doubling routines against field arithmetic."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from check_primitive_vectors import build_linked_runner
from check_edwards_vectors import P

HERE = Path(__file__).resolve().parent
COORDINATE = struct.Struct("<5Q")


def residue(limbs):
    return sum(limb << (51 * i) for i, limb in enumerate(limbs)) % P


def points():
    for value in (0, 1, 2**51 - 1, 2**51, 2**52 - 1):
        yield [(value,) * 5] * 8
    for case in range(48):
        point = []
        for field in range(8):
            bits = 52 if field < 4 else 53
            limbs = []
            for i in range(5):
                digest = hashlib.sha256(f"edwards-group-{case}-{field}-{i}".encode()).digest()
                limbs.append(int.from_bytes(digest[:8], "little") % 2**bits)
            point.append(limbs)
        yield point


def cases():
    for i, point in enumerate(points()):
        x, y, z, t, plus, minus, nz, nt = map(residue, point)
        pp, mm, zz, tt = (y + x) * plus, (y - x) * minus, z * nz, t * nt
        xx, yy, zz2 = x * x, y * y, 2 * z * z
        pair = b"".join(COORDINATE.pack(*limbs) for limbs in point)
        yield f"add {i}", pair + b"\x00", [v % P for v in (pp - mm, pp + mm, 2 * zz + tt, 2 * zz - tt)]
        yield f"double {i}", pair + b"\x01", [v % P for v in ((x + y)**2 - (yy + xx), yy + xx, yy - xx, zz2 - (yy - xx))]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    layout = json.loads((HERE / "edwards-layout.json").read_text())
    with tempfile.TemporaryDirectory() as work:
        exe = build_linked_runner(args.elf, Path(work), args.clang, args.lld, layout, (HERE / "edwards_group_vectors.S").read_text())
        examples = list(cases())
        result = subprocess.run([args.qemu, exe], input=b"".join(packet for _, packet, _ in examples), capture_output=True, check=True, timeout=90)
    if len(result.stdout) != len(examples) * 160:
        raise ValueError("unexpected number of returned field elements")
    for i, (name, _, expected) in enumerate(examples):
        limbs = [COORDINATE.unpack_from(result.stdout, 160*i + 40*j) for j in range(4)]
        if [residue(f) for f in limbs] != expected:
            raise ValueError(f"incorrect field residues for {name}")
        for field, bits in zip(limbs, (52, 53, 53, 52)):
            if max(field) >= 2**bits:
                raise ValueError(f"field limb range exceeded for {name}")
    print(json.dumps({"elf_sha256": hashlib.sha256(args.elf.read_bytes()).hexdigest(),
                      "projective_niels_additions": len(examples) // 2,
                      "projective_doublings": len(examples) // 2}, indent=2))


if __name__ == "__main__":
    main()
