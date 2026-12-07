#!/usr/bin/env python3
"""Check the eight projective Niels multiples returned by the linked Dalek table builder."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from check_edwards_group_vectors import COORDINATE, P, residue
from check_edwards_table import edwards, linked_constants, primitives
from check_primitive_vectors import build_linked_runner

HERE = Path(__file__).resolve().parent
D = (-121665 * pow(121666, -1, P)) % P


def edwards_add(p, q):
    x, y = p
    u, v = q
    product = D * x * u * y * v % P
    return ((x * v + y * u) * pow(1 + product, -1, P) % P,
            (y * v + x * u) * pow(1 - product, -1, P) % P)


def projective_packet(point, case):
    x, y = point
    z = int.from_bytes(hashlib.sha256(f"edwards-table-scale-{case}".encode()).digest(), "little") % P or 1
    packet = bytearray()
    for value in (x * z, y * z, z, x * y * z):
        v = value % P
        packet.extend(COORDINATE.pack(*((v >> (51 * i)) % 2**51 for i in range(5))))
    return bytes(packet)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    data = args.elf.read_bytes()
    layout = json.loads(edwards.LAYOUT.read_text())
    linked_constants(data, layout)
    base = layout["mul_base_clamped"]["basepoint"]["little_endian_u64"]
    basepoint = residue(base[:5]), residue(base[5:10])
    point = (0, 1)
    cases = []
    for i in range(18):
        cases.append((point, projective_packet(point, i)))
        point = edwards_add(point, basepoint)
    entries = {name: layout[name] for name in ("edwards_table", "edwards_add")}
    entries["dalek_fieldmul"] = json.loads(primitives.LAYOUT.read_text())["dalek_fieldmul"]
    entries["memcpy"] = json.loads(primitives.integration.LAYOUT.read_text())["memcpy"]
    with tempfile.TemporaryDirectory() as temp:
        exe = build_linked_runner(args.elf, Path(temp), args.clang, args.lld, entries,
                                  (HERE / "edwards_table_vectors.S").read_text())
        result = subprocess.run([args.qemu, exe], input=b"".join(packet for _, packet in cases),
                                capture_output=True, check=True, timeout=90)
    if len(result.stdout) != len(cases) * 1280:
        raise ValueError("unexpected number of native table rows")
    for i, (point, _) in enumerate(cases):
        multiple = (0, 1)
        for j in range(8):
            multiple = edwards_add(multiple, point)
            coords = [COORDINATE.unpack_from(result.stdout, 1280*i + 160*j + 40*k) for k in range(4)]
            a, b, z, t = map(residue, coords)
            x, y = multiple
            if (not z or (a-b-2*z*x) % P or (a+b-2*z*y) % P or (t-2*D*x*y*z) % P
                    or any(max(limbs) >= 2**53 for limbs in coords) or max(coords[3]) >= 2**52):
                raise ValueError(f"incorrect projective point for case {i}, multiple {j+1}")
    print(json.dumps({"elf_sha256": hashlib.sha256(data).hexdigest(), "native_tables": len(cases),
                      "projective_niels_multiples": 8 * len(cases)}, indent=2))


if __name__ == "__main__":
    main()
