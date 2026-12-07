#!/usr/bin/env python3
"""Compare linked Dalek scalar multiplication with affine Edwards25519 addition."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from check_edwards_group_vectors import COORDINATE, P, residue
from check_edwards_scalar import edwards, linked_constants, primitives
from check_edwards_table_vectors import edwards_add, projective_packet
from check_primitive_vectors import build_linked_runner

HERE = Path(__file__).resolve().parent


def affine_multiple(point, scalar):
    result = (0, 1)
    while scalar:
        if scalar & 1:
            result = edwards_add(result, point)
        point = edwards_add(point, point)
        scalar >>= 1
    return result


def cases(basepoint):
    scalars = [0, 1, 2, 7, 8, 9, 15, 16, 17, 127, 128, (1 << 254), (1 << 255) - 1]
    for i in range(15):
        digest = hashlib.sha256(f"edwards-native-scalar-{i}".encode()).digest()
        scalars.append(int.from_bytes(digest, "little") % (1 << 255))
    point = (0, 1)
    for i, scalar in enumerate(scalars):
        packet = projective_packet(point, i) + scalar.to_bytes(32, "little")
        yield packet, affine_multiple(point, scalar)
        point = edwards_add(point, basepoint)
    for i, (point, scalar) in enumerate((
        (basepoint, 0), (basepoint, 1), (basepoint, (1 << 255) - 1),
        ((0, 1), (1 << 255) - 1), ((0, P - 1), 3), ((0, P - 1), 4),
    ), start=len(scalars)):
        packet = projective_packet(point, i) + scalar.to_bytes(32, "little")
        yield packet, affine_multiple(point, scalar)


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
    rows = layout["mul_base_clamped"]["basepoint"]["little_endian_u64"]
    vectors = list(cases((residue(rows[:5]), residue(rows[5:10]))))
    entries = {name: layout[name] for name in
               ("edwards_scalar_mul", "edwards_select", "edwards_table", "edwards_add", "edwards_double")}
    field_layout = json.loads(primitives.LAYOUT.read_text())
    entries.update({name: field_layout[name] for name in ("dalek_fieldmul", "dalek_pow2k", "dalek_black_box")})
    entries["memcpy"] = json.loads(primitives.integration.LAYOUT.read_text())["memcpy"]
    with tempfile.TemporaryDirectory() as directory:
        assembly = "#define CHECK_EDWARDS_SCALAR\n" + (HERE / "edwards_table_vectors.S").read_text()
        runner = build_linked_runner(args.elf, Path(directory), args.clang, args.lld, entries, assembly)
        packet = b"".join(case for case, _ in vectors)
        result = subprocess.run([args.qemu, runner], input=packet, capture_output=True, check=True, timeout=90)
    if len(result.stdout) != 160 * len(vectors):
        raise ValueError("unexpected number of scalar multiplication results")
    for i, (_, (x, y)) in enumerate(vectors):
        fields = [COORDINATE.unpack_from(result.stdout, 160 * i + 40 * k) for k in range(4)]
        px, py, pz, pt = map(residue, fields)
        if (not pz or (px - x * pz) % P or (py - y * pz) % P or (pt - x * y * pz) % P
                or any(max(limbs) >= 2**52 for limbs in fields)):
            raise ValueError(f"incorrect native scalar multiplication for case {i}")
    print(json.dumps({"elf_sha256": hashlib.sha256(data).hexdigest(), "native_scalar_multiplications": len(vectors)}, indent=2))


if __name__ == "__main__":
    main()
