#!/usr/bin/env python3
"""Run the linked Snow setters and Edwards-to-Montgomery projection in QEMU."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey

import check_integration as proof
from check_primitive_vectors import build_linked_runner

HERE = Path(__file__).resolve().parent
P = 2**255 - 19


def cases():
    # RFC 7748 §6.1 publishes both scalars and the corresponding public keys.
    published = (
        ("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a",
         "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"),
        ("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb",
         "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"),
    )
    base = X25519PublicKey.from_public_bytes((9).to_bytes(32, "little"))

    def public(key):
        return X25519PrivateKey.from_private_bytes(key).exchange(base)

    reset = bytes(32) + public(bytes(32))
    keys = [(bytes.fromhex(k), bytes.fromhex(v)) for k, v in published]
    for key in [bytes(32), bytes([255]) * 32] + [hashlib.sha256(f"edwards-set-{i}".encode()).digest() for i in range(32)]:
        keys.append((key, public(key)))
    for i, (key, result) in enumerate(keys):
        yield f"set and reset {i}", bytes(1) + key + bytes(128), key + result + reset

    one, zero = (1, 0, 0, 0, 0), (0,) * 5
    pairs = [(zero, zero), (one, one), (zero, one), (one, zero), ((2**52-1,) * 5, (2**52-1,) * 5)]
    for i in range(36):
        limbs = [int.from_bytes(hashlib.sha256(f"edwards-u-{i}-{j}".encode()).digest()[:8], "little") % 2**52 for j in range(10)]
        pairs.append((limbs[:5], limbs[5:]))
    for i, (y, z) in enumerate(pairs):
        yv, zv = (sum(a << (51*j) for j, a in enumerate(f)) for f in (y, z))
        value = (zv+yv) * pow((zv-yv) % P, P-2, P) % P
        # Supplied X and T need no group relation for this value theorem.
        point = struct.pack("<20Q", *one, *y, *z, *zero)
        yield f"projection {i}", b"\x01" + point, value.to_bytes(32, "little")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    layout = json.loads((HERE / "edwards-layout.json").read_text())
    layout["snow_set"] = json.loads((HERE / "native-boundary-layout.json").read_text())["snow_set"]
    with tempfile.TemporaryDirectory() as directory:
        runner = build_linked_runner(args.elf, Path(directory), args.clang, args.lld, layout, (HERE / "edwards_vectors.S").read_text())
        examples = list(cases())
        run = subprocess.run([args.qemu, runner], input=b"".join(packet for _, packet, _ in examples),
                             capture_output=True, check=True, timeout=90)
        pos = 0
        for name, _, expected in examples:
            if run.stdout[pos:pos + len(expected)] != expected:
                raise ValueError(f"wrong linked output for {name}")
            pos += len(expected)
        if len(run.stdout) != pos:
            raise ValueError("unexpected extra output from linked routine")
    print(json.dumps({"elf_sha256": proof.prepare_reset.RECORDED, "setter_pairs": 36,
                      "linked_setter_calls": 72, "raw_projections": 41}, indent=2))


if __name__ == "__main__":
    main()
