#!/usr/bin/env python3
"""Check native FIPS chaining on both CPU paths with an inaccessible page after the final block."""
import argparse
import json
from pathlib import Path
import random
import struct
import subprocess
import tempfile

from check_vectors import build_linked_runner, compression, proof

COUNTS = tuple(range(1, 17)) + (31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256)


def run(artifact, clang, lld, qemu):
    layout = json.loads(proof.LAYOUT.read_text())
    constants = struct.unpack("<80Q", proof.fips_round_constants())
    rng = random.Random(384512)
    counts = {"scalar": 0, "armv8_sha512": 0}
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        proof.bind(artifact, work, proof.CLIENT, layout)
        runner = build_linked_runner(artifact, work, clang, lld, {"dispatcher": layout["dispatcher"]},
                                     (proof.HERE / "bulk_vectors.S").read_text(), proof.CLIENT)
        for n in COUNTS:
            for vector in range(4):
                start = rng.randbytes(64)
                data = (bytes(128 * n) if vector == 0 else
                        bytes([255]) * (128 * n) if vector == 1 else rng.randbytes(128 * n))
                state = struct.unpack("<8Q", start)
                for offset in range(0, len(data), 128):
                    state = compression(state, data[offset:offset + 128], constants)
                wanted = struct.pack("<8Q", *state)
                for path, cpu, cap in (("scalar", "cortex-a53", 0), ("armv8_sha512", "max", 64)):
                    result = subprocess.run([qemu, "-cpu", cpu, str(runner)], input=struct.pack("<II", n, cap) + start + data,
                                            capture_output=True, timeout=30)
                    if result.returncode or result.stdout != wanted:
                        raise ValueError(f"Wrong {path} result or access beyond {n} blocks, exit {result.returncode}")
                    counts[path] += 1
    return dict(elf_sha256=proof.CLIENT, block_counts=COUNTS, guarded_contexts=counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    print(json.dumps(run(args.elf, args.clang, args.lld, args.qemu), indent=2))
