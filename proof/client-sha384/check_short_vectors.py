#!/usr/bin/env python3
"""Exercise the selected OpenSSL provider for every two-way split below one SHA-384 block."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from check_vectors import build_linked_runner, proof


def compare(runner, qemu):
    counts = {}
    messages = [hashlib.shake_256(length.to_bytes(2, "big")).digest(length) for length in range(128)]
    for path, capability in (("scalar", 0), ("armv8_sha512", 64)):
        checked = 0
        for message in messages:
            expected = hashlib.sha384(message).digest()
            for split in range(len(message) + 1):
                packet = struct.pack("<4I", 0, len(message), split, capability) + message
                completed = subprocess.run([qemu, "-cpu", "max", runner], input=packet,
                                           capture_output=True, timeout=20)
                if completed.returncode or completed.stdout != expected:
                    raise ValueError(f"Incorrect {path} digest at length {len(message)}, split {split}")
                checked += 1
        counts[path] = checked
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        layout = json.loads(proof.LAYOUT.read_text())
        proof.bind(args.elf, work, proof.CLIENT, layout)
        runner = build_linked_runner(args.elf, work, args.clang, args.lld,
                                     {"dispatcher": layout["dispatcher"], "sha384_final": layout["final"]},
                                     (proof.HERE / "vectors.S").read_text(), proof.CLIENT)
        result = compare(runner, args.qemu)
    print(json.dumps({"elf_sha256": proof.CLIENT, "short_digests": result}, indent=2))


if __name__ == "__main__":
    main()
