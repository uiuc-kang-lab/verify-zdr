#!/usr/bin/env python3
"""Check the three native SHA-384 entry points on inputs ending at a guard page."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from check_vectors import build_linked_runner, proof


def run(elf, clang, lld, qemu):
    sizes = sorted(set(range(512)) | {4_095, 4_096, 4_097, 4_309, 32_767, 32_768, 32_769})
    counts = {"scalar": 0, "armv8_sha512": 0}
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        layout = json.loads(proof.LAYOUT.read_text())
        proof.bind(elf, work, proof.CLIENT, layout)
        entries = {"sha384_" + name: layout[name] for name in ("init", "update", "final")}
        runner = build_linked_runner(elf, work, clang, lld, entries,
                                     (proof.HERE / "one_update_vectors.S").read_text(), proof.CLIENT)
        for size in sizes:
            message = hashlib.shake_256(struct.pack(">I", size)).digest(size)
            expected = hashlib.sha384(message).digest()
            for path, cpu, cap in (("scalar", "cortex-a53", 0), ("armv8_sha512", "max", 64)):
                result = subprocess.run([qemu, "-cpu", cpu, runner], input=struct.pack("<II", size, cap) + message,
                                        capture_output=True, timeout=30)
                if result.returncode or result.stdout != expected:
                    raise ValueError(f"Incorrect {path} digest or guard-page access at length {size}, exit {result.returncode}")
                counts[path] += 1
    return {"elf_sha256": proof.CLIENT, "guarded_digests": counts, "largest_message_bytes": max(sizes)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    print(json.dumps(run(args.elf, args.clang, args.lld, args.qemu), indent=2))
