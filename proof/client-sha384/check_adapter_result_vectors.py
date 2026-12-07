#!/usr/bin/env python3
"""Exercise every representable HashBytes length at the actual Rust SHA-384 return continuation."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from check_vectors import build_linked_runner, proof


def run(elf, clang, lld, qemu):
    source = proof.HERE / "adapter_result_vectors.S"
    symbol = json.loads((proof.HERE / "evidence-adapter.json").read_text())["native_entrypoints"]["nitro_hash384"]
    with tempfile.TemporaryDirectory() as directory:
        runner = build_linked_runner(elf, Path(directory), clang, lld, {"nitro": symbol}, source.read_text(), proof.CLIENT)
        for length in range(65):
            digest = hashlib.shake_256(bytes([length])).digest(64)
            record = bytes(8) + digest + struct.pack("<Q", length)
            expected = bytes([1]) + digest[:48] if length == 48 else bytes([0]) + bytes([0xA5]) * 48
            result = subprocess.run([qemu, "-cpu", "cortex-a53", runner], input=record, capture_output=True, timeout=20)
            if result.returncode or result.stdout != expected:
                raise ValueError(f"Unexpected Rust Option encoding or stack return at length {length}")
    return {"elf_sha256": proof.CLIENT, "successful_48_byte_results": 1, "wrong_lengths_rejected": 64}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    print(json.dumps(run(args.elf, args.clang, args.lld, args.qemu), indent=2))
