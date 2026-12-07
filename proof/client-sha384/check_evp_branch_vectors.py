#!/usr/bin/env python3
"""Exercise the complete EVP_DigestUpdate transfer on a prepared SHA-384 provider context."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from check_vectors import build_linked_runner, proof


def run(elf, clang, lld, qemu):
    profile = json.loads(proof.LAYOUT.read_text())
    traced = json.loads((proof.HERE / "evidence-adapter.json").read_text())["native_entrypoints"]
    entries = {"native_" + name: profile[name] for name in ("init", "update", "final")}
    entries["evp_update"] = traced["EVP_DigestUpdate"]
    checks = {}
    with tempfile.TemporaryDirectory() as directory:
        runner = build_linked_runner(elf, Path(directory), clang, lld, entries,
                                     (proof.HERE / "evp_branch_vectors.S").read_text(), proof.CLIENT)
        for cpu, capability in (("cortex-a53", 0), ("max", 64)):
            checks[cpu] = 0
            for size in range(513):
                message = hashlib.shake_256(struct.pack(">I", size)).digest(size)
                packet = struct.pack("<II", size, capability) + message
                result = subprocess.run([qemu, "-cpu", cpu, runner], input=packet, capture_output=True, timeout=30)
                if result.returncode or result.stdout != hashlib.sha384(message).digest():
                    raise ValueError(f"Incorrect digest from the selected provider on {cpu} with {size} bytes")
                checks[cpu] += 1
    return {"elf_sha256": proof.CLIENT, "provider_digests": checks}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    print(json.dumps(run(args.elf, args.clang, args.lld, args.qemu), indent=2))
