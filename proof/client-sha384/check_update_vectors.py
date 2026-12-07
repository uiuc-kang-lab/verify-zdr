#!/usr/bin/env python3
"""Compare native SHA384_Update context fields with a reference after each call."""
import argparse
import json
from pathlib import Path
import random
import struct
import subprocess
import tempfile

from check_vectors import MASK, build_linked_runner, compression, proof


def check(runner, qemu):
    constants = struct.unpack("<80Q", proof.fips_round_constants())
    counts = {}
    for name, capability in (("scalar", 0), ("armv8_sha512", 64)):
        source = random.Random(384_128)
        cases = 0
        for used in range(128):
            space = 128 - used
            for size in sorted({0, max(1, space - 1), space, space + 1, space + 128, space + 259}):
                initial = struct.unpack("<8Q", source.randbytes(64))
                low = MASK - 7 if size == space else source.getrandbits(64)
                high = MASK if used % 2 else source.getrandbits(64)
                buf = source.randbytes(128)
                chunk = source.randbytes(size)
                context = struct.pack("<10Q128s2I", *initial, low, high, buf, used, 48)
                packet = struct.pack("<II", capability, size) + context + chunk
                out = subprocess.run([qemu, "-cpu", "max", runner], input=packet, capture_output=True, timeout=20)
                if out.returncode or len(out.stdout) != 216:
                    raise ValueError(f"{name} updater failed with {used} pending bytes and {size} input bytes")
                state = initial
                data = buf[:used] + chunk
                end = len(data) - len(data) % 128
                for off in range(0, end, 128):
                    state = compression(state, data[off:off + 128], constants)
                bits = (((high << 64) + low) + size * 8) % (1 << 128)
                words = struct.unpack("<10Q128s2I", out.stdout)
                pending = data[end:]
                if (words[:8] != state or words[8:10] != (bits & MASK, bits >> 64)
                        or words[-2:] != (len(pending), 48) or words[10][:len(pending)] != pending):
                    raise ValueError(f"{name} context disagrees with {used} pending bytes and {size} input bytes")
                cases += 1
        counts[name] = cases
    return counts


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("elf", type=Path)
    args.add_argument("--clang", default="clang")
    args.add_argument("--lld", default="ld.lld")
    args.add_argument("--qemu", default="qemu-aarch64")
    options = args.parse_args()
    layout = json.loads(proof.LAYOUT.read_text())
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        proof.bind(options.elf, work, proof.CLIENT, layout)
        runner = build_linked_runner(options.elf, work, options.clang, options.lld, {"sha384_update": layout["update"]},
                                     (proof.HERE / "update_vectors.S").read_text(), proof.CLIENT)
        print(json.dumps({"elf_sha256": proof.CLIENT, "context_cases": check(runner, options.qemu)}, indent=2))


if __name__ == "__main__":
    main()
