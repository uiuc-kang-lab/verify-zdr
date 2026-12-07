#!/usr/bin/env python3
"""Compare every fixture byte before and after each real cleanup return."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES
from embedding_vectors import build_linked_runner
from generation_cleanup import layout
from kv_lifetime_machine import require

SIZE = 1 << 20
FRAME = 3 << 12
OWNER = 4 << 12
CACHE = 175 << 12
# Both routes, empty slices, thresholds in both zero-fill implementations,
# non-cache-line lengths and the real 151,936-logit success extent.
CASES = [
    (clear, out, logits, shift)
    for clear in (0, 1)
    for out, logits, shift in [
        (0, 0, 0),
        (1, 4, 4),
        (18, 23, 12),
        (25, 39, 28),
        (41, 48, 60),
        (64, 151936, 8),
    ]
]


def check_image(before, after, abi, clear, words, logits, shift):
    require(len(before) == len(after) == SIZE, "incomplete native image")
    want = bytearray(before)

    def zero(at, n):
        want[at : at + n] = bytes(n)

    zero(CACHE, 229376)
    zero(OWNER + 104, 69632)
    for i in (40, 48, 80):
        zero(OWNER + i, 8)
    want[OWNER + 88] = 1
    if clear:
        zero((22 << 12) + shift, 4 * words)
    zero((25 << 12) + shift, 4 * logits)
    # Three reset spill slots contain private ABI values; the fourth is padding.
    want[FRAME - 32 : FRAME - 8] = after[FRAME - 32 : FRAME - 8]
    require(after == want, "native cleanup memory or adjacent bytes")
    require(
        abi == before[FRAME + 64 : FRAME + 160] + struct.pack("<Q", FRAME + 160),
        "native return SP/LR or saved registers",
    )


def run(elf, clang, lld, qemu):
    h = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(h in IMAGES, "unknown service ELF")
    with tempfile.TemporaryDirectory() as d:
        runner = build_linked_runner(
            elf,
            Path(d),
            clang,
            lld,
            layout(),
            (HERE / "generation_cleanup_fixture.S").read_text(),
            h,
        )
        for cpu in ("max", "cortex-a53"):
            for row in CASES:
                r = subprocess.run(
                    [qemu, "-cpu", cpu, runner],
                    input=struct.pack("<4Q", *row),
                    capture_output=True,
                    check=True,
                    timeout=15,
                )
                check_image(
                    r.stdout[:SIZE],
                    r.stdout[SIZE : 2 * SIZE],
                    r.stdout[2 * SIZE :],
                    *row,
                )
    return {
        "elf_sha256": h,
        "profiles": {"max": len(CASES), "cortex-a53": len(CASES)},
        "bytes_compared_per_execution": SIZE,
        "private_spill_bytes": 24,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for name, tool in (("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")):
        p.add_argument("--" + name, default=tool)
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
