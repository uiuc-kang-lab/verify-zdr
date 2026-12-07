#!/usr/bin/env python3
"""Compare complete native vocabulary scans with an independent numeric first-maximum oracle."""

import argparse
import array
import hashlib
import json
import math
import struct
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES
from check_norm_call import VOCAB
from embedding_vectors import build_linked_runner
from logit_return import require


def cases():
    cases = [
        ("all_negative_zero", 0x80000000, [(VOCAB - 1, 0)]),
        ("all_positive_zero", 0, [(0, 0x80000000), (1, 0)]),
        (
            "two_positive_maxima",
            0xBF800000,
            [(65537, 0x7F7FFFFF), (VOCAB - 1, 0x7F7FFFFF)],
        ),
        ("least_negative", 0xFF7FFFFF, [(719, 0x80000001), (10001, 0x80000002)]),
        ("single_earliest_plus_zero", 0x80000001, [(17, 0), (29, 0x80000000)]),
        ("smallest_positive_subnormal", 0x80000000, [(VOCAB - 1, 1)]),
        ("largest_subnormal", 0x00800000, [(0, 0x007FFFFF), (1, 0x00800000)]),
        ("last_winner", 0, [(VOCAB - 1, 0x3F800000)]),
        ("all_tied_finite", 0xFF7FFFFF, []),
    ]
    for name, bits, at in [
        ("pos_inf_first", 0x7F800000, 0),
        ("neg_inf_middle", 0xFF800000, 65535),
        ("nan_payload_last", 0xFFC12345, VOCAB - 1),
        ("signaling_nan_first", 0x7F800001, 0),
        ("negative_signaling_nan", 0xFF800001, 1),
        ("ordinary_qnan", 0x7FC00000, 117),
    ]:
        cases.append((name, 0x7F7FFFFF, [(at, bits)]))
    for name, fill, writes in cases:
        words = array.array("I", [fill]) * VOCAB
        for at, bits in writes:
            words[at] = bits
        if struct.pack("=I", 1) != struct.pack("<I", 1):
            words.byteswap()
        yield name, words.tobytes()


def oracle(data):
    best = None
    idx = 0
    for j, (v,) in enumerate(struct.iter_unpack("<f", data)):
        if not math.isfinite(v):
            return 0xA01
        if best is None or v > best:
            best, idx = v, j
    return (idx << 32) | 0xA00


def run(elf, clang, lld, qemu):
    with elf.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    require(digest in IMAGES, "wrong ELF")
    layout = json.loads((HERE / "first-max-layout.json").read_text())
    words = {}
    with tempfile.TemporaryDirectory() as tmp:
        runner = build_linked_runner(
            elf,
            Path(tmp),
            clang,
            lld,
            layout,
            (HERE / "first_max_fixture.S").read_text(),
            digest,
        )
        for name, data in cases():
            want = oracle(data)
            words[name] = hex(want)
            for cpu in ["max", "cortex-a53"]:
                for mode in (0, 1):
                    out = subprocess.run(
                        [qemu, "-cpu", cpu, runner],
                        input=struct.pack("<Q", mode) + data,
                        capture_output=True,
                        check=True,
                        timeout=10,
                    ).stdout
                    r = struct.unpack("<35Q", out)
                    require(
                        r[0] == want
                        and r[1] == VOCAB
                        and all(
                            r[i] == 0xB000 + i for i in [*range(2, 8), *range(16, 30)]
                        )
                        and r[30] == r[33]
                        and r[31] == r[34]
                        and r[32] == mode << 24,
                        f"incorrect raw value or ABI: {name}/{cpu}/{mode}",
                    )
    return {
        "elf_sha256": digest,
        "returned_x0": words,
        "vocabulary": VOCAB,
        "cpus": ["max", "cortex-a53"],
        "flush_to_zero_modes": [0, 1],
        "full_calls": 4 * len(words),
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
