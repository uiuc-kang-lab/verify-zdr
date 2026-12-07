#!/usr/bin/env python3
"""Execute the complete linked selector at nonzero output indices."""

import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES
from check_generation_loop import CLEAR, HEADER, PUBLISHED, layouts
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require
from norm_call_vectors import case, memory, stop_at

CASES = [
    (1, 0, False),
    (17, 151643, False),
    (2046, 151935, False),
    (1, 0, True),
    (17, 32768, True),
    (2046, 151935, True),
]


def observe(conn, _, token, row):
    j, winner, nonfinite = row
    start = stop_at(conn, HEADER)
    f = start[31]
    frame = memory(conn, f, 168)
    require(
        start[19] == j and start[9] == 0xBAD and start[29] == f + 64,
        "entered wrong selector state",
    )
    result = stop_at(conn, CLEAR if nonfinite else PUBLISHED)
    require(
        memory(conn, f, 168) == frame and result[31] == f,
        "selector changed saved or local stack",
    )
    out = bytearray([0xA5]) * 8192
    record = bytearray([0xA5]) * 16
    if nonfinite:
        record[0], record[8] = 10, 255
        require(result[19] == f + 16384 and result[22] == 607744, "bad reset arguments")
    else:
        struct.pack_into("<I", out, 4 * j, winner)
        require(
            result[19] == j and result[27] == winner and result[9] == j + 1,
            "wrong winner/index/current budget",
        )
    require(memory(conn, f + 1024, len(out)) == out, "unexpected output write")
    require(memory(conn, f + 512, 16) == record, "wrong error record or padding")


def run(elf, clang, lld, qemu):
    h = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(h in IMAGES, "unknown service ELF")
    with tempfile.TemporaryDirectory() as folder, tempfile.TemporaryFile() as tmp:
        work = Path(folder)
        runner = build_linked_runner(
            elf,
            work,
            clang,
            lld,
            layouts(),
            (HERE / "generation_loop_fixture.S").read_text(),
            h,
        )
        for cpu in ("max", "cortex-a53"):
            for row in CASES:
                j, b, err = row
                encoded = j | (b << 11) | (int(err) << 31)
                case(
                    [qemu, "-cpu", cpu, runner],
                    tmp,
                    encoded,
                    work,
                    test_length=row,
                    observer=observe,
                )
    return {
        "elf_sha256": h,
        "profiles": {"max": len(CASES), "cortex-a53": len(CASES)},
        "output_indices": [1, 17, 2046],
        "logits_per_native_scan": 151936,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for key, tool in (("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")):
        p.add_argument("--" + key, default=tool)
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
