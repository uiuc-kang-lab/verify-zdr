#!/usr/bin/env python3
"""Compare guarded native Rust UTF-8 error offsets, Option payloads and success borrows."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

from check_decoder import HERE, IMAGES
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require


def cases():
    # Up to and including the fast two-word guard transition, both ends of a
    # real mapping, and every possible misalignment of the scalar front.
    for n in range(97):
        for alignment in [0, 1, 7, 8, 15, 256]:
            yield b"x" * n, alignment
    for b in range(256):
        yield bytes([b]), 256
        yield b"a" * 17 + bytes([b]) + b"b" * 16, b % 16
    for prefix in (
        b"\xc2",
        b"\xdf",
        b"\xe0",
        b"\xe1",
        b"\xec",
        b"\xed",
        b"\xee",
        b"\xef",
        b"\xf0",
        b"\xf1",
        b"\xf3",
        b"\xf4",
        b"\xe1\x80",
        b"\xf1\x80",
        b"\xf4\x80\x80",
    ):
        for b in range(256):
            yield b"p" * 31 + prefix + bytes([b]) + b"\x80\x80", 256
            yield prefix + bytes([b]), b % 16
    for string in (
        "\u0080",
        "\u07ff",
        "\u0800",
        "\ud7ff",
        "\ue000",
        "\uffff",
        "\U00010000",
        "\U0010ffff",
        "aé🙂π🐈",
    ):
        raw = string.encode()
        for j in range(len(raw) + 1):
            for offset in (0, 1, 15, 16, 31, 32, 63):
                yield b"_" * offset + raw[:j], 256
    # The failure must name the earlier invalid scalar after any number of
    # ASCII or complete UTF-8 chunks, even with a second later error.
    for lane in range(16):
        for align in range(16):
            yield b"A" * lane + b"\xf4\x90\x80\x80late\xff", align
            yield (b"\xc3\xa9" * 13) + b"a" * lane + b"\xf1\x80\x80!", align


def expected(raw, ptr):
    record = bytearray([0xA5] * 64)
    struct.pack_into("<Q", record, 0, ptr)
    base = 16
    try:
        raw.decode("utf8", errors="strict")
    except UnicodeDecodeError as e:
        truncated = e.reason == "unexpected end of data"
        n = e.end - e.start
        require(1 <= n <= 3, "unexpected Python UTF-8 error extent")
        payload = (
            (raw[e.start] if n == 1 and raw[e.start] >= 0xE0 else len(raw) & 255)
            if truncated
            else n
        )
        struct.pack_into("<QQBB", record, base, 1, e.start, int(not truncated), payload)
        return record, ("incomplete" if truncated else f"invalid_{n}")
    struct.pack_into("<QQQ", record, base, 0, ptr, len(raw))
    return record, "success"


def run(elf, clang, lld, qemu):
    h = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(h in IMAGES, "unknown selected image")
    layout = json.loads((HERE / "input-utf8-layout.json").read_text())
    examples = list(dict.fromkeys(cases()))
    req = b"".join(struct.pack("<II144s", len(v), a, v) for v, a in examples)
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        runner = build_linked_runner(
            elf,
            Path(tmp),
            clang,
            lld,
            layout,
            (HERE / "input_utf8_fixture.S").read_text(),
            h,
        )
        for cpu in ("max", "cortex-a53"):
            p = subprocess.run(
                [qemu, "-cpu", cpu, runner],
                check=False,
                input=req,
                capture_output=True,
                timeout=180,
            )
            require(
                not p.returncode and len(p.stdout) == 64 * len(examples),
                "guarded validator failed: "
                + str((p.returncode, len(p.stdout), p.stderr[:200])),
            )
            counts = Counter()
            observations = hashlib.sha256()
            for j, (raw, alignment) in enumerate(examples):
                block = p.stdout[64 * j : 64 * j + 64]
                (ptr,) = struct.unpack_from("<Q", block)
                expected_alignment = (
                    (-len(raw)) if alignment == 256 else alignment
                ) % 4096
                require(
                    ptr % 4096 == expected_alignment, "wrong guarded input placement"
                )
                want, tag = expected(raw, ptr)
                require(
                    block == want,
                    f"wrong UTF-8 error offsets, payload or canaries in {cpu} case {j}: {raw.hex()}",
                )
                counts[tag] += 1
                # Ignore virtual placement in the observation digest. Every
                # absolute source and returned pointer was compared above.
                canonical = bytearray(block)
                canonical[:8] = bytes(8)
                if tag == "success":
                    canonical[24:32] = bytes(8)
                observations.update(canonical)
            results[cpu] = {
                "cases": len(examples),
                "outcomes": dict(counts),
                "observations_sha256": observations.hexdigest(),
            }
    return {"elf_sha256": h, "profiles": results}


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("elf", type=Path)
    for k, v in [("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")]:
        a.add_argument("--" + k, default=v)
    o = a.parse_args()
    print(json.dumps(run(o.elf, o.clang, o.lld, o.qemu), indent=2))
