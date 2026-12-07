#!/usr/bin/env python3
"""Run the original attention entry with mixed special-value heads and raw cache rows."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES
from embedding_vectors import build_linked_runner

PATTERNS = (
    0,
    0x80000000,
    1,
    0x80000001,
    0x007FFFFF,
    0x00800000,
    0x3F800000,
    0xBF000000,
    0x7F7FFFFF,
    0xFF7FFFFF,
    0x7F800000,
    0xFF800000,
    0x7F800001,
    0xFF801234,
    0x7FC19283,
    0xFFE12345,
)
NAN = 0x7FC00000
INF = 0x7F800000


def pack(words):
    return struct.pack(f"<{len(words)}I", *words)


def expected(v, q, dn):
    if v & 0x7FFFFFFF > INF:
        return NAN if dn else v | 0x400000
    if q & 0x7FFFFFFF >= INF:
        return NAN
    return 0 if v == 0x80000000 else v


def run(elf, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unrecognized service image")
    queries = list(PATTERNS)
    cache = [
        PATTERNS[(7 * h + i) % len(PATTERNS)] for h in range(8) for i in range(128)
    ]
    layout = json.loads((HERE / "attention-layout.json").read_text())
    layout.update(json.loads((HERE / "norm-sqrt-layout.json").read_text()))
    canary = struct.pack("<Q", 0x91AC)
    counts = {}
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        (directory / "query").write_bytes(
            b"".join(pack([q] + [0] * 127) for q in queries)
        )
        # A selected key with only its first channel set to 1 makes the head
        # score nonfinite exactly when the synthetic first query word is.
        keys = pack([0x3F800000] + [0] * 127) * 8
        (directory / "record").write_bytes(keys + pack(cache))
        runner = build_linked_runner(
            elf,
            directory,
            clang,
            lld,
            layout,
            (HERE / "first_attention_value_fixture.S").read_text(),
            digest,
        )
        for cpu in ("max", "cortex-a53"):
            for dn in (0, 1):
                result = subprocess.run(
                    [qemu, "-cpu", cpu, runner],
                    input=struct.pack("<I", dn << 25),
                    capture_output=True,
                    check=True,
                    timeout=10,
                )
                words = [
                    expected(cache[(h // 2) * 128 + i], q, dn)
                    for h, q in enumerate(queries)
                    for i in range(128)
                ]
                if result.stdout != canary + pack(words) + canary:
                    raise ValueError(
                        f"{cpu} DN={dn} returned wrong raw bits or canaries"
                    )
                counts[f"{cpu}_DN_{dn}"] = len(words)
    return {"elf_sha256": digest, "layer": 27, "position": 0, "output_words": counts}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
