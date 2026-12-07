#!/usr/bin/env python3
"""Exercise all 256 eight-lane class assignments in the original public logit loop."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

from check_decoder import HERE, IMAGES
from check_norm_call import VOCAB
from embedding_vectors import build_linked_runner
from logit_return import require


def vectors(elf, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unrecognized service image")
    words = []
    masks = Counter()
    for g in range(VOCAB // 8):
        mask = g % 256
        masks[mask] += 1
        for j in range(8):
            sign = ((g + j) & 1) << 31
            if mask & (1 << j):
                fraction = 1 + (g * 97 + j * 41) % 0x3FFFFE
                word = sign | 0x7F800000 | (((g // 256 + j) & 1) << 22) | fraction
            else:
                word = (
                    sign
                    | (
                        0,
                        1,
                        0x007FFFFF,
                        0x00800000,
                        0x3F800000,
                        0x7F7FFFFF,
                        0x7F800000,
                    )[(g // 256 + j) % 7]
                )
            words.append(word)
    require(
        set(masks) == set(range(256)) and len(words) == VOCAB, "incomplete NaN fixture"
    )
    canary = struct.pack("<Q", 0x9173)
    payload = struct.pack(f"<{VOCAB}I", *words)
    expected = (
        canary
        + struct.pack(
            f"<{VOCAB}I",
            *[0x7FC00000 if w & 0x7FFFFFFF > 0x7F800000 else w for w in words],
        )
        + canary
    )
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        (directory / "logit-fixture").write_bytes(payload)
        entry = json.loads((HERE / "embedding-layout.json").read_text())["model_step"]
        runner = build_linked_runner(
            elf,
            directory,
            clang,
            lld,
            {"model_step": entry},
            (HERE / "logit_classes_fixture.S").read_text(),
            digest,
        )
        results = {}
        for cpu in ("max", "cortex-a53"):
            out = subprocess.run(
                [qemu, "-cpu", cpu, runner], capture_output=True, check=True, timeout=30
            ).stdout
            require(out == expected, f"{cpu}: wrong output or canaries")
            results[cpu] = {
                "words": VOCAB,
                "distinct_class_masks": len(masks),
                "output_sha256": hashlib.sha256(out).hexdigest(),
            }
    return {
        "elf_sha256": digest,
        "fixture_sha256": hashlib.sha256(payload).hexdigest(),
        "results": results,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(vectors(a.elf, a.clang, a.lld, a.qemu), indent=2))
