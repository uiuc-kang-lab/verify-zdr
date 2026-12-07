#!/usr/bin/env python3
"""Run the original step rejection paths with protected memory and a populated register file."""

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

MASK = 2**64 - 1
CASES = [
    (VOCAB, VOCAB, 0, 1),
    (VOCAB + 1, 0, 1, 1),
    (MASK, MASK, MASK, 0),
    (2**63, 1, 0, 1),
    (VOCAB - 1, VOCAB - 1, 0, 1),
    (0, VOCAB + 1, 1, 1),
    (17, 0, 0, 0),
    (0, MASK, MASK, 0),
    (0, VOCAB, 0, 0),
    (VOCAB - 1, VOCAB, 1, 1),
    (17, VOCAB, 2048, 2048),
    (0, VOCAB, 3, 2),
    (0, VOCAB, MASK, 1),
    (0, VOCAB, 2**63, 1),
    (0, VOCAB, MASK, MASK),
]


def condition(a, b):
    difference = (a - b) & MASK
    n = difference >> 63
    z = int(difference == 0)
    c = int(a >= b)
    v = ((a ^ b) & (a ^ difference)) >> 63
    return (n << 31) | (z << 30) | (c << 29) | (v << 28)


def run(elf, clang, lld, qemu):
    with elf.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    require(digest in IMAGES, "wrong service ELF")
    layout = {
        "model_step": json.loads((HERE / "embedding-layout.json").read_text())[
            "model_step"
        ]
    }
    counts = Counter()
    with tempfile.TemporaryDirectory() as tmp:
        runner = build_linked_runner(
            elf,
            Path(tmp),
            clang,
            lld,
            layout,
            (HERE / "step_reject_fixture.S").read_text(),
            digest,
        )
        for cpu in ("max", "cortex-a53"):
            for token, length, pos, cap in CASES:
                tag = 3 if token >= VOCAB else 4 if length != VOCAB else 2
                if tag == 2:
                    require(pos >= cap, "fixture calls the success path")
                result = subprocess.run(
                    [qemu, "-cpu", cpu, runner],
                    input=struct.pack("<5Q", token, length, pos, cap, int(tag == 2)),
                    capture_output=True,
                    check=True,
                    timeout=10,
                ).stdout
                require(len(result) == 832, "incomplete native register file")
                g = list(struct.unpack_from("<32Q", result))
                sp, lr = struct.unpack_from("<QQ", result, 816)
                regs = [tag, token, 0x41080000, length, *range(0xA004, 0xA01E), lr, sp]
                regs[8:10] = [cap, pos] if tag == 2 else [VOCAB - 1, VOCAB]
                require(regs == g, "returned a different GPR, tag, SP or LR")
                require(
                    result[256:768] == b"".join(bytes([i + 1]) * 16 for i in range(32)),
                    "changed vector register",
                )
                a, b = {3: (token, VOCAB - 1), 4: (length, VOCAB), 2: (pos, cap)}[tag]
                require(
                    struct.unpack_from("<3Q", result, 768)
                    == (condition(a, b), 2**25, 1),
                    "wrong NZCV, FPCR or FPSR",
                )
                counts[f"{cpu}/tag_{tag}"] += 1
    return {
        "elf_sha256": digest,
        "per_cpu_and_tag": dict(counts),
        "cases": len(CASES) * 2,
        "mapping_bytes": 2**21,
        "cases_per_cpu": [list(row) for row in CASES],
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
