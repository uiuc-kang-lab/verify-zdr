#!/usr/bin/env python3
"""Exercise every public-logit class combination on the opt-in native return path."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from check_numerical import DECODER, bind, require
from embedding_vectors import build_linked_runner


def vectors(elf, clang, lld, qemu):
    count = 151936
    values = []
    expected = []
    masks = set()
    for row in range(count // 8):
        mask = row % 256
        masks.add(mask)
        for lane in range(8):
            sign = ((lane + row) & 1) << 31
            if mask & 1 << lane:
                frac = 1 + (row * 103 + lane * 43) % 0x3FFFFE
                w = sign | 0x7F800000 | (((row // 256 + lane) & 1) << 22) | frac
                expected.append(0x7FC00000)
            else:
                w = (
                    sign
                    | (
                        0,
                        1,
                        0x007FFFFF,
                        0x00800000,
                        0x3F800000,
                        0x7F7FFFFF,
                        0x7F800000,
                    )[(row // 256 + lane) % 7]
                )
                expected.append(w)
            values.append(w)
    require(len(masks) == 256 and len(values) == count, "partial logit fixture")
    guard = struct.pack("<Q", 0x9173)
    want = guard + struct.pack(f"<{count}I", *expected) + guard
    buf = struct.pack(f"<{count}I", *values)
    # Reuse only the guest I/O and saved-register harness. The emitted jump
    # enters this candidate's actual post-matrix instruction and epilogue.
    template = (DECODER / "logit_classes_fixture.S").read_text()
    old = "    sub sp, sp, #2, lsl #12\n    sub sp, sp, #288\n    b model_step + 0x1720"
    new = "    sub sp, sp, #816\n    b model_step + 0x16e4"
    require(template.count(old) == 1, "different fixture frame")
    out = {}
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        dig, e, _ = bind(elf, d)
        (d / "logit-fixture").write_bytes(buf)
        runner = build_linked_runner(
            elf,
            d,
            clang,
            lld,
            {"model_step": e["model_step"]},
            template.replace(old, new),
            dig,
        )
        for cpu in ("max", "cortex-a53"):
            raw = subprocess.run(
                [qemu, "-cpu", cpu, runner], capture_output=True, check=True, timeout=60
            ).stdout
            require(raw == want, cpu + ": wrong raw output or guards")
            out[cpu] = {
                "words": count,
                "class_masks": len(masks),
                "whole_response_sha256": hashlib.sha256(raw).hexdigest(),
            }
    return {
        "elf_sha256": dig,
        "fixture_sha256": hashlib.sha256(buf).hexdigest(),
        "cpu": out,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(vectors(a.elf, a.clang, a.lld, a.qemu), indent=2))
