#!/usr/bin/env python3
"""Exercise the real norm and native sqrt using an exact-rational FP32 reference."""

import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from check_decoder import HERE, IMAGES
from embedding_vectors import build_linked_runner

from norm_reference import expected, samples


def run(elf, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service ELF")
    entries = json.loads((HERE / "norm-call-layout.json").read_text())
    entries.update(json.loads((HERE / "norm-sqrt-layout.json").read_text()))
    src = (HERE / "norm_body_fixture.S").read_text()
    counts = {}
    with tempfile.TemporaryDirectory() as tmp:
        runner = build_linked_runner(
            elf, Path(tmp), clang, lld, {k: entries[k] for k in ("norm", "sqrtf")}, src, digest
        )
        for cpu in ("max", "cortex-a53"):
            n = 0
            for name, xs, ws in samples():
                for dn in (0, 1):
                    fpcr = dn << 25
                    payload = struct.pack("<Q1024I1024H", fpcr, *xs, *ws)
                    res = subprocess.run(
                        [qemu, "-cpu", cpu, runner],
                        input=payload,
                        capture_output=True,
                        timeout=10,
                        check=True,
                    )
                    want = struct.pack(
                        "<Q1024IQQ", 2**64 - 1, *expected(xs, ws, dn), 2**64 - 1, fpcr
                    )
                    if res.stdout != want:
                        raise ValueError(
                            f"{cpu} {name} DN={dn}: differing output bits, canary or FPCR"
                        )
                    n += 1
            counts[cpu] = n
    return {"elf_sha256": digest, "vectors": counts, "cases": [p[0] for p in samples()]}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
