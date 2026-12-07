#!/usr/bin/env python3
"""Run small independent RMSNorm and matrix fixtures on the opt-in ELF."""

import argparse
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from check_numerical import DECODER, bind, require
from embedding_vectors import build_linked_runner
from matvec_vectors import arithmetic_cases, diagnostic_vectors
from norm_reference import expected, samples


def run(elf, clang, lld, qemu):
    counts = {}
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        digest, entries, _ = bind(elf, folder)
        runners = {}
        for name, source, symbols in [
            ("norm", "norm_body_fixture.S", ("norm", "sqrtf")),
            ("matrix", "matvec_fixture.S", ("matvec",)),
        ]:
            target = folder / name
            target.mkdir()
            runners[name] = build_linked_runner(
                elf,
                target,
                clang,
                lld,
                {s: entries[s] for s in symbols},
                (DECODER / source).read_text(),
                digest,
            )
        for cpu in ("max", "cortex-a53"):
            diagnostic_vectors(runners["matrix"], cpu, qemu)
            cases = []
            for name, xs, ws in samples():
                for dn in (0, 1):
                    fpcr = dn << 25
                    words = struct.pack("<Q1024I1024H", fpcr, *xs, *ws)
                    returned = subprocess.run(
                        [qemu, "-cpu", cpu, runners["norm"]],
                        input=words,
                        capture_output=True,
                        check=True,
                        timeout=15,
                    )
                    want = struct.pack(
                        "<Q1024IQQ", 2**64 - 1, *expected(xs, ws, dn), 2**64 - 1, fpcr
                    )
                    require(
                        returned.stdout == want,
                        f"{name} {cpu} DN={dn}: wrong output, FPCR or guard",
                    )
                    cases.append((name, dn))
            counts[cpu] = {
                "norm": len(cases),
                "matvec": 2 * len(list(arithmetic_cases())),
            }
    return {
        "elf_sha256": digest,
        "native_cases": counts,
        "rms_inputs": [k for k, _, _ in samples()],
        "matvec_inputs": [k for k, _, _ in arithmetic_cases()],
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
