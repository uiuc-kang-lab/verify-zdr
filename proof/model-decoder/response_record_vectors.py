#!/usr/bin/env python3
"""Compare the entire normally encoded plaintext allocation, original guards and gate."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES
from check_response_record import RECORD
from embedding_vectors import build_linked_runner


def samples():
    for capacity in (
        0,
        1,
        2,
        7,
        8,
        15,
        16,
        31,
        64,
        127,
        128,
        255,
        256,
        1024,
        2048,
        61440,
    ):
        for kind in range(4):
            counts = sorted({0, capacity // 2, capacity, capacity + 1, 2**64 - 1})
            for count in counts:
                yield capacity, kind, count


def run(elf, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service image")
    commands = bytearray()
    outputs = bytearray()
    cases = list(samples())
    commands.extend(struct.pack("<Q", len(cases)))
    for index, (cap, kind, count) in enumerate(cases):
        n = cap + 10
        identifier = hashlib.sha256(struct.pack("<I", index)).digest()[:8]
        # Input allocation is deliberately nonzero through most of the unused tail.
        prior = (hashlib.sha256(identifier).digest() * ((n + 31) // 32))[:n]
        commands.extend(struct.pack("<3Q8sQ", kind, count, n, identifier, 9))
        commands.extend(b"\x91" + prior + b"\x92")
        fits = kind == 0 and count <= cap
        status = 0 if fits else {0: 3, 1: 1, 2: 2, 3: 3}[kind]
        outputs.extend(struct.pack("<Q", 10 + (count if fits else 0)))
        outputs.extend(bytes.fromhex("b7 03 01 01 01 b7 b7 b7"))
        outputs.extend(b"\x91\x02" + identifier + bytes([status]))
        outputs.extend(prior[10:] if fits else bytes(cap))
        outputs.extend(b"\x92")
    observations = {}
    with tempfile.TemporaryDirectory() as tmp:
        runner = build_linked_runner(
            elf,
            Path(tmp),
            clang,
            lld,
            {"record": RECORD},
            (HERE / "response_record_fixture.S").read_text(),
            digest,
        )
        for cpu in ("max", "cortex-a53"):
            result = subprocess.run(
                [qemu, "-cpu", cpu, runner],
                input=commands,
                capture_output=True,
                check=True,
                timeout=120,
            )
            if result.stdout != outputs:
                raise ValueError(f"incorrect native record for {cpu}")
            observations[cpu] = hashlib.sha256(result.stdout).hexdigest()
    return {
        "elf_sha256": digest,
        "cases_per_cpu": len(cases),
        "bytes_checked_per_cpu": len(outputs),
        "observations": observations,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for arg, exe in (("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")):
        p.add_argument("--" + arg, default=exe)
    args = p.parse_args()
    print(json.dumps(run(args.elf, args.clang, args.lld, args.qemu), indent=2))
