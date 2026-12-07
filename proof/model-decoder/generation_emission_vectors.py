#!/usr/bin/env python3
"""Read the actual generation stop record and call arguments at linked AArch64 cuts."""

import argparse
import hashlib
import json
import struct
import tempfile
from collections import Counter
from pathlib import Path

from check_decoder import HERE, IMAGES
from embedding_vectors import build_linked_runner
from generation_emission import layouts
from norm_call_vectors import case, memory, stop_at

# token, previously generated, output budget, free positions, poll fd, entry
# -1 is ignored by poll(2); an unopened positive fd returns POLLNVAL.
CASES = [
    (151643, 0, 1, 1, -1, 0),
    (151645, 0, 1, 1, -1, 0),
    (151643, 3, 8, 13, -1, 0),
    (0, 0, 1, 1, -1, 0),
    (151935, 3, 4, 10, -1, 0),
    (61, 2, 18, 3, -1, 0),
    (62, 2046, 2047, 2047, -1, 0),
    (13, 0, 3, 6, 9000, 0),
    (29, 3, 8, 9, -1, 0),
    (30, 5, 8, 9, -1, 1),
    (31, 5, 8, 9, 9000, 1),
]


def observe(conn, _, token, row):
    _, i, budget, room, fd, entry = row
    if not entry and token in (151643, 151645):
        target, kind = 0xB0DE20, 0
    elif not entry and i + 1 == budget:
        target, kind = 0xB0DE20, 1
    elif not entry and i + 1 == room:
        target, kind = 0xB0DE20, 2
    elif fd == 9000:
        target, kind = 0xB0DE10, 3
    elif not entry:
        target, kind = 0xB3DCFC, 4
    else:
        target, kind = 0xB0DF90, 5
    regs = stop_at(conn, target)
    sp = regs[31]
    raw = memory(conn, sp + 512, 16)
    if kind < 4:
        count = 0 if kind == 3 else i + 1
        if raw != struct.pack("<QB", count, kind) + bytes([0xA5]) * 7:
            raise ValueError("wrong stop count, reason, or surrounding bytes")
        if regs[19] != sp + 9216 or regs[22] != 607744:
            raise ValueError("lost logits pointer or extent on cleanup")
    else:
        if raw != bytes([0xA5]) * 16:
            raise ValueError("unexpected result publication")
        if kind == 4 and regs[:4] != (sp + 12288, token, sp + 9216, 151936):
            raise ValueError("wrong next decoder call")
        if kind == 5 and regs[19] != i + 1:
            raise ValueError("wrong successor iteration")
    if memory(conn, sp + 1024 + i * 4, 4) != struct.pack("<I", token):
        raise ValueError("selected token differs")


def run(elf, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service ELF")
    entries = layouts()
    counts = Counter()
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile() as data:
        directory = Path(tmp)
        runner = build_linked_runner(
            elf,
            directory,
            clang,
            lld,
            entries,
            (HERE / "generation_emission_fixture.S").read_text(),
            digest,
        )
        for cpu in ("max", "cortex-a53"):
            for row in CASES:
                data.seek(0)
                data.write(struct.pack("<4QqQ", *row))
                data.flush()
                data.seek(0)
                case(
                    [qemu, "-cpu", cpu, runner],
                    data,
                    row[0],
                    directory,
                    test_length=row,
                    observer=observe,
                )
                counts[cpu] += 1
    return {
        "elf_sha256": digest,
        "cases": counts,
        "direct_selector_return_cases_per_profile": 9,
        "direct_decoder_return_cases_per_profile": 2,
        "uses_real_poll": True,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for name, tool in [("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")]:
        p.add_argument("--" + name, default=tool)
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
