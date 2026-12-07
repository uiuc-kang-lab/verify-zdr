#!/usr/bin/env python3
"""Exercise the genuine generate entry, validation, OS poll and prompt handoff."""

import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES
from check_generation_prefill import layouts
from embedding_breakpoint import command
from embedding_vectors import build_linked_runner
from norm_call_vectors import case, memory, stop_at
from prefill_cuts import BASE, PREFILL
from prefill_machine import STEP, VOCAB

OWNER = 0x41000000
PROMPT, OUT, RESULT, FD, LOGITS, CACHE = [
    OWNER + x for x in (0x20000, 0x24000, 0x26000, 0x28010, 0x40000, 0x100000)
]

# (case, capacity, prompt, output length, logits length, budget, fd, expected)
CASES = [
    ("empty_over_bad_buffers", 1, (), 0, 0, 4, 9000, "err5"),
    ("oversized_before_invalid", 1, (VOCAB, VOCAB + 1), 0, VOCAB - 1, 2, 9000, "err6"),
    ("invalid_first", 3, (VOCAB, 0), 2, VOCAB, 1, 9000, "err7"),
    ("invalid_last", 4, (3, 0, VOCAB - 1, 0xFFFFFFFF), 0, 0, 7, 9000, "err7"),
    ("output_before_logits", 3, (VOCAB - 1, 0), 1, VOCAB - 1, 2, 9000, "err8"),
    ("wrong_logits_before_poll", 2, (1,), 0, VOCAB + 1, 0, 9000, "err9"),
    ("cancel_even_at_both_limits", 2, (1, 7), 1, VOCAB, 0, 9000, "stop3"),
    ("zero_budget_first", 2, (17, VOCAB - 1), 0, VOCAB, 0, -1, "stop1"),
    ("zero_budget_room", 4, (0,), 4, VOCAB, 0, -1, "stop1"),
    ("exact_context", 2, (0, VOCAB - 1), 2, VOCAB, 1, -1, "stop2"),
    ("cancel_before_first_step", 3, (7, 1), 1, VOCAB, 1, -1, "switch"),
    ("first_prompt_handoff", 4, (VOCAB - 1, 3, 0), 4, VOCAB, 1, -1, "first"),
]


def word(conn, addr):
    return int.from_bytes(memory(conn, addr, 4), "little")


def observe(conn, _, unused, row):
    label, cap, prompt, outlen, ln, budget, _fd, want = row
    entry = stop_at(conn, BASE)
    if entry[:9] != (
        OWNER,
        PROMPT,
        len(prompt),
        OUT,
        outlen,
        LOGITS,
        ln,
        budget,
        RESULT,
    ):
        raise ValueError("fixture did not enter generate with the declared ABI")
    if want == "switch":
        stop_at(conn, PREFILL)
        if command(conn, f"M{FD:x},4:" + struct.pack("<i", 9000).hex()) != "OK":
            raise ValueError("could not change poll FD during fixture")
        want = "stop3"
    if want == "first":
        regs = stop_at(conn, STEP)
        if regs[:4] != (OWNER, prompt[0], LOGITS, VOCAB) or regs[30] != 0xB0DF40:
            raise ValueError("wrong first prompt token, owner or logits")
        expect = b"\xa5" * 16
    else:
        regs = stop_at(conn, entry[30])
        if regs[31] != entry[31] or regs[19:31] != entry[19:31]:
            raise ValueError("original generate ABI was not restored")
        if want.startswith("err"):
            expect = bytes([int(want[3:])]) + b"\xa5" * 7 + b"\xff" + b"\xa5" * 7
        else:
            expect = struct.pack("<QB", 0, int(want[4:])) + b"\xa5" * 7
    if memory(conn, RESULT, 16) != expect:
        raise ValueError("wrong native result record for " + label)
    if memory(conn, PROMPT, 4 * len(prompt)) != struct.pack(
        f"<{len(prompt)}I", *prompt
    ):
        raise ValueError("changed input prompt")
    for p, n in [(OUT, outlen), (LOGITS, ln)]:
        if (
            word(conn, p - 4) != 0xABAC
            or word(conn, p + 4 * n) != 0xABAC
            or n
            and (word(conn, p) != 0 or word(conn, p + 4 * n - 4) != 0)
        ):
            raise ValueError("clear span or canary")
    if any(
        word(conn, p) != 0
        for p in [
            OWNER + 80,
            OWNER + 104,
            OWNER + 104 + 69632 - 4,
            CACHE,
            CACHE + 229376 * cap - 4,
        ]
    ):
        raise ValueError("linked decoder reset endpoints differ")


def run(elf, clang, lld, qemu):
    with elf.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service image")
    with tempfile.TemporaryDirectory() as work, tempfile.TemporaryFile() as data:
        d = Path(work)
        runner = build_linked_runner(
            elf,
            d,
            clang,
            lld,
            layouts(),
            (HERE / "generation_prefill_fixture.S").read_text(),
            digest,
        )
        for cpu in ("max", "cortex-a53"):
            for row in CASES:
                _, cap, prompt, outlen, ln, budget, fd, _ = row
                data.seek(0)
                data.write(
                    struct.pack("<5Qq", cap, len(prompt), outlen, ln, budget, fd)
                    + struct.pack(f"<{len(prompt)}I", *prompt)
                )
                data.flush()
                data.seek(0)
                case(
                    [qemu, "-cpu", cpu, runner],
                    data,
                    0,
                    d,
                    test_length=row,
                    observer=observe,
                )
    return {
        "elf_sha256": digest,
        "cpu": ["max", "cortex-a53"],
        "cases": [r[0] for r in CASES],
        "calls": 2 * len(CASES),
        "early_original_generator_returns_per_cpu": len(CASES) - 1,
        "observed_original_decoder_entries_per_cpu": 1,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for name, tool in [("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")]:
        p.add_argument("--" + name, default=tool)
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
