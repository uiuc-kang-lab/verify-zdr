#!/usr/bin/env python3
"""Run all merge-table rows and varied BPE words through the two unmodified service ELFs."""

import argparse
import hashlib
import itertools
import json
import random
import struct
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

from check_bpe import tables
from check_decoder import HERE, IMAGES, ROOT
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require


def cases():
    rng = random.Random(0xB3BBC4)
    # One row for every possible initial byte, plus subsequences that cause
    # overlapping compaction, an empty final tail, or a repeated-pair tie.
    words = [bytes([i]) for i in range(256)]
    words += [bytes([a, b]) for a in range(0, 256, 5) for b in range(0, 256, 7)]
    words += [
        b"",
        b"aaa",
        b"ababa",
        b"aaaaa",
        b"Hello world!",
        b"banana bandana",
        "界🙂 A\n".encode(),
        bytes(range(128)),
    ]
    for n in range(2, 129):
        words.extend([b"a" * n, (b"abcdef " * 19)[:n], rng.randbytes(n)])
    for b in dict.fromkeys(words):
        n = len(b)
        for sc, oc in dict.fromkeys(
            [
                (n, n),
                (min(128, n + 5), min(128, n + 7)),
                (max(0, n - 1), 0),
                (n, 0),
                (n, n // 2),
            ]
        ):
            yield b, sc, oc


def oracle(raw, sc, oc, ids, table):
    result = bytearray(b"\xa5" * 1088)
    if sc < len(raw):
        result[8:10] = bytes([1, 0])
        return result, "scratch_short", False, False
    live = [ids[b] for b in raw]
    scratch = live.copy()
    tie = vector = False
    while len(live) > 1:
        best = None
        for i, pair in enumerate(itertools.pairwise(live)):
            item = table.get(pair)
            if item is None:
                continue
            _, rank, value = item
            if best is None or rank < best[0]:
                best = (rank, i, value)
            elif rank == best[0]:
                tie = True
        if best is None:
            break
        _, at, value = best
        vector |= len(live) - at - 2 > 8
        live[at : at + 2] = [value]
        scratch[: len(live)] = live
    for i, v in enumerate(scratch):
        struct.pack_into("<I", result, 32 + 4 * i, v)
    if len(live) > oc:
        result[8:10] = bytes([1, 2])
        return result, "output_short", tie, vector
    result[8] = 0
    struct.pack_into("<Q", result, 16, len(live))
    for i, v in enumerate(live):
        struct.pack_into("<I", result, 560 + 4 * i, v)
    return result, "success", tie, vector


def run(elf, clang, lld, qemu):
    blob = elf.read_bytes()
    h = hashlib.sha256(blob).hexdigest()
    require(h in IMAGES, "unrecognized service image")
    tables(blob)
    d = ROOT / "models/tokenizer"
    rows = list(struct.iter_unpack("<4I", (d / "merges.bin").read_bytes()))
    ids = struct.unpack("<256I", (d / "byte_tokens.bin").read_bytes())
    table = {(a, b): (i * 4, r, v) for i, (a, b, r, v) in enumerate(rows)}
    # Search all present keys and one actual absent key in every nonempty
    # unsigned-lexicographic gap, including exterior gaps.
    packed = [a << 32 | b for a, b, _, _ in rows]
    pairs = [(key, i * 4) for i, key in enumerate(packed)]
    for a, b in zip([-1] + packed, packed + [1 << 64]):
        if a + 1 < b:
            pairs.append((a + 1, None))
    pair_request = b"".join(
        struct.pack("<II", k >> 32, k & 0xFFFFFFFF) for k, _ in pairs
    )
    pair_expect = b"".join(
        struct.pack("<QQ", int(v is not None), (1 << 64) - 1 if v is None else v)
        for _, v in pairs
    )
    examples = list(cases())
    req = b"".join(
        struct.pack("<4I128s", len(b), sc, oc, 0, b) for b, sc, oc in examples
    )
    counts = Counter()
    ties = shifts = 0
    expected = bytearray()
    for b, sc, oc in examples:
        record, key, tie, shift = oracle(b, sc, oc, ids, table)
        counts[key] += 1
        ties += int(tie)
        shifts += int(shift)
        expected += record
    require(ties and shifts, "inadequate BPE fixture coverage")
    layout = json.loads((HERE / "bpe-layout.json").read_text())
    with tempfile.TemporaryDirectory() as tmp:
        reports = {}
        for name, request, reference in [
            ("bpe", req, expected),
            ("bpe_pair", pair_request, pair_expect),
        ]:
            p = Path(tmp) / name
            p.mkdir()
            runner = build_linked_runner(
                elf,
                p,
                clang,
                lld,
                layout,
                (HERE / (name + "_fixture.S")).read_text(),
                h,
            )
            for cpu in ("max", "cortex-a53"):
                using = subprocess.run(
                    [qemu, "-cpu", cpu, runner],
                    input=request,
                    capture_output=True,
                    timeout=300,
                    check=False,
                )
                if using.returncode or using.stdout != reference:
                    n = 1088 if name == "bpe" else 16
                    j = next(
                        (
                            i
                            for i, (v, w) in enumerate(zip(using.stdout, reference))
                            if v != w
                        ),
                        min(len(using.stdout), len(reference)),
                    )
                    raise ValueError(
                        f"{name} {cpu} mismatch at case {j // n} byte {j % n}, exit {using.returncode}: {using.stderr[:160]}"
                    )
            reports[name] = hashlib.sha256(reference).hexdigest()
    return {
        "elf_sha256": h,
        "cpus": ["max", "cortex-a53"],
        "piece_cases_per_cpu": len(examples),
        "distinct_piece_outcomes": dict(counts),
        "tied_rank_cases": ties,
        "overlapping_vector_shift_cases": shifts,
        "present_pairs_per_cpu": len(table),
        "absent_pairs_per_cpu": len(pairs) - len(table),
        "observations": reports,
    }


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("elf", type=Path)
    for n, v in [("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")]:
        a.add_argument("--" + n, default=v)
    o = a.parse_args()
    print(json.dumps(run(o.elf, o.clang, o.lld, o.qemu), indent=2))
