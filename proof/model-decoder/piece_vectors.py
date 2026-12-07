#!/usr/bin/env python3
"""Run linked first-piece selection against read-only, guard-page-bounded UTF-8 inputs."""

import argparse
import hashlib
import itertools
import json
import struct
import subprocess
import tempfile
from pathlib import Path
from check_decoder import HERE, IMAGES
from embedding_vectors import build_linked_runner
from encode_reference import Reference
from kv_lifetime_machine import require


def corpus(ref):
    alphabet = (
        "a",
        "9",
        "!",
        " ",
        "\r",
        "\n",
        "\t",
        "'",
        "ſ",
        "麻",
        "𝒜",
        "٩",
        "😀",
        "\u2003",
    )
    words = set()
    for n in range(1, 5):
        words.update(map("".join, itertools.product(alphabet, repeat=n)))
    second = [chr(i) for i in range(128)] + ["ſ", "é", "麻", "😀"]
    words.update("'" + a + b for a in second for b in second)
    for ranges in ref.ranges.values():
        for lo, hi in ranges:
            for p in (lo - 1, lo, hi, hi + 1):
                if not 0 <= p <= 0x10FFFF or 0xD800 <= p <= 0xDFFF:
                    continue
                for prefix, suffix in [(" ", "a"), ("!", "\r"), ("  ", "!")]:
                    words.add(prefix + chr(p) + suffix)
    for s in ("a", "!", " ", "\n", "麻", "😀"):
        k = 131072 // len(s.encode())
        words.add(s * k)
        words.add(s * (k - 1) + "x")
    words.update(
        (
            " " * 131071 + "a",
            " " * 65535 + "\n" + " " * 65535 + "x",
            "\n" + " " * 131071,
        )
    )
    return sorted(words)


def run(elf, clang, lld, qemu):
    sha = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(sha in IMAGES, "unknown ELF")
    ref = Reference()
    texts = corpus(ref)
    rows = []
    answers = []
    for s in texts:
        n = ref.piece(s)
        b = s.encode()
        require(0 < n <= len(s) and len(b) <= 131072, "oracle bounds")
        rows.append(struct.pack("<Q", len(b)) + b)
        answers.append(struct.pack("<Q", len(s[:n].encode())))
    # Each fixture runs against each guard, independently of its place in
    # the corpus. A zero-sized terminal record ends the fixture process.
    stream = b"".join(row + row for row in rows) + bytes(8)
    expected = b"".join(ans + ans for ans in answers)
    profiles = {}
    selector = json.loads((HERE / "encode-driver-layout.json").read_bytes())[
        "piece_len"
    ]
    with tempfile.TemporaryDirectory() as d:
        runner = build_linked_runner(
            elf,
            Path(d),
            clang,
            lld,
            {"piece_len": selector},
            (HERE / "piece_fixture.S").read_text(),
            sha,
        )
        for cpu in ("max", "cortex-a53"):
            p = subprocess.run(
                [qemu, "-cpu", cpu, runner],
                input=stream,
                capture_output=True,
                check=True,
                timeout=240,
            )
            require(p.stdout == expected, "incorrect native piece length at " + cpu)
            profiles[cpu] = {
                "slices": len(texts),
                "calls": 2 * len(texts),
                "actual_sha256": hashlib.sha256(p.stdout).hexdigest(),
            }
    return {
        "elf_sha256": sha,
        "corpus_sha256": hashlib.sha256(stream).hexdigest(),
        "profiles": profiles,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for name in ("clang", "lld", "qemu"):
        p.add_argument("--" + name, type=Path, required=True)
    args = p.parse_args()
    print(json.dumps(run(args.elf, args.clang, args.lld, args.qemu), indent=2))
