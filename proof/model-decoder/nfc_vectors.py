#!/usr/bin/env python3
"""Test the normally entered inlined NFC implementation on the pinned services."""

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

from check_decoder import HERE, IMAGES, ROOT, integration
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require

TABLES = {
    "decompositions": (0xAC4659, 49440, 6),
    "combining": (0xAD3389, 6480, 2),
    "compositions": (0xAD0779, 11280, 3),
}


def tables(blob):
    model = ROOT / "models/tokenizer"
    manifest = json.loads((model / "manifest.json").read_bytes())
    records = {}
    report = {}
    for name, (pc, size, stride) in TABLES.items():
        key = name + ".bin"
        data = integration.native.elf._linked_data(blob, pc, size, 4)
        digest = hashlib.sha256(data).hexdigest()
        require(
            data == (model / key).read_bytes() and digest == manifest["files"][key],
            "wrong linked Unicode table",
        )
        rows = list(struct.iter_unpack("<" + "I" * stride, data))
        keys = [r[:2] if name == "compositions" else r[:1] for r in rows]
        require(all(a < b for a, b in itertools.pairwise(keys)), "unsorted table")
        valid = lambda x: 0 <= x <= 0x10FFFF and not 0xD800 <= x <= 0xDFFF
        if name == "decompositions":
            require(
                all(
                    valid(r[0]) and 1 <= r[1] <= 4 and all(map(valid, r[2 : 2 + r[1]]))
                    for r in rows
                ),
                "invalid decomposition",
            )
            records[name] = {r[0]: r[2 : 2 + r[1]] for r in rows}
        elif name == "combining":
            require(all(valid(k) and 0 < v <= 255 for k, v in rows), "combining class")
            records[name] = dict(rows)
        else:
            require(all(all(map(valid, r)) for r in rows), "invalid composition")
            records[name] = {r[:2]: r[2] for r in rows}
        report[name] = {
            "address": hex(pc),
            "bytes": size,
            "rows": len(rows),
            "sha256": digest,
        }
    return records, report


def parts(cp, d):
    if 0xAC00 <= cp < 0xAC00 + 11172:
        s = cp - 0xAC00
        return (0x1100 + s // 588, 0x1161 + s % 588 // 28) + (
            (0x11A7 + s % 28,) if s % 28 else ()
        )
    return d.get(cp, (cp,))


def pair(a, b, lookup):
    if 0x1100 <= a < 0x1113 and 0x1161 <= b < 0x1176:
        return 0xAC00 + (a - 0x1100) * 588 + (b - 0x1161) * 28
    if 0xAC00 <= a < 0xAC00 + 11172 and (a - 0xAC00) % 28 == 0 and 0x11A8 <= b < 0x11C3:
        return a + b - 0x11A7
    return lookup.get((a, b))


def oracle(s, sc, oc, t):
    mem = bytearray([0xA5]) * 720

    def result(code, arg):
        mem[8] = int(code is not None)
        if code is not None:
            mem[9] = code
        struct.pack_into("<Q", mem, 16, arg)
        return bytes(mem), code

    used = []
    words = []
    for char in s:
        ps = parts(ord(char), t["decompositions"])
        if len(used) + len(ps) > sc:
            return result(0, len(ps))
        for cp in ps:
            cls = t["combining"].get(cp, 0)
            i = len(used)
            while cls and i > 0 and t["combining"].get(used[i - 1], 0) > cls:
                i -= 1
            used.insert(i, cp)
        struct.pack_into("<" + "I" * len(used), mem, 32, *used)
    start = None
    prev = 0
    for cp in used:
        cls = t["combining"].get(cp, 0)
        if start is not None and (prev == 0 or prev < cls):
            hit = pair(words[start], cp, t["compositions"])
            if hit is not None:
                words[start] = hit
                continue
        if cls == 0:
            start = len(words)
        prev = cls
        words.append(cp)
    struct.pack_into("<" + "I" * len(words), mem, 32, *words)
    n = 0
    for cp in words:
        enc = chr(cp).encode()
        if n + len(enc) > oc:
            return result(1, len(enc))
        mem[560 + n : 560 + n + len(enc)] = enc
        n += len(enc)
    return result(None, n)


def cases(t):
    contexts = [
        "",
        "abc",
        "🦀",
        "\x00A",
        "cafe\u0301",
        "\u1100\u1161\u11a8",
        "a\u0315\u0301",
        "\u0300\u0301\u0345",
        "\uac00\u11a8",
    ]
    for cp in [*t["decompositions"], *range(0xAC00, 0xAC00 + 11172)]:
        yield chr(cp), 8, 16
    for l, r in t["compositions"]:
        yield chr(l) + chr(r), 12, 20
    rng = random.Random(0xB3FAB0)
    marks = list(t["combining"])
    for i, k in enumerate(marks):
        contexts.append(
            "a"
            + chr(marks[(i + 1) % len(marks)])
            + chr(k)
            + chr(marks[(i + 7) % len(marks)])
        )
    for _ in range(300):
        vals = [
            rng.choice(marks) if rng.randrange(3) else rng.randrange(0x110000)
            for _ in range(rng.randint(1, 20))
        ]
        contexts.append("".join(chr(k) for k in vals if not 0xD800 <= k <= 0xDFFF))
    for s in contexts:
        k = sum(len(parts(ord(c), t["decompositions"])) for c in s)
        for sc, oc in dict.fromkeys(
            [
                (128, 128),
                (max(0, k - 1), 128),
                (k, 0),
                (k, max(0, len(s.encode()) - 1)),
                (k, len(s.encode())),
            ]
        ):
            yield s, sc, oc


def run(elf, clang, lld, qemu):
    blob = elf.read_bytes()
    h = hashlib.sha256(blob).hexdigest()
    require(h in IMAGES, "unbound ELF")
    t, bindings = tables(blob)
    layout = json.loads((HERE / "nfc-layout.json").read_bytes())
    examples = list(cases(t))
    request = bytearray()
    reference = bytearray()
    outcomes = Counter()
    for s, sc, oc in examples:
        b = s.encode()
        require(len(b) <= 128 and sc <= 128 and oc <= 128, "NFC fixture bounds")
        request += struct.pack("<4I128s", len(b), sc, oc, 0, b)
        rec, err = oracle(s, sc, oc, t)
        reference += rec
        outcomes[str(err)] += 1
    with tempfile.TemporaryDirectory() as tmp:
        runner = build_linked_runner(
            elf, Path(tmp), clang, lld, layout, (HERE / "nfc_fixture.S").read_text(), h
        )
        for cpu in ("max", "cortex-a53"):
            proc = subprocess.run(
                [qemu, "-cpu", cpu, runner],
                input=request,
                capture_output=True,
                timeout=300,
                check=True,
            )
            if proc.stdout != reference:
                i = next(
                    (
                        i
                        for i, (a, b) in enumerate(zip(proc.stdout, reference))
                        if a != b
                    ),
                    len(proc.stdout),
                )
                raise ValueError(
                    f"native NFC disagrees at case {i // 720} {examples[i // 720]!r}, byte {i % 720}: got {proc.stdout[i : i + 8].hex()}, wanted {reference[i : i + 8].hex()}"
                )
    return {
        "elf_sha256": h,
        "cpus": ["max", "cortex-a53"],
        "cases_per_cpu": len(examples),
        "outcomes": dict(outcomes),
        "complete_observations_sha256": hashlib.sha256(reference).hexdigest(),
        "tables": bindings,
    }


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("elf", type=Path)
    for k, v in [("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")]:
        a.add_argument("--" + k, default=v)
    o = a.parse_args()
    print(json.dumps(run(o.elf, o.clang, o.lld, o.qemu), indent=2))
