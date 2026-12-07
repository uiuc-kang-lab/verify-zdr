#!/usr/bin/env python3
"""Compare the linked normalizer, first piece and complete guarded encoder against a table oracle."""

import argparse
import hashlib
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
    cases = set()

    def add(s, oc=64, sc=128, nc=192):
        assert len(s.encode()) <= 192 and oc <= 64 and sc <= 128 and nc <= 192
        cases.add((s, oc, sc, nc))

    for cp in ref.decomp:
        add(chr(cp))
    for a, b in ref.composed:
        add(chr(a) + chr(b))
    for cp in ref.classes:
        add("e\u0345" + chr(cp) + "\u0334B")
    for rows in ref.ranges.values():
        for lo, hi in rows:
            for cp in (lo, hi):
                add(" " + chr(cp) + "x9")
    for L in (0x1100, 0x1112):
        for V in (0x1161, 0x1175):
            for T in ("", chr(0x11A8), chr(0x11C2)):
                add(chr(L) + chr(V) + T)
    for cp in range(0xAC00, 0xD7A4):
        add(chr(cp))
        d = cp - 0xAC00
        add(
            chr(0x1100 + d // 588)
            + chr(0x1161 + d % 588 // 28)
            + (chr(0x11A7 + d % 28) if d % 28 else "")
        )
    for cp in (0xAC00, 0xAC01, 0xD7A2, 0xD7A3):
        add(chr(cp))
        add(chr(cp), sc=1)
    for s in ref.added:
        for text in (
            s,
            "A" + s + "é",
            s + s,
            "<" + s,
            s[:-1],
            s.replace("|", "/"),
            "前" + s + "後",
        ):
            add(text)
        add(s, oc=0)
    for s in (
        "",
        "\r\n\t X",
        "'ſ",
        "'RE",
        "'Ve",
        "😀!?\r\nà",
        "12",
        "a\0b",
        "A\u0301",
        "\u0f73",
        "麻",
    ):
        for oc in (0, 1, 5, 64):
            for sc, nc in ((0, 0), (1, 1), (1, 32), (32, 1), (32, 32)):
                add(s, oc, sc, nc)
    return sorted(cases)


def run(elf, clang, lld, qemu):
    sha = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(sha in IMAGES, "unknown ELF")
    ref = Reference()
    cases = corpus(ref)
    inputs = []
    oracle = []
    for s, oc, sc, nc in cases:
        b = s.encode()
        inputs.append(b.ljust(192, b"\0") + struct.pack("<4Q", len(b), oc, sc, nc))
        ne, norm = ref.normalize(s, sc, nc)
        err, ids = ref.encode(norm, sc, oc) if ne is None else (ne, [])
        oracle.append((ne, norm, len(s[: ref.piece(s)].encode()), err, ids))
    data = b"".join(inputs)
    profiles = {}
    with tempfile.TemporaryDirectory() as d:
        layout = json.loads((HERE / "encode-driver-layout.json").read_bytes())
        runner = build_linked_runner(
            elf,
            Path(d),
            clang,
            lld,
            {k: layout[k] for k in ("token_encode", "piece_len", "normalize")},
            (HERE / "encode_driver_fixture.S").read_text(),
            sha,
        )
        for profile in ("max", "cortex-a53"):
            raw = subprocess.run(
                [qemu, "-cpu", profile, runner],
                input=data,
                capture_output=True,
                check=True,
                timeout=180,
            ).stdout
            require(len(raw) == 1280 * len(cases), "short qualification record")
            outcomes = {}
            for i, ((s, oc, sc, nc), (ne, norm, piece, err, ids)) in enumerate(
                zip(cases, oracle)
            ):
                row = raw[i * 1280 : (i + 1) * 1280]

                def check(ok, label):
                    if not ok:
                        raise ValueError(f"{label} at {s!r}, capacities={oc, sc, nc}")

                if ne is None:
                    utf = norm.encode()
                    check(
                        row[0] == 0
                        and struct.unpack_from("<Q", row, 8)[0] == len(utf)
                        and row[48 : 48 + len(utf)] == utf,
                        "normalized bytes",
                    )
                else:
                    check(row[:2] == bytes([1, ne]), "normalization error")
                check(struct.unpack_from("<Q", row, 16)[0] == piece, "first piece")
                if err is None:
                    check(
                        row[24] == 0
                        and struct.unpack_from("<Q", row, 32)[0] == len(ids),
                        "published count",
                    )
                else:
                    check(row[24:26] == bytes([1, err]), "encode error")
                check(
                    row[256 : 256 + oc * 4]
                    == b"".join(struct.pack("<I", t) for t in ids).ljust(4 * oc, b"\0"),
                    "tokens and cleared remainder",
                )
                check(
                    row[528 : 528 + 4 * sc] == bytes(4 * sc)
                    and row[1056 : 1056 + nc] == bytes(nc),
                    "scratch or normalization scrub",
                )
                for lo, hi in [
                    (40, 48),
                    (48 + nc, 256),
                    (256 + 4 * oc, 528),
                    (528 + sc * 4, 1056),
                    (1056 + nc, 1280),
                ]:
                    check(row[lo:hi] == b"\xa5" * (hi - lo), "slice canary")
                key = "success" if err is None else str(err)
                outcomes[key] = outcomes.get(key, 0) + 1
            profiles[profile] = dict(
                cases=len(cases),
                results=outcomes,
                observations_sha256=hashlib.sha256(raw).hexdigest(),
            )
    return dict(
        elf_sha256=sha,
        corpus_sha256=hashlib.sha256(data).hexdigest(),
        profiles=profiles,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for n in ("clang", "lld", "qemu"):
        p.add_argument("--" + n, required=True, type=Path)
    args = p.parse_args()
    print(json.dumps(run(args.elf, args.clang, args.lld, args.qemu), indent=2))
