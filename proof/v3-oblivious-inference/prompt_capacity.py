"""Check the concrete normalization tables used by the bounded V3 client."""
import hashlib
import struct
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TABLES = ROOT / "models/tokenizer"


def records(name, digest, fmt):
    data = (TABLES / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"changed pinned table {name}")
    return struct.iter_unpack(fmt, data)


def width(cp):
    # Also rejects non-scalars, including surrogate values.
    return len(chr(cp).encode("utf-8"))


def check():
    # Unlisted scalars decompose to themselves. Algorithmic Hangul emits at
    # most three three-byte Jamo from one three-byte syllable.
    maximum = [0, 1, 2, 9, 4]
    for cp, n, *parts in records("decompositions.bin",
            "30bc388f9049a3fdad8f434db64cebd461742d8287a50081949de2d0908c4aee", "<6I"):
        if not 1 <= n <= 4:
            raise ValueError("invalid decomposition length")
        maximum[width(cp)] = max(maximum[width(cp)], sum(width(p) for p in parts[:n]))
    if maximum != [0, 1, 6, 9, 12]:
        raise ValueError(f"different byte expansion envelope {maximum}")
    for a, b, c in records("compositions.bin",
            "0366c65468904421ab7a6a76cfede59b28c60e77d0e907bbed24d4b644b8765f", "<3I"):
        if width(c) > width(a) + width(b):
            raise ValueError("composition increases encoded width")
    # Both algorithmic Hangul composition rules combine two three-byte
    # scalars into one three-byte scalar. Ordering preserves the multiset.
    print("Maximum decomposed bytes for UTF-8 widths 1..4:", maximum[1:])
    print("69 template bytes + 3 × 64 prompt bytes = 261 prefill slots")


if __name__ == "__main__":
    check()
