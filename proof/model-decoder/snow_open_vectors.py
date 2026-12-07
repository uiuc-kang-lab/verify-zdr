#!/usr/bin/env python3
"""Check original nonempty Snow opens against the external RFC 8439 implementation."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from check_decoder import IMAGES, ROOT
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require

PRIM = ROOT / "experiments/static-sha256"


def data(label, n):
    return hashlib.shake_256(label).digest(n)


def cases():
    for n in (*range(1, 66), 95, 96, 128, 255, 1024, 16401, 65519):
        for mode in ("valid", "tag", "ciphertext", "key", "nonce", "aad"):
            if mode not in ("valid", "tag") and n not in (1, 17, 65, 16401):
                continue
            i = n.to_bytes(4, "little")
            key = data(b"key" + i, 32)
            nonce = int.from_bytes(data(b"nonce" + i, 8), "little")
            ad = data(b"ad" + i, (n * 17) % 129) if n % 3 else b""
            plain = data(b"data" + i, n)
            wire = ChaCha20Poly1305(key).encrypt(
                bytes(4) + struct.pack("<Q", nonce), plain, ad
            )

            def changed(b, j):
                return b[:j] + bytes([b[j] ^ 1]) + b[j + 1 :]

            if mode == "tag":
                wire = changed(wire, n + (n % 16))
            if mode == "ciphertext":
                wire = changed(wire, n - 1)
            if mode == "key":
                key = changed(key, n % 32)
            if mode == "nonce":
                nonce ^= 1 << 63
            if mode == "aad":
                ad += b"\x7f"
            yield n, mode, key, nonce, ad, plain, wire


def run(elf, clang, lld, qemu):
    h = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(h in IMAGES, "unknown image")
    rows = list(cases())
    inp = []
    expected = []
    totals = {}
    for n, mode, key, nonce, ad, clear, wire in rows:
        cap = min(n + 3, 65535)
        ok = mode == "valid"
        inp.append(key + struct.pack("<4Q", nonce, len(ad), n, cap) + ad + wire)
        record = (
            (b"\x00" + b"\xff" * 7 + struct.pack("<Q", n))
            if ok
            else (b"\x01\x06" + b"\xff" * 14)
        )
        expected.append(
            record
            + b"\xa5"
            + (clear if ok else wire[:n])
            + b"\xa5" * (cap - n + 1)
            + wire
        )
        totals[mode] = totals.get(mode, 0) + 1
    inp.append(bytes(64))
    wiredata = b"".join(inp)
    want = b"".join(expected)
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        layout = json.loads((PRIM / "primitive-layout.json").read_bytes())
        runner = build_linked_runner(
            elf,
            d,
            clang,
            lld,
            {"snow_open": layout["aead_noise_decrypt"]},
            (PRIM / "snow_open_vectors.S").read_text(),
            h,
        )
        profiles = {}
        for cpu in ("max", "cortex-a53"):
            q = subprocess.run(
                [qemu, "-cpu", cpu, runner],
                input=wiredata,
                check=True,
                capture_output=True,
                timeout=180,
            )
            require(
                q.stdout == want,
                "native open differs from RFC 8439, live result, frame or unchanged source on "
                + cpu,
            )
            profiles[cpu] = hashlib.sha256(q.stdout).hexdigest()
    return {
        "elf_sha256": h,
        "corpus_sha256": hashlib.sha256(wiredata).hexdigest(),
        "cases": totals,
        "profiles": profiles,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for k, v in (("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")):
        p.add_argument("--" + k, default=v)
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
