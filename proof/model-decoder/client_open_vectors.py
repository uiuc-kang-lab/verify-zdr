"""Compare the selected native Primitives::open with independent RFC 8439 tags."""

import json
import random
import subprocess
from pathlib import Path

from check_decoder import HERE
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from embedding_vectors import build_linked_runner
from kv_lifetime_machine import require
from responder_owner_vectors import client


def flipped(data, bit):
    value = bytearray(data)
    value[bit // 8] ^= 1 << (bit % 8)
    return bytes(value)


def cases():
    rng = random.Random(0x514534)
    for nonce in (0, 1, 1 << 63, (1 << 64) - 1):
        key, ad = rng.randbytes(32), rng.randbytes(32)
        n = nonce.to_bytes(8, "little")
        tag = ChaCha20Poly1305(key).encrypt(bytes(4) + n, b"", ad)
        yield "valid", key + n + ad + tag, True
        for bit in range(128):
            yield "changed_tag", key + n + ad + flipped(tag, bit), False
        for offset in range(32):
            bit = 8 * offset + offset % 8
            yield "changed_ad", key + n + flipped(ad, bit) + tag, False
            yield "changed_key", flipped(key, bit) + n + ad + tag, False
        for bit in range(64):
            yield "changed_nonce", key + flipped(n, bit) + ad + tag, False


def run(selected, tmp, clang, lld, qemu):
    row = json.loads((HERE / "client-second-layout.json").read_bytes())["client_open"]
    guest = build_linked_runner(
        selected,
        Path(tmp),
        clang,
        lld,
        {"client_open": row},
        (HERE / "client_open_vectors.S").read_text(),
        client.client.IMAGE,
    )
    vectors = list(cases())
    counts = {}
    for cpu in ("max", "cortex-a53"):
        got = subprocess.run(
            [qemu, "-cpu", cpu, guest],
            input=b"".join(item[1] for item in vectors),
            capture_output=True,
            timeout=60,
            check=True,
        ).stdout
        require(len(got) == 43 * len(vectors), "truncated native results")
        counts[cpu] = {}
        for i, (name, _, good) in enumerate(vectors):
            result = got[43 * i : 43 * i + 43]
            require(
                not good or result[:8] == bytes(8),
                "accepted an inconsistent plaintext length",
            )
            require(
                result[8:] == bytes([good]) + bytes(32) + bytes.fromhex("a3c5"),
                f"{name} verdict, key retirement or destination canaries at index {i}",
            )
            counts[cpu][name] = counts[cpu].get(name, 0) + 1
    return counts
