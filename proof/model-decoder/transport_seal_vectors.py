"""Compare the public Snow method against independent ChaCha20-Poly1305 over the service range."""

import argparse
import hashlib
import json
import random
import struct
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from embedding_vectors import build_linked_runner


def vectors():
    rng = random.Random(18439)
    commands = bytearray()
    expected = bytearray()
    cases = list(range(10, 161))
    cases.extend(
        n + d
        for n in (192, 256, 512, 1024, 4096, 16384, 32768, 61440)
        for d in (-1, 0, 1)
    )
    cases.extend([61450] * 16)
    for i, n in enumerate(cases):
        src = i % 16
        dst = (15 - i) % 16
        nonce = 0 if i % 3 == 0 else (2**64 - 1 if i % 3 == 1 else rng.getrandbits(64))
        key = rng.randbytes(32)
        msg = rng.randbytes(n)
        header = key + struct.pack("<4Q", n, src, dst, nonce)
        wire = ChaCha20Poly1305(key).encrypt(
            bytes(4) + nonce.to_bytes(8, "little"), msg, b""
        )
        commands.extend(header + msg)
        expected.extend(header + msg + wire)
    return struct.pack("<Q", len(cases)) + commands, expected, cases


def run(elf, clang, lld, qemu):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unknown service ELF")
    layout = json.loads(
        (ROOT / "experiments/static-sha256/primitive-layout.json").read_bytes()
    )
    commands, expected, cases = vectors()
    out = {}
    with tempfile.TemporaryDirectory() as tmp:
        guest = build_linked_runner(
            elf,
            Path(tmp),
            clang,
            lld,
            {"aead_noise_encrypt": layout["aead_noise_encrypt"]},
            (HERE / "transport_seal_fixture.S").read_text(),
            digest,
        )
        for cpu in ("max", "cortex-a53"):
            r = subprocess.run(
                [qemu, "-cpu", cpu, guest],
                input=commands,
                capture_output=True,
                check=True,
                timeout=180,
            )
            if r.stdout != expected:
                raise ValueError(
                    "native header, unchanged input, ciphertext or tag differed on "
                    + cpu
                )
            out[cpu] = {
                "calls": len(cases),
                "payload_bytes": sum(cases),
                "raw_observations": len(r.stdout),
                "raw_sha256": hashlib.sha256(r.stdout).hexdigest(),
            }
    return {"elf_sha256": digest, "cpus": out}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for key, name in [("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")]:
        p.add_argument("--" + key, default=name)
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
