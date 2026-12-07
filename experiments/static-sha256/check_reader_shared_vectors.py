#!/usr/bin/env python3
"""Run complete candidate Noise readers on authenticated, altered, low-order and short records."""
import argparse
from collections import Counter
import hashlib
import hmac
import json
from pathlib import Path
import random
import struct
import subprocess
import tempfile

from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

import check_integration as proof
from check_primitive_vectors import build_linked_runner

HERE = Path(__file__).resolve().parent


def exchange(raw, peer):
    return X25519PrivateKey.from_private_bytes(raw).exchange(X25519PublicKey.from_public_bytes(peer))


def run_vectors(runner, qemu):
    rng = random.Random(6620839)
    counts = Counter()
    base = (9).to_bytes(32, "little")
    retired = bytes(32) + exchange(bytes(32), base)
    for index in range(12):
        raw, old_key, previous = (rng.randbytes(32) for _ in range(3))
        peer = exchange(rng.randbytes(32), base)
        if index % 2:
            peer = peer[:-1] + bytes([peer[-1] | 128])
        mixed = hashlib.sha256(previous + peer).digest()
        prk = hmac.digest(old_key, exchange(raw, peer), "sha256")
        first = hmac.digest(prk, b"\x01", "sha256")
        second = hmac.digest(prk, first + b"\x02", "sha256")
        tag = ChaCha20Poly1305(second).encrypt(bytes(12), b"", mixed)
        valid_state = first + hashlib.sha256(mixed + tag).digest()
        old_state = old_key + previous
        low = (0, 1, 2**255-20, 2**255-19, 2**255-18, 2**255)[index % 6].to_bytes(32, "little")
        changed = bytearray(tag)
        changed[index % 16] ^= 0x80
        for name, wire, length, state, cipher, dh in (
            ("accepted", peer + tag, 48, valid_state, bytes(32), retired),
            ("altered_tag", peer + changed, 48, old_state, bytes(32), retired),
            ("low_order", low + tag, 48, old_state, bytes([0xcf])*32, retired),
            ("wrong_length", peer + tag, (0, 47, 49)[index % 3], old_state, bytes([0xcf])*32, bytes([0xda])*64),
        ):
            output = subprocess.run([qemu, runner], input=raw+old_state+wire+struct.pack("<Q", length),
                                    stdout=subprocess.PIPE, check=True, timeout=20).stdout
            if len(output) != 193:
                raise ValueError(f"{name} {index}: result length {len(output)}")
            expected_some = name == "accepted"
            if output[0] != expected_some or (expected_some and output[1:33] != peer):
                raise ValueError(f"{name} {index}: wrong Option result")
            for label, observed, expected in (("symmetric state", output[33:97], state),
                                               ("cipher", output[97:129], cipher),
                                               ("DH object", output[129:], dh)):
                if observed != expected:
                    raise ValueError(f"{name} {index}: wrong {label}, got {observed.hex()}, expected {expected.hex()}")
            counts[name] += 1
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    layout = json.loads(proof.LAYOUT.read_text())
    with tempfile.TemporaryDirectory() as directory:
        runner = build_linked_runner(args.elf, Path(directory), args.clang, args.lld,
                                     {"read_handshake": layout["read_handshake"]},
                                     (HERE / "reader_shared_vectors.S").read_text())
        print(json.dumps({"elf_sha256": proof.prepare_reset.RECORDED,
                          "cases": run_vectors(runner, args.qemu)}, indent=2))


if __name__ == "__main__":
    main()
