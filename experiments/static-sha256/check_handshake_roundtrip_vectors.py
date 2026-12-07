#!/usr/bin/env python3
"""Run the original linked writer and reader sequentially with two distinct initialized adapters."""
import argparse
from collections import Counter
import hashlib
import hmac
import json
from pathlib import Path
import random
import subprocess
import tempfile

from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

import check_integration as proof
from check_primitive_vectors import build_linked_runner
from check_reader_shared_vectors import exchange

HERE = Path(__file__).resolve().parent


def run_pairs(runner, qemu):
    rng = random.Random(20360729)
    base = (9).to_bytes(32, "little")
    retired = bytes(32) + exchange(bytes(32), base)
    counts = Counter()
    for index in range(12):
        sender, recipient, other, old_key, prior = (rng.randbytes(32) for _ in range(5))
        public = exchange(sender, base)
        destination = exchange(recipient, base)
        mixed = hashlib.sha256(prior + public).digest()
        shared = exchange(sender, destination)
        if exchange(recipient, public) != shared:
            raise ValueError("reference DH symmetry failed")
        prk = hmac.digest(old_key, shared, "sha256")
        t1 = hmac.digest(prk, b"\x01", "sha256")
        t2 = hmac.digest(prk, t1 + b"\x02", "sha256")
        tag = ChaCha20Poly1305(t2).encrypt(bytes(12), b"", mixed)
        record = public + tag
        committed = t1 + hashlib.sha256(mixed + tag).digest()
        old = old_key + prior
        for name, mode, receive_key in (("accepted", 0, recipient), ("changed_tag", 1, recipient),
                                        ("other_recipient", 0, other)):
            actual = subprocess.run([qemu, runner], input=sender+receive_key+destination+old+bytes([mode]),
                                    check=True, stdout=subprocess.PIPE, timeout=20).stdout
            if len(actual) != 402:
                raise ValueError(f"{name} {index}: expected 402 output bytes, got {len(actual)}")
            fields = (("emitted wire", actual[:48], record), ("successful sender return", actual[48:49], bytes([1])),
                      ("receiver Option tag", actual[49:50], bytes([name == "accepted"])),
                      ("writer state", actual[82:146], committed),
                      ("reader state", actual[146:210], committed if name == "accepted" else old),
                      ("both cipher keys", actual[210:274], bytes(64)),
                      ("retired writer and reader DH objects", actual[274:], retired * 2))
            for label, observed, expected in fields:
                if observed != expected:
                    raise ValueError(f"{name} {index}: incorrect {label}")
            if name == "accepted" and actual[50:82] != public:
                raise ValueError(f"{name} {index}: receiver returned a different peer")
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
                                     {key: layout[key] for key in ("write_handshake", "read_handshake")},
                                     (HERE / "handshake_roundtrip_vectors.S").read_text())
        print(json.dumps({"elf_sha256": proof.prepare_reset.RECORDED, "round_trips": run_pairs(runner, args.qemu)}, indent=2))


if __name__ == "__main__":
    main()
