#!/usr/bin/env python3
"""Execute the original client initiate, generator, two hashes and first writer call on ARM64."""
import argparse
import hashlib
import json
from pathlib import Path
import random
import subprocess
import tempfile

import check_client_initial_sha as proof
import check_client_initial_vectors as client
from check_primitive_vectors import build_linked_runner
from check_responder_initial_vectors import PROTOCOL

HERE = Path(__file__).resolve().parent


def run(artifact, clang, lld, qemu):
    layout = {name: row for path in proof.LAYOUTS for name, row in json.loads(path.read_text()).items()}
    data = artifact.read_bytes()
    constants = proof.constants(data, layout)
    rng = random.Random(774813)
    with tempfile.TemporaryDirectory() as tmp:
        runner = build_linked_runner(artifact, Path(tmp), clang, lld, layout,
                                     (HERE / "client_initial_sha_vectors.S").read_text(), client.IMAGE)
        for i in range(24):
            ephemeral, peer, binding = (rng.randbytes(32) for _ in range(3))
            digest = hashlib.sha256(hashlib.sha256(PROTOCOL + binding).digest() + peer).digest()
            seen = subprocess.run([qemu, runner], input=ephemeral + peer + binding, stdout=subprocess.PIPE,
                                  check=True, timeout=30).stdout
            if seen != PROTOCOL + digest + ephemeral + bytes(32):
                raise ValueError(f"incorrect native client chaining key, hash, key or temporary in case {i}")
    return {"elf_sha256": client.IMAGE, "original_initiator_entries": 24, "linked_constants": constants}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="rust-lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.clang, a.lld, a.qemu), indent=2))
