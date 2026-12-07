#!/usr/bin/env python3
"""Exercise the linked responder constructor, its public-key method, and both transcript hashes."""
import argparse
import hashlib
import json
from pathlib import Path
import random
import subprocess
import tempfile

import check_integration as proof
from check_primitive_vectors import build_linked_runner
from check_reader_shared_vectors import exchange

HERE = Path(__file__).resolve().parent
PROTOCOL = b"Noise_NK_25519_ChaChaPoly_SHA256"


def check_literals(elf, entry):
    for key, wanted in (("protocol_name_low", PROTOCOL[:16]), ("protocol_name_high", PROTOCOL[16:])):
        spec = entry[key]
        data = proof.native.elf._linked_data(elf, int(spec["address"], 0), spec["bytes"], 4)
        if data != wanted or hashlib.sha256(data).hexdigest() != spec["sha256"]:
            raise ValueError(f"responder protocol literal differs at {spec['address']}")


def run_vectors(runner, qemu):
    rng = random.Random(20261128)
    count = 0
    for index in range(12):
        private, supplied, binding = (rng.randbytes(32) for _ in range(3))
        public = exchange(private, (9).to_bytes(32, "little"))
        digest = hashlib.sha256(hashlib.sha256(PROTOCOL + binding).digest() + public).digest()
        for available in (True, False):
            result = subprocess.run([qemu, runner], check=True, timeout=30, stdout=subprocess.PIPE,
                                    input=private + supplied + binding + bytes([available])).stdout
            if len(result) != 441 or result[433:] != bytes(8):
                raise ValueError(f"constructor option consumption failed in case {index}")
            if available:
                fields = [(400, bytes([1])), (56, PROTOCOL), (88, digest), (120, private),
                          (152, public), (184, binding), (336, public), (368, binding)]
            else:
                fields = [(400, bytes([2])), (401, bytes(32))]
            for offset, value in fields:
                if result[offset:offset + len(value)] != value:
                    raise ValueError(f"case {index} available={available} differs at offset {offset}")
            count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="rust-lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    entries = json.loads((HERE / "responder-initial-layout.json").read_text())
    check_literals(args.elf.read_bytes(), entries["build_responder"])
    with tempfile.TemporaryDirectory() as workspace:
        runner = build_linked_runner(args.elf, Path(workspace), args.clang, args.lld, entries,
                                     (HERE / "responder_initial_vectors.S").read_text())
        print(json.dumps({"elf_sha256": proof.prepare_reset.RECORDED,
                          "constructor_executions": run_vectors(runner, args.qemu)}, indent=2))


if __name__ == "__main__":
    main()
