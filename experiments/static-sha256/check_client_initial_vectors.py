#!/usr/bin/env python3
"""Run the selected client from ephemeral generation's success branch to the first writer DH call."""
import argparse
import hashlib
import json
from pathlib import Path
import random
import struct
import subprocess
import tempfile

import check_integration as proof
from check_primitive_vectors import build_linked_runner
from check_responder_initial_vectors import PROTOCOL, check_literals

HERE = Path(__file__).resolve().parent
IMAGE = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"


def linked_constants(elf, layout):
    spec = layout["client_initiate"]
    check_literals(elf, spec)
    slot = spec["hash_slots"]
    methods = ["client_hash_reset", "client_hash_input", "client_hash_result"]
    wanted = struct.pack("<3Q", *(int(layout[name]["pc"], 0) for name in methods))
    blob = proof.native.elf._linked_data(elf, int(slot["address"], 0), len(wanted), 6, relro=True)
    if blob != wanted or hashlib.sha256(blob).hexdigest() != slot["sha256"]:
        raise ValueError("client SHA-256 dispatch slots differ")
    return {k: spec[k] for k in ("protocol_name_low", "protocol_name_high", "hash_slots")}


def run(artifact, clang, lld, qemu):
    entries = json.loads((HERE / "client-initial-layout.json").read_text())
    constants = linked_constants(artifact.read_bytes(), entries)
    rng = random.Random(77483232)
    with tempfile.TemporaryDirectory() as directory:
        runner = build_linked_runner(artifact, Path(directory), clang, lld, entries,
                                     (HERE / "client_initial_vectors.S").read_text(), IMAGE)
        for i in range(12):
            ephemeral, peer, binding = (rng.randbytes(32) for _ in range(3))
            observed = subprocess.run([qemu, runner], input=ephemeral + peer + binding, stdout=subprocess.PIPE,
                                      check=True, timeout=30).stdout
            digest = hashlib.sha256(hashlib.sha256(PROTOCOL + binding).digest() + peer).digest()
            if observed != PROTOCOL + digest + ephemeral + bytes(32):
                raise ValueError(f"wrong client writer state, input, or intermediate erasure in case {i}")
    return {"elf_sha256": IMAGE, "writer_entries": 12, "linked_constants": constants}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="rust-lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    print(json.dumps(run(args.elf, args.clang, args.lld, args.qemu), indent=2))


if __name__ == "__main__":
    main()
