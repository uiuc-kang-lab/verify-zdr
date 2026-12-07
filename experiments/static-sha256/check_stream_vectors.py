#!/usr/bin/env python3
"""Compare the linked RustCrypto stream wrapper's entire post-state with RFC 8439."""
import argparse
import json
from pathlib import Path
import random
import struct
import subprocess
import tempfile

from cryptography.hazmat.primitives.ciphers import Cipher, algorithms

import check_integration as proof
from check_primitive_vectors import build_linked_runner

HERE = Path(__file__).resolve().parent
STATE = struct.Struct("<16I")
U32_MAX = 2**32 - 1


def stream_block(words):
    # The crypto library accepts the last four state words as its initial
    # 16-byte counter/nonce block. Each call derives exactly one block.
    if words[:4] != list(struct.unpack("<4I", b"expand 32-byte k")):
        raise ValueError("invalid RFC 8439 constants")
    key = struct.pack("<8I", *words[4:12])
    counter_nonce = struct.pack("<4I", *words[12:16])
    return Cipher(algorithms.ChaCha20(key, counter_nonce), mode=None).encryptor().update(bytes(64))


def expected(packet):
    length, = struct.unpack_from("<Q", packet)
    post = bytearray(packet[16:])
    words = list(STATE.unpack_from(post))
    cache = bytes(post[64:128])
    position = post[128]
    offset = 0
    while offset < length:
        if position == 0:
            if words[12] == U32_MAX:
                raise ValueError("test exhausted the block counter")
            cache = stream_block(words)
            words[12] += 1
            if length - offset < 64:
                post[64:128] = cache
        consumed = min(64 - position, length - offset)
        for j in range(consumed):
            post[144 + offset + j] ^= cache[position + j]
        offset += consumed
        position = (position + consumed) % 64
    post[128] = position
    STATE.pack_into(post, 0, *words)
    return bytes(post)


def packets():
    rng = random.Random(0x8439)

    def make(length, position, counter=None):
        packet = bytearray(rng.randbytes(1024))
        struct.pack_into("<Q", packet, 0, length)
        packet[16:32] = b"expand 32-byte k"
        struct.pack_into("<I", packet, 64, rng.randrange(U32_MAX - 20) if counter is None else counter)
        packet[144] = position
        return bytes(packet)

    cases = []
    for i in range(64):
        lengths_positions = ((i, 0), (64+i, 0), (192+i, 0), (0, i), (64-i, i),
                             (65-i, i), (i//2, i), (190+i, i))
        cases.extend(make(n, p) for n, p in lengths_positions)
    for _ in range(64):
        position = rng.randrange(64)
        length = rng.choice([0, 1, 3, 4, 15, 16, 31, 32, 64, 127, 256, 513, 863])
        fresh = max(0, length - (64-position if position else 0))
        cases.append(make(length, position, U32_MAX - (fresh+63)//64))
    return cases, [make(n, 0) for n in range(16, 24)]


def run(runner, qemu, cases):
    execution = subprocess.run([qemu, runner], input=b"".join(cases), capture_output=True, check=True, timeout=90)
    if len(execution.stdout) != 1008 * len(cases):
        raise ValueError("truncated or extended stream harness output")
    return [execution.stdout[i:i+1008] for i in range(0, len(execution.stdout), 1008)]


def check_continuations(runner, qemu, cases):
    # Feed each returned 129-byte cipher state into the next call. The request
    # lengths cross the saved-block boundary and leave different final cursors.
    rng = random.Random(0x84390002)
    initial = [cases[8 * cursor + 3][16:145] for cursor in range(64)]
    states = initial.copy()
    pieces = [[] for _ in states]
    outputs = [bytearray() for _ in states]

    def packet(state, payload):
        block = bytearray(rng.randbytes(1024))
        struct.pack_into("<Q", block, 0, len(payload))
        block[16:145] = state
        block[160:160 + len(payload)] = payload
        return bytes(block)

    for stage in range(5):
        requests = []
        for cursor, state in enumerate(states):
            amount = (0, 1, 63 - cursor, 64 + cursor, 129)[stage]
            pieces[cursor].append(rng.randbytes(amount))
            requests.append(packet(state, pieces[cursor][-1]))
        for cursor, (request, post) in enumerate(zip(requests, run(runner, qemu, requests))):
            if post != expected(request):
                raise ValueError(f"incorrect continued state for cursor {cursor}, call {stage}")
            outputs[cursor].extend(post[144:144 + len(pieces[cursor][-1])])
            states[cursor] = post[:129]

    single = [packet(state, b"".join(parts)) for state, parts in zip(initial, pieces)]
    for cursor, post in enumerate(run(runner, qemu, single)):
        if (post[144:144 + len(outputs[cursor])] != outputs[cursor] or
                post[:64] != states[cursor][:64] or post[128] != states[cursor][128] or
                (post[128] and post[64:128] != states[cursor][64:128])):
            raise ValueError(f"partitioned and one-shot native calls disagree for cursor {cursor}")
    return len(initial) * 6


def vectors(artifact, clang, lld, qemu):
    layout = json.loads((HERE / "primitive-layout.json").read_text())["aead_stream_apply"]
    rfc_state = list(STATE.unpack(b"expand 32-byte k" + bytes(range(32)) +
                                  struct.pack("<4I", 1, 0x09000000, 0x4a000000, 0)))
    rfc_block = bytes.fromhex("10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e"
                              "d2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e")
    if stream_block(rfc_state) != rfc_block:
        raise ValueError("RFC 8439 section 2.3.2 block mismatch")
    cases, mutation_cases = packets()
    with tempfile.TemporaryDirectory() as directory:
        runner = build_linked_runner(artifact, Path(directory), clang, lld, {"aead_stream_apply": layout},
                                     (HERE / "stream_vectors.S").read_text())
        for i, (packet, output) in enumerate(zip(cases, run(runner, qemu, cases))):
            if output != expected(packet):
                raise ValueError(f"incorrect native result for packet {i}")

        continued_calls = check_continuations(runner, qemu, cases)

        # Change the first XOR in the 16-byte tail loop in a private runner.
        data = bytearray(runner.read_bytes())
        address = int(layout["pc"], 0) + 512
        _, segments = proof.native.elf.machine.symbols(data)
        segment, = [s for s in segments if s["address"] <= address < s["address"] + s["file_bytes"]]
        offset = segment["file_offset"] + address - segment["address"]
        if struct.unpack_from("<I", data, offset)[0] != 0x2E211C00:
            raise ValueError("unexpected native XOR word")
        struct.pack_into("<I", data, offset, 0x2E201C00)
        changed = Path(directory) / "changed"
        changed.write_bytes(data)
        changed.chmod(0o700)
        for i, (packet, output) in enumerate(zip(mutation_cases, run(changed, qemu, mutation_cases))):
            if output == expected(packet):
                raise ValueError(f"changed XOR produced a correct post-state for mutation packet {i}")
    return {"elf_sha256": proof.prepare_reset.RECORDED, "stream_calls": len(cases),
            "mutated_xor_mismatches": len(mutation_cases), "continuation_and_one_shot_calls": continued_calls}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    print(json.dumps(vectors(args.elf, args.clang, args.lld, args.qemu), indent=2))
