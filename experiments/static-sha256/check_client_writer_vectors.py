#!/usr/bin/env python3
"""Pass output from the selected ARM64 client writer to the frozen service reader."""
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

from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

import check_client_initial_sha as client
import check_integration as service
from check_primitive_vectors import build_linked_runner
from check_reader_shared_vectors import exchange
from check_responder_initial_vectors import PROTOCOL

HERE = Path(__file__).resolve().parent
LAYOUT = HERE / "client-writer-layout.json"


def client_constants(data, layout):
    result = client.constants(data, layout)
    slots = {"dh_set": (0x5f0c50, "client_snow_set"), "dh_public": (0x5f0c60, "client_snow_pubkey"),
             "dh_shared": (0x5f0c70, "client_snow_dh"), "cipher_set": (0x5f0d70, "client_snow_cipher_set"),
             "cipher_encrypt": (0x5f0d78, "client_snow_encrypt")}
    for name, (address, symbol) in slots.items():
        code = int(layout[symbol]["pc"], 0)
        raw = service.native.elf._linked_data(data, address, 8, 6, relro=True)
        if raw != struct.pack("<Q", code):
            raise ValueError(f"unexpected client {name} at {address:#x}")
        result[name] = {"address": hex(address), "target": hex(code), "sha256": hashlib.sha256(raw).hexdigest()}
    mask = service.native.elf._linked_data(data, 0x201920, 16, 4)
    if mask != bytes([1, 2, 4, 8, 16, 32, 64, 128]) * 2:
        raise ValueError("unexpected low-order check mask")
    result["contribution_mask"] = {"address": "0x201920", "sha256": hashlib.sha256(mask).hexdigest()}
    return result


def invoke(qemu, runner, request, size):
    data = subprocess.run([qemu, runner], input=request, capture_output=True, check=True, timeout=20).stdout
    if len(data) != size:
        raise ValueError(f"ARM64 output has {len(data)} bytes, expected {size}")
    return data


def run_pairs(qemu, writer, initiator, reader):
    rng = random.Random(28112026)
    base = (9).to_bytes(32, "little")
    retired = bytes(32) + exchange(bytes(32), base)
    dirty = bytes([0xcf]) * 32
    counts = Counter()
    for i in range(20):
        raw, recipient, other, binding = [rng.randbytes(32) for _ in range(4)]
        pub, remote = exchange(raw, base), exchange(recipient, base)
        ck, prior = ((PROTOCOL, hashlib.sha256(hashlib.sha256(PROTOCOL + binding).digest() + remote).digest())
                     if i < 10 else (rng.randbytes(32), rng.randbytes(32)))
        state = ck + prior
        mixed = hashlib.sha256(prior + pub).digest()
        shared = exchange(raw, remote)
        if shared != exchange(recipient, pub):
            raise ValueError("reference exchange disagreement")
        prk = hmac.digest(ck, shared, "sha256")
        t1 = hmac.digest(prk, bytes([1]), "sha256")
        t2 = hmac.digest(prk, t1 + bytes([2]), "sha256")
        tag = ChaCha20Poly1305(t2).encrypt(bytes(12), b"", mixed)
        new_state = t1 + hashlib.sha256(mixed + tag).digest()
        sent = invoke(qemu, writer, raw + remote + state, 209)
        if sent != bytes([1]) + pub + tag + new_state + bytes(32) + retired:
            raise ValueError(f"incorrect selected client output at trial {i}")
        wire = sent[1:49]
        if i < 10:
            completed = invoke(qemu, initiator, raw + remote + binding, 257)
            expected = wire + new_state + raw + remote + binding + wire + bytes([3])
            if completed != expected:
                raise ValueError(f"the original client initiate return or saved first packet differs at trial {i}")
            wire = completed[:48]
            counts["original_initiator_return"] += 1
        changed = bytearray(wire)
        changed[32 + i % 16] ^= 1 << (i % 8)
        for name, sk, packet in (("accepted", recipient, wire), ("changed_tag", recipient, changed),
                                 ("other_recipient", other, wire)):
            got = invoke(qemu, reader, sk + state + packet + struct.pack("<Q", 48), 193)
            ok = name == "accepted"
            if (got[0] != ok or (ok and got[1:33] != pub) or got[33:97] != (new_state if ok else state)
                    or got[97:] != bytes(32) + retired):
                raise ValueError(f"{name} returned unexpected service state at trial {i}")
            counts[name] += 1
        low = (0, 1, 2**255-20, 2**255-19, 2**255-18, 2**255)[i % 6].to_bytes(32, "little")
        failed = invoke(qemu, writer, raw + low + state, 209)
        if failed != bytes(1) + bytes([0xa5])*48 + state + dirty + retired:
            raise ValueError(f"low-order destination changed the client record or state at trial {i}")
        counts["client_zero_contribution"] += 1
    return counts


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("client", type=Path)
    p.add_argument("service", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    args = p.parse_args()
    layout = {n: v for f in [*client.LAYOUTS, LAYOUT] for n, v in json.loads(f.read_text()).items()}
    constants = client_constants(args.client.read_bytes(), layout)
    read = json.loads(service.LAYOUT.read_text())["read_handshake"]
    with tempfile.TemporaryDirectory() as directory:
        w, i, r = [Path(directory) / name for name in ("client", "initiator", "service")]
        w.mkdir()
        i.mkdir()
        r.mkdir()
        wc = build_linked_runner(args.client, w, args.clang, args.lld, layout,
                                 (HERE / "client_writer_vectors.S").read_text(), client.client.IMAGE)
        full = build_linked_runner(args.client, i, args.clang, args.lld, layout,
                                   (HERE / "client_initiate_record_vectors.S").read_text(), client.client.IMAGE)
        rs = build_linked_runner(args.service, r, args.clang, args.lld, {"read_handshake": read},
                                 (HERE / "reader_shared_vectors.S").read_text(), service.prepare_reset.RECORDED)
        counts = run_pairs(args.qemu, wc, full, rs)
        print(json.dumps({"client_sha256": client.client.IMAGE, "service_sha256": service.prepare_reset.RECORDED,
                          "cross_elf_vectors": counts, "client_constants": constants}, indent=2))


if __name__ == "__main__":
    main()
