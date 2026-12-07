#!/usr/bin/env python3
"""Compare normally entered ARM64 encrypted service requests to an independent AEAD and chat reference."""

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from chat_checkpoint import expected
from check_decoder import HERE, IMAGES, ROOT, integration
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
from embedding_vectors import build_linked_runner

NONCE = bytes(12)
RESPONSE = 61450
CIPHERTEXT = 61466


def requests(controls_only):
    model, answers = expected()
    user = model["prompt"].encode()
    header = b"ZNR1" + model["token_limit"].to_bytes(4, "big")
    cases = [
        ("bad_tag", header + user, -1, None),
        ("invalid_utf8", header + b"\xff", -1, (1, b"")),
        ("cancelled", header + user, 9000, (2, b"")),
    ]
    if controls_only:
        # The cancelled request populates the same native plaintext allocation.
        # A bad tag then has to retire a previous request's nonzero bytes.
        cases = [cases[1], cases[2], cases[0]]
    else:
        cases.append(("completed", header + user, -1, (0, answers[0][0])))
    for name, body, fd, answer in cases:
        # Distinct test keys in each direction and case; every channel consumes its nonce zero once.
        send, receive = (
            hashlib.sha256((name + label).encode()).digest()
            for label in ("/response", "/request")
        )
        request_id = hashlib.sha256((name + "/id").encode()).digest()[:8]
        packet = b"\x01" + request_id + body
        wire = ChaCha20Poly1305(receive).encrypt(NONCE, packet, b"")
        if answer is None:
            wire = wire[:-1] + bytes([wire[-1] ^ 1])
        yield (
            name,
            struct.pack("<Qq", len(wire), fd) + send + receive + wire,
            packet,
            request_id,
            send,
            answer,
        )


def run(elf, weights, cpu, clang, lld, qemu, controls_only):
    inputs = list(requests(controls_only))
    model, _ = expected()
    service_digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if service_digest not in IMAGES:
        raise ValueError("unexpected service image")
    decoder = json.loads((HERE / "layout.json").read_bytes())["decoder"]
    serve = json.loads((HERE / "chat-input-layout.json").read_bytes())["serve"]
    primitive = json.loads(
        (ROOT / "experiments/static-sha256/primitive-layout.json").read_bytes()
    )
    used = {
        k: primitive[k]
        for k in ("cipher_set", "aead_noise_encrypt", "aead_noise_decrypt")
    }
    layout = {"decoder": decoder, "serve": serve, **used}
    data = elf.read_bytes()
    actual = integration.native.elf._linked_data(data, 0xBAE4F8, 64, 6, relro=True)
    methods = struct.unpack("<8Q", actual)[4:7]
    if methods != tuple(int(v["pc"], 16) for v in used.values()):
        raise ValueError("wrong Snow methods in linked vtable")
    with tempfile.TemporaryDirectory() as tmp, weights.open("rb") as model_file:
        if (
            weights.stat().st_size != model["packed_weights"]["bytes"]
            or hashlib.file_digest(model_file, "sha256").hexdigest()
            != model["packed_weights"]["sha256"]
        ):
            raise ValueError("wrong model file")
        guest = build_linked_runner(
            elf,
            Path(tmp),
            clang,
            lld,
            layout,
            (HERE / "encrypted_chat_fixture.S").read_text(),
            service_digest,
        )
        commands = struct.pack("<QQ", model_file.fileno(), len(inputs)) + b"".join(
            x[1] for x in inputs
        )
        result = subprocess.run(
            [qemu, "-cpu", cpu, guest],
            input=commands,
            pass_fds=(model_file.fileno(),),
            capture_output=True,
            timeout=5400,
            check=True,
        )
    offset = 0
    observed = []

    def take(n):
        nonlocal offset
        b = result.stdout[offset : offset + n]
        offset += n
        if len(b) != n:
            raise ValueError("truncated native service output")
        return b

    for name, _, packet, request_id, send, answer in inputs:
        record, gate, channel, receiver = take(16), take(4), take(3), take(32)
        seen_request, plain, encrypted = (
            take(len(packet)),
            take(RESPONSE + 2),
            take(CIPHERTEXT + 2),
        )
        if receiver != bytes(32):
            raise ValueError(name + " left the cipher receiver populated")
        if answer is None:
            if not (
                record[:2] == b"\x01\x01"
                and gate == b"\x03\x00\x00\x00"
                and channel == b"\x00\x01\x01"
                and seen_request == bytes(len(packet))
                and plain == b"\xad" * (RESPONSE + 2)
                and encrypted == b"\xce" * (CIPHERTEXT + 2)
            ):
                raise ValueError(f"{name}: {record.hex()} {gate.hex()} {channel.hex()}")
            observed.append(
                {"case": name, "authenticated": False, "ciphertext_written": False}
            )
            continue
        status, body = answer
        wanted = b"\x02" + request_id + bytes([status]) + body
        wanted_wire = ChaCha20Poly1305(send).encrypt(NONCE, wanted, b"")
        n = struct.unpack_from("<Q", record, 8)[0]
        if not (
            record[0] == 0
            and n == len(wanted_wire)
            and gate == b"\x03\x01\x01\x01"
            and channel == b"\x01\x01\x00"
            and seen_request == packet
        ):
            raise ValueError(
                f"{name}: {record.hex()} {gate.hex()} {channel.hex()} {seen_request.hex()}"
            )
        if plain != b"\xad" + wanted.ljust(RESPONSE, b"\0") + b"\xad":
            raise ValueError(name + " produced a different guarded plaintext")
        if encrypted != b"\xce" + wanted_wire + b"\xce" * (CIPHERTEXT - n + 1):
            raise ValueError(name + " produced a different guarded ciphertext")
        if ChaCha20Poly1305(send).decrypt(NONCE, encrypted[1 : 1 + n], b"") != wanted:
            raise ValueError(name + " did not independently authenticate")
        observed.append(
            {
                "case": name,
                "authenticated": True,
                "response_status": status,
                "response": body.decode(),
                "request_id": request_id.hex(),
                "ciphertext_bytes": n,
                "ciphertext_sha256": hashlib.sha256(wanted_wire).hexdigest(),
            }
        )
    if offset != len(result.stdout):
        raise ValueError("trailing observation bytes")
    return {
        "elf_sha256": service_digest,
        "cpu": cpu,
        "weights": model["packed_weights"],
        "context_capacity": 2048,
        "cipher_vtable_sha256": hashlib.sha256(actual).hexdigest(),
        "cases": observed,
        "native_observations_sha256": hashlib.sha256(result.stdout).hexdigest(),
        "observed_bytes": offset,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("weights", type=Path)
    p.add_argument("--cpu", choices=("max", "cortex-a53"), default="max")
    p.add_argument("--controls-only", action="store_true")
    for key, exe in (("clang", "clang"), ("lld", "ld.lld"), ("qemu", "qemu-aarch64")):
        p.add_argument("--" + key, default=exe)
    a = p.parse_args()
    print(
        json.dumps(
            run(a.elf, a.weights, a.cpu, a.clang, a.lld, a.qemu, a.controls_only),
            indent=2,
        )
    )
