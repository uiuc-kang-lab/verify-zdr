#!/usr/bin/env python3
"""Replay the selected client's Snow cipher dispatch, key retirement, and writer return."""
import hashlib
import sys
from pathlib import Path

import check_client_writer_native as writer
import client_snow_prefix

HERE = Path(__file__).resolve().parent
LAYOUT = HERE / "client-snow-layout.json"
ARTICLES = ("client_writer_seal_adapter.ml", "client_seal_empty.ml", "client_writer_snow_call.ml",
            "client_writer_snow_return.ml", "client_snow_block_zero.ml")
MACHINE = (
    "CLIENT_SNOW_CIPHER_SET", "CLIENT_SEAL_SET_CALL", "CLIENT_SEAL_ENCRYPT_CALL", "CLIENT_SEAL_RETIRE_CALL", "CLIENT_SEAL_RETURN",
    "CANDIDATE_CLIENT_SEAL_EMPTY_ENCRYPT_CALL", "CLIENT_SEAL_EMPTY_RETURN_BANK", "CANDIDATE_CLIENT_SEAL_EMPTY_RETIRE_RETURN",
    "CANDIDATE_CLIENT_WRITER_SNOW_ENCRYPT_CALL", "CANDIDATE_CLIENT_WRITER_SNOW_RETURN", "CLIENT_SNOW_MEMCPY_EMPTY",
    "CLIENT_SNOW_ENCRYPT_EMPTY_ENTRY", "CLIENT_SNOW_BLOCK_ZERO_CALL",
)


def constants(data, layout):
    out = writer.vectors.client_constants(data, layout)
    fixed = {"client_writer_seal": 0x5138c8, "client_snow_cipher_set": 0x514518, "client_snow_encrypt": 0x5149b8,
             "client_stream_apply": 0x51736c, "memcpy": 0x56c2f0}
    for symbol, address in fixed.items():
        if int(layout[symbol]["pc"], 16) != address:
            raise ValueError(f"incorrect client symbol address for {symbol}")
    for name, address, expected in (("cipher_zero_key", 0x22e340, bytes(32)), ("chacha_sigma", 0x201200, b"expand 32-byte k")):
        raw = writer.integration.native.elf._linked_data(data, address, len(expected), 4)
        if raw != expected:
            raise ValueError(f"incorrect client {name} at {address:#x}")
        out[name] = {"address": hex(address), "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
    return out


def sources(work):
    front = work / "client_snow_entry.ml"
    client_snow_prefix.write(front)
    return (*writer.sources(work), front, *ARTICLES)


def validate(statements):
    terms = {n: " ".join(t.split()) for n, t in statements.items()}
    expected = {
        "CANDIDATE_CLIENT_WRITER_SNOW_ENCRYPT_CALL": ("read PC s = word 5327288", "bytes256 obj) s = key", "s = mixed"),
        "CANDIDATE_CLIENT_WRITER_SNOW_RETURN": ("read PC s = lr", "read X0 s = word 1", "bytes256 cipherobj) s = word 0",
                                               "bytes256 dst) s = pub", "noise_handshake_transcript_hash mixed tag"),
        "CLIENT_SNOW_BLOCK_ZERO_CALL": ("pc + 10676", "word 320", "word 464", "s = k", "s = nonce"),
    }
    for name in MACHINE:
        if terms[name].count("ensures arm") != 1:
            raise ValueError(f"{name} has a different execution contract")
    for name, fragments in expected.items():
        if any(fragment not in terms[name] for fragment in fragments):
            raise ValueError(f"{name} omits a required observation")


def replay(artifact, tools, work, expected, fetch, timeout):
    initial = writer.initial
    model = initial.check_boundaries.arm_model
    originals = sorted(set(writer.methods.ARTICLES) | set(writer.methods.SHARED) | set(writer.GATE_HELPERS)
                       | {file for file, _ in client_snow_prefix.ARTICLES})
    receipt = writer.primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources(work),
        machine=MACHINE, conditional={}, tables={}, values=(), shared_symbols=(),
        manifests=[*initial.LAYOUTS, writer.vectors.LAYOUT, LAYOUT], constants=constants,
        inputs=[Path(m.__file__) for m in (writer, client_snow_prefix, initial, writer.vectors, initial.client, writer.methods)]
               + [Path(__file__), Path(model.__file__), model.PATCH, model.LOCK, *(HERE / p for p in originals)],
        model=model,
    )
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    sys.exit(writer.integration.run_cli(replay, __doc__, writer.primitives.ROOT / "target/client-writer-seal", writer.initial.client.IMAGE))
