#!/usr/bin/env python3
"""Replay both SHA-256 calls in the selected ARM64 client handshake initializer."""
import hashlib
import struct
import sys
from pathlib import Path

import check_boundaries
import check_client_initial_vectors as client
import check_integration as integration
import check_primitives as primitives
import client_initial_sha_methods as methods

HERE = Path(__file__).resolve().parent
COMMON = ("bounded_memory.ml", "compress_frame.ml", "sha256_spec.ml", "compress_digest.ml", "compress_blocks.ml",
          "memcpy_value.ml", "sha256_stream_spec.ml")
LAYOUTS = [HERE / "client-initial-layout.json", HERE / "client-initial-sha-layout.json"]
MACHINE = ("CLIENT_INITIAL_HASH_RESET_CALL", "CLIENT_INITIAL_HASH_LEFT_CALL", "CLIENT_INITIAL_HASH_RIGHT_CALL",
           "CLIENT_INITIAL_HASH_RESULT_CALL", "CLIENT_INITIAL_HASH_RETURN", "CLIENT_SHA256_RESET_STREAM_STATE",
           "CLIENT_SHA256_INPUT_PENDING", "CLIENT_SHA256_RESULT_MESSAGE_ABI", "CANDIDATE_CLIENT_INITIAL_SHA_WORDS",
           "CLIENT_INITIAL_GENERATE_SOME", "CANDIDATE_CLIENT_INITIAL_TRANSCRIPT",
           "CLIENT_INITIAL_READY_GENERATE_CALL", "CLIENT_GENERATE_OSRNG_CALL", "CLIENT_GENERATE_SUCCESS",
           "CLIENT_GENERATE_FAILURE", "CANDIDATE_CLIENT_INITIAL_READY_OSRNG_CALL", "CANDIDATE_CLIENT_ENTROPY_TO_WRITER")


VALUES = ("CLIENT_INITIAL_EXAMPLE_LAYOUT", "CANDIDATE_CLIENT_INITIAL_ENTRY", "CANDIDATE_CLIENT_INITIAL_EXECUTION")


def constants(data, layout):
    locations = {"client_initiate": 0x384ee8, "client_write_handshake": 0x3849a4, "client_hash": 0x51372c,
                 "client_hash_reset": methods.CLIENT_RESET, "client_hash_input": methods.CLIENT_INPUT,
                 "client_hash_result": methods.CLIENT_RESULT, "compress": methods.CLIENT_COMPRESS,
                 "memcpy": methods.CLIENT_COPY, "memset": methods.CLIENT_ZERO,
                 "client_generate": 0x513ae8, "client_osrng": 0x513f08}
    if any(int(layout[name]["pc"], 0) != address for name, address in locations.items()):
        raise ValueError("client initializer code addresses differ from its proof")
    output = client.linked_constants(data, layout)
    rng = integration.native.elf._linked_data(data, 0x5f0c98, 8, 6, relro=True)
    if rng != struct.pack("<Q", locations["client_osrng"]):
        raise ValueError("incorrect client OsRng trait slot")
    output["rng_slot"] = {"address": "0x5f0c98", "bytes": 8,
                          "sha256": hashlib.sha256(rng).hexdigest(), "relro": True}
    iv = struct.pack("<8I", *integration.prepare_reset.IV)
    shifts = struct.pack("<4i", 0, -8, -16, -24)
    for name, address, target in (("iv", methods.CLIENT_IV, iv), ("output_shuffle", methods.CLIENT_SHUFFLE, shifts)):
        raw = integration.native.elf._linked_data(data, address, len(target), 4)
        if raw != target:
            raise ValueError(f"incorrect client SHA {name} at {address:#x}")
        output[name] = {"address": hex(address), "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
    return output


def validate(statements):
    words = " ".join(statements["CANDIDATE_CLIENT_INITIAL_SHA_WORDS"].split())
    endpoint = " ".join(statements["CANDIDATE_CLIENT_INITIAL_TRANSCRIPT"].split())
    if "read PC s = lr" not in words or "noise_handshake_public_hash prior peer" not in words:
        raise ValueError("the SHA adapter must return the SHA-256 of both original words")
    if endpoint.count("noise_handshake_public_hash") != 2 or "noise_nk_protocol_name" not in endpoint:
        raise ValueError("the initializer must install both SHA-256 mixes")
    if "word 3688868" not in endpoint or "word 880" not in endpoint:
        # Addresses may be folded by a proof rule only in initialized examples.
        raise ValueError("missing the original client writer PC or temporary digest retirement")
    if "eventually arm" not in " ".join(statements["CANDIDATE_CLIENT_INITIAL_EXECUTION"].split()):
        raise ValueError("missing concrete client execution witness")
    ready = " ".join(statements["CANDIDATE_CLIENT_INITIAL_READY_OSRNG_CALL"].split())
    for observation in ("read PC s = word 3690216", "read PC s = word 5324552", "word_subword meta (24,8) = word 2",
                        "read (memory :> bytes256 ms) s = word 0"):
        if observation not in ready:
            raise ValueError("missing client entropy request or ready-state tag")
    success = " ".join(statements["CANDIDATE_CLIENT_ENTROPY_TO_WRITER"].split())
    if success.count("ensures arm") != 1 or "read X0 s = word 255" not in success or "word 3688868" not in success:
        raise ValueError("missing successful entropy return to the actual writer")


def replay(artifact, tools, work, expected, fetch, timeout):
    shared = work / "client_sha_common.ml"
    relocated = work / "client_sha_methods.ml"
    methods.write_shared(shared)
    methods.write(relocated)
    originals = sorted(set(methods.ARTICLES) | set(methods.SHARED))
    model = check_boundaries.arm_model
    receipt = primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout,
        sources=(*COMMON, shared, relocated, "client_initial_sha_adapter.ml", "client_initial_sha_words.ml",
                 "noise_initial_protocol.ml", "noise_client_initial_calls.ml", "client_initial_sha_entry.ml",
                 "client_initial_sha_example.ml", "client_initial_sha_entropy.ml"),
        machine=MACHINE, conditional={}, tables={}, values=VALUES, shared_symbols=(), manifests=LAYOUTS, constants=constants,
        inputs=[Path(__file__), Path(client.__file__), Path(methods.__file__), Path(model.__file__), model.PATCH,
                model.LOCK, *(HERE / name for name in originals)], model=model)
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    sys.exit(integration.run_cli(replay, __doc__, primitives.ROOT / "target/client-initial-sha", client.IMAGE))
