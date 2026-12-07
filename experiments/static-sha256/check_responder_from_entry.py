#!/usr/bin/env python3
"""Replay both original responder constructor branches with the native Edwards and SHA providers."""
import json
from pathlib import Path
import sys

import check_handshake_initial as initial
import check_handshake_verified as endpoints

writer = endpoints.writer
provider = endpoints.provider
primitives = endpoints.primitives
SOURCES = tuple(dict.fromkeys((*endpoints.SOURCES, *initial.SERVER_SOURCES, "noise_public_fixed_adapter.ml",
                              "noise_responder_stack_adapter.ml", "noise_responder_public_state.ml",
                              "noise_responder_original.ml", "noise_responder_absent.ml",
                              "noise_responder_entry_example.ml", "noise_responder_verified.ml")))
MACHINE = ("CANDIDATE_RESPONDER_VERIFIED_INITIAL_STATE", "CANDIDATE_RESPONDER_PRIMITIVES_ABSENT")
CONDITIONAL = ("CANDIDATE_PUBLIC_ADAPTER_FROM_FIXED_BASE_RULE", "CANDIDATE_RESPONDER_PUBLIC_TO_INITIAL_STATE",
               "CANDIDATE_RESPONDER_ORIGINAL_FROM_FIXED_BASE_RULE")
VALUES = ("CANDIDATE_RESPONDER_ORIGINAL_LAYOUT", "CANDIDATE_RESPONDER_ORIGINAL_ENTRY",
          "CANDIDATE_RESPONDER_ORIGINAL_EXECUTION", "CANDIDATE_RESPONDER_VERIFIED_EXECUTION")


def linked_constants(data, layout):
    return {**provider.linked_constants(data, layout), **initial.server_constants(data, layout)}


def validate(theorems):
    for name in (MACHINE[0], VALUES[-1]):
        text = " ".join(theorems[name].split())
        operations = (text.count("ensures arm"), text.count("eventually arm"))
        expected = (1, 0) if name == MACHINE[0] else (0, 1)
        if operations != expected or (name == VALUES[-1] and "exists " not in text):
            raise ValueError(f"{name} must expose one original constructor execution")
        for term in ("noise_nk_protocol_name", "noise_handshake_public_hash",
                     "x25519_rfc7748_value raw (word 9)", "read PC", "word 1"):
            if term not in text:
                raise ValueError(f"{name} misses {term}")
    if any(theorems[name].count("ensures arm") != 2 for name in CONDITIONAL):
        raise ValueError("early constructor lemmas must retain exactly one physical provider")


def replay(artifact, tools, work, expected, fetch, timeout):
    writer.fixed_images(artifact.read_bytes(), work)
    model = writer.boundaries.arm_model
    receipt = primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=SOURCES, machine=MACHINE, conditional=CONDITIONAL,
        tables={}, values=VALUES, shared_symbols=json.loads(writer.integration.LAYOUT.read_text()),
        manifests=[primitives.LAYOUT, writer.boundaries.DH_LAYOUT, writer.public.LAYOUT,
                   endpoints.scalar.edwards.LAYOUT, initial.SERVER_LAYOUT], constants=linked_constants,
        inputs=[Path(__file__), Path(initial.__file__), Path(initial.client.__file__), Path(initial.responder.__file__),
                Path(endpoints.__file__), Path(endpoints.reader.__file__), Path(provider.__file__),
                Path(provider.standard.__file__), Path(endpoints.scalar.__file__), Path(endpoints.scalar.table.__file__),
                Path(endpoints.scalar.table.selector.__file__), Path(endpoints.scalar.table.selector.group.__file__),
                Path(endpoints.scalar.edwards.__file__), Path(writer.__file__), Path(writer.public.__file__),
                Path(writer.handshake.__file__), Path(writer.boundaries.__file__), Path(model.__file__), model.PATCH,
                model.LOCK], model=model, include_sha=True)
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    sys.exit(writer.integration.run_cli(replay, __doc__, primitives.ROOT / "target/native-responder-from-entry"))
