#!/usr/bin/env python3
"""Check the original Noise reader and writer together with their concrete Edwards provider."""
import json
from pathlib import Path
import sys

import check_edwards_provider as provider
import check_reader_public as reader


writer = provider.writer
scalar = provider.scalar
primitives = provider.primitives
SOURCES = tuple(dict.fromkeys((
    *provider.FIXED_BASE_SOURCES, *writer.SOURCES, *reader.SOURCES, "noise_handshake_verified.ml",
)))
RETURNS = ("CANDIDATE_NOISE_WRITER_VERIFIED_RETURN", "CANDIDATE_NOISE_READER_VERIFIED_RETURN")
EXECUTIONS = ("CANDIDATE_NOISE_WRITER_VERIFIED_EXECUTION", "CANDIDATE_NOISE_READER_VERIFIED_EXECUTION")


def validate_endpoints(statements):
    for name in RETURNS + EXECUTIONS:
        statement = " ".join(statements[name].split())
        expected = (1, 0) if name in RETURNS else (0, 1)
        if (statement.count("ensures arm"), statement.count("eventually arm")) != expected:
            raise ValueError(f"{name} must expose its original execution without a callee premise")
        required = ["if x25519_rfc7748_value raw ", "noise_hkdf_sha256", "snow_handshake_tag",
                    "noise_handshake_transcript_hash", "noise_handshake_wire"]
        if name in EXECUTIONS:
            required.append("exists ")
        if "READER" in name:
            required.append("else if snow_handshake_tag")
        if not all(term in statement for term in required):
            raise ValueError(f"{name} must retain its wire, zero-contribution branch and authenticated state")


def replay(artifact, tools, work, expected, fetch, timeout, *,
           additional_sources=(), additional_machine=(), additional_values=(), additional_inputs=()):
    writer.fixed_images(artifact.read_bytes(), work)
    model = writer.boundaries.arm_model
    receipt = primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout,
        sources=(*SOURCES, *additional_sources),
        machine=(*provider.FIXED_BASE_MACHINE, *RETURNS, "CANDIDATE_NOISE_READER_WRONG_LENGTH", *additional_machine),
        conditional=(), tables={}, values=(*provider.FIXED_BASE_VALUES, *EXECUTIONS,
            "CANDIDATE_NOISE_WRITER_COMPLETE_ENTRY", "CANDIDATE_NOISE_READER_COMPLETE_ENTRY", *additional_values),
        shared_symbols=json.loads(writer.integration.LAYOUT.read_text()),
        manifests=[primitives.LAYOUT, writer.boundaries.DH_LAYOUT, writer.public.LAYOUT, scalar.edwards.LAYOUT],
        constants=provider.linked_constants,
        inputs=[Path(__file__), Path(reader.__file__), Path(provider.__file__), Path(provider.standard.__file__),
                Path(scalar.__file__), Path(scalar.table.__file__), Path(scalar.table.selector.__file__),
                Path(scalar.table.selector.group.__file__), Path(scalar.edwards.__file__), Path(writer.__file__),
                Path(writer.public.__file__), Path(writer.handshake.__file__), Path(writer.boundaries.__file__),
                Path(model.__file__), model.PATCH, model.LOCK, *additional_inputs],
        model=model, include_sha=True,
    )
    validate_endpoints(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    sys.exit(writer.integration.run_cli(
        replay, __doc__, primitives.ROOT / "target/native-handshake-verified"))
