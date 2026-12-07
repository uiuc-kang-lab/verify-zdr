#!/usr/bin/env python3
"""Check the native Edwards result against the exact Noise fixed-base rule."""
import json
from pathlib import Path
import sys

import check_edwards_standard as standard
import check_writer_public as writer


scalar = standard.scalar
primitives = writer.primitives
rule_index = writer.SOURCES.index("noise_writer_fixed_base_rule.ml")
application_sources = [
    *writer.integration.SOURCES, *primitives.SOURCES, *writer.boundaries.NEW_SOURCES,
    *writer.handshake.SOURCES, *writer.SOURCES[:rule_index + 1],
]
application_sources.remove(writer.boundaries.GAP_SOURCE)
sampling = "../../proof/public-key-sampling/"
FIXED_BASE_SOURCES = tuple(dict.fromkeys((
    *application_sources, *standard.SOURCES,
    *(sampling + name for name in (
        "rfc7748_quotient.ml", "rfc7748_quotient_bytes.ml", "rfc7748_ladder_step.ml",
        "rfc7748_ladder_prefix.ml", "rfc7748_ladder_result.ml",
    )),
    "edwards_provider_geometry.ml", "edwards_provider_images.ml",
    "edwards_provider_return.ml", "edwards_provider_handshake.ml",
)))
SOURCES = FIXED_BASE_SOURCES + (
    "edwards_provider_initial.ml", "edwards_provider_collisions.ml",
    sampling + "rfc7748_collision_count.ml", sampling + "rfc7748_ladder_count.ml",
    "edwards_public_observation.ml", "edwards_public_return.ml", "edwards_public_probability.ml",
)
FIXED_BASE_MACHINE = ("CANDIDATE_FIXED_BASE_RFC7748", "CANDIDATE_EDWARDS_PROVIDER_RETURN",
                      "CANDIDATE_NOISE_WRITER_FIXED_BASE_RULE")
MACHINE = FIXED_BASE_MACHINE + (
    "CANDIDATE_EDWARDS_PROVIDER_PUBLIC_BYTES", "CANDIDATE_EDWARDS_PROVIDER_COLLISION_CLASS",
)
FIXED_BASE_VALUES = (
    "NOISE_FIXED_MEMCPY_LOADED", "EDWARDS_PROVIDER_LONG_COPY_SEPARATED",
    "EDWARDS_PROVIDER_LAYOUT", "EDWARDS_PROVIDER_IMAGES", "EDWARDS_STANDARD_FIXED_RFC7748",
    "DALEK_RFC7748_FIXED_BASE_INTEROP", "DALEK_FIXED_BASE_NONZERO",
    "DALEK_FIXED_BASE_ENCODED_REMAINDERS",
)
VALUES = FIXED_BASE_VALUES + (
    "CANDIDATE_EDWARDS_PROVIDER_ENTRY_EXISTS",
    "CANDIDATE_EDWARDS_TWO_PUBLIC_EXECUTIONS", "EDWARDS_PUBLIC_OBSERVER_HALTS",
    "EDWARDS_PUBLIC_TERMINAL_RETURNS", "EDWARDS_OBSERVED_STACK", "CANDIDATE_EDWARDS_OBSERVED_ENTRY",
    "CANDIDATE_EDWARDS_OBSERVED_RETURNS", "CANDIDATE_EDWARDS_PUBLIC_OUTPUT_EXACT",
    "CANDIDATE_EDWARDS_NATIVE_COLLISION_EVENT", "CANDIDATE_EDWARDS_NATIVE_COLLISION_COUNT",
    "CANDIDATE_EDWARDS_NATIVE_COLLISION_PROBABILITY",
)


def linked_constants(data, layout):
    return {**writer.linked_constants(data, layout), **scalar.linked_constants(data, layout)}


def replay(artifact, tools, work, expected, fetch, timeout):
    writer.fixed_images(artifact.read_bytes(), work)
    model = writer.boundaries.arm_model
    receipt = primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=SOURCES, machine=MACHINE,
        conditional=(), tables={"CANDIDATE_EDWARDS_PROVIDER_TWO_PUBLIC_OUTPUTS": 2}, values=VALUES,
        shared_symbols=json.loads(writer.integration.LAYOUT.read_text()),
        manifests=[primitives.LAYOUT, writer.boundaries.DH_LAYOUT, writer.public.LAYOUT, scalar.edwards.LAYOUT],
        constants=linked_constants,
        inputs=[Path(__file__), Path(standard.__file__), Path(scalar.__file__), Path(scalar.table.__file__),
                Path(scalar.table.selector.__file__), Path(scalar.table.selector.group.__file__),
                Path(scalar.edwards.__file__), Path(writer.__file__), Path(writer.public.__file__),
                Path(writer.handshake.__file__), Path(writer.boundaries.__file__), Path(model.__file__),
                model.PATCH, model.LOCK],
        model=model, include_sha=True,
    )
    initialized = " ".join(receipt["theorems"]["CANDIDATE_EDWARDS_TWO_PUBLIC_EXECUTIONS"].split())
    if initialized.count("eventually arm") != 2:
        raise ValueError("the initialized comparison must contain both native executions")
    return receipt


if __name__ == "__main__":
    sys.exit(writer.integration.run_cli(
        replay, __doc__, scalar.edwards.ROOT / "target/static-edwards-provider-proofs"))
