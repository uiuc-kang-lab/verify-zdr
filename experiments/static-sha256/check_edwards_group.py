#!/usr/bin/env python3
"""Replay linked Edwards addition, doubling and signed-digit range proofs."""
from pathlib import Path
import sys

import check_edwards as edwards

primitives = edwards.primitives
model = edwards.arm_model
SOURCES = edwards.SOURCES + (
    "edwards_add.ml", "edwards_add_result.ml", "edwards_add_native.ml",
    "edwards_add_math.ml", "edwards_add_projective.ml", "edwards_group_value.ml",
    "edwards_add_value.ml", "edwards_double.ml", "edwards_double_result.ml",
    "edwards_double_native.ml", "edwards_double_math.ml", "edwards_double_projective.ml",
    "edwards_double_value.ml", "edwards_digit_bounds.ml",
)
MACHINE = (
    "CANDIDATE_EDWARDS_ADD_INPUTS", "CANDIDATE_EDWARDS_ADD_RESULT", "CANDIDATE_EDWARDS_ADD_ABI",
    "CANDIDATE_EDWARDS_DOUBLE_ENTRY", "CANDIDATE_EDWARDS_DOUBLE_SUM_CALL",
    "CANDIDATE_EDWARDS_DOUBLE_RESULT", "CANDIDATE_EDWARDS_DOUBLE_ABI",
    "CANDIDATE_EDWARDS_SIGNED_DIGIT_BOUNDS",
)
VALUES = (
    "EDWARDS_COMPLETED_ADD_RESIDUES", "EDWARDS_COMPLETED_ADD_RANGES",
    "EDWARDS_PROJECTIVE_NIELS_ADD", "EDWARDS_COMPLETED_DOUBLE_RESIDUES",
    "EDWARDS_COMPLETED_DOUBLE_RANGES", "EDWARDS_PROJECTIVE_DOUBLE",
)


def replay(artifact, tools, work, expected, fetch, timeout):
    return primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=SOURCES, machine=MACHINE,
        conditional=(), tables={}, values=VALUES, shared_symbols=("dalek_mul", "dalek_clamp"),
        manifests=[primitives.LAYOUT, edwards.LAYOUT], constants=edwards.linked_constants,
        inputs=[Path(__file__), Path(edwards.__file__), Path(model.__file__), model.PATCH, model.LOCK],
        model=model,
    )


if __name__ == "__main__":
    sys.exit(primitives.integration.run_cli(replay, __doc__, edwards.ROOT / "target/static-edwards-group-proofs"))
