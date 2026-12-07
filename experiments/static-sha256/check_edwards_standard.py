#!/usr/bin/env python3
"""Replay the actual fixed-base return and its equivalence to standard RFC 7748."""
from pathlib import Path
import sys

import check_edwards_scalar as scalar


SOURCES = scalar.SOURCES + (
    "edwards_fixed_complete_saved.ml", "edwards_fixed_callable.ml", "edwards_fixed_bytes.ml", "edwards_fixed_clamp_value.ml",
    "edwards_standard_imports.ml", "edwards_standard_formulas.ml", "edwards_standard_sign.ml",
    "edwards_standard_windows.ml", "edwards_standard_projection.ml", "edwards_standard_encoding.ml",
    "edwards_standard_action.ml", "edwards_standard_return.ml",
)
MACHINE = ("CANDIDATE_FIXED_BASE_COMPLETE", "CANDIDATE_FIXED_BASE_COMPLETE_SAVED",
           "CANDIDATE_FIXED_BASE_CALLABLE", "CANDIDATE_FIXED_BASE_CALLABLE_BYTES", "CANDIDATE_FIXED_BASE_RFC7748")
VALUES = (
    "EDWARDS_FIXED_CLAMP_VALUE", "EDWARDS_FIXED_WORD_BYTES", "EDWARDS_NATIVE_PARAMETERS", "EDWARDS_NATIVE_GROUP_PARAMETERS",
    "EDWARDS_NATIVE_EXPROJADD4", "EDWARDS_NATIVE_PREXPROJDOUBLE", "EDWARDS_NATIVE_GROUP_ADD",
    "EDWARDS_NATIVE_GROUP_DOUBLE", "EDWARDS_NATIVE_GROUP_NEG", "EDWARDS_NATIVE_GROUP_ID",
    "EDWARDS_STANDARD_TABLE_MULTIPLE", "EDWARDS_STANDARD_DIGIT_INTEGER", "EDWARDS_STANDARD_DIGIT_ADD",
    "EDWARDS_STANDARD_DOUBLE", "EDWARDS_STANDARD_DOUBLES", "EDWARDS_STANDARD_WINDOWS",
    "EDWARDS_STANDARD_AFFINE_XMAP", "EDWARDS_STANDARD_DIV_SCALE", "EDWARDS_STANDARD_AFFINE_SCALE",
    "EDWARDS_STANDARD_PROJECTIVE_XMAP", "EDWARDS_STANDARD_ENCODED_RATIO", "EDWARDS_STANDARD_GENERATOR",
    "EDWARDS_STANDARD_FIXED_ACTION", "EDWARDS_STANDARD_POWER_XMAP", "EDWARDS_STANDARD_FIELDS_XMAP",
    "EDWARDS_STANDARD_FIXED_RFC7748",
)


def replay(artifact, tools, work, expected, fetch, timeout):
    return scalar.primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=SOURCES, machine=MACHINE,
        conditional=(), tables={}, values=VALUES, shared_symbols=("dalek_mul", "dalek_clamp", "memcpy"),
        manifests=[scalar.primitives.LAYOUT, scalar.edwards.LAYOUT], constants=scalar.linked_constants,
        inputs=[Path(__file__), Path(scalar.__file__), Path(scalar.table.__file__),
                Path(scalar.table.selector.__file__), Path(scalar.table.selector.group.__file__),
                Path(scalar.edwards.__file__), Path(scalar.model.__file__), scalar.model.PATCH, scalar.model.LOCK],
        model=scalar.model,
    )


if __name__ == "__main__":
    sys.exit(scalar.primitives.integration.run_cli(
        replay, __doc__, scalar.edwards.ROOT / "target/static-edwards-standard-proofs"))
