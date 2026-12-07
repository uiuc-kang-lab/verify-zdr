#!/usr/bin/env python3
"""Replay the linked Edwards scalar multiplier's table, digit and group-call interfaces."""
import hashlib
from pathlib import Path
import struct
import sys

import check_edwards_table as table

edwards = table.edwards
primitives = table.primitives
model = table.model
SOURCES = table.SOURCES + (
    "edwards_scalar_table_domain.ml", "edwards_scalar_built_table.ml", "edwards_scalar_digit_value.ml",
    "edwards_scalar_horner.ml", "edwards_scalar_windows.ml", "edwards_scalar_window_frame.ml",
    "edwards_scalar_native_windows.ml", "edwards_scalar_select_call.ml", "edwards_scalar_digit_control.ml",
    "edwards_scalar_double_calls.ml", "edwards_scalar_projective_copy.ml", "edwards_scalar_projective_calls.ml",
    "edwards_scalar_lower_select.ml", "edwards_scalar_return.ml", "edwards_scalar_output_products.ml",
    "edwards_scalar_output_return.ml", "edwards_scalar_top_digit.ml", "edwards_scalar_inner_products.ml",
    "edwards_scalar_doublings.ml", "edwards_scalar_double_return.ml", "edwards_scalar_lower_fields.ml",
    "edwards_scalar_signed_lookup.ml", "edwards_scalar_first_lookup.ml", "edwards_scalar_lower_lookup.ml",
    "edwards_scalar_lookup_fields.ml", "edwards_scalar_add_return.ml", "edwards_scalar_first_added.ml",
    "edwards_scalar_lower_added.ml", "edwards_fixed_generator.ml", "edwards_fixed_layout.ml",
    "edwards_fixed_base_return.ml", "edwards_scalar_rounds.ml", "edwards_scalar_first_selected.ml", "edwards_scalar_signed_value.ml",
    "edwards_scalar_projective_rounds.ml", "edwards_scalar_initial_sum.ml",
)
# The live fixed-base call uses the register and pre/post builders checked
# by the scalar-ladder entry article. Its native images are already bound.
SOURCES += (
    "dalek_ladder_bits.ml", "dalek_ladder_iteration.ml",
    "dalek_ladder_init.ml", "dalek_ladder_step.ml", "dalek_ladder_first.ml", "dalek_ladder_entry.ml",
    "edwards_scalar_add_context.ml", "edwards_scalar_initial_live.ml", "edwards_scalar_double_step.ml",
    "edwards_scalar_double_lane.ml", "edwards_scalar_four_doubles.ml", "edwards_scalar_loop_domain.ml",
    "edwards_scalar_round_products.ml", "edwards_scalar_round_doubles.ml", "edwards_scalar_round_add.ml",
    "edwards_scalar_round_body.ml", "edwards_scalar_window_iteration.ml", "edwards_scalar_round_branch.ml",
    "edwards_scalar_native_loop.ml", "edwards_scalar_digit_array.ml", "edwards_scalar_first_seeded.ml",
    "edwards_scalar_loop_enter.ml", "edwards_scalar_loop_ready.ml", "edwards_scalar_return_domain.ml", "edwards_scalar_loop_return.ml",
    "edwards_fixed_scalar_live.ml", "edwards_fixed_scalar_images.ml", "edwards_fixed_scalar_prefix.ml",
    "edwards_scalar_signed_formula.ml", "edwards_scalar_coefficient.ml", "edwards_scalar_all_rounds.ml", "edwards_scalar_complete.ml",
    "edwards_fixed_loop_layout.ml", "edwards_fixed_extended.ml", "edwards_fixed_projection_domain.ml",
    "edwards_fixed_extended_domain.ml", "edwards_fixed_complete.ml",
)
MACHINE = (
    "CANDIDATE_EDWARDS_SCALAR_BUILT_TABLE", "CANDIDATE_EDWARDS_SCALAR_WINDOWS",
    "CANDIDATE_EDWARDS_SCALAR_NATIVE_WINDOWS", "CANDIDATE_EDWARDS_SCALAR_FIRST_SELECT_CALL",
    "CANDIDATE_EDWARDS_SCALAR_FIRST_ADD_DISPATCH", "CANDIDATE_EDWARDS_SCALAR_DIGIT_ADD_DISPATCH",
    "CANDIDATE_EDWARDS_SCALAR_DIGIT_BRANCH", "CANDIDATE_EDWARDS_SCALAR_FOUR_DOUBLE_CALLS",
    "CANDIDATE_EDWARDS_SCALAR_PROJECTIVE_DOUBLE_CALL", "CANDIDATE_EDWARDS_SCALAR_PROJECTIVE_X",
    "CANDIDATE_EDWARDS_SCALAR_PROJECTIVE_Y", "CANDIDATE_EDWARDS_SCALAR_PROJECTIVE_Z",
    "CANDIDATE_EDWARDS_SCALAR_EXTENDED_T", "CANDIDATE_EDWARDS_SCALAR_LOOP_START",
    "CANDIDATE_EDWARDS_SCALAR_LOWER_SELECT_CALL", "CANDIDATE_EDWARDS_SCALAR_OUTPUT_PRODUCTS",
    "CANDIDATE_EDWARDS_SCALAR_RET", "CANDIDATE_EDWARDS_SCALAR_OUTPUT_RETURN",
    "CANDIDATE_EDWARDS_SCALAR_PROJECTIVE_PRODUCTS", "CANDIDATE_EDWARDS_SCALAR_EXTENDED_PRODUCTS",
    "CANDIDATE_EDWARDS_SCALAR_DOUBLE_RETURN", "CANDIDATE_EDWARDS_SCALAR_LOWER_SELECT_FIELDS",
    "CANDIDATE_EDWARDS_SCALAR_SIGNED_LOOKUP", "CANDIDATE_EDWARDS_SCALAR_FIRST_LOOKUP",
    "CANDIDATE_EDWARDS_SCALAR_LOWER_LOOKUP", "CANDIDATE_EDWARDS_SCALAR_FIRST_ADD_RETURN",
    "CANDIDATE_EDWARDS_SCALAR_DIGIT_ADD_RETURN", "CANDIDATE_EDWARDS_SCALAR_FIRST_ADDED",
    "CANDIDATE_EDWARDS_SCALAR_LOWER_ADDED", "CANDIDATE_FIXED_BASE_PROJECTED_RETURN",
    "CANDIDATE_FIXED_BASE_PROJECTED_WORD", "CANDIDATE_EDWARDS_SCALAR_FIRST_SELECTED", "CANDIDATE_EDWARDS_SCALAR_INITIAL_SUM",
)
VALUES = (
    "EDWARDS_SIGNED_BYTE_SELECTOR", "EDWARDS_SCALAR_HORNER_INVARIANT", "EDWARDS_SCALAR_HORNER_VALUE",
    "EDWARDS_SCALAR_TOP_DIGIT", "EDWARDS_SCALAR_TOP_IN_MEMORY", "EDWARDS_SCALAR_WINDOW_DOUBLINGS",
    "EDWARDS_SCALAR_LOOKUP_FIELDS", "EDWARDS_SCALAR_LOOKUP_RANGE", "EDWARDS_FIXED_EXTENDED_POINT",
    "EDWARDS_SCALAR_ADDEND_RANGE", "EDWARDS_SCALAR_ROUND_RANGE", "EDWARDS_SCALAR_ROUNDS_RANGE",
    "EDWARDS_SCALAR_PROJECTIVE_WINDOWS", "EDWARDS_SCALAR_ADDEND_COORDS", "EDWARDS_SCALAR_WORD_COORDINATES", "EDWARDS_SCALAR_LOOKUP_IMAGE_STABLE", "EDWARDS_FIXED_GENERATOR", "EDWARDS_FIXED_SCALAR_LAYOUT", "EDWARDS_FIXED_PROJECTION_LAYOUT",
    "EDWARDS_SCALAR_WINDOWS_KEEP", "EDWARDS_SCALAR_TABLE_LIVE_STABLE", "EDWARDS_SCALAR_TABLE_PROLOGUE_DATA", "EDWARDS_SCALAR_PRODUCT_CODE_STABLE",
)

MACHINE += (
    "CANDIDATE_EDWARDS_SCALAR_ALL_ROUNDS", "CANDIDATE_EDWARDS_SCALAR_COMPLETE",
    "CANDIDATE_FIXED_BASE_EXTENDED", "CANDIDATE_FIXED_BASE_EXTENDED_KEPT", "CANDIDATE_FIXED_BASE_COMPLETE",
    "CANDIDATE_EDWARDS_SCALAR_FIRST_LOOKUP_LIVE", "CANDIDATE_EDWARDS_SCALAR_FIRST_ADD_LIVE",
    "CANDIDATE_EDWARDS_SCALAR_LOWER_ADD_LIVE", "CANDIDATE_EDWARDS_SCALAR_FIRST_ADDED_LIVE",
    "CANDIDATE_EDWARDS_SCALAR_LOWER_ADDED_LIVE", "CANDIDATE_EDWARDS_SCALAR_INITIAL_SUM_LIVE",
    "CANDIDATE_EDWARDS_SCALAR_DOUBLE_STEP", "CANDIDATE_EDWARDS_SCALAR_DOUBLE_LANE",
    "CANDIDATE_EDWARDS_SCALAR_FOUR_DOUBLES", "CANDIDATE_EDWARDS_SCALAR_ROUND_PRODUCTS",
    "CANDIDATE_EDWARDS_SCALAR_ROUND_DOUBLES", "CANDIDATE_EDWARDS_SCALAR_ROUND_ADD",
    "CANDIDATE_EDWARDS_SCALAR_ROUND_BODY", "CANDIDATE_EDWARDS_SCALAR_COUNTED_EXIT",
    "CANDIDATE_EDWARDS_SCALAR_LOWER_63", "CANDIDATE_EDWARDS_SCALAR_FIRST_SEEDED",
    "CANDIDATE_EDWARDS_SCALAR_LOOP_ENTER", "CANDIDATE_EDWARDS_SCALAR_LOOP_READY", "CANDIDATE_EDWARDS_SCALAR_LOOP_RETURN",
    "CANDIDATE_FIXED_BASE_SCALAR_LIVE", "CANDIDATE_FIXED_BASE_INITIAL_SUM",
)
VALUES += (
    "EDWARDS_FIXED_LOOP_LAYOUT", "EDWARDS_FIXED_DOUBLE_IMAGES_STABLE", "EDWARDS_FIXED_WRAPPER_PROJECTION_CODE",
    "EDWARDS_FIXED_SCALAR_PROJECTION_KEPT", "EDWARDS_FIXED_RESULT_FIELDS_OK",
    "EDWARDS_SIGNED_NIELS_ADD", "EDWARDS_SCALAR_ZERO_NIELS", "EDWARDS_DIGIT_COORDINATE_ADD",
    "EDWARDS_DIGIT_TOP_INTEGER", "EDWARDS_SCALAR_COEFFICIENT_INVARIANT", "EDWARDS_SCALAR_SIGNED_COEFFICIENT",
    "EDWARDS_SCALAR_DOUBLE_CONTEXT", "EDWARDS_SCALAR_LOOP_DATA_STABLE",
    "EDWARDS_SCALAR_RESIDENT_DATA_STABLE", "EDWARDS_SCALAR_GROUP_CONTEXT",
    "EDWARDS_SCALAR_BRANCH_INDEX",
    "EDWARDS_SCALAR_NATIVE_ITERATIONS", "EDWARDS_SCALAR_COMPLETED_MEMORY",
    "EDWARDS_SCALAR_DIGIT_ARRAY_MEMORY", "EDWARDS_SCALAR_DIGIT_ARRAY_RANGE",
    "EDWARDS_SCALAR_RESIDENT_LOOP", "EDWARDS_SCALAR_RESIDENT_MEMORY",
    "EDWARDS_SCALAR_PREFIX_DOUBLE_CODE", "EDWARDS_SCALAR_RETURN_DATA_STABLE",
    "EDWARDS_FIXED_SCALAR_IMAGES_STABLE", "EDWARDS_FIXED_CLAMP_LT",
)


def linked_constants(data, layout):
    identity = layout["edwards_scalar_mul"]["identity_vectors"]
    address = int(identity["address"], 16)
    blob = primitives.native.elf._linked_data(data, address, identity["bytes"], 4)
    if (len(blob) != 32 or hashlib.sha256(blob).hexdigest() != identity["sha256"]
            or list(struct.unpack("<4Q", blob)) != identity["little_endian_u64"]):
        raise ValueError(f"wrong linked scalar multiplier identity at {address:#x}")
    return {**table.linked_constants(data, layout), "scalar_accumulator_identity": identity}


def replay(artifact, tools, work, expected, fetch, timeout):
    return primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=SOURCES, machine=MACHINE,
        conditional=(), tables={}, values=VALUES, shared_symbols=("dalek_mul", "dalek_clamp", "memcpy"),
        manifests=[primitives.LAYOUT, edwards.LAYOUT], constants=linked_constants,
        inputs=[Path(__file__), Path(table.__file__), Path(table.selector.__file__), Path(table.selector.group.__file__),
                Path(edwards.__file__), Path(model.__file__), model.PATCH, model.LOCK], model=model,
    )


if __name__ == "__main__":
    sys.exit(primitives.integration.run_cli(replay, __doc__, edwards.ROOT / "target/static-edwards-scalar-proofs"))
