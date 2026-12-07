#!/usr/bin/env python3
"""Replay native Dalek table construction and its linked 1280-byte output copy."""
import hashlib
from pathlib import Path
import struct
import sys

import check_edwards_selector as selector

edwards = selector.edwards
primitives = selector.primitives
model = selector.model
# The group suite supplies the completed-point representation and the lemma
# splitting vector stores. Include each selector prerequisite once.
SOURCES = tuple(dict.fromkeys((*selector.group.SOURCES, *selector.SOURCES))) + (
    "edwards_table_copy1280.ml", "edwards_table_copy_block.ml", "edwards_table_copy_domain.ml",
    "edwards_table_copy_loop.ml", "edwards_table_copy_native.ml", "edwards_table_copy_value.ml",
    "edwards_table_setup.ml", "edwards_table_constant.ml", "edwards_table_math.ml", "edwards_table_first.ml",
    "edwards_table_fill.ml", "edwards_table_initial.ml", "edwards_table_return.ml", "edwards_table_output.ml", "edwards_table_storage.ml",
    "edwards_table_products.ml", "edwards_table_advance.ml", "edwards_table_convert.ml",
    "edwards_table_convert_product.ml", "edwards_table_insert.ml", "edwards_table_domain.ml",
    "edwards_table_live.ml", "edwards_table_add_call.ml", "edwards_table_build_row.ml",
    "edwards_table_iteration.ml", "edwards_table_recurrence.ml", "edwards_table_multiples.ml", "edwards_table_flat.ml",
    "edwards_table_loop_frame.ml", "edwards_table_step.ml", "edwards_table_seven.ml", "edwards_table_final_rows.ml",
    "edwards_table_selector_bounds.ml", "edwards_table_native.ml", "edwards_table_value.ml", "edwards_scalar_table_call.ml",
)
MACHINE = (
    "CANDIDATE_EDWARDS_COPY1280_BLOCK", "CANDIDATE_EDWARDS_COPY1280_EIGHTEEN",
    "CANDIDATE_EDWARDS_COPY1280_NATIVE", "CANDIDATE_EDWARDS_COPY1280_ROWS",
    "CANDIDATE_EDWARDS_TABLE_INPUT", "CANDIDATE_EDWARDS_TABLE_FIRST_NIELS",
    "CANDIDATE_EDWARDS_TABLE_FILL", "CANDIDATE_EDWARDS_TABLE_INITIAL", "CANDIDATE_EDWARDS_TABLE_COPY_CALL",
    "CANDIDATE_EDWARDS_TABLE_RET", "CANDIDATE_EDWARDS_TABLE_OUTPUT", "CANDIDATE_EDWARDS_TABLE_ADD_CALL",
    "CANDIDATE_EDWARDS_TABLE_EXTEND", "CANDIDATE_EDWARDS_TABLE_ADVANCE", "CANDIDATE_EDWARDS_TABLE_CONVERT_CALL",
    "CANDIDATE_EDWARDS_TABLE_CONVERT", "CANDIDATE_EDWARDS_TABLE_INSERT",
    "CANDIDATE_EDWARDS_TABLE_INITIAL_LIVE", "CANDIDATE_EDWARDS_TABLE_ADDED", "CANDIDATE_EDWARDS_TABLE_BUILD_ROW",
    "CANDIDATE_EDWARDS_TABLE_ITERATION", "CANDIDATE_EDWARDS_TABLE_STEP", "CANDIDATE_EDWARDS_TABLE_SEVEN",
    "CANDIDATE_EDWARDS_TABLE_NATIVE", "CANDIDATE_EDWARDS_TABLE_VALUE", "CANDIDATE_EDWARDS_TABLE_ABI",
    "CANDIDATE_EDWARDS_SCALAR_TABLE_CALL",
)
VALUES = (
    "EDWARDS_COPIED_TABLE", "EDWARDS_NIELS_TWOD", "EDWARDS_NIELS_RESIDUES", "EDWARDS_TABLE_PARAMETER",
    "EDWARDS_TABLE_NIELS_FORMULA", "EDWARDS_TABLE_NIELS_RANGES", "EDWARDS_TABLE_EXTENDED_VALUE",
    "EDWARDS_TABLE_EXTENDED_RANGES", "EDWARDS_NATIVE_TABLE_FIELDS", "EDWARDS_INITIALIZED_TABLE_ROWS",
    "EDWARDS_TABLE_DOMAIN_STABLE", "EDWARDS_TABLE_ROWS_OK", "EDWARDS_TABLE_MULTIPLES", "EDWARDS_TABLE_MULTIPLE_STEP",
    "EDWARDS_TABLE_PREFIX_STABLE", "EDWARDS_TABLE_FINAL_ROWS", "EDWARDS_TABLE_SELECTOR_BOUND",
)


def linked_constants(data, layout):
    coeff = layout["edwards_table"]["twice_edwards_d"]
    address = int(coeff["address"], 16)
    blob = primitives.native.elf._linked_data(data, address, coeff["bytes"], 4)
    if (len(blob) != 40 or hashlib.sha256(blob).hexdigest() != coeff["sha256"]
            or list(struct.unpack("<5Q", blob)) != coeff["little_endian_u64"]):
        raise ValueError(f"wrong linked Edwards 2d at {address:#x}")
    return {**selector.linked_constants(data, layout), "edwards_twice_d": coeff}


def replay(artifact, tools, work, expected, fetch, timeout):
    return primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=SOURCES, machine=MACHINE,
        conditional=(), tables={}, values=VALUES, shared_symbols=("dalek_mul", "dalek_clamp", "memcpy"),
        manifests=[primitives.LAYOUT, edwards.LAYOUT], constants=linked_constants,
        inputs=[Path(__file__), Path(selector.__file__), Path(selector.group.__file__), Path(edwards.__file__),
                Path(model.__file__), model.PATCH, model.LOCK], model=model,
    )


if __name__ == "__main__":
    sys.exit(primitives.integration.run_cli(replay, __doc__, edwards.ROOT / "target/static-edwards-table-proofs"))
