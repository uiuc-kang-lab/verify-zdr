#!/usr/bin/env python3
"""Replay the candidate Edwards-to-Montgomery and fixed-base wrapper proofs."""
import hashlib
import json
from pathlib import Path
import struct
import sys

import arm_model
import check_primitives as primitives

HERE, ROOT = primitives.HERE, primitives.ROOT
LAYOUT = HERE / "edwards-layout.json"
SOURCES = (
    "edwards_radix16.ml", "dalek_peer.ml", "dalek_scalar.ml", "dalek_field.ml", "dalek_field_mix.ml",
    "dalek_field_square_diff.ml", "dalek_field_square.ml", "dalek_field_pow2k.ml",
    "dalek_field_mul.ml", "dalek_field_live.ml", "dalek_encode.ml", "dalek_encode_ladder.ml",
    "dalek_pow_chain.ml", "dalek_affine_pow.ml", "dalek_pow22501_caller.ml", "dalek_affine_caller.ml",
    "dalek_inversion_domain.ml", "dalek_field_rep.ml", "dalek_quotient.ml", "dalek_pow_leaves.ml",
    "dalek_pow_native.ml", "dalek_differential_math.ml", "edwards_encode.ml", "edwards_to_montgomery.ml", "edwards_field_calls.ml",
    "edwards_projection_calls.ml", "edwards_projection_native.ml", "edwards_projection_value.ml", "edwards_fixed_base.ml", "edwards_basepoint_value.ml",
    "edwards_recode_value.ml", "edwards_recode_loop.ml",
    "edwards_nibbles.ml", "edwards_recode_scalar.ml", "edwards_recode_entry.ml",
)
MACHINE = (
    "CANDIDATE_EDWARDS_ENCODE", "CANDIDATE_EDWARDS_TO_MONT_INPUTS", "CANDIDATE_EDWARDS_TO_MONTGOMERY_VALUE",
    "CANDIDATE_FIXED_BASE_ENTRY_LINKED", "CANDIDATE_FIXED_BASE_TO_MONT", "CANDIDATE_FIXED_BASE_RET",
    "CANDIDATE_EDWARDS_TO_MONTGOMERY_ABI", "CANDIDATE_EDWARDS_RECODE", "CANDIDATE_EDWARDS_WINDOW_63",
    "CANDIDATE_EDWARDS_SIGNED_SCALAR",
)


def linked_constants(data, layout):
    entry = layout["mul_base_clamped"]["basepoint"]
    pc = int(entry["address"], 16)
    blob = primitives.native.elf._linked_data(data, pc, entry["bytes"], 4)
    if (len(blob) != 160 or hashlib.sha256(blob).hexdigest() != entry["sha256"]
            or list(struct.unpack("<20Q", blob)) != entry["little_endian_u64"]):
        raise ValueError(f"wrong linked extended Edwards basepoint at {pc:#x}")
    return {"edwards_basepoint": entry}


def replay(artifact, tools, work, expected, fetch, timeout):
    return primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=SOURCES, machine=MACHINE,
        conditional=(), tables={}, values=("EDWARDS_FIXED_COORDINATES", "EDWARDS_FIXED_COORDINATES_U",
                                          "EDWARDS_RECODE_SMALL", "EDWARDS_RECODE_VALUE", "EDWARDS_READ_SCALAR"), shared_symbols=("dalek_mul", "dalek_clamp"),
        manifests=[primitives.LAYOUT, LAYOUT], constants=linked_constants,
        inputs=[Path(__file__), Path(arm_model.__file__), arm_model.PATCH, arm_model.LOCK], model=arm_model,
    )


if __name__ == "__main__":
    sys.exit(primitives.integration.run_cli(replay, __doc__, ROOT / "target/static-edwards-proofs"))
