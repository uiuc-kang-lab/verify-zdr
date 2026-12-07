#!/usr/bin/env python3
"""Replay the linked Dalek ProjectiveNielsPoint signed table selector to return."""
import hashlib
from pathlib import Path
import sys

import check_edwards_group as group

edwards = group.edwards
primitives = edwards.primitives
model = edwards.arm_model
# Reuse the field residue prerequisites, the register layout and the ABI proof rule.
SOURCES = edwards.SOURCES[:edwards.SOURCES.index("dalek_differential_math.ml") + 1] + (
    "edwards_add.ml", "edwards_group_value.ml", "dalek_ladder.ml", "edwards_select.ml", "edwards_select_control.ml", "edwards_select_init.ml",
    "edwards_select_step.ml", "edwards_select_table.ml", "edwards_select_loop.ml",
    "edwards_select_sign_call.ml", "edwards_select_frame.ml", "edwards_select_entry_scan.ml",
    "edwards_select_signed.ml", "edwards_select_sign_bridge.ml", "edwards_select_native.ml",
    "edwards_select_value.ml", "edwards_select_abi.ml",
)
MACHINE = (
    "CANDIDATE_EDWARDS_SELECT_INIT", "CANDIDATE_EDWARDS_SELECT_SCAN_STEP",
    "CANDIDATE_EDWARDS_SCAN_EIGHT", "CANDIDATE_EDWARDS_SELECT_ENTRY_SCAN",
    "CANDIDATE_EDWARDS_SELECT_SIGN_CHOICE", "CANDIDATE_EDWARDS_SELECT_SIGNED_RETURN",
    "CANDIDATE_EDWARDS_SELECT_NATIVE", "CANDIDATE_EDWARDS_SELECT_ABI", "CANDIDATE_EDWARDS_SELECT_VALUE",
)
VALUES = ("EDWARDS_SELECT_EQUAL", "EDWARDS_SELECT_EIGHT_VALUE", "EDWARDS_SELECT_SIGNED_RESIDUES")


def linked_constants(data, layout):
    identity = layout["edwards_select"]["identity_vector"]
    address = int(identity["address"], 16)
    blob = primitives.native.elf._linked_data(data, address, identity["bytes"], 4)
    if (len(blob) != 16 or hashlib.sha256(blob).hexdigest() != identity["sha256"]
            or int.from_bytes(blob, "little") != identity["little_endian_value"]):
        raise ValueError(f"wrong linked selector identity at {address:#x}")
    return {**edwards.linked_constants(data, layout), "selector_identity": identity}


def replay(artifact, tools, work, expected, fetch, timeout):
    return primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=SOURCES, machine=MACHINE,
        conditional=(), tables={}, values=VALUES, shared_symbols=("dalek_mul", "dalek_clamp"),
        manifests=[primitives.LAYOUT, edwards.LAYOUT], constants=linked_constants,
        inputs=[Path(__file__), Path(group.__file__), Path(edwards.__file__), Path(model.__file__),
                model.PATCH, model.LOCK], model=model,
    )


if __name__ == "__main__":
    sys.exit(primitives.integration.run_cli(replay, __doc__, edwards.ROOT / "target/static-edwards-selector-proofs"))
