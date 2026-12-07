#!/usr/bin/env python3
"""Replay candidate native Noise proofs in the extended AArch64 model."""
import hashlib
import json
import struct
from pathlib import Path
import sys

import arm_model
import check_primitives as primitives

HERE, ROOT = primitives.HERE, primitives.ROOT
DH_LAYOUT = HERE / "native-boundary-layout.json"
GAP_SOURCE = "original_decoder_gaps.ml"
GAP_THEOREMS = {"CANDIDATE_CHACHA20_ELF_DECODE_GAPS", "CANDIDATE_DALEK_FINAL_SELECT_DECODE_GAP"}
NEW_SOURCES = (
    "arm-model/decoder_checks.ml",
    "dalek_x25519_native_return.ml",
    "chacha_native_block.ml",
    "chacha_native_iteration.ml",
    "cipher_native_calls.ml",
    "cipher_key_handoff.ml",
    "noise_dh_snow.ml",
    "noise_dh_adapter.ml",
    "noise_dh_caller.ml",
    "noise_dh_gate.ml",
)
MACHINE = (
    "ARM_OVERLAY_BSL_BITS", "ARM_OVERLAY_FMOV_ZERO_UPPER", "ARM_OVERLAY_BLR_OLD_LINK",
    "ARM_OVERLAY_DH_LANE_VALUES", "CANDIDATE_X25519_RFC7748", "CANDIDATE_CHACHA20_BLOCK",
    "CANDIDATE_CHACHA20_BULK_BLOCK", "CANDIDATE_NOISE_WRITER_CIPHER_ENTRY",
    "CANDIDATE_NOISE_READER_CIPHER_ENTRY", "CANDIDATE_NOISE_WRITER_CIPHER_CLEAR",
    "CANDIDATE_NOISE_READER_CIPHER_CLEAR",
    "CANDIDATE_NOISE_WRITER_KEY_HANDOFF", "CANDIDATE_NOISE_READER_KEY_HANDOFF",
    "CANDIDATE_CHACHA20_BULK_ENTER", "CANDIDATE_CHACHA20_BULK_STEP",
    "CANDIDATE_CHACHA20_BULK_BACK", "CANDIDATE_CHACHA20_BULK_LEAVE",
    "CANDIDATE_SNOW_DH_ENTER", "CANDIDATE_SNOW_DH_COPY", "CANDIDATE_MONT_ZEROIZE",
    "CANDIDATE_SNOW_DH_RET", "CANDIDATE_DH_ADAPTER_CALL", "CANDIDATE_DH_ADAPTER_RESET",
    "CANDIDATE_DH_ADAPTER_SOME", "CANDIDATE_WRITER_DH_CALL", "CANDIDATE_WRITER_DH_TAG",
    "CANDIDATE_WRITER_DH_PAYLOAD", "CANDIDATE_READER_DH_CALL", "CANDIDATE_READER_DH_TAG",
    "CANDIDATE_READER_DH_PAYLOAD", "CANDIDATE_DH_WRITER_LOW_ORDER", "CANDIDATE_DH_READER_LOW_ORDER",
)
VALUES = ("ARM_OVERLAY_CANDIDATE_DECODE", "ARM_OVERLAY_DECODE_BOUNDARIES",
          "ARM_OVERLAY_DH_DECODE", "ARM_OVERLAY_DH_DECODE_BOUNDARIES",
          "CANDIDATE_X25519_BSL", "CANDIDATE_CHACHA20_SCALAR_FMOV",
          "CANDIDATE_CHACHA20_BULK_FMOV", "NOISE_DH_HALF_ZERO")


def linked_constants(data, layout):
    record = primitives.linked_constants(data, layout)
    constants = (
        ("dh_zero_mask", 0x2006f0, bytes([1, 2, 4, 8, 16, 32, 64, 128] * 2), False),
        ("dh_set_slot", 0xbae418, struct.pack("<Q", int(layout["snow_set"]["pc"], 16)), True),
        ("dh_method_slot", 0xbae438, struct.pack("<Q", int(layout["snow_dh"]["pc"], 16)), True),
    )
    for name, addr, value, relro in constants:
        blob = primitives.native.elf._linked_data(data, addr, len(value), 6 if relro else 4, relro=relro)
        if blob != value:
            raise ValueError(f"wrong linked {name} at {addr:#x}")
        record[name] = dict(address=hex(addr), bytes=len(blob),
                            sha256=hashlib.sha256(blob).hexdigest(), relro=relro)
    return record


def replay(artifact, tools, work, expected, fetch, timeout):
    sources = [name for name in primitives.SOURCES if name != GAP_SOURCE] + list(NEW_SOURCES)
    values = [name for name in primitives.VALUES if name not in GAP_THEOREMS] + list(VALUES)
    receipt = primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources,
        machine=primitives.MACHINE + MACHINE, conditional=primitives.CONDITIONAL,
        tables=primitives.DISPATCH_TABLES, values=values,
        shared_symbols=(*primitives.SHARED_SYMBOLS, "memcpy"),
        manifests=[primitives.LAYOUT, DH_LAYOUT], constants=linked_constants,
        inputs=[Path(__file__), Path(arm_model.__file__), arm_model.PATCH, arm_model.LOCK],
        model=arm_model,
    )
    for name, contract in (("CANDIDATE_X25519_RFC7748", "dalek_x25519_bsl"),
                           ("CANDIDATE_CHACHA20_BLOCK", "chacha20_fmov_contract"),
                           ("CANDIDATE_CHACHA20_BULK_BLOCK", "chacha20_bulk_fmov")):
        if contract in receipt["theorems"][name]:
            raise ValueError(f"undischarged instruction contract in {name}")
    receipt.update(arm_model=json.loads(arm_model.LOCK.read_text()), whole_x25519=True,
                   whole_chacha20poly1305=False, whole_application=False)
    return receipt


if __name__ == "__main__":
    sys.exit(primitives.integration.run_cli(replay, __doc__, ROOT / "target/static-native-boundaries"))
