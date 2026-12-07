#!/usr/bin/env python3
"""Replay both returns of the original Noise handshake writer on the linked ARM candidate."""
import hashlib
import json
from pathlib import Path
import re
import struct
import sys

import check_handshake as handshake
import check_handshake_public as public

boundaries = handshake.boundaries
primitives = handshake.primitives
integration = handshake.integration

SOURCES = (
    "hash_public_key.ml", "hash_public_vector.ml", "noise_writer_geometry.ml",
    "noise_writer_public_entry.ml", "noise_public_adapter.ml", "noise_public_install.ml",
    "noise_public_snapshot.ml", "noise_public_set_entry.ml", "noise_public_writer_install.ml",
    "noise_public_writer_return.ml", "noise_public_with_set.ml", "noise_writer_public_hash.ml",
    "noise_public_fixed_base.ml", "noise_writer_initial_mix.ml", "noise_writer_initial_fixed_base.ml",
    "noise_writer_initial_geometry.ml", "noise_dh_adapter_abi.ml", "noise_writer_to_private.ml",
    "noise_writer_dh_install.ml", "noise_writer_private_fixed_base.ml", "noise_writer_fixed_images.ml",
    "noise_writer_fixed_witness.ml", "noise_dh_reset_domain.ml", "noise_dh_reset_fixed_base.ml",
    "noise_dh_reset_some.ml", "noise_dh_reset_linked_images.ml",
    "noise_dh_method_abi.ml", "noise_dh_call_frame.ml", "noise_dh_reclamp.ml", "noise_dh_adapter_contribution.ml",
    "noise_dh_shared_images.ml", "noise_dh_adapter_shared_return.ml",
    "noise_writer_private_point.ml", "noise_writer_shared_secret.ml",
    "noise_writer_shared_layout.ml", "noise_writer_fixed_base_rule.ml", "noise_writer_shared_gate.ml",
    "noise_writer_hkdf_input.ml", "noise_writer_hkdf_domain.ml", "noise_writer_hkdf_native.ml",
    "noise_writer_record_gate.ml", "noise_writer_record_install.ml", "noise_writer_record_hkdf.ml",
    "noise_writer_record_dispatch.ml", "noise_writer_record_domain.ml", "noise_writer_record_example.ml",
    "noise_writer_record_return.ml", "noise_writer_record_wire.ml", "noise_writer_record_layout.ml",
    "noise_writer_record_reject.ml", "noise_writer_record_complete.ml", "noise_writer_record_initialized.ml",
    "noise_writer_dh_retirement.ml",
)
MACHINE = (
    "CANDIDATE_HASH_32_32_WORDS", "CANDIDATE_HASH_32_32_VECTOR",
    "CANDIDATE_NOISE_WRITER_PUBLIC_ENTRY", "CANDIDATE_NOISE_WRITER_MIX_PUBLIC_CALL",
    "CANDIDATE_SNOW_PUBKEY", "CANDIDATE_PUBLIC_GETTER_CALL", "CANDIDATE_PUBLIC_SNAPSHOT_RESET",
    "CANDIDATE_PUBLIC_RETURN", "CANDIDATE_PUBLIC_INSTALL", "CANDIDATE_PUBLIC_GET_AND_RETIRE",
    "CANDIDATE_SNOW_SET_TO_FIXED_BASE", "CANDIDATE_NOISE_WRITER_TO_PUBLIC_INSTALL",
    "CANDIDATE_PUBLIC_RETURN_TO_WRITER_HASH", "CANDIDATE_NOISE_WRITER_PUBLIC_HASH_TO_DH",
    "CANDIDATE_DH_ADAPTER_INSTALL_SAVED", "CANDIDATE_DH_ADAPTER_SOME_SAVED",
    "CANDIDATE_DH_ADAPTER_NONE_SAVED", "CANDIDATE_NOISE_WRITER_DH_TO_INSTALL",
    "CANDIDATE_NOISE_WRITER_HASH_TO_PRIVATE_FIXED_BASE",
    "CANDIDATE_NOISE_WRITER_RECORD_DISPATCH",
    "CANDIDATE_NOISE_WRITER_EXPAND2_LIVE", "CANDIDATE_NOISE_WRITER_HKDF_RECORD_FRAME",
    "CANDIDATE_NOISE_WRITER_RECORD_KEY_COPY", "CANDIDATE_NOISE_WRITER_RECORD_CIPHER_INSTALL",
    "CANDIDATE_SNOW_DH_RFC7748_ABI", "CANDIDATE_SNOW_DH_ADAPTER_ABI", "CANDIDATE_DH_ADAPTER_RFC7748_CONTRIBUTION",
)
CONDITIONAL = {
    "CANDIDATE_PUBLIC_ADAPTER_FROM_SET": 3,
    "CANDIDATE_SNOW_SET_FROM_FIXED_BASE": 2,
    "CANDIDATE_NOISE_WRITER_ENTRY_TO_DH_FROM_SET": 3,
    "CANDIDATE_NOISE_WRITER_ENTRY_TO_DH_FROM_FIXED_BASE": 3,
    "CANDIDATE_NOISE_WRITER_ENTRY_TO_PRIVATE_INSTALL": 3,
    "CANDIDATE_NOISE_WRITER_ENTRY_TO_PRIVATE_FIXED_BASE": 3,
    "CANDIDATE_NOISE_WRITER_PUBLIC_FIXED_IMAGES": 3,
    "CANDIDATE_NOISE_WRITER_PRIVATE_FIXED_IMAGES": 3,
    "CANDIDATE_DH_ADAPTER_RESET_FROM_FIXED_BASE": 2,
    "CANDIDATE_DH_ADAPTER_RESET_SOME_RETURN": 2,
    "CANDIDATE_DH_ADAPTER_RESET_LINKED_IMAGES": 2,
    "CANDIDATE_DH_ADAPTER_RESET_SOME_LINKED_IMAGES": 2,
    "CANDIDATE_DH_ADAPTER_RFC7748_SOME_RETURN": 2,
    "CANDIDATE_NOISE_WRITER_PRIVATE_POINT_RETURN": 4,
    "CANDIDATE_NOISE_WRITER_SHARED_SECRET": 5,
    "CANDIDATE_NOISE_WRITER_SHARED_SECRET_RFC7748": 5,
    "CANDIDATE_NOISE_WRITER_SHARED_FROM_FIXED_BASE_RULE": 2,
    "CANDIDATE_NOISE_WRITER_SHARED_GATE": 2,
    "CANDIDATE_NOISE_WRITER_RECORD_GATE": 2,
    "CANDIDATE_NOISE_WRITER_RFC7748_HKDF_INPUT": 2,
    "CANDIDATE_NOISE_WRITER_RFC7748_HKDF_SHA256": 2,
    "CANDIDATE_NOISE_WRITER_RFC7748_RECORD": 2,
    "CANDIDATE_NOISE_WRITER_RFC7748_WIRE_RETURN": 2,
    "CANDIDATE_NOISE_WRITER_RFC7748_REJECT_RETURN": 2,
    "CANDIDATE_NOISE_WRITER_ZERO_PEER_RETURN": 2,
    "CANDIDATE_NOISE_WRITER_COMPLETE_RETURN": 2,
    "CANDIDATE_NOISE_WRITER_COMPLETE_EXECUTION": 1,
    "CANDIDATE_NOISE_WRITER_DH_RETIRED_RETURN": 2,
}
VALUES = ("HASH_PUBLIC_PAIR_00_3F", "CANDIDATE_HASH_PAIR_LAYOUT",
          "CANDIDATE_NOISE_WRITER_RETURN_LAYOUT", "CANDIDATE_NOISE_WRITER_INITIAL_LAYOUT",
          "CANDIDATE_NOISE_WRITER_PRIVATE_LAYOUT", "CANDIDATE_NOISE_WRITER_FIXED_IMAGES_INHABITED", "NOISE_FIXED_MEMCPY_LOADED",
          "CANDIDATE_NOISE_WRITER_FIXED_PRIVATE_LAYOUT", "NOISE_DH_RESET_DOMAIN_STABLE",
          "NOISE_DH_RESET_DOMAIN_IMAGES", "NOISE_DH_RESET_LINKED_DOMAIN", "NOISE_DH_CLAMP_IDEMPOTENT",
          "NOISE_DH_RFC7748_RECLAMP", "NOISE_DH_FIXED_TEXT_SUBROUTINES", "CANDIDATE_NOISE_DH_IMAGES_INHABITED",
          "CANDIDATE_NOISE_WRITER_SHARED_LAYOUT", "NOISE_WRITER_RFC7748_ZERO", "CANDIDATE_NOISE_WRITER_SHARED_GATE_LAYOUT",
          "NOISE_WRITER_INPUT_BYTES", "NOISE_WRITER_HKDF_DOMAIN_STABLE", "CANDIDATE_NOISE_WRITER_RFC7748_HKDF_LAYOUT",
          "NOISE_WRITER_RECORD_DOMAIN_STABLE", "CANDIDATE_NOISE_WRITER_RECORD_DOMAIN_INHABITED",
          "CANDIDATE_NOISE_WRITER_RFC7748_RECORD_LAYOUT", "CANDIDATE_NOISE_WRITER_COMPLETE_LAYOUT",
          "CANDIDATE_NOISE_WRITER_COMPLETE_ENTRY", "CANDIDATE_NOISE_WRITER_DH_RETIRED_LAYOUT")


# The contiguous Dalek code includes the fixed-base loop and the field helpers
# entered below it. The last data range includes the scalar initializer, 2d
# coefficient and complete extended Edwards basepoint.
FIXED_IMAGES = (
    ("text", 0xb45384, 9464, 5, "283f04ee8dce3ebc2a29d49829ad475b34aede7edca272b5a2df645af5bc9d75"),
    ("choice", 0x200510, 16, 4, "4cbbd8ca5215b8d161aec181a74b694f4e24b001d5b081dc0030ed797a8973e0"),
    ("tables", 0xad4fc0, 240, 4, "a326518a835ccc16742f67951e312ab074eb49c4e61e7bb8c9d333077bf203e5"),
    ("memcpy_tail", 0xb8d2dc, 208, 5, "2763a18d5744047b7dc4b08e567f0f039a2c5cf7e8d1ba56a8097fd3d9568c42"),
)


def fixed_images(data, work=None):
    records = {}
    phoff = struct.unpack_from("<Q", data, 32)[0]
    stride, count = struct.unpack_from("<HH", data, 54)
    headers = [struct.unpack_from("<II6Q", data, phoff + i * stride) for i in range(count)]
    for name, pc, size, flags, expected in FIXED_IMAGES:
        image = integration.native.elf._linked_data(data, pc, size, flags)
        if not any(h[0] == 1 and h[1] == flags and h[3] <= pc and pc + size <= h[3] + h[6]
                   for h in headers):
            raise ValueError(f"incomplete runtime mapping for Dalek {name} at {pc:#x}")
        if hashlib.sha256(image).hexdigest() != expected:
            raise ValueError(f"wrong linked Dalek {name} at {pc:#x}")
        filename = "writer_fixed_" + name
        if work is not None:
            (work / (filename + ".bin")).write_bytes(image)
        records[filename] = {"address": hex(pc), "bytes": size, "sha256": expected}
    return records


def linked_constants(data, layout):
    return {**boundaries.linked_constants(data, layout), **public.linked_constants(data, layout), **fixed_images(data)}


def replay(artifact, tools, work, expected, fetch, timeout):
    fixed_images(artifact.read_bytes(), work)
    sources = list(dict.fromkeys((*integration.SOURCES, *primitives.SOURCES, *boundaries.NEW_SOURCES,
                                  *handshake.SOURCES, *SOURCES)))
    sources.remove(boundaries.GAP_SOURCE)
    model = boundaries.arm_model
    receipt = primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources, machine=MACHINE,
        conditional=tuple(CONDITIONAL), tables={}, values=VALUES,
        shared_symbols=json.loads(integration.LAYOUT.read_text()),
        manifests=[primitives.LAYOUT, boundaries.DH_LAYOUT, public.LAYOUT], constants=linked_constants,
        inputs=[Path(__file__), Path(public.__file__), Path(handshake.__file__), Path(boundaries.__file__),
                Path(model.__file__), model.PATCH, model.LOCK],
        model=model, include_sha=True,
    )
    for name, judgments in CONDITIONAL.items():
        statement = " ".join(receipt["theorems"][name].split())
        if statement.count("ensures arm") != judgments:
            raise ValueError(f"unexpected number of native judgments in {name}")
    fixed_base_entries = {
        "CANDIDATE_NOISE_WRITER_ENTRY_TO_DH_FROM_FIXED_BASE": 2,
        "CANDIDATE_NOISE_WRITER_ENTRY_TO_PRIVATE_INSTALL": 2,
        # Two execution premises and the next fixed-base entry in the conclusion.
        "CANDIDATE_NOISE_WRITER_ENTRY_TO_PRIVATE_FIXED_BASE": 3,
        "CANDIDATE_NOISE_WRITER_PUBLIC_FIXED_IMAGES": 2,
        "CANDIDATE_NOISE_WRITER_PRIVATE_FIXED_IMAGES": 3,
        "CANDIDATE_DH_ADAPTER_RESET_LINKED_IMAGES": 1,
        "CANDIDATE_DH_ADAPTER_RESET_SOME_LINKED_IMAGES": 1,
        "CANDIDATE_DH_ADAPTER_RFC7748_SOME_RETURN": 1,
        "CANDIDATE_NOISE_WRITER_PRIVATE_POINT_RETURN": 3,
        "CANDIDATE_NOISE_WRITER_SHARED_SECRET": 4,
        "CANDIDATE_NOISE_WRITER_SHARED_SECRET_RFC7748": 4,
        "CANDIDATE_NOISE_WRITER_SHARED_FROM_FIXED_BASE_RULE": 1,
        "CANDIDATE_NOISE_WRITER_SHARED_GATE": 1,
        "CANDIDATE_NOISE_WRITER_RFC7748_HKDF_INPUT": 1,
        "CANDIDATE_NOISE_WRITER_RFC7748_HKDF_SHA256": 1,
        "CANDIDATE_NOISE_WRITER_RFC7748_RECORD": 1,
        "CANDIDATE_NOISE_WRITER_RFC7748_WIRE_RETURN": 1,
        "CANDIDATE_NOISE_WRITER_RFC7748_REJECT_RETURN": 1,
        "CANDIDATE_NOISE_WRITER_ZERO_PEER_RETURN": 1,
        "CANDIDATE_NOISE_WRITER_COMPLETE_RETURN": 1,
        "CANDIDATE_NOISE_WRITER_COMPLETE_EXECUTION": 1,
        "CANDIDATE_NOISE_WRITER_DH_RETIRED_RETURN": 1,
    }
    for name, expected_count in fixed_base_entries.items():
        statement = " ".join(receipt["theorems"][name].split())
        if len(re.findall(r"\bword (?:11818332|0xb4555c)\b", statement)) != expected_count:
            raise ValueError(f"unexpected linked fixed-base addresses in {name}")
    execution = " ".join(receipt["theorems"]["CANDIDATE_NOISE_WRITER_COMPLETE_EXECUTION"].split())
    if "eventually arm" not in execution:
        raise ValueError("initialized writer execution must reach its original return")
    gate = " ".join(receipt["theorems"]["CANDIDATE_NOISE_WRITER_SHARED_GATE"].split())
    branch = (r"if x25519_rfc7748_value raw peerkey = 0 then word \((?:11562680|0xb06eb8) \+ 1036\) "
              r"else word \((?:11562680|0xb06eb8) \+ 204\)")
    if not re.search(branch, gate):
        raise ValueError("writer gate must reject a zero RFC 7748 result and take the HKDF path otherwise")
    receipt["adapter_reset_fixed_base_call_premises"] = 1
    receipt["writer_fixed_base_call_premises"] = 2
    receipt["writer_shared_fixed_base_call_sites"] = 4
    receipt["writer_shared_uniform_fixed_base_rules"] = 1
    return receipt


if __name__ == "__main__":
    sys.exit(integration.run_cli(replay, __doc__, primitives.ROOT / "target/native-writer-public"))
