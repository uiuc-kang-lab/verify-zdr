#!/usr/bin/env python3
"""Bind the candidate images and replay original Noise reader entry, native DH and zero rejection."""
import json
from pathlib import Path
import re
import sys

import check_writer_public as writer

integration = writer.integration
primitives = writer.primitives
boundaries = writer.boundaries
handshake = writer.handshake
public = writer.public

SOURCES = (
    "noise_reader_public_hash.ml", "noise_reader_public_set.ml", "noise_reader_public_fixed_base.ml",
    "noise_reader_private_point.ml", "noise_reader_shared_secret.ml", "noise_reader_dh_handoff.ml",
    "noise_reader_rfc7748_gate.ml", "noise_reader_dh_zero_restore.ml",
    "noise_reader_rfc7748_reject.ml", "noise_reader_rfc7748_layout.ml",
    "noise_reader_hkdf_values.ml", "noise_reader_hkdf_exit.ml", "noise_reader_record_domain.ml",
    "noise_reader_initial_wire.ml", "noise_reader_rfc7748_hkdf.ml", "noise_reader_hkdf_layout.ml", "noise_reader_authenticated_return.ml", "noise_reader_complete_return.ml", "noise_reader_complete_initialized.ml",
)
MACHINE = (
    "CANDIDATE_NOISE_READER_WRONG_LENGTH", "CANDIDATE_NOISE_READER_HASH_TO_DH", "CANDIDATE_NOISE_READER_WIRE_TO_DH_SET",
    "CANDIDATE_NOISE_READER_WIRE_TO_FIXED_BASE", "CANDIDATE_NOISE_READER_DH_HKDF_INPUTS",
    "CANDIDATE_NOISE_READER_DH_NONZERO_HKDF_INPUTS", "CANDIDATE_NOISE_READER_DH_ZERO_RESTORE",
    "CANDIDATE_NOISE_READER_HKDF_SAVED_VALUES", "CANDIDATE_NOISE_READER_HKDF_SHA256_RETURN",
)
CONDITIONAL = {
    "CANDIDATE_NOISE_READER_PRIVATE_POINT_RETURN": 1,
    "CANDIDATE_NOISE_READER_SHARED_SECRET": 2,
    "CANDIDATE_NOISE_READER_RFC7748_GATE": 1,
    "CANDIDATE_NOISE_READER_RFC7748_REJECT_RETURN": 1,
    "CANDIDATE_NOISE_READER_RFC7748_HKDF_VALUES": 1,
    "CANDIDATE_NOISE_READER_RFC7748_AUTHENTICATED_RETURN": 1,
    "CANDIDATE_NOISE_READER_COMPLETE_RETURN": 1,
    "CANDIDATE_NOISE_READER_ZERO_PEER_RETURN": 1,
}
VALUES = ("CANDIDATE_NOISE_READER_RFC7748_GATE_LAYOUT", "NOISE_READER_RECORD_DOMAIN_STABLE",
          "CANDIDATE_NOISE_READER_INITIAL_WIRE", "CANDIDATE_NOISE_READER_RFC7748_HKDF_LAYOUT",
          "CANDIDATE_NOISE_READER_COMPLETE_LAYOUT", "CANDIDATE_NOISE_READER_COMPLETE_ENTRY",
          "CANDIDATE_NOISE_READER_COMPLETE_EXECUTION")


def validate_exports(receipt):
    statements = {name: " ".join(text.split()) for name, text in receipt["theorems"].items()}
    for name, calls in CONDITIONAL.items():
        statement = statements[name]
        if statement.count("ensures arm") != calls + 1 or len(re.findall(r"\bword (?:11818332|0xb4555c)\b", statement)) != calls:
            raise ValueError(f"{name} must expose {calls} native fixed-base obligations")
    gate = statements["CANDIDATE_NOISE_READER_RFC7748_GATE"]
    if "if x25519_rfc7748_value raw peer = 0 then word 11561692 else word 11560752" not in gate:
        raise ValueError("reader branch must use the RFC 7748 result of the original private key and wire peer")
    reject = statements["CANDIDATE_NOISE_READER_RFC7748_REJECT_RETURN"]
    if not all(text in reject for text in ("x25519_rfc7748_value raw peer = 0", "read PC s = originalX30",
                                          "bytes8 out", "bytes512", "val oldkey + 2 EXP 256 * val prior")):
        raise ValueError("incomplete zero-contribution rejection and state preservation")
    kdf = statements["CANDIDATE_NOISE_READER_RFC7748_HKDF_VALUES"]
    hkdf = "(noise_hkdf_sha256 oldkey (bytelist_of_num 32 (x25519_rfc7748_value raw peer)))"
    for offset, projection in ((5584, "FST"), (5504, "SND")):
        expected = f"{projection} {hkdf}"
        fields = (f"bytes (word_add ms (word {offset}),32)) s = {expected}",
                  f"bytes256 (word_add ms (word {offset}))) s = word ({expected})")
        if not all(field in kdf for field in fields):
            raise ValueError(f"incorrect native reader HKDF slot at offset {offset}")
    if "noise_handshake_public_hash prior peer" not in kdf:
        raise ValueError("reader must preserve the mixed transcript through HKDF")
    if "ensures arm" in statements["CANDIDATE_NOISE_READER_INITIAL_WIRE"]:
        raise ValueError("reader memory initialization must be independent of execution")
    complete = statements["CANDIDATE_NOISE_READER_COMPLETE_RETURN"]
    if not all(text in complete for text in ("if x25519_rfc7748_value raw peer = 0", "noise_hkdf_sha256",
                                             "snow_handshake_tag", "noise_handshake_public_hash prior peer",
                                             "noise_handshake_transcript_hash", "read PC s = originalX30")):
        raise ValueError("incomplete DH, authentication or original reader return")
    witness = statements["CANDIDATE_NOISE_READER_COMPLETE_EXECUTION"]
    if "eventually arm" not in witness or witness.count("ensures arm") != 1:
        raise ValueError("reader execution must have an inhabited start and a single fixed-base premise")
    receipt["reader_fixed_base_call_sites"] = 2
    receipt["reader_uniform_fixed_base_rules"] = 1


def replay(artifact, tools, work, expected, fetch, timeout):
    writer.fixed_images(artifact.read_bytes(), work)
    sources = list(dict.fromkeys((*integration.SOURCES, *primitives.SOURCES, *boundaries.NEW_SOURCES,
                                  *handshake.SOURCES, *writer.SOURCES, *SOURCES)))
    sources.remove(boundaries.GAP_SOURCE)
    model = boundaries.arm_model
    receipt = primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources, machine=MACHINE,
        conditional=tuple(CONDITIONAL), tables={}, values=VALUES,
        shared_symbols=json.loads(integration.LAYOUT.read_text()),
        manifests=[primitives.LAYOUT, boundaries.DH_LAYOUT, public.LAYOUT], constants=writer.linked_constants,
        inputs=[Path(__file__), Path(writer.__file__), Path(public.__file__), Path(handshake.__file__),
                Path(boundaries.__file__), Path(model.__file__), model.PATCH, model.LOCK],
        model=model, include_sha=True,
    )
    validate_exports(receipt)
    return receipt


if __name__ == "__main__":
    sys.exit(integration.run_cli(replay, __doc__, primitives.ROOT / "target/native-reader-public"))
