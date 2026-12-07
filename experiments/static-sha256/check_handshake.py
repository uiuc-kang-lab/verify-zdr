#!/usr/bin/env python3
"""Replay the native SHA, DH and handshake cipher in a single ARM model."""
import json
from pathlib import Path
import sys

import check_boundaries as boundaries

primitives = boundaries.primitives
integration = primitives.integration

SOURCES = (
    "chacha_native_bulk.ml", "chacha_native_bulk_abi.ml", "chacha_stream_front.ml",
    "chacha_stream_full_blocks.ml", "noise_dh_set.ml", "noise_dh_snow_return.ml",
    "noise_dh_contribution.ml", "noise_dh_x25519_entry.ml",
    "noise_dh_install.ml", "noise_dh_reject.ml", "noise_dh_zero_peer.ml",
    "noise_dh_hkdf_entry.ml", "noise_dh_hkdf_value.ml", "cipher_hkdf_handoff.ml",
    "cipher_hkdf_install.ml", "cipher_hkdf_native.ml",
    "snow_chacha_state.ml", "snow_stream_key.ml", "snow_poly_init.ml",
    "snow_decrypt_entry.ml", "snow_encrypt_entry.ml", "snow_key_derive.ml",
    "snow_native_key.ml", "snow_key_vector.ml", "snow_handshake_mac.ml",
    "snow_encrypt_abi.ml", "snow_encrypt_return.ml", "snow_encrypt_wipes.ml",
    "snow_encrypt_full.ml", "snow_encrypt_public_abi.ml", "snow_encrypt_full_wipes.ml", "snow_decrypt_abi.ml",
    "snow_decrypt_return.ml", "snow_decrypt.ml", "snow_decrypt_caller_abi.ml", "noise_reader_auth_result.ml",
    "noise_reader_auth_returns.ml", "noise_writer_retire.ml", "noise_writer_emit.ml",
    "hkdf_live_transcript.ml", "cipher_live_transcript.ml", "noise_call_geometry.ml",
    "hash_native_short.ml", "hash_transcript_words.ml", "noise_reader_transcript.ml",
    "noise_reader_cipher_auth.ml", "noise_reader_key_spills.ml", "noise_reader_hkdf_pair.ml",
    "noise_reader_hkdf_install.ml", "noise_reader_public_abi.ml", "noise_reader_public_record.ml",
    "noise_reader_public_return.ml", "noise_reader_hash_commit.ml", "noise_reader_hkdf_auth.ml",
    "noise_reader_authenticated_state.ml", "noise_reader_hkdf_state.ml", "noise_writer_cipher_value.ml",
    "noise_writer_transcript.ml", "noise_writer_authenticated.ml", "noise_handshake_wire.ml", "noise_reader_wire.ml", "noise_hkdf_auth.ml",
)
MACHINE = (
    "CANDIDATE_CHACHA20_BULK_BLOCKS", "CANDIDATE_CHACHA20_BULK_SUBROUTINE", "CANDIDATE_SNOW_DH_COMPLETE_RETURN",
    "CANDIDATE_CHACHA20_STREAM_FRESH_BULK", "CANDIDATE_CHACHA20_STREAM_FULL_BLOCKS",
    "CANDIDATE_SNOW_SET_COPY_CALL", "CANDIDATE_SNOW_SET_PRIVATE", "CANDIDATE_SNOW_SET_RET",
    "CANDIDATE_SNOW_DH_RFC7748_RETURN", "CANDIDATE_SNOW_DH_RFC7748",
    "CANDIDATE_DH_ADAPTER_INSTALL", "CANDIDATE_WRITER_DH_REJECT", "CANDIDATE_READER_DH_REJECT",
    "CANDIDATE_WRITER_DH_HKDF_SHA256", "CANDIDATE_READER_DH_HKDF_SHA256",
    "CANDIDATE_WRITER_HKDF_TO_SNOW", "CANDIDATE_READER_HKDF_TO_SNOW",
    "CANDIDATE_WRITER_DH_TO_HKDF", "CANDIDATE_READER_DH_TO_HKDF",
    "CANDIDATE_WRITER_AFTER_HKDF", "CANDIDATE_READER_AFTER_HKDF",
    "CANDIDATE_WRITER_HKDF_INSTALL", "CANDIDATE_READER_HKDF_INSTALL",
    "CANDIDATE_SNOW_STREAM_BLOCK_ZERO", "CANDIDATE_SNOW_ENCRYPT_KEY_DERIVATION",
    "CANDIDATE_SNOW_DECRYPT_KEY_DERIVATION", "CANDIDATE_SNOW_ENCRYPT_EMPTY_KEY",
    "CANDIDATE_SNOW_ENCRYPT_DETACHED_RETURN", "CANDIDATE_SNOW_ENCRYPT_POST_KEY_RETURN",
    "CANDIDATE_SNOW_ENCRYPT_POST_KEY_WIPES", "CANDIDATE_SNOW_ENCRYPT_EMPTY_HANDSHAKE",
    "CANDIDATE_SNOW_ENCRYPT_EMPTY_HANDSHAKE_RFC8439", "CANDIDATE_SNOW_ENCRYPT_EMPTY_WIPES",
    "CANDIDATE_SNOW_ENCRYPT_HANDSHAKE_WRITER_ABI",
    "CANDIDATE_SNOW_DECRYPT_DETACHED_FRESH_KEY", "CANDIDATE_SNOW_DECRYPT_FRESH_KEY_RETURN",
    "CANDIDATE_SNOW_DECRYPT_EMPTY", "CANDIDATE_SNOW_DECRYPT_MATCH", "CANDIDATE_SNOW_DECRYPT_ABI_MATCH",
    "CANDIDATE_NOISE_READER_AUTH_REJECT_RETURN", "CANDIDATE_NOISE_READER_AUTH_ACCEPT_RETURN",
    "CANDIDATE_NOISE_READER_AUTH_STATUS", "CANDIDATE_NOISE_READER_AUTH_RETIRE",
    "CANDIDATE_NOISE_READER_AUTH_COMMIT", "CANDIDATE_NOISE_READER_REJECT_DROP_KEY",
    "CANDIDATE_NOISE_READER_ACCEPT_DROP_KEY", "CANDIDATE_NOISE_READER_SHARED_DROP_RETURN",
    "CANDIDATE_NOISE_WRITER_RETIRE_HASH_ENTRY", "CANDIDATE_NOISE_WRITER_RECORD",
    "CANDIDATE_NOISE_WRITER_COMMIT", "CANDIDATE_NOISE_WRITER_RETURN", "CANDIDATE_NOISE_WRITER_EMIT_RETURN",
    "CANDIDATE_HKDF_WRITE_TRANSCRIPT_FRAME", "CANDIDATE_HKDF_READ_TRANSCRIPT_FRAME",
    "CANDIDATE_WRITER_INSTALL_TRANSCRIPT", "CANDIDATE_READER_INSTALL_TRANSCRIPT",
    "CANDIDATE_WRITER_HKDF_KEY_AND_TRANSCRIPT", "CANDIDATE_READER_HKDF_KEY_AND_TRANSCRIPT",
    "CANDIDATE_HASH_32_16_MESSAGE", "CANDIDATE_HASH_32_16_WORDS", "CANDIDATE_NOISE_READER_RESTORE_CK",
    "CANDIDATE_NOISE_READER_CLEAR_OLD_STATE", "CANDIDATE_NOISE_READER_COMMIT_TRANSCRIPT",
    "CANDIDATE_NOISE_READER_TAG_DECISION", "CANDIDATE_NOISE_READER_KEY_HANDOFF_PRECISE",
    "CANDIDATE_NOISE_READER_KEY_HANDOFF_SAVED", "CANDIDATE_NOISE_READER_KEY_HANDOFF_INPUTS",
    "CANDIDATE_NOISE_READER_HKDF_BOTH_VALUES", "CANDIDATE_NOISE_READER_HKDF_PAIR_INSTALL",
    "CANDIDATE_NOISE_READER_SAVE_ABI", "CANDIDATE_NOISE_READER_RESTORE_ABI",
    "CANDIDATE_NOISE_READER_WRONG_LENGTH", "CANDIDATE_NOISE_READER_VALID_RECORD_ENTRY",
    "CANDIDATE_NOISE_READER_SHARED_DROP_ABI", "CANDIDATE_NOISE_READER_AUTH_ACCEPT_ABI",
    "CANDIDATE_NOISE_READER_AUTH_REJECT_ABI", "CANDIDATE_NOISE_READER_HASH_COMMIT",
    "CANDIDATE_NOISE_READER_HASH_COMMIT_WORDS", "CANDIDATE_NOISE_READER_HKDF_TAG_DECISION",
    "CANDIDATE_NOISE_READER_AUTHENTICATED_STATE", "CANDIDATE_NOISE_READER_HKDF_AUTHENTICATED_STATE",
    "CANDIDATE_NOISE_WRITER_CIPHER_HASH_ENTRY", "CANDIDATE_NOISE_WRITER_TRANSCRIPT_RETURN",
    "CANDIDATE_NOISE_WRITER_AUTHENTICATED_RETURN", "CANDIDATE_NOISE_WRITER_WIRE_RETURN", "CANDIDATE_NOISE_READER_WIRE_ENTRY",
    "CANDIDATE_NOISE_WRITER_HKDF_TAG", "CANDIDATE_NOISE_READER_HKDF_CHECK_TAG",
)
VALUES = ("SNOW_CHACHA20_POLY1305_KEY_VECTOR", "SNOW_HANDSHAKE_TAG_RFC8439", "NOISE_DH_ZERO_PEER",
          "CANDIDATE_NOISE_HANDSHAKE_CALL_GEOMETRY", "NOISE_HANDSHAKE_WIRE_FIELDS")


def replay(artifact, tools, work, expected, fetch, timeout):
    sources = list(dict.fromkeys((*integration.SOURCES, *primitives.SOURCES,
                                  *boundaries.NEW_SOURCES, *SOURCES)))
    sources.remove(boundaries.GAP_SOURCE)
    original_values = [name for name in primitives.VALUES if name not in boundaries.GAP_THEOREMS]
    values = (*integration.THEOREMS, *original_values, *boundaries.VALUES, *VALUES)
    model = boundaries.arm_model
    receipt = primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources,
        machine=(*primitives.MACHINE, *boundaries.MACHINE, *MACHINE),
        conditional=primitives.CONDITIONAL, tables=primitives.DISPATCH_TABLES, values=values,
        shared_symbols=json.loads(integration.LAYOUT.read_text()),
        manifests=[primitives.LAYOUT, boundaries.DH_LAYOUT], constants=boundaries.linked_constants,
        inputs=[Path(__file__), Path(boundaries.__file__), Path(model.__file__), model.PATCH, model.LOCK],
        model=model, include_sha=True,
    )
    for name in ("CANDIDATE_SNOW_ENCRYPT_EMPTY_HANDSHAKE_RFC8439", "CANDIDATE_SNOW_DECRYPT_MATCH"):
        if "chacha20_fmov_contract" in receipt["theorems"][name]:
            raise ValueError(f"undischarged FMOV instruction contract in {name}")
    receipt.update(arm_model=json.loads(model.LOCK.read_text()), whole_x25519=True,
                   noise_empty_handshake_cipher=True, whole_chacha20poly1305=False)
    return receipt


if __name__ == "__main__":
    sys.exit(integration.run_cli(replay, __doc__, primitives.ROOT / "target/native-handshake"))
