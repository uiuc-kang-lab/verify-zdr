#!/usr/bin/env python3
"""Replay the candidate's complete native decryptor MAC and supplied-tag decision."""
from pathlib import Path
import sys

import check_aead_blocks as blocks
import check_aead_sections as sections


def support_modules():
    updates = {
        "poly1305_key.ml": ("poly1305_r", "POLY1305_LOAD32"),
        "aead_tag.ml": (),
        "aead_lengths.ml": ("aead_detached_encrypt_mc", "AEAD_ENCRYPT_LENGTH_EXEC", "poly_proc_mc", "POLY_PROC_EXEC",
                            "AEAD_POLY_BLOCK_IMAGE", "CANDIDATE_POLY1305_PROC_BLOCK"),
        "aead_length_update.ml": ("aead_poly_limbs", "AEAD_PROC_IMAGE", "AEAD_READ_16_WORD", "aead_length_update",
                                  "CANDIDATE_AEAD_DECRYPT_LENGTH_UPDATE"),
        "aead_finalize.ml": ("aead_poly_finalize_mc", "AEAD_POLY_FINALIZE_EXEC", "aead_poly_pad", "AEAD_FINAL_CODE_IMAGE",
                             "AEAD_FINAL_BACKEND_IMAGE", "AEAD_FINAL_WRAPPER_IMAGE", "aead_read_state56",
                             "CANDIDATE_POLY1305_FINAL_WRAPPER", "CANDIDATE_AEAD_DECRYPT_FINAL_TAG"),
    }
    result = [("cipher_dispatch.ml", ("cipher_caller_exec",))]
    for filename, declarations in blocks.SUPPORT:
        result.append((filename, updates.get(filename, declarations)))
        if filename == "poly1305_blocks.ml":
            result.extend((("poly1305_final.ml", ()), ("poly1305_final_mod.ml", ()),
                           ("poly1305_mac.ml", ("poly1305_key_words", "POLY1305_KEY_WORDS_VALUE"))))
    return tuple(result) + sections.SUPPORT


DECRYPT_AUTH = tuple("CANDIDATE_AEAD_DECRYPT_" + suffix for suffix in (
    "PADDED_REGIONS", "AUTH_INPUT_MOD", "AUTH_TAG", "AUTH_ROUTE", "AUTH_TAG_KEY", "AUTH_ROUTE_KEY", "AUTH_ROUTE_BUFFER",
    "AUTH_ENTRY", "AUTHENTICATE"))
MATH = ("AEAD_POLY_AUTH_WORDS", "AEAD_RFC8439_AUTH_TAG", "AEAD_RFC8439_AUTH_ACCEPT", "AEAD_RFC8439_AUTH_FROM_KEY")


def replay(artifact, tools, work, expected, fetch, timeout):
    return blocks.replay(
        artifact, tools, work, expected, fetch, timeout, support=support_modules(),
        proof_sources=blocks.BLOCK_SOURCES + sections.SECTIONS +
                      ("aead_auth_carry.ml", "aead_decrypt_mac.ml", "aead_decrypt_authenticate.ml", "aead_decrypt_entry.ml"),
        machine=blocks.MACHINE + sections.MACHINE + DECRYPT_AUTH,
        values=("AEAD_POLY_CHUNKS_MOD",) + sections.VALUES + MATH,
        symbols=blocks.SYMBOLS + ("poly_finalize", "poly_final", "dalek_black_box"),
        extra_inputs=(Path(__file__), Path(sections.__file__)),
    )


if __name__ == "__main__":
    sys.exit(blocks.primitives.integration.run_cli(
        replay, __doc__, blocks.primitives.ROOT / "target/static-aead-authentication"))
