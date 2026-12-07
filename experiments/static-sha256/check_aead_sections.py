#!/usr/bin/env python3
"""Replay the candidate's length checks, block processing and zero padding for associated data and ciphertext."""
from pathlib import Path
import sys

import check_aead_blocks as blocks


SECTIONS = ("aead_padded_words.ml", "aead_auth_section.ml", "aead_auth_start.ml", "aead_auth_input.ml")
MACHINE = tuple(f"CANDIDATE_AEAD_{method}_{section}_{cut}"
                for method in ("ENCRYPT", "DECRYPT") for section in ("AAD", "TEXT")
                for cut in ("LENGTH_SECTION", "START", "PADDED_INPUT", "PADDED_INPUT_MOD"))
VALUES = ("AEAD_POLY_SEGMENT_SPLIT", "AEAD_POLY_PADDED_VALUE", "AEAD_POLY_PADDED_WORD_BYTES")
SUPPORT = (("dalek_inversion_domain.ml", ("dalek_region_layout", "dalek_framed_read")),)


def replay(artifact, tools, work, expected, fetch, timeout):
    return blocks.replay(artifact, tools, work, expected, fetch, timeout,
                         support=blocks.SUPPORT + SUPPORT, proof_sources=blocks.BLOCK_SOURCES + SECTIONS,
                         machine=MACHINE, values=VALUES, extra_inputs=(Path(__file__),))


if __name__ == "__main__":
    sys.exit(blocks.primitives.integration.run_cli(
        replay, __doc__, blocks.primitives.ROOT / "target/static-aead-sections"))
