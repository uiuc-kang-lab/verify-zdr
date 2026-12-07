#!/usr/bin/env python3
"""Replay the Snow open wrapper, full detached RFC tag route and detached rejection to RET."""

import sys
from pathlib import Path

import check_aead_authentication as auth
import check_aead_blocks as blocks
import check_aead_sections as sections

SOURCES = (
    "snow_transport_open.ml",
    "snow_transport_auth.ml",
    "snow_transport_reject.ml",
    "snow_transport_stream_bank.ml",
)
EXPORTS = tuple(
    "CANDIDATE_SNOW_TRANSPORT_" + label
    for label in (
        "COPY_ARGUMENTS",
        "DETACHED_DISPATCH",
        "AUTH_ENTRY",
        "AUTH_BRANCH",
        "AUTH_FRAMED",
        "AUTHENTICATE",
        "REJECT",
        "RETURN",
        "COMPLETE_RETURN",
        "REJECT_PUBLIC_RETURN",
        "STREAM_SAVE",
        "STREAM_RESTORE",
    )
)
VALUES = ("SNOW_TRANSPORT_SERVICE_GEOMETRY",)
IMPORTS = (
    (
        "aead_stream_empty.ml",
        (
            "aead_stream_apply_mc",
            "AEAD_STREAM_START_EXEC",
            "AEAD_STREAM_LIMIT_EXEC",
            "AEAD_STREAM_EMPTY_CALL_EXEC",
            "AEAD_STREAM_RETURN_EXEC",
        ),
    ),
    ("chacha_core.ml", ("CHACHA20_ZX32",)),
    (
        "chacha_stream_front.ml",
        (
            "CHACHA20_STREAM_MASK63",
            "CHACHA20_STREAM_LENGTH",
            "CHACHA20_STREAM_AVAILABLE",
        ),
    ),
    ("aead_call.ml", ("aead_noise_decrypt_mc", "AEAD_NOISE_DECRYPT_EXEC")),
    (
        "aead_tag_reject.ml",
        (
            "aead_stream_drop_mc",
            "AEAD_STREAM_DROP_EXEC",
            "CANDIDATE_AEAD_DROP_KEYSTREAM",
        ),
    ),
    ("snow_decrypt_abi.ml", ("CANDIDATE_SNOW_DECRYPT_RESTORE",)),
)


def replay(artifact, tools, work, expected, fetch, timeout):
    return blocks.replay(
        artifact,
        tools,
        work,
        expected,
        fetch,
        timeout,
        support=auth.support_modules() + IMPORTS,
        proof_sources=blocks.BLOCK_SOURCES
        + sections.SECTIONS
        + (
            "aead_auth_carry.ml",
            "aead_decrypt_mac.ml",
            "aead_decrypt_authenticate.ml",
            "aead_decrypt_entry.ml",
        )
        + SOURCES,
        symbols=blocks.SYMBOLS
        + (
            "poly_finalize",
            "poly_final",
            "dalek_black_box",
            "aead_noise_decrypt",
            "aead_stream_apply",
            "aead_stream_drop",
        ),
        machine=EXPORTS,
        values=VALUES,
        extra_inputs=(Path(__file__), Path(auth.__file__), Path(sections.__file__)),
    )


if __name__ == "__main__":
    sys.exit(
        blocks.primitives.integration.run_cli(
            replay,
            __doc__,
            blocks.primitives.ROOT / "target/static-snow-transport-open",
        )
    )
