#!/usr/bin/env python3
"""Check matching 32-byte detached Snow opens through the public return on the six-class model."""

import sys
from pathlib import Path

import check_snow_transport_open as inherited

blocks = inherited.blocks
SOURCES = (
    "snow_transport_accept32.ml",
    "snow_transport_accept_return.ml",
    "snow_transport_authenticated32.ml",
)
MACHINE = (
    "SNOW_STREAM_XOR32_WORDS",
    "SNOW_STREAM_XOR32_TAIL",
    "CANDIDATE_SNOW_TRANSPORT_STREAM32",
    "CANDIDATE_SNOW_TRANSPORT_ACCEPT32_RETURN",
    "CANDIDATE_SNOW_TRANSPORT_AUTHENTICATED32",
    "CANDIDATE_SNOW_TRANSPORT_OPEN32",
)
VALUES = ("SNOW_TRANSPORT_OPEN32_GEOMETRY",)
CORE = (
    ("chacha_core.ml", ()),
    ("chacha_core_suffix.ml", ()),
    ("chacha_core_composition.ml", ()),
    ("chacha_core_bulk.ml", ("candidate_chacha_apply_mc", "CANDIDATE_CHACHA_BULK_ROUNDS_EXEC")),
    ("chacha_core_bulk_output.ml", ("CANDIDATE_CHACHA_BULK_OUTPUT_EXEC", "CANDIDATE_CHACHA20_BULK_EMPTY")),
    ("chacha_native_block.ml", ("CANDIDATE_CHACHA20_SCALAR_FMOV",)),
    ("snow_stream_key.ml", (
        "SNOW_STREAM_PARTIAL_EXEC", "snow_chacha_row", "snow_key_raw",
        "snow_key_pad", "SNOW_CHACHA_ROW_FIELDS", "SNOW_STREAM_BLOCK_IMAGE",
        "SNOW_STREAM_BULK_IMAGE",
    )),
    ("snow_chacha_state.ml", ("snow_chacha_initial",)),
    ("snow_poly_init.ml", ("snow_poly_pad_words",)),
)


def replay(artifact, tools, work, expected, fetch, timeout):
    # The complete scalar ChaCha source supplies CHACHA20_ZX32. Retain the
    # remaining open-wrapper and authenticator prerequisites in their prior order.
    common = tuple(row for row in inherited.IMPORTS if row[0] != "chacha_core.ml")
    stream_image, rest = common[0], common[1:]
    support = inherited.auth.support_modules() + (stream_image,) + CORE + rest
    return blocks.replay(
        artifact, tools, work, expected, fetch, timeout, support=support,
        proof_sources=blocks.BLOCK_SOURCES + inherited.sections.SECTIONS + (
            "aead_auth_carry.ml", "aead_decrypt_mac.ml", "aead_decrypt_authenticate.ml",
            "aead_decrypt_entry.ml",
        ) + inherited.SOURCES + SOURCES,
        symbols=blocks.SYMBOLS + (
            "poly_finalize", "poly_final", "dalek_black_box", "aead_noise_decrypt",
            "aead_stream_apply", "aead_stream_drop", "chacha_apply", "chacha_block",
        ),
        machine=MACHINE, values=VALUES,
        extra_inputs=tuple(Path(x.__file__) for x in (inherited, inherited.auth, inherited.sections))
        + (Path(__file__),),
    )


if __name__ == "__main__":
    sys.exit(blocks.primitives.integration.run_cli(
        replay, __doc__, blocks.primitives.ROOT / "target/static-snow-transport-accept"))
