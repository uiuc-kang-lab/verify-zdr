#!/usr/bin/env python3
"""Replay matching Snow opens over arbitrary accepted lengths on the eight-class AArch64 model."""

import json
from pathlib import Path
import sys

import check_snow_transport_accept as fixed
import check_stream_model as model

blocks = fixed.blocks
inherited = fixed.inherited
primitives = blocks.primitives
SOURCE = primitives.HERE
STREAM = (
    "chacha_stream_full_blocks.ml", "chacha_stream_generate.ml", "chacha_stream_short_generate.ml",
    "chacha_stream_block_bytes.ml", "chacha_stream_short_bytes.ml", "chacha_stream_short_return.ml",
    "chacha_stream_bulk_prefix.ml", "chacha_stream_final_block.ml", "chacha_stream_mixed.ml",
    "chacha_stream_fresh.ml",
)
NEW = (
    "snow_stream_saved_blocks.ml", "snow_stream_saved_tail.ml", "snow_stream_saved_mixed.ml",
    "snow_stream_saved_all.ml", "snow_transport_length_return.ml", "snow_transport_length_auth.ml",
    "snow_transport_input_bytes.ml", "snow_transport_open_length.ml", "snow_transport_plaintext.ml",
)
MACHINE = (
    "CANDIDATE_SNOW_STREAM_FULL_BLOCKS", "CANDIDATE_SNOW_STREAM_SHORT", "CANDIDATE_SNOW_STREAM_MIXED",
    "CANDIDATE_SNOW_STREAM_ANY", "CANDIDATE_SNOW_TRANSPORT_STREAM_PUBLIC",
    "CANDIDATE_SNOW_TRANSPORT_AUTHENTICATED_LENGTH", "CANDIDATE_SNOW_TRANSPORT_OPEN", "CANDIDATE_SNOW_TRANSPORT_OPEN_BYTES",
)
VALUES = ("SNOW_OPEN_SNAPSHOT_BLOCK", "SNOW_OPEN_SNAPSHOT_TAIL", "SNOW_OPEN_PLAINTEXT_BYTES", "SNOW_TRANSPORT_OPEN_LENGTH_GEOMETRY")


def parts():
    initial = list(inherited.auth.support_modules())
    core = [(f, ()) for f in (
        "chacha_core.ml", "chacha_core_suffix.ml", "chacha_core_composition.ml", "chacha_core_bulk.ml",
        "chacha_core_bulk_output.ml", "chacha_core_bulk_composition.ml", "chacha_native_block.ml",
        "chacha_native_iteration.ml", "chacha_native_bulk.ml", "chacha_native_bulk_abi.ml",
        "aead_stream_empty.ml",
    )]
    base = [(f, d) for f, d in inherited.IMPORTS if f not in ("aead_stream_empty.ml", "chacha_core.ml", "chacha_stream_front.ml")]
    stream = [(f, d) for f, d in fixed.CORE if f.startswith("snow_")]
    known = [("chacha_stream_front.ml", ()), *base, *stream]
    mathematics = [*blocks.BLOCK_SOURCES, *inherited.sections.SECTIONS,
                   "aead_auth_carry.ml", "aead_decrypt_mac.ml", "aead_decrypt_authenticate.ml", "aead_decrypt_entry.ml",
                   *inherited.SOURCES, *STREAM]
    shared = (
        ("snow_transport_accept_return.ml", ("SNOW_OPEN_SLOT64", "snow_open_byte_field", "snow_open_cleanup_images", "snow_transport_call_normalize")),
        ("snow_transport_authenticated32.ml", ("SNOW_OPEN_SLOT8", "SNOW_OPEN_SLOT32")),
    )
    return [*initial, *core, *known, *((f, ()) for f in mathematics), *shared, *((f, ()) for f in NEW)]


def replay(artifact, tools, work, expected, fetch, timeout):
    base = work / "base.ml"
    base.write_text('needs "arm/proofs/base.ml";;\n')
    sources = [base, *model.SOURCES, SOURCE / "stream_bytes.ml", SOURCE / "chacha_stream_tail.ml"]
    originals = []
    for i, (name, declarations) in enumerate(parts()):
        source = SOURCE / name
        if declarations:
            originals.append(source)
            dest = work / f"support_{i}_{name}"
            blocks.selected_declarations(source, declarations, dest)
            source = dest
        sources.append(source)
    symbols = (*blocks.SYMBOLS, "poly_finalize", "poly_final", "dalek_black_box", "aead_noise_decrypt",
               "aead_stream_apply", "aead_stream_drop", "chacha_apply", "chacha_block")
    layout = json.loads(primitives.LAYOUT.read_bytes())
    manifest = work / "snow-open-length-layout.json"
    manifest.write_text(json.dumps({key: layout[key] for key in symbols}, indent=2) + "\n")
    files = (Path(__file__), Path(fixed.__file__), Path(inherited.__file__), Path(inherited.auth.__file__),
             Path(inherited.sections.__file__), Path(blocks.__file__), SOURCE / "check_stream_methods.py",
             Path(model.__file__), model.LOCK, model.PATCH, Path(model.arm_model.__file__), model.arm_model.LOCK,
             model.arm_model.PATCH, primitives.LAYOUT, *originals)
    receipt = primitives.replay_suite(artifact, tools, work, expected, fetch, timeout,
        sources=sources, machine=MACHINE, conditional=(), tables={}, values=VALUES, shared_symbols=("memcpy", "memset"),
        manifests=(manifest,), constants=lambda _elf, _layout: {}, model=model, inputs=files)
    receipt.update(arm_model=json.loads(model.arm_model.LOCK.read_bytes()), stream_supplement=json.loads(model.LOCK.read_bytes()))
    return receipt


if __name__ == "__main__":
    sys.exit(primitives.integration.run_cli(replay, __doc__, primitives.ROOT / "target/static-snow-transport-length"))
