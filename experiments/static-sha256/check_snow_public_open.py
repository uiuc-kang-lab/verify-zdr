#!/usr/bin/env python3
"""Replay Snow public-entry opening and the remaining all-length memcpy contract."""
import hashlib
import json
from pathlib import Path
import sys

import check_snow_transport_verdict as verdict

length = verdict.length
MACHINE = (
    "CANDIDATE_SNOW_OPEN_FROM_POLY_INIT", "CANDIDATE_SNOW_OPEN_KEY_AND_CORE",
    "CANDIDATE_SNOW_OPEN_AFTER_COPY", "CANDIDATE_SNOW_OPEN_PUBLIC_64",
)
CONDITIONAL = ("CANDIDATE_SNOW_OPEN_PUBLIC_WITH_COPY",)
VALUES = ("SNOW_OPEN_PUBLIC_GEOMETRY",)
KEY = (
    ("aead_call.ml", ("aead_noise_encrypt_mc", "AEAD_NOISE_ENCRYPT_EXEC", "aead_noise_block_zero")),
    ("poly1305_key.ml", ("candidate_poly_key_mc", "CANDIDATE_POLY_KEY_EXEC", "CANDIDATE_POLY1305_KEY")),
    ("snow_chacha_state.ml", ("SNOW_CHACHA_INITIAL_WORDS", "SNOW_CHACHA_INITIAL_COUNTER")),
    ("snow_stream_key.ml", ("CANDIDATE_SNOW_STREAM_COPY_KEY", "CANDIDATE_SNOW_STREAM_KEY_TAIL",
                            "CANDIDATE_SNOW_STREAM_BLOCK_ZERO_WITH_FMOV")),
    ("snow_poly_init.ml", ("CANDIDATE_SNOW_DECRYPT_BLOCK_ZERO_READY", "SNOW_POLY_KEY_IMAGE",
                          "snow_poly_init_call", "CANDIDATE_SNOW_DECRYPT_POLY_INIT")),
)
NEW = ("snow_public_dispatch_verdict.ml", "snow_public_key_core.ml", "snow_public_copy_return.ml",
       "snow_public_open.ml")


def sigma(data, _layout):
    address = 0x2002F0
    raw = length.primitives.native.elf._linked_data(data, address, 16, 4)
    if raw != b"expand 32-byte k":
        raise ValueError("different linked ChaCha constant")
    return {"chacha_constant": {"address": hex(address), "bytes": len(raw),
                                "sha256": hashlib.sha256(raw).hexdigest(), "relro": False}}


def replay(artifact, tools, work, expected, fetch, timeout):
    base = work / "base.ml"
    base.write_text('needs "arm/proofs/base.ml";;\n')
    sources = [base, *length.model.SOURCES, length.SOURCE / "stream_bytes.ml", length.SOURCE / "chacha_stream_tail.ml"]
    originals = []
    for i, (filename, declarations) in enumerate([*length.parts(), ("snow_transport_verdict.ml", ()), *KEY]):
        source = length.SOURCE / filename
        if declarations:
            originals.append(source)
            selected = work / f"support_{i}_{filename}"
            length.blocks.selected_declarations(source, declarations, selected)
            source = selected
        sources.append(source)
    sources.extend(length.SOURCE / f for f in NEW)
    symbols = (*length.blocks.SYMBOLS, "poly_finalize", "poly_final", "dalek_black_box", "aead_noise_decrypt",
               "aead_stream_apply", "aead_stream_drop", "chacha_apply", "chacha_block", "aead_noise_encrypt", "poly_key")
    layout = json.loads(length.primitives.LAYOUT.read_bytes())
    manifest = work / "snow-public-open-layout.json"
    manifest.write_text(json.dumps({k: layout[k] for k in symbols}, indent=2) + "\n")
    model = length.model
    checked = (Path(__file__), Path(verdict.__file__), Path(length.__file__), Path(length.fixed.__file__),
               Path(length.inherited.__file__), Path(length.inherited.auth.__file__), Path(length.inherited.sections.__file__),
               Path(length.blocks.__file__), length.SOURCE / "check_stream_methods.py", length.primitives.LAYOUT,
               Path(model.__file__), model.LOCK, model.PATCH, Path(model.arm_model.__file__), model.arm_model.LOCK,
               model.arm_model.PATCH)
    receipt = length.primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources, machine=MACHINE, conditional=CONDITIONAL,
        tables={}, values=VALUES, shared_symbols=("memcpy", "memset"), manifests=(manifest,), constants=sigma,
        model=model, inputs=(*checked, *originals))
    if receipt["theorems"][CONDITIONAL[0]].count("ensures arm") != 2:
        raise ValueError("the all-length public theorem must have exactly one native call premise")
    receipt.update(arm_model=json.loads(model.arm_model.LOCK.read_bytes()), stream_supplement=json.loads(model.LOCK.read_bytes()))
    return receipt


if __name__ == "__main__":
    sys.exit(length.primitives.integration.run_cli(replay, __doc__, length.primitives.ROOT / "target/static-snow-public-open"))
