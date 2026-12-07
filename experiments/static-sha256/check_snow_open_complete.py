#!/usr/bin/env python3
"""Prove the complete linked musl memcpy and public Snow opening for all admitted lengths."""
import json
from pathlib import Path
import sys

import check_snow_public_open as public

length = public.length
MACHINE = ("MUSL_COPY_SUFFIX", "CANDIDATE_MUSL_MEMCPY", "CANDIDATE_SNOW_OPEN_PUBLIC")
NEW = ("musl_memcpy_blocks.ml", "musl_memcpy_suffix.ml", "musl_memcpy_large.ml", "musl_memcpy_short.ml",
       "snow_public_open_complete.ml")


def replay(artifact, tools, work, expected, fetch, timeout):
    base = work / "base.ml"
    base.write_text('needs "arm/proofs/base.ml";;\n')
    sources = [base, *length.model.SOURCES, length.SOURCE / "stream_bytes.ml", length.SOURCE / "chacha_stream_tail.ml"]
    originals = []
    for i, (filename, declarations) in enumerate([*length.parts(), ("snow_transport_verdict.ml", ()), *public.KEY]):
        source = length.SOURCE / filename
        if declarations:
            originals.append(source)
            selected = work / f"support_{i}_{filename}"
            length.blocks.selected_declarations(source, declarations, selected)
            source = selected
        sources.append(source)
    sources.extend(length.SOURCE / f for f in (*public.NEW, *NEW))
    symbols = (*length.blocks.SYMBOLS, "poly_finalize", "poly_final", "dalek_black_box", "aead_noise_decrypt",
               "aead_stream_apply", "aead_stream_drop", "chacha_apply", "chacha_block", "aead_noise_encrypt", "poly_key")
    layout = json.loads(length.primitives.LAYOUT.read_bytes())
    manifest = work / "snow-public-open-layout.json"
    manifest.write_text(json.dumps({k: layout[k] for k in symbols}, indent=2) + "\n")
    model = length.model
    checked = (Path(__file__), Path(public.__file__), Path(public.verdict.__file__), Path(length.__file__), Path(length.fixed.__file__),
               Path(length.inherited.__file__), Path(length.inherited.auth.__file__), Path(length.inherited.sections.__file__),
               Path(length.blocks.__file__), length.SOURCE / "check_stream_methods.py", length.primitives.LAYOUT,
               Path(model.__file__), model.LOCK, model.PATCH, Path(model.arm_model.__file__), model.arm_model.LOCK,
               model.arm_model.PATCH)
    receipt = length.primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources, machine=MACHINE, conditional=(),
        tables={}, values=(), shared_symbols=("memcpy", "memset"), manifests=(manifest,), constants=public.sigma,
        model=model, inputs=(*checked, *originals))
    receipt.update(arm_model=json.loads(model.arm_model.LOCK.read_bytes()), stream_supplement=json.loads(model.LOCK.read_bytes()))
    return receipt


if __name__ == "__main__":
    sys.exit(length.primitives.integration.run_cli(replay, __doc__, length.primitives.ROOT / "target/static-snow-open-complete"))
