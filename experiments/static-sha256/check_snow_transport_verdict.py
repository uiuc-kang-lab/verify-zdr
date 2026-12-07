#!/usr/bin/env python3
"""Check the original detached-to-public Snow open for either received-tag verdict."""

from pathlib import Path
import json
import sys

import check_snow_transport_length as length

MACHINE = ("CANDIDATE_SNOW_TRANSPORT_OPEN_VERDICT",)
VALUES = ("SNOW_TRANSPORT_VERDICT_GEOMETRY",)


def replay(artifact, tools, work, expected, fetch, timeout):
    base = work / "base.ml"
    base.write_text('needs "arm/proofs/base.ml";;\n')
    sources = [base, *length.model.SOURCES, length.SOURCE / "stream_bytes.ml", length.SOURCE / "chacha_stream_tail.ml"]
    originals = []
    for i, (name, declarations) in enumerate(length.parts()):
        source = length.SOURCE / name
        if declarations:
            originals.append(source)
            selected = work / f"support_{i}_{name}"
            length.blocks.selected_declarations(source, declarations, selected)
            source = selected
        sources.append(source)
    sources.append(length.SOURCE / "snow_transport_verdict.ml")
    layout = json.loads(length.primitives.LAYOUT.read_bytes())
    keys = (*length.blocks.SYMBOLS, "poly_finalize", "poly_final", "dalek_black_box", "aead_noise_decrypt",
            "aead_stream_apply", "aead_stream_drop", "chacha_apply", "chacha_block")
    manifest = work / "snow-open-verdict-layout.json"
    manifest.write_text(json.dumps({k: layout[k] for k in keys}, indent=2) + "\n")
    model = length.model
    checked = (Path(__file__), Path(length.__file__), Path(length.fixed.__file__),
               Path(length.inherited.__file__), Path(length.inherited.auth.__file__),
               Path(length.inherited.sections.__file__), Path(length.blocks.__file__),
               length.SOURCE / "check_stream_methods.py", length.primitives.LAYOUT, Path(model.__file__),
               model.LOCK, model.PATCH, Path(model.arm_model.__file__), model.arm_model.LOCK, model.arm_model.PATCH)
    receipt = length.primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources,
        machine=MACHINE, conditional=(), tables={}, values=VALUES, shared_symbols=("memcpy", "memset"),
        manifests=(manifest,), constants=lambda _elf, _layout: {}, model=model, inputs=(*checked, *originals))
    receipt.update(arm_model=json.loads(model.arm_model.LOCK.read_bytes()), stream_supplement=json.loads(model.LOCK.read_bytes()))
    return receipt


if __name__ == "__main__":
    sys.exit(length.primitives.integration.run_cli(replay, __doc__, length.primitives.ROOT / "target/static-snow-open-verdict"))
