#!/usr/bin/env python3
"""Check the selected client's native empty Split, second-reader DH gate and transport-key stores."""

import sys
from pathlib import Path

import check_client_hkdf as hkdf

HERE = Path(__file__).resolve().parent
PAIRED_LAYOUT = (
    HERE.parents[1] / "proof/model-decoder/responder-owner-client-layout.json"
)
ARTICLES = ("client_split_hkdf.ml", "client_second_gate.ml", "client_second_install.ml")
MACHINE = (
    "CANDIDATE_CLIENT_SPLIT_HKDF",
    "CANDIDATE_CLIENT_SECOND_LOW_ORDER",
    "CANDIDATE_CLIENT_AUTHENTICATED_SPLIT_CALL",
    "CANDIDATE_CLIENT_SECOND_REJECTS",
    "CANDIDATE_CLIENT_SPLIT_KEY_SAVE",
    "CANDIDATE_CLIENT_SPLIT_INSTALL",
)


def validate(statements):
    terms = {k: " ".join(v.split()) for k, v in statements.items()}
    for k in MACHINE:
        if terms[k].count("ensures arm") != 1:
            raise ValueError("unexpected native behavior premise in " + k)
    top = terms[MACHINE[0]]
    for term in (
        "noise_hkdf_sha256 key []",
        "FST",
        "SND",
        "word 1",
        "word 0",
        "read PC s = lr",
    ):
        if term not in top:
            raise ValueError("unexpected Split theorem " + term)


def replay(artifact, tools, work, expected, fetch, timeout):
    writer = hkdf.hmac.writer
    model = writer.initial.check_boundaries.arm_model
    originals = sorted(
        set(writer.methods.ARTICLES)
        | set(writer.methods.SHARED)
        | set(writer.GATE_HELPERS)
        | set(hkdf.hmac.SHARED)
        | set(hkdf.REFERENCE)
    )
    slice_decoder = work / "client_second_slice.ml"
    slice_decoder.write_text(
        writer.methods.declaration("cipher_dispatch.ml", "cipher_caller_exec")
    )
    receipt = writer.primitives.replay_suite(
        artifact,
        tools,
        work,
        expected,
        fetch,
        timeout,
        sources=(*hkdf.sources(work), slice_decoder, *ARTICLES),
        machine=MACHINE,
        conditional={},
        tables={},
        values=(),
        shared_symbols=(),
        manifests=[
            *writer.initial.LAYOUTS,
            writer.vectors.LAYOUT,
            hkdf.hmac.LAYOUT,
            hkdf.LAYOUT,
            PAIRED_LAYOUT,
        ],
        constants=writer.vectors.client_constants,
        model=model,
        inputs=[
            Path(m.__file__)
            for m in (
                hkdf,
                hkdf.hmac,
                writer,
                writer.initial,
                writer.vectors,
                writer.initial.client,
                writer.methods,
            )
        ]
        + [
            Path(__file__),
            hkdf.hmac.CLEAR,
            Path(model.__file__),
            model.PATCH,
            model.LOCK,
            HERE / "cipher_dispatch.ml",
            *(HERE / n for n in originals),
        ],
    )
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    writer = hkdf.hmac.writer
    sys.exit(
        writer.integration.run_cli(
            replay,
            __doc__,
            writer.primitives.ROOT / "target/client-second-crypto",
            writer.initial.client.IMAGE,
        )
    )
