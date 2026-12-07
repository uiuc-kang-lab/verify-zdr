#!/usr/bin/env python3
"""Check the selected client's empty handshake record from HKDF return through writer return."""

import sys
from pathlib import Path

import check_client_snow_crypto as crypto

HERE = Path(__file__).resolve().parent
ARTICLES = ("client_writer_live_call.ml", "client_writer_sealed_record.ml")
MACHINE = ("CANDIDATE_CLIENT_WRITER_SNOW_LIVE_CALL", "CANDIDATE_CLIENT_WRITER_SEALED_RECORD")
VALUES = ("CLIENT_WRITER_SEALED_RECORD_LAYOUT",)


def validate(statements):
    term = " ".join(statements[MACHINE[1]].split())
    required = (
        "read PC s = word (3688868 + 220)",
        "read PC s = lr",
        "read X0 s = word 1",
        "snow_handshake_tag key (word 0) lo hi",
        "noise_handshake_transcript_hash",
        "read (memory :> bytes256 dst) s = pub",
        "read (memory :> bytes256 state) s = ck",
        "read (memory :> bytes256 cipherobj) s = word 0",
    )
    if term.count("ensures arm") != 1 or any(fragment not in term for fragment in required):
        raise ValueError("expected original writer endpoints, RFC authentication tag, new state and erased key")


def replay(artifact, tools, work, expected, fetch, timeout):
    seal = crypto.seal
    writer = seal.writer
    initial = writer.initial
    model = initial.check_boundaries.arm_model
    methods = writer.methods
    upstream = (set(methods.ARTICLES) | set(methods.SHARED) | set(writer.GATE_HELPERS)
                | {f for f, _ in seal.client_snow_prefix.ARTICLES} | set(crypto.relink.article_names()))
    receipt = writer.primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout,
        sources=(*crypto.sources(work), *ARTICLES), machine=MACHINE, conditional={}, tables={}, values=VALUES,
        shared_symbols=(), manifests=[*initial.LAYOUTS, writer.vectors.LAYOUT, seal.LAYOUT, crypto.LAYOUT],
        constants=crypto.constants, model=model,
        inputs=[Path(m.__file__) for m in (crypto, writer, seal, seal.client_snow_prefix, initial, writer.vectors,
                                           initial.client, methods, crypto.relink)]
               + [Path(__file__), crypto.relink.DECLARATIONS, Path(model.__file__), model.PATCH, model.LOCK,
                  *(HERE / name for name in sorted(upstream))],
    )
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    writer = crypto.seal.writer
    sys.exit(writer.integration.run_cli(replay, __doc__, writer.primitives.ROOT / "target/client-sealed-record",
                                        writer.initial.client.IMAGE))
