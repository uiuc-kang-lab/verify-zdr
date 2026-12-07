#!/usr/bin/env python3
"""Check the linked ARM64 client HKDF from the original entry through both returned output blocks."""

from pathlib import Path
import sys

import check_client_hmac as hmac

HERE = Path(__file__).resolve().parent
LAYOUT = HERE / "client-hkdf-layout.json"
ARTICLES = ("client_hkdf_calls.ml", "client_hkdf_short.ml")
REFERENCE = {
    "hmac_reference.ml": ("SHA256_DIGEST_NUM_BOUND", "NOISE_HMAC_SHA256_BOUND", "noise_hkdf_sha256"),
    "hkdf_write.ml": ("CANDIDATE_HKDF_EXPAND2_BYTES",),
    "hkdf_schedule.ml": ("CANDIDATE_HKDF_EXPAND2_NUMBER",),
}
MACHINE = ("CLIENT_HKDF_EXTRACT_CALL", "CLIENT_HKDF_EXPAND1_CALL", "CLIENT_HKDF_EXPAND2_CALL",
           "CLIENT_HKDF_WIPE_EXPAND2_CALL", "CLIENT_HKDF_RETURN_WIPE", "CANDIDATE_CLIENT_HKDF_PAIR")


def sources(work):
    reference = work / "client_hkdf_reference.ml"
    reference.write_text("\n".join(hmac.writer.methods.declaration(f, name)
                                    for f, names in REFERENCE.items() for name in names))
    return (*hmac.sources(work), reference, *ARTICLES)


def validate(statements):
    terms = {name: " ".join(body.split()) for name, body in statements.items()}
    term = terms["CANDIDATE_CLIENT_HKDF_PAIR"]
    for fragment in ("LENGTH msg = 32", "read PC s = lr", "FST (noise_hkdf_sha256 key msg)",
                     "SND (noise_hkdf_sha256 key msg)", "word 0"):
        if fragment not in term:
            raise ValueError(f"missing HKDF output or erasure observation {fragment}")
    if any(terms[n].count("ensures arm") != 1 for n in MACHINE):
        raise ValueError("a native execution premise remains")


def replay(artifact, tools, work, expected, fetch, timeout):
    writer = hmac.writer
    model = writer.initial.check_boundaries.arm_model
    originals = sorted(set(writer.methods.ARTICLES) | set(writer.methods.SHARED) | set(writer.GATE_HELPERS)
                       | set(hmac.SHARED) | set(REFERENCE))
    receipt = writer.primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources(work), machine=MACHINE,
        conditional={}, tables={}, values=(), shared_symbols=(),
        manifests=[*writer.initial.LAYOUTS, writer.vectors.LAYOUT, hmac.LAYOUT, LAYOUT],
        constants=writer.vectors.client_constants, model=model,
        inputs=[Path(m.__file__) for m in (hmac, writer, writer.initial, writer.vectors, writer.initial.client, writer.methods)]
               + [Path(__file__), hmac.CLEAR, Path(model.__file__), model.PATCH, model.LOCK,
                  *(HERE / name for name in originals)],
    )
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    writer = hmac.writer
    sys.exit(writer.integration.run_cli(replay, __doc__, writer.primitives.ROOT / "target/client-hkdf",
                                        writer.initial.client.IMAGE))
