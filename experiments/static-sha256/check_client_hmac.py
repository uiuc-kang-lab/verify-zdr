#!/usr/bin/env python3
"""Prove the selected ARM64 client's HMAC-SHA-256 result and scratch erasure for short messages."""

import re
import sys
from pathlib import Path

import check_client_writer_native as writer

HERE = Path(__file__).resolve().parent
CLEAR = writer.primitives.ROOT / "proof/native-wipe/clear_bytes.ml"
LAYOUT = HERE / "client-hmac-layout.json"
SHARED = {
    "hmac_pad_values.ml": ("candidate_hmac_pad", "CANDIDATE_HMAC_PAD_BYTES", "CANDIDATE_HMAC_KEY_BYTES"),
    "hmac_reference.ml": ("noise_hmac_sha256",),
    "hmac_caller_value.ml": ("CANDIDATE_HMAC_PAD_ROUNDTRIP", "SHA256_DIGEST_ROUNDTRIP"),
}
ARTICLES = ("client_hash_pad.ml", "client_hmac_calls.ml", "client_hmac_retire.ml", "client_hmac_short.ml")
MACHINE = ("CANDIDATE_CLIENT_HASH_PAD_SHORT", "CLIENT_HMAC_FIRST_HASH_PAD_VALUES", "CLIENT_HMAC_SECOND_HASH_PAD_VALUES",
           "CLIENT_HMAC_IPAD_WIPE_CALL", "CLIENT_HMAC_OPAD_WIPE_CALL", "CLIENT_HMAC_RETURN",
           "CANDIDATE_CLIENT_WIPE_RETURN", "CANDIDATE_CLIENT_HMAC_SHORT")


def sources(work):
    reference = work / "client_hmac_reference.ml"
    reference.write_text("\n".join(writer.methods.declaration(article, name)
                                    for article, names in SHARED.items() for name in names))
    # Use the existing native proof with the selected client's symbol and bytes.
    clear_names = ("clear_bytes_mc", "CLEAR_BYTES_EXEC", "CLEAR_BYTES_PREFIX_STEP", "CLEAR_BYTES_CORRECT",
                   "CLEAR_BYTES_SUBROUTINE_CORRECT")
    clear_source = "\n\n".join(writer.methods.declaration(CLEAR, name) for name in clear_names) + "\n"
    clear_source = re.sub(r"\bCLEAR_BYTES_", "CLIENT_CLEAR_BYTES_", clear_source)
    clear_source = re.sub(r"\bclear_bytes_mc\b", "client_clear_bytes_mc", clear_source)
    clear_source = clear_source.replace("ZDR_CLEAR_BYTES_BIN", "ZDR_CAND_CLIENT_CLEAR_BIN")
    clear = work / "client_clear.ml"
    clear.write_text(clear_source)
    return (*writer.sources(work), reference, clear, *ARTICLES)


def validate(statements):
    terms = {name: " ".join(body.split()) for name, body in statements.items()}
    if any(terms[name].count("ensures arm") != 1 for name in MACHINE):
        raise ValueError("the method proof contains an unresolved callee")
    hmac = terms["CANDIDATE_CLIENT_HMAC_SHORT"]
    for fragment in ("LENGTH msg < 64", "read PC s = lr", "noise_hmac_sha256 k msg", "bytes256", "word 0"):
        if fragment not in hmac:
            raise ValueError(f"missing HMAC endpoint observation {fragment}")


def replay(artifact, tools, work, expected, fetch, timeout):
    model = writer.initial.check_boundaries.arm_model
    originals = sorted(set(writer.methods.ARTICLES) | set(writer.methods.SHARED) | set(writer.GATE_HELPERS) | set(SHARED))
    receipt = writer.primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources(work), machine=MACHINE,
        conditional={}, tables={}, values=(), shared_symbols=(),
        manifests=[*writer.initial.LAYOUTS, writer.vectors.LAYOUT, LAYOUT], constants=writer.vectors.client_constants,
        inputs=[Path(m.__file__) for m in (writer, writer.initial, writer.vectors, writer.initial.client, writer.methods)]
               + [Path(__file__), CLEAR, Path(model.__file__), model.PATCH, model.LOCK, *(HERE/name for name in originals)],
        model=model,
    )
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    sys.exit(writer.integration.run_cli(replay, __doc__, writer.primitives.ROOT / "target/client-hmac",
                                        writer.initial.client.IMAGE))
