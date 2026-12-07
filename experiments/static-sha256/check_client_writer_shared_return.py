#!/usr/bin/env python3
"""Check the selected client's three shared-secret outcomes through their original writer returns."""

from pathlib import Path
import sys

import check_client_hkdf as hkdf
import check_client_hkdf_record as record
import check_client_sealed_record as sealed

HERE = Path(__file__).resolve().parent
ARTICLE = "client_writer_shared_record.ml"
MACHINE = ("CANDIDATE_CLIENT_WRITER_SHARED_RETURN",)
VALUES = ("CLIENT_SHARED_INPUT_HALVES", "CLIENT_WRITER_HKDF_RECORD_LAYOUT")


def sources(work):
    generated = [*record.sources(work), ARTICLE]
    return tuple(dict.fromkeys(generated))


def validate(statements):
    term = " ".join(statements[MACHINE[0]].split())
    fragments = ("if present /\\ ~(low = word 0 /\\ high = word 0)", "read PC s = word (3688868 + 104)", "read PC s = lr", "read X0 s = word 1",
                 "noise_hkdf_sha256 oldck", "snow_handshake_tag", "noise_handshake_transcript_hash",
                 "bytes256 dst) s = pub", "bytes256 cipherobj) s = word 0", "read X0 s = word 0", "bytes512")
    if term.count("ensures arm") != 1 or any(fragment not in term for fragment in fragments):
        raise ValueError("incomplete selected-client extract, expansion, tag, publication or retirement")


def replay(artifact, tools, work, expected, fetch, timeout):
    crypto = sealed.crypto
    seal = crypto.seal
    hmac = hkdf.hmac
    writer = seal.writer
    model = writer.initial.check_boundaries.arm_model
    originals = (set(writer.methods.ARTICLES) | set(writer.methods.SHARED) | set(writer.GATE_HELPERS)
                 | {f for f, _ in seal.client_snow_prefix.ARTICLES}
                 | set(crypto.relink.article_names()) | set(hmac.SHARED) | set(hkdf.REFERENCE))
    receipt = writer.primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources(work), machine=MACHINE,
        conditional={}, tables={}, values=VALUES, shared_symbols=(),
        manifests=[*writer.initial.LAYOUTS, writer.vectors.LAYOUT, seal.LAYOUT, crypto.LAYOUT,
                   hmac.LAYOUT, hkdf.LAYOUT], constants=crypto.constants, model=model,
        inputs=[Path(m.__file__) for m in (sealed, crypto, seal, seal.client_snow_prefix, crypto.relink,
                                            hkdf, hmac, writer, writer.initial, writer.initial.client,
                                            writer.vectors, writer.methods)]
               + [Path(__file__), Path(record.__file__), hmac.CLEAR, crypto.relink.DECLARATIONS, Path(model.__file__),
                  model.PATCH, model.LOCK, *(HERE / n for n in sorted(originals))],
    )
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    writer = hkdf.hmac.writer
    sys.exit(writer.integration.run_cli(replay, __doc__, writer.primitives.ROOT / "target/client-writer-shared-return",
                                        writer.initial.client.IMAGE))
