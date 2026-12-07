#!/usr/bin/env python3
"""Relink and prove the selected ARM64 client's Snow empty-handshake encryption value."""
import sys
from pathlib import Path

import check_client_writer_seal as seal
import client_snow_relink as relink

HERE = Path(__file__).resolve().parent
LAYOUT = HERE / "client-snow-crypto-layout.json"
MACHINE = ("CLIENT_SNOW_STREAM_BLOCK_ZERO", "CLIENT_SNOW_ENCRYPT_POLY_INIT", "CANDIDATE_CLIENT_SNOW_POLY1305_KEY",
           "CLIENT_SNOW_ENCRYPT_DETACHED_RETURN", "CLIENT_SNOW_ENCRYPT_POST_KEY_RETURN",
           "CLIENT_SNOW_ENCRYPT_EMPTY_HANDSHAKE", "CLIENT_SNOW_ENCRYPT_EMPTY_HANDSHAKE_RFC8439",
           "CLIENT_SNOW_ENCRYPT_HANDSHAKE_WRITER_ABI")
VALUES = ("SNOW_HANDSHAKE_TAG_RFC8439",)


def constants(data, layout):
    fixed = {
        "aead_stream_drop":0x5163d8, "chacha_block":0x5167b0, "chacha_apply":0x5169f0,
        "client_detached_decrypt":0x516d58, "client_detached_encrypt":0x51711c, "client_stream_apply":0x51736c,
        "poly_block":0x5179e0, "poly_finalize":0x517b04, "poly_proc":0x517b3c, "poly_final":0x517b44, "poly_key":0x517c68,
    }
    if any(int(layout[k]["pc"],16) != addr for k,addr in fixed.items()):
        raise ValueError("client cryptographic method address differs from the proof")
    return seal.constants(data, layout)


def validate(statements):
    terms = {n:" ".join(v.split()) for n,v in statements.items()}
    for n in MACHINE:
        if terms[n].count("ensures arm") != 1 or "chacha20_fmov_contract" in terms[n]:
            raise ValueError(f"{n} must discharge the native calls and transfer semantics")
    complete = terms["CLIENT_SNOW_ENCRYPT_EMPTY_HANDSHAKE_RFC8439"]
    for fragment in ("read PC s = word 5327288", "read PC s = lr", "read X0 s = word 16", "poly1305_reference"):
        if fragment not in complete:
            raise ValueError("missing the physical encrypt endpoint or RFC tag value")
    if "client_snow_encrypt_writer_regs bank s" not in terms["CLIENT_SNOW_ENCRYPT_HANDSHAKE_WRITER_ABI"]:
        raise ValueError("missing the sealing adapter's restored register bank")


def sources(work):
    return (*seal.sources(work), *relink.write(work))


def replay(artifact, tools, work, expected, fetch, timeout):
    writer = seal.writer
    initial = writer.initial
    model = initial.check_boundaries.arm_model
    methods = writer.methods
    originals = sorted(set(methods.ARTICLES) | set(methods.SHARED) | set(writer.GATE_HELPERS)
                       | {f for f,_ in seal.client_snow_prefix.ARTICLES} | set(relink.article_names()))
    receipt = writer.primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources(work),
        machine=MACHINE, conditional={}, tables={}, values=VALUES, shared_symbols=(),
        manifests=[*initial.LAYOUTS, writer.vectors.LAYOUT, seal.LAYOUT, LAYOUT], constants=constants,
        inputs=[Path(m.__file__) for m in (writer, seal, seal.client_snow_prefix, initial, writer.vectors,
                                          initial.client, methods, relink)]
               + [Path(__file__), relink.DECLARATIONS, Path(model.__file__), model.PATCH, model.LOCK, *(HERE/n for n in originals)],
        model=model,
    )
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    sys.exit(seal.writer.integration.run_cli(replay, __doc__, seal.writer.primitives.ROOT/"target/client-snow-crypto",
                                              seal.writer.initial.client.IMAGE))
