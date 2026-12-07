#!/usr/bin/env python3
"""Prove the selected client's empty second-flight receive adapter against its linked cipher."""

import hashlib
import struct
import sys
from pathlib import Path

import check_client_snow_crypto as cipher
import client_open_relink as relink

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
WRITER = cipher.seal.writer
MODEL = WRITER.initial.check_boundaries.arm_model
SECOND = ROOT / "proof/model-decoder/client-second-layout.json"
LAYOUT = HERE / "client-open-layout.json"
LAYOUTS = (
    *WRITER.initial.LAYOUTS,
    WRITER.vectors.LAYOUT,
    cipher.seal.LAYOUT,
    cipher.LAYOUT,
    SECOND,
    ROOT / "proof/model-decoder/responder-owner-client-layout.json",
    LAYOUT,
)
LOCAL = ("client_open_adapter.ml", "client_open_complete.ml", "client_open_reader.ml")
MACHINE = (
    "CLIENT_SNOW_DECRYPT_KEY_DERIVATION",
    "CLIENT_AEAD_VERIFY_AND_ROUTE",
    "CLIENT_SNOW_DECRYPT_DETACHED_FRESH_KEY",
    "CLIENT_SNOW_DECRYPT_MATCH",
    "CLIENT_SNOW_DECRYPT_ABI_MATCH",
    "CANDIDATE_CLIENT_OPEN_INSTALL_AND_DISPATCH",
    "CANDIDATE_CLIENT_OPEN_RETIRE_AND_VERDICT",
    "CANDIDATE_CLIENT_OPEN_SECOND_FLIGHT",
    "CANDIDATE_CLIENT_SECOND_READ_TAG_BRANCH",
)

VALUES = ("CLIENT_SECOND_READ_OPEN_GEOMETRY",)


def sources(work):
    reader = work / "client_open_reader_image.ml"
    reader.write_text(
        "\n".join(
            cipher.relink.shared.declaration("client_second_gate.ml", n)
            for n in ("client_read_second_mc", "CLIENT_SECOND_READ_EXEC")
        )
        + "\n"
    )
    return (*cipher.sources(work), *relink.write(work), reader, *LOCAL)


def inputs():
    methods = WRITER.methods
    articles = set(methods.ARTICLES) | set(methods.SHARED) | set(WRITER.GATE_HELPERS)
    articles.update(f for f, _ in cipher.seal.client_snow_prefix.ARTICLES)
    articles.update(cipher.relink.article_names())
    modules = (
        WRITER,
        WRITER.initial,
        WRITER.initial.client,
        WRITER.vectors,
        methods,
        cipher,
        cipher.seal,
        cipher.seal.client_snow_prefix,
        cipher.relink,
        relink,
        MODEL,
    )
    return [
        Path(__file__),
        HERE / "client_second_gate.ml",
        MODEL.PATCH,
        MODEL.LOCK,
        cipher.relink.DECLARATIONS,
        relink.DECLARATIONS,
        *(Path(m.__file__) for m in modules),
        *(HERE / f for f in sorted(articles)),
        *relink.inputs(),
    ]


def constants(image, layout):
    values = cipher.constants(image, layout)
    for n, (pc, size) in {
        "client_open": (0x5137D0, 248),
        "client_decrypt": (0x514534, 1156),
        "client_tag_byte": (0x518EA8, 20),
    }.items():
        if (int(layout[n]["pc"], 16), layout[n]["bytes"]) != (pc, size):
            raise ValueError(f"{n} no longer matches the checked call sites")
    slot = 0x5F0D80
    pointer = WRITER.integration.native.elf._linked_data(image, slot, 8, 6, relro=True)
    if pointer != struct.pack("<Q", int(layout["client_decrypt"]["pc"], 16)):
        raise ValueError(
            "selected client's read-only decrypt slot selects another method"
        )
    values["cipher_decrypt"] = {
        "address": hex(slot),
        "target": layout["client_decrypt"]["pc"],
        "sha256": hashlib.sha256(pointer).hexdigest(),
    }
    return values


def validate(proofs):
    body = {n: " ".join(th.split()) for n, th in proofs.items()}
    for n in MACHINE:
        if body[n].count("ensures arm") != 1 or "chacha20_fmov_contract" in body[n]:
            raise ValueError(f"unresolved native execution in {n}")
    if body[MACHINE[-1]].count("read PC s =") != 2:
        raise ValueError(
            "the reader must have one entry and one resulting program counter"
        )
    for n, items in {
        "CLIENT_SNOW_DECRYPT_MATCH": (
            "read PC s = word 5326132",
            "read PC s = lr",
            "snow_handshake_tag",
            "word 6",
        ),
        "CLIENT_SNOW_DECRYPT_ABI_MATCH": ("savedX19", "savedX29", "snow_handshake_tag"),
        "CANDIDATE_CLIENT_OPEN_SECOND_FLIGHT": (
            "read PC s = word 5322704",
            "read PC s = lr",
            "bitval",
            "snow_handshake_tag k (word 0) lo hi = expected",
            "bytes256 obj) s = word 0",
            "word 1184",
            "word 32; tag; word 16; dst",
            "read (memory :> bytes128 tag) s = expected",
        ),
        "CANDIDATE_CLIENT_SECOND_READ_TAG_BRANCH": (
            "read PC s = word 3687904",
            "if snow_handshake_tag k (word 0) lo hi = expected then word 3687920 else word 3688320",
            "read X1 s = word 0",
            "bytes256 obj) s = word 0",
        ),
    }.items():
        for item in items:
            if item not in body[n]:
                raise ValueError(f"{n} lost {item}")


def replay(artifact, tools, work, expected, fetch, timeout):
    receipt = WRITER.primitives.replay_suite(
        artifact,
        tools,
        work,
        expected,
        fetch,
        timeout,
        sources=sources(work),
        machine=MACHINE,
        conditional={},
        tables={},
        values=VALUES,
        shared_symbols=(),
        manifests=LAYOUTS,
        constants=constants,
        inputs=inputs(),
        model=MODEL,
    )
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    sys.exit(
        WRITER.integration.run_cli(
            replay, __doc__, ROOT / "target/client-open", WRITER.initial.client.IMAGE
        )
    )
