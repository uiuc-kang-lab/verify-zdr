#!/usr/bin/env python3
"""Verify the selected client's native X25519 entry through all 255 rounds and RET."""

import hashlib
import json
from pathlib import Path
import re
import struct
import sys

import check_client_initial_sha as initial
import check_primitives as primitives
import client_initial_sha_methods as helpers

HERE = Path(__file__).resolve().parent
PROJECTION = HERE / "client-x25519-relocations.json"
LAYOUT = HERE / "client-x25519-layout.json"
MACHINE = ("CLIENT_X25519_RFC7748", "CLIENT_X25519_RAW_255_RFC")
VALUES = ("CLIENT_DALEK_NATIVE_LADDER_LAYOUT_EXAMPLE", "CLIENT_DALEK_NATIVE_IMAGES_INHABITED", "CLIENT_X25519_COMPLETE_LAYOUT")


def sources(work):
    projection = json.loads(PROJECTION.read_text())
    substitutions = {}
    for section in ("native_addresses", "renamed_machine_terms", "binary_variables"):
        substitutions.update(projection[section])
    pattern = re.compile(r"\b(?:" + "|".join(map(re.escape, substitutions)) + r")\b")
    out = work / "client_x25519_native.ml"
    articles = [(HERE / name).read_text() for name in projection["articles"]]
    out.write_text(pattern.sub(lambda match: substitutions[match[0]], "\n".join(articles)))
    helper = work / "client_curve_window.ml"
    helper.write_text(helpers.declaration("cipher_dispatch.ml", "cipher_caller_exec") + "\n")
    return [helper, out, "client_x25519_layout.ml"]


def constants(data, layout):
    expected = (
        ("field_one", 0x305ef0, struct.pack("<4Q", 1, 0, 0, 0)),
        ("ladder_constant", 0x305f18, struct.pack("<5Q", 121666, 0, 0, 0, 0)),
        ("iterator", 0x201350, struct.pack("<2Q", 0, 256)),
    )
    result = {}
    for name, address, value in expected:
        blob = primitives.native.elf._linked_data(data, address, len(value), 4)
        if blob != value:
            raise ValueError(f"incorrect X25519 constant {name} at {address:#x}")
        result[name] = dict(address=hex(address), bytes=len(blob), sha256=hashlib.sha256(blob).hexdigest())
    return result


def validate(terms):
    t = " ".join(terms["CLIENT_X25519_RFC7748"].split())
    if t.count("ensures arm") != 1 or "dalek_x25519_bsl" in t:
        raise ValueError("unexpected native provider premise")
    for part in ("read PC s = word " + str(0x517e98), "read PC s = lr", "x25519_rfc7748_value seedvalue raw",
                 "read (memory :> bytes (output,32)) s"):
        if part not in t:
            raise ValueError(f"missing X25519 endpoint observation {part}")


def replay(artifact, tools, work, expected, fetch, timeout):
    model = initial.check_boundaries.arm_model
    articles = json.loads(PROJECTION.read_text())["articles"]
    receipt = primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources(work), machine=MACHINE,
        conditional={}, tables={}, values=VALUES, shared_symbols=(), manifests=[LAYOUT], constants=constants,
        inputs=[Path(__file__), Path(initial.__file__), PROJECTION, Path(helpers.__file__), HERE / "cipher_dispatch.ml", Path(model.__file__), model.PATCH,
                model.LOCK, *(HERE / name for name in articles)], model=model,
    )
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    sys.exit(primitives.integration.run_cli(replay, __doc__, primitives.ROOT / "target/client-x25519",
                                            initial.client.IMAGE))
