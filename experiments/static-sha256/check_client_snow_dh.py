#!/usr/bin/env python3
"""Verify the selected client's original Snow DH method and actual X25519 return."""

import json
from pathlib import Path
import re
import sys

import check_client_x25519 as curve
import client_curve_calls as calls

HERE = Path(__file__).resolve().parent
ARTICLES = ("noise_dh_snow.ml", "noise_dh_snow_return.ml", "noise_dh_contribution.ml", "noise_dh_x25519_entry.ml")
LAYOUT = HERE / "client-snow-dh-layout.json"
MACHINE = ("CLIENT_SNOW_DH_COMPLETE_RETURN", "CLIENT_SNOW_DH_RFC7748_RETURN", "CLIENT_SNOW_DH_RFC7748")
VALUES = ("CLIENT_SNOW_DH_LAYOUT",)


def sources(work):
    projection = json.loads(curve.PROJECTION.read_text())
    names = {**projection["native_addresses"], **projection["renamed_machine_terms"], **calls.LINK,
             "0xb45e9c": "0x51881c"}
    names.update({key: "ZDR_CAND_" + name + "_BIN" for key, name in calls.SYMBOLS.items()})
    bodies = [(HERE / article).read_text() for article in ARTICLES]
    for body in bodies:
        for name in re.findall(r"^let (\w+)", body, re.M):
            names[name] = calls.name(name)
    pattern = re.compile(r"\b(?:" + "|".join(map(re.escape, names)) + r")\b")
    linked = work / "client_snow_dh.ml"
    linked.write_text(pattern.sub(lambda m: names[m[0]], "\n".join(bodies)))
    return [*curve.sources(work), linked, "client_snow_dh_layout.ml"]


def validate(statements):
    result = " ".join(statements["CLIENT_SNOW_DH_RFC7748"].split())
    for part in ("read PC s = word 5325244", "read PC s = caller_lr", "read X0 s = word 255",
                 "word (x25519_rfc7748_value seedvalue raw)", "i < 32", "word_add snowsp (word i)"):
        if part not in result:
            raise ValueError(f"missing native DH result {part}")
    if result.count("ensures arm") != 1:
        raise ValueError("unexpected callee execution premise")


def replay(artifact, tools, work, expected, fetch, timeout):
    model = curve.initial.check_boundaries.arm_model
    articles = json.loads(curve.PROJECTION.read_text())["articles"]
    receipt = curve.primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources(work), machine=MACHINE,
        conditional={}, tables={}, values=VALUES, shared_symbols=(), manifests=[curve.LAYOUT, LAYOUT],
        constants=curve.constants, model=model,
        inputs=[Path(__file__), Path(curve.__file__), Path(calls.__file__), Path(curve.helpers.__file__),
                Path(curve.initial.__file__), curve.PROJECTION, HERE / "cipher_dispatch.ml", Path(model.__file__),
                model.PATCH, model.LOCK, *(HERE / name for name in (*articles, *ARTICLES))],
    )
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    sys.exit(curve.primitives.integration.run_cli(replay, __doc__, curve.primitives.ROOT / "target/client-snow-dh",
                                                  curve.initial.client.IMAGE))
