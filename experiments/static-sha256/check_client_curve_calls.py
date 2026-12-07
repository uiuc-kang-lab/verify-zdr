#!/usr/bin/env python3
"""Check the selected client's physical Noise and Snow calls to the two Curve25519 providers."""

from pathlib import Path
import json
import sys

import check_client_writer_native as writer
import client_curve_calls as curve

HERE = Path(__file__).resolve().parent
LAYOUT = HERE / "client-curve-call-layout.json"
ARTICLES = ("client_public_commit.ml", "client_writer_fixed_entry.ml")
MACHINE = (
    "CLIENT_SNOW_DH_ENTER", "CLIENT_SNOW_DH_COPY", "CLIENT_MONT_ZEROIZE", "CLIENT_SNOW_DH_RET",
    "CLIENT_SNOW_SET_COPY_CALL", "CLIENT_SNOW_SET_PRIVATE", "CLIENT_SNOW_SET_RET", "CLIENT_SNOW_SET_TO_FIXED_BASE",
    "CLIENT_DH_ADAPTER_CALL", "CLIENT_DH_ADAPTER_RESET", "CLIENT_DH_ADAPTER_SOME", "CLIENT_DH_ADAPTER_INSTALL",
    "CLIENT_DH_ADAPTER_INSTALL_SAVED", "CLIENT_DH_ADAPTER_SOME_SAVED", "CLIENT_SNOW_PUBKEY",
    "CLIENT_PUBLIC_GETTER_CALL", "CLIENT_PUBLIC_INSTALL", "CLIENT_PUBLIC_COMMIT_RESET", "CLIENT_PUBLIC_RETURN_SAVED",
    "CANDIDATE_CLIENT_WRITER_TO_FIXED_BASE",
)


def sources(work):
    clamped = work / "client_scalar_clamp_spec.ml"
    clamped.write_text(writer.methods.declaration("dalek_scalar.ml", "dalek_clamped_scalar") + "\n")
    return (*writer.sources(work), clamped, curve.write(work), *ARTICLES)


def constants(data, layout):
    required = {"client_public_adapter": 0x5139b8, "client_mont_zeroize": 0x51881c,
                "client_fixed_base": 0x517edc, "client_dalek_clamp": 0x517e98}
    if any(int(layout[n]["pc"], 16) != address for n, address in required.items()):
        raise ValueError("the selected-client provider address differs from the verified call target")
    return writer.vectors.client_constants(data, layout)


def validate(statements):
    terms = {n: " ".join(s.split()) for n, s in statements.items()}
    for n in MACHINE:
        if terms[n].count("ensures arm") != 1:
            raise ValueError(f"unexpected instruction or function premise in {n}")
    entered = terms["CANDIDATE_CLIENT_WRITER_TO_FIXED_BASE"]
    for fragment in ("read PC s = word 3688868", "read PC s = word 5340892", "dalek_clamped_scalar raw",
                     "bytes256 obj) s = dalek_clamped_scalar raw"):
        if fragment not in entered:
            raise ValueError("missing selected writer entry, real base multiplication, or clamped argument")


def replay(artifact, tools, work, expected, fetch, timeout):
    model = writer.initial.check_boundaries.arm_model
    originals = (set(writer.methods.ARTICLES) | set(writer.methods.SHARED) | set(writer.GATE_HELPERS)
                 | set(json.loads(curve.ARTICLES.read_text())) | {"dalek_scalar.ml"})
    receipt = writer.primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=sources(work), machine=MACHINE,
        conditional={}, tables={}, values=(), shared_symbols=(),
        manifests=[*writer.initial.LAYOUTS, writer.vectors.LAYOUT, LAYOUT], constants=constants,
        inputs=[Path(m.__file__) for m in (writer, writer.initial, writer.vectors, writer.initial.client,
                                           writer.methods, curve)]
               + [Path(__file__), curve.ARTICLES, Path(model.__file__), model.PATCH, model.LOCK,
                  *(HERE / n for n in sorted(originals))], model=model,
    )
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    sys.exit(writer.integration.run_cli(replay, __doc__, writer.primitives.ROOT / "target/client-curve-calls",
                                        writer.initial.client.IMAGE))
