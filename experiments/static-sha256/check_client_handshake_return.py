#!/usr/bin/env python3
"""Verify the selected client's original Noise first-flight writer entry and both returns."""

import hashlib
import json
from pathlib import Path
import sys

import check_client_curve_calls as sites
import check_client_snow_dh as snow
import check_client_writer_shared_return as record
import client_edwards_relink as edwards

HERE = Path(__file__).resolve().parent
IMAGES = HERE / "client-fixed-images.json"
UPPER = ("client_public_set_calls.ml", "client_dh_adapter_return.ml", "client_writer_shared_native.ml",
         "client_writer_native_layout.ml", "client_fixed_base_provider.ml", "client_writer_application_domain.ml",
         "client_writer_application_steps.ml", "client_writer_complete.ml")
MACHINE = ("CLIENT_FIXED_BASE_COMPLETE", "CLIENT_FIXED_BASE_CALLABLE", "CLIENT_EDWARDS_PROVIDER_RETURN",
           "CLIENT_WRITER_NATIVE_SHARED", "CLIENT_WRITER_NATIVE_RETURN")
VALUES = ("CLIENT_EDWARDS_PROVIDER_IMAGES", "CLIENT_NOISE_WRITER_FIXED_IMAGES_INHABITED",
          "CLIENT_WRITER_NATIVE_LAYOUT")


def sources(work):
    variables = list(record.sources(work))
    curve = snow.curve.sources(work)
    # The record proof already supplies the cipher instruction-window helper.
    variables.extend(curve[1:])
    variables.extend((sites.curve.write(work), *sites.ARTICLES))
    # The call-site article supplies Snow's shared limb predicate and raw entry/copy.
    linked = snow.sources(work)[-2]
    target = work / "client_variable_base_return.ml"
    source = linked.read_text()
    boundary = "let client_noise_snow_saved ="
    if source.count(boundary) != 1:
        raise ValueError("unexpected boundary between the shared Snow entry and return articles")
    target.write_text(source[source.index(boundary):])
    helper = work / "client_application_frame_rule.ml"
    helper.write_text(sites.writer.methods.declaration("hash_candidate.ml", "CANDIDATE_DOMAIN_FRAME_RULE") + "\n")
    variables.extend((target, helper))
    variables.extend(edwards.sources(work))
    return (*variables, *UPPER)


def fixed_images(data, work):
    found = {}
    for name, item in json.loads(IMAGES.read_text()).items():
        address, size = int(item["pc"], 16), item["bytes"]
        flags = 5 if name in ("text", "memcpy_tail") else 4
        blob = sites.writer.primitives.native.elf._linked_data(data, address, size, flags)
        if hashlib.sha256(blob).hexdigest() != item["sha256"]:
            raise ValueError(f"wrong fixed-base image {name} at {address:#x}")
        (work / ("writer_fixed_" + name + ".bin")).write_bytes(blob)
        found["fixed_" + name] = item
    return found


def manifests():
    crypto = record.sealed.crypto
    writer = sites.writer
    return (*writer.initial.LAYOUTS, writer.vectors.LAYOUT, crypto.seal.LAYOUT, crypto.LAYOUT,
            record.hkdf.hmac.LAYOUT, record.hkdf.LAYOUT, sites.LAYOUT, snow.curve.LAYOUT, snow.LAYOUT, edwards.LAYOUT)


def source_inputs():
    writer = sites.writer
    initial = writer.initial
    model = initial.check_boundaries.arm_model
    crypto = record.sealed.crypto
    methods = writer.methods
    files = (set(methods.ARTICLES) | set(methods.SHARED) | set(writer.GATE_HELPERS) | set(record.hkdf.hmac.SHARED)
             | set(record.hkdf.REFERENCE) | {f for f, _ in crypto.seal.client_snow_prefix.ARTICLES}
             | set(crypto.relink.article_names()) | set(json.loads(sites.curve.ARTICLES.read_text()))
             | set(json.loads(edwards.PROJECTION.read_text())["articles"])
             | set(json.loads(snow.curve.PROJECTION.read_text())["articles"]) | set(snow.ARTICLES)
             | {"cipher_dispatch.ml", "hash_candidate.ml"})
    modules = (record, record.record, record.sealed, record.hkdf, record.hkdf.hmac, crypto, crypto.seal,
               crypto.seal.client_snow_prefix, crypto.relink, writer, initial, initial.client, writer.vectors,
               methods, sites, sites.curve, snow, snow.curve, edwards, model)
    return [*(Path(m.__file__) for m in modules), Path(__file__), IMAGES, edwards.PAGE, edwards.PROJECTION,
            sites.curve.ARTICLES, snow.curve.PROJECTION, crypto.relink.DECLARATIONS, record.hkdf.hmac.CLEAR,
            model.PATCH, model.LOCK, *(HERE / n for n in sorted(files))]


def validate(statements):
    for name in MACHINE:
        if statements[name].count("ensures arm") != 1:
            raise ValueError(f"unexpected execution premise in {name}")
    full = " ".join(statements["CLIENT_WRITER_NATIVE_RETURN"].split())
    for fragment in ("read PC s = word 3688868", "read PC s = lr", "x25519_rfc7748_value raw peerkey",
                     "edwards_fixed_result_fields (dalek_clamped_scalar raw)", "noise_hkdf_sha256 ck",
                     "snow_handshake_tag", "noise_handshake_transcript_hash", "bytes256 dst)", "read X0 s = word 0",
                     "read X0 s = word 1", "bytes256 cipher) s = word 0"):
        if fragment not in full:
            raise ValueError(f"missing original first-flight observation {fragment}")


def replay(artifact, tools, work, expected, fetch, timeout):
    writer = sites.writer
    program = sources(work)
    def constants(data, layout):
        return {**record.sealed.crypto.constants(data, layout), **snow.curve.constants(data, layout),
                **fixed_images(data, work)}
    receipt = writer.primitives.replay_suite(
        artifact, tools, work, expected, fetch, timeout, sources=program, machine=MACHINE, conditional={}, tables={},
        values=VALUES, shared_symbols=(), manifests=manifests(), constants=constants, inputs=source_inputs(),
        model=writer.initial.check_boundaries.arm_model,
    )
    validate(receipt["theorems"])
    return receipt


if __name__ == "__main__":
    writer = sites.writer
    sys.exit(writer.integration.run_cli(replay, __doc__, writer.primitives.ROOT / "target/client-handshake-return",
                                        writer.initial.client.IMAGE))
