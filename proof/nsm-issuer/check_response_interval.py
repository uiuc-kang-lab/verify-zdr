#!/usr/bin/env python3
"""Verify canonical NSM document transfer for all lengths allowed by the actual iovec."""

import argparse
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import struct

from check_request import HERE, bind
from check_response import PREFIX_RECEIPT_SHA256
from interval_vectors import run as vectors
from request_execution import Counterexample, SVC
from response_copy import LIMIT, MEMCPY, copy_rule, large
from response_execution import DESERIALIZED, DRIVER_RETURN, ENTRY, OUTER_RET
from response_interval import (
    CAPACITY,
    INTERVALS,
    PREFIX,
    Path as Transfer,
    capacity_rule,
)
from response_loops import WIPE_HEADS, errno_returns, wipe_step
from test_binding import file_offset

FIXED_RESPONSE_SHA256 = (
    "c23628f6a5f230d59ec3d0e31c1e59c373f47f128a536999a6372224d4069802"
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def report_hash(data):
    return sha((json.dumps(data, indent=2, sort_keys=True) + "\n").encode())


def predecessor(digest):
    request = (HERE / "request-evidence.json").read_bytes()
    fixture = (HERE / "response-evidence.json").read_bytes()
    if sha(request) != PREFIX_RECEIPT_SHA256 or sha(fixture) != FIXED_RESPONSE_SHA256:
        raise ValueError("different checked request or response evidence")
    req = json.loads(request)
    old = json.loads(fixture)
    (profile,) = [k for k, r in req["profiles"].items() if r["elf_sha256"] == digest]
    reqhash = report_hash({"elf_sha256": digest, **req["shared_result"]})
    expected = report_hash(
        {"elf_sha256": digest, "request_cli_sha256": reqhash, **old["shared_result"]}
    )
    if req["profiles"][profile]["cli_output_sha256"] != reqhash or old["profiles"][
        profile
    ] != {
        "elf_sha256": digest,
        "request_cli_sha256": reqhash,
        "cli_output_sha256": expected,
    }:
        raise ValueError("contradictory prior profile or output hash")
    if version("triton-library") != req["shared_result"]["triton_version"]:
        raise ValueError("different Triton runtime")
    return expected, req["shared_result"]["executed_code_sha256"]


def controls(image):
    # First mutant affects only the length-23 case, while the concrete witness
    # remains length one. Keeping the jump-table witness alone would miss it.
    mutations = [
        (
            "compact_tag_23",
            0x5ED0DC,
            "H",
            0x18F,
            0x190,
            (1, 23),
            "unproved actual dispatch entries",
        ),
        (
            "uint16_endianness",
            0xB15DAC,
            "I",
            0xDAC00522,
            0xAA0903E2,
            (256, LIMIT),
            "document allocation size",
        ),
        (
            "empty_sentinel",
            0xB1491C,
            "I",
            0x52800034,
            0x52800054,
            (0, 0),
            "parametric descriptor",
        ),
        (
            "loop_progress",
            0xB8D370,
            "I",
            0xF1010042,
            0xF1008042,
            None,
            "large-copy invariant pointer",
        ),
        (
            "copy_tail_bytes",
            0xB8D39C,
            "I",
            0xA93D1CA6,
            0xA93D18A7,
            None,
            "unproved byte origin",
        ),
        (
            "returned_length",
            0xB13A3C,
            "I",
            0xF9000A68,
            0xF9000A7F,
            (1, 23),
            "parametric descriptor",
        ),
    ]
    results = {}
    for name, pc, fmt, orig, repl, interval, diagnostic in mutations:
        off = file_offset(image, pc)
        if struct.unpack_from("<" + fmt, image, off)[0] != orig:
            raise ValueError("unexpected mutation site: " + name)
        changed = bytearray(image)
        struct.pack_into("<" + fmt, changed, off, repl)
        try:
            if interval is None:
                large(bytes(changed))
            else:
                Transfer(bytes(changed)).execute(*interval)
        except Counterexample as exc:
            if diagnostic not in str(exc):
                raise ValueError(f"{name}: unexpected counterexample: {exc}") from exc
        else:
            raise ValueError("accepted semantic mutation: " + name)
        results[name] = {"linked_address": hex(pc), "counterexample": diagnostic}
    return results


def check(args):
    image, digest = bind(args.elf)
    fixed, request_trace = predecessor(digest)
    capacity_rule(image)
    for head in WIPE_HEADS:
        wipe_step(image, head)
    errno_returns(image)
    checks = copy_rule(image)
    families = [Transfer(image).execute(lo, hi) for lo, hi in INTERVALS]
    if any(f["request_executed_code_sha256"] != request_trace for f in families):
        raise ValueError("different request prefix")
    result = dict(
        elf_sha256=digest,
        fixed_response_cli_sha256=fixed,
        fixed_response_evidence_sha256=FIXED_RESPONSE_SHA256,
        triton_version=version("triton-library"),
        issuer_entry=hex(ENTRY),
        ioctl_svc=hex(SVC),
        copy_entry=hex(MEMCPY),
        deserializer_return=hex(DESERIALIZED),
        driver_return=hex(DRIVER_RETURN),
        issuer_ret=hex(OUTER_RET),
        fixed_map_prefix=PREFIX.hex(),
        response_capacity=CAPACITY,
        maximum_document_length=LIMIT,
        intervals=families,
        copy_conditions_per_solver=checks,
        solvers=["Z3", "Bitwuzla"],
    )
    if args.controls:
        result["semantic_controls"] = controls(image)
        result["qemu_length_document_sha256"] = vectors(
            args.elf, digest, args.clang, args.lld, args.qemu
        )
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--controls", action="store_true")
    for tool, default in [
        ("clang", "clang"),
        ("lld", "ld.lld"),
        ("qemu", "qemu-aarch64"),
    ]:
        parser.add_argument("--" + tool, default=default)
    print(json.dumps(check(parser.parse_args()), indent=2, sort_keys=True))
