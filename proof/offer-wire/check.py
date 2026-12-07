#!/usr/bin/env python3
"""Check the native service document-to-wire-to-client correspondence."""

import argparse
import hashlib
import json
from importlib.metadata import version
from pathlib import Path
import struct

from machine import HERE, MAX, refused_write, copy_step, header, service_calls
from paired import pair
from socket_steps import receive_offer, transfer
from request_execution import Counterexample
from test_binding import file_offset

PROFILES = {
    "original": "dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d",
    "framed": "d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded",
}
CLIENT = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
RECEIPTS = {
    "nsm-issuer/response-interval-evidence.json": "70b0ad46804413d9e547e79a0180bdc45a6d543246f1263f12b0768b232a4256",
    "model-decoder/accepted-socket-evidence.json": "8dffe5dace484e51e6ac2c0aded0ffa9f51b515aa1f848f78d361978faca116b",
    "client-approval/evidence.json": "b1da23377b8a32395910fe41a0a59e75458107eebd4e329b76a74d7146b2b706",
    "model-decoder/responder-owner-evidence.json": "84c63443adbed364015d359bc54af3e5614e7175addfb1c05ea55eaabdc0db5b",
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def bind(path, wanted):
    image = path.read_bytes()
    if sha(image) != wanted:
        raise ValueError("wrong selected ELF or role")
    return image


def receipts(profile):
    out = {}
    for path, wanted in RECEIPTS.items():
        b = (HERE.parent / path).read_bytes()
        if sha(b) != wanted:
            raise ValueError("different upstream evidence " + path)
        out[path] = json.loads(b)
    issuer, socket, client, owner = out.values()
    if (
        issuer["profiles"][profile]["elf_sha256"] != PROFILES[profile]
        or issuer["shared_result"]["maximum_document_length"] != MAX
        or issuer["shared_result"]["issuer_entry"] != "0xb139a4"
        or issuer["shared_result"]["issuer_ret"] != "0xb13a50"
        or version("triton-library") != issuer["shared_result"]["triton_version"]
        or client["checked_result"]["client_sha256"] != CLIENT
        or client["checked_result"]["service_document_evidence_sha256"]
        != next(iter(RECEIPTS.values()))
        or owner["service_elf"] != PROFILES["original"]
        or not any(
            r["image"] == PROFILES[profile]
            and r["machine"]["worker"]["endpoint_spill"] == "0x138"
            for r in socket["images"]
        )
    ):
        raise ValueError(
            "incompatible issuer, accepted socket, constructor or approval result"
        )
    return RECEIPTS


def controls(service, client):
    cases = [
        (
            "wrong Vec pointer",
            service,
            0xB059F4,
            0xF902BBE9,
            0xF902BBE8,
            service_calls,
            (),
            "returned Vec slice",
        ),
        (
            "wrong frame high byte",
            service,
            0xB05A44,
            0x3915CBE8,
            0x3915CBF9,
            service_calls,
            (),
            "big-endian outer frame",
        ),
        (
            "wrong document length byte",
            service,
            0xB4C574,
            0x3902BC0B,
            0x3902BC0C,
            header,
            (17, MAX),
            "complete wire header",
        ),
        (
            "wrong vector copy register",
            service,
            0xB4C5C0,
            0x3C810580,
            0x3C810581,
            copy_step,
            (True,),
            "unmodified copied value",
        ),
        (
            "wrong tail copy register",
            service,
            0xB4C5E0,
            0x3829680C,
            0x3829680B,
            copy_step,
            (False,),
            "unmodified copied value",
        ),
        (
            "write repeats prefix",
            service,
            0xB0C37C,
            0x8B160036,
            0x8B1603F6,
            transfer,
            ("send", "body", "progress"),
            "cursor after transfer",
        ),
        (
            "read repeats prefix",
            client,
            0x382BDC,
            0x8B170037,
            0x8B1703F7,
            transfer,
            ("receive", "body", "progress"),
            "cursor after transfer",
        ),
        (
            "borrowed slice shifted",
            client,
            0x5244C0,
            0x9102C009,
            0x9102C409,
            receive_offer,
            (),
            "exact borrowed document slice",
        ),
    ]
    out = {}
    for name, image, pc, orig, changed, fn, args, reason in cases:
        off = file_offset(image, pc)
        if struct.unpack_from("<I", image, off)[0] != orig:
            raise ValueError("wrong original instruction: " + name)
        copy = bytearray(image)
        struct.pack_into("<I", copy, off, changed)
        try:
            fn(bytes(copy), *args)
        except Counterexample as err:
            if reason not in str(err):
                raise ValueError(
                    "unexpected mutation failure " + name + ": " + str(err)
                ) from err
        else:
            raise ValueError("undetected mutation " + name)
        out[name] = {"pc": hex(pc), "counterexample": reason}
    return out


def check(args):
    service = bind(args.service, PROFILES[args.profile])
    client = bind(args.client, CLIENT)
    upstream = receipts(args.profile)
    result = {
        "profile": args.profile,
        "service_sha256": sha(service),
        "client_sha256": sha(client),
        "upstream_sha256": upstream,
        "triton": version("triton-library"),
        "solvers": ["Z3", "Bitwuzla"],
        "linked_service_calls": {
            "empty": service_calls(service, True),
            "positive": service_calls(service),
            "failed_prefix_write": refused_write(service, True),
            "failed_body_write": refused_write(service, False),
        },
        "encoder": {
            "reject_empty": header(service, 0, 0),
            "header_1_16": header(service, 1, 16),
            "header_17_12262": header(service, 17, MAX),
            "vector_step": copy_step(service, True),
            "byte_step": copy_step(service, False),
        },
        "transport": {
            role: {
                part: {
                    event: transfer(image, role, part, event)
                    for event in ("progress", "zero", "interrupted", "error")
                }
                for part in ("prefix", "body")
            }
            for role, image in (("send", service), ("receive", client))
        },
        "received_offer": {
            "borrowed_slice": receive_offer(client),
            "insufficient_buffer": receive_offer(client, True),
        },
    }
    if args.controls:
        result.update(
            semantic_controls=controls(service, client),
            paired_socket_run=pair(
                args.service,
                sha(service),
                args.client,
                (args.clang, args.lld, args.qemu),
            ),
        )
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("profile", choices=PROFILES)
    p.add_argument("service", type=Path)
    p.add_argument("client", type=Path)
    p.add_argument("--controls", action="store_true")
    for name, default in (
        ("clang", "clang"),
        ("lld", "ld.lld"),
        ("qemu", "qemu-aarch64"),
    ):
        p.add_argument("--" + name, default=default)
    print(json.dumps(check(p.parse_args()), sort_keys=True, indent=2))
