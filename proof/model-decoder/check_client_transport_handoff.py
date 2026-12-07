#!/usr/bin/env python3
"""Replay the linked client Split-to-request and same-socket response handoff."""

import argparse
import gzip
import json
import sys
from importlib.metadata import version
from pathlib import Path

from check_first_flight_client import CLIENT, HERE, ROOT, file_offset, sha
from client_transport_handoff import copy_step, path, response_open
from client_transport_handoff_cli import cli
from client_transport_handoff_io import PHASES, cursor, setup

PRIOR = {
    "client-second-evidence.json": "38a1946f06c63320d1d995bc837c3da4dbfb1a847c352d511166d35c701c27d3",
    "client_response_open_evidence.json": "ca67ce14c0ef058c086db2e25ad57742c716a0da8a1bb2131abb8d52c4a87828",
    "client_application_verdict_evidence.json": "bb1dd507a57e50a743987d2200de329e055b74a5e1feae7bd358898537d14216",
}
MUTATIONS = (
    (
        "different_socket_in_main",
        0x38AA88,
        "e1730691",
        "e1630691",
        cli,
        ("consumed",),
        "main selects established session and original socket argument 1",
    ),
    (
        "different_request_id_constant",
        0x38A0D4,
        "42c03491",
        "42e03491",
        cli,
        ("consumed",),
        "effects request uses same channel socket and ID argument 2",
    ),
    (
        "lose_first_id_octet",
        0x383FF0,
        "001300fc",
        "002300fc",
        path,
        ("empty",),
        "request record kind and complete ID",
    ),
    (
        "use_receive_key_for_seal",
        0x384090,
        "e1430a91",
        "e1c30a91",
        path,
        ("empty",),
        "public request Seal argument 1",
    ),
    (
        "set_send_nonce_one",
        0x38409C,
        "e2031faa",
        "220080d2",
        path,
        ("empty",),
        "public request Seal argument 2",
    ),
    (
        "advance_wrong_copy_side",
        0x384040,
        "ce4100f1",
        "ce2100f1",
        copy_step,
        ("vector", False),
        "decrease vector remaining",
    ),
    (
        "forget_retained_expected_id",
        0x384114,
        "f51b00f9",
        "ff1b00f9",
        path,
        ("empty",),
        "Awaiting retained original ID",
    ),
    (
        "lose_accepted_ciphertext_prefix",
        0x3841A4,
        "3300138b",
        "f30301aa",
        cursor,
        ("request_body", "progress", "direct", "installed"),
        "cursor advances by the actual transfer",
    ),
    (
        "skip_remaining_header_bytes",
        0x384168,
        "e3feff54",
        "1f2003d5",
        cursor,
        ("request_header", "progress", "direct", "installed"),
        "partial repeats; completion changes phase",
    ),
    (
        "send_key_for_response",
        0x385784,
        "61a20091",
        "61220091",
        response_open,
        (),
        "original application open with retained T2 argument 1",
    ),
    (
        "set_response_nonce_one",
        0x38578C,
        "e2031faa",
        "220080d2",
        response_open,
        (),
        "original application open with retained T2 argument 2",
    ),
)


def controls(data):
    out = {}
    for name, pc, old, new, check, args, diagnostic in MUTATIONS:
        offset = file_offset(data, pc)
        if data[offset : offset + 4].hex() != old:
            raise ValueError("different mutation site " + name)
        changed = data[:offset] + bytes.fromhex(new) + data[offset + 4 :]
        try:
            check(changed, *args)
        except ValueError as exc:
            if diagnostic not in str(exc):
                raise ValueError(f"{name}: unexpected diagnostic {exc}") from exc
        else:
            raise ValueError(f"{name}: accepted")
        out[name] = {"pc": hex(pc), "diagnostic": diagnostic}
    return out


def predecessors(image):
    for name, digest in PRIOR.items():
        if sha((HERE / name).read_bytes()) != digest:
            raise ValueError("changed proof: " + name)
    split, opener, verdict = (json.loads((HERE / name).read_bytes()) for name in PRIOR)
    if (
        split["client_elf"] != sha(image)
        or opener["client_elf_sha256"] != sha(image)
        or verdict["client_elf_sha256"] != sha(image)
    ):
        raise ValueError("different selected client")
    if (
        split["original_success_flow"]["calls"][-2:] != ["empty Split", "installed ordered keys"]
        or split["original_success_flow"]["endpoint"] != "caller LR"
    ):
        raise ValueError("unrecognized successful handshake return")
    kernel = gzip.decompress((HERE / "client-second-kernel.log.gz").read_bytes())
    if sha(kernel) != split["native_hol"]["log_sha256"]:
        raise ValueError("different Split kernel")
    for name, expected in split["native_hol"]["statement_sha256"].items():
        body = kernel.split(("BEGIN " + name + "\n").encode())[1].split(("\nEND " + name + "\n").encode())[0]
        if sha(body) != expected:
            raise ValueError("changed Split theorem " + name)
    result = {}
    for name, cut in verdict["services"].items():
        if opener["service_elf_sha256"][name] != cut["elf_sha256"]:
            raise ValueError("crossed service image")
        if verdict["qemu"][name + "/complete"] != {
            "attempted": True,
            "private_error": None,
            "private_status": 0,
            "receipt_bytes": 36,
        }:
            raise ValueError("missing prior full native response")
        result[name] = cut["elf_sha256"]
    return result, split["native_hol"], opener["hol_statement_sha256"]


def run(selected):
    image = selected.read_bytes()
    if sha(image) != CLIENT:
        raise ValueError("wrong complete client ELF")
    services, split, opener = predecessors(image)
    checks = {}
    for variant in ("consumed", "empty", "drop_only", "release_only", "drop_and_release"):
        checks["cli/" + variant] = cli(image, variant)
    for variant in ("empty", "scalar", "vector", "bad_seal_count"):
        checks["request/" + variant] = path(image, variant)
    for kind in ("vector", "scalar"):
        for last in (False, True):
            checks[f"copy/{kind}/{int(last)}"] = copy_step(image, kind, last)
    for variant in ("request_body", "response_header", "accepted_length", "invalid_length"):
        checks["setup/" + variant] = setup(image, variant)
    checks["response/open"] = response_open(image)
    for phase in PHASES:
        for mode in ("checked", "direct"):
            for event in ("progress", "zero", "eintr", "table_error", "other_error"):
                for callbacks in ("installed",) if event in ("progress", "zero") else ("installed", "cold"):
                    checks[f"{phase}/{mode}/{event}/{callbacks}"] = cursor(
                        image, phase, event, mode, callbacks
                    )
    rejected = controls(image)
    sources = {
        Path(m.__file__).resolve()
        for m in tuple(sys.modules.values())
        if getattr(m, "__file__", None)
        and Path(m.__file__).suffix == ".py"
        and Path(m.__file__).resolve().is_relative_to(ROOT)
    }
    sources.update(HERE / k for k in (*PRIOR, "client-second-kernel.log.gz"))
    return {
        "client_elf_sha256": CLIENT,
        "reference_service_elf_sha256": services,
        "predecessor_sha256": PRIOR,
        "split_kernel": split,
        "response_statement_sha256": opener,
        "cuts": checks,
        "controls": rejected,
        "layout": {
            "main_connect": "0x38a8ec",
            "connect": "0x382a44",
            "main_request": "0x38aa98",
            "effects_request": "0x383ef8",
            "seal_call": "0x3840b0",
            "public_seal": "0x5138c8",
            "snow_encrypt": "0x5149b8",
            "seal_return": "0x3840b4",
            "open_call": "0x38579c",
            "public_open": "0x5137d0",
            "open_return": "0x3857a0",
            "request_key": "initiator Split T1",
            "response_key": "initiator Split T2",
            "send_key_in_established": 0,
            "receive_key_in_established": 32,
            "ID_in_awaiting": 0,
            "receive_key_in_awaiting": 40,
            "cli_ID_address": "0x22dd30",
            "cli_ID_hex": "0000000000000000",
            "socket_in_main_frame": 412,
            "request_wire_range": [25, 61465],
            "response_wire_range": [26, 61466],
            "nonce": 0,
            "ad_bytes": 0,
            "sendto": 206,
            "recvfrom": 207,
            "io_error": 3,
        },
        "source_sha256": {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in sorted(sources)},
        "triton": version("triton-library"),
        "scope": "Selected successful native Split and a fresh usable channel. Successful disjoint allocations, ordinary destruction and successful prompt/body production. The outgoing nonempty Snow encrypt routine supplies the ciphertext and its reported length; its numerical value is a separate premise. The TCP caller retries short transfers and EINTR on its original descriptor under ordered-prefix Linux semantics. The incoming RFC 8439 result is qualified separately. A remote relationship requires matching keys and delivery.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    print(json.dumps(run(parser.parse_args().client), indent=2, sort_keys=True))
