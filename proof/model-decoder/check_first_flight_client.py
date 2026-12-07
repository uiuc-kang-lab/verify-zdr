#!/usr/bin/env python3
"""Replay the selected native first-flight writer from setup through Linux sendto and its result."""

import argparse
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import sys

from first_flight_client import HERE, path
from test_binding import file_offset

CLIENT = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
PRIOR = "38a1946f06c63320d1d995bc837c3da4dbfb1a847c352d511166d35c701c27d3"
ROOT = HERE.parents[1]

CONTROLS = (
    ("wrong_frame_length", 0x38352C, "0800a652", "08008052", "header", "progress", "native header"),
    ("wrong_payload_pointer", 0x383580, "fac30091", "fa830191", "body", "progress", "native frame base"),
    ("resend_prior_bytes", 0x383548, "4103188b", "e1031aaa", "header", "progress", "sendto suffix argument 1"),
    ("drop_successful_count", 0x38356C, "3800188b", "1f2003d5", "header", "progress", "advance by exact syscall count"),
    ("drop_nosignal", 0x533B58, "03008852", "03008052", "body", "progress", "sendto suffix argument 3"),
    ("different_socket_syscall", 0x566E98, "c01980d2", "e01980d2", "header", "progress", "Linux sendto"),
    ("misclassify_eintr", 0x3072FB, "23", "2b", "header", "eintr", "wrong Interrupted identity"),
    ("retry_wrong_status", 0x383598, "1f0400f1", "1f0800f1", "body", "eintr", "EINTR retries the same loop"),
    ("change_error_tag", 0x383628, "68020039", "69020039", "body", "other_error", "client error tag"),
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(elf):
    image = elf.read_bytes()
    if sha(image) != CLIENT:
        raise ValueError("wrong selected client ELF")
    prior = (HERE / "client-second-evidence.json").read_bytes()
    if sha(prior) != PRIOR or json.loads(prior)["client_elf"] != CLIENT:
        raise ValueError("wrong previous client writer/packet evidence")
    cases = {}
    for part in ("header", "body"):
        for mode in ("checked", "direct"):
            for event in ("progress", "zero", "eintr", "table_error", "other_error"):
                settings = ("installed",) if event in ("progress", "zero") else ("installed", "cold")
                for callbacks in settings:
                    cases["/".join((part, mode, event, callbacks))] = path(image, part, event, mode, callbacks)
    rejected = {}
    for name, address, original, alternative, part, event, diagnostic in CONTROLS:
        off = file_offset(image, address)
        original, alternative = bytes.fromhex(original), bytes.fromhex(alternative)
        if image[off:off + len(original)] != original or len(original) != len(alternative):
            raise ValueError("changed mutation site " + name)
        mutant = image[:off] + alternative + image[off + len(original):]
        try:
            path(mutant, part, event)
        except ValueError as exc:
            if diagnostic not in str(exc):
                raise ValueError(f"{name}: wrong diagnostic: {exc}") from exc
        else:
            raise ValueError("surviving control " + name)
        rejected[name] = {"address": hex(address), "required_failure": diagnostic}
    files = {
        Path(mod.__file__).resolve() for mod in sys.modules.values()
        if getattr(mod, "__file__", None) and Path(mod.__file__).suffix == ".py"
        and Path(mod.__file__).resolve().is_relative_to(ROOT)
    }
    files.update([HERE / "first_flight_client.py", HERE.parent / "offer-wire/machine.py"])
    return {
        "client_elf_sha256": CLIENT,
        "previous_client_evidence_sha256": PRIOR,
        "socket_operation": "sendto(fd, suffix, remaining, MSG_NOSIGNAL, NULL, 0)",
        "header": "00000030",
        "payload": "arbitrary preserved 48-byte first flight at caller SP+0x30",
        "successful_endpoint": "0x3835b4",
        "error_endpoint": "0x3838f8 after writing the I/O error variant",
        "native_cases": cases,
        "semantic_controls": rejected,
        "triton": version("triton-library"),
        "source_sha256": {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in sorted(files)},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client_elf", type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args.client_elf), indent=2, sort_keys=True))
