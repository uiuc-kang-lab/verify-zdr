#!/usr/bin/env python3
"""Check the original ARM64 issuer through its successful Attestation(document) return."""

import argparse
import hashlib
from importlib.metadata import version
import json
import struct
from pathlib import Path

from check_request import HERE, bind, canonical_reference
from request_execution import Counterexample
from response_execution import DOCUMENT_SIZE, Document
from response_loops import wipe_step
from response_vectors import run as guest
from test_binding import file_offset

FIXTURE = HERE.parents[1] / "tee/nitro/tests/fixtures/aws-attestation"
PREFIX_RECEIPT_SHA256 = (
    "a7098e7532d2c25354bc7ad78078b98a7d891a9074d38fc8ec65c2233c4663cd"
)

# A zero-valued witness leaves swapping two loaded words unobservable until
# the counterexample query over the independent symbolic document bytes.
MUTANTS = (
    ("swap_tail_words", 0xB8D39C, 0xA93D1CA6, 0xA93D18A7, "unproved document byte"),
    (
        "release_request_as_response",
        0xB14184,
        0xAA1603E0,
        0xAA1403E0,
        "released allocation pointer",
    ),
    (
        "return_zero_document_length",
        0xB13A3C,
        0xF9000A68,
        0xF9000A7F,
        "owned document descriptor",
    ),
    ("overwrite_wipe_with_counter", 0xB14164, 0x38296ADF, 0x38296AC8, "wipe value"),
)


def controls(image):
    rows = {}
    for label, pc, original, replacement, diagnostic in MUTANTS:
        off = file_offset(image, pc)
        if struct.unpack_from("<I", image, off)[0] != original:
            raise ValueError("unexpected instruction for " + label)
        changed = bytearray(image)
        struct.pack_into("<I", changed, off, replacement)
        try:
            if label == "overwrite_wipe_with_counter":
                wipe_step(bytes(changed), 0xB14158)
            else:
                Document(bytes(changed)).run_document(bytes(DOCUMENT_SIZE))
        except Counterexample as exc:
            if diagnostic not in str(exc):
                raise ValueError(f"{label} unexpected counterexample: {exc}") from exc
        else:
            raise AssertionError("semantic mutation passed: " + label)
        rows[label] = {"pc": hex(pc), "counterexample": diagnostic}
    return rows


def check(args):
    image, digest = bind(args.elf)
    before = (HERE / "request-evidence.json").read_bytes()
    if hashlib.sha256(before).hexdigest() != PREFIX_RECEIPT_SHA256:
        raise ValueError("different native request proof")
    predecessor = json.loads(before)
    (row,) = [r for r in predecessor["profiles"].values() if r["elf_sha256"] == digest]
    common = predecessor["shared_result"]
    if version("triton-library") != common["triton_version"]:
        raise ValueError("install the pinned Triton runtime for the request and response")
    raw = json.dumps({"elf_sha256": digest, **common}, indent=2, sort_keys=True) + "\n"
    if (
        hashlib.sha256(raw.encode()).hexdigest() != row["cli_output_sha256"]
        or canonical_reference() != common["canonical_definition_sha256"]
    ):
        raise ValueError("wrong native request input report")
    doc = (FIXTURE / "att_doc_sample.bin").read_bytes()
    provenance = json.loads((FIXTURE / "provenance.json").read_bytes())
    if (len(doc), hashlib.sha256(doc).hexdigest()) != (
        DOCUMENT_SIZE,
        provenance["sha256"],
    ):
        raise ValueError("different AWS fixture")
    result = Document(image).run_document(doc)
    if result["request_executed_code_sha256"] != common["executed_code_sha256"]:
        raise ValueError("request prefix differs from accepted instruction trace")
    result.update(
        elf_sha256=digest,
        request_cli_sha256=row["cli_output_sha256"],
        request_evidence_sha256=PREFIX_RECEIPT_SHA256,
    )
    qemu = guest(args.elf, digest, doc, args.clang, args.lld, args.qemu)
    if qemu != provenance["sha256"]:
        raise ValueError("different document from actual native return")
    result["qemu_returned_document_sha256"] = qemu
    if args.controls:
        result["semantic_controls"] = controls(image)
        result["guest_error_cases"] = {
            case: guest(args.elf, digest, doc, args.clang, args.lld, args.qemu, case)
            for case in ("unknown_field", "truncated")
        }
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--controls", action="store_true")
    for key, default in [
        ("clang", "clang"),
        ("lld", "ld.lld"),
        ("qemu", "qemu-aarch64"),
    ]:
        p.add_argument("--" + key, default=default)
    args = p.parse_args()
    print(json.dumps(check(args), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
