#!/usr/bin/env python3
"""Check the canonical 77-byte request from service entry through the actual ioctl."""

import argparse
import hashlib
import importlib.metadata
import importlib.util
import json
from pathlib import Path
import re
import struct
import sys
import tempfile

from request_execution import Counterexample, Request, SVC
from wire_vectors import writes
from test_binding import file_offset

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("nsm_entry_issuer", HERE / "check.py")
issuer = importlib.util.module_from_spec(spec)
spec.loader.exec_module(issuer)
sys.path.insert(0, str(HERE.parent / "model-decoder"))
from check_decoder import IMAGES  # noqa: E402 (repository profile module)


# Full execution also runs the linked musl copy used in the kernel writer proof.
def bind(path):
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("expected a selected service ELF")
    layout = {}
    for name in (
        "layout.json",
        "writer-layout.json",
        "wire-layout.json",
        "growth-layout.json",
    ):
        layout.update(json.loads((HERE / name).read_text()))
    layout["memcpy"] = json.loads(issuer.integration.LAYOUT.read_text())["memcpy"]
    with tempfile.TemporaryDirectory() as scratch:
        image = issuer.integration.bind_code(path, Path(scratch), digest, layout)
    issuer.constants(image)
    return image, digest


def canonical_reference():
    # Compare with the two byte lists in the existing HOL definition, preserving
    # the position of the arbitrary binding in its APPEND expression.
    source = (HERE / "wire.ml").read_text()
    pattern = (
        r"nsm_request_wire \(binding:byte list\) =\s*"
        r"APPEND \[([\w ;]+)\]\s*\(APPEND binding \[([\w ;]+)\]\)\x60;;"
    )
    observed = re.search(pattern, source)
    if not observed:
        raise ValueError("missing canonical HOL reference")
    sides = [
        bytes(int(term.strip().removeprefix("word ")) for term in group.split(";"))
        for group in observed.groups()
    ]
    parts = writes(bytes(32))
    if sides != [b"".join(parts[:7]), b"".join(parts[8:])] or len(parts[7]) != 32:
        raise ValueError("request reference differs from HOL nsm_request_wire")
    return hashlib.sha256(observed[0].encode()).hexdigest()


# Each execution bypasses the positive image fingerprint deliberately. A control
# passes only at its named semantic obligation, including two all-zero-witness cases.
MUTATIONS = [
    (
        "conditional_on_unspecified_argument",
        0xB139C0,
        bytes.fromhex("e9070037"),
        bytes.fromhex("e7070037"),
        "unproved next PC",
    ),
    (
        "interchanged_binding_halves",
        0xB13A04,
        bytes.fromhex("000400ad"),
        bytes.fromhex("010000ad"),
        "unproved append byte 26",
    ),
    ("wrong_variant_name", 0x5EF691, b"A", b"B", "append byte 2"),
    ("absent_option_is_true", 0x5EF84D, b"\xf6", b"\xf5", "append byte 64"),
    (
        "short_response_allocation",
        0xB14008,
        struct.pack("<I", 0x52860000),
        struct.pack("<I", 0x52840000),
        "allocation size",
    ),
]


def controls(image):
    outcomes = {}
    for label, pc, original, replacement, expected in MUTATIONS:
        offset = file_offset(image, pc)
        if image[offset : offset + len(original)] != original:
            raise ValueError("control not bound: " + label)
        changed = bytearray(image)
        changed[offset : offset + len(original)] = replacement
        try:
            Request(bytes(changed)).run()
        except Counterexample as error:
            if expected not in str(error):
                raise AssertionError(f"{label}: unexpected failure {error}") from error
        else:
            raise AssertionError("semantic control accepted: " + label)
        outcomes[label] = {"at": hex(pc), "rejected_by": expected}
    return outcomes


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument(
        "--controls",
        action="store_true",
        help="also replay the five semantic substitutions",
    )
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    version = importlib.metadata.version("triton-library")
    if version != "1.0.0rc4":
        p.error("install the pinned triton-library wheel")
    image, digest = bind(args.elf)
    reference = canonical_reference()
    result = Request(image).run()
    result.update(
        elf_sha256=digest,
        triton_version=version,
        canonical_definition_sha256=reference,
        entry=hex(0xB139A4),
        stopped_before=hex(SVC),
    )
    if args.controls:
        result["controls"] = controls(image)
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(encoded)
    print(encoded, end="")


if __name__ == "__main__":
    main()
