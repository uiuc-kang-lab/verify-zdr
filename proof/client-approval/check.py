#!/usr/bin/env python3
"""Verify the selected ARM64 client's attestation-to-Noise authorization path."""

import argparse
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import struct
import tempfile

from approval import Approval, Counterexample, HERE, PLATFORM, ROOT_ADDR, ROOT_SIZE
from signature_range import rule as scalar_rule
from vectors import ASSET, ROOT, ROOT_DER, policy_cases, run as client_vectors
from wire_vectors import proof
from test_binding import file_offset

SELECTED = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
UPSTREAM = "70b0ad46804413d9e547e79a0180bdc45a6d543246f1263f12b0768b232a4256"
CASES = (
    "approve",
    "binding_mismatch",
    "deployment_0",
    "deployment_1",
    "deployment_2",
    "deployment_3",
    "pki_rejected",
    "signature_rejected",
    "invalid_scalar",
)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def controls(image):
    tests = [
        (
            "COSE evidence length",
            0x382F70,
            0xAA1B03E1,
            0xAA1A03E1,
            "approve",
            "COSE envelope argument 1",
        ),
        (
            "deployment digest in place of offered peer",
            0x382F30,
            0x910042E1,
            0x9100C2E1,
            "approve",
            "hash preimage",
        ),
        (
            "wrong root address",
            0x38308C,
            0x913C4C21,
            0x913C5021,
            "approve",
            "PKI argument 1",
        ),
        (
            "shifted signed digest",
            0x3831A0,
            0x913C03E3,
            0x913C07E3,
            "approve",
            "COSE signature argument 3",
        ),
        (
            "report pointer replaced by expected binding",
            0x383364,
            0xF905D3E9,
            0xF905D3E3,
            "binding_mismatch",
            "approved report binding",
        ),
        (
            "failed signature ignored",
            0x3831AC,
            0x360014A0,
            0xD503201F,
            "signature_rejected",
            "expected authorization boundary",
        ),
        (
            "wrong Noise peer",
            0x38338C,
            0x91004121,
            0x9100C121,
            "approve",
            "Noise constructor argument 1",
        ),
        (
            "reversed scalar comparison",
            0x51F190,
            0x1A9F27EA,
            0x1A9F97EA,
            None,
            "next prefix less",
        ),
    ]
    results = {}
    for name, pc, orig, repl, case, reason in tests:
        off = file_offset(image, pc)
        if struct.unpack_from("<I", image, off)[0] != orig:
            raise ValueError("different opcode: " + name)
        data = bytearray(image)
        struct.pack_into("<I", data, off, repl)
        try:
            if case is None:
                scalar_rule(bytes(data))
            else:
                Approval(bytes(data), case).run()
        except Counterexample as exc:
            if reason not in str(exc):
                raise ValueError(f"{name}: unexpected counterexample: {exc}") from exc
        else:
            raise ValueError("mutation passed: " + name)
        results[name] = {"pc": hex(pc), "rejected_by": reason}
    return results


def check(a):
    profile = json.loads((ROOT / "experiments/arm64-client/profiles.json").read_bytes())
    (candidate,) = [p for p in profile["builds"] if p["elf"]["sha256"] == SELECTED]
    layout = json.loads((HERE / "layout.json").read_bytes())
    with tempfile.TemporaryDirectory() as tmp:
        image = proof.bind_code(a.client, Path(tmp), SELECTED, layout)
    s = Approval(image)
    if (
        s.static(ROOT_ADDR, ROOT_SIZE, 4) != ROOT_DER.read_bytes()
        or s.static(0x201A20, len(PLATFORM), 4) != PLATFORM
    ):
        raise ValueError("wrong production trust anchor or platform identity")
    upstream = (HERE.parent / "nsm-issuer/response-interval-evidence.json").read_bytes()
    if (
        sha(upstream) != UPSTREAM
        or version("triton-library")
        != json.loads(upstream)["shared_result"]["triton_version"]
    ):
        raise ValueError("different service evidence or symbolic runtime")
    if (
        sha(ASSET.read_bytes())
        != "c9f773ce17c720028abc33639bb4ba3e61077164bbfa410510e4b545d7d1ebfe"
    ):
        raise ValueError("different historical fixture")
    checks = scalar_rule(image)
    result = dict(
        client_sha256=SELECTED,
        client_source=candidate["source_revision"],
        root_der_sha256=sha(ROOT_DER.read_bytes()),
        root_address=hex(ROOT_ADDR),
        code_images=len(layout),
        service_document_evidence_sha256=UPSTREAM,
        triton_version=version("triton-library"),
        scalar_range=checks,
        verdicts={case: Approval(image, case).run() for case in CASES},
    )
    if a.controls:
        result.update(
            semantic_controls=controls(image),
            native_policy_vectors=policy_cases(
                a.client, SELECTED, layout, a.clang, a.lld, a.qemu
            ),
            unmodified_client_tcp=client_vectors(a.client, a.qemu),
        )
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("client", type=Path)
    p.add_argument("--controls", action="store_true")
    for name, default in [
        ("clang", "clang"),
        ("lld", "ld.lld"),
        ("qemu", "qemu-aarch64"),
    ]:
        p.add_argument("--" + name, default=default)
    print(json.dumps(check(p.parse_args()), indent=2, sort_keys=True))
