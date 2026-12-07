#!/usr/bin/env python3
"""Replay the status-zero NSM error family on both pinned application images."""

# The pinned native and prefix replay backends live in adjacent proof articles.
# ruff: noqa: E402
import argparse
import hashlib
import importlib.metadata
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FAILED = HERE.parent / "nsm-failed-issuance"
NSM = HERE.parent / "nsm-issuer"
sys.path[:0] = [str(FAILED), str(NSM)]
spec = importlib.util.spec_from_file_location(
    "nsm_failure_checker", FAILED / "check.py"
)
failed = importlib.util.module_from_spec(spec)
spec.loader.exec_module(failed)

from failure import caller
from guest_cases import guest_cases
from ideal import check as check_projection
from response_loops import WIPE_HEADS, errno_returns, wipe_step
from returned import Returned, cbor_error

PARENTS = {
    "proof/nsm-failed-issuance/evidence.json": "cd9e4f9941085fe77b1136f868cdd1d4f9003e7aa18b7ac669f01a425253c4b0",
    "proof/nsm-issuer/response-interval-evidence.json": "70b0ad46804413d9e547e79a0180bdc45a6d543246f1263f12b0768b232a4256",
    "proof/nsm-issuer/request-evidence.json": "a7098e7532d2c25354bc7ad78078b98a7d891a9074d38fc8ec65c2233c4663cd",
    "proof/application-issuance-refinement/evidence.json": "10aa203777f671ec8335ce6514e5ae936338d3eebdd87de08aa6e27f8574dc0a",
}
API = "tee/vendor/aws-nitro-enclaves-nsm-api/src/api/mod.rs"
SOURCES = [
    API,
    "tee/vendor/aws-nitro-enclaves-nsm-api/src/driver/mod.rs",
    "tee/nitro/src/nsm.rs",
    "tee/src/channel.rs",
    "tee/boundary/src/server.rs",
    "tee/boundary/src/offer.rs",
    "proof/ideal-attestation/public_context_bootstrap.rs",
    "proof/ideal-attestation/joint_environment.rs",
    "proof/application-issuance-refinement/refinement.rs",
    "experiments/static-sha256/check_primitive_vectors.py",
    "experiments/static-sha256/check_integration.py",
    *(
        "proof/nsm-issuer/" + s
        for s in (
            "request_execution.py",
            "response_execution.py",
            "response_loops.py",
            "wire_vectors.py",
            "response_fixture.S",
            "request-requirements.txt",
            "layout.json",
            "wire-layout.json",
        )
    ),
    *(
        "proof/nsm-failed-issuance/" + s
        for s in ("check.py", "failure.py", "prefix.rs", "projection.py")
    ),
    *(
        "proof/nsm-returned-response/" + s
        for s in (
            "check.py",
            "returned.py",
            "ideal.py",
            "disclosure.rs",
            "decoder.S",
            "guest_cases.py",
            "README.md",
        )
    ),
]
CONTROLS = [
    (
        "device_error_name_decodes_to_wrong_code",
        "InternalError",
        0xB35E5C,
        "09018052",
        "e9008052",
        "serde subcode",
    ),
    (
        "empty_decoder_failure_fallback_is_wrong",
        "EmptyIovec",
        0xB141CC,
        "09018052",
        "e9008052",
        "driver error code",
    ),
    (
        "drop_typed_error_discriminant",
        "Success",
        0xB14140,
        "bb6200a9",
        "bf6200a9",
        "driver error discriminant",
    ),
]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def cases():
    text = (ROOT / API).read_text()
    if (
        text.count("pub enum ErrorCode {") != 1
        or text.count("    Error(ErrorCode),") != 1
    ):
        raise ValueError("NSM error types changed")
    body = text.split("pub enum ErrorCode {", 1)[1].split("}", 1)[0]
    names = [
        line.strip()
        for line in body.splitlines()
        if line.strip() and not line.strip().startswith("///")
    ]
    if not all(re.fullmatch(r"[A-Z][a-zA-Z]+,", name) for name in names):
        raise ValueError("expected implicit consecutive Rust ErrorCode discriminants")
    names = [name[:-1] for name in names]
    if len(names) != len(set(names)) or len(names) != 9 or names[-1] != "InternalError":
        raise ValueError("unexpected native ErrorCode variants")
    return {
        "EmptyIovec": (b"", names.index("InternalError")),
        **{name: (cbor_error(name), i) for i, name in enumerate(names)},
    }


def replay(args):
    for path, expected in PARENTS.items():
        if sha((ROOT / path).read_bytes()) != expected:
            raise ValueError("wrong predecessor " + path)
    predecessor = json.loads((FAILED / "evidence.json").read_bytes())
    request = json.loads((NSM / "request-evidence.json").read_bytes())["shared_result"]
    tools = predecessor["tools"]
    if importlib.metadata.version("triton-library") != tools["triton"] or (
        "Version: " + tools["verus"]
    ) not in subprocess.check_output([args.verus, "--version"], text=True):
        raise ValueError("changed solver frontend or verifier version")
    for name, path in [
        ("clang", args.clang),
        ("rust-lld", args.lld),
        ("qemu-aarch64", args.qemu),
    ]:
        if sha(path.read_bytes()) != tools["guest_sha256"][name]:
            raise ValueError("changed guest tool " + name)
    samples = cases()
    projection = check_projection(ROOT, HERE, args.verus)
    profiles, controls = {}, {}
    for name in ("original", "framed"):
        path = getattr(args, name)
        image = path.read_bytes()
        digest = sha(image)
        parent = predecessor["profiles"][name]
        if digest != parent["elf_sha256"]:
            raise ValueError("wrong selected ELF " + name)
        errno_returns(image)
        for head in WIPE_HEADS:
            wipe_step(image, head)
        app = caller(image)
        if app != parent["caller"]:
            raise ValueError("caller no longer joins the issuer Err slot")
        direct_guest = guest_cases(
            path, digest, samples, args.clang, args.lld, args.qemu
        )
        state = Returned(image)
        first = state.run()
        keys = ("trace_sha256", "instructions", "executed_code_sha256")
        if any(first[k] != request[k] for k in keys):
            raise ValueError("changed request prefix")
        native = {
            case: failed.from_prefix(state, params) for case, params in samples.items()
        }
        if name == "original":
            for control in CONTROLS:
                controls[control[0]] = failed.from_prefix(
                    state, samples[control[1]], control
                )
        profiles[name] = dict(
            elf_sha256=digest,
            caller=app,
            request_prefix={k: first[k] for k in keys},
            native_post_syscall=native,
            direct_decoder_guest=direct_guest,
        )
    return dict(
        schema="nsm_returned_response_v1",
        parents_sha256=PARENTS,
        source_inputs_sha256={p: sha((ROOT / p).read_bytes()) for p in SOURCES},
        profiles=profiles,
        tools=tools,
        semantic_controls=controls,
        projection=projection,
        scope=dict(
            kernel_status=0,
            device_error_variants=9,
            zero_length_iovec=True,
            request_svc="0xb891ac",
            serde_entry="0xb33ff8",
            public_issuer_ret="0xb13adc",
            public_caller_absent_store="0xb0e7c4",
            public_after_separate_grant="Missing",
            empty_attestation_document="Malformed",
            pending="authorization-only prefix",
            ignored_backing_bytes="never read before wipe",
            symbolic_execution="complete original request and status-zero continuation to issuer RET; separate caller slice to cleanup entry",
            direct_guest="original Deserialize entry under fixture slice state only; two emulated CPUs; no syscall or device reply supplied by QEMU",
            external=[
                "separate setup grant and matched binding",
                "kernel response law",
                "attestation root or signature",
                "successful allocator and readable disjoint memory",
                "other encodings and response types",
            ],
        ),
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("original", "framed", "verus", "clang", "lld", "qemu"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--write", action="store_true", help="record a new receipt")
    args = p.parse_args()
    data = json.dumps(replay(args), sort_keys=True, indent=2) + "\n"
    evidence = HERE / "evidence.json"
    if args.write:
        evidence.write_text(data)
    elif data != evidence.read_text():
        raise SystemExit("replay differs from frozen receipt")
    print(sha(data.encode()))


if __name__ == "__main__":
    main()
