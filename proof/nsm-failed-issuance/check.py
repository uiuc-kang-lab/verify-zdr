#!/usr/bin/env python3
"""Replay both selected NSM failure continuations, the caller and the public prefix."""

# The per-repository native modules are loaded after resolving the proof root.
# ruff: noqa: E402
import argparse
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "proof/nsm-issuer"))

from failure import CALL, Failed, caller, classifier
from response_loops import WIPE_HEADS, wipe_step
from guest import run as guest
from projection import verify
from request_execution import Counterexample, Request

PARENTS = {
    "proof/nsm-issuer/request-evidence.json": "a7098e7532d2c25354bc7ad78078b98a7d891a9074d38fc8ec65c2233c4663cd",
    "proof/nsm-issuer/probe-evidence.json": "5f37f2f6fe7aef12620e7cba98a326a54343edaf13cc0a074a1442c7d572573c",
    "proof/nsm-issuer/response-interval-evidence.json": "70b0ad46804413d9e547e79a0180bdc45a6d543246f1263f12b0768b232a4256",
    "proof/application-issuance-refinement/evidence.json": "10aa203777f671ec8335ce6514e5ae936338d3eebdd87de08aa6e27f8574dc0a",
    "proof/application-issuance-coupling/evidence.json": "3e49bc611040ee367adc76fb12e8661eadc79ef51e9f6727ecf3e4ce0deee082",
    "proof/causal-issuer-sampler/evidence.json": "184f6981225f5b0d727b610473eced861fac9a2ab956ee2b03adf67b24e399cd",
}

SOURCE = [
    "proof/nsm-issuer/request_execution.py",
    "proof/nsm-issuer/response_execution.py",
    "proof/nsm-issuer/response_loops.py",
    "proof/nsm-issuer/wire_vectors.py",
    "proof/nsm-issuer/response_fixture.S",
    "proof/nsm-issuer/layout.json",
    "proof/nsm-issuer/wire-layout.json",
    "experiments/static-sha256/check_primitive_vectors.py",
    "experiments/static-sha256/check_integration.py",
    "proof/nsm-issuer/request-requirements.txt",
    "proof/application-issuance-refinement/refinement.rs",
    "proof/ideal-attestation/public_context_bootstrap.rs",
    "proof/ideal-attestation/joint_environment.rs",
    "tee/boundary/src/offer.rs",
    "tee/boundary/src/server.rs",
    "tee/src/channel.rs",
    "tee/nitro/src/nsm.rs",
    "tee/vendor/aws-nitro-enclaves-nsm-api/src/api/mod.rs",
    "tee/vendor/aws-nitro-enclaves-nsm-api/src/driver/mod.rs",
    "proof/nsm-issuer/issuer.ml",
    *(
        f"proof/nsm-failed-issuance/{p}"
        for p in (
            "README.md",
            "check.py",
            "failure.py",
            "projection.py",
            "prefix.rs",
            "guest.py",
            "failure_fixture.S",
        )
    ),
]
VERSION = "0.2026.11.22.1ce6a59"

# These deliberately bypass the positive ELF pin only inside a child running
# a semantic negative control. All checks use the original positive postconditions.
CONTROLS = [
    (
        "lost_tls_errno",
        False,
        0xB86B88,
        "330000b9",
        "3f0000b9",
        "TLS errno to classifier",
    ),
    ("wrong_emsgsize_code", True, 0xB1405C, "e8008052", "08018052", "error subcode"),
    ("failed_handle_remains_live", False, 0xB13A60, "ca120039", "df120039", "poisoned"),
]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def substitute(image, pc, original, replacement):
    view = Request(image)
    for base, _, off, size, flags in view.segments:
        if flags == 5 and base <= pc < base + size - 3:
            pos = off + pc - base
            if image[pos : pos + 4].hex() != original:
                break
            return image[:pos] + bytes.fromhex(replacement) + image[pos + 4 :]
    raise ValueError("mutation instruction mismatch")


def from_prefix(state, message_size, control=None):
    # Fork strictly sequentially from the already-verified original syscall
    # state. Its symbolic variables and allocations stay intact in every child.
    read_fd, write_fd = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(read_fd)
        try:
            if control:
                _, _, pc, original, replacement, _ = control
                state.image = substitute(state.image, pc, original, replacement)
            try:
                result = state.follow(message_size)
            except Counterexample as exc:
                if not control or control[-1] not in str(exc):
                    raise
                result = "rejected at " + control[-1]
            else:
                if control:
                    raise ValueError("mutated continuation was accepted")
            packet = {"result": result}
        except Exception as exc:
            packet = {"error": f"{type(exc).__name__}: {exc}"}
        with os.fdopen(write_fd, "w") as pipe:
            json.dump(packet, pipe)
        os._exit(0)
    os.close(write_fd)
    with os.fdopen(read_fd) as pipe:
        data = pipe.read()
    _, status = os.waitpid(pid, 0)
    if status or not data:
        raise ValueError(f"continuation child failed: {status}")
    packet = json.loads(data)
    if "error" in packet:
        raise ValueError(packet["error"])
    return packet["result"]


def replay(args):
    for path, expected in PARENTS.items():
        if sha((ROOT / path).read_bytes()) != expected:
            raise ValueError("parent changed: " + path)
    source = {path: sha((ROOT / path).read_bytes()) for path in SOURCE}
    version = subprocess.check_output([args.verus, "--version"], text=True)
    if (
        "Version: " + VERSION not in version
        or importlib.metadata.version("triton-library") != "1.0.0rc4"
    ):
        raise ValueError("unsupported proof tool version")
    parent = json.loads((ROOT / "proof/nsm-issuer/request-evidence.json").read_bytes())
    guest_tools = json.loads(
        (ROOT / "proof/nsm-issuer/response-interval-evidence.json").read_bytes()
    )["tools_sha256"]
    for name, path in [
        ("clang", args.clang),
        ("rust-lld", args.lld),
        ("qemu-aarch64", args.qemu),
    ]:
        if sha(path.read_bytes()) != guest_tools[name]:
            raise ValueError("unexpected guest tool " + name)
    profiles = {}
    controls = {}
    projection = verify(ROOT, HERE / "prefix.rs", args.verus)
    for name in ("original", "framed"):
        image = getattr(args, name).read_bytes()
        digest = sha(image)
        if digest != parent["profiles"][name]["elf_sha256"]:
            raise ValueError("wrong ELF for " + name)
        table = classifier(image)
        for head in WIPE_HEADS:
            wipe_step(image, head)
        state = Failed(image)
        prefix = state.run()
        for key in ("instructions", "executed_code_sha256", "trace_sha256"):
            if parent["shared_result"][key] != prefix[key]:
                raise ValueError("the actual request differs at " + key)
        profiles[name] = dict(
            elf_sha256=digest,
            classifier_table_sha256=sha(table),
            caller=caller(image),
            closed_fd_guest=guest(
                getattr(args, name), digest, args.clang, args.lld, args.qemu
            ),
            request_entry_steps=prefix["instructions"],
            request_trace_sha256=prefix["trace_sha256"],
            linux_errno_90=from_prefix(state, True),
            remaining_linux_errnos=from_prefix(state, False),
        )
        if name == "original":
            for control in CONTROLS:
                controls[control[0]] = from_prefix(state, control[1], control)
            wrong = substitute(image, 0xB0E7C4, "680200f9", "7f0200f9")
            try:
                caller(wrong)
            except Counterexample as exc:
                if "absent offer discriminant" not in str(exc):
                    raise
            else:
                raise ValueError("mutated offer store accepted")
            controls["publish_present_offer"] = "rejected at absent offer discriminant"
    return dict(
        schema="nsm_failed_issuance_v1",
        source_inputs_sha256=source,
        parents_sha256=PARENTS,
        profiles=profiles,
        semantic_controls=controls,
        tools=dict(
            verus=VERSION,
            triton="1.0.0rc4",
            solvers=["Z3", "Bitwuzla"],
            guest_sha256=guest_tools,
        ),
        prefix_verification=projection,
        scope=dict(
            syscall="0xb891ac",
            linux_errno_inclusive=[1, 4095],
            emsgsize=90,
            public_caller=hex(CALL),
            returned="Missing after separate grant",
            stopped="authorization-only prefix; no completed issuance round",
            continued_handle="poisoned; subsequent granted evidence calls skip ioctl",
            excluded=[
                "setup grant implementation",
                "device or cancellation probability",
                "attestation root or genuine signature",
                "allocator failure",
                "unspecified success envelopes",
                "remote observation of internal grant",
            ],
        ),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original", type=Path, required=True)
    parser.add_argument("--framed", type=Path, required=True)
    parser.add_argument("--verus", type=Path, required=True)
    for name in ("clang", "lld", "qemu"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument(
        "--write", action="store_true", help="record a newly generated proof receipt"
    )
    args = parser.parse_args()
    result = json.dumps(replay(args), sort_keys=True, indent=2) + "\n"
    evidence = HERE / "evidence.json"
    if args.write:
        evidence.write_text(result)
    elif evidence.read_text() != result:
        raise SystemExit("replay differs from the frozen proof")
    print(sha(result.encode()))


if __name__ == "__main__":
    main()
