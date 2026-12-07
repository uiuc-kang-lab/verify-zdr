#!/usr/bin/env python3
"""Exercise the selected Nitro hash adapter on the AWS signing inputs and SHA-384 boundaries."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

import cryptography
from cryptography import x509
from cryptography.hazmat.bindings import _rust
from cryptography.hazmat.primitives import serialization

import check_vectors
from check_vectors import build_linked_runner, proof

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FIXTURE = ROOT / "tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"
FIXTURE_HASH = "c9f773ce17c720028abc33639bb4ba3e61077164bbfa410510e4b545d7d1ebfe"
ADAPTER = ("0x38f7fc", 212, "805b3b3a8a1f6a9aa378a769071bd6960c4c20cf540a2ac526a8fe352857cdf4")
EVP_INIT = (
    "EVP_MD_CTX_new", "EVP_DigestInit_ex",
    "evp_md_init_internal", "evp_generic_fetch", "inner_evp_generic_fetch", "ossl_method_construct",
    "evp_md_from_algorithm", "ossl_method_store_fetch", "sha384_internal_init", "SHA384_Init",
)
FINAL = ("EVP_DigestFinal_ex", "sha384_internal_final", "SHA384_Final", "SHA512_Final")
DISPATCH = "sha512_block_data_order"


def signing_inputs():
    doc = FIXTURE.read_bytes()
    if hashlib.sha256(doc).hexdigest() != FIXTURE_HASH:
        raise ValueError("Unexpected AWS attestation fixture")
    # DER slices in the hash-authenticated published document, from the root to the leaf.
    cases = {}
    for name, offset, size in (
        ("root", 1583, 533), ("ca1", 2119, 707), ("ca2", 2829, 792),
        ("ca3", 3624, 644), ("leaf", 932, 638),
    ):
        cert = x509.load_der_x509_certificate(doc[offset:offset + size])
        if name == "root" and cert.public_bytes(serialization.Encoding.DER) != (ROOT / "tee/nitro/aws-root.der").read_bytes():
            raise ValueError("Unexpected certificate trust anchor")
        cases[name] = cert.tbs_certificate_bytes
    if (doc[:2], doc[6:10], doc[4298:4300]) != (b"\x84\x44", b"\xa0\x59\x10\xc0", b"\x58\x60"):
        raise ValueError("Unexpected COSE_Sign1 framing")
    cases["cose"] = b"\x84\x6aSignature1\x44" + doc[2:6] + b"\x40\x59\x10\xc0" + doc[10:4298]
    return cases


def entries(data):
    symbols = proof.native.elf._symbol_locations(data)

    def select(name, suffix=False):
        found = [s for s in symbols if (s["symbol"].endswith(name) if suffix else s["symbol"] == name)]
        if len(found) != 1:
            raise ValueError(f"Expected a unique function named {name}")
        s = found[0]
        code = proof.native.elf._linked_data(data, s["address"], s["size"], 5)
        return dict(symbol=s["symbol"], pc=hex(s["address"]), bytes=s["size"],
                    sha256=hashlib.sha256(code).hexdigest())

    traced = {name: select(name) for name in (
        *EVP_INIT, *FINAL, "EVP_sha384", "EVP_DigestUpdate", "SHA384_Update", DISPATCH,
        "sha512_block_armv8", "EVP_MD_CTX_free",
    )}
    traced.update(
        nitro_hash384=select("attestation_path10Primitives7hash384", suffix=True),
        rust_sha384=select("13MessageDigest6sha384", suffix=True),
        rust_hash=select("7openssl4hash4hash", suffix=True), libc_start=select("__libc_start_main"),
    )
    adapter = traced["nitro_hash384"]
    if (adapter["pc"], adapter["bytes"], adapter["sha256"]) != ADAPTER:
        raise ValueError("Unexpected production NativeVerifier::hash384")
    return traced


def check_path(visited, selected, length):
    path = ["libc_start", "nitro_hash384", "rust_sha384", "EVP_sha384", "rust_hash", *EVP_INIT, "EVP_DigestUpdate"]
    if length:
        path.append("SHA384_Update")
    if length >= 128:
        path.extend((DISPATCH, selected))
    path.extend(FINAL)
    for _ in range(1 + int(length % 128 >= 112)):
        path.extend((DISPATCH, selected))
    path.append("EVP_MD_CTX_free")
    ordered = iter(visited)
    if not all(entry in ordered for entry in path):
        raise ValueError(f"Missing or reordered digest call for {selected} with {length} bytes")
    unexpected = "scalar_body" if selected == "sha512_block_armv8" else "sha512_block_armv8"
    if unexpected in visited or (not length and "SHA384_Update" in visited):
        raise ValueError(f"Unexpected digest call for {selected} with {length} bytes")
    if visited.count(DISPATCH) != int(length >= 128) + 1 + int(length % 128 >= 112):
        raise ValueError("Unexpected number of compressor invocations")


def run(artifact, clang, lld, qemu):
    data = artifact.read_bytes()
    if hashlib.sha256(data).hexdigest() != proof.CLIENT:
        raise ValueError("Unexpected selected Nitro client")
    if (struct.unpack_from("<Q", data, 32)[0], struct.unpack_from("<HH", data, 54),
            struct.unpack_from("<II6Q", data, 64)[:4]) != (64, (56, 9), (6, 4, 64, 0x200040)):
        raise ValueError("Unexpected program header geometry for musl startup")
    traced = entries(data)
    addresses = {int(item["pc"], 16): key for key, item in traced.items()}
    # The fall-through after the four dispatch instructions enters the scalar implementation.
    addresses[int(traced[DISPATCH]["pc"], 16) + 16] = "scalar_body"
    filter_arg = ",".join(f"{pc:#x}+4" for pc in addresses)
    messages = signing_inputs() | {"empty": b"", "abc": b"abc"}
    messages.update({f"bytes_{n}": bytes(range(n)) for n in (111, 112, 127, 128, 129)})
    paths = {}
    with tempfile.TemporaryDirectory() as folder:
        directory = Path(folder)
        runner = build_linked_runner(artifact, directory, clang, lld,
                                     {k: traced[k] for k in ("nitro_hash384", "libc_start")},
                                     (HERE / "adapter_fixture.S").read_text(), proof.CLIENT)
        for cpu, selected in (("cortex-a53", "scalar_body"), ("max", "sha512_block_armv8")):
            results = {}
            for name, msg in messages.items():
                log = directory / "trace"
                proc = subprocess.run([qemu, "-cpu", cpu, "-U", "OPENSSL_armcap", "-d", "exec,nochain", "-dfilter", filter_arg,
                                       "-D", str(log), str(runner)], input=struct.pack("<I", len(msg)) + msg,
                                      capture_output=True, timeout=30)
                if proc.returncode or proc.stdout != hashlib.sha384(msg).digest():
                    raise ValueError(f"Incorrect {cpu} digest for {name}, exit {proc.returncode}")
                pcs = (int(pc, 16) for pc in re.findall(r"\[[0-9a-f]+/([0-9a-f]+)/", log.read_text()))
                visited = [addresses[pc] for pc in pcs if pc in addresses]
                check_path(visited, selected, len(msg))
                # Guest symbol sequences are stable across host address randomization.
                results[name] = hashlib.sha256("\n".join(visited).encode()).hexdigest()
            paths[cpu] = results
    files = [
        Path(__file__), HERE / "adapter_fixture.S", Path(check_vectors.__file__), Path(proof.__file__),
        Path(build_linked_runner.__code__.co_filename), Path(proof.integration.__file__),
        Path(proof.native.__file__), Path(proof.native.elf.__file__), Path(proof.native.elf.machine.__file__),
        Path(proof.native.elf.machine.pilot.__file__), ROOT / "tee/nitro/aws-root.der", FIXTURE,
    ]
    bins = {"clang": clang, "lld": lld, "qemu": qemu, "python": sys.executable}
    executables = {key: Path(shutil.which(value)).resolve() for key, value in bins.items()}
    executables["cryptography_rust"] = Path(_rust.__file__)
    return dict(elf_sha256=proof.CLIENT, fixture_sha256=FIXTURE_HASH, native_entrypoints=traced,
                input_lengths={name: len(msg) for name, msg in messages.items()}, guest_trace_sha256=paths,
                inputs_sha256={str(p.resolve().relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
                cryptography_version=cryptography.__version__,
                tool_sha256={name: hashlib.sha256(p.read_bytes()).hexdigest() for name, p in executables.items()},
                high_level_evp_proved=False, whole_application_proved=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    print(json.dumps(run(args.elf, args.clang, args.lld, args.qemu), indent=2))
