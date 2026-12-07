#!/usr/bin/env python3
"""Bind the public Snow ABI and the precise copy premise to either selected service ELF."""
import argparse
import gzip
import json
from pathlib import Path
import tempfile

import check_transport_open as wrapper
import check_transport_open_verdict as detached
import check_snow_public_open as public

HERE = Path(__file__).resolve().parent
require = detached.matching.fixed.require
digest = detached.matching.fixed.digest


def check_scope(proofs):
    for name in public.MACHINE + public.CONDITIONAL:
        count = 2 if name in public.CONDITIONAL else 1
        require(proofs[name].count("ensures arm") == count, f"unexpected machine premises for {name}")
    for name in (public.MACHINE[-1], public.CONDITIONAL[0]):
        claim = " ".join(proofs[name].split())
        guard, execution = claim.rsplit("ensures arm", 1)
        pre, post = execution.split(" (if expected =", 1)
        inputs = (
            "read PC s = word 11804332", "read SP s = word_add outer (word 608)", "read X8 s = result",
            "read X0 s = keyptr", "read X1 s = nonce", "read X2 s = ad", "read X3 s = word alen",
            "read X4 s = wire", "read X5 s = word (len + 16)", "read X6 s = dst", "read X7 s = cap",
            "bytes (keyptr,32)) s = val key", "bytes (ad,alen)) s = aad", "bytes (wire,len)) s = cipher",
            "bytes (word_add wire (word len),16)) s = val expected",
        )
        require(all(term in pre for term in inputs), f"public ABI or originating wire/key changed in {name}")
        require("bytes (dst,len))" not in pre and "aead_poly_limbs" not in pre and " = stream" not in pre,
                "initial payload or authenticator imposed at public entry")
        require("snow_open_plaintext_byte cipher" in post and "bytes (dst,len)) s = cipher" in post
                and "read PC s = lr" in post and "bytes8 (word_add result (word 1))) s = word 6" in post,
                "public return outcomes changed")
        if name == public.MACHINE[-1]:
            require("len <= 64" in guard, "bounded native memcpy range changed")
        else:
            copy = guard.split("ensures arm", 1)[1]
            require("read PC s = word 12112416" in copy and "read PC s = word 11804436" in copy
                    and "bytes (wire,len)) s = cipher" in copy and "bytes (dst,len)) s = cipher" in copy
                    and "bytes (word 12112416,396)) s = num_of_bytelist snow_public_memcpy_mc" in copy
                    and "nonoverlapping (dst,len) (wire,len + 16)" in guard
                    and "nonoverlapping (dst,len) (word 12112416,396)" in guard,
                    "full disjoint musl copy premise changed")


def scope_controls(proofs):
    short, conditional = public.MACHINE[-1], public.CONDITIONAL[0]
    cases = (
        ("detached_entry_substitution", short, "read PC s = word 11804332", "read PC s = word 11814592"),
        ("wrong_origin_for_ciphertext", short, "bytes (wire,len)) s = cipher", "bytes (dst,len)) s = cipher"),
        ("unrelated_key_pointer", short, "bytes (keyptr,32)) s = val key", "bytes (ad,32)) s = val key"),
        ("tag_at_wire_start", short, "word_add wire (word len),16)) s = val expected", "wire,16)) s = val expected"),
        ("short_proof_for_longer_copy", short, "len <= 64", "len <= 65"),
        ("prefix_only_long_copy", conditional, "bytes (word 12112416,396))", "bytes (word 12112416,188))"),
        ("omit_long_copy_premise", conditional, "ensures arm", "unverified_copy"),
    )
    rejected = []
    for label, export, old, new in cases:
        claim = " ".join(proofs[export].split())
        require(old in claim, "unchanged scope control " + label)
        try:
            check_scope(proofs | {export: claim.replace(old, new, 1)})
        except (ValueError, RuntimeError):
            rejected.append(label)
        else:
            raise ValueError("accepted mismatched public claim " + label)
    return rejected


def run(elf, transcript, controls, solver=None):
    prior = detached.run(elf, HERE / "snow-open-verdict-kernel.log.gz")
    group = public.length.primitives
    layout = json.loads(group.LAYOUT.read_bytes())
    with tempfile.TemporaryDirectory() as tmp:
        data = group.integration.bind_code(elf, Path(tmp), prior["elf_sha256"], {"poly_key": layout["poly_key"]})
    raw = transcript.read_bytes()
    if raw.startswith(b"\x1f\x8b"):
        raw = gzip.decompress(raw)
    proofs = group.native.validate_log(raw.decode(), public.MACHINE + public.CONDITIONAL + public.VALUES)
    check_scope(proofs)
    result = {
        "elf_sha256": prior["elf_sha256"], "native_symbols": prior["native_symbols"] | {
            "poly_key": {k: layout["poly_key"][k] for k in ("pc", "bytes", "sha256")}},
        "linked_constants": public.sigma(data, layout), "detached_log_sha256": prior["kernel_log_sha256"],
        "kernel_log_sha256": digest(raw), "statements_sha256": {k: digest(v.encode()) for k, v in proofs.items()},
    }
    if solver:
        image = wrapper.run(elf, solver, controls)
        entry = json.loads((HERE / "transport-open-evidence.json").read_bytes())["same_image_results"]
        require(image["elf_sha256"] == prior["elf_sha256"] and image["results"] == entry["results"],
                "public-entry or all-length musl transfer changed")
        if controls:
            require(image["rejected"] == entry["rejected"], "public wrapper controls changed")
        result["separate_symbolic_transfer"] = {
            "results_sha256": digest(json.dumps(image["results"], sort_keys=True).encode()),
            "copy_queries": sum(k.startswith("memcpy.") for k in image["results"]),
            "wrapper_queries": sum(not k.startswith("memcpy.") for k in image["results"]),
            "rejected_controls": image["rejected"],
        }
    if controls:
        result["rejected_scope_controls"] = scope_controls(proofs)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--kernel-log", type=Path, default=HERE / "snow-public-open-kernel.log.gz")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--solver", help="also replay the independent public-wrapper and all-length musl SMT cuts")
    args = parser.parse_args()
    print(json.dumps(run(args.elf, args.kernel_log, args.controls, args.solver), indent=2))
