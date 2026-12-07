#!/usr/bin/env python3
"""Bind the closed public Snow opening and its full copy proof to either selected ELF."""
import argparse
import gzip
import json
from pathlib import Path

import check_transport_public_open as previous
import check_snow_open_complete as complete

HERE = Path(__file__).resolve().parent
digest, require = previous.digest, previous.require


def statements(path, names):
    raw = path.read_bytes()
    if raw.startswith(b"\x1f\x8b"):
        raw = gzip.decompress(raw)
    proofs = complete.length.primitives.native.validate_log(raw.decode(), names)
    return raw, proofs


def check_scope(proofs, older):
    suffix, copy, public = (" ".join(proofs[name].split()) for name in complete.MACHINE)
    require(all(claim.count("ensures arm") == 1 for claim in (suffix, copy, public)),
            "unexpected number of machine execution judgments")
    require("64 <= r" in suffix and "r <= 65535" in suffix and "read PC s = lr" in suffix,
            "copy suffix bounds or return changed")
    require(all(term in copy for term in (
        "n <= 65535", "nonoverlapping (dst,n) (word pc,396)", "nonoverlapping (dst,n) (src,n)",
        "aligned_bytes_loaded s (word pc) snow_public_memcpy_mc", "read PC s = word pc", "read X0 s = dst",
        "read X1 s = src", "read X2 s = word n", "read X30 s = lr", "bytes (src,n)) s = data",
        "read PC s = lr", "bytes (dst,n)) s = data",
        "MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes (dst,n)]")),
        "full musl entry, return value, extent or frame changed")

    # Drop the earlier nested memcpy judgment and compare its entire consequent
    # including quantified variables, layout guard, original ABI and both outcomes.
    before = " ".join(older[previous.public.CONDITIONAL[0]].split())
    header, old_body = before.split(". ", 1)
    current_header, body = public.split(". ", 1)
    require(set(header.split()[2:]) == set(current_header.split()[2:]), "quantified public inputs changed")
    marker = "==> ((aligned 16 outer"
    require(old_body.count(marker) == 1 and body == "((aligned 16 outer" + old_body.split(marker)[1],
            "public guard, input, output or frame differs from the proved wrapper")
    require("len <= 65519" in body and "len <= 64 /\\" not in body and "0 < len" in body,
            "public nonempty admissible range changed")


def scope_controls(proofs, older):
    _, copy, public = complete.MACHINE
    cases = (
        ("bounded_public_copy", public, "len <= 65519", "len <= 64"),
        ("detached_pc_for_public_entry", public, "read PC s = word 11804332", "read PC s = word 11814592"),
        ("wrong_error_detail", public, "bytes8 (word_add result (word 1))) s = word 6",
         "bytes8 (word_add result (word 1))) s = word 5"),
        ("only_188_code_bytes", copy, "(word pc,396)", "(word pc,188)"),
        ("copy_assumed_at_entry", copy, "bytes (src,n)) s = data", "bytes (dst,n)) s = data"),
        ("extra_native_premise", public, "ensures arm", "ensures arm ==> ensures arm"),
    )
    rejected = []
    for label, name, old, new in cases:
        claim = " ".join(proofs[name].split())
        require(old in claim, "ineffective negative control " + label)
        try:
            check_scope(proofs | {name: claim.replace(old, new, 1)}, older)
        except ValueError:
            rejected.append(label)
        else:
            raise ValueError("accepted negative control " + label)
    return rejected


def run(elf, transcript, controls):
    old_path = HERE / "snow-public-open-kernel.log.gz"
    prior = previous.run(elf, old_path, False)
    _, older = statements(old_path, previous.public.MACHINE + previous.public.CONDITIONAL + previous.public.VALUES)
    raw, proofs = statements(transcript, complete.MACHINE)
    check_scope(proofs, older)
    memcpy = prior["native_symbols"]["memcpy"]
    require(memcpy["pc"] == "0xb8d220" and memcpy["bytes"] == 396 and
            memcpy["sha256"] == "c0734e8f428146fcf55f78b9ec07ae4634db888898fd0239c1f5376907318b3c",
            "different linked musl memcpy")
    result = {
        "elf_sha256": prior["elf_sha256"], "native_symbols": prior["native_symbols"],
        "linked_constants": prior["linked_constants"], "public_predecessor_log_sha256": prior["kernel_log_sha256"],
        "kernel_log_sha256": digest(raw), "statements_sha256": {k: digest(v.encode()) for k, v in proofs.items()},
    }
    if controls:
        result["rejected_controls"] = scope_controls(proofs, older)
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--kernel-log", type=Path, default=HERE / "snow-open-complete-kernel.log.gz")
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
    print(json.dumps(run(args.elf, args.kernel_log, args.controls), indent=2))
