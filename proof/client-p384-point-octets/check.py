#!/usr/bin/env python3
"""Certify the selected ARM64 SEC 1 octet decoder through its coordinate setter calls."""

import argparse
import hashlib
import importlib.metadata
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE.parent / "client-p384"), str(HERE.parent / "nsm-issuer")]
import triton
from dispatch import CLIENT, GROUP_METHOD, P, REV, integration, relro, selected, static_bindings
from octets import (
    AFFINE,
    COMPRESSED,
    DECODER,
    INFINITY,
    PUBLIC,
    Case,
    Octets,
    exhaustive,
    parity_cases,
    partitions,
)
from request_execution import Counterexample

HELPERS = (
    "EC_POINT_oct2point",
    "ossl_ec_GFp_simple_oct2point",
    "EC_POINT_set_to_infinity",
    "EC_POINT_set_compressed_coordinates",
    "EC_POINT_set_affine_coordinates",
    "BN_num_bits",
    "BN_CTX_start",
    "BN_CTX_end",
    "BN_CTX_free",
    "BN_CTX_get",
    "BN_bin2bn",
    "BN_ucmp",
    "BN_is_odd",
    "ERR_new",
    "ERR_set_debug",
    "ERR_set_error",
)
PARENTS = {
    "proof/client-p384-import/evidence.json": "3dae8fc081ab686233e295532df5b682a4a5246256472926ee568cb638c7733c",
    "proof/client-p384/scalar-evidence.json": "5e0fc4f40c387180b7e57ac7c50372a0fcb6af558dc4be9a319ca5df1f6dc998",
    "proof/client-p384/evidence.json": "5e80a11baabbb056bf52e6f70b2847af2efee412ff97b9c0c387655a2b86228b",
    "proof/client-p384-caller-width/evidence.json": "1c393709f1658a0084bc92f29ce3fea8610a0a3485ce0d1f134edcfac0903908",
    "proof/client-p384-verdict/evidence.json": "7745a0914976ed1114d6b18e00a9ed658024f9889ee3083ce2fa95a25065de9d",
}


def sha(b):
    return hashlib.sha256(b).hexdigest()


def image(elf):
    data, _, images = selected(elf)
    static_bindings(data, images)
    rows, _ = integration.native.elf.machine.symbols(data)
    for name in HELPERS:
        (row,) = [r for r in rows if r["symbol"] == name]
        images[name] = (
            row["address"],
            integration.native.elf._linked_data(data, row["address"], row["size"], 5),
        )
    for name, pc in zip(HELPERS[:5], (PUBLIC, DECODER, INFINITY, COMPRESSED, AFFINE), strict=True):
        if images[name][0] != pc:
            raise ValueError("unexpected entry " + name)
    method = relro(data, GROUP_METHOD, 416)
    if struct.unpack_from("<II", method) != (1, 406) or struct.unpack_from("<Q", method, 152) != (0,):
        raise ValueError("unexpected prime-field octet dispatch settings")
    return data, images, method


def mutations(data, images, method):
    # Each modification affects an argument, tag, width, bound or parity used by
    # an explicitly exercised theorem case. File bytes remain untouched.
    controls = (
        ("other_field_dispatch", 0x3C9D5C, 0x7106591F, 0x71065D1F, Case(2, "exact")),
        ("hybrid_tag_rejected", 0x3D0E7C, 0x121E1509, 0x121F1909, Case(6, "exact")),
        ("one_byte_shorter_field", 0x3D0F34, 0x13037D18, 0x13047D18, Case(2, "exact")),
        ("shift_x_one_byte", 0x3D1020, 0x9100077B, 0x91000B7B, Case(2, "exact")),
        ("widen_x_import", 0x3D1028, 0x2A1803E1, 0x52800621, Case(2, "exact")),
        ("admit_x_equal_to_p", 0x3D1048, 0x37F80260, 0x36F80260, Case(2, "exact", x_in=False)),
        ("lose_compressed_parity", 0x3D10A8, 0x2A1503E3, 0x2A1F03E3, Case(3, "exact")),
        ("use_x_as_y_pointer", 0x3D10C0, 0x8B38C360, 0xAA1B03E0, Case(4, "exact")),
        ("admit_y_equal_to_p", 0x3D10E0, 0x37F80100, 0x36F80100, Case(4, "exact", y_in=False)),
        (
            "invert_hybrid_parity_gate",
            0x3D1114,
            0x54000121,
            0x54000120,
            Case(7, "exact", parity_ok=False),
        ),
        ("send_y_in_place_of_x", 0x3D1120, 0xAA1903E2, 0xAA1A03E2, Case(4, "exact")),
    )
    base = Octets(data, images, method, Case(2, "exact"))
    results = {}
    for label, pc, old, new, case in controls:
        actual = struct.unpack("<I", base.static(pc, 4, 5))[0]
        if actual != old:
            raise ValueError(f"{label} expected {old:#x}, found {actual:#x}")
        [(addr, _, off, _, _)] = [
            segment
            for segment in base.segments
            if segment[-1] == 5 and segment[0] <= pc < segment[0] + segment[3]
        ]
        image_copy = bytearray(data)
        struct.pack_into("<I", image_copy, off + pc - addr, new)
        try:
            Octets(bytes(image_copy), images, method, case).execute()
        except (Counterexample, ValueError) as error:
            # Only failed claim/endpoint checks are acceptable controls.
            if not isinstance(error, Counterexample) and "unexpected decoder target" not in str(error):
                raise
            results[label] = {
                "pc": hex(pc),
                "original": hex(old),
                "mutated": hex(new),
                "case": case.name(),
                "rejection": str(error).split(": solver status")[0],
            }
        else:
            raise ValueError("undetected instruction change " + label)
    return results


def run(args):
    data, images, method = image(args.elf)
    if importlib.metadata.version("triton-library") != "1.0.0rc4":
        raise ValueError("unexpected symbolic interpreter")
    for path, wanted in PARENTS.items():
        contents = (ROOT / path).read_bytes()
        record = json.loads(contents)
        if sha(contents) != wanted or record["client_sha256"] != CLIENT:
            raise ValueError("different predecessor selection: " + path)
        if path.endswith("client-p384-import/evidence.json"):
            address, code = images["BN_bin2bn"]
            if record["native_functions"]["BN_bin2bn"] != {
                "address": hex(address),
                "bytes": len(code),
                "sha256": sha(code),
            }:
                raise ValueError("selected integer import differs from the proven routine")
    completeness = exhaustive(data)
    parity = parity_cases(data, images, method)
    cases = {c.name(): Octets(data, images, method, c).execute() for c in partitions()}
    controls = mutations(data, images, method)
    from fixtures import public

    runtime = public(args.elf, images, args.clang, args.lld, args.qemu)
    names = set(HELPERS)
    input_files = {
        HERE / "check.py",
        HERE / "octets.py",
        HERE / "fixtures.py",
        HERE / "public.c",
        HERE.parent / "client-p384/fixture.S",
        ROOT / "tee/boundary/src/p384_signature.rs",
        HERE.parent / "nsm-issuer/request-requirements.txt",
        ROOT / "experiments/arm64-client/profiles.json",
    }
    input_files.update(
        Path(m.__file__).resolve()
        for m in sys.modules.values()
        if getattr(m, "__file__", None)
        and str(m.__file__).endswith(".py")
        and Path(m.__file__).resolve().is_relative_to(ROOT)
    )
    return {
        "client_sha256": CLIENT,
        "source_revision": REV,
        "prime": hex(P),
        "group_method": hex(GROUP_METHOD),
        "native_entries": {
            k: {"pc": hex(images[k][0]), "bytes": len(images[k][1]), "sha256": sha(images[k][1])}
            for k in sorted(names)
        },
        "scope": "Default prime-field P-384 method, compatible group and point, caller-provided context; successful scratch and import contracts. Stops at coordinate setters.",
        "case_partition": completeness,
        "cases": cases,
        "native_y_parity": parity,
        "instruction_controls": controls,
        "public_vectors": runtime,
        "parents_sha256": PARENTS,
        "sources_sha256": {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in sorted(input_files)},
        "triton_sha256": sha(Path(triton.__file__).read_bytes()),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    print(json.dumps(run(args), indent=2, sort_keys=True))
