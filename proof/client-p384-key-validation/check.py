#!/usr/bin/env python3
"""Check the copied-key validation route of the selected ARM64 client."""

import argparse
import hashlib
import inspect
import json
from pathlib import Path
import struct

from loader import HERE, PROOF, load, parent
from join import EXTRA, QUICK, TABLE, joined
from cofactor import check_groups
from public_replay import native
from math_replay import prove
from width import Counterexample
import triton

ROOT = PROOF.parent
PINS = {
    "client-p384-key-copy": "216cfa137fbdf91320aba9b2c87312ec10d3dad38cbb79ae93ff3c756cb5d557",
    "client-p384-uncompressed-set": "9fcae6ed7053477daeeaa652edc1957c2e0b438b0e5886cedd9ef0a206610eca",
    "client-p384-affine": "4ba386e34a3eb2fee7a154aad486102cf45400ca75d3a0f5b41792d154a977f7",
    "client-p384-point-blind": "3b2b1f8d1536f78efcd6eb7ed195632f9b0eeaeccdbb2f241afa2ee809a7ad02",
    "client-p384-sec1-math": "fa040bc8684eb4604854bf2d90a33d8ac30fde22b801e1a13a99f801b688caa4",
    "client-p384-mont-decode": "5be84afd0f56e5353c58c569e42238784ce991792289870c9907b102062eac57",
    "client-p384-mont-context": "1187a0d2e075fc4c37a4db40f4e008284625ffbc6c0afee11e246ea314f48fd5",
}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def expect(value, message):
    if not value:
        raise ValueError(message)


def controls(code, symbols, tables, trace):
    # Change only the checker's instruction map. All native fixtures above
    # use the original load segments; no helper failures are forced.
    cases = [
        ("read X for Y in both-coordinate getter", 0x3D3650, 0xF9400EC2, 0xF9400AC2),
        ("omit the X range comparison", 0x3C5394, 0x97FF8749, 0x12800000),
        ("substitute a for b in the curve test", 0x3D429C, 0xF94036A2, 0xF94032A2),
        ("bypass quick validation", 0x3C545C, 0x97FFFF8E, 0x52800020),
    ]
    rejected = {}
    for name, pc, before, after in cases:
        expect(code[pc] == struct.pack("<I", before), "incorrect control instruction")
        try:
            joined({**code, pc: struct.pack("<I", after)}, symbols, tables, trace)
        except Counterexample as e:
            rejected[name] = str(e)
        else:
            raise ValueError("accepted semantic control " + name)
    return rejected


def machine(args, parents):
    reference = parents["client-p384-uncompressed-set"]
    expect(
        sha(triton.__file__) == reference["triton_sha256"],
        "different solver/interpreter",
    )
    for tool in ("clang", "lld", "qemu"):
        expect(
            sha(getattr(args, tool)) == reference["native_tool_sha256"][tool],
            "different " + tool,
        )
    sym, code, tables = load(args.elf)

    def image(n):
        pc, b = sym[n]
        return [hex(pc), len(b), hashlib.sha256(b).hexdigest()]

    for n, p in [
        ("BN_from_montgomery", "client-p384-mont-decode"),
        ("BN_cmp", "client-p384-point-blind"),
        ("BN_mod_mul_montgomery", "client-p384-uncompressed-set"),
        ("BN_mod_add_quick", "client-p384-uncompressed-set"),
        ("BN_ucmp", "client-p384-uncompressed-set"),
        ("ossl_ec_GFp_simple_is_on_curve", "client-p384-uncompressed-set"),
    ]:
        expect(image(n) == parents[p]["linked_symbols"][n], "different linked cut " + n)
    for n, s in parents["client-p384-key-copy"]["functions"].items():
        expect(
            n in sym and image(n) == [s["pc"], s["bytes"], s["sha256"]],
            "different copied-key caller " + n,
        )
    curve = reference["decoded_program"]
    expect(
        "SETTER_SELECTED_P384" in reference["hol"]["closed"], "missing unit-Z curve law"
    )
    expect(
        reference["native_group_shapes"]["key_attached"]["group_field_tops"]
        == {"64": 6, "96": 6, "104": 6, "128": 3},
        "different coordinates or field shape",
    )
    caller = joined(code, sym, tables, curve)
    previous = parents["client-p384-key-copy"]["caller_route"]
    keys = ("start", "callback_public_point", "coordinates", "allocations")
    expect(all(caller[k] == previous[k] for k in keys), "different copied-point route")
    groups = check_groups(args.elf)
    rejected = controls(code, sym, tables, curve)
    vectors = native(args, sym)
    names = (
        *EXTRA,
        QUICK,
        "EC_KEY_check_key",
        "ossl_ec_key_simple_check_key",
        "ossl_ec_key_public_check",
        "EC_GROUP_get0_cofactor",
        "BN_is_one",
        "EC_POINT_mul",
        "ossl_ec_key_private_check",
        "ossl_ec_key_pairwise_check",
    )
    return dict(
        linked_symbols={n: image(n) for n in names},
        named_group_cofactors=groups,
        group_method_slots={i: [n, hex(sym[n][0])] for i, n in TABLE.items()},
        joined_caller=caller,
        solvers=["Bitwuzla", "Z3"],
        triton_sha256=sha(triton.__file__),
        native_tool_sha256=reference["native_tool_sha256"],
        native=vectors,
        rejected_semantic_controls=rejected,
    )


def preflight(args):
    expect(__debug__, "normal Python assertion checking required")
    expect(sha(args.elf) == parent.CLIENT, "different client ELF")
    parents = {}
    for name, pin in PINS.items():
        path = PROOF / name / "evidence.json"
        expect(sha(path) == pin, "different predecessor " + name)
        r = json.loads(path.read_bytes())
        expect(r["client_sha256"] == parent.CLIENT, "different parent image")
        for key in ("inputs_sha256", "sources_sha256"):
            for f, h in r.get(key, {}).items():
                expect(sha(ROOT / f) == h, "different predecessor source " + f)
        parents[name] = r
    if args.openssl is None:
        [args.openssl] = list(
            (ROOT / ".tools/cargo/registry/src").glob(
                "*/openssl-src-300.6.1+3.6.3/openssl/crypto"
            )
        )
    ec_key = sha(args.openssl / "ec/ec_key.c")
    expect(
        ec_key == "83e85c07c7913aca4c906efe9a7c3b707bb25ba857ce8d7ab14262cf1f797338",
        "different ec_key.c",
    )
    files = [
        *sorted(HERE.glob("*.py")),
        HERE / "validation.ml",
        HERE / "public.c",
        ROOT / "Cargo.lock",
        ROOT / "tee/nitro/src/verify.rs",
    ]
    files += [
        PROOF / p
        for p in (
            "client-p384-key-copy/check.py",
            "client-p384-key-copy/route.py",
            "client-p384-key-copy/key_machine.py",
            "client-p384-key-copy/key_vectors.py",
            "client-p384-sec1-math/curve.ml",
            "client-p384-sec1-math/replay.py",
            "client-p384-affine/affine.ml",
            "client-p384-order/binding.py",
            "client-p384-order/width.py",
            "client-p384-mont-context/linked_context.py",
            "client-p384-mont-context/binding_context.py",
            "client-p384-point-double/algebra.py",
            "client-p384-equation/kernel.py",
            "client-p384/dispatch.py",
        )
    ]
    meta = dict(
        schema=1,
        client_sha256=parent.CLIENT,
        source_revision=parent.REV,
        parents_sha256={f"proof/{n}/evidence.json": p for n, p in PINS.items()},
        inputs_sha256={str(f.relative_to(ROOT)): sha(f) for f in files},
        openssl_crypto_sources_sha256={"ec/ec_key.c": ec_key},
    )
    return meta, parents


def verify(args):
    meta, parents = preflight(args)
    if args.part == "machine":
        return machine(args, parents)
    if args.part == "mathematics":
        return prove(args)
    if args.part == "metadata":
        return meta
    return {**meta, "machine": machine(args, parents), "mathematics": prove(args)}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("elf", type=Path)
    cli.add_argument(
        "--part", choices=("all", "machine", "mathematics", "metadata"), default="all"
    )
    for n in ("hol", "qemu", "clang", "lld"):
        cli.add_argument("--" + n, type=Path, required=True)
    for n in ("tmpdir", "openssl", "hol-fifo", "hol-shared"):
        cli.add_argument("--" + n, type=Path)
    cli.add_argument("--hol-include", action="append", type=Path, default=[])
    args = cli.parse_args()
    for n in ("elf", "clang", "lld", "qemu"):
        setattr(args, n, getattr(args, n).resolve())
    print(json.dumps(verify(args), sort_keys=True, indent=2))
