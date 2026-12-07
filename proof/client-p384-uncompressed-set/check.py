#!/usr/bin/env python3
"""Check the native affine-coordinate setter on the ordinary uncompressed P-384 path."""

import argparse
import json
from pathlib import Path
import struct
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [
    str(HERE.parent / name)
    for name in (
        "client-p384-mont-encode",
        "client-p384-point-blind",
        "client-p384-mont-context",
    )
]
from check_encode import base, PCs, CLIENT
from dispatch import GROUP_METHOD, P, relro, integration
from layout import initialize, require
from words import EXIT
import scalars
import triton
import geometry
import physical
import public_replay
import reduction
import setter

PINS = {
    "client-p384/scalar-evidence.json": "5e0fc4f40c387180b7e57ac7c50372a0fcb6af558dc4be9a319ca5df1f6dc998",
    "client-p384-remainder/evidence.json": "8d860770380acaae403a68550b21ce8e8ca3bada400b17743ece44a878f3f4f5",
    "client-p384-mont-context/evidence.json": "1187a0d2e075fc4c37a4db40f4e008284625ffbc6c0afee11e246ea314f48fd5",
    "client-p384-mont-encode/evidence.json": "718e504c2013516498acbfb713b5283ab6bc61ed04cb75936824707c386c294f",
    "client-p384-mont-decode/evidence.json": "5be84afd0f56e5353c58c569e42238784ce991792289870c9907b102062eac57",
    "client-p384-mont-short/evidence.json": "ca542d62e29796e865a7e12801dc7bea69a54bc5147835d219c2b7b6a3577a09",
    "client-p384-mont-product/evidence.json": "d429f2a9ee1c44358ceb8289d22fceab5e8947ab767f852f69a14e79f4916d6e",
    "client-p384-field-add/evidence.json": "af9ab7a55642882a393cfdfc10d737dec0f1ac6c9deb4f29e373cdfbd8044912",
    "client-p384-point-blind/evidence.json": "3b2b1f8d1536f78efcd6eb7ed195632f9b0eeaeccdbb2f241afa2ee809a7ad02",
}
SOURCE = {
    "ec/ec_lib.c": "a30a0ec04a9789d1a5a6059362923c21407c963c81dbfa6fa1db57e3926603ff",
    "ec/ecp_oct.c": "8b16b5e369d4dadd4b884f667825f56593857da83b852d2327f51b5f7370f38c",
    "ec/ecp_smpl.c": "3838b36e04cc6e3c9215ccda751e504ef51171d809d4987841869865d9b65150",
    "ec/ecp_mont.c": "0c3a39e076989d460913ad5e5a5e41c038bc114c17eb8098f3484401f302f451",
    "bn/bn_mod.c": "c1bea100c5ce0d09fd04cdb62d906e65382112dd8fa7bcc5d4834b6ae98c1cfe",
}


def controls(code, pcs, constants):
    changes = [
        (
            "reuse input X when storing Y",
            0x3D5C2C,
            ("mov", "x1, x24"),
            ("mov", "x1, x25"),
        ),
        (
            "use group coefficient as encoded one",
            0x3CCB0C,
            ("ldr", "x8, [x0, #0x80]"),
            ("ldr", "x8, [x0, #0x60]"),
        ),
        (
            "drop unit Z flag",
            0x3D5CDC,
            ("str", "w23, [x20, #0x28]"),
            ("str", "wzr, [x20, #0x28]"),
        ),
        (
            "use coefficient a for the second addition",
            0x3D429C,
            ("ldr", "x2, [x21, #0x68]"),
            ("ldr", "x2, [x21, #0x60]"),
        ),
        (
            "compare Y square with itself",
            0x3D42D0,
            ("mov", "x1, x24"),
            ("mov", "x1, x25"),
        ),
        (
            "reverse curve comparison",
            0x3D42DC,
            ("cset", "w21, eq"),
            ("cset", "w21, ne"),
        ),
    ]
    failures = {}
    for label, pc, before, after in changes:
        require(code[pc] == before, "unexpected control instruction")
        try:
            setter.run({**code, pc: after}, pcs, constants, 0)
        except (ValueError, KeyError) as error:
            failures[label] = str(error)
        else:
            raise ValueError("semantic control survived " + label)
    return failures


def verify(args):
    require(__debug__, "normal Python assertion checking required")
    parents = {}
    for name, sha in PINS.items():
        p = HERE.parent / name
        base.checked(p, sha)
        row = json.loads(p.read_bytes())
        require(row["client_sha256"] == CLIENT, "different selected client")
        parents[p.parent.name] = row
    if args.openssl is None:
        [args.openssl] = list(
            (ROOT / ".tools/cargo/registry/src").glob(
                "*/openssl-src-300.6.1+3.6.3/openssl/crypto"
            )
        )
    for name, sha in SOURCE.items():
        base.checked(args.openssl / name, sha)
    reference = parents["client-p384-mont-short"]
    base.checked(args.elf, CLIENT)
    base.checked(args.solver, reference["solver_sha256"])
    base.checked(Path(base.capstone._cs._name), reference["decoder_library_sha256"])
    require(base.capstone.__version__ == "5.0.6", "different instruction decoder")
    base.checked(
        Path(triton.__file__), parents["client-p384-mont-context"]["triton_sha256"]
    )
    for t in ("qemu", "clang", "lld"):
        base.checked(getattr(args, t), reference["native_tool_sha256"][t])
    symbols = tuple(
        dict.fromkeys([*setter.NAMES, *public_replay.NAMES, *reduction.remainder.FUNCS])
    )
    with patch.object(base, "FUNCS", symbols):
        entries, code = base.linked(args.elf)
    pcs = PCs(entries)
    image = args.elf.read_bytes()

    def info(n):
        return [entries[n][k] for k in ("pc", "bytes", "sha256")]

    for name, owner in [
        ("BN_to_montgomery", "mont-encode"),
        ("BN_mod_mul_montgomery", "mont-short"),
        ("BN_copy", "mont-decode"),
        ("BN_mod_add_quick", "field-add"),
    ]:
        require(
            info(name) == parents["client-p384-" + owner]["linked_symbols"][name],
            "different arithmetic cut",
        )
    for n in reduction.remainder.FUNCS:
        require(
            info(n) == parents["client-p384-remainder"]["linked_symbol_bytes"][n],
            "different reducer helper",
        )
    require(
        {"BLIND_DECODE_MONT_PRODUCT", "BLIND_DECODE_MONT_ENCODE"}.issubset(
            parents["client-p384-point-blind"]["hol"]["closed"]
        ),
        "missing Montgomery field decoding laws",
    )
    inverse = int(
        parents["client-p384-mont-product"]["parameters"]["field"]["radix_inverse"], 16
    )
    require((1 << 384) * inverse % P == 1, "field radix is not invertible")
    shapes = physical.inspect(args.elf)
    slots = {
        offset: int.from_bytes(relro(image, GROUP_METHOD + offset, 8), "little")
        for offset in setter.SLOTS
    }
    require(
        all(pcs[name] == slots[off] for off, name in setter.SLOTS.items()),
        "incorrect linked group dispatch",
    )
    require(
        int.from_bytes(relro(image, GROUP_METHOD + 4, 4), "little") == 406,
        "field type differs",
    )
    m = setter.Run(code)
    initialize(m)
    m.run(pcs["BN_value_one"], EXIT)
    ordinary_one = m.addr(m.read("x0"))
    one_data, top, cap, neg, flags = struct.unpack(
        "<Qiiii", relro(image, ordinary_one, 24)
    )
    require(
        (top, cap, neg, flags) == (1, 1, 0, 2)
        and integration.native.elf._linked_data(image, one_data, 8, 4)
        == (1).to_bytes(8, "little"),
        "incorrect ordinary static one",
    )
    constants = {"slots": slots, "one": ordinary_one, "one_data": one_data}
    field_reduction = reduction.prove(args.solver, code, entries, P)
    symbol = "BN_ucmp"
    rec = entries[symbol]
    comparisons = scalars.comparison(
        args.solver,
        {
            symbol: (
                pcs[symbol],
                integration.native.elf._linked_data(
                    image, pcs[symbol], rec["bytes"], 5
                ),
            )
        },
    )
    traces = {cmp: setter.run(code, pcs, constants, cmp) for cmp in range(-6, 7)}
    require(
        all(
            t["steps"] == traces[0]["steps"] and t["compare"] == traces[0]["compare"]
            for t in traces.values()
        ),
        "comparison category changed the arithmetic",
    )
    failures = controls(code, pcs, constants)
    closed = geometry.prove(args, traces[0])
    native = public_replay.replay(args, ROOT, entries, base.build_linked_runner, CLIENT)
    files = [
        *sorted(HERE.glob("*.py")),
        HERE / "public.c",
        HERE / "oncurve.ml",
        ROOT / "Cargo.lock",
        ROOT / "tee/nitro/aws-root.der",
        ROOT / "tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin",
        ROOT / "experiments/static-sha256/check_primitive_vectors.py",
    ]
    files += [
        HERE.parent / p
        for p in (
            "client-p384/fixture.S",
            "client-p384/vectors.py",
            "client-p384/dispatch.py",
            "client-p384/scalars.py",
            "client-p384-remainder/proof.py",
            "client-p384-remainder/machine.py",
            "client-p384-point-blind/trace.py",
            "client-p384-products/check_products.py",
            "client-p384-products/layout.py",
            "client-p384-products/words.py",
            "client-p384-mont-encode/check_encode.py",
            "client-p384-mont-encode/encode.py",
            "client-p384-point-double/algebra.py",
            "client-p384-mont-context/linked_context.py",
            "client-p384-mont-context/binding_context.py",
        )
    ]
    return dict(
        schema=1,
        client_sha256=CLIENT,
        source_revision=reference["source_revision"],
        parents_sha256={"proof/" + k: v for k, v in PINS.items()},
        inputs_sha256={str(f.relative_to(ROOT)): base.sha(f) for f in files},
        openssl_crypto_sources_sha256=SOURCE,
        native_tool_sha256=reference["native_tool_sha256"],
        decoder_library_sha256=reference["decoder_library_sha256"],
        solver_sha256=reference["solver_sha256"],
        triton_sha256=base.sha(Path(triton.__file__)),
        linked_symbols={n: info(n) for n in setter.NAMES},
        octet_caller="0x3d112c",
        setter_entry=hex(pcs[setter.SET]),
        native_group_shapes=shapes,
        method_slots={k: [n, hex(slots[k])] for k, n in setter.SLOTS.items()},
        static_one={
            "bn": hex(ordinary_one),
            "word_pointer": hex(one_data),
            "word": 1,
            "top": top,
            "sign": neg,
        },
        field_reduction=field_reduction,
        normalized_comparison_queries=comparisons,
        curve_comparison_return={k: t["status"] for k, t in traces.items()},
        decoded_program=traces[0],
        hol=closed,
        native=native,
        rejected_semantic_controls=failures,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    for k in ("hol", "qemu", "clang", "lld"):
        p.add_argument("--" + k, type=Path, required=True)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    for k in ("tmpdir", "openssl", "hol-fifo", "hol-shared"):
        p.add_argument("--" + k, type=Path)
    p.add_argument("--hol-include", action="append", default=[], type=Path)
    a = p.parse_args()
    for k in ("elf", "qemu", "clang", "lld"):
        setattr(a, k, getattr(a, k).resolve())
    print(json.dumps(verify(a), sort_keys=True, indent=2))
