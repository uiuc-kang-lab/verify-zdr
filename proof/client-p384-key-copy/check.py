"""Replay the ordinary public-key point duplication in the pinned ARM64 verifier."""

import argparse
import hashlib
import inspect  # noqa: F401 -- preload stdlib before the ELF tooling adds a local inspect.py.
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for dep in ("client-p384", "client-p384-order"):
    sys.path.append(str(HERE.parent / dep))
from coordinate import coordinate
from dispatch import (
    CLIENT,
    GROUP_METHOD,
    KEY_METHOD,
    REV,
    integration,
    relro,
    selected,
    static_bindings,
)
from equation import equation, verify_path
from key_vectors import run as run_vectors
from route import route
from scalars import routines
from width import Counterexample

NAMES = (
    "EC_KEY_get0_group",
    "EC_KEY_get0_public_key",
    "EC_POINT_new",
    "EC_POINT_dup",
    "EC_POINT_copy",
    "EC_POINT_free",
    "ossl_ec_GFp_simple_point_copy",
    "ossl_ec_GFp_simple_point_init",
    "BN_new",
    "BN_copy",
    "bn_expand2",
    "memcpy",
    "CRYPTO_zalloc",
    "CRYPTO_calloc",
    "EC_KEY_check_key",
    "EC_POINT_mul",
    "EC_KEY_set_public_key",
    "EC_KEY_new",
    "EC_KEY_set_group",
    "ECDSA_do_verify",
    "ossl_ecdsa_verify_sig",
    "ossl_ecdsa_simple_verify_sig",
    "ossl_ec_key_new_method_int",
    "CRYPTO_new_ex_data",
    "EC_GROUP_free",
    "EC_GROUP_dup",
    "ossl_ec_group_new_ex",
    "EC_GROUP_copy",
    "EC_GROUP_get_curve_name",
    "ossl_ec_key_simple_check_key",
    "ossl_ec_key_public_check",
    "ossl_ec_key_public_check_quick",
    "EC_GROUP_get0_cofactor",
    "BN_is_one",
    "BN_CTX_new_ex",
    "BN_CTX_free",
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def load(elf):
    data, _, selected_images = selected(elf)
    static_bindings(data, selected_images)
    reader = integration.native.elf
    rows, _ = reader.machine.symbols(data)
    selected_symbols = {r["symbol"]: r for r in rows}
    images = dict(selected_images)
    for name in NAMES:
        r = selected_symbols[name]
        images[name] = (r["address"], reader._linked_data(data, r["address"], r["size"], 5))
    for label, pc in [("rust_check", 0x38F2B8), ("rust_bn", None), ("rust_sig", None)]:
        # Resolve the two constructors from the actual BLs rather than symbol order.
        if label in ("rust_bn", "rust_sig"):
            call = {"rust_bn": 0x38F6A4, "rust_sig": 0x38F720}[label]
            w = int.from_bytes(reader._linked_data(data, call, 4, 5), "little")
            if w >> 26 != 0x25:
                raise ValueError("expected linked signature input constructor call")
            offset = (w & 0x3FFFFFF) - (0x4000000 if w & 0x2000000 else 0)
            pc = call + 4 * offset
        (r,) = [r for r in rows if r["address"] == pc and r["size"]]
        expected = {
            "rust_check": "9check_key",
            "rust_bn": "10from_slice",
            "rust_sig": "23from_private_components",
        }[label]
        if expected not in r["symbol"]:
            raise ValueError("different Rust constructor or validation path")
        images[label] = (pc, reader._linked_data(data, pc, r["size"], 5))
    key = relro(data, KEY_METHOD, 120)
    group = relro(data, GROUP_METHOD, 400)
    tables = [(KEY_METHOD, key), (GROUP_METHOD, group)]
    for table, off, expected in [
        (key, 16, 0),
        (key, 40, 0),
        (key, 56, 0),
        (group, 336, images["ossl_ec_key_simple_check_key"][0]),
        (group, 80, images["ossl_ec_GFp_simple_point_init"][0]),
        (group, 104, images["ossl_ec_GFp_simple_point_copy"][0]),
    ]:
        if int.from_bytes(table[off : off + 8], "little") != expected:
            raise ValueError("different ordinary point methods")
    code = {pc + i: buf[i : i + 4] for pc, buf in images.values() for i in range(0, len(buf), 4)}
    return images, code, tables


PARENTS = {
    "proof/client-p384/evidence.json": "5e80a11baabbb056bf52e6f70b2847af2efee412ff97b9c0c387655a2b86228b",
    "proof/client-p384/scalar-evidence.json": "5e0fc4f40c387180b7e57ac7c50372a0fcb6af558dc4be9a319ca5df1f6dc998",
    "proof/client-p384-order/evidence.json": "155e81afa8796e3cc5410f3ca2d7dd6985ec4d0ba5eb7dce312ca79b80a67882",
    "proof/client-p384-import/evidence.json": "3dae8fc081ab686233e295532df5b682a4a5246256472926ee568cb638c7733c",
}


def negative_controls(code, symbols, tables):
    # Patches are applied to in-memory instructions after exact ELF selection.
    controls = [
        ("publish_null", 0x3C580C, 0xF9001260, 0xF900127F, "route"),
        ("copy_y_from_x", 0x3D3418, 0xF9400E81, 0xF9400A81, "route"),
        ("discard_unit_z", 0x3D3440, 0xB9002A68, 0xB9002A7F, "route"),
        ("short_allocate_point", 0x3C66E8, 0x52800600, 0x52800300, "route"),
        ("read_group_as_public_key", 0x3C59FC, 0xF9401000, 0xF9400C00, "route"),
        ("copy_only_one_word", 0x3A6804, 0xD37DF2A2, 0xD2800102, "coordinate"),
        ("drop_logical_width", 0x3A6814, 0xB9000A68, 0xB9000A7F, "coordinate"),
        ("underreserve_digits", 0x3A6580, 0x52800101, 0x52800081, "coordinate"),
    ]
    rejected = {}
    for name, pc, original, changed, track in controls:
        if int.from_bytes(code[pc], "little") != original:
            raise ValueError("different mutation anchor " + name)
        mutated = code | {pc: changed.to_bytes(4, "little")}
        try:
            if track == "route":
                route(mutated, symbols, tables)
            else:
                coordinate(mutated, symbols, 6)
        except Counterexample as exc:
            expected = (
                "unexpected callee or error path 0x3e9cec"
                if name == "publish_null"
                else "native postcondition has a counterexample"
            )
            if str(exc) != expected:
                raise ValueError("different semantic rejection for " + name) from exc
            rejected[name] = {"pc": hex(pc), "rejection": str(exc)}
        else:
            raise ValueError("surviving mutation " + name)
    return rejected


def main(args):
    for path, expect in PARENTS.items():
        if digest((ROOT / path).read_bytes()) != expect:
            raise ValueError("different predecessor " + path)
    symbols, code, tables = load(args.elf)
    widths = {i: coordinate(code, symbols, i) for i in range(7)}
    positive = route(code, symbols, tables)
    arithmetic = routines(args.elf.read_bytes())
    paths = equation(arithmetic)
    accepted, calls, compare = verify_path(arithmetic)
    if accepted != 1 or calls.count("EC_POINT_mul") != 1:
        raise ValueError("different successful callback")
    negative = negative_controls(code, symbols, tables)
    runtime = run_vectors(args.elf, args)
    sources = [
        *HERE.glob("*.py"),
        HERE / "public.c",
        HERE.parent / "client-p384/fixture.S",
        HERE.parent / "client-p384/dispatch.py",
        HERE.parent / "client-p384/scalars.py",
        HERE.parent / "client-p384/equation.py",
        HERE.parent / "client-p384-order/binding.py",
        HERE.parent / "client-p384-order/width.py",
        ROOT / "experiments/static-sha256/check_primitive_vectors.py",
    ]
    used = {*NAMES, "nitro", "rust_key", "rust_verify", "rust_check", "rust_bn", "rust_sig"}
    return {
        "schema": 1,
        "client_sha256": CLIENT,
        "client_source_revision": REV,
        "parents_sha256": PARENTS,
        "sources_sha256": {str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in sources},
        "functions": {
            name: {
                "pc": hex(symbols[name][0]),
                "bytes": len(symbols[name][1]),
                "sha256": digest(symbols[name][1]),
            }
            for name in used
        },
        "method_images": {hex(pc): digest(raw) for pc, raw in tables},
        "coordinate_widths": widths,
        "caller_route": positive,
        "positive_solvers": ["Bitwuzla", "Z3"],
        "callback_replayed_paths": paths,
        "callback_comparison": compare,
        "public_runs": runtime,
        "rejected_controls": negative,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    for tool in ("clang", "lld", "qemu"):
        parser.add_argument("--" + tool, type=Path, required=True)
    parser.add_argument("--tmpdir", type=Path)
    print(json.dumps(main(parser.parse_args()), sort_keys=True, indent=2))
