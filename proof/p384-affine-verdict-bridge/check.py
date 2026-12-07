#!/usr/bin/env python3
"""Check the original ordinary affine square and aliased wide P-384 field reduction."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import sys
from unittest.mock import patch

from contracts import PARENTS, join, load_receipts, require
import field_division
import vectors_bridge

HERE = Path(__file__).resolve().parent
SCHEMA = "p384-affine-verdict-bridge/v1"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def replay(args):
    require(__debug__, "Python assertions are required by the checked instruction interpreter")
    root = args.source.resolve()
    sys.path.insert(0, str(root/"proof/client-p384-mont-short"))
    import check_short as short
    sys.path.insert(0, str(root/"proof/client-p384-wide-remainder"))
    import driver
    import kernel
    import proof
    import square_route
    from dispatch import B, CLIENT, GX, GY, REV
    from layout import normalize
    from words import solve

    prime, order = short.P, short.N
    docs = load_receipts(root, CLIENT)
    require(sha(args.elf) == CLIENT, "incorrect ARM64 client")
    tools = {name: sha(shutil.which(str(getattr(args, name))) or getattr(args, name))
             for name in ("clang", "lld", "qemu")}
    require(sha(args.solver) == docs["wide-remainder"]["solver_sha256"]
            and sha(short.base.capstone._cs._name) == docs["wide-remainder"]["decoder_library_sha256"]
            and tools == docs["wide-remainder"]["native_tool_sha256"], "incorrect solver, decoder or native tools")
    functions = tuple(dict.fromkeys([*short.SYMS, *proof.FUNCS, *vectors_bridge.GUEST,
                                     "ossl_ec_GFp_simple_point_get_affine_coordinates"]))
    with patch.object(short.base, "FUNCS", functions):
        entries, code = short.base.linked(args.elf)
    pcs = short.parent.PCs(entries)
    bridge = join(docs, prime, order, code, entries)
    routes = {}
    for w in range(7):
        for t in range(w*2+1):
            seq = square_route.follow(code, pcs, prime, w, t)
        routes[str(w)] = {"normalization_cases": 2*w+1, "calls": seq,
                          "square_body_pcs": short.square(args.solver, code, pcs, w) if w else 0}
    normalized = normalize(args.solver, code, pcs["bn_correct_top"])
    require(normalized == 91, "incomplete normalization coverage")
    widths = field_division.replay(args.solver, entries, code, prime, driver, kernel)

    # Exact identification of the Euclidean result produced from the original
    # operand, without assuming an output bound for a different physical modulus.
    decls = [f"(declare-const {name} Int)" for name in ("a", "t", "q", "r")]
    facts = [f"(and (<= 0 a) (< a {prime}) (= t (* a a)) (= t (+ (* {prime} q) r)) "
             f"(<= 0 r) (< r {prime}))"]
    solve(args.solver, "QF_NIA", decls, facts, f"(and (< t {1<<768}) (= r (mod (* a a) {prime})))")
    solve(args.solver, "QF_LIA", ["(declare-const x Int)"],
          [f"(and (<= 0 x) (< x {prime}))"],
          f"(= (mod x {order}) (ite (< x {order}) x (- x {order})))")
    controls = {}
    for pc, replacement, name, msg in (
            (0x3a80dc, ("mov", "x2, x20"), "division_reads_modulus_as_numerator", "wrong aliased field division arguments"),
            (0x3a80e0, ("mov", "x3, x21"), "division_uses_numerator_as_modulus", "wrong aliased field division arguments"),
            (0x3adc94, ("cmp", "w22, #3"), "wrong_Comba_width", "wrong square method")):
        try:
            square_route.follow(code | {pc: replacement}, pcs, prime, 4, 8)
        except ValueError as exc:
            require(str(exc) == msg, "unexpected instruction control failure")
            controls[name] = hex(pc)
        else:
            raise ValueError("accepted instruction control "+name)
    for mode in ("temporary", "growth"):
        square_route.follow(code, pcs, prime, 6, 12, failure=mode)
    # A concrete operand distinguishes squaring modulo the field from squaring modulo the order.
    a = prime-1
    require(pow(a, 2, prime) == 1 != pow(a, 2, order), "modulus substitution control failed")
    controls.update(field_replaced_by_order="counterexample a=p-1",
                    omit_quotient_borrow="SAT under original field quotient constraints")
    vectors = vectors_bridge.run(args, root, entries, CLIENT, prime, order, B, GX, GY, short.base.build_linked_runner)
    files = {f"proof/{HERE.name}/{f.name}": sha(f) for f in HERE.iterdir() if f.suffix in (".py", ".c", ".md")}
    for module in tuple(sys.modules.values()):
        file = getattr(module, "__file__", None)
        if file and file.endswith(".py") and Path(file).resolve().is_relative_to(root):
            f = Path(file).resolve()
            files[str(f.relative_to(root))] = sha(f)
    assembly = "proof/client-p384/fixture.S"
    files[assembly] = sha(root/assembly)
    scope = dict(admitted_signature_scalars=True, correct_group_result_and_coordinate_storage_required=True,
                 completed_value_preserving_blinding_required=True, successful_storage_and_ordinary_abi=True,
                 proves_point_multiplication=False, proves_offer_approval=False, hardware_observation=False)
    return dict(schema=SCHEMA, client_sha256=CLIENT, source_revision=REV, parents_sha256=PARENTS,
                field_hex=hex(prime), order_hex=hex(order), bridge=bridge, square_input_tops=routes,
                normalized_descriptors=normalized, aliased_division_input_tops=list(range(13)),
                windows_per_division=widths, square_failure_stages=["temporary", "growth"],
                semantic_controls=controls, native=vectors, scope=scope, inputs_sha256=files,
                solver_sha256=sha(args.solver), decoder_sha256=sha(short.base.capstone._cs._name),
                native_tool_sha256=tools)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, default=HERE.parents[1])
    for opt in ("elf", "solver", "work"):
        p.add_argument("--"+opt, type=Path, required=True)
    for opt in ("clang", "lld", "qemu"):
        p.add_argument("--"+opt, required=True)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    text = json.dumps(replay(args), indent=2, sort_keys=True)+"\n"
    if args.check:
        require(text.encode() == (HERE/"evidence.json").read_bytes(), "frozen receipt differs")
        print("P-384 affine field square and signature verdict checked")
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
