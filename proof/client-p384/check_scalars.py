#!/usr/bin/env python3
"""Replay the frozen client's native P-384 scalar gate and ECDSA call schedule."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct

# Load the fixture's normal host cryptography dependency before the repository's
# native-proof modules extend the module search path for their existing tools.
from scalar_vectors import run as vectors
from dispatch import CLIENT, HERE, N, ROOT, REV, selected, static_bindings
from equation import equation
from scalars import comparison, range_query, routines


def change(images, name, pc, op):
    start, code = images[name]
    result = bytearray(code)
    struct.pack_into("<I",result,pc-start,op)
    return {**images,name:(start,result)}


def controls(solver, images):
    compare = "BN_ucmp"
    body = "ossl_ecdsa_simple_verify_sig"
    solver_cases = {
        "reverse-limb-subtraction": (comparison, compare, 0x3a7024, 0xcb0b018d),
        "corrupt-constant-time-limb-mask": (comparison, compare, 0x3a7038, 0xca0c01ad),
        "omit-s-zero-check": (range_query, body, 0x3cba18, 0xf9400280),
        "check-r-sign-twice": (range_query, body, 0x3cba24, 0xf9400280),
        "reverse-r-order-branch": (range_query, body, 0x3cba14, 0x37f80160),
        "reverse-s-order-branch": (range_query, body, 0x3cba3c, 0x36f80b40),
    }
    for checker,name,pc,op in solver_cases.values():
        checker(solver,change(images,name,pc,op),"sat")
    wrong_schedules = {
        "discard-group-order-before-gate": (0x3cb9ec,0xaa0003fa,"wrong scalar gate inputs"),
        "digest-replaced-by-inverse": (0x3cbc28,0xaa1a03e1,"different ECDSA equation"),
        "use-s-in-second-product": (0x3cbc40,0xf9400681,"different ECDSA equation"),
        "use-wrong-generator-scalar": (0x3cbc74,0xaa1a03e2,"different ECDSA equation"),
        "compare-with-s": (0x3cbcc0,0xf9400681,"different ECDSA equation"),
        "drop-digest-length": (0x3cbbe8,0x2a1f03e1,"wrong digest operand or truncation"),
        "invert-final-equality": (0x3cbcd0,0x1a9f07f4,"incorrect final comparison return"),
        "accept-invalid-scalar": (0x3cba6c,0x52800034,"bad scalar reached arithmetic or wrong return"),
        "report-helper-error-as-invalid": (0x3cbb80,0x2a1f03f4,"wrong operational error return"),
        "lose-saved-return-address": (0x3cbabc,0xa94173fd,"original stack or callee-saved register lost"),
    }
    for label,(pc,op,reason) in wrong_schedules.items():
        try:
            equation(change(images, body, pc, op))
        except ValueError as error:
            if reason not in str(error):
                raise
        else:
            raise ValueError("corrupted schedule accepted: "+label)
    return list(solver_cases), list(wrong_schedules)


def verify(args):
    data, _, dispatch = selected(args.elf)
    static_bindings(data, dispatch)
    source = (ROOT/"tee/boundary/src/p384_signature.rs").read_text()
    [order] = re.findall(r"pub open spec fn group_order\(\) -> int \{ (\d+)int \}", source)
    if int(order) != N:
        raise ValueError("source scalar order differs from linked P-384 domain")
    images = routines(data)
    results = {
        "source_revision": REV, "client_sha256": CLIENT,
        "comparison_queries_unsat": comparison(args.solver, images),
        "range_queries_unsat": range_query(args.solver, images),
        "symbolic_callback_paths": equation(images),
    }
    if args.controls:
        sat, rejected = controls(args.solver, images)
        results.update(solver_counterexamples=sat, wrong_call_schedules_rejected=rejected)
    if args.vectors:
        results["qemu_cases_with_path_checks"] = vectors(args.elf,args.clang,args.lld,args.qemu)
    results["solver_sha256"] = hashlib.sha256(args.solver.read_bytes()).hexdigest()
    files = [HERE/f for f in ("dispatch.py","vectors.py","fixture.S","scalars.py","equation.py",
                               "scalar_vectors.py","scalar_fixture.c","check_scalars.py")]
    files += [ROOT / name for name in (
        "proof/client-entropy/check_rng.py", "proof/client-entropy/transition.py",
        "experiments/arm64-client/profiles.json", "experiments/static-sha256/check_integration.py",
        "experiments/static-sha256/check_primitive_vectors.py", "tee/boundary/src/p384_signature.rs",
        "tee/nitro/aws-root.der", "tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin",
    )]
    results["inputs"] = {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest() for path in files}
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf",type=Path)
    p.add_argument("--solver",type=Path,default=ROOT/".tools/verus/verus-x86-linux/z3")
    p.add_argument("--controls",action="store_true")
    p.add_argument("--vectors",action="store_true")
    p.add_argument("--clang",default="clang")
    p.add_argument("--lld",default="ld.lld")
    p.add_argument("--qemu",default="qemu-aarch64")
    args = p.parse_args()
    print(json.dumps(verify(args),indent=2))
