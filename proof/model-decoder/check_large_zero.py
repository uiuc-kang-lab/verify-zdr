#!/usr/bin/env python3
"""Check both linked large memset loops used to initialize decoder storage."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from check_decoder import ROOT, bound, source_dimensions, verify as constructor
from large_zero import END, query_set


def solve(solver, queries):
    run = subprocess.run([solver, "-in"], input=queries, text=True, check=True,
                         capture_output=True, timeout=45)
    values = run.stdout.splitlines()
    if any(s not in ("sat", "unsat") for s in values):
        raise ValueError(f"unexpected solver reply: {values}")
    return values


BASE_QUERY = f"""(set-logic QF_LIA)
(declare-const d Int)(declare-const m Int)(declare-const i Int)
(declare-const a Int)(declare-const idreg Int)
(define-fun n () Int (* 64 m))
(assert (and (<= 64 d) (<= 3 m) (< (+ d n) {END}) (<= 0 idreg) (< idreg {END})))
"""


def verify(code, solver):
    results = {}
    pcs = set()
    for label in ("simd","zva"):
        definitions, goals, part = query_set(code, label)
        pcs.update(part)
        capability = 4 if label == "zva" else 7
        witness = f"(push)\n(assert (= idreg {capability}))\n(check-sat)\n(pop)\n"
        queries = "".join(f"(push)\n(assert (not {goal}))\n(check-sat)\n(pop)\n"
                          for goal in goals.values())
        feasible, *answers = solve(solver, BASE_QUERY + definitions + witness + queries)
        if feasible != "sat" or len(answers) != len(goals):
            raise ValueError("missing linked loop obligation")
        results[label] = dict(zip(goals, answers))
    expected = {0, 4, 8, 12, *range(128,260,4)}
    if pcs != expected:
        raise ValueError(f"wrong reachable native instructions: {pcs ^ expected}")
    return results


def product_sizes(solver):
    query = f"""(set-logic QF_LIA)
(declare-const cap Int)
(assert (and (<= 1 cap) (<= cap 2048)))
(assert (not (and (= (* 4 (* 57344 cap)) (* 64 (* 3584 cap)))
                  (<= 3 (* 3584 cap)) (< (* 4 (* 57344 cap)) {END})
                  (= 69632 (* 64 1088)) (<= 3 1088))))
(check-sat)
"""
    return solve(solver, query) == ["unsat"]


def controls(code, solver):
    cases = {
        "wrong-zero-dispatch": (164, 0x540001c0, "zva", "route"),
        "inspect-fill-instead-of-capability": (156, 0x92401025, "zva", "route"),
        "misalign-simd-base": (132, 0x927ae403, "simd", "body-write"),
        "shift-first-store": (136, 0x3d800400, "simd", "header-write"),
        "skip-zva-head-lane": (168, 0x3d800860, "zva", "header-write"),
        "use-16-byte-zva-alignment": (176, 0x927cec63, "zva", "body-and-back-edge"),
        "shorten-zva-count": (184, 0xd1030042, "zva", "body-and-back-edge"),
        "repeat-zva-at-initial-destination": (196, 0xd50b7420, "zva", "body-write"),
        "advance-zva-half-block": (192, 0x91008063, "zva", "body-and-back-edge"),
        "clear-wrong-simd-lanes": (232, 0xad018060, "simd", "body-write"),
        "shorten-simd-back-edge": (240, 0xf1020042, "simd", "body-and-back-edge"),
        "move-tail-store": (252, 0xad3e0080, "simd", "tail"),
    }
    for label, (offset, replacement, route, obligation) in cases.items():
        altered = bytearray(code)
        struct.pack_into("<I", altered, offset, replacement)
        definitions, goals, _ = query_set(altered, route)
        capability = 4 if route == "zva" else 7
        concrete = f"(assert (= m 1088))(assert (= idreg {capability}))(assert (<= 4194304 d 4194367))\n"
        query = f"(assert (not {goals[obligation]}))\n(check-sat)\n"
        if solve(solver, BASE_QUERY + definitions + concrete + query) != ["sat"]:
            raise ValueError(f"missing {route}/{obligation} counterexample for {label}")
    return list(cases)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3")
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        digest, decoder, literal = bound(args.elf, Path(tmp))
        source_dimensions()
        if constructor(decoder, literal, args.solver) != ["sat", "unsat", "unsat"] * 4:
            raise ValueError("native constructor does not supply the specified zero-call arguments")
        code = (Path(tmp) / "memset.bin").read_bytes()
        if code[208:220] != code[248:260]:
            raise ValueError("expected identical ZVA and SIMD final stores")
        results = verify(code, args.solver)
        if any(answer != "unsat" for path in results.values() for answer in path.values()):
            raise ValueError(f"linked large zero proof failed: {results}")
        if not product_sizes(args.solver):
            raise ValueError("model byte counts differ from the proved geometry")
        receipt = dict(elf_sha256=digest, memset_sha256=hashlib.sha256(code).hexdigest(),
                       solver_sha256=hashlib.sha256(args.solver.read_bytes()).hexdigest(),
                       loops=results, constructor_zero_calls_and_sizes_checked=True)
        if args.controls:
            receipt["native_controls"] = controls(code, args.solver)
        print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
