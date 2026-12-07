#!/usr/bin/env python3
"""Check the first attention probability for every binary32 score in the two service ELFs."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
import tempfile

from check_decoder import HERE, IMAGES, ROOT, integration
from check_large_zero import solve
from softmax_scalar import (
    DELTA,
    END,
    ENTRY,
    NAN_DELTA,
    QNAN,
    START,
    STORE,
    at,
    coefficients,
    exponential,
    op,
    prefix,
    require,
)

ONE = 0x3F800000


def normalization(code, numerator, dn):
    # This is the position-zero path. X8 points at the score and X9 is one.
    # FADD accumulates the one numerator starting from +0; STR writes that
    # numerator. The length-one branch selects the scalar tail, which reloads
    # the same word, divides by S0 and writes back at the same address.
    blocks = [
        (STORE, [0x1E232800, 0xF1000529, 0xBC004503, 0x54000900]),
        (0xB3B1E8, [0xF100221F, 0x54000062, 0xAA1F03E9, 0x1400000F]),
        (
            0xB3B230,
            [
                0xF9400FEA,
                0x8B0908A8,
                0xCB090149,
                0xBD400101,
                0xF1000529,
                0x1E201821,
                0xBC004501,
                0x54FFFF81,
            ],
        ),
    ]
    for start, expected in blocks:
        require(
            [at(code, start + i * 4) for i in range(len(expected))] == expected,
            "wrong scalar accumulation or division",
        )
    total = op("add", 0, numerator, dn)
    return op("div", numerator, total, dn)


def evaluate(code):
    constants, slots = coefficients(code)
    prefix(code)
    rows = {}
    for name, delta, expected in [("finite", 0, ONE), ("infinite_or_nan", NAN_DELTA, QNAN)]:
        for dn in (False, True):
            numerator, path = exponential(code, constants, slots, delta, dn)
            actual = normalization(code, numerator, dn)
            require(numerator == expected and actual == expected, "wrong probability for " + name)
            rows[f"{name}_DN_{int(dn)}"] = dict(
                numerator=hex(numerator), output=hex(actual), exponential_instructions=len(path)
            )
    return rows


def controls(code):
    cases = [
        ("maximum selects wrong operand", 0xB3B094, 0x1E214C21, "wrong maximum"),
        ("reverse subtraction", 0xB3B0D0, 0x1E223822, "wrong score reload"),
        ("NaN becomes infinity", 0xB3B0B4, 0x52AFF00A, "wrong probability"),
        ("wrong range coefficient", 0xB3AE80, 0x72A7F72C, "wrong exponential coefficients"),
        ("lose final one in polynomial", 0xB3B194, 0x1E222842, "wrong probability"),
        ("misroute integer exponent zero", 0xB3B198, 0x540000AC, "wrong probability"),
        ("divide wrong lanes", 0xB3B244, 0x1E211801, "wrong scalar accumulation"),
        ("skip final score write", 0xB3B248, 0xD503201F, "wrong scalar accumulation"),
    ]
    for name, pc, replacement, expected in cases:
        changed = bytearray(code)
        struct.pack_into("<I", changed, pc - ENTRY, replacement)
        try:
            evaluate(changed)
        except ValueError as e:
            require(expected in str(e), f"{name} unexpected rejection: {e}")
        else:
            raise ValueError(f"accepted control {name}")
    return [c[0] for c in cases]


def run(elf, solver, negative):
    digest = sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unknown service image")
    layout = json.loads((HERE / "attention-layout.json").read_text())
    with tempfile.TemporaryDirectory() as tmp:
        integration.bind_code(elf, Path(tmp), digest, layout)
        code = (Path(tmp) / "attention.bin").read_bytes()
    query = (HERE / "softmax_first.smt2").read_text()
    replies = solve(solver, query)
    require(replies == ["sat", "unsat", "sat", "unsat"], "incomplete binary32 partition")
    # A wrong output premise must admit a finite signed-zero counterexample.
    wrong = query.replace("(= delta (_ +zero 8 24))", "(= delta (_ -zero 8 24))")
    if negative:
        require(
            solve(solver, wrong) == ["sat", "sat", "sat", "unsat"],
            "signed-zero control did not distinguish +0 and -0",
        )
    rows = evaluate(code)
    return dict(
        elf_sha256=digest,
        attention_sha256=sha256(code).hexdigest(),
        interval=[hex(START), hex(END)],
        first_score_partition=replies,
        all_raw_binary32=True,
        outcomes=rows,
        controls=controls(code) + ["wrong sign of finite zero difference"] if negative else [],
        position=0,
        whole_attention=False,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3")
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver, a.controls), indent=2))
