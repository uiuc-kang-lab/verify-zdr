#!/usr/bin/env python3
"""Check all compiled attention softmax outputs and compose them with the linked return."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from check_attention_scores import run as attention
from check_decoder import HERE, IMAGES, ROOT, integration
from check_large_zero import solve
from softmax_exp_value import block, exp_integer_goals, reduction, scaling
from softmax_scalar import ENTRY, at, prefix, require


SOURCE_DIGESTS = {
    "src/native_float.rs": "8a45fddd8e7299ec3c8dd381894c62ae6f58aaae055788c054c64dae5ece5228",
    "src/attention_kernels.rs": "2eb7eccd6b4e22650f5149cdca0ef582bcfe713d1d0a665749223dfd315ec50a",
    "src/decoder_attention.rs": "3a62bc73fbc6d1466f556ff71828acd1d8b459d3c57d68b45c18096874a369f0",
}


def numerical_blocks(code):
    prefix(code)
    reduction(code)
    scaling(code)
    # Mirror the scalar source recurrence: previous maximum, numerator, sum, quotient.
    # The imported frame proof supplies actual iterations, memory addresses and termination.
    block(code, 0xB3B0BC, [0x1E232800, 0xF1000529, 0xBC004503, 0x54000900], "numerator accumulator")
    block(code, 0xB3B1F8, [0x4E040401], "denominator broadcast")
    block(
        code,
        0xB3B204,
        [0xAD7F8D02, 0xF1002129, 0x6E21FC42, 0x6E21FC63, 0xAD3F8D02],
        "eight probability lanes",
    )
    block(
        code, 0xB3B23C, [0xBD400101, 0xF1000529, 0x1E201821, 0xBC004501], "scalar probability lane"
    )


def mutations(code):
    import struct

    cases = [
        ("sign of range-reduction half", 0xB3B118, 0x6E651C43, "sign"),
        ("scaled input register", 0xB3B114, 0x1E220844, "exponent argument"),
        ("upper clamp includes a different integer", 0xB3B130, 0x710205BF, "conversion and clamp"),
        (
            "low remainder coefficient reads the other lane",
            0xB3B144,
            0x1E2B0863,
            "remainder differs",
        ),
        ("wrong intermediate polynomial coefficient", 0xB3B16C, 0x1E2A2863, "Horner"),
        ("unscaled high result", 0xB3B1A4, 0x1E232843, "high exponent scaling"),
        ("wrong tiny power bit", 0xB3B1B8, 0x52AFD02A, "small exponent branch"),
        ("different NaN predicate", 0xB3B0E0, 0x54FFFEA2, "exponential classification"),
        (
            "denominator omits previous accumulated value",
            0xB3B0BC,
            0x1E232860,
            "numerator accumulator",
        ),
        ("use a different SIMD denominator", 0xB3B210, 0x6E22FC63, "eight probability lanes"),
        ("reversed scalar quotient", 0xB3B244, 0x1E211801, "scalar probability lane"),
    ]
    for name, pc, replacement, reason in cases:
        altered = bytearray(code)
        require(at(altered, pc) != replacement, "vacuous instruction change")
        struct.pack_into("<I", altered, pc - ENTRY, replacement)
        try:
            numerical_blocks(altered)
        except ValueError as e:
            require(reason in str(e), f"{name}: unexpected rejection: {e}")
        else:
            raise ValueError(f"accepted control {name}")
    return [row[0] for row in cases]


def strict_folds(verus, tmp):
    proc = subprocess.run(
        [verus, "--crate-type", "lib", "--no-cheating", str(HERE / "softmax_folds.rs")],
        cwd=tmp,
        capture_output=True,
        text=True,
        timeout=120,
    )
    require(
        proc.returncode == 0 and "verification results:: 7 verified, 0 errors" in proc.stdout,
        "softmax folding proof failed: " + proc.stdout + proc.stderr,
    )


def run(elf, solver, verus, negative):
    for relative, expected in SOURCE_DIGESTS.items():
        require(
            sha256((ROOT / relative).read_bytes()).hexdigest() == expected,
            f"production source differs from the checked exponential and attention equations: {relative}",
        )
    digest = sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unrecognized service executable")
    parent = attention(elf, solver, False)
    checks = parent["machine_queries"]
    require(
        checks["callee_entry"]["softmax_constants"] == "unsat"
        and len(checks["softmax_frame"]) == 15
        and set(checks["softmax_frame"].values()) == {"unsat"},
        "missing caller constants or loop frames",
    )
    layout = json.loads((HERE / "attention-layout.json").read_text())
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        integration.bind_code(elf, tmp, digest, layout)
        code = (tmp / "attention.bin").read_bytes()
        require(
            parent["attention_sha256"] == sha256(code).hexdigest(),
            "different attention body at composition",
        )
        strict_folds(verus, tmp)
        out = tmp / "fp.json"
        subprocess.run(
            [
                sys.executable,
                str(HERE / "check_exp_fp_laws.py"),
                "--z3",
                str(solver),
                "--receipt",
                str(out),
            ],
            cwd=tmp,
            stdout=sys.stderr,
            check=True,
        )
        laws = json.loads(out.read_bytes())
    range_replies = solve(solver, (HERE / "softmax_exp_range.smt2").read_text())
    require(
        range_replies == ["sat", "unsat", "sat", "unsat"],
        "unproved conversion range or maximum selection",
    )
    definitions, goals = exp_integer_goals()
    query = (
        definitions
        + "(check-sat)\n"
        + "".join(f"(push)(assert (not {g}))(check-sat)(pop)\n" for g in goals.values())
    )
    require(
        solve(solver, query) == ["sat"] + ["unsat"] * len(goals),
        "wrong exponent branch or power bits",
    )
    numerical_blocks(code)
    return dict(
        elf_sha256=digest,
        attention_sha256=parent["attention_sha256"],
        caller_and_numeric_counts={k: len(g) for k, g in checks.items()},
        source_folds_verus=7,
        fp_laws=laws["results"],
        range_replies=range_replies,
        integer_laws=dict.fromkeys(goals, "unsat"),
        instruction_controls=mutations(code) if negative else [],
        legal_positions=2048,
        heads=16,
        lanes_per_head=128,
        confirmed_source_sha256=SOURCE_DIGESTS,
        output_equality="binary32 word equality after mapping NaNs to 0x7fc00000; signed zeros are distinct",
        whole_bounded_attention_return=True,
        ideal_exponential_accuracy=False,
        whole_application=False,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3")
    p.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver.resolve(), a.verus, a.controls), indent=2))
