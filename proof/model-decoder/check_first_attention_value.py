#!/usr/bin/env python3
"""Compose the linked scores, first-position probability and returned value bits."""

import argparse
import json
from pathlib import Path

from attention_path import SOFTMAX, VALUES
from check_attention_scores import run as attention
from check_decoder import HERE, ROOT
from check_large_zero import solve
from check_softmax_first import run as first_probability


def finish(solver, controls):
    definitions = (HERE / "norm_fp.smt2").read_text() + (
        HERE / "first_attention_value.smt2"
    ).read_text()
    goals = {
        "raw_bits": "(= output raw_result)",
        "canonical_bits": "(= (canonical output) source_result)",
        "source_value_order": "(= source_fold source_result)",
    }
    mutants = (
        {
            "preserve_negative_zero": "(=> (and finite_score (= a #x80000000)) (= output a))",
            "discard_quiet_payload": "(=> (and (not dn) (nan a)) (= output #x7fc00000))",
            "preserve_signaling_nan": "(=> (and (not dn) (signal a)) (= output a))",
            "pass_value_on_infinite_score": "(=> (and (= b #x7f800000) (= a #x3f800000)) (= output a))",
            "prefer_probability_nan": "(=> (and (not dn) (not finite_score) (= a #xffc00001)) (= output #x7fc00000))",
            "forget_default_nan_mode": "(=> (and dn (nan a)) (= output (quiet a)))",
        }
        if controls
        else {}
    )
    obligations = {**goals, **mutants}
    query = "".join(
        f"(push)(assert (not {goal}))(check-sat)(pop)\n"
        for goal in obligations.values()
    )
    replies = solve(solver, definitions + query)
    if replies != ["unsat"] * len(goals) + ["sat"] * len(mutants):
        raise ValueError(f"binary32 result or mutation disagrees: {replies}")
    return dict(zip(obligations, replies, strict=True))


def run(elf, solver, controls):
    recurrence = attention(elf, solver, False)
    probability = first_probability(elf, solver, False)
    if (
        recurrence["elf_sha256"] != probability["elf_sha256"]
        or recurrence["attention_sha256"] != probability["attention_sha256"]
        or probability["interval"] != [hex(SOFTMAX), hex(VALUES)]
        or probability["position"] != 0
        or not probability["all_raw_binary32"]
    ):
        raise ValueError("attention and probability proof contracts do not meet")
    expected = {
        f"{kind}_DN_{dn}": bits
        for kind, bits in (
            ("finite", "0x3f800000"),
            ("infinite_or_nan", "0x7fc00000"),
        )
        for dn in (0, 1)
    }
    actual = {k: v["output"] for k, v in probability["outcomes"].items()}
    if actual != expected:
        raise ValueError("first probability does not instantiate the value recurrence")
    return {
        "elf_sha256": recurrence["elf_sha256"],
        "attention_sha256": recurrence["attention_sha256"],
        "position": 0,
        "heads": 16,
        "channels": 128,
        "result_bits": finish(solver, controls),
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver, a.controls), indent=2))
