#!/usr/bin/env python3
"""Check the linked candidate's direct K/V caller, publisher and native frame."""

import argparse
import json
import struct
import sys
import tempfile
from importlib.metadata import version
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "proof/model-decoder"))
from check_decoder import integration
from check_large_zero import solve
from kv_lifetime_machine import decoded
from native_profile import compare
from publish_proof import APPEND, STEP, check
from stack_frame import frame


def shape(solver):
    base = """(set-logic QF_LIA)
(declare-const u Int)(declare-const cap Int)(declare-const i Int)(declare-const j Int)
(declare-const c Int)(declare-const d Int)(declare-const s Int)(declare-const p Int)
(define-fun sep ((a Int)(n Int)(b Int)(m Int)) Bool (or (<= (+ a n) b)(<= (+ b m) a)))
(define-fun valid ((a Int)(n Int)) Bool (and (<= 0 a)(<= (+ a n) 18446744073709551615)))
(assert (and (<= 0 u)(<= (+ u 2048) cap)(<= cap 117440512)(<= 0 i)(< i 2048)
  (<= 0 j)(< j cap)(valid c (* 4 cap))(valid d 69736)(valid (- s 16) 928)
  (sep c (* 4 cap) d 69736)(sep c (* 4 cap) (- s 16) 928)(sep d 69736 (- s 16) 928)))
(define-fun dst () Int (+ c (* 4 (+ u i))))
(define-fun meta () Int (+ d 80))
(define-fun source () Int (ite (< i 1024) (+ d 16488 (* 4 i)) (+ d 20584 (* 4 (- i 1024)))))
"""
    goals = {
        "key_value_bounds": "(and (<= (+ d 16488) source)(<= (+ source 4) (+ d 24680)))",
        "destination_in_allocation": "(and (<= c dst)(<= (+ dst 4) (+ c (* 4 cap))))",
        "count_within_capacity": "(<= (+ u i 1) cap)",
        "prior_and_future_intact": "(=> (distinct j (+ u i)) (sep dst 4 (+ c (* 4 j)) 4))",
        "source_not_overwritten": "(and (sep dst 4 (+ d 16488) 8192)(sep meta 8 (+ d 16488) 8192))",
        "auxiliary_writes_separate": "(and (sep dst 4 meta 8)(sep dst 4 (- s 16) 928)(sep meta 8 (- s 16) 928))",
        "descriptor_preserves_metadata": "(and (sep (+ s 288) 32 d 104)(sep (- s 16) 16 d 104))",
    }
    result = solve(
        solver,
        base
        + "(check-sat)\n"
        + "".join(
            f"(push)(assert (not {v}))(check-sat)(pop)\n" for v in goals.values()
        ),
    )
    if result != ["sat"] + ["unsat"] * len(goals):
        raise ValueError("invalid allocation bounds")
    return list(goals)


def controls(raw, solver):
    cases = [
        (
            "read_key_from_value_cursor",
            "publish",
            136,
            0x1F << 5,
            16 << 5,
            "key",
            "only_read",
        ),
        (
            "advance_used_by_two",
            "publish",
            176,
            0xFFF << 10,
            2 << 10,
            "value",
            "source_bits_and_count",
        ),
        ("drop_cache_word_scale", "publish", 180, 1 << 12, 0, "key", "exact_stores"),
        (
            "repeat_key_half_pointer",
            "model_step",
            4720,
            0x1F,
            11,
            "descriptor",
            "two_borrowed_vectors",
        ),
    ]
    out = {}
    for n, section, off, mask, new, cut, claim in cases:
        altered = dict(raw)
        blob = bytearray(raw[section])
        w = struct.unpack_from("<I", blob, off)[0]
        w2 = w & ~mask | new
        if w == w2:
            raise ValueError("inert control")
        struct.pack_into("<I", blob, off, w2)
        altered[section] = blob
        result = check(
            decoded(altered["publish"], APPEND),
            decoded(altered["model_step"], STEP),
            solver,
            (cut, claim),
        )
        if result != {cut: {claim: "sat"}}:
            raise ValueError(f"missing semantic counterexample: {n}")
        out[n] = f"{cut}.{claim}"
    return out


def run(original, candidate, solver, negative):
    if version("capstone") != "5.0.6":
        raise ValueError("use Capstone 5.0.6")
    la = json.loads((HERE / "layout.json").read_text())
    with tempfile.TemporaryDirectory() as folder:
        d = Path(folder)
        integration.bind_code(candidate, d, la["sha256"], la["entries"])
        raw = {k: (d / (k + ".bin")).read_bytes() for k in la["entries"]}
    profile = compare(original, candidate)
    if (
        profile["images"][0]
        != "d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded"
    ):
        raise ValueError("wrong framed executable")
    step, publisher = decoded(raw["model_step"], STEP), decoded(raw["publish"], APPEND)
    stack = frame(step, STEP)
    if stack["max_private_frame_bytes"] != 912:
        raise ValueError("wrong linked decoder frame")
    checks = check(publisher, step, solver)
    if {v for g in checks.values() for v in g.values()} != {"unsat"}:
        raise ValueError(f"false candidate claim: {checks}")
    return {
        "symbols": profile,
        "decoder_frame": stack,
        "machine": checks,
        "bounds": shape(solver),
        "controls": controls(raw, solver) if negative else {},
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("framed", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.framed, a.candidate, a.solver, a.controls), indent=2))
