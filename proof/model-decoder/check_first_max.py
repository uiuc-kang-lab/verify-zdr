#!/usr/bin/env python3
"""Verify the integer-only native token selector and the actual generate call boundary."""

import argparse
import hashlib
import json
import os
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_ffn import patch
from check_large_zero import solve
from first_max_cuts import DECL, ENTRY, WORD_LAWS, N, groups, prove
from first_max_machine import app, bv, decode, eq, extend, indexed, join, low
from first_max_source import source_proof
from logit_return import require
from output_projection import discharge

GEN = 0xB0DD10
MUTATIONS = [
    ("wrong_exponent_mask", "first_max", 0xB3B710, 0x52AFE00A, "entry", "mask"),
    (
        "invert_exponent_predicate",
        "first_max",
        0xB3B71C,
        0x6A2A017F,
        "first_nonfinite",
        "exact_guard",
    ),
    (
        "skip_a_prescan_element",
        "first_max",
        0xB3B724,
        0x91000929,
        "scan_next",
        "exact_rank",
    ),
    (
        "return_bad_element_index_as_error",
        "first_max",
        0xB3B7E8,
        0xAA0903E0,
        "first_nonfinite",
        "preserved_base_or_result",
    ),
    (
        "classify_any_first_word_as_negative_zero",
        "first_max",
        0xB3B754,
        0x6B09013F,
        "seed_minus_zero",
        "exact_guard",
    ),
    (
        "keep_negative_first_bits",
        "first_max",
        0xB3B778,
        0x2A0903E8,
        "seed_negative",
        "key",
    ),
    (
        "skip_inversion_of_negative_word",
        "first_max",
        0xB3B7AC,
        0x1A8E01EF,
        "rank_next",
        "max_key",
    ),
    (
        "replace_first_tie_by_later_index",
        "first_max",
        0xB3B7BC,
        0x9A892149,
        "rank_next",
        "first_index_on_ties",
    ),
    (
        "reverse_last_rank_branch",
        "first_max",
        0xB3B7CC,
        0x54FFFE40,
        "rank_next",
        "exact_guard",
    ),
    (
        "shift_result_index_by_31",
        "first_max",
        0xB3B7D4,
        0xAA097D08,
        "success",
        "raw_result",
    ),
    (
        "reject_finite_winner",
        "first_max",
        0xB3B7E4,
        0x9A883128,
        "success",
        "raw_result",
    ),
    (
        "take_another_scores_pointer",
        "generate",
        0xB0DF90,
        0xF9400FE0,
        "generate_call",
        "logits_pointer",
    ),
    (
        "shorten_vocabulary",
        "generate",
        0xB0DF94,
        0x528A2FE1,
        "generate_call",
        "vocabulary_count",
    ),
    (
        "misread_error_bit",
        "generate",
        0xB0DFA0,
        0x37080440,
        "caller_nonfinite",
        "takes_returned_tag",
    ),
    (
        "unpack_wrong_word",
        "generate",
        0xB0DFAC,
        0xD35FFC1B,
        "caller_success",
        "selected",
    ),
    (
        "decoder_writes_different_buffer",
        "generate",
        0xB0DFF0,
        0xF9400FE2,
        "decoder_continuation",
        "same_logits_pointer",
    ),
]


def check_controls(raw, solver):
    answers = {}
    for name, r, pc, ins, cut, claim in MUTATIONS:
        native = {**raw, r: patch(raw[r], ENTRY if r == "first_max" else GEN, pc, ins)}
        candidates = groups(
            decode(native["first_max"], ENTRY), decode(native["generate"], GEN)
        )
        pre, g = candidates[cut]
        answer = discharge(DECL + "(assert " + pre + ")", [], {claim: g[claim]}, solver)
        require(answer == {claim: "sat"}, f"survived {name}: {answer}")
        answers[name] = f"{cut}.{claim}"
    return answers


def geometry(solver):
    d = (
        DECL
        + "(assert "
        + join(app("bvult", "i", N), app("bvule", "base", bv(2**64 - 4 * 151936)))
        + ")"
    )
    d += "(declare-const j (_ BitVec 64))"
    at = indexed("base", "i")
    return discharge(
        d,
        [],
        {
            "each_word_address": join(
                app("bvuge", at, "base"),
                app("bvult", app("bvsub", at, "base"), bv(4 * 151936)),
            ),
            "last_byte_no_wrap": app("bvuge", app("bvadd", at, bv(3)), at),
            "index_u32": eq(extend(low("i")), "i"),
            "distinct_input_words": app(
                "=>",
                app("bvult", "j", N),
                eq(eq(at, indexed("base", "j")), eq("i", "j")),
            ),
            "decreasing_rank": app(
                "bvult", app("bvsub", N, app("bvadd", "i", bv(1))), app("bvsub", N, "i")
            ),
        },
        solver,
    )


def run(elf, solver, verus, negative):
    with elf.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    require(digest in IMAGES, "unrecognized ELF")
    layout = json.loads((HERE / "first-max-layout.json").read_text())
    with tempfile.TemporaryDirectory() as t:
        d = Path(t)
        integration.bind_code(elf, d, digest, layout)
        raw = {n: (d / (n + ".bin")).read_bytes() for n in layout}
    fn = decode(raw["first_max"], ENTRY)
    gen = decode(raw["generate"], GEN)
    cuts = prove(fn, gen, solver)
    require(
        all(v == "unsat" for group in cuts.values() for v in group.values()),
        f"bad linked maximum: {cuts}",
    )
    bounds = geometry(solver)
    require(set(bounds.values()) == {"unsat"}, "invalid physical input interval")
    fpa = solve(
        solver,
        "(set-logic QF_FPBV)\n" + WORD_LAWS + (HERE / "first_max_fp.smt2").read_text(),
    )
    require(
        fpa == ["unsat", "sat", "unsat", "unsat", "sat", "sat"],
        "wrong numerical order law",
    )
    # Each of the three seed sign alternatives and each in-bound loop edge
    # has a real word/index witness; the universal implications are nonvacuous.
    path_domain = {}
    for name, (pre, path) in groups(fn, gen, include_paths=True).items():
        result = solve(
            solver, DECL + "(assert " + pre + ")(assert " + path + ")(check-sat)"
        )
        require(result == ["sat"], "empty execution path " + name)
        path_domain[name] = "sat"
    return {
        "elf_sha256": digest,
        "symbols": layout,
        "machine_cuts": cuts,
        "nonempty_machine_paths": path_domain,
        "geometry": bounds,
        "ieee_order_laws": fpa,
        "source_induction": source_proof(verus, negative),
        "semantic_instruction_controls": check_controls(raw, solver)
        if negative
        else {},
        "vocabulary": 151936,
        "success_x0": "(index << 32) | 0xa00",
        "nonfinite_x0": "0xa01",
        "caller_nonfinite_payload": 10,
        "score_bytes": 607744,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver.resolve(), a.verus, a.controls), indent=2))
